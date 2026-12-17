import Lean
import Lean.Util.CollectAxioms
import OGMR.Spec.Attr
import OGMR.Interface.InterfaceSpec
import OGMR.Bindings.AbiSpec
import OGMR.Spec.I18nZh

/-!
  # SpecGen — 4-Tier `Definition + Properties + TCB` OGMR Specification & C11 ABI Generator (`ogmr_spec_gen`)

  Reflects the compiled `OGMR` + `OGMR.Spec.I18nZh` `.olean` kernel environment directly and enforces 7 hard gates:
  1. **Strict Transitive Tier Import DAG, Exhaustive Module Classification & On-Disk Completeness**:
     Every `.lean` source module under `formal/OGMR/` (plus `OGMR.lean`) MUST be loaded and classified
     into `{Theory (Tier 0), Runtime (Tier 1), Interface (Tier 2), Bindings (Tier 3), Examples, Attr,
     I18nZh, Umbrella}`; full transitive import closure enforces `Tier t ↛ Tier t' (t' > t)` and
     zero normative transitive dependence on `Examples`, `I18nZh`, or `OGMR`;
  2. **Strict Zone-to-Module Tier Containment**: every `@[ogmr_def]`, `@[ogmr_unit]`, `@[ogmr_example]`,
     and attached `@[ogmr_prop]` MUST reside under its zone's exact module namespace prefix;
  3. **`Definition + Properties` Integrity**:
     - Every `@[ogmr_def]` MUST be `.inductInfo` (`structure`/`class`/`inductive`) or `.defnInfo` (`def`),
       and MUST have `≥ 1` attached `.thmInfo` `@[ogmr_prop]`;
     - Every `@[ogmr_unit]`, `@[ogmr_prop]`, and `@[ogmr_example]` MUST be `.thmInfo`;
     - Every `@[ogmr_example]` MUST reside in `runtimeScenarios` and have `0` attached `@[ogmr_prop]`;
     - Zero orphan `@[ogmr_prop]`, zero duplicate `unitKey` / `(zone, order)` / `(unitKey, propOrder)`;
  4. **CompCert-Style Explicit TCB Boundary & Backing-Tier Cap Audit**:
     - **ZERO `.tcb` permitted in Tier 0 (`theory.md`) and Tier 1 (`runtime.md`)**, enforced both at
       audit time and structurally inside the Tier 1 renderer (`formatBackingZeroTcb`) + post-render guard;
     - Every `BackingRef.proven thm` and every `worldPatternCards.illustrates` theorem MUST exist,
       be `.thmInfo`, belong to a normative Tier `≤ maxTier` (never `Examples`/`I18nZh`/`Attr`/`OGMR`),
       and pass strict axiom audit;
     - Every `.tcb` obligation MUST be non-empty and explicitly inventoried in Tier 2 / Tier 3 / README;
  5. **Project-Wide Module-Owned Axiom Audit**: zero `.axiomInfo`, zero `sorryAx`, strictly
     `{propext, Classical.choice, Quot.sound}` across every declaration in every on-disk `OGMR` / `OGMR.*` module;
  6. **100% Bidirectional Non-Empty Chinese (`zh-CN`) Translation Coverage**: zero missing, zero duplicate,
     zero orphan keys, and zero empty strings across ALL 24 translation families;
  7. **Synchronized Emission**: writes all 10 bilingual specification documents (`README`, `theory`,
     `runtime`, `interface`, `c-api` in EN & `zh-CN`) plus the freestanding C11 `_Static_assert` verifier.
-/

open Lean
open OGMR.Spec.Attr
open OGMR.Interface.Spec
open OGMR.AbiSpec
open OGMR.Spec.I18nZh

/-! ## 1. Axiom Purity, Module Tier DAG & Truthful User-Theorem Reflection -/

private abbrev EnvM := ReaderT Environment Id

private instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isCompilerGeneratedSuffix (s : String) : Bool :=
  hasSubstr s "._simp_" ||
  s.endsWith ".ofNat_ctorIdx" ||
  s.endsWith ".congr_simp" ||
  s.endsWith ".brecOn.eq" ||
  hasSubstr s "._proof_" ||
  hasSubstr s ".eq_" ||
  hasSubstr s ".match_" ||
  hasSubstr s "._sunfold" ||
  hasSubstr s "._closed_" ||
  hasSubstr s "._cstage" ||
  hasSubstr s "._override" ||
  s.endsWith ".noConfusion" ||
  s.endsWith ".noConfusionType" ||
  s.endsWith ".inj" ||
  s.endsWith ".injEq" ||
  s.endsWith ".sizeOf_spec" ||
  s.endsWith ".ctorIdx" ||
  s.endsWith ".rec" ||
  s.endsWith ".recOn" ||
  s.endsWith ".casesOn" ||
  s.endsWith ".brecOn" ||
  s.endsWith ".below" ||
  s.endsWith ".ibelow" ||
  s.endsWith ".binductionOn" ||
  s.endsWith ".elim"

private abbrev RangeM := ReaderT Environment BaseIO

private instance : MonadEnv RangeM where
  getEnv := read
  modifyEnv _ := pure ()

private def isOgmrUserTheorem (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  (s.startsWith "OGMR." || s.startsWith "_private.OGMR.") &&
  (env.getProjectionFnInfo? nm).isNone &&
  !Lean.isAuxRecursor env nm &&
  !Lean.isNoConfusion env nm &&
  !isCompilerGeneratedSuffix s

private def isPublicOgmrUserTheorem (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  s.startsWith "OGMR." &&
  !Lean.isAuxRecursor env nm &&
  !Lean.isNoConfusion env nm &&
  !isCompilerGeneratedSuffix s

private def checkAxiomsFor (env : Environment) (nm : Name) : Except String (Array Name) :=
  let ax : Array Name := (Lean.collectAxioms (m := EnvM) nm).run env
  let bad := ax.filter (fun a => !allowedAxioms.contains a)
  if bad.isEmpty then .ok ax
  else .error s!"FORBIDDEN AXIOMS in `{nm}`: {bad.toList.map Name.toString}"

private inductive ModuleClass where
  | tier (t : Nat)      -- 0 = Theory, 1 = Runtime (normative), 2 = Interface, 3 = Bindings
  | leafAttr            -- OGMR.Spec.Attr (pure leaf: zero project imports)
  | i18nLeaf            -- OGMR.Spec.I18nZh (pure leaf translation registry)
  | examples            -- OGMR.Runtime.Examples (illustrative only; never imported by normative tiers)
  | umbrella            -- OGMR (root aggregator; never imported by any module)
  deriving DecidableEq, Repr

private def classifyProjectModule (m : Name) : Except String ModuleClass :=
  let s := m.toString
  if m == `OGMR then .ok .umbrella
  else if m == `OGMR.Spec.Attr then .ok .leafAttr
  else if m == `OGMR.Spec.I18nZh then .ok .i18nLeaf
  else if m == `OGMR.Runtime.Examples then .ok .examples
  else if s.startsWith "OGMR.Theory." then .ok (.tier 0)
  else if s.startsWith "OGMR.Runtime." then .ok (.tier 1)
  else if s.startsWith "OGMR.Interface." then .ok (.tier 2)
  else if s.startsWith "OGMR.Bindings." then .ok (.tier 3)
  else .error s!"UNCLASSIFIED PROJECT MODULE `{m}`: every OGMR module must belong to Theory (Tier 0), Runtime (Tier 1), Interface (Tier 2), Bindings (Tier 3), `OGMR.Runtime.Examples`, `OGMR.Spec.Attr`, `OGMR.Spec.I18nZh`, or umbrella `OGMR`!"

private def isUnicodeWhitespace (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace ||
  n == 0x0009 || n == 0x000A || n == 0x000B || n == 0x000C || n == 0x000D || n == 0x0020 ||
  n == 0x0085 || n == 0x00A0 || n == 0x1680 || n == 0x180E ||
  (0x2000 ≤ n && n ≤ 0x200A) ||
  n == 0x200B || n == 0x200C || n == 0x200D || n == 0x2060 ||
  n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000 || n == 0x3164 || n == 0xFEFF || n == 0xFFA0

private def isBlankText (s : String) : Bool :=
  s.toList.all isUnicodeWhitespace

private def systemTimeGt (a b : IO.FS.SystemTime) : Bool :=
  a.sec > b.sec || (a.sec == b.sec && a.nsec > b.nsec)

private partial def reachableAllImports (adj : Lean.NameMap (List Name)) (start : Name) : List Name :=
  let rec go (stack : List Name) (visited : Lean.NameSet) (acc : List Name) : List Name :=
    match stack with
    | [] => acc
    | u :: rest =>
      if visited.contains u then go rest visited acc
      else
        let nexts := (adj.find? u).getD []
        go (nexts ++ rest) (visited.insert u) (u :: acc)
  go ((adj.find? start).getD []) {} []

private partial def collectOnDiskOgmrModules (dir : System.FilePath) (prefixMod : Name) :
    IO (List (Name × System.FilePath)) := do
  let entries ← dir.readDir
  let mut mods : List (Name × System.FilePath) := []
  for entry in entries do
    let p := entry.path
    let fname := entry.fileName
    if ← p.isDir then
      mods := mods ++ (← collectOnDiskOgmrModules p (Name.mkStr prefixMod fname))
    else if fname.endsWith ".lean" then
      let stem := String.ofList (fname.toList.take (fname.length - 5))
      mods := mods ++ [(Name.mkStr prefixMod stem, p)]
  return mods

/-! ## 2. Kernel Pretty-Printing & Docstring Normalization -/

private structure ReflectedProp where
  name      : Name
  entry     : SpecPropEntry
  docEn     : String
  formalSrc : String

private structure ReflectedUnit where
  name      : Name
  kind      : AnchorKind
  entry     : SpecAnchorEntry
  kindKey   : String   -- "class" | "structure" | "inductive" | "theorem" | "def"
  docEn     : String
  formalSrc : String
  props     : List ReflectedProp

private structure TcbInventoryEntry where
  gate       : TcbGate
  obligation : String
  scopes     : List String

private def cleanDocString (raw : String) : String :=
  let lines := raw.splitOn "\n"
  let rec dropLeading : List String → List String
    | [] => []
    | l :: ls => if isBlankText l then dropLeading ls else l :: ls
  let trimmed := (dropLeading (dropLeading lines).reverse).reverse
  let leadingSpaces (s : String) : Nat :=
    (s.toList.takeWhile (· == ' ')).length
  let indents := trimmed.filterMap fun l =>
    if isBlankText l then none else some (leadingSpaces l)
  let minIndent := indents.foldl (fun acc n => min acc n) (indents.headD 0)
  let stripped := trimmed.map fun l =>
    if isBlankText l then ""
    else String.ofList (l.toList.drop minIndent)
  String.intercalate "\n" stripped

private def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let opts : Options := Options.empty
    |>.setBool `pp.explicit false
    |>.setBool `pp.universes false
    |>.setBool `pp.notation true
    |>.setBool `pp.proofs false
    |>.setBool `pp.fullNames false
  let coreCtx : Core.Context :=
    { fileName := "<ogmr_spec_gen>", fileMap := default, options := opts }
  let coreState : Core.State := { env := env }
  let (res, _) ← (x.run' {} {}).toIO coreCtx coreState
  return res

private def indentBlock (prefixStr : String) (s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map (fun l => prefixStr ++ l))

private def formatBinder (userName : Name) (bi : BinderInfo) (tyStr : String) : String :=
  let isHyg := userName.hasMacroScopes
  match bi with
  | .instImplicit =>
    if isHyg then s!"[{tyStr}]" else s!"[{userName} : {tyStr}]"
  | .implicit =>
    s!"\{{userName} : {tyStr}}"
  | _ =>
    s!"({userName} : {tyStr})"

private def indentContinuation (contPrefix : String) (s : String) : String :=
  match s.splitOn "\n" with
  | [] => ""
  | first :: rest => String.intercalate "\n" (first :: rest.map (fun l => contPrefix ++ l))

private def renderFormalDecl (env : Environment) (declName : Name) : IO (String × String) :=
  runMeta env do
    let some ci := env.find? declName
      | throwError "declaration not found in environment: {declName}"
    match Lean.getStructureInfo? env declName, ci with
    | some _, .inductInfo indVal =>
      let isCls := Lean.isClass env declName
      let kw := if isCls then "class" else "structure"
      let paramsStr ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs _ => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          let tyStr := (← Meta.ppExpr ldecl.type).pretty 44
          parts := parts ++ [formatBinder ldecl.userName ldecl.binderInfo tyStr]
        return if parts.isEmpty then "" else " " ++ String.intercalate " " parts
      let fieldNames := Lean.getStructureFields env declName
      let mut fieldLines : List String := []
      for fname in fieldNames do
        match Lean.getFieldInfo? env declName fname with
        | some fi =>
          match env.find? fi.projFn with
          | some projCi =>
            let fty ← Meta.forallBoundedTelescope projCi.type (some (indVal.numParams + 1)) fun _ body => do
              return (← Meta.ppExpr body).pretty 76
            fieldLines := fieldLines ++ [s!"  {fname} : {indentContinuation "    " fty}"]
          | none =>
            fieldLines := fieldLines ++ [s!"  {fname}"]
        | none =>
          fieldLines := fieldLines ++ [s!"  {fname}"]
      let header := s!"{kw} {declName}{paramsStr} where"
      return (kw, String.intercalate "\n" (header :: fieldLines))
    | none, .inductInfo indVal =>
      let (paramsStr, sortStr) ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs body => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          let tyStr := (← Meta.ppExpr ldecl.type).pretty 44
          parts := parts ++ [formatBinder ldecl.userName ldecl.binderInfo tyStr]
        let p := if parts.isEmpty then "" else " " ++ String.intercalate " " parts
        let b := (← Meta.ppExpr body).pretty 60
        return (p, b)
      let mut ctorLines : List String := []
      for ctorName in indVal.ctors do
        let shortCtor := match ctorName with
          | .str _ s => s
          | _ => ctorName.toString
        match env.find? ctorName with
        | some ctorCi =>
          let cty ← Meta.forallBoundedTelescope ctorCi.type (some indVal.numParams) fun _ body => do
            return (← Meta.ppExpr body).pretty 78
          ctorLines := ctorLines ++ [s!"  | {shortCtor} : {indentContinuation "    " cty}"]
        | none =>
          ctorLines := ctorLines ++ [s!"  | {shortCtor}"]
      let header := s!"inductive {declName}{paramsStr} : {sortStr} where"
      return ("inductive", String.intercalate "\n" (header :: ctorLines))
    | _, .thmInfo thmVal =>
      let tyStr := (← Meta.ppExpr thmVal.type).pretty 88
      return ("theorem", s!"theorem {declName} :\n{indentBlock "  " tyStr}")
    | _, .defnInfo defVal =>
      let tyStr := (← Meta.ppExpr defVal.type).pretty 88
      return ("def", s!"def {declName} :\n{indentBlock "  " tyStr}")
    | _, other =>
      let tyStr := (← Meta.ppExpr other.type).pretty 88
      return ("def", s!"-- {declName} :\n{indentBlock "  " tyStr}")

/-! ## 3. CompCert-Style TCB Collector & Backing Auditor -/

private def addTcbEntry (acc : List TcbInventoryEntry) (scope : String) (gate : TcbGate) (obl : String) :
    List TcbInventoryEntry :=
  match acc.findIdx? (fun e => e.gate == gate && e.obligation == obl) with
  | none => acc ++ [{ gate := gate, obligation := obl, scopes := [scope] }]
  | some idx =>
    acc.mapIdx fun i e =>
      if i == idx then
        if e.scopes.contains scope then e else { e with scopes := e.scopes ++ [scope] }
      else e

private def auditBackingList (env : Environment) (declModMap : Lean.NameMap Name)
    (label : String) (maxTier : Nat) (allowTcb : Bool)
    (refs : List BackingRef) (tcbAcc : List TcbInventoryEntry) :
    IO (List TcbInventoryEntry) := do
  if refs.isEmpty then
    throw <| IO.userError s!"EMPTY BACKING LIST on `{label}`!"
  let mut acc := tcbAcc
  for r in refs do
    match r with
    | .proven thm =>
      match declModMap.find? thm with
      | none =>
        throw <| IO.userError s!"NON-PROJECT BackingRef.proven `{thm}` referenced by `{label}` (must be owned by an audited OGMR module)!"
      | some m =>
        match classifyProjectModule m with
        | .error err =>
          throw <| IO.userError s!"UNCLASSIFIED BACKING MODULE on `{label}` (`{thm}` in `{m}`): {err}"
        | .ok (.tier tThm) =>
          if tThm > maxTier then
            throw <| IO.userError s!"BACKING TIER VIOLATION on `{label}`: theorem `{thm}` belongs to Tier {tThm} (module `{m}`), exceeding allowed maxTier = {maxTier}!"
        | .ok .examples =>
          throw <| IO.userError s!"FORBIDDEN EXAMPLE BACKING `{thm}` from `OGMR.Runtime.Examples` referenced by `{label}`!"
        | .ok cls =>
          throw <| IO.userError s!"FORBIDDEN NON-TIER BACKING `{thm}` from `{m}` ({repr cls}) referenced by `{label}`!"
      match env.find? thm with
      | none =>
        throw <| IO.userError s!"MISSING BackingRef.proven theorem `{thm}` referenced by `{label}`!"
      | some (.thmInfo _) =>
        match checkAxiomsFor env thm with
        | .ok _ => pure ()
        | .error err => throw <| IO.userError s!"AXIOM FAILURE on BackingRef `{thm}` (from `{label}`): {err}"
      | some _ =>
        throw <| IO.userError s!"NON-THEOREM BackingRef.proven `{thm}` referenced by `{label}` (must be `.thmInfo`)!"
    | .tcb gate obl =>
      if !allowTcb then
        throw <| IO.userError s!"FORBIDDEN TCB IN ZERO-TCB TIER on `{label}`: ({repr gate}, {obl})!"
      if isBlankText obl then
        throw <| IO.userError s!"EMPTY TCB OBLIGATION on `{label}`!"
      acc := addTcbEntry acc label gate obl
  return acc

/-! ## 4. Strict 100% Bidirectional Non-Empty Chinese (`zh-CN`) Translation Coverage Audit -/

private def auditBijectiveZh {α : Type} (family : String)
    (liveKeys : List String)
    (entries : List (String × α))
    (extractStrings : α → List String)
    (extraCheck : String → α → List String := fun _ _ => []) : List String := Id.run do
  let mut errs : List String := []
  let mut seenZh : List String := []
  for (k, v) in entries do
    if seenZh.contains k then
      errs := errs ++ [s!"duplicateKey:{family}:{k}"]
    else
      seenZh := seenZh ++ [k]
    if !liveKeys.contains k then
      errs := errs ++ [s!"orphanKey:{family}:{k}"]
    for s in extractStrings v do
      if isBlankText s then
        errs := errs ++ [s!"emptyTranslation:{family}:{k}"]
    errs := errs ++ extraCheck k v
  let mut seenLive : List String := []
  for lk in liveKeys do
    if !seenLive.contains lk then
      seenLive := seenLive ++ [lk]
      if !seenZh.contains lk then
        errs := errs ++ [s!"missingKey:{family}:{lk}"]
  return errs

private def validateZhCoverage (allUnits : List ReflectedUnit)
    (tcbTier2 tcbTier3 : List TcbInventoryEntry) : IO Unit := do
  let mut errs : List String := []
  let liveDeclNames : List String :=
    allUnits.flatMap fun u => u.name.toString :: (u.props.map fun p => p.name.toString)
  -- 1. All @[ogmr_def] / @[ogmr_unit] / @[ogmr_example] anchors AND all @[ogmr_prop] theorems
  errs := errs ++ auditBijectiveZh "declZh" liveDeclNames declZhEntries (fun (t, d) => [t, d])
  -- 2. All 10 InterfaceSpec structured tables
  errs := errs ++ auditBijectiveZh "stabilityTierZh" (stabilityTiers.map (·.key)) stabilityTierZhEntries (fun (a, b, c, d) => [a, b, c, d])
  errs := errs ++ auditBijectiveZh "versioningTrackZh" (versioningPolicyRows.map (·.key)) versioningTrackZhEntries (fun (a, b, c, d) => [a, b, c, d])
  errs := errs ++ auditBijectiveZh "theoryToRuntimeZh" (theoryToRuntimeTable.map (·.key)) theoryToRuntimeZhEntries (fun (a, b, c) => [a, b, c])
  errs := errs ++ auditBijectiveZh "operationalRoleZh" (operationalChannelRoles.map (·.key)) operationalRoleZhEntries (fun (a, b, c) => [a, b, c])
  errs := errs ++ auditBijectiveZh "interfaceProfileZh" (interfaceProfiles.map (·.key)) interfaceProfileZhEntries (fun (a, b, c) => [a, b, c])
  errs := errs ++ auditBijectiveZh "abstractObjectZh" (abstractObjects.map (·.key)) abstractObjectZhEntries (fun (a, b, c) => [a, b, c])
  errs := errs ++ auditBijectiveZh "abstractStatusZh" (abstractStatuses.map (·.key)) abstractStatusZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "abstractScopedZh" (abstractScopedMatrix.map (·.key)) abstractScopedZhEntries (fun (a, b, c, d) => [a, b, c, d])
  errs := errs ++ auditBijectiveZh "abstractFirewallZh" (abstractSanitizationFirewall.map (·.key)) abstractFirewallZhEntries (fun (a, b, c) => [a, b, c])
  errs := errs ++ auditBijectiveZh "worldPatternCardZh" (worldPatternCards.map (·.key)) worldPatternCardZhEntries (fun (a, b, c) => [a, b, c])
  -- 3. All 12 AbiSpec translation registries
  errs := errs ++ auditBijectiveZh "handleCategoryZh" (opaqueHandles.map fun (_, cat, _) => cat) handleCategoryZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "handleDocZh" (opaqueHandles.map fun (nm, _, _) => nm) handleDocZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "valueIdDocZh" (valueIds.map fun (nm, _, _) => nm) valueIdDocZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "generalContractZh" (generalAbiContracts.map (·.key)) generalContractZhEntries (fun (a, b) => [a, b])
  errs := errs ++ auditBijectiveZh "allocatorContractZh" (allocatorContract.map (·.key)) allocatorContractZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "scopedMatrixRowZh" (scopedContextMatrix.map (·.key)) scopedMatrixRowZhEntries (fun (a, b, c, d) => [a, b, c, d])
  errs := errs ++ auditBijectiveZh "firewallRowZh" (clampingFirewallTable.map (·.key)) firewallRowZhEntries (fun (a, b, c) => [a, b, c])
  errs := errs ++ auditBijectiveZh "enumDocZh" (allEnums.map (·.name)) enumDocZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "enumItemDocZh" (allEnums.flatMap fun e => e.items.map (·.name)) enumItemDocZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "structDocZh" (allStructs.map (·.name)) structDocZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "fieldDocZh" (allStructs.flatMap fun s => s.fields.map fun f => s!"{s.name}.{f.name}") fieldDocZhEntries (fun s => [s])
  errs := errs ++ auditBijectiveZh "funcSpecZh" (allFunctions.map CFuncSpec.name) funcSpecZhEntries
    (fun (doc, pre, mat) => doc :: (pre ++ mat.flatMap fun (st, cond) => [st, cond]))
    (fun k (_, preZh, matZh) =>
      match allFunctions.find? (fun fn => fn.name == k) with
      | none => []
      | some fn =>
        (if preZh.length != fn.preconditions.length then
          [s!"funcSpecZh.preconditionsLenMismatch:{k} (zh={preZh.length} vs en={fn.preconditions.length})"]
         else []) ++
        (if matZh.length != fn.statusMatrix.length then
          [s!"funcSpecZh.statusMatrixLenMismatch:{k} (zh={matZh.length} vs en={fn.statusMatrix.length})"]
         else if matZh.map Prod.fst != fn.statusMatrix.map Prod.fst then
          [s!"funcSpecZh.statusMatrixCodesMismatch:{k}"]
         else []))
  -- 4. All CompCert-style TCB obligation strings
  errs := errs ++ auditBijectiveZh "tcbObligationZh" ((tcbTier2 ++ tcbTier3).map (·.obligation)) tcbObligationZhEntries (fun s => [s])
  -- 5. Enumerated label functions non-empty check (full Unicode whitespace awareness)
  for grp in allFuncGroups do
    if isBlankText (funcGroupLabelZh grp) then
      errs := errs ++ [s!"emptyTranslation:funcGroupLabelZh:{repr grp}"]
  for g in [TcbGate.gate3aC11Abi, TcbGate.gate4Conformance] do
    if isBlankText (tcbGateLabelZh g) then
      errs := errs ++ [s!"emptyTranslation:tcbGateLabelZh:{repr g}"]
  if !errs.isEmpty then
    throw <| IO.userError (s!"zh-CN BIJECTIVE / NON-EMPTY AUDIT FAILED ({errs.length} issues):\n  " ++ String.intercalate "\n  " errs)

/-! ## 5. English Document Chrome (`enStrings : SpecDocStrings`) -/

private def generalContractTitleEn : String → String
  | "outputClearing"  => "Output-Pointer Entry Clearing"
  | "nullSafeRelease" => "NULL-Safe Release & Order Independence"
  | "locusAlignment"  => "16-Byte Locus Alignment Guarantee"
  | "countBeforePtr"  => "Count-Before-Pointer Spans"
  | "concurrency"     => "Concurrency & Thread-Safety Model"
  | other             => other

private def enStrings : SpecDocStrings :=
  { tocHeading           := "Table of Contents"
  , fmtDetailsExample    := fun kLbl nm => s!"Illustrative Lean 4 Proof ({kLbl} <code>{nm}</code>)"
  , fmtDetailsDef        := fun kLbl nm nProps =>
      let noun := if nProps == 1 then "theorem" else "theorems"
      s!"Formal Lean 4 Specification ({kLbl} <code>{nm}</code> + {nProps} proved property {noun})"
  , fmtDetailsUnit       := fun nm nExtra =>
      if nExtra == 0 then s!"Formal Lean 4 Proof (theorem <code>{nm}</code>)"
      else
        let noun := if nExtra == 1 then "theorem" else "theorems"
        s!"Formal Lean 4 Proof (main theorem <code>{nm}</code> + {nExtra} attached property {noun})"
  , lblVerifiedProps     := "**Verified Properties (Lean 4 Theorems)**"
  , lblMainTheorem       := "Primary Theorem"
  , lblFormalBacking     := "**Formal Backing / TCB**"
  , lblProvenBy          := "Proven"
  , lblAuditedTcb        := "Audited TCB"
  , colFormalBacking     := "Formal Theorem / Gate Backing"
  , kindStructure        := "structure"
  , kindInductive        := "inductive"
  , kindTheorem          := "theorem"
  , kindDef              := "def"
  , kindClass            := "class"
  , verifHeading         := "Formal Verification Summary"
  , verifColMetric       := "Verification Dimension"
  , verifColValue        := "Kernel-Reflected Result"
  , verifSpecUnits       := "Normative Units & Proofs (`Def` / `Unit` / `Prop` / `Example`)"
  , verifTierBreakdown   := "Tier Breakdown (Theory / Runtime / Interface / Examples)"
  , verifTcbBreakdown    := "CompCert-Style Audited TCB Boundary (Tier 0-1 / Tier 2 / Tier 3)"
  , verifUserThms        := "Source-Ranged Theorems, Excluding Projections and Generated Names (Public / Total)"
  , verifAxioms          := "Foundational Axioms Used"
  , verifAxiomsNone      := "Pure logical kernel (no extra axioms)"
  , verifAbiCheck        := "C11 Binary ABI Conformance"
  , verifAbiCheckVal     := s!"`_Static_assert` checks macro values, the values and widths of {allEnums.length} enum types, and {allStructs.length} struct layouts on 64-bit targets. Under strict compiler diagnostics, typed function-pointer checks verify {allFunctions.length} exported signatures (`CheckFn_`) and {allCallbackTypedefs.length} callback signatures (`CheckCb_`)."
  , autoGenFooter        := s!"Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`)."
  , fmtFooterWithAxioms  := fun ax => s!"Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`). (Foundational Axioms Used: {ax}.)"
  , colonSep             := ": "
  , fmtSpecUnitsSummary  := fun nDef nUnit nProp nEx => s!"`{nDef}` defs + `{nUnit}` theorem units + `{nProp}` property theorems (+ `{nEx}` non-normative examples)"
  , fmtTierBreakdown     := fun t r i ex => s!"`{t}` / `{r}` / `{i}` / `{ex}`"
  , fmtTcbBreakdown      := fun t2 t3 => s!"Tier 0-1: `0` (strictly zero TCB) / Tier 2: `{t2}` host boundary obligations / Tier 3: `{t3}` ABI & host boundary obligations"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} (64-bit binary layout: `sizeof = {sz}`, `alignof = {al}`, Padding = `{pad}`.)"
  , tcbHeading           := "Audited Trusted Computing Base (CompCert-Style TCB Inventory)"
  , tcbZeroTier01Note    := "> **Strict Zero-TCB Invariant in Tiers 0 & 1**: Tiers 0 and 1 contain zero explicit TCB obligations. The kernel checks the formal propositions of `@[ogmr_prop]` theorems under their stated hypotheses. The audit verifies references, tier provenance and axiom dependencies. It does not prove that every sentence or table covers all runtime behavior. Only the language-agnostic host interface (Tier 2) and concrete binding ABI (Tier 3) introduce the explicitly audited host/ABI obligations listed below."
  , tcbColScope          := "Affected Object / API"
  , tcbColObligation     := "Host / ABI Boundary Obligation"
  , tcbColGate           := "Verification Gate"
  , fmtTcbGateTag        := fun g => s!"TCB ({g})"
  , fmtScopeOverflow     := fun head3 total => s!"{head3}, ... ({total} total)"
  -- 1. spec/README.md
  , readmeTitle          := s!"OGMR Specification Suite Overview (v{OGMR.AbiSpec.versionString})"
  , readmeSubtitle       := "> Open Graph Measure Runtime — 4-Tier Continuous-First Theory, Operational Runtime, Abstract Interface, and C11 ABI"
  , readmeIntro          := "OGMR separates its **pure continuous mathematical core**, **user-facing discrete operational runtime & world-adapter guide**, **language-agnostic abstract interface & extension rules**, and **concrete C11 binary ABI** into four strictly acyclic tiers (`Theory -> Runtime -> Interface -> Bindings`). Every document is generated directly from the compiled Lean 4 `Definition + Properties` formalization by `ogmr_spec_gen`."
  , readmeMapHeading     := "Four-Tier Architecture and Stability Boundaries"
  , readmeDiagram        := "```text\n┌── Tier 0: theory.md ────────────────────────────────── [Frozen at 1.0 · 0 TCB]\n│   Pure Continuous Core Theory & Discretization Bridge\n└─────────────────────────┬─────────────────────────────────────────────────────\n                          │  continuous -> discrete bridge\n                          ▼\n┌── Tier 1: runtime.md ───────────────────────────────── [Highly Stable · 0 TCB]\n│   Operational Runtime, Channel Roles & World-Adapter Guide\n└─────────────────────────┬─────────────────────────────────────────────────────\n                          │  language-agnostic interface contract\n                          ▼\n┌── Tier 2: interface.md ─────────────────────────────── [Core + Ext. · Audited TCB]\n│   Abstract Interface, Pattern/Composition & Extension Soundness\n└─────────────────────────┬─────────────────────────────────────────────────────\n                          │  mechanical C11 ABI projection\n                          ▼\n┌── Tier 3: c-api.md ─────────────────────────────────── [Binding ABI · Audited TCB]\n│   C11 Surface API (ogmr.h) & Verified 64-Bit Binary ABI\n└───────────────────────────────────────────────────────────────────────────────\n```"
  , readmeTiersHeading   := "Reading Guide by Role"
  , colTier              := "Stability Tier"
  , colDocument          := "Document"
  , colAudience          := "Target Audience"
  , colFreezePolicy      := "Scope & Evolution Policy"
  , readmeVerHeading     := "Versioning and Evolution Policy"
  , readmeVerIntro       := "OGMR anchors all four specification tiers to a single shared compatibility version (`MAJOR.MINOR`) while decoupling independent patch tracks for formal verification (`F`) and native implementation (`P`):"
  , colVerTrack          := "Release Track"
  , colVerFormat         := "Version Format"
  , colVerRule           := "Increment Rules"
  , colVerCoupling       := "Cross-Layer Coupling"
  , readmeVerMilestone   := "> **1.0 Promotion Milestone**: `0.9` is the pre-1.0 formal specification and C11 ABI baseline. Promotion to `1.0` (`Spec 1.0`, `formal 1.0.0`, `native 1.0.0`) occurs once the native C++23 runtime implementation, real-world executable examples, and Gate 4 host conformance suite are complete, at which point Tier 0 (`theory.md`) freezes."
  , readmeNonCoreHeading := "Deferred Non-Core Extensions"
  , readmeNonCoreBody    := "- **JSON Data Interchange (Schemas / Vectors / `ogmr_json.h`)** and **Read-Only Lexicon/Graph Inspection Queries** are explicitly outside the formal Core. Both are deferred until the Core stabilizes and will then be formalized and generated through Lean with equal rigor.\n- Existing Draft 2020-12 JSON schemas (`spec/schemas/`) and 63 conformance vectors (`spec/vectors/`) remain validated for regression checking."
  -- 2. spec/theory.md
  , theoryTitle          := s!"OGMR Pure Continuous Core Theory (v{OGMR.AbiSpec.versionString})"
  , theorySubtitle       := "> Tier 0 (Frozen at 1.0 · Pure Kernel-Proved) — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bridge"
  , theoryIntro          := "This document defines the **pure continuous mathematical essence** of OGMR. Laws over linearly ordered fields hold under their stated hypotheses, including existence of the trajectories being compared. Section 5 then establishes exact sampling and quantitative convergence bounds for discrete tick simulation.\n\nFor surface graph validation, Core IR lowering, operational channel roles (`IN` / `OUT(concept)` / `OUT(NONE)`), and world-adapter design patterns, see [runtime.md](runtime.md)."
  , theoryScopeNote      := "> **Minimal Mathematical Primitives (Pure Kernel-Proved)**: At the pure theory layer, OGMR consists solely of two irreducible primitives — the **Conservative Transport Conduit** (Skorokhod capacity reflection + arbitrage-free Lexicon conversion) and the **Open-System 3-Exit Boundary Operator** (external flux injection and 3-exit conservative partition). Surface flow graphs, operational channel taxonomy (`IN`, `OUT(concept)`, `OUT(NONE)`, `StreamKey`, `Stage 0..3`), and authoring conveniences (`Pattern`, `Composition`, `Import`) strictly live in downstream tiers."
  , theorySec1Heading    := "1. Closed Measure Lexicon and Lyapunov Valuation Theory"
  , theorySec1Intro      := "A closed Lexicon defines scalar measures, parameter ranges, and directed conversion edges. The no-arbitrage characterization guarantees that total Lyapunov value never increases (output plus waste ≤ input). Canonical tie-breaking selects a unique optimal route."
  , theorySec2Heading    := "2. Continuous Conservative Transport Conduit (Skorokhod Reflection)"
  , theorySec2Intro      := "For arbitrary linearly ordered fields, Skorokhod uniqueness and capacity monotonicity assume solutions exist. Existence for arbitrary admissible inflow uses completeness, as on ℝ. Finite step inputs and piecewise-constant rates with finitely many changes admit direct constructions over the field. The constant-inflow solution is given below."
  , theorySec3Heading    := "3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics"
  , theorySec3Intro      := "Powered by the axiomatized continuous exponential semigroup `ExpSemigroup`, continuous LIF accumulators obey exact conservation, semigroup composition, the steady-state anti-spam ceiling $I / \\gamma$, and exact first-passage threshold splitting at $\\tau_0$."
  , theorySec4Heading    := "4. Open-System 3-Exit Boundary Operator and Global Thermodynamic Law"
  , theorySec4Intro      := "Every external boundary interaction follows the unified 3-exit partition and sealed-buffer continuity law. Combined with any arbitrage-free Lexicon valuation, this yields the continuous global first-and-second thermodynamic law across the entire open network."
  , theorySec5Heading    := "5. Continuous-to-Discrete Exactness and Convergence Bridge"
  , theorySec5Intro      := "The bridge theorems below formally relate discrete tick simulation ($\\Delta\\tau \\ge 0$) to the continuous core: exact Refill-Then-Slice sampling, time-varying inflow sandwich bounds, positive-real monotone Padé `[0/3]` damping with 0 < R(x) ≤ 1 and R(x) → 0 as x → ∞, fourth-order local one-step error O(x⁴) (third-order global for constant coefficients over a fixed real time interval), and $O(\\Delta\\tau)$ mid-flight collision-close bounds."
  -- 3. spec/runtime.md
  , runtimeTitle         := s!"OGMR Operational Runtime and World-Adapter Guide (v{OGMR.AbiSpec.versionString})"
  , runtimeSubtitle      := "> Tier 1 (Highly Stable · Pure Kernel-Proved) — Discrete Execution Model, Channel Roles, Universal Runtime Proofs, and Illustrative Scenarios"
  , runtimeIntro         := "This guide is written for **world designers, adapter authors, and runtime users**. It explains how the continuous core of [theory.md](theory.md) operates on finite discrete ticks $\\Delta\\tau$, and describes operational conventions. Kernel-checked `@[ogmr_prop]` theorems establish the displayed propositions under their hypotheses. The prose explains the specification and the audit checks theorem references and dependencies. Runtime coverage is limited to the formal statements. Section 5 provides seven non-normative illustrative walkthroughs.\n\nFor the language-agnostic abstract interface and extension rules, see [interface.md](interface.md); for the concrete native binary ABI binding, see [c-api.md](c-api.md)."
  , runtimeSec1Heading   := "1. Operational Mental Model and Theory-to-Runtime Correspondence"
  , runtimeSec1Intro     := "Real simulations advance in finite ticks $\\Delta\\tau$ where world events (hits, shatters, cancellations) arrive on frame boundaries. To make world integration intuitive and transparent about discrete approximations, the runtime unfolds the two mathematical primitives of Tier 0 into concrete channel roles and a deterministic four-stage pipeline."
  , runtimeDiagram       := "```text\n        ┌── Host World W\n        │\n        │  Stage 1: IN Supply (0 <= amt <= B_eff * dTau)\n        ▼\n  ┌ ··▶ ├── Core IR (.router / .lif / .worldOut)\n  ·     │\n  ·     ├── End of Stage 2 (coalesced <= 1/tick) · OUT(NONE)\n  ·     │     └──▶ Unrefusable Dissipation Sink (heat, sparks, overflow, refund)\n  ·     │\n  ·     └── Stage 2: Causal Wave · OUT(concept)\n  ·           └──▶ World Actions / Reversible Modulations (open / step / match / close)\n  ·                 │\n  └·················┘  1-bit Wake (settled in Stage 0 of next tick, dTau = 0)\n```"
  , runtimeCorrHeading   := "1.1 Continuous Theory to Discrete Runtime Correspondence"
  , colContPrim          := "Tier 0 Continuous Primitive"
  , colRuntimeReal       := "Tier 1 Operational Realization"
  , colExactDev          := "Exactness vs Discretization Behavior"
  , runtimeSec2Heading   := "2. Surface Flow Graph Validation, Core IR Lowering, and Topological Bandwidth"
  , runtimeSec2Intro     := "Compilation validates pure portless multigraphs $G = (V, E)$ for bandwidth positivity, parameter arity, bound-measure agreement, and zero-latency cycle contraction, lowers them deterministically into a 3-variant Core IR, and derives canonical automatic entry order (isomorphism-equivariant when entry signatures are distinct) and transitive unit-consistent topological bottleneck bandwidths."
  , runtimeSec3Heading   := "3. Operational Channel Roles and World-Adapter Collaboration"
  , runtimeSec3Intro     := "For practical world integration, every boundary channel belongs to one of three clear operational roles: `IN` supply channels, `OUT(concept)` world-action channels, or unrefusable terminal `OUT(NONE)` dissipation sinks. Adapters remain completely graph-orthogonal and act solely on local channel metadata."
  , runtimeRolesHeading  := "3.1 Three Operational Boundary Channel Roles"
  , colChannelRole       := "Channel Role"
  , colLifecycleSem      := "Lifecycle & Responsibility"
  , colAdapterAuth       := "Adapter Authority"
  , runtimeSec4Heading   := "4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle"
  , runtimeSec4Intro     := "Each tick advances an active Run through wakes, inflows, cascades, channel transfers and termination. A carried token's remaining time is capped at the new tick duration, and its active span is capped at that remaining time. Ready LIF nodes fire before pending tokens consume activation fuel.\n\nIn `EXACT_SUBSTEP`, a continuous token is active on `[tickDt - remDt, tickDt - remDt + spanDt]`. An impulse has zero span. The earliest eligible event has the largest remaining time. Events include subthreshold impulses, crossings, and boundaries where an input starts or ends. Ties favor nodes without a strictly upstream pending token, then direct events over passive boundaries.\n\nA pipe stores the weighted loci during refill. It calls `mergeLoci` once only when discharge is positive (`dq > 0`) and at least two entries have positive weights. OUT relays preserve each discharge interval for FLOW. MATCH and REST preserve the same intervals while open and when a stream closes with no backlog. A finite relay that starts a tick with stream balance `Q > 0`, bandwidth `b > 0` and no new arrivals serves `[0, min(tickDt, Q/b)]`. If the stream drains early, all three exits start at the tick boundary. A closing finite relay that flushes a remaining balance or an impulse timestamps MATCH and REST at the end of the final discharge interval. For continuous MATCH and REST spills, terminal `dTau` is the total active discharge time, excluding gaps, even on closure. The remaining window at closure schedules downstream tokens.\n\nIf `openChannel` rejects an OUT immediately, the adapter receives `closeChannel` before any spill and no concept step. REST keeps the incoming stream interval clipped to the available window. A positive unallocated continuous remainder opens or reuses a persistent `OUT(NONE)` channel for the same node, stream origin and measure. The tick flush uses the clipped active span, taking the maximum across coalesced feeds. A routed impulse has zero span. Its positive terminal remainder emits `openCh`, `stepCh` with `dTau = avail0`, and `closeCh(.depleted)` immediately.\n\nA zero-time refusal marks the action node. When a zero-time settlement consumes nothing and MATCH has positive output, every positive FLOW, MATCH and REST share carries the prior visits plus the action node paired with each of three loci, deduplicated. These are the pre-open incoming locus before `openChannel` can replace it, the pre-step channel locus and the post-step final locus. Refilling an empty channel refreshes the incoming locus. A return to a marked node or a previously visited node and locus spills to `OUT(NONE)`. Different nodes or new loci can still make progress. Fresh and returning tokens stay separate through accumulation, with a shared crossing time for simultaneous streams. Returning histories combine by union. Positive fresh charge permits a retry, and draining a node clears its history. A positive clean refill also permits a fresh attempt.\n\nDuring a positive decay interval, `decayVisit` applies the model loss `rawDelta` to a charged, subthreshold leaky LIF whenever `upstreamLiveFor` holds. With no live upstream supply and a positive relative cutoff, a remainder below the cutoff triggers a full flush."
  , runtimeSec5Heading   := "5. Non-Normative Illustrative World-Modeling Walkthroughs"
  , runtimeSec5Intro     := "Seven machine-checked end-to-end walkthroughs illustrate idiomatic world modeling in OGMR — from multi-measure conversion and ballistic carriers to dormant escrow, reversible shields, and coincidence gates."
  , runtimeScenariosNote := "> **Non-Normative Illustrative Examples**: The seven scenarios in this section are strictly pedagogical walkthroughs and NEVER serve as sole backing for any normative requirement. Each concrete scenario outcome in Section 5.1 is proved directly by the corresponding `Examples.lean` theorems below, while the rightmost column cross-references related universal Tier 0–1 theorems from Sections 1–4 (audited by `SpecGen` for module provenance, tier cap, and axiom purity)."
  , runtimePatternsHead  := "5.1 Illustrative Walkthroughs and Related Universal Theorems"
  , colPatternName       := "Walkthrough"
  , colCoreMech          := "Graph & Channel Mechanism"
  , colVerifiedOut       := "Scenario Outcome (Proved in `Examples.lean`)"
  , colIllustratesThms   := "Related Universal Theorems Illustrated"
  -- 4. spec/interface.md
  , ifaceTitle           := s!"OGMR Abstract Interface and Extension Specification (v{OGMR.AbiSpec.versionString})"
  , ifaceSubtitle        := "> Tier 2 (Language-Agnostic Interface · Audited Host TCB) — Object Model, Authoring Abstractions, Callback Firewall, and Extension Rules"
  , ifaceIntro           := "This document specifies the **language-agnostic** OGMR interface contract guiding concrete host-language bindings and future convenience/extension APIs, paired with an explicit CompCert-style inventory of all host-boundary TCB obligations.\n\nFor the authoritative reference native binary ABI projection, see [c-api.md](c-api.md)."
  , ifaceSec1Heading     := "1. Core Minimal Interface, Authoring Extensions, and Non-Core Profiles"
  , ifaceSec1Intro       := "Authoring conveniences such as `Pattern`, `Composition`, `LexiconImport`, and future ergonomic helpers do not exist in pure continuous flow theory. This section separates the minimal Core Interface from verified authoring extensions, admission rules for future sugar, and deferred non-core profiles (JSON interchange and read-only inspection queries)."
  , colProfileClass      := "Interface Profile"
  , colProfileScope      := "Capabilities"
  , colProfileStatus     := "Stability & Lean Verification Requirement"
  , ifaceSec2Heading     := "2. Abstract Object Model, Ownership, and Multi-Run Isolation"
  , ifaceSec2ObjectsHead := "2.1 Abstract Object Taxonomy and Concurrency"
  , colObjName           := "Abstract Object"
  , colObjTier           := "Profile"
  , colObjOwner          := "Lifetime & Concurrency Semantics"
  , ifaceSec2FormalHead  := "2.2 Formal Object Model and Multi-Run Isolation Contracts"
  , ifaceSec3Heading     := "3. Authoring Abstractions and Extension Lowering Soundness"
  , ifaceSec3Intro       := "Authoring abstractions must lower losslessly without exposing origin IDs. `compileExtension clex lowerExt ext` returns `some cg` if and only if there is a graph `g` with `lowerExt ext = some g`, `validateGraph clex g = true` and `cg = lowerGraph clex g`. Successful compilation preserves the core graph and execution invariants. Extensions with the same lowering produce identical trajectories under the same schedule."
  , ifaceSec4Heading     := "4. Abstract Statuses, Callback Firewall, and Numeric Sanitization"
  , ifaceSec4Intro       := "Every language binding exposing Adapter callbacks MUST enforce these abstract status codes, per-Run non-reentrancy guards, scoped callback permissions, the unrefusable `OUT(NONE)` firewall, and numeric sanitization."
  , ifaceSec4StatusHead  := "4.1 Language-Agnostic Status Outcomes"
  , ifaceSec4MatrixHead  := "4.2 Scoped Callback Action Permission Matrix"
  , ifaceSec4FirewallHead := "4.3 Numeric Sanitization and Diagnostic Event Firewall"
  , ifaceSec4FormalHead  := "4.4 Formal Non-Reentrancy and Firewall Theorems"
  , ifaceSec5Heading     := "5. Language Binding Projection Rules"
  , ifaceSec5Body        := "Every concrete host-language binding MUST satisfy four projection rules:\n\n1. **Faithful Core Projection**: Preserve zero-callback `Run.Create`/`Release`, first-class arena-owned `Channel` identity, per-Run non-reentrancy, and all 8 abstract status outcomes;\n2. **Strict Graph Orthogonality**: Never expose `Pattern` instance IDs, node IDs, or internal graph topology inside Adapter callbacks;\n3. **Prove Before Extending**: Any new authoring builder, domain sugar, or loader MUST first prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before exposing public APIs;\n4. **Reference Binding**: See [c-api.md](c-api.md) for the authoritative reference native binary ABI projection. JSON interchange helpers and read-only Lexicon/Graph inspection queries remain deferred non-core profiles to be formalized in Lean once the Core stabilizes."
  , ifaceSec6TcbHeading  := "6. Audited Host-Interface TCB Boundary Inventory"
  -- 5. spec/c-api.md
  , capiTitle            := s!"OGMR C11 Surface API & Binary ABI Specification (v{OGMR.AbiSpec.versionString})"
  , capiSubtitle         := "> Tier 3 (C11 Binding Projection · Audited ABI/Host TCB) — Authoritative `native/include/ogmr/ogmr.h` Contract and Verified 64-Bit ABI"
  , capiIntro            := s!"This document is the authoritative mechanical projection of [interface.md](interface.md) onto the C11 header [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v{OGMR.AbiSpec.versionString}`), specifying all {opaqueHandles.length} opaque handles, {valueIds.length} value IDs, C11 firewall mappings, {allEnums.length} fixed-width 4-byte enumerations, {allStructs.length} verified 64-bit standard-layout structs, and all {allFunctions.length} core exported functions.\n\nSee [theory.md](theory.md) for continuous mathematics, [runtime.md](runtime.md) for world-adapter semantics, and [interface.md](interface.md) for language-agnostic interface and isolation proofs."
  , capiVerifFunctions   := "Exported C11 Functions"
  , capiVerifHandles     := "Opaque Handles / Value IDs"
  , capiVerifEnums       := "Fixed-Width 4-Byte Enums (`*_FORCE32`)"
  , capiVerifStructs     := "Standard-Layout Structs (64-Bit Layouts Proved)"
  , capiSec1Heading      := "1. Header Conventions, General ABI Contracts, and Custom Allocator"
  , capiSec1HeaderBody   := s!"- **Version Macros**: `OGMR_VERSION_MAJOR = {versionMajor}` and `OGMR_VERSION_MINOR = {versionMinor}` are locked by Gate 3A `_Static_assert` to spec baseline `v{specVersionString}`; `OGMR_VERSION_PATCH` is an independent 12-bit (`0..4095`) native implementation patch counter (starting at `0`) that advances for bug fixes and optimizations without modifying `formal/`;\n- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`;\n- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`."
  , capiSec1GeneralHead  := "1.1 General ABI Contracts"
  , capiSec1AllocHead    := "1.2 Custom Memory Allocator Contract (`OgmrAllocator`)"
  , capiSec2Heading      := "2. Opaque Handle and Value Identifier Mapping"
  , capiSec2HandlesHead  := s!"2.1 Opaque Pointer Handles ({opaqueHandles.length})"
  , capiSec2ValueIdsHead := s!"2.2 Value Identifier Types ({valueIds.length})"
  , capiSec3Heading      := "3. C11 Scoped Callback Matrix and IEEE-754 Firewall Mapping"
  , capiSec3Intro        := "The tables below are mechanically projected from [interface.md](interface.md) §4 onto exact C11 function names and `OgmrDiagnosticCode` enumerators (see [interface.md](interface.md) §4.4 for the formal non-reentrancy and sink firewall theorems)."
  , capiSec3MatrixHead   := "3.1 C11 Scoped Callback Context Validity Matrix"
  , capiSec3FirewallHead := "3.2 C11 IEEE-754 Sanitization and Diagnostic Firewall"
  , capiSec4Heading      := s!"4. Authoritative Enumerations ({allEnums.length} `*_FORCE32` 4-Byte Enums)"
  , capiSec4Intro        := "Every enumeration includes a `0x7FFFFFFF` sentinel enumerator forcing a fixed 4-byte (`sizeof == 4`) representation across C11/C++ ABIs."
  , capiSec5Heading      := s!"5. Standard-Layout Structures and Verified 64-Bit Binary ABI ({allStructs.length} Structs)"
  , capiSec5Intro        := s!"All {allStructs.length} public structs use C11 standard layout with zero hidden dependencies. Every `sizeof`, `alignof`, padding count, and per-field `offsetof` below is computed by the Lean 4 kernel and cross-checked against `ogmr.h` via C11 `_Static_assert` on 64-bit LP64/LLP64 targets."
  , capiSec5SummaryHead  := "5.1 64-Bit Layout Summary"
  , capiSec5DetailHead   := "5.2 Per-Structure Field & Offset Reference"
  , capiSec6Heading      := s!"6. Complete Core Exported Function Reference ({allFunctions.length} Functions)"
  , capiSec6Intro        := s!"Exact C11 prototypes, parameter preconditions, behavioral contracts, `OgmrStatus` matrices, and formal/TCB backing for all {allFunctions.length} core exported functions in `ogmr.h` (read-only reflection/symbol queries and JSON helpers remain deferred non-core profiles)."
  , capiSec7Heading      := "7. Minimal Complete C11 Usage Sketch"
  , capiSec7Intro        := "A minimal self-contained C11 example demonstrating context creation, lexicon registration, two-node graph compilation, a single-pulse step loop, and ordered resource cleanup."
  , capiSec8TcbHeading   := "8. Audited C11 Binding TCB Boundary Inventory"
  -- Table column headers & labels
  , colHandle            := "Handle Type"
  , colCategory          := "Category"
  , colRole              := "Role & Lifetime"
  , colType              := "Type"
  , colUnderlying        := "Underlying C Type"
  , colAction            := "Abstract Action"
  , colFunction          := "Function"
  , colInCh              := "`IN` Channel"
  , colOutConcept        := "`OUT(concept)` Channel"
  , colOutNone           := "Terminal `OUT(NONE)`"
  , colOutOfScope        := "Out of Scope"
  , colSource            := "External Input Source"
  , colInvalidInput      := "Out-of-Range / Invalid Input"
  , colCoreAction        := "Mandatory Core Action"
  , colDiagEvent         := "Diagnostic Event"
  , colDiagCode          := "C11 Diagnostic Code"
  , colEnumerator        := "Enumerator"
  , colValue             := "Integer Value"
  , colSemantics         := "Normative Semantics"
  , colStruct            := "Structure"
  , colSize64            := "`sizeof` (64-bit)"
  , colAlign64           := "`alignof`"
  , colPadding           := "Padding"
  , colPurpose           := "Purpose"
  , colOffset            := "`offsetof`"
  , colField             := "Field"
  , colCType             := "C11 Type"
  , colBytes             := "Bytes"
  , colDescription       := "Description"
  , lblPreconditions     := "**Preconditions**"
  , lblStatusMatrix      := "**Status Matrix**"
  , colStatus            := "Status"
  , colCondition         := "Condition"
  , lblNoStatusReturn    := "**Return**: Non-`OgmrStatus` function (see prototype and description above)."
  }

/-! ## 6. Shared Rendering Helpers -/

private structure AuditStats where
  defAnchorCount     : Nat
  unitAnchorCount    : Nat
  propThmCount       : Nat
  exampleCount       : Nat
  theoryDeclCount    : Nat
  runtimeDeclCount   : Nat
  interfaceDeclCount : Nat
  tcbTier2Count      : Nat
  tcbTier3Count      : Nat
  publicUserThms     : Nat
  totalUserThms      : Nat
  axiomsUsed         : List String

private def isDroppedSlugPunct (cp : Nat) : Bool :=
  cp == 0x2014 || cp == 0x2013 || cp == 0xFF1A || cp == 0xFF08 ||
  cp == 0xFF09 || cp == 0x3001 || cp == 0x2194 || cp == 0x00B7

private def gfmSlug (heading : String) : String :=
  let cleaned := heading.toList.filterMap fun c =>
    if c == ' ' then some '-'
    else if c.isAlphanum || c == '-' || c == '_' || c.toNat ≥ 0x80 then
      if isDroppedSlugPunct c.toNat then none
      else some c.toLower
    else none
  String.ofList cleaned

private def formatHexOrDec (v : Nat) : String :=
  if v == 0x7FFFFFFF then "`0x7FFFFFFF`" else s!"`{v}`"

private def kindLabel (ui : SpecDocStrings) : String → String
  | "class"     => ui.kindClass
  | "structure" => ui.kindStructure
  | "inductive" => ui.kindInductive
  | "theorem"   => ui.kindTheorem
  | _           => ui.kindDef

private def formatAxioms (ui : SpecDocStrings) (axs : List String) : String :=
  if axs.isEmpty then ui.verifAxiomsNone
  else String.intercalate ", " (axs.map fun a => s!"`{a}`")

private def shortThmName (nm : Name) : String :=
  match nm with
  | .str _ s => s
  | _ => nm.toString

private def formatBackingInline (ui : SpecDocStrings) (isZh : Bool) (refs : List BackingRef) : String :=
  let provenNames := refs.filterMap fun
    | .proven nm => some s!"`{shortThmName nm}`"
    | .tcb _ _   => none
  let tcbLabels := refs.filterMap fun
    | .proven _      => none
    | .tcb gate obl  =>
      let gLbl := if isZh then tcbGateLabelZh gate else gate.labelEn
      let oLbl := if isZh then (tcbObligationZh obl).getD obl else obl
      some s!"{gLbl}: {oLbl}"
  let parts : List String :=
    (if provenNames.isEmpty then [] else [s!"{ui.lblProvenBy}{ui.colonSep}{String.intercalate ", " provenNames}"]) ++
    (if tcbLabels.isEmpty then [] else [s!"{ui.lblAuditedTcb}{ui.colonSep}{String.intercalate "; " tcbLabels}"])
  String.intercalate " · " parts

private def formatBackingCompact (ui : SpecDocStrings) (isZh : Bool) (refs : List BackingRef) : String :=
  let provenNames := refs.filterMap fun
    | .proven nm => some s!"`{shortThmName nm}`"
    | .tcb _ _   => none
  let gates := refs.foldl (init := ([] : List TcbGate)) fun acc r =>
    match r with
    | .tcb g _ => if acc.contains g then acc else acc ++ [g]
    | .proven _ => acc
  let gateStrs := gates.map fun g =>
    ui.fmtTcbGateTag (if isZh then tcbGateLabelZh g else g.labelEn)
  String.intercalate "; " (provenNames ++ gateStrs)

private def formatBackingZeroTcb (label : String) (refs : List BackingRef) : IO String := do
  if refs.isEmpty then
    throw <| IO.userError s!"ZERO-TCB RENDER FAILURE: empty backing list on `{label}`!"
  let mut provenNames : List String := []
  for r in refs do
    match r with
    | .proven nm => provenNames := provenNames ++ [s!"`{shortThmName nm}`"]
    | .tcb gate obl =>
      throw <| IO.userError s!"ZERO-TCB RENDER VIOLATION in Tier 0/1 on `{label}`: attempted to emit TCB ({repr gate}, {obl})!"
  return String.intercalate "; " provenNames

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def extractIdentWords (s : String) : List String := Id.run do
  let mut words : List String := []
  let mut cur : List Char := []
  for c in s.toList do
    if isIdentChar c then
      cur := c :: cur
    else if !cur.isEmpty then
      words := String.ofList cur.reverse :: words
      cur := []
  if !cur.isEmpty then
    words := String.ofList cur.reverse :: words
  return words.reverse

private def isForbiddenC11Word (w : String) : Bool :=
  w == "C11" || w == "_Static_assert" || w == "uint32_t" || w == "uint64_t" ||
  w == "int32_t" || w == "int64_t" || w == "uint16_t" || w == "int16_t" ||
  w == "uint8_t" || w == "int8_t" || w == "size_t" || w == "ptrdiff_t" || w == "uintptr_t" ||
  w == "SIZE_MAX" || w == "UINT32_MAX" || w == "INT32_MAX" || w == "UINT64_MAX" || w == "INT64_MAX" ||
  w == "offsetof" || w == "alignof" || w == "sizeof" || w == "max_align_t" ||
  w == "FORCE32" || w == "dllexport" || w == "dllimport" || w == "__declspec" || w == "__cdecl" ||
  w.endsWith "_FORCE32" ||
  w.startsWith "OGMR_" ||
  (w.startsWith "Ogmr" && ((w.toList.drop 4).head?.map Char.isUpper |>.getD false)) ||
  (w.startsWith "ogmr" && ((w.toList.drop 4).head?.map Char.isUpper |>.getD false))

private def assertNoC11AbiLeakage (docName : String) (content : String) : IO Unit := do
  for w in extractIdentWords content do
    if isForbiddenC11Word w then
      throw <| IO.userError s!"POST-RENDER C11/ABI LEAKAGE in `{docName}`: forbidden identifier `{w}` detected!"

private def assertZeroTcbTierDoc (docName : String) (content : String) : IO Unit := do
  let lc := content.toLower
  let explicitForbidden :=
    ["gate 3a", "gate 4", "host conformance", "host obligation", "trusted computing base",
     "trusted to enforce", "binding must be trusted", "host binding", "native binding", "c11 binding",
     "embedding implementation", "host implementation", "callback stack", "binding layer",
     "abi obligation", "host runtime"] ++
    zeroTcbForbiddenTokensZh.map String.toLower
  for tok in explicitForbidden do
    if hasSubstr lc tok then
      throw <| IO.userError s!"POST-RENDER ZERO-TCB VIOLATION in `{docName}`: forbidden token `{tok}` detected!"
  -- Unconditional full-document case-insensitive rejection of any `tcb` substring (zero allowlists, zero replacements)
  if hasSubstr lc "tcb" then
    throw <| IO.userError s!"POST-RENDER ZERO-TCB VIOLATION in `{docName}`: forbidden `TCB` mention detected!"

private def assertCommonDocPurity (docName : String) (content : String) : IO Unit := do
  for tok in ["_hyg", "```mermaid", "ogmrLexiconFind"] do
    if hasSubstr content tok then
      throw <| IO.userError s!"POST-RENDER PURITY VIOLATION in `{docName}`: forbidden token `{tok}` detected!"
  for c in content.toList do
    if c.toNat == 0x271D || c.toNat == 0x2020 then
      throw <| IO.userError s!"POST-RENDER PURITY VIOLATION in `{docName}`: hygienic cross/dagger marker detected!"
  for w in extractIdentWords content do
    if w == "ogmr_spec" then
      throw <| IO.userError s!"POST-RENDER PURITY VIOLATION in `{docName}`: legacy `ogmr_spec` token detected!"

private def formatScopeList (ui : SpecDocStrings) (scopes : List String) : String :=
  if scopes.length ≤ 4 then
    String.intercalate ", " (scopes.map fun s => s!"`{s}`")
  else
    let head3 := String.intercalate ", " ((scopes.take 3).map fun s => s!"`{s}`")
    ui.fmtScopeOverflow head3 scopes.length

private def escapeMdPipes (s : String) : String :=
  s.replace "|" "\\|"

private def renderTcbTable (ui : SpecDocStrings) (isZh : Bool) (entries : List TcbInventoryEntry) : List String :=
  let rows := entries.map fun e =>
    let obl := escapeMdPipes (if isZh then (tcbObligationZh e.obligation).getD e.obligation else e.obligation)
    let gate := escapeMdPipes (if isZh then tcbGateLabelZh e.gate else e.gate.labelEn)
    s!"| {escapeMdPipes (formatScopeList ui e.scopes)} | {obl} | {gate} |"
  [ s!"| {ui.tcbColScope} | {ui.tcbColObligation} | {ui.tcbColGate} |",
    "|---|---|---|"
  ] ++ rows

private def renderUnitBlock (ui : SpecDocStrings) (isZh : Bool) (headingPrefix : String) (u : ReflectedUnit) : String :=
  let (title, body) :=
    if isZh then (declZh u.name.toString).getD (u.entry.title, u.docEn)
    else (u.entry.title, u.docEn)
  let kLbl := kindLabel ui u.kindKey
  let propBullets : List String :=
    if u.props.isEmpty then []
    else
      let items := u.props.map fun p =>
        let (pTitle, pBody) :=
          if isZh then (declZh p.name.toString).getD (p.entry.title, p.docEn)
          else (p.entry.title, p.docEn)
        s!"- **{pTitle}** (`{p.name}`){ui.colonSep}{pBody}"
      ["", ui.lblVerifiedProps, ""] ++ items
  let summaryLine := match u.kind with
    | .defAnchor     => ui.fmtDetailsDef kLbl u.name.toString u.props.length
    | .unitAnchor    => ui.fmtDetailsUnit u.name.toString u.props.length
    | .exampleAnchor => ui.fmtDetailsExample kLbl u.name.toString
  let formalSnippets : List String :=
    [ "```lean", u.formalSrc, "```" ] ++
    (u.props.flatMap fun p => [ "", "```lean", p.formalSrc, "```" ])
  let bodyLine := match u.kind with
    | .unitAnchor => s!"{body}\n\n*{ui.lblMainTheorem}{ui.colonSep}`{u.name}`*"
    | _           => body
  joinLines ([
    s!"{headingPrefix} {title}",
    "",
    bodyLine
  ] ++ propBullets ++ [
    "",
    "<details>",
    s!"<summary>{summaryLine}</summary>",
    ""
  ] ++ formalSnippets ++ [
    "",
    "</details>",
    ""
  ])

private def renderZoneUnits (ui : SpecDocStrings) (isZh : Bool) (headingPrefix : String) (units : List ReflectedUnit) : String :=
  joinLines (units.map (renderUnitBlock ui isZh headingPrefix))

/-! ## 7. Document 1: `spec/README.md` & `spec/README.zh-CN.md` -/

private def emitReadmeDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats)
    (tcbTier2 tcbTier3 : List TcbInventoryEntry) : String :=
  let tierRows : List String := stabilityTiers.map fun r =>
    let (badge, doc, aud, pol) :=
      if isZh then (stabilityTierZh r.key).getD (r.tierBadge, r.document, r.audience, r.freezePolicy)
      else (r.tierBadge, r.document, r.audience, r.freezePolicy)
    let fname := doc.replace "`" ""
    s!"| {badge} | [{fname}]({fname}) | {aud} | {pol} |"
  let verRows : List String := versioningPolicyRows.map fun r =>
    let (trk, fmt, rule, coup) :=
      if isZh then (versioningTrackZh r.key).getD (r.track, r.format, r.incrementRule, r.crossLayer)
      else (r.track, r.format, r.incrementRule, r.crossLayer)
    s!"| **{trk}** | {fmt} | {rule} | {coup} |"
  -- Merge unique TCB obligations across Tier 2 + Tier 3 for the overview table
  let mergedTcb := (tcbTier2 ++ tcbTier3).foldl (init := ([] : List TcbInventoryEntry)) fun acc e =>
    e.scopes.foldl (fun a sc => addTcbEntry a sc e.gate e.obligation) acc
  joinLines ([
    s!"# {ui.readmeTitle}",
    "",
    ui.readmeSubtitle,
    "",
    ui.readmeIntro,
    "",
    s!"## {ui.readmeMapHeading}",
    "",
    ui.readmeDiagram,
    "",
    s!"## {ui.readmeTiersHeading}",
    "",
    s!"| {ui.colTier} | {ui.colDocument} | {ui.colAudience} | {ui.colFreezePolicy} |",
    "|---|---|---|---|"
  ] ++ tierRows ++ [
    "",
    s!"## {ui.readmeVerHeading}",
    "",
    ui.readmeVerIntro,
    "",
    s!"| {ui.colVerTrack} | {ui.colVerFormat} | {ui.colVerRule} | {ui.colVerCoupling} |",
    "|---|---|---|---|"
  ] ++ verRows ++ [
    "",
    ui.readmeVerMilestone,
    "",
    s!"## {ui.verifHeading}",
    "",
    s!"| {ui.verifColMetric} | {ui.verifColValue} |",
    "|---|---|",
    s!"| {ui.verifSpecUnits} | {ui.fmtSpecUnitsSummary stats.defAnchorCount stats.unitAnchorCount stats.propThmCount stats.exampleCount} |",
    s!"| {ui.verifTierBreakdown} | {ui.fmtTierBreakdown stats.theoryDeclCount stats.runtimeDeclCount stats.interfaceDeclCount stats.exampleCount} |",
    s!"| {ui.verifTcbBreakdown} | {ui.fmtTcbBreakdown stats.tcbTier2Count stats.tcbTier3Count} |",
    s!"| {ui.verifUserThms} | `{stats.publicUserThms}` / `{stats.totalUserThms}` |",
    s!"| {ui.verifAxioms} | {formatAxioms ui stats.axiomsUsed} |",
    s!"| {ui.verifAbiCheck} | {ui.verifAbiCheckVal} |",
    "",
    s!"## {ui.tcbHeading}",
    "",
    ui.tcbZeroTier01Note,
    ""
  ] ++ renderTcbTable ui isZh mergedTcb ++ [
    "",
    s!"## {ui.readmeNonCoreHeading}",
    "",
    ui.readmeNonCoreBody,
    "",
    "---",
    "",
    s!"*{ui.autoGenFooter}*",
    ""
  ])

/-! ## 8. Document 2: `spec/theory.md` & `spec/theory.zh-CN.md` (Tier 0 — Zero TCB) -/

private def emitTheoryDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedUnit) : String :=
  joinLines [
    s!"# {ui.theoryTitle}",
    "",
    ui.theorySubtitle,
    "",
    ui.theoryIntro,
    "",
    ui.theoryScopeNote,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.theorySec1Heading}](#{gfmSlug ui.theorySec1Heading})",
    s!"- [{ui.theorySec2Heading}](#{gfmSlug ui.theorySec2Heading})",
    s!"- [{ui.theorySec3Heading}](#{gfmSlug ui.theorySec3Heading})",
    s!"- [{ui.theorySec4Heading}](#{gfmSlug ui.theorySec4Heading})",
    s!"- [{ui.theorySec5Heading}](#{gfmSlug ui.theorySec5Heading})",
    "",
    "---",
    "",
    s!"## {ui.theorySec1Heading}",
    "",
    ui.theorySec1Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .theoryLexicon),
    "---",
    "",
    s!"## {ui.theorySec2Heading}",
    "",
    ui.theorySec2Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .theoryConduit),
    "---",
    "",
    s!"## {ui.theorySec3Heading}",
    "",
    ui.theorySec3Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .theoryLif),
    "---",
    "",
    s!"## {ui.theorySec4Heading}",
    "",
    ui.theorySec4Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .theoryBoundary),
    "---",
    "",
    s!"## {ui.theorySec5Heading}",
    "",
    ui.theorySec5Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .theoryBridge),
    "---",
    "",
    s!"*{ui.fmtFooterWithAxioms (formatAxioms ui stats.axiomsUsed)}*",
    ""
  ]

/-! ## 9. Document 3: `spec/runtime.md` & `spec/runtime.zh-CN.md` (Tier 1 — Zero TCB) -/

private def emitRuntimeDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedUnit) : IO String := do
  let mut corrRows : List String := []
  for r in theoryToRuntimeTable do
    let (p, real, ex) := if isZh then (theoryToRuntimeZh r.key).getD (r.continuousPrimitive, r.runtimeRealization, r.exactnessAndDev)
                         else (r.continuousPrimitive, r.runtimeRealization, r.exactnessAndDev)
    let backingStr ← formatBackingZeroTcb s!"theoryToRuntimeTable.{r.key}" r.backing
    corrRows := corrRows ++ [s!"| {p} | {real} | {ex} | {backingStr} |"]
  let mut roleRows : List String := []
  for r in operationalChannelRoles do
    let (role, sem, auth) := if isZh then (operationalRoleZh r.key).getD (r.channelRole, r.lifecycleAndSemantics, r.adapterAuthority)
                             else (r.channelRole, r.lifecycleAndSemantics, r.adapterAuthority)
    let backingStr ← formatBackingZeroTcb s!"operationalChannelRoles.{r.key}" r.backing
    roleRows := roleRows ++ [s!"| {role} | {sem} | {auth} | {backingStr} |"]
  let patRows : List String := worldPatternCards.map fun r =>
    let (nm, mech, out) := if isZh then (worldPatternCardZh r.key).getD (r.patternName, r.coreMechanism, r.verifiedOutcome)
                           else (r.patternName, r.coreMechanism, r.verifiedOutcome)
    let thms := String.intercalate ", " (r.illustrates.map fun nm => s!"`{shortThmName nm}`")
    s!"| **{nm}** | {mech} | {out} | {thms} |"
  return joinLines ([
    s!"# {ui.runtimeTitle}",
    "",
    ui.runtimeSubtitle,
    "",
    ui.runtimeIntro,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.runtimeSec1Heading}](#{gfmSlug ui.runtimeSec1Heading})",
    s!"- [{ui.runtimeSec2Heading}](#{gfmSlug ui.runtimeSec2Heading})",
    s!"- [{ui.runtimeSec3Heading}](#{gfmSlug ui.runtimeSec3Heading})",
    s!"- [{ui.runtimeSec4Heading}](#{gfmSlug ui.runtimeSec4Heading})",
    s!"- [{ui.runtimeSec5Heading}](#{gfmSlug ui.runtimeSec5Heading})",
    "",
    "---",
    "",
    s!"## {ui.runtimeSec1Heading}",
    "",
    ui.runtimeSec1Intro,
    "",
    ui.runtimeDiagram,
    "",
    s!"### {ui.runtimeCorrHeading}",
    "",
    s!"| {ui.colContPrim} | {ui.colRuntimeReal} | {ui.colExactDev} | {ui.colFormalBacking} |",
    "|---|---|---|---|"
  ] ++ corrRows ++ [
    "",
    "---",
    "",
    s!"## {ui.runtimeSec2Heading}",
    "",
    ui.runtimeSec2Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .runtimeCoreIR),
    "---",
    "",
    s!"## {ui.runtimeSec3Heading}",
    "",
    ui.runtimeSec3Intro,
    "",
    s!"### {ui.runtimeRolesHeading}",
    "",
    s!"| {ui.colChannelRole} | {ui.colLifecycleSem} | {ui.colAdapterAuth} | {ui.colFormalBacking} |",
    "|---|---|---|---|"
  ] ++ roleRows ++ [
    "",
    renderZoneUnits ui isZh "###" (byZone .runtimeAdapter),
    "---",
    "",
    s!"## {ui.runtimeSec4Heading}",
    "",
    ui.runtimeSec4Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .runtimeLifecycle),
    "---",
    "",
    s!"## {ui.runtimeSec5Heading}",
    "",
    ui.runtimeSec5Intro,
    "",
    ui.runtimeScenariosNote,
    "",
    s!"### {ui.runtimePatternsHead}",
    "",
    s!"| {ui.colPatternName} | {ui.colCoreMech} | {ui.colVerifiedOut} | {ui.colIllustratesThms} |",
    "|---|---|---|---|"
  ] ++ patRows ++ [
    "",
    renderZoneUnits ui isZh "###" (byZone .runtimeScenarios),
    "---",
    "",
    s!"*{ui.fmtFooterWithAxioms (formatAxioms ui stats.axiomsUsed)}*",
    ""
  ])

/-! ## 10. Document 4: `spec/interface.md` & `spec/interface.zh-CN.md` (Tier 2 — Audited Host TCB) -/

private def emitInterfaceDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats)
    (byZone : SpecZone → List ReflectedUnit) (tcbTier2 : List TcbInventoryEntry) : String :=
  let profRows : List String := interfaceProfiles.map fun r =>
    let (cls, sc, st) := if isZh then (interfaceProfileZh r.key).getD (r.profileClass, r.scope, r.statusAndRules)
                         else (r.profileClass, r.scope, r.statusAndRules)
    s!"| **{cls}** | {sc} | {st} |"
  let objRows : List String := abstractObjects.map fun r =>
    let (nm, tr, ow) := if isZh then (abstractObjectZh r.key).getD (r.objectName, r.profileTier, r.ownershipAndConcurrency)
                        else (r.objectName, r.profileTier, r.ownershipAndConcurrency)
    s!"| `{nm}` | {tr} | {ow} | {formatBackingCompact ui isZh r.backing} |"
  let stRows : List String := abstractStatuses.map fun r =>
    let sem := if isZh then (abstractStatusZh r.key).getD r.semantics else r.semantics
    s!"| `{r.statusName}` | {sem} | {formatBackingCompact ui isZh r.backing} |"
  let scRows : List String := abstractScopedMatrix.map fun r =>
    let (cIn, cOc, cOn, cOos) := if isZh then (abstractScopedZh r.key).getD (r.inCh, r.outConcept, r.outNone, r.outOfScope)
                                 else (r.inCh, r.outConcept, r.outNone, r.outOfScope)
    s!"| `{r.action}` | {cIn} | {cOc} | {cOn} | {cOos} | {formatBackingCompact ui isZh r.backing} |"
  let fwRows : List String := abstractSanitizationFirewall.map fun r =>
    let (src, inv, act) := if isZh then (abstractFirewallZh r.key).getD (r.source, r.invalidInput, r.coreAction)
                           else (r.source, r.invalidInput, r.coreAction)
    s!"| {src} | {inv} | {act} | `{r.diagEvent}` | {formatBackingCompact ui isZh r.backing} |"
  joinLines ([
    s!"# {ui.ifaceTitle}",
    "",
    ui.ifaceSubtitle,
    "",
    ui.ifaceIntro,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.ifaceSec1Heading}](#{gfmSlug ui.ifaceSec1Heading})",
    s!"- [{ui.ifaceSec2Heading}](#{gfmSlug ui.ifaceSec2Heading})",
    s!"- [{ui.ifaceSec3Heading}](#{gfmSlug ui.ifaceSec3Heading})",
    s!"- [{ui.ifaceSec4Heading}](#{gfmSlug ui.ifaceSec4Heading})",
    s!"- [{ui.ifaceSec5Heading}](#{gfmSlug ui.ifaceSec5Heading})",
    s!"- [{ui.ifaceSec6TcbHeading}](#{gfmSlug ui.ifaceSec6TcbHeading})",
    "",
    "---",
    "",
    s!"## {ui.ifaceSec1Heading}",
    "",
    ui.ifaceSec1Intro,
    "",
    s!"| {ui.colProfileClass} | {ui.colProfileScope} | {ui.colProfileStatus} |",
    "|---|---|---|"
  ] ++ profRows ++ [
    "",
    "---",
    "",
    s!"## {ui.ifaceSec2Heading}",
    "",
    s!"### {ui.ifaceSec2ObjectsHead}",
    "",
    s!"| {ui.colObjName} | {ui.colObjTier} | {ui.colObjOwner} | {ui.colFormalBacking} |",
    "|---|---|---|---|"
  ] ++ objRows ++ [
    "",
    s!"### {ui.ifaceSec2FormalHead}",
    "",
    renderZoneUnits ui isZh "####" (byZone .interfaceModel),
    "---",
    "",
    s!"## {ui.ifaceSec3Heading}",
    "",
    ui.ifaceSec3Intro,
    "",
    renderZoneUnits ui isZh "###" (byZone .interfaceAuthoring),
    "---",
    "",
    s!"## {ui.ifaceSec4Heading}",
    "",
    ui.ifaceSec4Intro,
    "",
    s!"### {ui.ifaceSec4StatusHead}",
    "",
    s!"| {ui.colStatus} | {ui.colSemantics} | {ui.colFormalBacking} |",
    "|---|---|---|"
  ] ++ stRows ++ [
    "",
    s!"### {ui.ifaceSec4MatrixHead}",
    "",
    s!"| {ui.colAction} | {ui.colInCh} | {ui.colOutConcept} | {ui.colOutNone} | {ui.colOutOfScope} | {ui.colFormalBacking} |",
    "|---|---|---|---|---|---|"
  ] ++ scRows ++ [
    "",
    s!"### {ui.ifaceSec4FirewallHead}",
    "",
    s!"| {ui.colSource} | {ui.colInvalidInput} | {ui.colCoreAction} | {ui.colDiagEvent} | {ui.colFormalBacking} |",
    "|---|---|---|---|---|"
  ] ++ fwRows ++ [
    "",
    s!"### {ui.ifaceSec4FormalHead}",
    "",
    renderZoneUnits ui isZh "####" (byZone .interfaceFirewall),
    "---",
    "",
    s!"## {ui.ifaceSec5Heading}",
    "",
    ui.ifaceSec5Body,
    "",
    "---",
    "",
    s!"## {ui.ifaceSec6TcbHeading}",
    "",
    ui.tcbZeroTier01Note,
    ""
  ] ++ renderTcbTable ui isZh tcbTier2 ++ [
    "",
    "---",
    "",
    s!"*{ui.fmtFooterWithAxioms (formatAxioms ui stats.axiomsUsed)}*",
    ""
  ])

/-! ## 11. Document 5: `spec/c-api.md` & `spec/c-api.zh-CN.md` (Tier 3 Pure C11 ABI — Audited TCB) -/

private def emitCApiDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats)
    (tcbTier3 : List TcbInventoryEntry) : String :=
  let generalBullets : List String := generalAbiContracts.map fun c =>
    if isZh then
      let (t, d) := (generalContractZh c.key).getD (c.key, c.doc)
      s!"- **{t}**{ui.colonSep}{d}"
    else
      s!"- **{generalContractTitleEn c.key}**{ui.colonSep}{c.doc}"
  let allocBullets : List String := allocatorContract.map fun c =>
    let d := if isZh then (allocatorContractZh c.key).getD c.doc else c.doc
    s!"- {d}"
  let handleRows : List String := opaqueHandles.map fun (hName, hCat, hDoc) =>
    let cat := if isZh then (handleCategoryZh hCat).getD hCat else hCat
    let doc := if isZh then (handleDocZh hName).getD hDoc else hDoc
    s!"| `{hName}` | {cat} | {doc} |"
  let valueIdRows : List String := valueIds.map fun (vName, vTy, vDoc) =>
    let doc := if isZh then (valueIdDocZh vName).getD vDoc else vDoc
    s!"| `{vName}` | `{vTy}` | {doc} |"
  let scopedRows : List String := scopedContextMatrix.map fun r =>
    let (cIn, cOutC, cOutN, cOos) :=
      if isZh then (scopedMatrixRowZh r.key).getD (r.inCh, r.outConcept, r.outNone, r.outOfScope)
      else (r.inCh, r.outConcept, r.outNone, r.outOfScope)
    s!"| `{r.funcName}` | {cIn} | {cOutC} | {cOutN} | {cOos} | {formatBackingCompact ui isZh r.backing} |"
  let firewallRows : List String := clampingFirewallTable.map fun r =>
    let (src, inv, act) :=
      if isZh then (firewallRowZh r.key).getD (r.source, r.invalidInput, r.coreAction)
      else (r.source, r.invalidInput, r.coreAction)
    s!"| {src} | {inv} | {act} | `{r.cDiagName}` | {formatBackingCompact ui isZh r.backing} |"
  let enumBlocks : List String := allEnums.flatMap fun e =>
    let eDoc := if isZh then (enumDocZh e.name).getD e.doc else e.doc
    let rows := e.items.map fun it =>
      let itDoc := if isZh then (enumItemDocZh it.name).getD it.doc else it.doc
      s!"| `{it.name}` | {formatHexOrDec it.value} | {itDoc} |"
    [ s!"### `{e.name}`",
      "",
      eDoc,
      "",
      s!"| {ui.colEnumerator} | {ui.colValue} | {ui.colSemantics} |",
      "|---|---|---|"
    ] ++ rows ++ [""]
  let structSummaryRows : List String := allStructs.map fun s =>
    let sDoc := if isZh then (structDocZh s.name).getD s.doc else s.doc
    s!"| `{s.name}` | `{s.sizeOf}` | `{s.alignOf}` | `{s.paddingBytes}` | {sDoc} |"
  let structDetailBlocks : List String := allStructs.flatMap fun s =>
    let sDoc := if isZh then (structDocZh s.name).getD s.doc else s.doc
    let offs := s.fieldOffsets
    let fieldRows := (s.fields.zip offs).map fun (f, (_, off)) =>
      let fDoc := if isZh then (fieldDocZh s.name f.name).getD f.doc else f.doc
      s!"| `+{off}` | `{f.name}` | `{f.cType}` | `{f.kind.size64}` | {fDoc} |"
    [ s!"#### `{s.name}`",
      "",
      ui.fmtStructSubtitle sDoc s.sizeOf s.alignOf s.paddingBytes,
      "",
      s!"| {ui.colOffset} | {ui.colField} | {ui.colCType} | {ui.colBytes} | {ui.colDescription} |",
      "|---|---|---|---|---|"
    ] ++ fieldRows ++ [""]
  let groupSections : List String := allFuncGroups.flatMap fun grp =>
    let gLabel := if isZh then funcGroupLabelZh grp else grp.labelEn
    let fns := allFunctions.filter (fun fn => fn.group == grp)
    let fnBlocks : List String := fns.flatMap fun fn =>
      let (fDoc, fPre, fMat) :=
        if isZh then (funcSpecZh fn.name).getD (fn.doc, fn.preconditions, fn.statusMatrix)
        else (fn.doc, fn.preconditions, fn.statusMatrix)
      let proto := s!"OGMR_API {fn.retType} OGMR_CALL {fn.name}({emitParamList fn.params});"
      let preLines := fPre.map (fun p => s!"- {p}")
      let matLines : List String :=
        if fMat.isEmpty then [ui.lblNoStatusReturn, ""]
        else
          [ ui.lblStatusMatrix,
            "",
            s!"| {ui.colStatus} | {ui.colCondition} |",
            "|---|---|"
          ] ++ (fMat.map fun (st, cond) => s!"| `{st}` | {cond} |") ++ [""]
      let backingLine := s!"{ui.lblFormalBacking}{ui.colonSep}{formatBackingInline ui isZh fn.backing}"
      [ s!"#### `{fn.name}`",
        "",
        "```c",
        proto,
        "```",
        "",
        fDoc,
        "",
        ui.lblPreconditions,
        ""
      ] ++ preLines ++ [""] ++ matLines ++ [backingLine, ""]
    [ s!"### {gLabel} ({fns.length})", "" ] ++ fnBlocks
  joinLines ([
    s!"# {ui.capiTitle}",
    "",
    ui.capiSubtitle,
    "",
    ui.capiIntro,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.verifHeading}](#{gfmSlug ui.verifHeading})",
    s!"- [{ui.capiSec1Heading}](#{gfmSlug ui.capiSec1Heading})",
    s!"- [{ui.capiSec2Heading}](#{gfmSlug ui.capiSec2Heading})",
    s!"- [{ui.capiSec3Heading}](#{gfmSlug ui.capiSec3Heading})",
    s!"- [{ui.capiSec4Heading}](#{gfmSlug ui.capiSec4Heading})",
    s!"- [{ui.capiSec5Heading}](#{gfmSlug ui.capiSec5Heading})",
    s!"- [{ui.capiSec6Heading}](#{gfmSlug ui.capiSec6Heading})",
    s!"- [{ui.capiSec7Heading}](#{gfmSlug ui.capiSec7Heading})",
    s!"- [{ui.capiSec8TcbHeading}](#{gfmSlug ui.capiSec8TcbHeading})",
    "",
    s!"## {ui.verifHeading}",
    "",
    s!"| {ui.verifColMetric} | {ui.verifColValue} |",
    "|---|---|",
    s!"| {ui.capiVerifFunctions} | `{allFunctions.length}` |",
    s!"| {ui.capiVerifHandles} | `{opaqueHandles.length}` / `{valueIds.length}` |",
    s!"| {ui.capiVerifEnums} | `{allEnums.length}` (`sizeof == 4`) |",
    s!"| {ui.capiVerifStructs} | `{allStructs.length}` |",
    s!"| {ui.verifTcbBreakdown} | {ui.fmtTcbBreakdown stats.tcbTier2Count stats.tcbTier3Count} |",
    s!"| {ui.verifAxioms} | {formatAxioms ui stats.axiomsUsed} |",
    "",
    "---",
    "",
    s!"## {ui.capiSec1Heading}",
    "",
    ui.capiSec1HeaderBody,
    "",
    s!"### {ui.capiSec1GeneralHead}",
    ""
  ] ++ generalBullets ++ [
    "",
    s!"### {ui.capiSec1AllocHead}",
    ""
  ] ++ allocBullets ++ [
    "",
    "---",
    "",
    s!"## {ui.capiSec2Heading}",
    "",
    s!"### {ui.capiSec2HandlesHead}",
    "",
    s!"| {ui.colHandle} | {ui.colCategory} | {ui.colRole} |",
    "|---|---|---|"
  ] ++ handleRows ++ [
    "",
    s!"### {ui.capiSec2ValueIdsHead}",
    "",
    s!"| {ui.colType} | {ui.colUnderlying} | {ui.colRole} |",
    "|---|---|---|"
  ] ++ valueIdRows ++ [
    "",
    "---",
    "",
    s!"## {ui.capiSec3Heading}",
    "",
    ui.capiSec3Intro,
    "",
    s!"### {ui.capiSec3MatrixHead}",
    "",
    s!"| {ui.colFunction} | {ui.colInCh} | {ui.colOutConcept} | {ui.colOutNone} | {ui.colOutOfScope} | {ui.colFormalBacking} |",
    "|---|---|---|---|---|---|"
  ] ++ scopedRows ++ [
    "",
    s!"### {ui.capiSec3FirewallHead}",
    "",
    s!"| {ui.colSource} | {ui.colInvalidInput} | {ui.colCoreAction} | {ui.colDiagCode} | {ui.colFormalBacking} |",
    "|---|---|---|---|---|"
  ] ++ firewallRows ++ [
    "",
    "---",
    "",
    s!"## {ui.capiSec4Heading}",
    "",
    ui.capiSec4Intro,
    ""
  ] ++ enumBlocks ++ [
    "---",
    "",
    s!"## {ui.capiSec5Heading}",
    "",
    ui.capiSec5Intro,
    "",
    s!"### {ui.capiSec5SummaryHead}",
    "",
    s!"| {ui.colStruct} | {ui.colSize64} | {ui.colAlign64} | {ui.colPadding} | {ui.colPurpose} |",
    "|---|---|---|---|---|"
  ] ++ structSummaryRows ++ [
    "",
    s!"### {ui.capiSec5DetailHead}",
    ""
  ] ++ structDetailBlocks ++ [
    "---",
    "",
    s!"## {ui.capiSec6Heading}",
    "",
    ui.capiSec6Intro,
    ""
  ] ++ groupSections ++ [
    "---",
    "",
    s!"## {ui.capiSec7Heading}",
    "",
    ui.capiSec7Intro,
    "",
    c11UsageSketch,
    "",
    "---",
    "",
    s!"## {ui.capiSec8TcbHeading}",
    "",
    ui.tcbZeroTier01Note,
    ""
  ] ++ renderTcbTable ui isZh tcbTier3 ++ [
    "",
    "---",
    "",
    s!"*{ui.autoGenFooter}*",
    ""
  ])

/-! ## 12. CLI Entrypoint (`ogmr_spec_gen`) -/

private abbrev OptionsResult := System.FilePath × System.FilePath × Option System.FilePath × Bool

private def parseArgs (args : List String) : Except String OptionsResult :=
  let rec go (formalDir specDir : System.FilePath) (abiC : Option System.FilePath) (checkOnly : Bool) :
      List String → Except String OptionsResult
    | [] => .ok (formalDir, specDir, abiC, checkOnly)
    | "--check" :: rest => go formalDir specDir abiC true rest
    | flag :: tail =>
      if flag == "--formal-dir" || flag == "--spec-dir" || flag == "--abi-c-out" then
        match tail with
        | [] => .error s!"Missing path for {flag}"
        | value :: rest =>
          if value.trimAscii.isEmpty || value.startsWith "-" then
            .error s!"Expected a path after {flag}, got '{value}'"
          else if flag == "--formal-dir" then go ⟨value⟩ specDir abiC checkOnly rest
          else if flag == "--spec-dir" then go formalDir ⟨value⟩ abiC checkOnly rest
          else go formalDir specDir (some ⟨value⟩) checkOnly rest
      else .error s!"Unknown option '{flag}'"
  go ⟨"."⟩ ⟨"../spec"⟩ none false args

private def normalizeNewlines (s : String) : String :=
  s.replace "\r\n" "\n"

private def checkOrWriteFile (checkOnly : Bool) (path : System.FilePath) (expected : String) : IO Unit := do
  if checkOnly then
    if !(← path.pathExists) then
      throw <| IO.userError s!"[ogmr_spec_gen --check] MISSING GENERATED ARTIFACT: {path}"
    let actual ← IO.FS.readFile path
    if normalizeNewlines actual != normalizeNewlines expected then
      throw <| IO.userError s!"[ogmr_spec_gen --check] STALE GENERATED ARTIFACT: {path} (re-run ogmr_spec_gen without --check)"
  else
    match path.parent with
    | some dir => IO.FS.createDirAll dir
    | none => pure ()
    IO.FS.writeFile path expected

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  let (formalDir, specDir, abiCOut, checkOnly) ←
    match parseArgs args with
    | .ok opts => pure opts
    | .error msg => throw (IO.userError s!"ogmr_spec_gen: {msg}")
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  let env ← Lean.importModules #[{ module := `OGMR }, { module := `OGMR.Spec.I18nZh }] {} (loadExts := true)

  -- 1. Exhaustive module classification, full-env transitive Tier Import DAG, source freshness, & axiom audit
  let isProjectModule (m : Name) : Bool :=
    m == `OGMR || m.toString.startsWith "OGMR."
  let mut auditedModules : List Name := []
  let mut allDirectImports : Lean.NameMap (List Name) := {}
  let mut declModMap : Lean.NameMap Name := {}
  let mut seenAxioms : List Name := []
  let mut publicUserThms : Nat := 0
  let mut totalUserThms : Nat := 0
  let mut auditedProjDecls : Nat := 0

  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    let modData := env.header.moduleData[i]!
    -- Record ALL direct imports (including non-OGMR modules) so transitive closure cannot be bypassed via external bridges!
    allDirectImports := allDirectImports.insert modName (modData.imports.toList.map (·.module))
    if isProjectModule modName then
      match classifyProjectModule modName with
      | .error err => throw <| IO.userError err
      | .ok _ => pure ()
      auditedModules := auditedModules ++ [modName]
      -- 1a. Module-owned declaration axiom audit & decl→module index
      for nm in modData.constNames do
        declModMap := declModMap.insert nm modName
        match env.find? nm with
        | none =>
          throw <| IO.userError s!"PROJECT MODULE `{modName}` DECLARATION `{nm}` MISSING FROM ENVIRONMENT!"
        | some ci =>
          match ci with
          | .axiomInfo _ =>
            throw <| IO.userError s!"FORBIDDEN PROJECT-OWNED AXIOM DECLARATION `{nm}` in module `{modName}`!"
          | .thmInfo _ =>
            auditedProjDecls := auditedProjDecls + 1
            if isOgmrUserTheorem env nm && (← (Lean.findDeclarationRanges? (m := RangeM) nm).run env).isSome then
              totalUserThms := totalUserThms + 1
              if isPublicOgmrUserTheorem env nm then
                publicUserThms := publicUserThms + 1
            match checkAxiomsFor env nm with
            | .ok ax =>
              for a in ax do
                if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
            | .error err => throw <| IO.userError err
          | _ =>
            auditedProjDecls := auditedProjDecls + 1
            match checkAxiomsFor env nm with
            | .ok ax =>
              for a in ax do
                if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
            | .error err => throw <| IO.userError err
  if auditedModules.isEmpty then
    throw <| IO.userError "NO OGMR project modules discovered in compiled environment!"

  -- 1b. On-disk source completeness AND .olean freshness gate across 100% of `formal/OGMR.lean` + `formal/OGMR/**/*.lean`
  let ogmrRootFile := formalDir / "OGMR.lean"
  let ogmrSubDir := formalDir / "OGMR"
  if !(← ogmrRootFile.pathExists) || !(← ogmrSubDir.isDir) then
    throw <| IO.userError s!"INVALID `--formal-dir` `{formalDir}`: expected `{ogmrRootFile}` and `{ogmrSubDir}`!"
  let diskModules := (`OGMR, ogmrRootFile) :: (← collectOnDiskOgmrModules ogmrSubDir `OGMR)
  let diskModNames := diskModules.map Prod.fst
  for (dm, srcPath) in diskModules do
    if !auditedModules.contains dm then
      throw <| IO.userError s!"UNAUDITED ON-DISK MODULE `{dm}` exists under `{formalDir}` but is NOT loaded in the audited Lean environment!"
    let oleanPath ← Lean.findOLean dm
    let srcMeta ← srcPath.metadata
    let oleanMeta ← oleanPath.metadata
    if systemTimeGt srcMeta.modified oleanMeta.modified then
      throw <| IO.userError s!"STALE .olean FOR MODULE `{dm}`: source `{srcPath}` is newer than compiled `{oleanPath}` — rebuild with `lake build` before running `ogmr_spec_gen`!"
  for am in auditedModules do
    if !diskModNames.contains am then
      throw <| IO.userError s!"STALE AUDITED MODULE `{am}` loaded from .olean has no matching .lean source under `{formalDir}`!"
  let lakefilePath := formalDir / "lakefile.toml"
  if !(← lakefilePath.pathExists) then
    throw <| IO.userError s!"MISSING `{lakefilePath}` under `--formal-dir` `{formalDir}`!"
  let lakefileTxt ← IO.FS.readFile lakefilePath
  let expectedLakeVer := s!"version = \"{formalVersionString}\""
  if !(lakefileTxt.splitOn "\n").any (fun l => l.trimAscii.toString == expectedLakeVer) then
    throw <| IO.userError s!"LAKEFILE VERSION MISMATCH: `{lakefilePath}` must declare `{expectedLakeVer}` matching `OGMR.Interface.Spec.formalVersionString`!"

  -- 1c. Full-environment transitive Tier Import DAG enforcement (traverses even external non-OGMR intermediate modules)
  for modName in auditedModules do
    let cMod ← match classifyProjectModule modName with
      | .ok c => pure c
      | .error err => throw <| IO.userError err
    let deps := (reachableAllImports allDirectImports modName).filter isProjectModule
    for dep in deps do
      if dep == modName then
        throw <| IO.userError s!"CYCLIC PROJECT MODULE IMPORT involving `{modName}`!"
      let cDep ← match classifyProjectModule dep with
        | .ok c => pure c
        | .error err => throw <| IO.userError err
      match cMod, cDep with
      | .leafAttr, _ =>
        throw <| IO.userError s!"LEAF ATTRIBUTE IMPORT VIOLATION: `{modName}` must have 0 project imports, found transitive `{dep}`!"
      | .tier _, .leafAttr => pure ()
      | .tier tMod, .tier tDep =>
        if tDep > tMod then
          throw <| IO.userError s!"TRANSITIVE TIER IMPORT DAG VIOLATION: `{modName}` (Tier {tMod}) transitively imports upward `{dep}` (Tier {tDep})!"
      | .tier _, .examples =>
        throw <| IO.userError s!"FORBIDDEN TRANSITIVE EXAMPLE DEPENDENCY: normative module `{modName}` transitively imports `{dep}`!"
      | .tier _, .umbrella =>
        throw <| IO.userError s!"FORBIDDEN TRANSITIVE UMBRELLA IMPORT: `{modName}` transitively imports `{dep}`!"
      | .tier _, .i18nLeaf =>
        throw <| IO.userError s!"FORBIDDEN TRANSITIVE I18N IMPORT: `{modName}` transitively imports `{dep}`!"
      | .examples, .leafAttr => pure ()
      | .examples, .tier tDep =>
        if tDep > 1 then
          throw <| IO.userError s!"EXAMPLES TIER VIOLATION: `{modName}` transitively imports `{dep}` (Tier {tDep} > 1)!"
      | .examples, _ =>
        throw <| IO.userError s!"FORBIDDEN TRANSITIVE IMPORT IN EXAMPLES: `{modName}` transitively imports `{dep}` ({repr cDep})!"
      | .i18nLeaf, .leafAttr => pure ()
      | .i18nLeaf, .tier _ => pure ()
      | .i18nLeaf, _ =>
        throw <| IO.userError s!"FORBIDDEN TRANSITIVE IMPORT IN I18N LEAF: `{modName}` transitively imports `{dep}` ({repr cDep})!"
      | .umbrella, .i18nLeaf =>
        throw <| IO.userError s!"FORBIDDEN I18N IMPORT IN UMBRELLA: `OGMR` must not import `{dep}`!"
      | .umbrella, _ => pure ()

  -- 2. Discover & audit all @[ogmr_def] / @[ogmr_unit] / @[ogmr_example] anchors and @[ogmr_prop] theorems
  let rawAnchors := getAllAnchors env
  let rawProps := getAllProps env
  if rawAnchors.isEmpty then
    throw <| IO.userError "NO @[ogmr_def] / @[ogmr_unit] / @[ogmr_example] anchors discovered in compiled OGMR environment!"

  -- 2a. Check uniqueness of unitKey and (zone, order) across anchors
  let mut seenUnitKeys : List (String × Name) := []
  let mut seenZoneOrder : List ((SpecZone × Nat) × Name) := []
  let mut anchorByKey : List (String × (Name × AnchorKind × SpecAnchorEntry)) := []
  for (declName, kind, entry) in rawAnchors do
    match seenUnitKeys.find? (fun p => p.1 == entry.unitKey) with
    | some (_, prev) =>
      throw <| IO.userError s!"DUPLICATE unitKey `{entry.unitKey}` on `{prev}` and `{declName}`!"
    | none =>
      seenUnitKeys := seenUnitKeys ++ [(entry.unitKey, declName)]
    let zo := (entry.zone, entry.order)
    match seenZoneOrder.find? (fun p => p.1 == zo) with
    | some (_, prev) =>
      throw <| IO.userError s!"DUPLICATE (zone={repr entry.zone}, order={entry.order}) collision between `{prev}` and `{declName}`!"
    | none =>
      seenZoneOrder := seenZoneOrder ++ [(zo, declName)]
    anchorByKey := anchorByKey ++ [(entry.unitKey, (declName, kind, entry))]

  -- 2b. Check all @[ogmr_prop] theorems: valid target unitKey, no duplicates, .thmInfo, module containment, docstring
  let mut seenPropOrder : List ((String × Nat) × Name) := []
  let mut propsByKey : List (String × List ReflectedProp) := []
  for (propName, propEntry) in rawProps do
    let some (anchorName, anchorKind, anchorEntry) := (anchorByKey.find? (fun p => p.1 == propEntry.unitKey)).map Prod.snd
      | throw <| IO.userError s!"ORPHAN @[ogmr_prop] `{propName}` targets unknown unitKey `{propEntry.unitKey}`!"
    if anchorKind == .exampleAnchor then
      throw <| IO.userError s!"FORBIDDEN @[ogmr_prop] `{propName}` attached to non-normative @[ogmr_example] `{anchorName}`!"
    let po := (propEntry.unitKey, propEntry.order)
    match seenPropOrder.find? (fun p => p.1 == po) with
    | some (_, prev) =>
      throw <| IO.userError s!"DUPLICATE @[ogmr_prop] (unitKey={propEntry.unitKey}, order={propEntry.order}) collision between `{prev}` and `{propName}`!"
    | none =>
      seenPropOrder := seenPropOrder ++ [(po, propName)]
    match env.find? propName with
    | some (.thmInfo _) => pure ()
    | _ =>
      throw <| IO.userError s!"NON-THEOREM @[ogmr_prop] `{propName}` (every @[ogmr_prop] MUST be a proved `.thmInfo` theorem)!"
    -- Strict Zone-to-Module containment for property
    let reqPrefix := anchorEntry.zone.requiredModulePrefix
    match declModMap.find? propName with
    | none =>
      throw <| IO.userError s!"@[ogmr_prop] `{propName}` is not owned by any audited OGMR project module!"
    | some propMod =>
      if propMod == `OGMR.Runtime.Examples then
        throw <| IO.userError s!"FORBIDDEN EXAMPLE PROPERTY: @[ogmr_prop] `{propName}` cannot reside in `OGMR.Runtime.Examples`!"
      if !propMod.toString.startsWith reqPrefix then
        throw <| IO.userError s!"ZONE-TO-MODULE TIER LEAKAGE on @[ogmr_prop] `{propName}` (defined in `{propMod}`, required `{reqPrefix}*` for `{propEntry.unitKey}`)!"
    let some rawDoc ← Lean.findDocString? env propName
      | throw <| IO.userError s!"MISSING DOCSTRING on @[ogmr_prop] `{propName}`!"
    let docEn := cleanDocString rawDoc
    if isBlankText docEn then
      throw <| IO.userError s!"EMPTY DOCSTRING on @[ogmr_prop] `{propName}`!"
    let (_, formalSrc) ← renderFormalDecl env propName
    let rp : ReflectedProp := { name := propName, entry := propEntry, docEn := docEn, formalSrc := formalSrc }
    match propsByKey.findIdx? (fun p => p.1 == propEntry.unitKey) with
    | none => propsByKey := propsByKey ++ [(propEntry.unitKey, [rp])]
    | some idx =>
      propsByKey := propsByKey.mapIdx fun i p =>
        if i == idx then (p.1, p.2 ++ [rp]) else p

  -- 2c. Reflect every anchor, verifying kind, >=1 prop on @[ogmr_def], module containment, and docstrings
  let mut allUnits : List ReflectedUnit := []
  let mut defCount : Nat := 0
  let mut unitCount : Nat := 0
  let mut exCount : Nat := 0
  for (declName, kind, entry) in rawAnchors do
    let some ci := env.find? declName
      | throw <| IO.userError s!"Anchor `{declName}` missing from environment!"
    let reqPrefix := entry.zone.requiredModulePrefix
    match declModMap.find? declName with
    | none =>
      throw <| IO.userError s!"Anchor `{declName}` is not owned by any audited OGMR project module!"
    | some anchorMod =>
      if kind == .exampleAnchor then
        if anchorMod != `OGMR.Runtime.Examples then
          throw <| IO.userError s!"@[ogmr_example] `{declName}` must reside in `OGMR.Runtime.Examples` (found `{anchorMod}`)!"
      else
        if anchorMod == `OGMR.Runtime.Examples then
          throw <| IO.userError s!"FORBIDDEN NORMATIVE ANCHOR `{declName}` inside `OGMR.Runtime.Examples` (only @[ogmr_example] is permitted there)!"
      if !anchorMod.toString.startsWith reqPrefix then
        throw <| IO.userError s!"ZONE-TO-MODULE TIER LEAKAGE on `{declName}` (defined in `{anchorMod}`, required `{reqPrefix}*` for zone `{repr entry.zone}`)!"
    let rawUnitProps := (propsByKey.find? (fun p => p.1 == entry.unitKey)).map Prod.snd |>.getD []
    let sortedProps := rawUnitProps.mergeSort (fun a b =>
      if a.entry.order != b.entry.order then a.entry.order < b.entry.order
      else a.name.toString < b.name.toString)
    match kind with
    | .defAnchor =>
      defCount := defCount + 1
      match ci with
      | .inductInfo _ | .defnInfo _ => pure ()
      | _ =>
        throw <| IO.userError s!"INVALID @[ogmr_def] KIND on `{declName}` (expected `structure`/`class`/`inductive` or `def`, rejected theorem/axiom/opaque/ctor/recursor)!"
      if sortedProps.isEmpty then
        throw <| IO.userError s!"UNBACKED @[ogmr_def] `{declName}` (unitKey `{entry.unitKey}` has 0 attached @[ogmr_prop] theorems)!"
    | .unitAnchor =>
      unitCount := unitCount + 1
      match ci with
      | .thmInfo _ => pure ()
      | _ =>
        throw <| IO.userError s!"NON-THEOREM @[ogmr_unit] `{declName}` (every @[ogmr_unit] MUST be a proved `.thmInfo` theorem)!"
    | .exampleAnchor =>
      exCount := exCount + 1
      if entry.zone != .runtimeScenarios then
        throw <| IO.userError s!"@[ogmr_example] `{declName}` forbidden outside `runtimeScenarios`!"
      match ci with
      | .thmInfo _ => pure ()
      | _ =>
        throw <| IO.userError s!"NON-THEOREM @[ogmr_example] `{declName}`!"
    let some rawDoc ← Lean.findDocString? env declName
      | throw <| IO.userError s!"MISSING DOCSTRING on anchor `{declName}`!"
    let docEn := cleanDocString rawDoc
    if isBlankText docEn then
      throw <| IO.userError s!"EMPTY DOCSTRING on anchor `{declName}`!"
    let (kindKey, formalSrc) ← renderFormalDecl env declName
    allUnits := allUnits ++ [{
      name := declName, kind := kind, entry := entry, kindKey := kindKey,
      docEn := docEn, formalSrc := formalSrc, props := sortedProps
    }]

  -- 3. CompCert-style TCB & BackingRef audit with strict per-tier maxTier caps
  let mut tcbTier1 : List TcbInventoryEntry := []
  for r in theoryToRuntimeTable do
    tcbTier1 ← auditBackingList env declModMap s!"theoryToRuntimeTable.{r.key}" 1 false r.backing tcbTier1
  for r in operationalChannelRoles do
    tcbTier1 ← auditBackingList env declModMap s!"operationalChannelRoles.{r.key}" 1 false r.backing tcbTier1
  if !tcbTier1.isEmpty then
    throw <| IO.userError "INVARIANT BREACH: Tier 1 TCB must be strictly empty!"

  -- Verify worldPatternCards.illustrates point strictly to universal Tier <= 1 theorems (NEVER Examples or Tier 2/3!)
  for card in worldPatternCards do
    if card.illustrates.isEmpty then
      throw <| IO.userError s!"EMPTY illustrates list on worldPatternCards.{card.key}!"
    for thm in card.illustrates do
      let _ ← auditBackingList env declModMap s!"worldPatternCards.{card.key}" 1 false [.proven thm] []

  let mut tcbTier2 : List TcbInventoryEntry := []
  for r in abstractObjects do
    tcbTier2 ← auditBackingList env declModMap r.objectName 2 true r.backing tcbTier2
  for r in abstractStatuses do
    tcbTier2 ← auditBackingList env declModMap r.statusName 2 true r.backing tcbTier2
  for r in abstractScopedMatrix do
    tcbTier2 ← auditBackingList env declModMap r.action 2 true r.backing tcbTier2
  for r in abstractSanitizationFirewall do
    tcbTier2 ← auditBackingList env declModMap r.diagEvent 2 true r.backing tcbTier2

  let mut tcbTier3 : List TcbInventoryEntry := []
  for c in generalAbiContracts do
    tcbTier3 ← auditBackingList env declModMap s!"ABI.{c.key}" 3 true c.backing tcbTier3
  for c in allocatorContract do
    tcbTier3 ← auditBackingList env declModMap s!"OgmrAllocator.{c.key}" 3 true c.backing tcbTier3
  for r in scopedContextMatrix do
    tcbTier3 ← auditBackingList env declModMap r.funcName 3 true r.backing tcbTier3
  for r in clampingFirewallTable do
    tcbTier3 ← auditBackingList env declModMap r.cDiagName 3 true r.backing tcbTier3
  for fn in allFunctions do
    tcbTier3 ← auditBackingList env declModMap fn.name 3 true fn.backing tcbTier3

  -- 4. Enforce 100% zh-CN translation coverage + 0 orphan/duplicate keys before emitting any artifact
  validateZhCoverage allUnits tcbTier2 tcbTier3

  -- Single-pass zone indexing
  let sortZoneUnits (us : List ReflectedUnit) : List ReflectedUnit :=
    us.mergeSort (fun a b =>
      if a.entry.order != b.entry.order then a.entry.order < b.entry.order
      else a.name.toString < b.name.toString)
  let byZone (z : SpecZone) : List ReflectedUnit :=
    sortZoneUnits (allUnits.filter (fun u => u.entry.zone == z))

  let countZoneDecls (zs : List SpecZone) : Nat :=
    zs.foldl (fun acc z =>
      acc + (byZone z).foldl (fun a u => a + 1 + u.props.length) 0) 0

  let theoryDecls := countZoneDecls [.theoryLexicon, .theoryConduit, .theoryLif, .theoryBoundary, .theoryBridge]
  let runtimeDecls := countZoneDecls [.runtimeCoreIR, .runtimeAdapter, .runtimeLifecycle]
  let ifaceDecls := countZoneDecls [.interfaceModel, .interfaceAuthoring, .interfaceFirewall]

  let stats : AuditStats :=
    { defAnchorCount     := defCount
    , unitAnchorCount    := unitCount
    , propThmCount       := rawProps.length
    , exampleCount       := exCount
    , theoryDeclCount    := theoryDecls
    , runtimeDeclCount   := runtimeDecls
    , interfaceDeclCount := ifaceDecls
    , tcbTier2Count      := tcbTier2.length
    , tcbTier3Count      := tcbTier3.length
    , publicUserThms     := publicUserThms
    , totalUserThms      := totalUserThms
    , axiomsUsed         := seenAxioms.map Name.toString }

  -- 5. Emit all 10 4-tier specification documents directly from Lean 4 with post-render purity guards
  let readmeEn := emitReadmeDoc    enStrings false stats tcbTier2 tcbTier3
  let readmeZh := emitReadmeDoc    zhStrings true  stats tcbTier2 tcbTier3
  let theoryEn := emitTheoryDoc    enStrings false stats byZone
  let theoryZh := emitTheoryDoc    zhStrings true  stats byZone
  let runtimeEn ← emitRuntimeDoc   enStrings false stats byZone
  let runtimeZh ← emitRuntimeDoc   zhStrings true  stats byZone
  let ifaceEn  := emitInterfaceDoc enStrings false stats byZone tcbTier2
  let ifaceZh  := emitInterfaceDoc zhStrings true  stats byZone tcbTier2
  let capiEn   := emitCApiDoc      enStrings false stats tcbTier3
  let capiZh   := emitCApiDoc      zhStrings true  stats tcbTier3

  assertZeroTcbTierDoc "theory.md"        theoryEn
  assertZeroTcbTierDoc "theory.zh-CN.md"  theoryZh
  assertZeroTcbTierDoc "runtime.md"       runtimeEn
  assertZeroTcbTierDoc "runtime.zh-CN.md" runtimeZh

  for (docNm, docTxt) in [
    ("theory.md", theoryEn), ("theory.zh-CN.md", theoryZh),
    ("runtime.md", runtimeEn), ("runtime.zh-CN.md", runtimeZh),
    ("interface.md", ifaceEn), ("interface.zh-CN.md", ifaceZh)
  ] do
    assertNoC11AbiLeakage docNm docTxt

  for (docNm, docTxt) in [
    ("README.md", readmeEn), ("README.zh-CN.md", readmeZh),
    ("theory.md", theoryEn), ("theory.zh-CN.md", theoryZh),
    ("runtime.md", runtimeEn), ("runtime.zh-CN.md", runtimeZh),
    ("interface.md", ifaceEn), ("interface.zh-CN.md", ifaceZh),
    ("c-api.md", capiEn), ("c-api.zh-CN.md", capiZh)
  ] do
    assertCommonDocPurity docNm docTxt

  IO.println s!"[ogmr_spec_gen] Kernel verification PASSED (Spec v{specVersionString}, Formal Suite v{formalVersionString}): {stats.defAnchorCount} @[ogmr_def] + {stats.unitAnchorCount} @[ogmr_unit] + {stats.propThmCount} @[ogmr_prop] (+ {stats.exampleCount} @[ogmr_example]); Theory={stats.theoryDeclCount}, Runtime={stats.runtimeDeclCount}, Interface={stats.interfaceDeclCount}; TCB(Tier0-1=0, Tier2={stats.tcbTier2Count}, Tier3={stats.tcbTier3Count}); {stats.publicUserThms} public / {stats.totalUserThms} total source-ranged theorems excluding projections and generated names; {auditedProjDecls} declarations audited across {auditedModules.length}/{diskModules.length} on-disk OGMR modules (transitive Tier Import DAG, exhaustive module classification, backing-tier caps, 0 custom axioms, 0 sorryAx, 24-family bijective non-empty zh-CN coverage, post-render purity gates), axioms = {stats.axiomsUsed}."

  let outputs : List (System.FilePath × String) := [
    (specDir / "README.md",          readmeEn),
    (specDir / "README.zh-CN.md",    readmeZh),
    (specDir / "theory.md",          theoryEn),
    (specDir / "theory.zh-CN.md",    theoryZh),
    (specDir / "runtime.md",         runtimeEn),
    (specDir / "runtime.zh-CN.md",   runtimeZh),
    (specDir / "interface.md",       ifaceEn),
    (specDir / "interface.zh-CN.md", ifaceZh),
    (specDir / "c-api.md",           capiEn),
    (specDir / "c-api.zh-CN.md",     capiZh)
  ]
  for (path, content) in outputs do
    checkOrWriteFile checkOnly path content
  if checkOnly then
    IO.println s!"[ogmr_spec_gen --check] All 10 spec documents under {specDir} match Lean 4 output."
  else
    IO.println s!"[ogmr_spec_gen] Wrote all 10 4-tier spec documents under {specDir}."

  -- 6. Emit or verify freestanding C11 _Static_assert ABI conformance test
  --    (bare `--check` defaults to `<specDir>/../native/tests/ogmr_abi_check.c` so all 11 generated files are checked)
  let effectiveAbiCOut : Option System.FilePath :=
    match abiCOut with
    | some p => some p
    | none => if checkOnly then some (specDir / "../native/tests/ogmr_abi_check.c") else none
  match effectiveAbiCOut with
  | some path =>
    checkOrWriteFile checkOnly path emitAbiVerifyC
    if checkOnly then
      IO.println s!"[ogmr_spec_gen --check] C11 ABI verifier matches Lean 4 output: {path}"
    else
      IO.println s!"[ogmr_spec_gen] Wrote C11 ABI conformance test: {path}"
  | none => pure ()
