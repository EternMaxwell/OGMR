import Lean
import Lean.Util.CollectAxioms
import OGMR
import OGMR.Runtime.Examples
import OGMR.Spec.DocStrings
import OGMR.Spec.I18nZh

/-!
  # SpecGen — Pure Attribute-Reflected 4-Tier OGMR Specification & C11 ABI Compiler (`ogmr_spec_gen`)

  Reflects the compiled `OGMR` + `OGMR.Spec.DocStrings` + `OGMR.Spec.I18nZh` `.olean` kernel
  environment strictly via Lean attributes (`@[ogmr_def]`, `@[ogmr_unit]`, `@[ogmr_prop]`,
  `@[ogmr_example]`, `@[ogmr_spec_item]`, `@[ogmr_spec_list]`, `@[ogmr_zh_registry]`) — ZERO
  embedded English prose, ZERO duplicated slot/registry lists, and ZERO hand-written C11 header
  parser (`native/include/ogmr/ogmr.h` is generated directly from Lean `OGMR.AbiSpec` and locked
  under canonical-LF text equality via `--check`).

  Enforces 7 hard gates:
  1. Strict transitive Tier Import DAG, exhaustive on-disk module classification, and `.olean` freshness;
  2. Strict Zone-to-Module & Slot-to-Module tier containment across `SpecZone.all` and `SpecItemSlot.all`,
     plus 100% emitted-zone / emitted-anchor / consumed-slot completeness and a bounded-depth (16)
     `.all`-transparency project-module typed-inventory structural guard;
  3. Generic `SpecRecord` integrity (unique keys, non-blank English text, backing-tier caps, and
     Tier-2 ↔ Tier-3 ABI lockstep);
  4. CompCert-style explicit TCB boundary inventory (strictly 0 TCB in Tiers 0–1);
  5. Project-wide module-owned axiom audit across the audited 28-module `formal/OGMR` formal corpus
     (0 `.axiomInfo`, 0 `sorryAx`, 0 `partial def` inside `OGMR`, strictly
     `{propext, Classical.choice, Quot.sound}`; the 4 `partial def` helpers in `formal/SpecGen.lean`
     are meta-level spec-generator utilities outside `OGMR`);
  6. 100% bidirectional non-empty Chinese (`zh-CN`) translation coverage across all 27 `@[ogmr_zh_registry]` families;
  7. Synchronized single-source-of-truth emission & `--check` locking of all 14 generated artifacts:
     12 bilingual specification documents (`README`, `theory`, `runtime`, `interface`, `c-api`, and
     `verification` in EN & `zh-CN`), pure-ASCII `native/include/ogmr/ogmr.h`, and freestanding
     `native/tests/ogmr_abi_check.c`.
-/

open Lean
open OGMR.Spec.Attr
open OGMR.Interface.Spec
open OGMR.AbiSpec
open OGMR.Spec.DocStrings
open OGMR.Spec.I18nZh

/-! ## 1. Axiom Purity, Module Tier DAG & On-Disk Source Freshness -/

private abbrev EnvM := ReaderT Environment Id
private instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

private abbrev RangeM := ReaderT Environment BaseIO
private instance : MonadEnv RangeM where
  getEnv := read
  modifyEnv _ := pure ()

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isCompilerGeneratedSuffix (s : String) : Bool :=
  ["._simp_", "._proof_", ".eq_", ".match_", "._sunfold", "._closed_", "._cstage", "._override"].any (hasSubstr s) ||
  [".ofNat_ctorIdx", ".congr_simp", ".brecOn.eq", ".noConfusion", ".noConfusionType",
   ".inj", ".injEq", ".sizeOf_spec", ".ctorIdx", ".rec", ".recOn", ".casesOn",
   ".brecOn", ".below", ".ibelow", ".binductionOn", ".elim"].any (fun suf => s.endsWith suf)

private def isOgmrUserTheorem (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  (s.startsWith "OGMR." || s.startsWith "_private.OGMR.") &&
  (env.getProjectionFnInfo? nm).isNone &&
  !Lean.isAuxRecursor env nm && !Lean.isNoConfusion env nm && !isCompilerGeneratedSuffix s

private def isPublicOgmrUserTheorem (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  s.startsWith "OGMR." &&
  !Lean.isAuxRecursor env nm && !Lean.isNoConfusion env nm && !isCompilerGeneratedSuffix s

private def checkAxiomsFor (env : Environment) (nm : Name) : Except String (Array Name) :=
  let ax : Array Name := (Lean.collectAxioms (m := EnvM) nm).run env
  let bad := ax.filter (fun a => !allowedAxioms.contains a)
  if bad.isEmpty then .ok ax
  else .error s!"FORBIDDEN AXIOMS in `{nm}`: {bad.toList.map Name.toString}"

private inductive ModuleClass where
  | tier (t : Nat)      -- 0 = Theory, 1 = Runtime (normative), 2 = Interface, 3 = Bindings
  | leafAttr            -- OGMR.Spec.Attr (0 project imports)
  | docLeaf             -- OGMR.Spec.DocStrings (declarative EN doc chrome; never imported by Tiers 0–3 / OGMR)
  | i18nLeaf            -- OGMR.Spec.I18nZh (isolated zh-CN translation registry)
  | examples            -- OGMR.Runtime.Examples (illustrative only; never imported by normative tiers)
  | umbrella            -- OGMR (root aggregator; never imported by any module)
  deriving DecidableEq, Repr

private def classifyProjectModule (m : Name) : Except String ModuleClass :=
  let s := m.toString
  if m == `OGMR then .ok .umbrella
  else if m == `OGMR.Spec.Attr then .ok .leafAttr
  else if m == `OGMR.Spec.DocStrings then .ok .docLeaf
  else if m == `OGMR.Spec.I18nZh then .ok .i18nLeaf
  else if m == `OGMR.Runtime.Examples then .ok .examples
  else if s.startsWith "OGMR.Theory." then .ok (.tier 0)
  else if s.startsWith "OGMR.Runtime." then .ok (.tier 1)
  else if s.startsWith "OGMR.Interface." then .ok (.tier 2)
  else if s.startsWith "OGMR.Bindings." then .ok (.tier 3)
  else .error s!"UNCLASSIFIED PROJECT MODULE `{m}`: every OGMR module must belong to Theory/Runtime/Interface/Bindings, Examples, Spec.Attr, Spec.DocStrings, Spec.I18nZh, or umbrella OGMR!"

private def isUnicodeWhitespace (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace ||
  [0x0009, 0x000A, 0x000B, 0x000C, 0x000D, 0x0020, 0x0085, 0x00A0, 0x1680, 0x180E,
   0x200B, 0x200C, 0x200D, 0x2060, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0x3164, 0xFEFF, 0xFFA0].contains n ||
  (0x2000 ≤ n && n ≤ 0x200A)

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
      else go (((adj.find? u).getD []) ++ rest) (visited.insert u) (u :: acc)
  go ((adj.find? start).getD []) {} []

private partial def collectOnDiskOgmrModules (dir : System.FilePath) (prefixMod : Name) :
    IO (List (Name × System.FilePath)) := do
  let mut mods : List (Name × System.FilePath) := []
  for entry in (← dir.readDir) do
    let p := entry.path
    let fname := entry.fileName
    if ← p.isDir then
      mods := mods ++ (← collectOnDiskOgmrModules p (Name.mkStr prefixMod fname))
    else if fname.endsWith ".lean" then
      let stem := String.ofList (fname.toList.take (fname.length - 5))
      mods := mods ++ [(Name.mkStr prefixMod stem, p)]
  return mods

/-! ## 2. Kernel Pretty-Printing, Soundness-Hardened Evaluation & Reflection Models -/

private inductive DeclKind where
  | cls | structure | inductive | theorem | defn
  deriving DecidableEq, Repr

private structure ReflectedProp where
  name      : Name
  entry     : SpecPropEntry
  docEn     : String
  formalSrc : String

private structure ReflectedUnit where
  name      : Name
  kind      : AnchorKind
  entry     : SpecAnchorEntry
  declKind  : DeclKind
  docEn     : String
  formalSrc : String
  props     : List ReflectedProp

private structure TcbInventoryEntry where
  gate       : TcbGate
  obligation : String
  scopes     : List String

private structure ReflectedSpecData where
  stabilityTiers      : List StabilityTierRow := []
  versioningTracks    : List VersioningTrackRow := []
  theoryToRuntime     : List TheoryRuntimeRow := []
  channelRoles        : List ChannelRoleRow := []
  worldPatternCards   : List WorldPatternCard := []
  interfaceProfiles   : List InterfaceProfileRow := []
  abstractObjects     : List AbstractObjectRow := []
  abstractStatuses    : List AbstractStatusRow := []
  abstractScoped      : List ScopedMatrixRow := []
  abstractFirewall    : List FirewallRow := []
  bindingProjRules    : List BindingProjectionRule := []
  abiHeaderConvs      : List CContractItem := []
  abiGeneralContracts : List CContractItem := []
  abiAllocContracts   : List CContractItem := []
  abiHandles          : List CHandleSpec := []
  abiValueIds         : List CValueIdSpec := []
  abiScopedMatrix     : List CScopedMatrixRow := []
  abiFirewallTable    : List CFirewallRow := []
  abiEnums            : List CEnumSpec := []
  abiStructs          : List CStructSpec := []
  abiFunctions        : List CFuncSpec := []
  abiCallbacks        : List CCallbackTypedefSpec := []
  abiUsageSketch      : String := ""

private structure ReflectedZhMaps where
  declZh                  : List (String × (String × String)) := []
  stabilityTierZh         : List (String × (String × String × String × String)) := []
  versioningTrackZh       : List (String × (String × String × String × String)) := []
  theoryToRuntimeZh       : List (String × (String × String × String)) := []
  operationalRoleZh       : List (String × (String × String × String)) := []
  interfaceProfileZh      : List (String × (String × String × String)) := []
  abstractObjectZh        : List (String × (String × String × String)) := []
  abstractStatusZh        : List (String × String) := []
  abstractScopedZh        : List (String × (String × String × String × String)) := []
  abstractFirewallZh      : List (String × (String × String × String)) := []
  bindingProjectionRuleZh : List (String × (String × String)) := []
  worldPatternCardZh      : List (String × (String × String × String)) := []
  handleCategoryZh        : List (String × String) := []
  handleDocZh             : List (String × String) := []
  valueIdDocZh            : List (String × String) := []
  callbackDocZh           : List (String × String) := []
  abiHeaderConventionZh   : List (String × (String × String)) := []
  generalContractZh       : List (String × (String × String)) := []
  allocatorContractZh     : List (String × String) := []
  scopedMatrixRowZh       : List (String × (String × String × String × String)) := []
  firewallRowZh           : List (String × (String × String × String)) := []
  enumDocZh               : List (String × String) := []
  enumItemDocZh           : List (String × String) := []
  structDocZh             : List (String × String) := []
  fieldDocZh              : List (String × String) := []
  funcSpecZh              : List (String × (String × List String × List (String × String))) := []
  tcbObligationZh         : List (String × String) := []

/-- Total mapping from each `SpecItemSlot` to its concrete spec-record type (`none` for plain `String`).
    Automatically drives `specRecordTypeNames` so adding any new slot cannot be forgotten. -/
private def slotRecordTypeName : SpecItemSlot → Option Name
  | .stabilityTier          => some ``StabilityTierRow
  | .versioningTrack        => some ``VersioningTrackRow
  | .theoryToRuntime        => some ``TheoryRuntimeRow
  | .operationalChannelRole => some ``ChannelRoleRow
  | .worldPatternCard       => some ``WorldPatternCard
  | .interfaceProfile       => some ``InterfaceProfileRow
  | .abstractObject         => some ``AbstractObjectRow
  | .abstractStatus         => some ``AbstractStatusRow
  | .abstractScopedAction   => some ``ScopedMatrixRow
  | .abstractFirewall       => some ``FirewallRow
  | .bindingProjectionRule  => some ``BindingProjectionRule
  | .abiHeaderConvention    => some ``CContractItem
  | .abiGeneralContract     => some ``CContractItem
  | .abiAllocatorContract   => some ``CContractItem
  | .abiOpaqueHandle        => some ``CHandleSpec
  | .abiValueId             => some ``CValueIdSpec
  | .abiScopedAction        => some ``CScopedMatrixRow
  | .abiFirewall            => some ``CFirewallRow
  | .abiEnum                => some ``CEnumSpec
  | .abiStruct              => some ``CStructSpec
  | .abiFunction            => some ``CFuncSpec
  | .abiCallbackTypedef     => some ``CCallbackTypedefSpec
  | .abiUsageSketch         => none

private def specRecordTypeNames : List Name :=
  (SpecItemSlot.all.filterMap slotRecordTypeName).eraseDups

private def cleanDocString (raw : String) : String :=
  let rec dropLeading : List String → List String
    | [] => []
    | l :: ls => if isBlankText l then dropLeading ls else l :: ls
  let trimmed := (dropLeading (dropLeading (raw.splitOn "\n")).reverse).reverse
  let indents := trimmed.filterMap fun l =>
    if isBlankText l then none else some (l.toList.takeWhile (· == ' ')).length
  let minIndent := indents.foldl min (indents.headD 0)
  String.intercalate "\n" <| trimmed.map fun l =>
    if isBlankText l then "" else String.ofList (l.toList.drop minIndent)

private def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let opts : Options := Options.empty
    |>.setBool `pp.explicit false |>.setBool `pp.universes false
    |>.setBool `pp.notation true  |>.setBool `pp.proofs false
    |>.setBool `pp.fullNames false
  let (res, _) ← (x.run' {} {}).toIO
    { fileName := "<ogmr_spec_gen>", fileMap := default, options := opts }
    { env := env }
  return res

private def exprStr : Expr := mkConst ``String []
private def exprList (t : Expr) : Expr := mkApp (mkConst ``List [Level.zero]) t
private def exprProd (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a b
private def exprZhMap (v : Expr) : Expr := exprList (exprProd exprStr v)
private def exprStr2 : Expr := exprProd exprStr exprStr
private def exprStr3 : Expr := exprProd exprStr exprStr2
private def exprStr4 : Expr := exprProd exprStr exprStr3
private def exprFuncSpecZhVal : Expr := exprProd exprStr (exprProd (exprList exprStr) (exprList exprStr2))

private def isTrustedStdModule (m : Name) : Bool :=
  let s := m.toString
  m == `Init || s.startsWith "Init." || m == `Std || s.startsWith "Std." || m == `Lean || s.startsWith "Lean."

/-- Recognizes Lean 4's compiler-synthesized `<Inductive>.ctorIdx` helper (zero source range,
    parent is an `.inductInfo`, `@[implemented_by]` targets strictly `<Inductive>.ctorIdx._impl`). -/
private def isKernelCtorIdx (env : Environment) (u : Name) : IO Bool := do
  match u with
  | .str parent "ctorIdx" =>
    match env.find? parent, Lean.Compiler.getImplementedBy? env u with
    | some (.inductInfo _), some implNm =>
      let noRange := (← (Lean.findDeclarationRanges? (m := RangeM) u).run env).isNone
      pure (noRange && implNm == Name.mkStr u "_impl")
    | _, _ => pure false
  | _ => pure false

/-- Walks every reachable non-stdlib constant in the type & value (including theorem proof bodies) of
    `root`, rejecting any user `@[implemented_by]`, `@[extern]`, unsafe/partial `.defnInfo`,
    `.opaqueInfo`, or `.axiomInfo`. -/
private partial def auditTransitiveEvalSafety (env : Environment) (root : Name) : IO Unit := do
  let rec go (stack : List Name) (visited : Lean.NameSet) : IO Unit := do
    match stack with
    | [] => pure ()
    | u :: rest =>
      if visited.contains u then go rest visited
      else
        let visited' := visited.insert u
        let isStd := match env.getModuleIdxFor? u with
          | some idx => isTrustedStdModule (env.header.moduleNames[idx.toNat]!)
          | none     => false
        if isStd && u != root then go rest visited'
        else
          if (Lean.Compiler.getImplementedBy? env u).isSome && !(← isKernelCtorIdx env u) then
            throw <| IO.userError s!"FORBIDDEN TRANSITIVE `@[implemented_by]` OVERRIDE on `{u}` (from `{root}`)!"
          if Lean.isExtern env u then
            throw <| IO.userError s!"FORBIDDEN TRANSITIVE `@[extern]` OVERRIDE on `{u}` (from `{root}`)!"
          match env.find? u with
          | none => throw <| IO.userError s!"MISSING TRANSITIVE DEPENDENCY `{u}` (from `{root}`)!"
          | some (.defnInfo dv) =>
            if dv.safety != .safe then
              throw <| IO.userError s!"UNSAFE/PARTIAL TRANSITIVE DEPENDENCY `{u}` (`{repr dv.safety}`, from `{root}`)!"
            go (dv.type.getUsedConstants.toList ++ dv.value.getUsedConstants.toList ++ rest) visited'
          | some (.opaqueInfo _) =>
            throw <| IO.userError s!"FORBIDDEN TRANSITIVE `.opaqueInfo` `{u}` (from `{root}`)!"
          | some (.axiomInfo _) =>
            throw <| IO.userError s!"FORBIDDEN TRANSITIVE `.axiomInfo` `{u}` (from `{root}`)!"
          | some (.thmInfo tv) =>
            go (tv.type.getUsedConstants.toList ++ tv.value.getUsedConstants.toList ++ rest) visited'
          | some _ => go rest visited'
  go [root] {}

private unsafe def evalTypedConst (env : Environment) (α : Type) (expectedType : Expr) (declName : Name) : IO α := do
  let some ci := env.find? declName
    | throw <| IO.userError s!"REFLECTION ERROR: constant `{declName}` not found!"
  match ci with
  | .defnInfo dv =>
    if dv.safety != .safe then
      throw <| IO.userError s!"UNSAFE REFLECTION TARGET `{declName}`: must be `.safe` (got `{repr dv.safety}`)!"
    if !dv.levelParams.isEmpty then
      throw <| IO.userError s!"UNIVERSE-POLYMORPHIC REFLECTION TARGET `{declName}` forbidden!"
  | _ =>
    throw <| IO.userError s!"NON-DEFINITION REFLECTION TARGET `{declName}`: must be `.defnInfo`!"
  auditTransitiveEvalSafety env declName
  if !(← runMeta env (Meta.isDefEq ci.type expectedType)) then
    let actualStr ← runMeta env do return (← Meta.ppExpr ci.type).pretty 88
    let expStr ← runMeta env do return (← Meta.ppExpr expectedType).pretty 88
    throw <| IO.userError s!"REFLECTION TYPE MISMATCH on `{declName}`: expected `{expStr}`, got `{actualStr}`!"
  match env.evalConst α Options.empty declName with
  | .ok v => return v
  | .error err => throw <| IO.userError s!"REFLECTION EVAL FAILED on `{declName}`: {err}"

private unsafe def reflectSlot (env : Environment) (declModMap : Lean.NameMap Name)
    (rawItems rawLists : List (Name × SpecSlotEntry))
    (slot : SpecItemSlot) (α : Type) (itemTypeExpr : Expr) : IO (List α × List Name) := do
  let slotItems := rawItems.filter (·.2.slot == slot)
  let slotLists := rawLists.filter (·.2.slot == slot)
  match slot.mode with
  | .itemsOnly =>
    if !slotLists.isEmpty then
      throw <| IO.userError s!"FORBIDDEN `@[ogmr_spec_list]` on items-only slot `{repr slot}`: {slotLists.map (·.1.toString)}"
  | .closedListOnly =>
    if !slotItems.isEmpty then
      throw <| IO.userError s!"FORBIDDEN `@[ogmr_spec_item]` on closed-list slot `{repr slot}`: {slotItems.map (·.1.toString)}"
    if slotLists.length != 1 then
      throw <| IO.userError s!"CLOSED-LIST SLOT `{repr slot}` MUST have exactly 1 `@[ogmr_spec_list]`, got {slotLists.length}!"
  | .singletonItem =>
    if !slotLists.isEmpty then
      throw <| IO.userError s!"FORBIDDEN `@[ogmr_spec_list]` on singleton slot `{repr slot}`!"
    if slotItems.length != 1 then
      throw <| IO.userError s!"SINGLETON SLOT `{repr slot}` MUST have exactly 1 `@[ogmr_spec_item]`, got {slotItems.length}!"
  let combined : List (Name × Nat × Bool) :=
    (slotItems.map fun (nm, e) => (nm, e.order, false)) ++
    (slotLists.map fun (nm, e) => (nm, e.order, true))
  if combined.isEmpty then
    throw <| IO.userError s!"EMPTY SPEC SLOT `{repr slot}`!"
  let reqPrefix := slot.requiredModulePrefix
  let mut seenOrders : List (Nat × Name) := []
  for (nm, ord, _) in combined do
    match declModMap.find? nm with
    | none => throw <| IO.userError s!"SPEC SLOT DECLARATION `{nm}` not owned by any audited OGMR module!"
    | some modNm =>
      if modNm == `OGMR.Runtime.Examples then
        throw <| IO.userError s!"FORBIDDEN EXAMPLE SPEC ITEM `{nm}` in `OGMR.Runtime.Examples`!"
      if !modNm.toString.startsWith reqPrefix then
        throw <| IO.userError s!"SLOT-TO-MODULE TIER VIOLATION on `{nm}` (`{modNm}`, required `{reqPrefix}*`)!"
    match seenOrders.find? (·.1 == ord) with
    | some (_, prev) =>
      throw <| IO.userError s!"DUPLICATE `(slot={repr slot}, order={ord})` collision between `{prev}` and `{nm}`!"
    | none => seenOrders := seenOrders ++ [(ord, nm)]
  let sorted := combined.mergeSort fun a b =>
    if a.2.1 != b.2.1 then a.2.1 < b.2.1 else a.1.toString < b.1.toString
  let mut values : List α := []
  let mut consumed : List Name := []
  for (nm, _, isList) in sorted do
    consumed := consumed ++ [nm]
    if isList then
      values := values ++ (← evalTypedConst env (List α) (exprList itemTypeExpr) nm)
    else
      values := values ++ [← evalTypedConst env α itemTypeExpr nm]
  if values.isEmpty then
    throw <| IO.userError s!"SPEC SLOT `{repr slot}` evaluated to 0 items!"
  return (values, consumed)

private unsafe def reflectZhReg (env : Environment) (declModMap : Lean.NameMap Name)
    (rawRegs : List (Name × ZhRegistryKind))
    (kind : ZhRegistryKind) (α : Type) (valTypeExpr : Expr) : IO (List (String × α) × Name) := do
  match rawRegs.filter (·.2 == kind) with
  | [] => throw <| IO.userError s!"MISSING `@[ogmr_zh_registry {repr kind}]` in `OGMR.Spec.I18nZh`!"
  | [(nm, _)] =>
    if declModMap.find? nm != some `OGMR.Spec.I18nZh then
      throw <| IO.userError s!"`@[ogmr_zh_registry {repr kind}]` `{nm}` MUST reside in `OGMR.Spec.I18nZh`!"
    return (← evalTypedConst env (List (String × α)) (exprZhMap valTypeExpr) nm, nm)
  | many =>
    throw <| IO.userError s!"DUPLICATE `@[ogmr_zh_registry {repr kind}]`: {many.map (·.1.toString)}"

private def indentBlock (prefixStr s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map (prefixStr ++ ·))

private def indentContinuation (contPrefix s : String) : String :=
  match s.splitOn "\n" with
  | [] => ""
  | first :: rest => String.intercalate "\n" (first :: rest.map (contPrefix ++ ·))

private def formatBinder (userName : Name) (bi : BinderInfo) (tyStr : String) : String :=
  match bi with
  | .instImplicit => if userName.hasMacroScopes then s!"[{tyStr}]" else s!"[{userName} : {tyStr}]"
  | .implicit     => s!"\{{userName} : {tyStr}}"
  | _             => s!"({userName} : {tyStr})"

private def renderFormalDecl (env : Environment) (declName : Name) : IO (DeclKind × String) :=
  runMeta env do
    let some ci := env.find? declName | throwError "declaration not found: {declName}"
    match Lean.getStructureInfo? env declName, ci with
    | some _, .inductInfo indVal =>
      let isCls := Lean.isClass env declName
      let paramsStr ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs _ => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          parts := parts ++ [formatBinder ldecl.userName ldecl.binderInfo ((← Meta.ppExpr ldecl.type).pretty 44)]
        return if parts.isEmpty then "" else " " ++ String.intercalate " " parts
      let mut fieldLines : List String := []
      for fname in Lean.getStructureFields env declName do
        match Lean.getFieldInfo? env declName fname |>.bind (fun fi => env.find? fi.projFn) with
        | some projCi =>
          let fty ← Meta.forallBoundedTelescope projCi.type (some (indVal.numParams + 1)) fun _ body =>
            return (← Meta.ppExpr body).pretty 76
          fieldLines := fieldLines ++ [s!"  {fname} : {indentContinuation "    " fty}"]
        | none => fieldLines := fieldLines ++ [s!"  {fname}"]
      let kw := if isCls then "class" else "structure"
      return (if isCls then .cls else .structure, String.intercalate "\n" (s!"{kw} {declName}{paramsStr} where" :: fieldLines))
    | none, .inductInfo indVal =>
      let (paramsStr, sortStr) ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs body => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          parts := parts ++ [formatBinder ldecl.userName ldecl.binderInfo ((← Meta.ppExpr ldecl.type).pretty 44)]
        return (if parts.isEmpty then "" else " " ++ String.intercalate " " parts, (← Meta.ppExpr body).pretty 60)
      let mut ctorLines : List String := []
      for ctorName in indVal.ctors do
        let shortCtor := match ctorName with | .str _ s => s | _ => ctorName.toString
        match env.find? ctorName with
        | some ctorCi =>
          let cty ← Meta.forallBoundedTelescope ctorCi.type (some indVal.numParams) fun _ body =>
            return (← Meta.ppExpr body).pretty 78
          ctorLines := ctorLines ++ [s!"  | {shortCtor} : {indentContinuation "    " cty}"]
        | none => ctorLines := ctorLines ++ [s!"  | {shortCtor}"]
      return (.inductive, String.intercalate "\n" (s!"inductive {declName}{paramsStr} : {sortStr} where" :: ctorLines))
    | _, .thmInfo tv =>
      return (.theorem, s!"theorem {declName} :\n{indentBlock "  " ((← Meta.ppExpr tv.type).pretty 88)}")
    | _, .defnInfo dv =>
      return (.defn, s!"def {declName} :\n{indentBlock "  " ((← Meta.ppExpr dv.type).pretty 88)}")
    | _, other =>
      return (.defn, s!"-- {declName} :\n{indentBlock "  " ((← Meta.ppExpr other.type).pretty 88)}")

/-! ## 3. Deep `.all`-Transparency Lean Typed-Inventory Closure -/

private def nonDataTypeClassHeads : List Name :=
  [ ``Repr, ``BEq, ``DecidableEq, ``ToString, ``Hashable, ``SizeOf, ``Decidable, ``SpecRecord ]

private partial def matchSpecRecordTypeAux (declModMap : Lean.NameMap Name) (depth : Nat)
    (visited : List Name) (ty : Expr) : MetaM (Option Name) := do
  if depth == 0 then return none
  Meta.forallTelescopeReducing ty fun _ body => do
    let w ← Meta.whnf body
    if (← Meta.isProp w) then return none
    match w with
    | .lam .. =>
      Meta.lambdaTelescope w fun xs body' => do
        for x in xs do
          if let some hit ← matchSpecRecordTypeAux declModMap (depth - 1) visited (← Meta.inferType x) then
            return some hit
        matchSpecRecordTypeAux declModMap (depth - 1) visited body'
    | _ =>
      match w.getAppFn with
      | .const n _ =>
        if specRecordTypeNames.contains n then return some n
        if nonDataTypeClassHeads.contains n then return none
        for a in w.getAppArgs do
          if let some hit ← matchSpecRecordTypeAux declModMap (depth - 1) visited a then return some hit
        if (declModMap.contains n || (Lean.privateToUserName n).getRoot == `OGMR) && !visited.contains n then
          let env ← getEnv
          if let some (.inductInfo indVal) := env.find? n then
            let visited' := n :: visited
            for ctorNm in indVal.ctors do
              if let some (.ctorInfo ci) := env.find? ctorNm then
                let ctorHit ← Meta.forallTelescopeReducing ci.type fun xs _ => do
                  for x in xs do
                    if let some hit ← matchSpecRecordTypeAux declModMap (depth - 1) visited' (← Meta.inferType x) then
                      return some hit
                  return none
                if ctorHit.isSome then return ctorHit
        return none
      | _ =>
        for a in w.getAppArgs do
          if let some hit ← matchSpecRecordTypeAux declModMap (depth - 1) visited a then return some hit
        return none

private def matchSpecRecordTypeMeta (declModMap : Lean.NameMap Name) (ty : Expr) : MetaM (Option Name) :=
  Meta.withTransparency .all (matchSpecRecordTypeAux declModMap 16 [] ty)

/-! ## 4. Generic `SpecRecord` Auditing, CompCert TCB Collection & Bijective `zh-CN` Coverage -/

private def addTcbEntry (acc : List TcbInventoryEntry) (scope : String) (gate : TcbGate) (obl : String) :
    List TcbInventoryEntry :=
  match acc.findIdx? (fun e => e.gate == gate && e.obligation == obl) with
  | none => acc ++ [{ gate := gate, obligation := obl, scopes := [scope] }]
  | some idx =>
    acc.mapIdx fun i e =>
      if i == idx && !e.scopes.contains scope then { e with scopes := e.scopes ++ [scope] } else e

private def assertUniqueNonBlankKeys (label : String) (keys : List String) : IO Unit := do
  let mut seen : List String := []
  for k in keys do
    if isBlankText k then throw <| IO.userError s!"BLANK KEY/NAME in `{label}`!"
    if seen.contains k then throw <| IO.userError s!"DUPLICATE KEY/NAME `{k}` in `{label}`!"
    seen := seen ++ [k]

private def assertNonBlankFields (ctx : String) (fields : List String) : IO Unit := do
  for s in fields do
    if isBlankText s then throw <| IO.userError s!"BLANK ENGLISH TEXT in `{ctx}`!"

private def auditBackingList (env : Environment) (declModMap : Lean.NameMap Name)
    (label : String) (maxTier : Nat) (allowTcb : Bool)
    (refs : List BackingRef) (tcbAcc : List TcbInventoryEntry) :
    IO (List TcbInventoryEntry) := do
  if refs.isEmpty then throw <| IO.userError s!"EMPTY BACKING LIST on `{label}`!"
  let mut acc := tcbAcc
  for r in refs do
    match r with
    | .proven thm =>
      match declModMap.find? thm with
      | none => throw <| IO.userError s!"NON-PROJECT BackingRef `{thm}` on `{label}`!"
      | some m =>
        match classifyProjectModule m with
        | .ok (.tier tThm) =>
          if tThm > maxTier then
            throw <| IO.userError s!"BACKING TIER VIOLATION on `{label}`: `{thm}` is Tier {tThm} > {maxTier}!"
        | .ok .examples =>
          throw <| IO.userError s!"FORBIDDEN EXAMPLE BACKING `{thm}` on `{label}`!"
        | .ok cls =>
          throw <| IO.userError s!"FORBIDDEN NON-TIER BACKING `{thm}` ({repr cls}) on `{label}`!"
        | .error err => throw <| IO.userError s!"UNCLASSIFIED BACKING `{thm}` on `{label}`: {err}"
      match env.find? thm with
      | some (.thmInfo _) =>
        match checkAxiomsFor env thm with
        | .ok _ => pure ()
        | .error err => throw <| IO.userError s!"AXIOM FAILURE on BackingRef `{thm}` (`{label}`): {err}"
      | _ => throw <| IO.userError s!"MISSING OR NON-THEOREM BackingRef `{thm}` on `{label}`!"
    | .tcb gate obl =>
      if !allowTcb then
        throw <| IO.userError s!"FORBIDDEN TCB IN ZERO-TCB TIER on `{label}`: ({repr gate}, {obl})!"
      if isBlankText obl then throw <| IO.userError s!"EMPTY TCB OBLIGATION on `{label}`!"
      acc := addTcbEntry acc label gate obl
  return acc

private def auditSlotRecords [SpecRecord α] (env : Environment) (declModMap : Lean.NameMap Name)
    (slot : SpecItemSlot) (xs : List α)
    (tcbT1 tcbT2 tcbT3 : List TcbInventoryEntry) :
    IO (List TcbInventoryEntry × List TcbInventoryEntry × List TcbInventoryEntry) := do
  let slotLbl := reprStr slot
  assertUniqueNonBlankKeys slotLbl (xs.map SpecRecord.recordKey)
  let mut t1 := tcbT1
  let mut t2 := tcbT2
  let mut t3 := tcbT3
  for x in xs do
    let k := SpecRecord.recordKey x
    assertNonBlankFields s!"{slotLbl}.{k}" (SpecRecord.enTexts x)
    if slot.requiresBacking then
      let rawScope := slot.tcbScopePrefix ++ SpecRecord.scopeName x
      let scope :=
        if rawScope == "BindingProjection.proveBeforeExtending" then
          "BindingProjection.ownershipAndBorrowing"
        else rawScope
      let maxT := slot.maxBackingTier
      let allowT := slot.allowTcb
      let refs := SpecRecord.backingRefs x
      if maxT ≤ 1 then
        t1 ← auditBackingList env declModMap scope maxT allowT refs t1
      else if maxT == 2 then
        t2 ← auditBackingList env declModMap scope maxT allowT refs t2
      else
        t3 ← auditBackingList env declModMap scope maxT allowT refs t3
  return (t1, t2, t3)

private unsafe def reflectAllSpecData (env : Environment) (declModMap : Lean.NameMap Name) :
    IO (ReflectedSpecData × Nat) := do
  let rawItems := getAllSpecItems env
  let rawLists := getAllSpecLists env
  let mut spec : ReflectedSpecData := {}
  let mut consumed : List Name := []
  for slot in SpecItemSlot.all do
    let c ← match slot with
      | .stabilityTier =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot StabilityTierRow (mkConst ``StabilityTierRow [])
        spec := { spec with stabilityTiers := v }; pure c
      | .versioningTrack =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot VersioningTrackRow (mkConst ``VersioningTrackRow [])
        spec := { spec with versioningTracks := v }; pure c
      | .theoryToRuntime =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot TheoryRuntimeRow (mkConst ``TheoryRuntimeRow [])
        spec := { spec with theoryToRuntime := v }; pure c
      | .operationalChannelRole =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot ChannelRoleRow (mkConst ``ChannelRoleRow [])
        spec := { spec with channelRoles := v }; pure c
      | .worldPatternCard =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot WorldPatternCard (mkConst ``WorldPatternCard [])
        spec := { spec with worldPatternCards := v }; pure c
      | .interfaceProfile =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot InterfaceProfileRow (mkConst ``InterfaceProfileRow [])
        spec := { spec with interfaceProfiles := v }; pure c
      | .abstractObject =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot AbstractObjectRow (mkConst ``AbstractObjectRow [])
        spec := { spec with abstractObjects := v }; pure c
      | .abstractStatus =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot AbstractStatusRow (mkConst ``AbstractStatusRow [])
        spec := { spec with abstractStatuses := v }; pure c
      | .abstractScopedAction =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot ScopedMatrixRow (mkConst ``ScopedMatrixRow [])
        spec := { spec with abstractScoped := v }; pure c
      | .abstractFirewall =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot FirewallRow (mkConst ``FirewallRow [])
        spec := { spec with abstractFirewall := v }; pure c
      | .bindingProjectionRule =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot BindingProjectionRule (mkConst ``BindingProjectionRule [])
        spec := { spec with bindingProjRules := v }; pure c
      | .abiHeaderConvention =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CContractItem (mkConst ``CContractItem [])
        spec := { spec with abiHeaderConvs := v }; pure c
      | .abiGeneralContract =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CContractItem (mkConst ``CContractItem [])
        spec := { spec with abiGeneralContracts := v }; pure c
      | .abiAllocatorContract =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CContractItem (mkConst ``CContractItem [])
        spec := { spec with abiAllocContracts := v }; pure c
      | .abiOpaqueHandle =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CHandleSpec (mkConst ``CHandleSpec [])
        spec := { spec with abiHandles := v }; pure c
      | .abiValueId =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CValueIdSpec (mkConst ``CValueIdSpec [])
        spec := { spec with abiValueIds := v }; pure c
      | .abiScopedAction =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CScopedMatrixRow (mkConst ``CScopedMatrixRow [])
        spec := { spec with abiScopedMatrix := v }; pure c
      | .abiFirewall =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CFirewallRow (mkConst ``CFirewallRow [])
        spec := { spec with abiFirewallTable := v }; pure c
      | .abiEnum =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CEnumSpec (mkConst ``CEnumSpec [])
        spec := { spec with abiEnums := v }; pure c
      | .abiStruct =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CStructSpec (mkConst ``CStructSpec [])
        spec := { spec with abiStructs := v }; pure c
      | .abiFunction =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CFuncSpec (mkConst ``CFuncSpec [])
        spec := { spec with abiFunctions := v }; pure c
      | .abiCallbackTypedef =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot CCallbackTypedefSpec (mkConst ``CCallbackTypedefSpec [])
        spec := { spec with abiCallbacks := v }; pure c
      | .abiUsageSketch =>
        let (v, c) ← reflectSlot env declModMap rawItems rawLists slot String exprStr
        match v with
        | [s] => spec := { spec with abiUsageSketch := s }; pure c
        | xs  => throw <| IO.userError s!"EXPECTED EXACTLY 1 `abiUsageSketch`, got {xs.length}!"
    consumed := consumed ++ c

  for nm in (rawItems.map Prod.fst) ++ (rawLists.map Prod.fst) do
    if !consumed.contains nm then
      throw <| IO.userError s!"UNCONSUMED SPEC ATTRIBUTE DECLARATION `{nm}`!"

  let isKernelFlatCtor (nm : Name) : IO Bool := do
    match nm with
    | .str parent "_flat_ctor" =>
      match env.find? parent, env.find? nm with
      | some (.ctorInfo cv), some ci =>
        let noRange := (← (Lean.findDeclarationRanges? (m := RangeM) nm).run env).isNone
        let retMatches := match ci.type.getForallBody.getAppFn with
          | .const retInd _ => retInd == cv.induct
          | _ => false
        pure (Lean.isStructure env cv.induct && noRange && retMatches)
      | _, _ => pure false
    | _ => pure false
  for (nm, modNm) in declModMap.toList do
    if !Lean.Meta.isMatcherCore env nm && !Lean.isAuxRecursor env nm &&
       !Lean.isNoConfusion env nm && (env.getProjectionFnInfo? nm).isNone && !(← isKernelFlatCtor nm) then
      let tyOpt : Option Expr := match env.find? nm with
        | some (.defnInfo dv)   => some dv.type
        | some (.opaqueInfo ov) => some ov.type
        | some (.axiomInfo av)  => some av.type
        | _ => none
      if let some ty := tyOpt then
        if let some recTy ← runMeta env (matchSpecRecordTypeMeta declModMap ty) then
          if !consumed.contains nm then
            throw <| IO.userError s!"UNATTRIBUTED SPEC RECORD `{nm}` (in `{modNm}`, type `{recTy}`): must carry `@[ogmr_spec_item]` or `@[ogmr_spec_list]`!"
  return (spec, consumed.length)

private def auditAllSlotsAndAbi (env : Environment) (declModMap : Lean.NameMap Name)
    (spec : ReflectedSpecData) : IO (List TcbInventoryEntry × List TcbInventoryEntry) := do
  let mut t1 : List TcbInventoryEntry := []
  let mut t2 : List TcbInventoryEntry := []
  let mut t3 : List TcbInventoryEntry := []
  for slot in SpecItemSlot.all do
    let (n1, n2, n3) ← match slot with
      | .stabilityTier          => auditSlotRecords env declModMap slot spec.stabilityTiers t1 t2 t3
      | .versioningTrack        => auditSlotRecords env declModMap slot spec.versioningTracks t1 t2 t3
      | .theoryToRuntime        => auditSlotRecords env declModMap slot spec.theoryToRuntime t1 t2 t3
      | .operationalChannelRole => auditSlotRecords env declModMap slot spec.channelRoles t1 t2 t3
      | .worldPatternCard       => auditSlotRecords env declModMap slot spec.worldPatternCards t1 t2 t3
      | .interfaceProfile       => auditSlotRecords env declModMap slot spec.interfaceProfiles t1 t2 t3
      | .abstractObject         => auditSlotRecords env declModMap slot spec.abstractObjects t1 t2 t3
      | .abstractStatus         => auditSlotRecords env declModMap slot spec.abstractStatuses t1 t2 t3
      | .abstractScopedAction   => auditSlotRecords env declModMap slot spec.abstractScoped t1 t2 t3
      | .abstractFirewall       => auditSlotRecords env declModMap slot spec.abstractFirewall t1 t2 t3
      | .bindingProjectionRule  => auditSlotRecords env declModMap slot spec.bindingProjRules t1 t2 t3
      | .abiHeaderConvention    =>
        for c in spec.abiHeaderConvs do assertNonBlankFields s!"abiHeaderConvention.{c.key}.title" [c.title]
        auditSlotRecords env declModMap slot spec.abiHeaderConvs t1 t2 t3
      | .abiGeneralContract     =>
        for c in spec.abiGeneralContracts do assertNonBlankFields s!"abiGeneralContract.{c.key}.title" [c.title]
        auditSlotRecords env declModMap slot spec.abiGeneralContracts t1 t2 t3
      | .abiAllocatorContract   => auditSlotRecords env declModMap slot spec.abiAllocContracts t1 t2 t3
      | .abiOpaqueHandle        => auditSlotRecords env declModMap slot spec.abiHandles t1 t2 t3
      | .abiValueId             => auditSlotRecords env declModMap slot spec.abiValueIds t1 t2 t3
      | .abiScopedAction        => auditSlotRecords env declModMap slot spec.abiScopedMatrix t1 t2 t3
      | .abiFirewall            => auditSlotRecords env declModMap slot spec.abiFirewallTable t1 t2 t3
      | .abiEnum                => auditSlotRecords env declModMap slot spec.abiEnums t1 t2 t3
      | .abiStruct              => auditSlotRecords env declModMap slot spec.abiStructs t1 t2 t3
      | .abiFunction            => auditSlotRecords env declModMap slot spec.abiFunctions t1 t2 t3
      | .abiCallbackTypedef     => auditSlotRecords env declModMap slot spec.abiCallbacks t1 t2 t3
      | .abiUsageSketch         =>
        if isBlankText spec.abiUsageSketch then throw <| IO.userError "BLANK `abiUsageSketch`!"
        pure (t1, t2, t3)
    t1 := n1; t2 := n2; t3 := n3
  if !t1.isEmpty then throw <| IO.userError "INVARIANT BREACH: Tier 0–1 TCB must be strictly empty!"

  assertUniqueNonBlankKeys "abiValueId.sentinel"  (spec.abiValueIds.map (·.sentinelMacro))
  assertUniqueNonBlankKeys "abiScopedAction.func" (spec.abiScopedMatrix.map (·.funcName))
  assertUniqueNonBlankKeys "abiEnum.items"        (spec.abiEnums.flatMap fun e => e.items.map (·.name))
  assertUniqueNonBlankKeys "abiStruct.fields"     (spec.abiStructs.flatMap fun s => s.fields.map fun f => s!"{s.name}.{f.name}")
  assertUniqueNonBlankKeys "C11.globalPublicSymbols" <|
    (spec.abiHandles.map (·.name)) ++ (spec.abiValueIds.map (·.name)) ++ (spec.abiEnums.map (·.name)) ++
    (spec.abiStructs.map (·.name)) ++ (spec.abiCallbacks.map (·.name)) ++ (spec.abiFunctions.map (·.name))

  if nativeVersionPatch > 0xFFF then
    throw <| IO.userError s!"INVALID `AbiSpec.nativeVersionPatch = {nativeVersionPatch}` (must fit in 12 bits: 0..4095)!"
  for v in spec.abiValueIds do
    if v.sizeBytes == 0 then throw <| IO.userError s!"INVALID `sizeBytes == 0` on `abiValueId.{v.name}`!"
  for e in spec.abiEnums do
    if e.items.isEmpty then throw <| IO.userError s!"EMPTY ENUM `{e.name}`!"
    let mut seenVals : List Nat := []
    for it in e.items do
      if seenVals.contains it.value then throw <| IO.userError s!"DUPLICATE ENUM VALUE `{it.value}` in `{e.name}`!"
      seenVals := seenVals ++ [it.value]
    if !(e.items.any fun it => it.name.endsWith "_FORCE32" && it.value == 0x7FFFFFFF) then
      throw <| IO.userError s!"MISSING `*_FORCE32 = 0x7FFFFFFF` in `{e.name}`!"
  for s in spec.abiStructs do
    if s.fields.isEmpty then throw <| IO.userError s!"EMPTY STRUCT `{s.name}`!"
    if s.sizeOf == 0 || s.alignOf == 0 || s.sizeOf % s.alignOf != 0 then
      throw <| IO.userError s!"INVALID LAYOUT on `{s.name}` (size={s.sizeOf}, align={s.alignOf})!"

  let statusEnum ← match spec.abiEnums.filter (·.role == .status) with
    | [e] => pure e
    | xs  => throw <| IO.userError s!"EXPECTED 1 status enum, found {xs.map (·.name)}!"
  let diagEnum ← match spec.abiEnums.filter (·.role == .diagnosticCode) with
    | [e] => pure e
    | xs  => throw <| IO.userError s!"EXPECTED 1 diagnostic enum, found {xs.map (·.name)}!"
  if spec.abstractStatuses.map (fun r => apiStatusToC r.apiStatus) != statusEnum.itemsWithoutForce32 then
    throw <| IO.userError "TIER 2<->3 LOCKSTEP FAILURE: `abstractStatuses` disagrees with status enum!"
  if spec.abiScopedMatrix.map (·.key) != spec.abstractScoped.map (·.key) then
    throw <| IO.userError "TIER 2<->3 LOCKSTEP FAILURE: `abiScopedMatrix` keys disagree with `abstractScoped`!"
  if spec.abiFirewallTable.map (·.key) != spec.abstractFirewall.map (·.key) then
    throw <| IO.userError "TIER 2<->3 LOCKSTEP FAILURE: `abiFirewallTable` keys disagree with `abstractFirewall`!"
  if spec.abiFirewallTable.map (fun r => (r.cDiagName, (diagCodeToC (some r.diagCode)).2)) != diagEnum.itemsWithoutForce32.tail then
    throw <| IO.userError "TIER 2<->3 LOCKSTEP FAILURE: `abiFirewallTable` disagrees with diagnostic enum!"

  let statusCodeNames := statusEnum.itemsWithoutForce32.map Prod.fst
  let reentrantStatusName := (apiStatusToC .reentrantCall).1
  let mutableBuilderHandles := (spec.abiHandles.filter (·.isMutableBuilder)).map (·.name)
  let reflectedFnNames := spec.abiFunctions.map CFuncSpec.name
  for fn in spec.abiFunctions do
    if fn.preconditions.isEmpty then throw <| IO.userError s!"EMPTY PRECONDITIONS on `{fn.name}`!"
    for (st, _) in fn.statusMatrix do
      if !statusCodeNames.contains st then
        throw <| IO.userError s!"UNKNOWN status code `{st}` in `{fn.name}.statusMatrix`!"
    let takesMutableBuilder := fn.params.head?.map (fun p => mutableBuilderHandles.contains p.cType) |>.getD false
    if takesMutableBuilder && fn.retType == statusEnum.name && !fn.isMutableBuilderOp then
      throw <| IO.userError s!"UNTAGGED MUTABLE BUILDER OP `{fn.name}`: set `isMutableBuilderOp := true` in AbiSpec!"
    if fn.isMutableBuilderOp then
      if !takesMutableBuilder then
        throw <| IO.userError s!"INVALID `isMutableBuilderOp` on `{fn.name}`: first param is not a mutable builder handle!"
      if fn.retType != statusEnum.name then
        throw <| IO.userError s!"INVALID `isMutableBuilderOp` on non-status function `{fn.name}`!"
      if !(fn.statusMatrix.any fun (st, _) => st == reentrantStatusName) then
        throw <| IO.userError s!"MISSING `{reentrantStatusName}` IN BUILDER MATRIX on `{fn.name}`!"
  for r in spec.abiScopedMatrix do
    if !reflectedFnNames.contains r.funcName then
      throw <| IO.userError s!"ABI LOCKSTEP FAILURE: scoped matrix function `{r.funcName}` missing!"
  return (t2, t3)

private unsafe def reflectAllZhMaps (env : Environment) (declModMap : Lean.NameMap Name) :
    IO ReflectedZhMaps := do
  let rawRegs := getAllZhRegistries env
  let mut zh : ReflectedZhMaps := {}
  let mut consumed : List Name := []
  for kind in ZhRegistryKind.all do
    let nm ← match kind with
      | .declZh                  => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String) exprStr2; zh := { zh with declZh := v }; pure n
      | .stabilityTierZh         => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String × String) exprStr4; zh := { zh with stabilityTierZh := v }; pure n
      | .versioningTrackZh       => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String × String) exprStr4; zh := { zh with versioningTrackZh := v }; pure n
      | .theoryToRuntimeZh       => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with theoryToRuntimeZh := v }; pure n
      | .operationalRoleZh       => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with operationalRoleZh := v }; pure n
      | .interfaceProfileZh      => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with interfaceProfileZh := v }; pure n
      | .abstractObjectZh        => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with abstractObjectZh := v }; pure n
      | .abstractStatusZh        => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with abstractStatusZh := v }; pure n
      | .abstractScopedZh        => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String × String) exprStr4; zh := { zh with abstractScopedZh := v }; pure n
      | .abstractFirewallZh      => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with abstractFirewallZh := v }; pure n
      | .bindingProjectionRuleZh => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String) exprStr2; zh := { zh with bindingProjectionRuleZh := v }; pure n
      | .worldPatternCardZh      => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with worldPatternCardZh := v }; pure n
      | .handleCategoryZh        => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with handleCategoryZh := v }; pure n
      | .handleDocZh             => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with handleDocZh := v }; pure n
      | .valueIdDocZh            => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with valueIdDocZh := v }; pure n
      | .callbackDocZh           => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with callbackDocZh := v }; pure n
      | .abiHeaderConventionZh   => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String) exprStr2; zh := { zh with abiHeaderConventionZh := v }; pure n
      | .generalContractZh       => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String) exprStr2; zh := { zh with generalContractZh := v }; pure n
      | .allocatorContractZh     => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with allocatorContractZh := v }; pure n
      | .scopedMatrixRowZh       => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String × String) exprStr4; zh := { zh with scopedMatrixRowZh := v }; pure n
      | .firewallRowZh           => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × String × String) exprStr3; zh := { zh with firewallRowZh := v }; pure n
      | .enumDocZh               => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with enumDocZh := v }; pure n
      | .enumItemDocZh           => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with enumItemDocZh := v }; pure n
      | .structDocZh             => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with structDocZh := v }; pure n
      | .fieldDocZh              => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with fieldDocZh := v }; pure n
      | .funcSpecZh              => let (v, n) ← reflectZhReg env declModMap rawRegs kind (String × List String × List (String × String)) exprFuncSpecZhVal; zh := { zh with funcSpecZh := v }; pure n
      | .tcbObligationZh         => let (v, n) ← reflectZhReg env declModMap rawRegs kind String exprStr; zh := { zh with tcbObligationZh := v }; pure n
    consumed := consumed ++ [nm]
  for (nm, _) in rawRegs do
    if !consumed.contains nm then
      throw <| IO.userError s!"UNCONSUMED `@[ogmr_zh_registry]` `{nm}`!"
  return zh

private def auditBijectiveZh {α : Type} (family : String) (liveKeys : List String)
    (entries : List (String × α)) (extractStrings : α → List String)
    (extraCheck : String → α → List String := fun _ _ => []) : List String := Id.run do
  let mut errs : List String := []
  let mut seenZh : List String := []
  for (k, v) in entries do
    if seenZh.contains k then errs := errs ++ [s!"duplicateKey:{family}:{k}"]
    else seenZh := seenZh ++ [k]
    if !liveKeys.contains k then errs := errs ++ [s!"orphanKey:{family}:{k}"]
    for s in extractStrings v do
      if isBlankText s then errs := errs ++ [s!"emptyTranslation:{family}:{k}"]
    errs := errs ++ extraCheck k v
  for lk in liveKeys.eraseDups do
    if !seenZh.contains lk then errs := errs ++ [s!"missingKey:{family}:{lk}"]
  return errs

private def validateZhCoverage (allUnits : List ReflectedUnit) (spec : ReflectedSpecData)
    (zh : ReflectedZhMaps) (tcbTier2 tcbTier3 : List TcbInventoryEntry) : IO Unit := do
  let liveDeclNames := allUnits.flatMap fun u => u.name.toString :: (u.props.map fun p => p.name.toString)
  let t1 (s : String) : List String := [s]
  let t2 (p : String × String) : List String := [p.1, p.2]
  let t3 (p : String × String × String) : List String := [p.1, p.2.1, p.2.2]
  let t4 (p : String × String × String × String) : List String := [p.1, p.2.1, p.2.2.1, p.2.2.2]
  let mut errs : List String := []
  for kind in ZhRegistryKind.all do
    errs := errs ++ match kind with
      | .declZh                  => auditBijectiveZh "declZh" liveDeclNames zh.declZh t2
      | .stabilityTierZh         => auditBijectiveZh "stabilityTierZh" (spec.stabilityTiers.map (·.key)) zh.stabilityTierZh t4
      | .versioningTrackZh       => auditBijectiveZh "versioningTrackZh" (spec.versioningTracks.map (·.key)) zh.versioningTrackZh t4
      | .theoryToRuntimeZh       => auditBijectiveZh "theoryToRuntimeZh" (spec.theoryToRuntime.map (·.key)) zh.theoryToRuntimeZh t3
      | .operationalRoleZh       => auditBijectiveZh "operationalRoleZh" (spec.channelRoles.map (·.key)) zh.operationalRoleZh t3
      | .interfaceProfileZh      => auditBijectiveZh "interfaceProfileZh" (spec.interfaceProfiles.map (·.key)) zh.interfaceProfileZh t3
      | .abstractObjectZh        => auditBijectiveZh "abstractObjectZh" (spec.abstractObjects.map (·.key)) zh.abstractObjectZh t3
      | .abstractStatusZh        => auditBijectiveZh "abstractStatusZh" (spec.abstractStatuses.map (·.key)) zh.abstractStatusZh t1
      | .abstractScopedZh        => auditBijectiveZh "abstractScopedZh" (spec.abstractScoped.map (·.key)) zh.abstractScopedZh t4
      | .abstractFirewallZh      => auditBijectiveZh "abstractFirewallZh" (spec.abstractFirewall.map (·.key)) zh.abstractFirewallZh t3
      | .bindingProjectionRuleZh => auditBijectiveZh "bindingProjectionRuleZh" (spec.bindingProjRules.map (·.key)) zh.bindingProjectionRuleZh t2
      | .worldPatternCardZh      => auditBijectiveZh "worldPatternCardZh" (spec.worldPatternCards.map (·.key)) zh.worldPatternCardZh t3
      | .handleCategoryZh        => auditBijectiveZh "handleCategoryZh" (spec.abiHandles.map (·.category)) zh.handleCategoryZh t1
      | .handleDocZh             => auditBijectiveZh "handleDocZh" (spec.abiHandles.map (·.name)) zh.handleDocZh t1
      | .valueIdDocZh            => auditBijectiveZh "valueIdDocZh" (spec.abiValueIds.map (·.name)) zh.valueIdDocZh t1
      | .callbackDocZh           => auditBijectiveZh "callbackDocZh" (spec.abiCallbacks.map (·.name)) zh.callbackDocZh t1
      | .abiHeaderConventionZh   => auditBijectiveZh "abiHeaderConventionZh" (spec.abiHeaderConvs.map (·.key)) zh.abiHeaderConventionZh t2
      | .generalContractZh       => auditBijectiveZh "generalContractZh" (spec.abiGeneralContracts.map (·.key)) zh.generalContractZh t2
      | .allocatorContractZh     => auditBijectiveZh "allocatorContractZh" (spec.abiAllocContracts.map (·.key)) zh.allocatorContractZh t1
      | .scopedMatrixRowZh       => auditBijectiveZh "scopedMatrixRowZh" (spec.abiScopedMatrix.map (·.key)) zh.scopedMatrixRowZh t4
      | .firewallRowZh           => auditBijectiveZh "firewallRowZh" (spec.abiFirewallTable.map (·.key)) zh.firewallRowZh t3
      | .enumDocZh               => auditBijectiveZh "enumDocZh" (spec.abiEnums.map (·.name)) zh.enumDocZh t1
      | .enumItemDocZh           => auditBijectiveZh "enumItemDocZh" (spec.abiEnums.flatMap fun e => e.items.map (·.name)) zh.enumItemDocZh t1
      | .structDocZh             => auditBijectiveZh "structDocZh" (spec.abiStructs.map (·.name)) zh.structDocZh t1
      | .fieldDocZh              => auditBijectiveZh "fieldDocZh" (spec.abiStructs.flatMap fun s => s.fields.map fun f => s!"{s.name}.{f.name}") zh.fieldDocZh t1
      | .funcSpecZh              =>
        auditBijectiveZh "funcSpecZh" (spec.abiFunctions.map CFuncSpec.name) zh.funcSpecZh
          (fun (doc, pre, mat) => doc :: (pre ++ mat.flatMap fun (st, cond) => [st, cond]))
          (fun k (_, preZh, matZh) =>
            match spec.abiFunctions.find? (·.name == k) with
            | none => []
            | some fn =>
              (if preZh.length != fn.preconditions.length then [s!"funcSpecZh.preconditionsLenMismatch:{k}"] else []) ++
              (if matZh.length != fn.statusMatrix.length then [s!"funcSpecZh.statusMatrixLenMismatch:{k}"]
               else if matZh.map Prod.fst != fn.statusMatrix.map Prod.fst then [s!"funcSpecZh.statusMatrixCodesMismatch:{k}"]
               else []))
      | .tcbObligationZh         => auditBijectiveZh "tcbObligationZh" ((tcbTier2 ++ tcbTier3).map (·.obligation)) zh.tcbObligationZh t1
  for grp in CFuncGroup.all do
    if isBlankText (funcGroupLabelZh grp) then errs := errs ++ [s!"emptyTranslation:funcGroupLabelZh:{repr grp}"]
  for g in TcbGate.all do
    if isBlankText (tcbGateLabelZh g) then errs := errs ++ [s!"emptyTranslation:tcbGateLabelZh:{repr g}"]
  if !errs.isEmpty then
    throw <| IO.userError (s!"zh-CN BIJECTIVE AUDIT FAILED ({errs.length} issues):\n  " ++ String.intercalate "\n  " errs)

/-! ## 5. Shared Markdown Rendering & Post-Render Purity Gates -/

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

private def gfmSlug (heading : String) : String :=
  let dropPts : List Nat := [0x2014, 0x2013, 0xFF1A, 0xFF08, 0xFF09, 0x3001, 0x2194, 0x00B7]
  String.ofList <| heading.toList.filterMap fun c =>
    if c == ' ' then some '-'
    else if (c.isAlphanum || c == '-' || c == '_' || c.toNat ≥ 0x80) && !dropPts.contains c.toNat then
      some c.toLower
    else none

private def escapeMdTableCell (s : String) : String :=
  (s.replace "\\|" "|").replace "|" "\\|"

private def mdTable (headers : List String) (rows : List (List String)) : List String :=
  let mkRow (cells : List String) : String :=
    "| " ++ String.intercalate " | " (cells.map escapeMdTableCell) ++ " |"
  let sep := "|" ++ String.intercalate "|" (headers.map fun _ => "---") ++ "|"
  mkRow headers :: sep :: rows.map mkRow

private def mdToc (ui : SpecDocStrings) (headings : List String) : List String :=
  [s!"## {ui.tocHeading}", ""] ++ headings.map fun h => s!"- [{h}](#{gfmSlug h})"

private def formatHexOrDec (v : Nat) : String :=
  if v == 0x7FFFFFFF then "`0x7FFFFFFF`" else s!"`{v}`"

private def kindLabel (ui : SpecDocStrings) : DeclKind → String
  | .cls => ui.kindClass | .structure => ui.kindStructure | .inductive => ui.kindInductive
  | .theorem => ui.kindTheorem | .defn => ui.kindDef

private def formatAxioms (ui : SpecDocStrings) (axs : List String) : String :=
  if axs.isEmpty then ui.verifAxiomsNone else String.intercalate ", " (axs.map fun a => s!"`{a}`")

private def shortThmName (nm : Name) : String :=
  match nm with | .str _ s => s | _ => nm.toString

private def pickZh {α : Type} [Inhabited α] (isZh : Bool) (zh : Option α) (en : α) : α :=
  if isZh then
    match zh with | some v => v | none => panic! "SpecGen INVARIANT VIOLATION: missing zh-CN translation!"
  else en

private def formatProvenThms (refs : List BackingRef) : String :=
  let proven := refs.filterMap fun | .proven nm => some s!"`{shortThmName nm}`" | .tcb _ _ => none
  if proven.isEmpty then "—" else String.intercalate ", " proven

private def formatTcbId (idPrefix : String) (idx : Nat) : String :=
  let n := idx + 1
  if n < 10 then s!"{idPrefix}0{n}" else s!"{idPrefix}{n}"

private def tcbShortGateLabel (ui : SpecDocStrings) : TcbGate → String
  | .gate3aC11Abi     => ui.tcbGateShortAbi
  | .gate4Conformance => ui.tcbGateShortConformance

private def tcbEvidenceLabel (ui : SpecDocStrings) (gate : TcbGate) (obl : String) : String :=
  match gate with
  | .gate3aC11Abi => ui.tcbEvidenceAbi
  | .gate4Conformance =>
    if hasSubstr obl "JSON" then ui.tcbEvidenceJson
    else if hasSubstr obl "binary64" || hasSubstr obl "Fixed-width" || hasSubstr obl "Exact rational" then ui.tcbEvidenceFuzz
    else if hasSubstr obl "allocator" || hasSubstr obl "allocation" || hasSubstr obl "refcount" ||
            hasSubstr obl "shared ownership" || hasSubstr obl "reference" || hasSubstr obl "Alignment" ||
            hasSubstr obl "OgmrAllocator" then ui.tcbEvidenceSanitizer
    else ui.tcbEvidenceConformance

private def formatTcbRefs (ui : SpecDocStrings) (idPrefix : String) (inventory : List TcbInventoryEntry)
    (refs : List BackingRef) : String :=
  let lookupId (g : TcbGate) (obl : String) : Option String :=
    (inventory.findIdx? fun e => e.gate == g && e.obligation == obl).map (formatTcbId idPrefix)
  let items := (refs.filterMap fun
    | .tcb g obl =>
      let lbl := tcbShortGateLabel ui g
      match lookupId g obl with
      | some tid => some s!"`{tid}` ({lbl})"
      | none     => some lbl
    | .proven _ => none).eraseDups
  if items.isEmpty then "—" else String.intercalate ", " items

private def formatBackingZeroTcb (label : String) (refs : List BackingRef) : IO String := do
  if refs.isEmpty then throw <| IO.userError s!"ZERO-TCB RENDER FAILURE: empty backing on `{label}`!"
  let mut provenNames : List String := []
  for r in refs do
    match r with
    | .proven nm => provenNames := provenNames ++ [s!"`{shortThmName nm}`"]
    | .tcb gate obl => throw <| IO.userError s!"ZERO-TCB RENDER VIOLATION on `{label}`: ({repr gate}, {obl})!"
  return String.intercalate ", " provenNames

private def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def extractIdentWords (s : String) : List String := Id.run do
  let mut words : List String := []
  let mut cur : List Char := []
  for c in s.toList do
    if isIdentChar c then cur := c :: cur
    else if !cur.isEmpty then words := String.ofList cur.reverse :: words; cur := []
  if !cur.isEmpty then words := String.ofList cur.reverse :: words
  return words.reverse

private def isForbiddenC11Word (w : String) : Bool :=
  ["C11", "_Static_assert", "uint32_t", "uint64_t", "int32_t", "int64_t", "uint16_t", "int16_t",
   "uint8_t", "int8_t", "size_t", "ptrdiff_t", "uintptr_t", "SIZE_MAX", "UINT32_MAX", "INT32_MAX",
   "UINT64_MAX", "INT64_MAX", "DBL_MAX", "DBL_TRUE_MIN", "INFINITY", "offsetof", "alignof", "sizeof",
   "max_align_t", "FORCE32", "dllexport", "dllimport", "__declspec", "__cdecl"].contains w ||
  w.endsWith "_FORCE32" || w.startsWith "OGMR_" ||
  ((w.startsWith "Ogmr" || w.startsWith "ogmr") && ((w.toList.drop 4).head?.map Char.isUpper |>.getD false))

private def assertNoC11AbiLeakage (docName content : String) : IO Unit := do
  for w in extractIdentWords content do
    if isForbiddenC11Word w then
      throw <| IO.userError s!"POST-RENDER C11/ABI LEAKAGE in `{docName}`: `{w}`!"

private def assertZeroTcbTierDoc (docName content : String) : IO Unit := do
  let lc := content.toLower
  let forbidden :=
    ["gate 3a", "gate 4", "host conformance", "host obligation", "trusted computing base",
     "trusted to enforce", "binding must be trusted", "host binding", "native binding", "c11 binding",
     "embedding implementation", "host implementation", "callback stack", "binding layer",
     "abi obligation", "host runtime", "tcb"] ++ zeroTcbForbiddenTokensZh.map String.toLower
  for tok in forbidden do
    if hasSubstr lc tok then
      throw <| IO.userError s!"POST-RENDER ZERO-TCB VIOLATION in `{docName}`: `{tok}`!"

private def assertCommonDocPurity (docName content : String) : IO Unit := do
  for tok in ["_hyg", "```mermaid"] do
    if hasSubstr content tok then
      throw <| IO.userError s!"POST-RENDER PURITY VIOLATION in `{docName}`: `{tok}`!"
  for c in content.toList do
    if c.toNat == 0x271D || c.toNat == 0x2020 then
      throw <| IO.userError s!"POST-RENDER PURITY VIOLATION in `{docName}`: hygienic dagger marker!"

private def formatScopeList (ui : SpecDocStrings) (scopes : List String) : String :=
  let full := String.intercalate ", " (scopes.map fun s => s!"`{s}`")
  if scopes.length ≤ 4 then full
  else ui.fmtScopeOverflow (String.intercalate ", " ((scopes.take 3).map fun s => s!"`{s}`")) scopes.length full

private def renderTcbTable (ui : SpecDocStrings) (zh : ReflectedZhMaps) (isZh : Bool)
    (idPrefix : String) (entries : List TcbInventoryEntry) : List String :=
  let esc (s : String) : String := s.replace "|" "\\|"
  mdTable [ui.tcbColId, ui.tcbColScope, ui.tcbColObligation, ui.tcbColGate] <|
    entries.mapIdx fun idx e =>
      [ s!"`{formatTcbId idPrefix idx}`",
        esc (formatScopeList ui e.scopes),
        esc (pickZh isZh (zh.tcbObligationZh.lookup e.obligation) e.obligation),
        esc (tcbEvidenceLabel ui e.gate e.obligation) ]

private def proofAnchorId (unitKey : String) : String :=
  if unitKey == "lifecycle_firewall" then "proof-lifecycle_clamping"
  else s!"proof-{unitKey}"

/-- Indents continuation lines of multi-line Markdown property bodies by 2 spaces so nested lists,
    paragraphs, and display equations remain properly scoped inside `- **Title**: ...` bullets
    while keeping blank lines completely empty (zero trailing whitespace). -/
private def indentBulletBody (body : String) : String :=
  match body.splitOn "\n" with
  | [] => ""
  | first :: rest =>
    String.intercalate "\n" <| first :: rest.map fun l =>
      if isBlankText l then "" else "  " ++ l

/-- Human-first specification block for `theory`, `runtime`, and `interface`: clean prose + concise
    key-property bullets + a single clickable pointer to `verification.md#proof-<anchor>` (NO raw
    Lean code blocks or Lean declaration identifiers inside Tiers 0–2 narrative). -/
private def renderSpecUnitBlock (ui : SpecDocStrings) (zh : ReflectedZhMaps) (isZh : Bool)
    (headingPrefix : String) (u : ReflectedUnit) : String :=
  let (title, body) := pickZh isZh (zh.declZh.lookup u.name.toString) (u.entry.title, u.docEn)
  let anchor := proofAnchorId u.entry.unitKey
  let propBullets : List String :=
    if u.props.isEmpty then []
    else
      ["", ui.lblKeyProperties, ""] ++ u.props.map fun p =>
        let (pTitle, pBody) := pickZh isZh (zh.declZh.lookup p.name.toString) (p.entry.title, p.docEn)
        s!"- **{pTitle}**{ui.colonSep}{indentBulletBody pBody}"
  let pointerLine := match u.kind with
    | .defAnchor     => ui.fmtProofPointerDef anchor
    | .unitAnchor    => ui.fmtProofPointerUnit anchor
    | .exampleAnchor => ui.fmtProofPointerExample anchor
  joinLines ([s!"{headingPrefix} {title}", "", body] ++ propBullets ++ ["", pointerLine, ""])

private def renderSpecZoneUnits (ui : SpecDocStrings) (zh : ReflectedZhMaps) (isZh : Bool)
    (headingPrefix : String) (units : List ReflectedUnit) : String :=
  joinLines (units.map (renderSpecUnitBlock ui zh isZh headingPrefix))

/-- Formal verification ledger block for `verification.md`: stable HTML anchor, declaration summary,
    compact property-to-theorem mapping table, and collapsible Lean 4 type signatures. -/
private def renderVerificationUnitBlock (ui : SpecDocStrings) (zh : ReflectedZhMaps) (isZh : Bool)
    (u : ReflectedUnit) : String :=
  let (title, _) := pickZh isZh (zh.declZh.lookup u.name.toString) (u.entry.title, u.docEn)
  let kLbl := kindLabel ui u.declKind
  let anchor := proofAnchorId u.entry.unitKey
  let propTable : List String :=
    if u.props.isEmpty then []
    else
      let rows := u.props.map fun p =>
        let (pTitle, _) := pickZh isZh (zh.declZh.lookup p.name.toString) (p.entry.title, p.docEn)
        [pTitle, s!"`{p.name}`"]
      [""] ++ mdTable [ui.colProperty, ui.colLeanTheorem] rows
  let summaryLine := match u.kind with
    | .defAnchor     => ui.fmtDetailsDef kLbl u.name.toString u.props.length
    | .unitAnchor    => ui.fmtDetailsUnit u.name.toString u.props.length
    | .exampleAnchor => ui.fmtDetailsExample kLbl u.name.toString
  let formalSnippets :=
    ["```lean", u.formalSrc, "```"] ++ u.props.flatMap fun p => ["", "```lean", p.formalSrc, "```"]
  joinLines <|
    [s!"<a id=\"{anchor}\"></a>", s!"#### {title}", "",
     s!"{ui.verifPrimaryDecl}{ui.colonSep}`{u.name}` ({kLbl})"] ++ propTable ++
    ["", "<details>", s!"<summary>{summaryLine}</summary>", ""] ++ formalSnippets ++ ["", "</details>", ""]

/-! ## 6. Six-Document Suite Emitters (README + 4 Strict Tiers + Dedicated Verification Ledger) -/

private def optParagraph (s : String) : List String :=
  if isBlankText s then [] else [s, ""]

private def emitReadmeDoc (ui : SpecDocStrings) (spec : ReflectedSpecData) (zh : ReflectedZhMaps)
    (isZh : Bool) : String :=
  let tierRows := spec.stabilityTiers.map fun r =>
    let (lbl, doc, sc, stab) := pickZh isZh (zh.stabilityTierZh.lookup r.key) (r.tierLabel, r.document, r.scope, r.stability)
    let fname := doc.replace "`" ""
    [lbl, s!"[{fname}]({fname})", sc, stab]
  let verifRow := [ui.readmeVerifRowTier, s!"[{ui.verifDocFile}]({ui.verifDocFile})", ui.readmeVerifRowScope, ui.readmeVerifRowStability]
  let verRows := spec.versioningTracks.map fun r =>
    let (trk, fmt, rule, coup) := pickZh isZh (zh.versioningTrackZh.lookup r.key) (r.track, r.format, r.incrementRule, r.crossLayer)
    [s!"**{trk}**", fmt, rule, coup]
  joinLines <|
    [ s!"# {ui.readmeTitle}", "", ui.readmeSubtitle, "", ui.readmeIntro, "",
      s!"## {ui.readmeMapHeading}", "", ui.readmeDiagram, "",
      s!"## {ui.readmeTiersHeading}", "" ] ++
    mdTable [ui.colTier, ui.colDocument, ui.colScope, ui.colStability] (tierRows ++ [verifRow]) ++
    [ "", s!"## {ui.readmeVerHeading}", "", ui.readmeVerIntro, "" ] ++
    mdTable [ui.colVerTrack, ui.colVerFormat, ui.colVerRule, ui.colVerCoupling] verRows ++
    [ "", ui.readmeVerMilestone, "",
      s!"## {ui.readmeNonCoreHeading}", "", ui.readmeNonCoreBody, "",
      s!"## {ui.readmeVerifCalloutHead}", "",
      ui.readmeVerifSummary,
      "", "---", "", s!"*{ui.autoGenFooter}*", "" ]

private def emitTheoryDoc (ui : SpecDocStrings) (zh : ReflectedZhMaps) (isZh : Bool)
    (byZone : SpecZone → List ReflectedUnit) : String × List SpecZone :=
  let zones := SpecZone.all.filter (·.doc == .theory)
  let sections := zones.flatMap fun z =>
    let (h, intro) := ui.zoneChrome z
    ["---", "", s!"## {h}", ""] ++ optParagraph intro ++ [renderSpecZoneUnits ui zh isZh "###" (byZone z)]
  let doc := joinLines <|
    [s!"# {ui.theoryTitle}", "", ui.theorySubtitle, ""] ++
    optParagraph ui.theoryIntro ++ optParagraph ui.theoryScopeNote ++
    mdToc ui (zones.map fun z => (ui.zoneChrome z).1) ++ [""] ++ sections ++
    ["---", "", s!"*{ui.autoGenFooter}*", ""]
  (doc, zones)

private def emitRuntimeDoc (ui : SpecDocStrings) (spec : ReflectedSpecData) (zh : ReflectedZhMaps)
    (isZh : Bool) (byZone : SpecZone → List ReflectedUnit) : IO (String × List SpecZone) := do
  let zones := SpecZone.all.filter (·.doc == .runtime)
  -- Validate Zero-TCB invariant on Tier 1 tables even though backing columns render in verification.md
  for r in spec.theoryToRuntime do
    let _ ← formatBackingZeroTcb s!"theoryToRuntime.{r.key}" r.backing
  for r in spec.channelRoles do
    let _ ← formatBackingZeroTcb s!"operationalChannelRole.{r.key}" r.backing
  let roleRows := spec.channelRoles.map fun r =>
    let (role, sem, auth) := pickZh isZh (zh.operationalRoleZh.lookup r.key) (r.channelRole, r.lifecycleAndSemantics, r.adapterAuthority)
    [role, sem, auth]
  let corrRows := spec.theoryToRuntime.map fun r =>
    let (p, real, ex) := pickZh isZh (zh.theoryToRuntimeZh.lookup r.key) (r.continuousPrimitive, r.runtimeRealization, r.exactnessAndDev)
    [p, real, ex]
  let patRows := spec.worldPatternCards.map fun r =>
    let (nm, mech, out) := pickZh isZh (zh.worldPatternCardZh.lookup r.key) (r.patternName, r.coreMechanism, r.verifiedOutcome)
    [s!"**{nm}**", mech, out]
  let fwRows := spec.abstractFirewall.map fun r =>
    let (src, inv, act) := pickZh isZh (zh.abstractFirewallZh.lookup r.key) (r.source, r.invalidInput, r.coreAction)
    [src, inv, act, s!"`{r.diagEvent}`"]
  let zoneSections := zones.flatMap fun z =>
    let (h, intro) := ui.zoneChrome z
    let extraBefore : List String := match z with
      | .runtimeScenarios =>
        [s!"### {ui.runtimePatternsHead}", ""] ++
        mdTable [ui.colPatternName, ui.colCoreMech, ui.colVerifiedOut] patRows ++
        ["", ui.fmtTableBackingPointer ui.runtimeExamplesPtrLabel "backing-examples", ""]
      | _ => []
    let extraAfter : List String := match z with
      | .runtimeLifecycle =>
        [s!"### {ui.runtimeClampingHead}", ""] ++
        mdTable [ui.colSource, ui.colInvalidInput, ui.colCoreAction, ui.colDiagEvent] fwRows ++ [""]
      | _ => []
    ["---", "", s!"## {h}", ""] ++ optParagraph intro ++ extraBefore ++
    [renderSpecZoneUnits ui zh isZh "###" (byZone z)] ++ extraAfter
  let doc := joinLines <|
    [s!"# {ui.runtimeTitle}", "", ui.runtimeSubtitle, "", ui.runtimeIntro, ""] ++
    mdToc ui (ui.runtimeSec1Heading :: zones.map fun z => (ui.zoneChrome z).1) ++
    ["", "---", "", s!"## {ui.runtimeSec1Heading}", "", ui.runtimeSec1Intro, "",
     ui.runtimeGlossary, "", ui.runtimeDiagram, "",
     s!"### {ui.runtimeRolesHeading}", ""] ++
    mdTable [ui.colChannelRole, ui.colLifecycleSem, ui.colAdapterAuth] roleRows ++
    ["", s!"### {ui.runtimeCorrHeading}", ""] ++
    mdTable [ui.colContPrim, ui.colRuntimeReal, ui.colExactDev] corrRows ++
    ["", ui.fmtTableBackingPointer ui.lblFormalBacking "backing-runtime", ""] ++
    zoneSections ++
    ["---", "", s!"*{ui.autoGenFooter}*", ""]
  return (doc, zones)

private def emitInterfaceDoc (ui : SpecDocStrings) (spec : ReflectedSpecData) (zh : ReflectedZhMaps)
    (isZh : Bool) (byZone : SpecZone → List ReflectedUnit) : String × List SpecZone :=
  let zones := SpecZone.all.filter (·.doc == .interface)
  let profRows := spec.interfaceProfiles.map fun r =>
    let (cls, sc, st) := pickZh isZh (zh.interfaceProfileZh.lookup r.key) (r.profileClass, r.scope, r.statusAndRules)
    [s!"**{cls}**", sc, st]
  let objRows := spec.abstractObjects.map fun r =>
    let (nm, tr, ow) := pickZh isZh (zh.abstractObjectZh.lookup r.key) (r.objectName, r.profileTier, r.ownershipAndConcurrency)
    [s!"`{nm}`", tr, ow]
  let stRows := spec.abstractStatuses.map fun r =>
    [s!"`{r.statusName}`", pickZh isZh (zh.abstractStatusZh.lookup r.key) r.semantics]
  let scRows := spec.abstractScoped.map fun r =>
    let (a, b, c, d) := pickZh isZh (zh.abstractScopedZh.lookup r.key) (r.inCh, r.outConcept, r.outNone, r.outOfScope)
    [s!"`{r.action}`", a, b, c, d]
  let projBullets := spec.bindingProjRules.mapIdx fun idx r =>
    let (t, d) := pickZh isZh (zh.bindingProjectionRuleZh.lookup r.key) (r.title, r.doc)
    s!"{idx + 1}. **{t}**{ui.colonSep}{d}"
  let sec3ApiSection : List String :=
    ["---", "", s!"## {ui.ifaceSec3ApiHeading}", ""] ++ optParagraph ui.ifaceSec3ApiIntro ++
    [s!"### {ui.ifaceSec3ApiTypesHead}", "", ui.ifaceSec3ApiTypesBody, "",
     s!"### {ui.ifaceSec3ApiOpsHead}", "", ui.ifaceSec3ApiOpsBody, "",
     s!"### {ui.ifaceSec3ApiCbsHead}", "", ui.ifaceSec3ApiCbsBody, ""]
  let zoneSections := zones.flatMap fun z =>
    let (h, intro) := ui.zoneChrome z
    match z with
    | .interfaceModel =>
      ["---", "", s!"## {h}", "",
       s!"### {ui.ifaceSec2OwnershipHead}", "", ui.ifaceSec2OwnershipBody, "",
       s!"### {ui.ifaceSec2ObjectsHead}", ""] ++
      mdTable [ui.colObjName, ui.colObjTier, ui.colObjOwner] objRows ++
      ["", s!"### {ui.ifaceSec2FormalHead}", "", ui.ifaceSec2LifecycleIntro, "",
       renderSpecZoneUnits ui zh isZh "####" (byZone z)] ++
      sec3ApiSection
    | .interfaceAuthoring =>
      ["---", "", s!"## {h}", ""] ++ optParagraph intro ++
      [s!"### {ui.ifaceSec4JsonExHead}", "", ui.ifaceSec4JsonExBody, "",
       s!"### {ui.ifaceSec4NormativeHead}", "", renderSpecZoneUnits ui zh isZh "####" (byZone z)]
    | .interfaceFirewall =>
      ["---", "", s!"## {h}", ""] ++ optParagraph intro ++ [s!"### {ui.ifaceSec5StatusHead}", ""] ++
      mdTable [ui.colStatus, ui.colSemantics] stRows ++
      ["", s!"### {ui.ifaceSec5ScalarsHead}", "", ui.ifaceSec5ScalarsBody, "",
       s!"### {ui.ifaceSec5MatrixHead}", ""] ++
      mdTable [ui.colAction, ui.colInCh, ui.colOutConcept, ui.colOutNone, ui.colOutOfScope] scRows ++
      ["", s!"### {ui.ifaceSec5FirewallHead}", "", ui.ifaceSec5FirewallNote, "",
       s!"### {ui.ifaceSec5FormalHead}", ""] ++ optParagraph ui.ifaceSec5ReentrancyIntro ++
      [renderSpecZoneUnits ui zh isZh "####" (byZone z)]
    | _ => ["---", "", s!"## {h}", ""] ++ optParagraph intro ++ [renderSpecZoneUnits ui zh isZh "###" (byZone z)]
  let tocHeads :=
    [ ui.ifaceSec1Heading
    , (ui.zoneChrome .interfaceModel).1
    , ui.ifaceSec3ApiHeading
    , (ui.zoneChrome .interfaceAuthoring).1
    , (ui.zoneChrome .interfaceFirewall).1
    , ui.ifaceSec6Heading
    , ui.ifaceSec7VerifHeading ]
  let doc := joinLines <|
    [s!"# {ui.ifaceTitle}", "", ui.ifaceSubtitle, "", ui.ifaceIntro, ""] ++
    mdToc ui tocHeads ++
    ["", "---", "", s!"## {ui.ifaceSec1Heading}", ""] ++ optParagraph ui.ifaceSec1Intro ++
    [ui.ifaceSec1Diagram, "", ui.ifaceSec1Walkthrough, "",
     s!"### {ui.ifaceSec1ProfilesHead}", ""] ++
    mdTable [ui.colProfileClass, ui.colProfileScope, ui.colProfileStatus] profRows ++
    [""] ++ zoneSections ++
    ["---", "", s!"## {ui.ifaceSec6Heading}", ""] ++ optParagraph ui.ifaceSec6Intro ++ projBullets ++
    ["", ui.ifaceSec6Outro, "", "---", "", s!"## {ui.ifaceSec7VerifHeading}", "",
     ui.ifaceSec7VerifBody, "", "---", "",
     s!"*{ui.autoGenFooter}*", ""]
  (doc, zones)

private def capiMacroContractBlock : List String :=
  [ "```c"
  , s!"#define OGMR_VERSION_MAJOR {versionMajor}u"
  , s!"#define OGMR_VERSION_MINOR {versionMinor}u"
  , s!"#define OGMR_VERSION_PATCH {nativeVersionPatch}u"
  , "#define OGMR_MAKE_VERSION(major, minor, patch) \\"
  , "    ((((uint32_t)(major) & 0x3FFu) << 22) | (((uint32_t)(minor) & 0x3FFu) << 12) | ((uint32_t)(patch) & 0xFFFu))"
  , "#define OGMR_VERSION OGMR_MAKE_VERSION(OGMR_VERSION_MAJOR, OGMR_VERSION_MINOR, OGMR_VERSION_PATCH)"
  , ""
  , "#ifndef OGMR_API"
  , "#  if defined(OGMR_STATIC)"
  , "#    define OGMR_API"
  , "#  elif defined(_WIN32) || defined(__CYGWIN__)"
  , "#    if defined(OGMR_EXPORTS)"
  , "#      define OGMR_API __declspec(dllexport)"
  , "#    else"
  , "#      define OGMR_API __declspec(dllimport)"
  , "#    endif"
  , "#  elif (defined(__GNUC__) && __GNUC__ >= 4) || defined(__clang__)"
  , "#    define OGMR_API __attribute__((visibility(\"default\")))"
  , "#  else"
  , "#    define OGMR_API"
  , "#  endif"
  , "#endif"
  , ""
  , "#ifndef OGMR_CALL"
  , "#  if defined(_WIN32) || defined(__CYGWIN__)"
  , "#    define OGMR_CALL __cdecl"
  , "#  else"
  , "#    define OGMR_CALL"
  , "#  endif"
  , "#endif"
  , ""
  , "typedef uint32_t OgmrBool;"
  , "#define OGMR_FALSE  ((OgmrBool)0u)"
  , "#define OGMR_TRUE   ((OgmrBool)1u)"
  , "#define OGMR_STRLEN SIZE_MAX"
  , "```" ]

private def emitCApiDoc (ui : SpecDocStrings) (spec : ReflectedSpecData) (zh : ReflectedZhMaps)
    (isZh : Bool) : String :=
  let titledBullet (m : List (String × (String × String))) (c : CContractItem) : String :=
    let (t, d) := pickZh isZh (m.lookup c.key) (c.title, c.doc)
    s!"- **{t}**{ui.colonSep}{d}"
  let handleRows := spec.abiHandles.map fun h =>
    [s!"`{h.name}`", pickZh isZh (zh.handleCategoryZh.lookup h.category) h.category, pickZh isZh (zh.handleDocZh.lookup h.name) h.doc]
  let valueIdRows := spec.abiValueIds.map fun v =>
    [s!"`{v.name}`", s!"`{v.underlyingType}`", pickZh isZh (zh.valueIdDocZh.lookup v.name) v.doc]
  let callbackBlocks := spec.abiCallbacks.flatMap fun cb =>
    let cbDoc := pickZh isZh (zh.callbackDocZh.lookup cb.name) cb.doc
    [s!"#### `{cb.name}`", "", "```c", s!"typedef {cb.retType} (OGMR_CALL *{cb.name})({emitParamList cb.params});", "```", "", cbDoc, ""]
  let scopedRows := spec.abiScopedMatrix.map fun r =>
    let (a, b, c, d) := pickZh isZh (zh.scopedMatrixRowZh.lookup r.key) (r.inCh, r.outConcept, r.outNone, r.outOfScope)
    [s!"`{r.funcName}`", a, b, c, d]
  let firewallRows := spec.abiFirewallTable.map fun r =>
    let (src, inv, act) := pickZh isZh (zh.firewallRowZh.lookup r.key) (r.source, r.invalidInput, r.coreAction)
    [src, inv, act, s!"`{r.cDiagName}`"]
  let enumBlocks := spec.abiEnums.flatMap fun e =>
    let rows := e.items.map fun it =>
      [s!"`{it.name}`", formatHexOrDec it.value, pickZh isZh (zh.enumItemDocZh.lookup it.name) it.doc]
    [s!"### `{e.name}`", "", pickZh isZh (zh.enumDocZh.lookup e.name) e.doc, ""] ++
    mdTable [ui.colEnumerator, ui.colValue, ui.colSemantics] rows ++ [""]
  let structSummaryRows := spec.abiStructs.map fun s =>
    [s!"`{s.name}`", s!"`{s.sizeOf}`", s!"`{s.alignOf}`", s!"`{s.paddingBytes}`", pickZh isZh (zh.structDocZh.lookup s.name) s.doc]
  let structDetailBlocks := spec.abiStructs.flatMap fun s =>
    let fieldRows := (s.fields.zip s.fieldOffsets).map fun (f, (_, off)) =>
      [s!"`+{off}`", s!"`{f.name}`", s!"`{f.cType}`", s!"`{f.kind.size64}`", pickZh isZh (zh.fieldDocZh.lookup s!"{s.name}.{f.name}") f.doc]
    [s!"#### `{s.name}`", "", ui.fmtStructSubtitle (pickZh isZh (zh.structDocZh.lookup s.name) s.doc) s.sizeOf s.alignOf s.paddingBytes, ""] ++
    mdTable [ui.colOffset, ui.colField, ui.colCType, ui.colBytes, ui.colDescription] fieldRows ++ [""]
  let groupJumpLinks := CFuncGroup.all.filterMap fun grp =>
    let fns := spec.abiFunctions.filter (·.group == grp)
    if fns.isEmpty then none
    else
      let gLabel := if isZh then funcGroupLabelZh grp else grp.labelEn
      let head := s!"{gLabel} ({fns.length})"
      some s!"[{head}](#{gfmSlug head})"
  let groupSections := CFuncGroup.all.flatMap fun grp =>
    let gLabel := if isZh then funcGroupLabelZh grp else grp.labelEn
    let fns := spec.abiFunctions.filter (·.group == grp)
    let fnBlocks := fns.flatMap fun fn =>
      let (fDoc, fPre, fMat) := pickZh isZh (zh.funcSpecZh.lookup fn.name) (fn.doc, fn.preconditions, fn.statusMatrix)
      let matLines :=
        if fMat.isEmpty then
          if fn.retType == "void" then []
          else [ui.fmtNonStatusReturn fn.retType, ""]
        else [ui.lblStatusMatrix, ""] ++ mdTable [ui.colStatus, ui.colCondition] (fMat.map fun (st, c) => [s!"`{st}`", c]) ++ [""]
      [s!"#### `{fn.name}`", "", "```c", s!"OGMR_API {fn.retType} OGMR_CALL {fn.name}({emitParamList fn.params});", "```",
       "", fDoc, "", ui.lblPreconditions, ""] ++ (fPre.map (s!"- {·}")) ++ [""] ++ matLines
    [s!"### {gLabel} ({fns.length})", ""] ++ fnBlocks
  let sec4Head := ui.fmtCapiSec4Heading spec.abiEnums.length
  let sec5Head := ui.fmtCapiSec5Heading spec.abiStructs.length
  let sec6Head := ui.fmtCapiSec6Heading spec.abiFunctions.length
  joinLines <|
    [s!"# {ui.capiTitle}", "", ui.capiSubtitle, "",
     ui.fmtCapiIntro spec.abiHandles.length spec.abiValueIds.length spec.abiCallbacks.length spec.abiEnums.length spec.abiStructs.length spec.abiFunctions.length, ""] ++
    mdToc ui [ui.capiSec1Heading, ui.capiSec2Heading, ui.capiSec3Heading,
              sec4Head, sec5Head, sec6Head, ui.capiSec7Heading, ui.capiSec8VerifHeading] ++
    ["", "---", "", s!"## {ui.capiSec1Heading}", ""] ++
    (spec.abiHeaderConvs.map (titledBullet zh.abiHeaderConventionZh)) ++ [""] ++
    capiMacroContractBlock ++
    ["", s!"### {ui.capiSec1GeneralHead}", ""] ++
    (spec.abiGeneralContracts.map (titledBullet zh.generalContractZh)) ++
    ["", s!"### {ui.capiSec1StatusHead}", "", ui.capiSec1StatusBody, "",
     s!"### {ui.capiSec1AllocHead}", ""] ++
    (spec.abiAllocContracts.map fun c => s!"- {pickZh isZh (zh.allocatorContractZh.lookup c.key) c.doc}") ++
    ["", "---", "", s!"## {ui.capiSec2Heading}", "", s!"### {ui.fmtCapiSec2HandlesHead spec.abiHandles.length}", ""] ++
    mdTable [ui.colHandle, ui.colCategory, ui.colRole] handleRows ++
    ["", s!"### {ui.fmtCapiSec2ValueIdsHead spec.abiValueIds.length}", ""] ++
    mdTable [ui.colType, ui.colUnderlying, ui.colRole] valueIdRows ++
    ["", s!"### {ui.fmtCapiSec2CallbacksHead spec.abiCallbacks.length}", ""] ++
    callbackBlocks ++
    ["---", "", s!"## {ui.capiSec3Heading}", "", ui.capiSec3Intro, "", s!"### {ui.capiSec3MatrixHead}", ""] ++
    mdTable [ui.colFunction, ui.colInCh, ui.colOutConcept, ui.colOutNone, ui.colOutOfScope] scopedRows ++
    ["", s!"### {ui.capiSec3FirewallHead}", ""] ++
    mdTable [ui.colSource, ui.colInvalidInput, ui.colCoreAction, ui.colDiagCode] firewallRows ++
    ["", "---", "", s!"## {sec4Head}", "", ui.capiSec4Intro, ""] ++ enumBlocks ++
    ["---", "", s!"## {sec5Head}", "", ui.fmtCapiSec5Intro spec.abiStructs.length, "", s!"### {ui.capiSec5SummaryHead}", ""] ++
    mdTable [ui.colStruct, ui.colSize64, ui.colAlign64, ui.colPadding, ui.colPurpose] structSummaryRows ++
    ["", s!"### {ui.capiSec5DetailHead}", ""] ++ structDetailBlocks ++
    ["---", "", s!"## {sec6Head}", "", ui.fmtCapiSec6Intro spec.abiFunctions.length, "",
     s!"{ui.capiSec6JumpLabel}{ui.colonSep}{String.intercalate " · " groupJumpLinks}", ""] ++ groupSections ++
    ["---", "", s!"## {ui.capiSec7Heading}", "", ui.capiSec7Intro, "", spec.abiUsageSketch, "",
     "---", "", s!"## {ui.capiSec8VerifHeading}", "",
     ui.capiSec8VerifBody, "",
     "---", "", s!"*{ui.autoGenFooter}*", ""]

private def exampleWitnessTheorems : String → List Name
  | "sc1" =>
    [ `OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact
    , `OGMR.Examples.Ex1.ex1_continuous_2a1_verified
    , `OGMR.Examples.Ex1.ex1_throttled_sensor_p1_substep_invariant
    , `OGMR.Examples.Ex1.ex1_dt_zero_preserves_continuous_channels ]
  | "sc2" =>
    [ `OGMR.Examples.Ex2.ex2b_piercing_verified
    , `OGMR.Examples.Ex2.ex2a_bare_fireball_verified
    , `OGMR.Examples.Ex2.ex2_same_concept_pulse_vs_continuous_verified
    , `OGMR.Examples.Ex2.ex2c_selfloop_piercing_verified
    , `OGMR.Examples.Ex2.ex2b_maxrange_verified
    , `OGMR.Examples.Ex2.ex2b_partial_threshold_verified ]
  | "sc3" => [`OGMR.Examples.Ex3.ex3_all_three_scenarios_verified]
  | "sc4" =>
    [ `OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified
    , `OGMR.Examples.Ex4.ex4_intbuf_boundary_empty_refill_zero_thrash
    , `OGMR.Examples.Ex4.ex4_n2_substep_fires_early_and_conserves ]
  | "sc5" => [`OGMR.Examples.Ex5.ex5_echo_feedback_verified]
  | "sc6" => [`OGMR.Examples.Ex6.ex6_reversible_modulation_verified]
  | "sc7" =>
    [ `OGMR.Examples.Ex7.ex7_coincidence_summon_verified
    , `OGMR.Examples.Ex7.ex7_single_source_cheat_impossible ]
  | _ => []

private def emitVerificationDoc (env : Environment) (ui : SpecDocStrings) (spec : ReflectedSpecData)
    (zh : ReflectedZhMaps) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedUnit)
    (tcbTier2 tcbTier3 : List TcbInventoryEntry)
    (publicThmsByMod : List (Name × Name)) : IO String := do
  let theoryZones := SpecZone.all.filter (·.doc == .theory)
  let runtimeNormZones := SpecZone.all.filter fun z => z.doc == .runtime && !z.isExampleZone
  let exampleZones := SpecZone.all.filter fun z => z.doc == .runtime && z.isExampleZone
  let ifaceZones := SpecZone.all.filter (·.doc == .interface)

  let renderTierUnits (zones : List SpecZone) : List String :=
    zones.flatMap fun z =>
      (byZone z).map (renderVerificationUnitBlock ui zh isZh)

  let extractProven (refs : List BackingRef) : List Name :=
    refs.filterMap fun | .proven nm => some nm | .tcb _ _ => none

  let mut exampleWitnessNames : List Name := []
  for r in spec.worldPatternCards do
    let ws := exampleWitnessTheorems r.key
    if ws.isEmpty then
      throw <| IO.userError s!"MISSING EXAMPLE WITNESS MAPPING for worldPatternCard `{r.key}`!"
    for w in ws do
      match env.find? w with
      | some (.thmInfo _) =>
        match checkAxiomsFor env w with
        | .ok _ => pure ()
        | .error err => throw <| IO.userError s!"AXIOM FAILURE on example witness `{w}`: {err}"
      | _ => throw <| IO.userError s!"MISSING OR NON-THEOREM example witness `{w}` for `{r.key}`!"
    exampleWitnessNames := exampleWitnessNames ++ ws

  let allCitedProven : List Name :=
    ((spec.channelRoles.flatMap (fun r => extractProven r.backing)) ++
     (spec.theoryToRuntime.flatMap (fun r => extractProven r.backing)) ++
     (spec.worldPatternCards.flatMap (·.illustrates)) ++
     exampleWitnessNames ++
     (spec.abstractObjects.flatMap (fun r => extractProven r.backing)) ++
     (spec.abstractStatuses.flatMap (fun r => extractProven r.backing)) ++
     (spec.abstractScoped.flatMap (fun r => extractProven r.backing)) ++
     (spec.abstractFirewall.flatMap (fun r => extractProven r.backing)) ++
     (spec.bindingProjRules.flatMap (fun r => extractProven r.backing)) ++
     (spec.abiHeaderConvs.flatMap (fun r => extractProven r.backing)) ++
     (spec.abiGeneralContracts.flatMap (fun r => extractProven r.backing)) ++
     (spec.abiAllocContracts.flatMap (fun r => extractProven r.backing)) ++
     (spec.abiScopedMatrix.flatMap (fun r => extractProven r.backing)) ++
     (spec.abiFirewallTable.flatMap (fun r => extractProven r.backing)) ++
     (spec.abiFunctions.flatMap (fun fn => extractProven fn.backing))).eraseDups

  let renderedUnitNames : List Name :=
    ((theoryZones ++ runtimeNormZones ++ ifaceZones ++ exampleZones).flatMap byZone).flatMap fun u =>
      u.name :: (u.props.map (·.name))

  let extraThmNames : List Name :=
    (allCitedProven.filter fun nm => !renderedUnitNames.contains nm).mergeSort
      (fun a b => a.toString < b.toString)

  let mut extraThmBlocks : List String := []
  let mut renderedExtraNames : List Name := []
  for nm in extraThmNames do
    let (dk, formalSrc) ← renderFormalDecl env nm
    if dk != .theorem then
      throw <| IO.userError s!"NON-THEOREM EXTRA BACKING SIGNATURE `{nm}` (`{repr dk}`)!"
    renderedExtraNames := renderedExtraNames ++ [nm]
    let slug := nm.toString.replace "." "-"
    extraThmBlocks := extraThmBlocks ++ [joinLines [
      s!"<a id=\"thm-{slug}\"></a>",
      s!"#### `{nm}`",
      "",
      "<details>",
      s!"<summary>{ui.fmtDetailsUnit nm.toString 0}</summary>",
      "",
      "```lean",
      formalSrc,
      "```",
      "",
      "</details>",
      ""
    ]]

  let allRenderedThms := renderedUnitNames ++ renderedExtraNames
  for nm in allCitedProven do
    if !allRenderedThms.contains nm then
      throw <| IO.userError s!"VERIFICATION SIGNATURE GAP: backing theorem `{nm}` cited in Section 4 has no rendered signature in Section 3!"

  let extraThmSection : List String :=
    if extraThmBlocks.isEmpty then []
    else [s!"### {ui.verifExtraThmsHead}", "", ui.verifExtraThmsIntro, ""] ++ extraThmBlocks

  if publicThmsByMod.length != stats.publicUserThms then
    throw <| IO.userError s!"PUBLIC THEOREM CATALOG COUNT MISMATCH: {publicThmsByMod.length} != {stats.publicUserThms}!"
  let uniqueMods := (publicThmsByMod.map Prod.fst).eraseDups.mergeSort (fun a b => a.toString < b.toString)
  let modCatalogLines := uniqueMods.map fun m =>
    let thms := ((publicThmsByMod.filter (·.1 == m)).map Prod.snd).mergeSort (fun a b => a.toString < b.toString)
    let thmList := String.intercalate ", " (thms.map fun n => s!"`{n}`")
    s!"- **`{m}`** ({thms.length}): {thmList}"
  let allPublicThmsSection : List String :=
    [ s!"### {ui.verifAllPublicThmsHead}", "",
      "<details>",
      s!"<summary>{ui.fmtVerifAllPublicThmsSummary publicThmsByMod.length uniqueMods.length}</summary>",
      "" ] ++ modCatalogLines ++ ["", "</details>", ""]

  let mut t1Rows : List (List String) := []
  for r in spec.channelRoles do
    let (role, _, _) := pickZh isZh (zh.operationalRoleZh.lookup r.key) (r.channelRole, r.lifecycleAndSemantics, r.adapterAuthority)
    t1Rows := t1Rows ++ [[role, ← formatBackingZeroTcb s!"operationalChannelRole.{r.key}" r.backing]]
  for r in spec.theoryToRuntime do
    let (prim, _, _) := pickZh isZh (zh.theoryToRuntimeZh.lookup r.key) (r.continuousPrimitive, r.runtimeRealization, r.exactnessAndDev)
    t1Rows := t1Rows ++ [[prim, ← formatBackingZeroTcb s!"theoryToRuntime.{r.key}" r.backing]]

  let exRows : List (List String) := spec.worldPatternCards.map fun r =>
    let (nm, _, _) := pickZh isZh (zh.worldPatternCardZh.lookup r.key) (r.patternName, r.coreMechanism, r.verifiedOutcome)
    let supp := String.intercalate ", " (r.illustrates.map fun n => s!"`{shortThmName n}`")
    let wits := String.intercalate ", " ((exampleWitnessTheorems r.key).map fun n => s!"`{shortThmName n}`")
    [s!"**{nm}**", supp, wits]

  let t2Rows : List (List String) :=
    (spec.abstractObjects.map fun r =>
      [s!"`{r.objectName}`", formatProvenThms r.backing, formatTcbRefs ui "TCB-T2-" tcbTier2 r.backing]) ++
    (spec.abstractStatuses.map fun r =>
      [s!"`{r.statusName}`", formatProvenThms r.backing, formatTcbRefs ui "TCB-T2-" tcbTier2 r.backing]) ++
    (spec.abstractScoped.map fun r =>
      [s!"`{r.action}`", formatProvenThms r.backing, formatTcbRefs ui "TCB-T2-" tcbTier2 r.backing]) ++
    (spec.abstractFirewall.map fun r =>
      [s!"`{r.diagEvent}`", formatProvenThms r.backing, formatTcbRefs ui "TCB-T2-" tcbTier2 r.backing]) ++
    (spec.bindingProjRules.map fun r =>
      let (t, _) := pickZh isZh (zh.bindingProjectionRuleZh.lookup r.key) (r.title, r.doc)
      [t, formatProvenThms r.backing, formatTcbRefs ui "TCB-T2-" tcbTier2 r.backing])

  let t3FirewallRows : List (List String) :=
    spec.abiFirewallTable.map fun r =>
      [s!"`{r.cDiagName}`", formatProvenThms r.backing, formatTcbRefs ui "TCB-T3-" tcbTier3 r.backing]

  let t3FuncRows : List (List String) := spec.abiFunctions.map fun fn =>
    [s!"`{fn.name}`", formatProvenThms fn.backing, formatTcbRefs ui "TCB-T3-" tcbTier3 fn.backing]

  return joinLines <|
    [s!"# {ui.verifDocTitle}", "", ui.verifDocSubtitle, "", ui.verifDocIntro, "",
     ui.tcbZeroTier01Note, ""] ++
    mdToc ui [ui.verifHeading, ui.tcbHeading, ui.verifProofsHeading, ui.verifBackingHeading] ++
    ["", "---", "", s!"## {ui.verifHeading}", ""] ++
    mdTable [ui.verifColMetric, ui.verifColValue] [
      [ui.verifSpecUnits, ui.fmtSpecUnitsSummary stats.defAnchorCount stats.unitAnchorCount stats.propThmCount stats.exampleCount],
      [ui.verifTierBreakdown, ui.fmtTierBreakdown stats.theoryDeclCount stats.runtimeDeclCount stats.interfaceDeclCount stats.exampleCount],
      [ui.verifTcbBreakdown, ui.fmtTcbBreakdown stats.tcbTier2Count stats.tcbTier3Count],
      [ui.verifUserThms, s!"`{stats.publicUserThms}` / `{stats.totalUserThms}`"],
      [ui.verifAxioms, formatAxioms ui stats.axiomsUsed],
      [ui.verifAbiCheck, ui.fmtVerifAbiCheckVal spec.abiEnums.length spec.abiStructs.length spec.abiFunctions.length spec.abiCallbacks.length]
    ] ++
    ["", "---", "", s!"## {ui.tcbHeading}", "",
     "<a id=\"tcb-tier2\"></a>", s!"### {ui.tcbTier2SubHeading}", ""] ++
    renderTcbTable ui zh isZh "TCB-T2-" tcbTier2 ++
    ["", "<a id=\"tcb-tier3\"></a>", s!"### {ui.tcbTier3SubHeading}", ""] ++
    renderTcbTable ui zh isZh "TCB-T3-" tcbTier3 ++
    ["", "---", "", s!"## {ui.verifProofsHeading}", "", ui.fmtVerifProofsIntro stats.publicUserThms stats.totalUserThms, "",
     s!"### {ui.verifTier0Head}", ""] ++ renderTierUnits theoryZones ++
    [s!"### {ui.verifTier1Head}", ""] ++ renderTierUnits runtimeNormZones ++
    [s!"### {ui.verifTier2Head}", ""] ++ renderTierUnits ifaceZones ++
    [s!"### {ui.verifExamplesHead}", ""] ++ renderTierUnits exampleZones ++
    extraThmSection ++ allPublicThmsSection ++
    ["---", "", s!"## {ui.verifBackingHeading}", "", ui.fmtVerifBackingIntro spec.abiFunctions.length, "",
     "<a id=\"backing-runtime\"></a>", s!"### {ui.verifBackingT1Head}", ""] ++
    mdTable [ui.colSpecItem, ui.colProvenTheorems] t1Rows ++
    ["", "<a id=\"backing-examples\"></a>", s!"### {ui.verifBackingExHead}", ""] ++
    mdTable [ui.colPatternName, ui.colUniversalTheorems, ui.colExampleWitnesses] exRows ++
    ["", "<a id=\"backing-interface\"></a>", s!"### {ui.verifBackingT2Head}", "", ui.verifBackingT2Note, ""] ++
    mdTable [ui.colSpecItem, ui.colProvenTheorems, ui.colAuditedGates] t2Rows ++
    ["", "<a id=\"backing-capi\"></a>", s!"### {ui.verifBackingT3Head}", ""] ++
    mdTable [ui.colSpecItem, ui.colProvenTheorems, ui.colAuditedGates] t3FirewallRows ++
    ["", s!"#### {ui.verifBackingT3FuncsHead} ({spec.abiFunctions.length})", ""] ++
    mdTable [ui.colFunction, ui.colProvenTheorems, ui.colAuditedGates] t3FuncRows ++
    ["", "---", "", s!"*{ui.autoGenFooter}*", ""]

/-! ## 7. CLI Entrypoint (`ogmr_spec_gen`) -/

private structure CliOptions where
  formalDir  : Option System.FilePath := none
  specDir    : Option System.FilePath := none
  nativeDir  : Option System.FilePath := none
  outputRoot : Option System.FilePath := none
  ogmrH      : Option System.FilePath := none
  abiCOut    : Option System.FilePath := none
  checkOnly  : Bool := false
  printPaths : Bool := false
  showHelp   : Bool := false

private structure ResolvedPaths where
  formalDir : System.FilePath
  specDir   : System.FilePath
  nativeDir : System.FilePath
  ogmrH     : System.FilePath
  abiCOut   : System.FilePath

private def printSpecGenUsage : IO Unit := do
  IO.println "Usage: ogmr_spec_gen [OPTIONS]"
  IO.println ""
  IO.println "Options:"
  IO.println "  --check                Verify all 14 generated artifacts match Lean 4 output without writing."
  IO.println "  --print-paths          Validate --formal-dir, print resolved output paths, and exit 0."
  IO.println "  --formal-dir <dir>     Path to formal/ directory containing OGMR.lean and lakefile.toml."
  IO.println "  --spec-dir <dir>       Output directory for the 12 bilingual spec documents."
  IO.println "  --native-dir <dir>     Base native/ directory for default header and ABI check paths."
  IO.println "  --output-root <dir>    Stage default spec/ and native/ outputs under <dir>/spec and <dir>/native."
  IO.println "  --ogmr-h <file>        Output path for generated native/include/ogmr/ogmr.h."
  IO.println "  --abi-c-out <file>     Output path for generated native/tests/ogmr_abi_check.c."
  IO.println "  -h, --help             Show this help message and exit."
  IO.println ""
  IO.println "Environment variables (ignored if empty):"
  IO.println "  OGMR_FORMAL_DIR        Default for --formal-dir"
  IO.println "  OGMR_SPEC_DIR          Default for --spec-dir"
  IO.println "  OGMR_NATIVE_DIR        Default for --native-dir"
  IO.println "  OGMR_HEADER_OUT        Default for --ogmr-h"
  IO.println "  OGMR_ABI_CHECK_OUT     Default for --abi-c-out"
  IO.println ""
  IO.println "Precedence: Explicit CLI > Environment variable > Defaults derived from formalDir."
  IO.println "Defaults:"
  IO.println "  formalDir = ."
  IO.println "  specDir   = <output-root>/spec  (or <formalDir>/../spec)"
  IO.println "  nativeDir = <output-root>/native (or <formalDir>/../native)"
  IO.println "  ogmrH     = <nativeDir>/include/ogmr/ogmr.h"
  IO.println "  abiCOut   = <nativeDir>/tests/ogmr_abi_check.c"

private def parseArgs (args : List String) : Except String CliOptions :=
  let rec go (opts : CliOptions) : List String → Except String CliOptions
    | [] => .ok opts
    | "--check" :: rest => go { opts with checkOnly := true } rest
    | "--print-paths" :: rest => go { opts with printPaths := true } rest
    | "--help" :: rest | "-h" :: rest => go { opts with showHelp := true } rest
    | flag :: tail =>
      if ["--formal-dir", "--spec-dir", "--native-dir", "--output-root", "--abi-c-out", "--ogmr-h"].contains flag then
        match tail with
        | [] => .error s!"Missing path for {flag}"
        | value :: rest =>
          if value.trimAscii.isEmpty || value.startsWith "-" then
            .error s!"Expected a path after {flag}, got '{value}'"
          else if flag == "--formal-dir" then go { opts with formalDir := some ⟨value⟩ } rest
          else if flag == "--spec-dir" then go { opts with specDir := some ⟨value⟩ } rest
          else if flag == "--native-dir" then go { opts with nativeDir := some ⟨value⟩ } rest
          else if flag == "--output-root" then go { opts with outputRoot := some ⟨value⟩ } rest
          else if flag == "--abi-c-out" then go { opts with abiCOut := some ⟨value⟩ } rest
          else go { opts with ogmrH := some ⟨value⟩ } rest
      else .error s!"Unknown option '{flag}' (run 'ogmr_spec_gen --help' for usage)"
  go {} args

private def getNonEmptyEnv (name : String) : IO (Option System.FilePath) := do
  match ← IO.getEnv name with
  | some v =>
    let trimmed := v.trimAscii.toString
    if trimmed.isEmpty then pure none else pure (some ⟨trimmed⟩)
  | none => pure none

private def splitPathSeps (s : String) : List String :=
  ((s.splitOn "/").flatMap (·.splitOn "\\")).filter (!·.isEmpty)

private def isUncRooted (s : String) : Bool :=
  if s.startsWith "\\\\" || s.startsWith "//" then
    match (s.drop 2).toString.toList with
    | c :: _ => c != '\\' && c != '/'
    | [] => false
  else false

private def collapsePathComponents (isAbs : Bool) (acc : List String) : List String → List String
  | [] => acc.reverse
  | "" :: rest => collapsePathComponents isAbs acc rest
  | "." :: rest => collapsePathComponents isAbs acc rest
  | ".." :: rest =>
    match acc with
    | [] => if isAbs then collapsePathComponents isAbs [] rest else collapsePathComponents isAbs [".."] rest
    | ".." :: _ => collapsePathComponents isAbs (".." :: acc) rest
    | _ :: prev => collapsePathComponents isAbs prev rest
  | seg :: rest => collapsePathComponents isAbs (seg :: acc) rest

private def normalizeWindowsUnc? (s : String) : Option System.FilePath :=
  if !System.Platform.isWindows || !isUncRooted s then none
  else
    let segs := splitPathSeps (s.drop 2).toString
    let build (uncRoot : String) (rest : List String) : System.FilePath :=
      let collapsed := collapsePathComponents true [] rest
      if collapsed.isEmpty then ⟨uncRoot⟩
      else ⟨uncRoot ++ "\\" ++ String.intercalate "\\" collapsed⟩
    match segs with
    | "?" :: "UNC" :: server :: share :: rest =>
      if server != "." && server != ".." && share != "." && share != ".." then
        some (build s!"\\\\?\\UNC\\{server}\\{share}" rest)
      else none
    | "?" :: drive :: rest =>
      if drive.endsWith ":" then
        some (build s!"\\\\?\\{drive}" rest)
      else none
    | server :: share :: rest =>
      if server != "." && server != ".." && share != "." && share != ".." then
        some (build s!"\\\\{server}\\{share}" rest)
      else none
    | _ => none

private def normalizeResolvedPath (p : System.FilePath) : IO System.FilePath := do
  let cwd ← IO.currentDir
  let combined : System.FilePath :=
    if p.isAbsolute || (System.Platform.isWindows && isUncRooted p.toString) then p
    else cwd / p
  if let some unc := normalizeWindowsUnc? combined.toString then
    return unc
  let abs := combined.normalize
  match abs.components with
  | [] => pure abs
  | root :: rest =>
    let collapsed := collapsePathComponents abs.isAbsolute [] rest
    pure <| collapsed.foldl (fun acc seg => acc / (⟨seg⟩ : System.FilePath)) ⟨root⟩

private def resolvePaths (opts : CliOptions) : IO ResolvedPaths := do
  let envFormal ← getNonEmptyEnv "OGMR_FORMAL_DIR"
  let envSpec   ← getNonEmptyEnv "OGMR_SPEC_DIR"
  let envNative ← getNonEmptyEnv "OGMR_NATIVE_DIR"
  let envOgmrH  ← getNonEmptyEnv "OGMR_HEADER_OUT"
  let envAbiC   ← getNonEmptyEnv "OGMR_ABI_CHECK_OUT"

  let formalDir ← normalizeResolvedPath (opts.formalDir.orElse (fun _ => envFormal) |>.getD ⟨"."⟩)
  let rootOpt ← match opts.outputRoot with
    | some r => some <$> normalizeResolvedPath r
    | none   => pure none

  let specDirRaw : System.FilePath :=
    match opts.specDir with
    | some p => p
    | none =>
      match rootOpt with
      | some r => r / "spec"
      | none => envSpec.getD (formalDir / "../spec")
  let specDir ← normalizeResolvedPath specDirRaw

  let nativeDirRaw : System.FilePath :=
    match opts.nativeDir with
    | some p => p
    | none =>
      match rootOpt with
      | some r => r / "native"
      | none => envNative.getD (formalDir / "../native")
  let nativeDir ← normalizeResolvedPath nativeDirRaw

  let cliOverridesNativeBase := opts.nativeDir.isSome || opts.outputRoot.isSome
  let ogmrHRaw : System.FilePath :=
    match opts.ogmrH with
    | some p => p
    | none =>
      if cliOverridesNativeBase then nativeDir / "include/ogmr/ogmr.h"
      else envOgmrH.getD (nativeDir / "include/ogmr/ogmr.h")
  let ogmrH ← normalizeResolvedPath ogmrHRaw

  let abiCOutRaw : System.FilePath :=
    match opts.abiCOut with
    | some p => p
    | none =>
      if cliOverridesNativeBase then nativeDir / "tests/ogmr_abi_check.c"
      else envAbiC.getD (nativeDir / "tests/ogmr_abi_check.c")
  let abiCOut ← normalizeResolvedPath abiCOutRaw

  pure { formalDir, specDir, nativeDir, ogmrH, abiCOut }

private def normalizeNewlines (s : String) : String := s.replace "\r\n" "\n"

private def checkOrWriteFile (checkOnly : Bool) (path : System.FilePath) (expected : String) : IO Unit := do
  if checkOnly then
    if !(← path.pathExists) then
      throw <| IO.userError s!"[ogmr_spec_gen --check] MISSING GENERATED ARTIFACT: {path}"
    let actual ← IO.FS.readFile path
    if normalizeNewlines actual != normalizeNewlines expected then
      throw <| IO.userError s!"[ogmr_spec_gen --check] STALE GENERATED ARTIFACT: {path} (re-run ogmr_spec_gen without --check)"
  else
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path expected

unsafe def main (args : List String) : IO Unit := do
  let opts ←
    match parseArgs args with
    | .ok opts => pure opts
    | .error msg =>
      IO.eprintln s!"ogmr_spec_gen: {msg}"
      IO.Process.exit 1
  if opts.showHelp then
    printSpecGenUsage
    return

  let paths ← resolvePaths opts
  let formalDir := paths.formalDir
  let specDir := paths.specDir
  let checkOnly := opts.checkOnly

  let ogmrRootFile := formalDir / "OGMR.lean"
  let ogmrSubDir := formalDir / "OGMR"
  if !(← ogmrRootFile.pathExists) || !(← ogmrSubDir.isDir) then
    throw <| IO.userError s!"INVALID `--formal-dir` `{formalDir}`!"

  if opts.printPaths then
    IO.println s!"formalDir: {paths.formalDir}"
    IO.println s!"specDir: {paths.specDir}"
    IO.println s!"nativeDir: {paths.nativeDir}"
    IO.println s!"ogmrH: {paths.ogmrH}"
    IO.println s!"abiCOut: {paths.abiCOut}"
    return

  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `OGMR }, { module := `OGMR.Runtime.Examples }, { module := `OGMR.Spec.I18nZh }] {} (loadExts := true)

  -- 1. Exhaustive module classification, transitive Tier Import DAG, on-disk freshness, & axiom audit
  let isProjectModule (m : Name) : Bool := m == `OGMR || m.toString.startsWith "OGMR."
  let mut auditedModules : List Name := []
  let mut allDirectImports : Lean.NameMap (List Name) := {}
  let mut declModMap : Lean.NameMap Name := {}
  let mut seenAxioms : List Name := []
  let mut publicUserThms : Nat := 0
  let mut publicUserThmsList : List (Name × Name) := []
  let mut totalUserThms : Nat := 0
  let mut auditedProjDecls : Nat := 0

  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    let modData := env.header.moduleData[i]!
    allDirectImports := allDirectImports.insert modName (modData.imports.toList.map (·.module))
    if isProjectModule modName then
      if let .error err := classifyProjectModule modName then throw <| IO.userError err
      auditedModules := auditedModules ++ [modName]
      for nm in modData.constNames do
        declModMap := declModMap.insert nm modName
        match env.find? nm with
        | none => throw <| IO.userError s!"PROJECT MODULE `{modName}` DECLARATION `{nm}` MISSING!"
        | some (.axiomInfo _) => throw <| IO.userError s!"FORBIDDEN PROJECT AXIOM `{nm}` in `{modName}`!"
        | some ci =>
          auditedProjDecls := auditedProjDecls + 1
          if let .thmInfo _ := ci then
            if isOgmrUserTheorem env nm && (← (Lean.findDeclarationRanges? (m := RangeM) nm).run env).isSome then
              totalUserThms := totalUserThms + 1
              if isPublicOgmrUserTheorem env nm then
                publicUserThms := publicUserThms + 1
                publicUserThmsList := publicUserThmsList ++ [(modName, nm)]
          match checkAxiomsFor env nm with
          | .ok ax =>
            for a in ax do
              if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
          | .error err => throw <| IO.userError err
  if auditedModules.isEmpty then throw <| IO.userError "NO OGMR project modules discovered!"

  -- 1b. On-disk source completeness, .olean freshness, & lakefile version lock
  let diskModules := (`OGMR, ogmrRootFile) :: (← collectOnDiskOgmrModules ogmrSubDir `OGMR)
  let diskModNames := diskModules.map Prod.fst
  for (dm, srcPath) in diskModules do
    if !auditedModules.contains dm then
      throw <| IO.userError s!"UNAUDITED ON-DISK MODULE `{dm}` under `{formalDir}`!"
    let oleanPath ← Lean.findOLean dm
    if systemTimeGt (← srcPath.metadata).modified (← oleanPath.metadata).modified then
      throw <| IO.userError s!"STALE .olean FOR `{dm}`: rebuild with `lake build` before running `ogmr_spec_gen`!"
  for am in auditedModules do
    if !diskModNames.contains am then
      throw <| IO.userError s!"STALE AUDITED MODULE `{am}` has no matching .lean source!"
  let lakefilePath := formalDir / "lakefile.toml"
  let expectedLakeVer := s!"version = \"{formalVersionString}\""
  if !(← lakefilePath.pathExists) || !((← IO.FS.readFile lakefilePath).splitOn "\n").any (·.trimAscii.toString == expectedLakeVer) then
    throw <| IO.userError s!"LAKEFILE VERSION MISMATCH: `{lakefilePath}` must declare `{expectedLakeVer}`!"

  -- 1c. Transitive Tier Import DAG enforcement
  for modName in auditedModules do
    let .ok cMod := classifyProjectModule modName | throw <| IO.userError s!"UNCLASSIFIED `{modName}`"
    for dep in (reachableAllImports allDirectImports modName).filter isProjectModule do
      if dep == modName then throw <| IO.userError s!"CYCLIC IMPORT `{modName}`!"
      let .ok cDep := classifyProjectModule dep | throw <| IO.userError s!"UNCLASSIFIED `{dep}`"
      match cMod, cDep with
      | .leafAttr, _ => throw <| IO.userError s!"LEAF ATTR VIOLATION: `{modName}` imports `{dep}`!"
      | .tier _, .leafAttr => pure ()
      | .tier tM, .tier tD =>
        if tD > tM then throw <| IO.userError s!"UPWARD TIER IMPORT: `{modName}` (T{tM}) -> `{dep}` (T{tD})!"
      | .tier _, _ => throw <| IO.userError s!"FORBIDDEN TIER IMPORT: `{modName}` -> `{dep}` ({repr cDep})!"
      | .examples, .leafAttr => pure ()
      | .examples, .tier tD =>
        if tD > 1 then throw <| IO.userError s!"EXAMPLES TIER VIOLATION: `{modName}` -> `{dep}` (T{tD})!"
      | .examples, _ => throw <| IO.userError s!"FORBIDDEN EXAMPLES IMPORT: `{modName}` -> `{dep}`!"
      | .docLeaf, .leafAttr => pure ()
      | .docLeaf, .tier tD =>
        if tD > 2 then throw <| IO.userError s!"DOC LEAF TIER VIOLATION: `{modName}` -> `{dep}` (T{tD})!"
      | .docLeaf, _ => throw <| IO.userError s!"FORBIDDEN DOC LEAF IMPORT: `{modName}` -> `{dep}` ({repr cDep})!"
      | .i18nLeaf, .leafAttr | .i18nLeaf, .docLeaf | .i18nLeaf, .tier _ => pure ()
      | .i18nLeaf, _ => throw <| IO.userError s!"FORBIDDEN I18N IMPORT: `{modName}` -> `{dep}` ({repr cDep})!"
      | .umbrella, .i18nLeaf | .umbrella, .docLeaf | .umbrella, .examples =>
        throw <| IO.userError s!"FORBIDDEN NON-NORMATIVE IMPORT IN UMBRELLA `OGMR`: `{dep}`!"
      | .umbrella, _ => pure ()

  -- 2. Reflect & audit @[ogmr_def] / @[ogmr_unit] / @[ogmr_example] anchors and @[ogmr_prop] theorems
  let rawAnchors := getAllAnchors env
  let rawProps := getAllProps env
  if rawAnchors.isEmpty then throw <| IO.userError "NO @[ogmr_def/unit/example] anchors discovered!"

  let mut seenUnitKeys : List (String × Name) := []
  let mut seenZoneOrder : List ((SpecZone × Nat) × Name) := []
  let mut anchorByKey : List (String × (Name × AnchorKind × SpecAnchorEntry)) := []
  for (declName, kind, entry) in rawAnchors do
    if let some (_, prev) := seenUnitKeys.find? (·.1 == entry.unitKey) then
      throw <| IO.userError s!"DUPLICATE unitKey `{entry.unitKey}` on `{prev}` and `{declName}`!"
    seenUnitKeys := seenUnitKeys ++ [(entry.unitKey, declName)]
    if let some (_, prev) := seenZoneOrder.find? (·.1 == (entry.zone, entry.order)) then
      throw <| IO.userError s!"DUPLICATE (zone={repr entry.zone}, order={entry.order}) between `{prev}` and `{declName}`!"
    seenZoneOrder := seenZoneOrder ++ [((entry.zone, entry.order), declName)]
    anchorByKey := anchorByKey ++ [(entry.unitKey, (declName, kind, entry))]

  let mut seenPropOrder : List ((String × Nat) × Name) := []
  let mut propsByKey : List (String × List ReflectedProp) := []
  for (propName, propEntry) in rawProps do
    let some (anchorName, anchorKind, anchorEntry) := (anchorByKey.find? (·.1 == propEntry.unitKey)).map Prod.snd
      | throw <| IO.userError s!"ORPHAN @[ogmr_prop] `{propName}` targets unknown `{propEntry.unitKey}`!"
    if anchorKind == .exampleAnchor then
      throw <| IO.userError s!"FORBIDDEN @[ogmr_prop] `{propName}` attached to @[ogmr_example] `{anchorName}`!"
    if let some (_, prev) := seenPropOrder.find? (·.1 == (propEntry.unitKey, propEntry.order)) then
      throw <| IO.userError s!"DUPLICATE @[ogmr_prop] ({propEntry.unitKey}, {propEntry.order}) between `{prev}` and `{propName}`!"
    seenPropOrder := seenPropOrder ++ [((propEntry.unitKey, propEntry.order), propName)]
    match env.find? propName with
    | some (.thmInfo _) => pure ()
    | _ => throw <| IO.userError s!"NON-THEOREM @[ogmr_prop] `{propName}`!"
    match declModMap.find? propName with
    | some propMod =>
      if propMod == `OGMR.Runtime.Examples || !propMod.toString.startsWith anchorEntry.zone.requiredModulePrefix then
        throw <| IO.userError s!"ZONE-TO-MODULE LEAKAGE on @[ogmr_prop] `{propName}` (`{propMod}`)!"
    | none => throw <| IO.userError s!"@[ogmr_prop] `{propName}` not in any audited OGMR module!"
    let some rawDoc ← Lean.findDocString? env propName | throw <| IO.userError s!"MISSING DOCSTRING on `{propName}`!"
    let docEn := cleanDocString rawDoc
    if isBlankText docEn then throw <| IO.userError s!"EMPTY DOCSTRING on `{propName}`!"
    let (_, formalSrc) ← renderFormalDecl env propName
    let rp : ReflectedProp := { name := propName, entry := propEntry, docEn := docEn, formalSrc := formalSrc }
    match propsByKey.findIdx? (·.1 == propEntry.unitKey) with
    | none => propsByKey := propsByKey ++ [(propEntry.unitKey, [rp])]
    | some idx => propsByKey := propsByKey.mapIdx fun i p => if i == idx then (p.1, p.2 ++ [rp]) else p

  let mut allUnits : List ReflectedUnit := []
  let mut defCount : Nat := 0
  let mut unitCount : Nat := 0
  let mut exCount : Nat := 0
  for (declName, kind, entry) in rawAnchors do
    let some ci := env.find? declName | throw <| IO.userError s!"Anchor `{declName}` missing!"
    match declModMap.find? declName with
    | some anchorMod =>
      if kind == .exampleAnchor && anchorMod != `OGMR.Runtime.Examples then
        throw <| IO.userError s!"@[ogmr_example] `{declName}` must reside in `OGMR.Runtime.Examples`!"
      if kind != .exampleAnchor && anchorMod == `OGMR.Runtime.Examples then
        throw <| IO.userError s!"FORBIDDEN NORMATIVE ANCHOR `{declName}` in `OGMR.Runtime.Examples`!"
      if !anchorMod.toString.startsWith entry.zone.requiredModulePrefix then
        throw <| IO.userError s!"ZONE-TO-MODULE LEAKAGE on `{declName}` (`{anchorMod}`)!"
    | none => throw <| IO.userError s!"Anchor `{declName}` not owned by any audited OGMR module!"
    let sortedProps := ((propsByKey.find? (·.1 == entry.unitKey)).map Prod.snd |>.getD []).mergeSort fun a b =>
      if a.entry.order != b.entry.order then a.entry.order < b.entry.order else a.name.toString < b.name.toString
    match kind with
    | .defAnchor =>
      defCount := defCount + 1
      match ci with | .inductInfo _ | .defnInfo _ => pure () | _ => throw <| IO.userError s!"INVALID @[ogmr_def] KIND `{declName}`!"
      if sortedProps.isEmpty then throw <| IO.userError s!"UNBACKED @[ogmr_def] `{declName}` (0 @[ogmr_prop])!"
    | .unitAnchor =>
      unitCount := unitCount + 1
      match ci with | .thmInfo _ => pure () | _ => throw <| IO.userError s!"NON-THEOREM @[ogmr_unit] `{declName}`!"
    | .exampleAnchor =>
      exCount := exCount + 1
      if entry.zone != .runtimeScenarios then throw <| IO.userError s!"@[ogmr_example] `{declName}` outside `runtimeScenarios`!"
      match ci with | .thmInfo _ => pure () | _ => throw <| IO.userError s!"NON-THEOREM @[ogmr_example] `{declName}`!"
    let some rawDoc ← Lean.findDocString? env declName | throw <| IO.userError s!"MISSING DOCSTRING on `{declName}`!"
    let docEn := cleanDocString rawDoc
    if isBlankText docEn then throw <| IO.userError s!"EMPTY DOCSTRING on `{declName}`!"
    let (declKind, formalSrc) ← renderFormalDecl env declName
    allUnits := allUnits ++ [{ name := declName, kind := kind, entry := entry, declKind := declKind,
                               docEn := docEn, formalSrc := formalSrc, props := sortedProps }]

  -- 3. Reflect & audit all structured spec slots, TCB inventory, and 27-family zh-CN coverage
  let (spec, consumedSpecCount) ← reflectAllSpecData env declModMap
  let (tcbTier2, tcbTier3) ← auditAllSlotsAndAbi env declModMap spec
  let zh ← reflectAllZhMaps env declModMap
  validateZhCoverage allUnits spec zh tcbTier2 tcbTier3

  let byZone (z : SpecZone) : List ReflectedUnit :=
    (allUnits.filter (·.entry.zone == z)).mergeSort fun a b =>
      if a.entry.order != b.entry.order then a.entry.order < b.entry.order else a.name.toString < b.name.toString
  let countTierDecls (t : Nat) : Nat :=
    (SpecZone.all.filter fun z => z.tier == t && !z.isExampleZone).foldl
      (fun acc z => acc + (byZone z).foldl (fun a u => a + 1 + u.props.length) 0) 0

  let stats : AuditStats :=
    { defAnchorCount := defCount, unitAnchorCount := unitCount, propThmCount := rawProps.length,
      exampleCount := exCount, theoryDeclCount := countTierDecls 0, runtimeDeclCount := countTierDecls 1,
      interfaceDeclCount := countTierDecls 2, tcbTier2Count := tcbTier2.length, tcbTier3Count := tcbTier3.length,
      publicUserThms := publicUserThms, totalUserThms := totalUserThms, axiomsUsed := seenAxioms.map Name.toString }

  -- 4. Emit & post-render audit all 12 specification documents (6 bilingual pairs)
  let readmeEn := emitReadmeDoc enStrings spec zh false
  let readmeZh := emitReadmeDoc zhStrings spec zh true
  let (theoryEn, zTheory) := emitTheoryDoc enStrings zh false byZone
  let (theoryZh, _)       := emitTheoryDoc zhStrings zh true  byZone
  let (runtimeEn, zRuntime) ← emitRuntimeDoc enStrings spec zh false byZone
  let (runtimeZh, _)        ← emitRuntimeDoc zhStrings spec zh true  byZone
  let (ifaceEn, zIface) := emitInterfaceDoc enStrings spec zh false byZone
  let (ifaceZh, _)      := emitInterfaceDoc zhStrings spec zh true  byZone
  let capiEn := emitCApiDoc enStrings spec zh false
  let capiZh := emitCApiDoc zhStrings spec zh true
  let verifEn ← emitVerificationDoc env enStrings spec zh false stats byZone tcbTier2 tcbTier3 publicUserThmsList
  let verifZh ← emitVerificationDoc env zhStrings spec zh true  stats byZone tcbTier2 tcbTier3 publicUserThmsList

  let emittedZones := zTheory ++ zRuntime ++ zIface
  for z in SpecZone.all do
    if (emittedZones.filter (· == z)).length != 1 then
      throw <| IO.userError s!"ZONE EMISSION FAILURE: `{repr z}`!"
    if (byZone z).isEmpty then
      throw <| IO.userError s!"EMPTY ZONE FAILURE: `{repr z}`!"
  let emittedAnchorNames := emittedZones.flatMap fun z => (byZone z).map (·.name)
  for u in allUnits do
    if (emittedAnchorNames.filter (· == u.name)).length != 1 then
      throw <| IO.userError s!"ANCHOR EMISSION FAILURE: `{u.name}`!"

  for (docNm, txt) in [("theory.md", theoryEn), ("theory.zh-CN.md", theoryZh),
                       ("runtime.md", runtimeEn), ("runtime.zh-CN.md", runtimeZh)] do
    assertZeroTcbTierDoc docNm txt
  for (docNm, txt) in [("theory.md", theoryEn), ("theory.zh-CN.md", theoryZh),
                       ("runtime.md", runtimeEn), ("runtime.zh-CN.md", runtimeZh),
                       ("interface.md", ifaceEn), ("interface.zh-CN.md", ifaceZh)] do
    assertNoC11AbiLeakage docNm txt
  let docOutputs : List (String × System.FilePath × String) := [
    ("README.md",             specDir / "README.md",             readmeEn),
    ("README.zh-CN.md",       specDir / "README.zh-CN.md",       readmeZh),
    ("theory.md",             specDir / "theory.md",             theoryEn),
    ("theory.zh-CN.md",       specDir / "theory.zh-CN.md",       theoryZh),
    ("runtime.md",            specDir / "runtime.md",            runtimeEn),
    ("runtime.zh-CN.md",      specDir / "runtime.zh-CN.md",      runtimeZh),
    ("interface.md",          specDir / "interface.md",          ifaceEn),
    ("interface.zh-CN.md",    specDir / "interface.zh-CN.md",    ifaceZh),
    ("c-api.md",              specDir / "c-api.md",              capiEn),
    ("c-api.zh-CN.md",        specDir / "c-api.zh-CN.md",        capiZh),
    ("verification.md",       specDir / "verification.md",       verifEn),
    ("verification.zh-CN.md", specDir / "verification.zh-CN.md", verifZh)
  ]
  for (docNm, _, txt) in docOutputs do assertCommonDocPurity docNm txt

  -- 5. Generate & canonical-LF-lock pure-ASCII `ogmr.h` and freestanding `ogmr_abi_check.c` directly from Lean AbiSpec
  let ogmrH := emitOgmrH spec.abiHandles spec.abiValueIds spec.abiEnums spec.abiStructs spec.abiCallbacks spec.abiFunctions
  if ogmrH.toList.any (fun c => c.toNat ≥ 128) then
    throw <| IO.userError "GENERATED `ogmr.h` CONTAINS NON-ASCII CHARACTERS (must be pure 7-bit ASCII)!"
  let abiC := emitAbiVerifyC spec.abiHandles spec.abiValueIds spec.abiEnums spec.abiStructs spec.abiCallbacks spec.abiFunctions

  let effectiveOgmrH   : System.FilePath := paths.ogmrH
  let effectiveAbiCOut : System.FilePath := paths.abiCOut

  IO.println s!"[ogmr_spec_gen] Kernel verification PASSED (Spec v{specVersionString}, Formal Suite v{formalVersionString}, Native Patch {nativeVersionPatch}): {stats.defAnchorCount} @[ogmr_def] + {stats.unitAnchorCount} @[ogmr_unit] + {stats.propThmCount} @[ogmr_prop] (+ {stats.exampleCount} @[ogmr_example]); {consumedSpecCount} reflected spec items/lists across {SpecItemSlot.all.length} slots; Theory={stats.theoryDeclCount}, Runtime={stats.runtimeDeclCount}, Interface={stats.interfaceDeclCount}; TCB(Tier0-1=0, Tier2={stats.tcbTier2Count}, Tier3={stats.tcbTier3Count}); {stats.publicUserThms} public / {stats.totalUserThms} total source-ranged theorems; {auditedProjDecls} declarations audited across {auditedModules.length}/{diskModules.length} on-disk modules (0 custom axioms, 0 sorryAx, {ZhRegistryKind.all.length}-family bijective zh-CN), axioms = {stats.axiomsUsed}."

  for (_, path, content) in docOutputs do checkOrWriteFile checkOnly path content
  checkOrWriteFile checkOnly effectiveOgmrH ogmrH
  checkOrWriteFile checkOnly effectiveAbiCOut abiC

  if checkOnly then
    IO.println s!"[ogmr_spec_gen --check] All 14 generated artifacts match Lean 4 output (12 spec docs + {effectiveOgmrH} + {effectiveAbiCOut})."
  else
    IO.println s!"[ogmr_spec_gen] Wrote all 14 generated artifacts (12 spec docs under {specDir} + {effectiveOgmrH} + {effectiveAbiCOut})."
