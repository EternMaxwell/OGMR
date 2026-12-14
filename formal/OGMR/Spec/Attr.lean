import Lean.Attributes

/-!
  # OGMR.Spec.Attr — 4-Tier `Definition + Properties + TCB` Specification Attributes

  Defines four strict, kernel-audited specification attributes:
  1. `@[ogmr_def <zone> <order> <unitKey> "<Title>"]`:
     Normative definition anchor (`structure` / `class` / `inductive` / `def`, NEVER a theorem).
     Must carry a definitional-only docstring AND have `≥ 1` attached `@[ogmr_prop <unitKey> ...]`.
  2. `@[ogmr_unit <zone> <order> <unitKey> "<Title>"]`:
     Normative theorem-unit anchor (MUST be `.thmInfo`), optionally extended with additional
     `@[ogmr_prop <unitKey> ...]` theorems.
  3. `@[ogmr_prop <unitKey> <propOrder> "<Short Property Title>"]`:
     Atomic verified property attached to `<unitKey>` (MUST be `.thmInfo` and pass strict
     axiom hygiene `{propext, Classical.choice, Quot.sound}`).
  4. `@[ogmr_example <zone> <order> <unitKey> "<Title>"]`:
     Strictly illustrative, non-normative scenario walkthrough (permitted ONLY in `runtimeScenarios`,
     MUST be `.thmInfo`, never used as sole backing for any normative requirement).

  Also defines `TcbGate` and `BackingRef` for CompCert-style explicit Trusted Computing Base (TCB)
  boundary accounting in Tier 2 (`interface.md`) and Tier 3 (`c-api.md`), with **zero TCB**
  permitted in Tier 0 (`theory.md`) and Tier 1 (`runtime.md`).
-/

namespace OGMR.Spec.Attr

open Lean

/-- Normative zone within OGMR's 4-tier specification suite. -/
inductive SpecZone where
  -- Tier 0: spec/theory.md (strictly OGMR.Theory.*)
  | theoryLexicon
  | theoryConduit
  | theoryLif
  | theoryBoundary
  | theoryBridge
  -- Tier 1: spec/runtime.md (strictly OGMR.Runtime.*)
  | runtimeCoreIR
  | runtimeAdapter
  | runtimeLifecycle
  | runtimeScenarios
  -- Tier 2: spec/interface.md (strictly OGMR.Interface.*)
  | interfaceModel
  | interfaceAuthoring
  | interfaceFirewall
  deriving DecidableEq, Repr, Inhabited

def SpecZone.parse? : String → Option SpecZone
  | "theoryLexicon"      => some .theoryLexicon
  | "theoryConduit"      => some .theoryConduit
  | "theoryLif"          => some .theoryLif
  | "theoryBoundary"     => some .theoryBoundary
  | "theoryBridge"       => some .theoryBridge
  | "runtimeCoreIR"      => some .runtimeCoreIR
  | "runtimeAdapter"     => some .runtimeAdapter
  | "runtimeLifecycle"   => some .runtimeLifecycle
  | "runtimeScenarios"   => some .runtimeScenarios
  | "interfaceModel"     => some .interfaceModel
  | "interfaceAuthoring" => some .interfaceAuthoring
  | "interfaceFirewall"  => some .interfaceFirewall
  | _                    => none

/-- Required Lean module namespace prefix enforcing strict zone-to-module tier containment. -/
def SpecZone.requiredModulePrefix : SpecZone → String
  | .theoryLexicon | .theoryConduit | .theoryLif | .theoryBoundary | .theoryBridge => "OGMR.Theory."
  | .runtimeCoreIR | .runtimeAdapter | .runtimeLifecycle | .runtimeScenarios       => "OGMR.Runtime."
  | .interfaceModel | .interfaceAuthoring | .interfaceFirewall                     => "OGMR.Interface."

def SpecZone.tierIndex : SpecZone → Nat
  | .theoryLexicon | .theoryConduit | .theoryLif | .theoryBoundary | .theoryBridge => 0
  | .runtimeCoreIR | .runtimeAdapter | .runtimeLifecycle | .runtimeScenarios       => 1
  | .interfaceModel | .interfaceAuthoring | .interfaceFirewall                     => 2

/-- CompCert-style host/ABI verification gate for explicitly audited TCB boundary obligations
    (strictly forbidden in Tier 0 and Tier 1; explicitly inventoried in Tier 2 and Tier 3). -/
inductive TcbGate where
  | gate3aC11Abi     -- C11 header syntax, 64-bit struct `sizeof`/`alignof`/`offsetof` `_Static_assert`
  | gate4Conformance -- Native runtime conformance suite (NULL pointers, IEEE-754 NaN/Inf, OOM, raw pointers, threading)
  deriving DecidableEq, Repr, Inhabited

def TcbGate.labelEn : TcbGate → String
  | .gate3aC11Abi     => "Gate 3A (C11 ABI `_Static_assert`)"
  | .gate4Conformance => "Gate 4 (Host Conformance Suite)"

/-- Typed formal backing reference for any structured spec row or C11 ABI contract. -/
inductive BackingRef where
  | proven (thm : Name)
  | tcb    (gate : TcbGate) (obligation : String)
  deriving DecidableEq, Repr, Inhabited

def BackingRef.isTcb : BackingRef → Bool
  | .proven _ => false
  | .tcb _ _  => true

/-- Anchor metadata for `@[ogmr_def]`, `@[ogmr_unit]`, and `@[ogmr_example]`. -/
structure SpecAnchorEntry where
  zone    : SpecZone
  order   : Nat
  unitKey : String
  title   : String
  deriving Repr, Inhabited, DecidableEq

/-- Property metadata for `@[ogmr_prop]`. -/
structure SpecPropEntry where
  unitKey : String
  order   : Nat
  title   : String
  deriving Repr, Inhabited, DecidableEq

syntax (name := ogmrDefAttr)     "ogmr_def"     ident num ident str : attr
syntax (name := ogmrUnitAttr)    "ogmr_unit"    ident num ident str : attr
syntax (name := ogmrPropAttr)    "ogmr_prop"    ident num str       : attr
syntax (name := ogmrExampleAttr) "ogmr_example" ident num ident str : attr

initialize ogmrDefExt : ParametricAttribute SpecAnchorEntry ←
  registerParametricAttribute {
    name := `ogmrDefAttr
    descr := "Marks a normative OGMR definition anchor with (zone, order, unitKey, title)."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_def $z:ident $n:num $k:ident $t:str) =>
        match SpecZone.parse? z.getId.toString with
        | some zone => return { zone := zone, order := n.getNat, unitKey := k.getId.toString, title := t.getString }
        | none => throwError "unknown ogmr_def zone '{z.getId}'"
      | _ => throwError "expected syntax: @[ogmr_def <zone> <order> <unitKey> \"<title>\"]"
  }

initialize ogmrUnitExt : ParametricAttribute SpecAnchorEntry ←
  registerParametricAttribute {
    name := `ogmrUnitAttr
    descr := "Marks a normative OGMR theorem-unit anchor with (zone, order, unitKey, title)."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_unit $z:ident $n:num $k:ident $t:str) =>
        match SpecZone.parse? z.getId.toString with
        | some zone => return { zone := zone, order := n.getNat, unitKey := k.getId.toString, title := t.getString }
        | none => throwError "unknown ogmr_unit zone '{z.getId}'"
      | _ => throwError "expected syntax: @[ogmr_unit <zone> <order> <unitKey> \"<title>\"]"
  }

initialize ogmrPropExt : ParametricAttribute SpecPropEntry ←
  registerParametricAttribute {
    name := `ogmrPropAttr
    descr := "Attaches a verified atomic property theorem to a normative OGMR unitKey."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_prop $k:ident $n:num $t:str) =>
        return { unitKey := k.getId.toString, order := n.getNat, title := t.getString }
      | _ => throwError "expected syntax: @[ogmr_prop <unitKey> <order> \"<title>\"]"
  }

initialize ogmrExampleExt : ParametricAttribute SpecAnchorEntry ←
  registerParametricAttribute {
    name := `ogmrExampleAttr
    descr := "Marks an illustrative, non-normative OGMR scenario walkthrough (runtimeScenarios only)."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_example $z:ident $n:num $k:ident $t:str) =>
        match SpecZone.parse? z.getId.toString with
        | some .runtimeScenarios =>
          return { zone := .runtimeScenarios, order := n.getNat, unitKey := k.getId.toString, title := t.getString }
        | some other =>
          throwError "ogmr_example is strictly restricted to zone `runtimeScenarios`, got `{repr other}`"
        | none => throwError "unknown ogmr_example zone '{z.getId}'"
      | _ => throwError "expected syntax: @[ogmr_example runtimeScenarios <order> <unitKey> \"<title>\"]"
  }

inductive AnchorKind where
  | defAnchor
  | unitAnchor
  | exampleAnchor
  deriving DecidableEq, Repr, Inhabited

/-- All unit anchors (`@[ogmr_def]` + `@[ogmr_unit]`) in `zone`, sorted by ascending `(order, name)`. -/
def getAnchorsForZone (env : Environment) (zone : SpecZone) :
    List (Name × AnchorKind × SpecAnchorEntry) :=
  let all : List (Name × AnchorKind × SpecAnchorEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      let acc1 := match ogmrDefExt.getParam? env declName with
        | some e => if e.zone == zone then (declName, .defAnchor, e) :: acc else acc
        | none => acc
      let acc2 := match ogmrUnitExt.getParam? env declName with
        | some e => if e.zone == zone then (declName, .unitAnchor, e) :: acc1 else acc1
        | none => acc1
      match ogmrExampleExt.getParam? env declName with
      | some e => if e.zone == zone then (declName, .exampleAnchor, e) :: acc2 else acc2
      | none => acc2
  all.mergeSort (fun a b =>
    if a.2.2.order != b.2.2.order then a.2.2.order < b.2.2.order
    else a.1.toString < b.1.toString)

/-- All unit anchors across all zones. -/
def getAllAnchors (env : Environment) : List (Name × AnchorKind × SpecAnchorEntry) :=
  let all : List (Name × AnchorKind × SpecAnchorEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      let acc1 := match ogmrDefExt.getParam? env declName with
        | some e => (declName, .defAnchor, e) :: acc
        | none => acc
      let acc2 := match ogmrUnitExt.getParam? env declName with
        | some e => (declName, .unitAnchor, e) :: acc1
        | none => acc1
      match ogmrExampleExt.getParam? env declName with
      | some e => (declName, .exampleAnchor, e) :: acc2
      | none => acc2
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

/-- All `@[ogmr_prop]` theorems attached to `unitKey`, sorted by ascending `(order, name)`. -/
def getPropsForUnit (env : Environment) (unitKey : String) : List (Name × SpecPropEntry) :=
  let all : List (Name × SpecPropEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrPropExt.getParam? env declName with
      | some e => if e.unitKey == unitKey then (declName, e) :: acc else acc
      | none => acc
  all.mergeSort (fun a b =>
    if a.2.order != b.2.order then a.2.order < b.2.order
    else a.1.toString < b.1.toString)

/-- All `@[ogmr_prop]` theorems across the entire environment. -/
def getAllProps (env : Environment) : List (Name × SpecPropEntry) :=
  let all : List (Name × SpecPropEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrPropExt.getParam? env declName with
      | some e => (declName, e) :: acc
      | none => acc
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

end OGMR.Spec.Attr
