import Lean.Attributes

/-!
  # OGMR.Spec.Attr — 4-Tier Declaration-Driven Specification Attribute (`@[ogmr_spec]`)

  Marks normative specification declarations across OGMR's four architectural tiers:
  - Tier 0 (`theory*`): Pure continuous mathematical core and continuous-to-discrete bridge
  - Tier 1 (`runtime*`): Discrete operational runtime, channel roles, and world-adapter guide
  - Tier 2 (`interface*`): Language-agnostic abstract interface, authoring abstractions, and firewall
  (Tier 3 `c-api.md` is projected mechanically from `OGMR.Bindings.AbiSpec`.)

  Internal proof plumbing omits `@[ogmr_spec]` and never leaks into generated specification documents.
-/

namespace OGMR.Spec.Attr

open Lean

/-- Normative zone within OGMR's 4-tier specification suite. -/
inductive SpecZone where
  -- Tier 0: spec/theory.md
  | theoryLexicon
  | theoryConduit
  | theoryLif
  | theoryBoundary
  | theoryBridge
  -- Tier 1: spec/runtime.md
  | runtimeCoreIR
  | runtimeAdapter
  | runtimeLifecycle
  | runtimeScenarios
  -- Tier 2: spec/interface.md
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

def SpecZone.key : SpecZone → String
  | .theoryLexicon      => "theoryLexicon"
  | .theoryConduit      => "theoryConduit"
  | .theoryLif          => "theoryLif"
  | .theoryBoundary     => "theoryBoundary"
  | .theoryBridge       => "theoryBridge"
  | .runtimeCoreIR      => "runtimeCoreIR"
  | .runtimeAdapter     => "runtimeAdapter"
  | .runtimeLifecycle   => "runtimeLifecycle"
  | .runtimeScenarios   => "runtimeScenarios"
  | .interfaceModel     => "interfaceModel"
  | .interfaceAuthoring => "interfaceAuthoring"
  | .interfaceFirewall  => "interfaceFirewall"

structure SpecEntry where
  zone  : SpecZone
  order : Nat
  title : String
  deriving Repr, Inhabited, DecidableEq

syntax (name := ogmrSpecAttr) "ogmr_spec" ident num str : attr

initialize ogmrSpecExt : ParametricAttribute SpecEntry ←
  registerParametricAttribute {
    name := `ogmrSpecAttr
    descr := "Marks a normative OGMR specification declaration with (zone, order, title)."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_spec $z:ident $n:num $t:str) =>
        match SpecZone.parse? z.getId.toString with
        | some zone => return { zone := zone, order := n.getNat, title := t.getString }
        | none => throwError "unknown ogmr_spec zone '{z.getId}'; expected one of theoryLexicon, theoryConduit, theoryLif, theoryBoundary, theoryBridge, runtimeCoreIR, runtimeAdapter, runtimeLifecycle, runtimeScenarios, interfaceModel, interfaceAuthoring, interfaceFirewall"
      | _ => throwError "expected syntax: @[ogmr_spec <zone> <order> \"<title>\"]"
  }

/-- Retrieve all `@[ogmr_spec]` entries belonging to `zone`, sorted by ascending `order` then name. -/
def getSpecEntriesForZone (env : Environment) (zone : SpecZone) : List (Name × SpecEntry) :=
  let all : List (Name × SpecEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrSpecExt.getParam? env declName with
      | some entry => if entry.zone == zone then (declName, entry) :: acc else acc
      | none => acc
  all.mergeSort (fun a b =>
    if a.2.order != b.2.order then a.2.order < b.2.order
    else a.1.toString < b.1.toString)

/-- Retrieve all `@[ogmr_spec]` entries across all zones. -/
def getAllSpecEntries (env : Environment) : List (Name × SpecEntry) :=
  let all : List (Name × SpecEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrSpecExt.getParam? env declName with
      | some entry => (declName, entry) :: acc
      | none => acc
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

end OGMR.Spec.Attr
