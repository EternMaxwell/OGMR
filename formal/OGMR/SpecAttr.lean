import Lean.Attributes

/-!
  # OGMR.SpecAttr — Declaration-Driven Specification Attribute (`@[ogmr_spec]`)

  Provides a lightweight Lean 4 parametric attribute `@[ogmr_spec <zone> <order>]` that marks
  normative specification declarations directly on real `structure`, `inductive`, `def`, and
  `theorem` items. Internal proof plumbing and helper lemmas omit this attribute and are never
  exposed in generated specifications.

  `ogmr_spec_gen` reflects the compiled `OGMR` environment, discovers all `@[ogmr_spec]`
  declarations automatically, extracts their docstrings and kernel-checked types/fields/theorems,
  audits axioms, and synthesizes `spec/ogmr.md`, `spec/c-api.md`, and their Chinese counterparts.
-/

namespace OGMR.SpecAttr

open Lean

/-- Structural zone within OGMR's two normative documents (`ogmr.md` and `c-api.md`). -/
inductive SpecZone where
  | coreLexicon
  | coreGraph
  | coreDynamics
  | couplingBoundary
  | couplingThreeExit
  | couplingRuntime
  | worldAdapter
  | scenarios
  | capiModel
  | capiFirewall
  deriving DecidableEq, Repr, Inhabited

def SpecZone.parse? : String → Option SpecZone
  | "coreLexicon"       => some .coreLexicon
  | "coreGraph"         => some .coreGraph
  | "coreDynamics"      => some .coreDynamics
  | "couplingBoundary"  => some .couplingBoundary
  | "couplingThreeExit" => some .couplingThreeExit
  | "couplingRuntime"   => some .couplingRuntime
  | "worldAdapter"      => some .worldAdapter
  | "scenarios"         => some .scenarios
  | "capiModel"         => some .capiModel
  | "capiFirewall"      => some .capiFirewall
  | _                   => none

def SpecZone.key : SpecZone → String
  | .coreLexicon       => "coreLexicon"
  | .coreGraph         => "coreGraph"
  | .coreDynamics      => "coreDynamics"
  | .couplingBoundary  => "couplingBoundary"
  | .couplingThreeExit => "couplingThreeExit"
  | .couplingRuntime   => "couplingRuntime"
  | .worldAdapter      => "worldAdapter"
  | .scenarios         => "scenarios"
  | .capiModel         => "capiModel"
  | .capiFirewall      => "capiFirewall"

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
        | none => throwError "unknown ogmr_spec zone '{z.getId}'; expected one of coreLexicon, coreGraph, coreDynamics, couplingBoundary, couplingThreeExit, couplingRuntime, worldAdapter, scenarios, capiModel, capiFirewall"
      | _ => throwError "expected syntax: @[ogmr_spec <zone> <order> \"<title>\"]"
  }

/-- Retrieve all `@[ogmr_spec]` entries belonging to `zone`, sorted by ascending `order` then declaration name. -/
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

end OGMR.SpecAttr
