import Lean.Attributes

/-!
  # OGMR.Spec.Attr — 4-Tier Pure Attribute-Reflected Specification Metadata

  Pure leaf module (0 project imports) defining OGMR's kernel-audited attribute reflection system:

  1. **Normative Declaration Anchors & Properties (Tiers 0–2)**:
     - `@[ogmr_def <zone> <order> <unitKey> "<Title>"]`:
       Normative definition anchor (`structure` / `class` / `inductive` / `def`, NEVER a theorem).
       Must carry a definitional docstring AND have `≥ 1` attached `@[ogmr_prop <unitKey> ...]`.
     - `@[ogmr_unit <zone> <order> <unitKey> "<Title>"]`:
       Normative theorem-unit anchor (MUST be `.thmInfo`), optionally extended with `@[ogmr_prop]`.
     - `@[ogmr_prop <unitKey> <propOrder> "<Short Property Title>"]`:
       Atomic verified property attached to `<unitKey>` (MUST be `.thmInfo` and pass axiom hygiene).
     - `@[ogmr_example runtimeScenarios <order> <unitKey> "<Title>"]`:
       Strictly illustrative, non-normative walkthrough (permitted ONLY in `OGMR.Runtime.Examples`).

  2. **Structured Spec Item & Table Reflection (README & Tiers 1–3)**:
     - `@[ogmr_spec_item <slot> <order>]`:
       Individual extensible spec entity or contract (`def : T`), reflected directly from the
       compiled Lean environment without any monolithic aggregation list.
     - `@[ogmr_spec_list <slot> <order>]`:
       Closed-inductive bijective table or cross-tier mechanical projection (`def : List T`),
       reflected directly from the compiled Lean environment.

  3. **Isolated Chinese (`zh-CN`) Translation Registry Reflection**:
     - `@[ogmr_zh_registry <kind>]`:
       Marks each translation map in `OGMR.Spec.I18nZh` for generic bijective coverage auditing.

  Every zone (`SpecZone.all`), spec item slot (`SpecItemSlot.all`), and translation registry kind
  (`ZhRegistryKind.all`) carries a kernel-proved completeness theorem so `SpecGen.lean` can never
  silently drop any newly added zone, slot, item, or translation family.
-/

namespace OGMR.Spec.Attr

open Lean

/-- Target specification document for declaration zones (`@[ogmr_def]` / `@[ogmr_unit]` / `@[ogmr_example]`). -/
inductive SpecDocId where
  | theory
  | runtime
  | interface
  deriving DecidableEq, Repr, Inhabited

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

def SpecZone.all : List SpecZone :=
  [ .theoryLexicon, .theoryConduit, .theoryLif, .theoryBoundary, .theoryBridge
  , .runtimeCoreIR, .runtimeAdapter, .runtimeLifecycle, .runtimeScenarios
  , .interfaceModel, .interfaceAuthoring, .interfaceFirewall ]

theorem SpecZone.all_complete : ∀ z : SpecZone, z ∈ SpecZone.all := by
  intro z; cases z <;> decide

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

def SpecZone.tier : SpecZone → Nat
  | .theoryLexicon | .theoryConduit | .theoryLif | .theoryBoundary | .theoryBridge => 0
  | .runtimeCoreIR | .runtimeAdapter | .runtimeLifecycle | .runtimeScenarios       => 1
  | .interfaceModel | .interfaceAuthoring | .interfaceFirewall                     => 2

def SpecZone.isExampleZone : SpecZone → Bool
  | .runtimeScenarios => true
  | _                 => false

def SpecZone.doc : SpecZone → SpecDocId
  | .theoryLexicon | .theoryConduit | .theoryLif | .theoryBoundary | .theoryBridge => .theory
  | .runtimeCoreIR | .runtimeAdapter | .runtimeLifecycle | .runtimeScenarios       => .runtime
  | .interfaceModel | .interfaceAuthoring | .interfaceFirewall                     => .interface

/-- Structured specification slot for `@[ogmr_spec_item]` / `@[ogmr_spec_list]` attribute reflection. -/
inductive SpecItemSlot where
  -- README overview
  | stabilityTier
  | versioningTrack
  -- Tier 1 (Runtime — STRICTLY ZERO TCB!)
  | theoryToRuntime
  | operationalChannelRole
  | worldPatternCard
  -- Tier 2 (Interface — Audited Host TCB)
  | interfaceProfile
  | abstractObject
  | abstractStatus
  | abstractScopedAction
  | abstractFirewall
  | bindingProjectionRule
  -- Tier 3 (C11 ABI — Audited ABI/Host TCB)
  | abiHeaderConvention
  | abiGeneralContract
  | abiAllocatorContract
  | abiOpaqueHandle
  | abiValueId
  | abiScopedAction
  | abiFirewall
  | abiEnum
  | abiStruct
  | abiFunction
  | abiCallbackTypedef
  | abiUsageSketch
  deriving DecidableEq, Repr, Inhabited

def SpecItemSlot.all : List SpecItemSlot :=
  [ .stabilityTier, .versioningTrack
  , .theoryToRuntime, .operationalChannelRole, .worldPatternCard
  , .interfaceProfile, .abstractObject, .abstractStatus, .abstractScopedAction
  , .abstractFirewall, .bindingProjectionRule
  , .abiHeaderConvention, .abiGeneralContract, .abiAllocatorContract
  , .abiOpaqueHandle, .abiValueId, .abiScopedAction, .abiFirewall
  , .abiEnum, .abiStruct, .abiFunction, .abiCallbackTypedef, .abiUsageSketch ]

theorem SpecItemSlot.all_complete : ∀ s : SpecItemSlot, s ∈ SpecItemSlot.all := by
  intro s; cases s <;> decide

def SpecItemSlot.parse? : String → Option SpecItemSlot
  | "stabilityTier"          => some .stabilityTier
  | "versioningTrack"        => some .versioningTrack
  | "theoryToRuntime"        => some .theoryToRuntime
  | "operationalChannelRole" => some .operationalChannelRole
  | "worldPatternCard"       => some .worldPatternCard
  | "interfaceProfile"       => some .interfaceProfile
  | "abstractObject"         => some .abstractObject
  | "abstractStatus"         => some .abstractStatus
  | "abstractScopedAction"   => some .abstractScopedAction
  | "abstractFirewall"       => some .abstractFirewall
  | "bindingProjectionRule"  => some .bindingProjectionRule
  | "abiHeaderConvention"    => some .abiHeaderConvention
  | "abiGeneralContract"     => some .abiGeneralContract
  | "abiAllocatorContract"   => some .abiAllocatorContract
  | "abiOpaqueHandle"        => some .abiOpaqueHandle
  | "abiValueId"             => some .abiValueId
  | "abiScopedAction"        => some .abiScopedAction
  | "abiFirewall"            => some .abiFirewall
  | "abiEnum"                => some .abiEnum
  | "abiStruct"              => some .abiStruct
  | "abiFunction"            => some .abiFunction
  | "abiCallbackTypedef"     => some .abiCallbackTypedef
  | "abiUsageSketch"         => some .abiUsageSketch
  | _                        => none

/-- Required module prefix for each structured spec slot. -/
def SpecItemSlot.requiredModulePrefix : SpecItemSlot → String
  | .stabilityTier | .versioningTrack
  | .theoryToRuntime | .operationalChannelRole | .worldPatternCard
  | .interfaceProfile | .abstractObject | .abstractStatus | .abstractScopedAction
  | .abstractFirewall | .bindingProjectionRule => "OGMR.Interface."
  | .abiHeaderConvention | .abiGeneralContract | .abiAllocatorContract
  | .abiOpaqueHandle | .abiValueId | .abiScopedAction | .abiFirewall
  | .abiEnum | .abiStruct | .abiFunction | .abiCallbackTypedef | .abiUsageSketch => "OGMR.Bindings."

/-- Maximum normative tier allowed for `.proven` theorems referenced by items in this slot. -/
def SpecItemSlot.maxBackingTier : SpecItemSlot → Nat
  | .stabilityTier | .versioningTrack => 0
  | .theoryToRuntime | .operationalChannelRole | .worldPatternCard => 1
  | .interfaceProfile | .abstractObject | .abstractStatus | .abstractScopedAction
  | .abstractFirewall | .bindingProjectionRule => 2
  | .abiHeaderConvention | .abiGeneralContract | .abiAllocatorContract
  | .abiOpaqueHandle | .abiValueId | .abiScopedAction | .abiFirewall
  | .abiEnum | .abiStruct | .abiFunction | .abiCallbackTypedef | .abiUsageSketch => 3

/-- Whether `.tcb` backing entries are permitted in this slot (strictly `false` in Tiers 0–1). -/
def SpecItemSlot.allowTcb : SpecItemSlot → Bool
  | .stabilityTier | .versioningTrack
  | .theoryToRuntime | .operationalChannelRole | .worldPatternCard => false
  | _ => true

/-- Whether items in this slot carry normative formal/TCB backing audited by `SpecGen`. -/
def SpecItemSlot.requiresBacking : SpecItemSlot → Bool
  | .stabilityTier | .versioningTrack | .interfaceProfile
  | .abiOpaqueHandle | .abiValueId | .abiEnum | .abiStruct
  | .abiCallbackTypedef | .abiUsageSketch => false
  | _ => true

/-- Prefix applied to `SpecRecord.scopeName` when recording TCB / backing audit labels. -/
def SpecItemSlot.tcbScopePrefix : SpecItemSlot → String
  | .theoryToRuntime        => "theoryToRuntime."
  | .operationalChannelRole => "operationalChannelRole."
  | .worldPatternCard       => "worldPatternCard."
  | .bindingProjectionRule  => "BindingProjection."
  | .abiHeaderConvention    => "ABI.header."
  | .abiGeneralContract     => "ABI."
  | .abiAllocatorContract   => "OgmrAllocator."
  | _                       => ""

/-- Enforced reflection mode per slot:
    - `itemsOnly`: open/extensible entities; `@[ogmr_spec_list]` is strictly rejected;
    - `closedListOnly`: closed-inductive bijective or mechanically projected table (exactly 1 `@[ogmr_spec_list]`, 0 `@[ogmr_spec_item]`);
    - `singletonItem`: exactly 1 `@[ogmr_spec_item]`, 0 `@[ogmr_spec_list]`. -/
inductive SlotMode where
  | itemsOnly
  | closedListOnly
  | singletonItem
  deriving DecidableEq, Repr, Inhabited

def SpecItemSlot.mode : SpecItemSlot → SlotMode
  | .abstractStatus | .abstractScopedAction | .abstractFirewall
  | .abiScopedAction | .abiFirewall => .closedListOnly
  | .abiUsageSketch => .singletonItem
  | _ => .itemsOnly

/-- Registry identifier for attribute-reflected Chinese (`zh-CN`) translation maps in `OGMR.Spec.I18nZh`. -/
inductive ZhRegistryKind where
  | declZh
  | stabilityTierZh
  | versioningTrackZh
  | theoryToRuntimeZh
  | operationalRoleZh
  | interfaceProfileZh
  | abstractObjectZh
  | abstractStatusZh
  | abstractScopedZh
  | abstractFirewallZh
  | bindingProjectionRuleZh
  | worldPatternCardZh
  | handleCategoryZh
  | handleDocZh
  | valueIdDocZh
  | callbackDocZh
  | abiHeaderConventionZh
  | generalContractZh
  | allocatorContractZh
  | scopedMatrixRowZh
  | firewallRowZh
  | enumDocZh
  | enumItemDocZh
  | structDocZh
  | fieldDocZh
  | funcSpecZh
  | tcbObligationZh
  deriving DecidableEq, Repr, Inhabited

def ZhRegistryKind.all : List ZhRegistryKind :=
  [ .declZh
  , .stabilityTierZh, .versioningTrackZh
  , .theoryToRuntimeZh, .operationalRoleZh
  , .interfaceProfileZh, .abstractObjectZh, .abstractStatusZh
  , .abstractScopedZh, .abstractFirewallZh, .bindingProjectionRuleZh
  , .worldPatternCardZh
  , .handleCategoryZh, .handleDocZh, .valueIdDocZh, .callbackDocZh
  , .abiHeaderConventionZh, .generalContractZh, .allocatorContractZh
  , .scopedMatrixRowZh, .firewallRowZh
  , .enumDocZh, .enumItemDocZh, .structDocZh, .fieldDocZh, .funcSpecZh
  , .tcbObligationZh ]

theorem ZhRegistryKind.all_complete : ∀ k : ZhRegistryKind, k ∈ ZhRegistryKind.all := by
  intro k; cases k <;> decide

def ZhRegistryKind.parse? : String → Option ZhRegistryKind
  | "declZh"                  => some .declZh
  | "stabilityTierZh"         => some .stabilityTierZh
  | "versioningTrackZh"       => some .versioningTrackZh
  | "theoryToRuntimeZh"       => some .theoryToRuntimeZh
  | "operationalRoleZh"       => some .operationalRoleZh
  | "interfaceProfileZh"      => some .interfaceProfileZh
  | "abstractObjectZh"        => some .abstractObjectZh
  | "abstractStatusZh"        => some .abstractStatusZh
  | "abstractScopedZh"        => some .abstractScopedZh
  | "abstractFirewallZh"      => some .abstractFirewallZh
  | "bindingProjectionRuleZh" => some .bindingProjectionRuleZh
  | "worldPatternCardZh"      => some .worldPatternCardZh
  | "handleCategoryZh"        => some .handleCategoryZh
  | "handleDocZh"             => some .handleDocZh
  | "valueIdDocZh"            => some .valueIdDocZh
  | "callbackDocZh"           => some .callbackDocZh
  | "abiHeaderConventionZh"   => some .abiHeaderConventionZh
  | "generalContractZh"       => some .generalContractZh
  | "allocatorContractZh"     => some .allocatorContractZh
  | "scopedMatrixRowZh"       => some .scopedMatrixRowZh
  | "firewallRowZh"           => some .firewallRowZh
  | "enumDocZh"               => some .enumDocZh
  | "enumItemDocZh"           => some .enumItemDocZh
  | "structDocZh"             => some .structDocZh
  | "fieldDocZh"              => some .fieldDocZh
  | "funcSpecZh"              => some .funcSpecZh
  | "tcbObligationZh"         => some .tcbObligationZh
  | _                         => none

/-- CompCert-style host/ABI verification gate for explicitly audited TCB boundary obligations
    (strictly forbidden in Tier 0 and Tier 1; explicitly inventoried in Tier 2 and Tier 3). -/
inductive TcbGate where
  | gate3aC11Abi     -- C11 header syntax, 64-bit struct `sizeof`/`alignof`/`offsetof` `_Static_assert`
  | gate4Conformance -- Native runtime conformance suite (NULL pointers, IEEE-754 NaN/Inf, OOM, raw pointers, threading)
  deriving DecidableEq, Repr, Inhabited

def TcbGate.all : List TcbGate := [.gate3aC11Abi, .gate4Conformance]

theorem TcbGate.all_complete : ∀ g : TcbGate, g ∈ TcbGate.all := by
  intro g; cases g <;> decide

def TcbGate.labelEn : TcbGate → String
  | .gate3aC11Abi     => "C11 ABI Static Checks"
  | .gate4Conformance => "Host Conformance Suite"

/-- Typed formal backing reference for any structured spec row or C11 ABI contract. -/
inductive BackingRef where
  | proven (thm : Name)
  | tcb    (gate : TcbGate) (obligation : String)
  deriving DecidableEq, Repr, Inhabited

/-- Typeclass unifying key extraction, non-blank English text auditing, and formal/TCB backing
    extraction across all attribute-reflected specification record types. -/
class SpecRecord (α : Type) where
  recordKey   : α → String
  enTexts     : α → List String
  backingRefs : α → List BackingRef := fun _ => []
  scopeName   : α → String := recordKey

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

/-- Slot metadata for `@[ogmr_spec_item]` and `@[ogmr_spec_list]`. -/
structure SpecSlotEntry where
  slot  : SpecItemSlot
  order : Nat
  deriving Repr, Inhabited, DecidableEq

syntax (name := ogmrDefAttr)        "ogmr_def"        ident num ident str : attr
syntax (name := ogmrUnitAttr)       "ogmr_unit"       ident num ident str : attr
syntax (name := ogmrPropAttr)       "ogmr_prop"       ident num str       : attr
syntax (name := ogmrExampleAttr)    "ogmr_example"    ident num ident str : attr
syntax (name := ogmrSpecItemAttr)   "ogmr_spec_item"  ident num           : attr
syntax (name := ogmrSpecListAttr)   "ogmr_spec_list"  ident num           : attr
syntax (name := ogmrZhRegistryAttr) "ogmr_zh_registry" ident              : attr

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

initialize ogmrSpecItemExt : ParametricAttribute SpecSlotEntry ←
  registerParametricAttribute {
    name := `ogmrSpecItemAttr
    descr := "Registers a single structured OGMR specification entity/contract under (slot, order)."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_spec_item $s:ident $n:num) =>
        match SpecItemSlot.parse? s.getId.toString with
        | some slot => return { slot := slot, order := n.getNat }
        | none => throwError "unknown ogmr_spec_item slot '{s.getId}'"
      | _ => throwError "expected syntax: @[ogmr_spec_item <slot> <order>]"
  }

initialize ogmrSpecListExt : ParametricAttribute SpecSlotEntry ←
  registerParametricAttribute {
    name := `ogmrSpecListAttr
    descr := "Registers a closed-inductive or cross-tier mechanically projected list under (slot, order)."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_spec_list $s:ident $n:num) =>
        match SpecItemSlot.parse? s.getId.toString with
        | some slot => return { slot := slot, order := n.getNat }
        | none => throwError "unknown ogmr_spec_list slot '{s.getId}'"
      | _ => throwError "expected syntax: @[ogmr_spec_list <slot> <order>]"
  }

initialize ogmrZhRegistryExt : ParametricAttribute ZhRegistryKind ←
  registerParametricAttribute {
    name := `ogmrZhRegistryAttr
    descr := "Registers an isolated zh-CN translation table in OGMR.Spec.I18nZh."
    getParam := fun _decl stx => do
      match stx with
      | `(attr| ogmr_zh_registry $k:ident) =>
        match ZhRegistryKind.parse? k.getId.toString with
        | some kind => return kind
        | none => throwError "unknown ogmr_zh_registry kind '{k.getId}'"
      | _ => throwError "expected syntax: @[ogmr_zh_registry <kind>]"
  }

inductive AnchorKind where
  | defAnchor
  | unitAnchor
  | exampleAnchor
  deriving DecidableEq, Repr, Inhabited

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

/-- All `@[ogmr_prop]` theorems across the entire environment. -/
def getAllProps (env : Environment) : List (Name × SpecPropEntry) :=
  let all : List (Name × SpecPropEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrPropExt.getParam? env declName with
      | some e => (declName, e) :: acc
      | none => acc
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

/-- All `@[ogmr_spec_item]` declarations across the entire environment. -/
def getAllSpecItems (env : Environment) : List (Name × SpecSlotEntry) :=
  let all : List (Name × SpecSlotEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrSpecItemExt.getParam? env declName with
      | some e => (declName, e) :: acc
      | none => acc
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

/-- All `@[ogmr_spec_list]` declarations across the entire environment. -/
def getAllSpecLists (env : Environment) : List (Name × SpecSlotEntry) :=
  let all : List (Name × SpecSlotEntry) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrSpecListExt.getParam? env declName with
      | some e => (declName, e) :: acc
      | none => acc
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

/-- All `@[ogmr_zh_registry]` declarations across the entire environment. -/
def getAllZhRegistries (env : Environment) : List (Name × ZhRegistryKind) :=
  let all : List (Name × ZhRegistryKind) :=
    env.constants.fold (init := []) fun acc declName _ =>
      match ogmrZhRegistryExt.getParam? env declName with
      | some k => (declName, k) :: acc
      | none => acc
  all.mergeSort (fun a b => a.1.toString < b.1.toString)

end OGMR.Spec.Attr
