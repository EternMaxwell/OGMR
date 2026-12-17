import OGMR.Spec.Attr
import OGMR.Runtime.Adapter
import OGMR.Runtime.Graph
import OGMR.Runtime.Engine.State
import OGMR.Interface.InterfaceSpec

/-!
  # OGMR.Bindings.AbiSpec — Authoritative C11 Surface API & Binary ABI Specification (v0.9)

  Single source of truth for `native/include/ogmr/ogmr.h` (spec baseline `0.9`, `MAJOR.MINOR` locked;
  `OGMR_VERSION_PATCH` is an independent native implementation patch counter):
  - 12 opaque pointer handles (including first-class arena-owned `OgmrChannel`) and 4 value IDs
  - 7 `*_FORCE32` 4-byte enumerations mechanically linked via kernel-checked total bijections to
    their exact Lean semantic types (`ApiStatus`, `Option ExitKind`, `StepMode`, `RunStatus`,
    `ChannelDirection`, `CloseReason`, `Option DiagnosticCode`)
  - 16 standard-layout structures with kernel-checked 64-bit `sizeof`, `alignof`, `offsetof`, and padding
  - 36 exported core C11 functions with complete parameter preconditions, behavioral contracts,
    `OgmrStatus` matrices, and explicit CompCert-style `BackingRef` (`.proven` / `.tcb`) witnesses
  - Scoped callback and sanitization firewall tables **mechanically projected** from Tier 2
    `OGMR.Interface.Spec` with kernel-checked lockstep theorems
  - Automated freestanding C11 `_Static_assert` ABI conformance test generator (`emitAbiVerifyC`).
-/

namespace OGMR.AbiSpec

open OGMR
open OGMR.Spec.Attr
open OGMR.Interface.Spec

abbrev versionMajor : Nat := specVersionMajor
abbrev versionMinor : Nat := specVersionMinor
abbrev versionString : String := specVersionString

inductive CTypeKind where
  | ptr
  | u32
  | u64
  | sizeT
  | f64
  | enum32
  | bytesView
  | stringView
  deriving DecidableEq, Repr

def CTypeKind.size64 : CTypeKind → Nat
  | .ptr        => 8
  | .u32        => 4
  | .u64        => 8
  | .sizeT      => 8
  | .f64        => 8
  | .enum32     => 4
  | .bytesView  => 16
  | .stringView => 16

def CTypeKind.align64 : CTypeKind → Nat
  | .ptr        => 8
  | .u32        => 4
  | .u64        => 8
  | .sizeT      => 8
  | .f64        => 8
  | .enum32     => 4
  | .bytesView  => 8
  | .stringView => 8

def alignUp (offset align : Nat) : Nat :=
  if align ≤ 1 then offset
  else ((offset + align - 1) / align) * align

structure CFieldSpec where
  name  : String
  cType : String
  kind  : CTypeKind
  doc   : String
  deriving DecidableEq, Repr

structure CStructSpec where
  name   : String
  fields : List CFieldSpec
  doc    : String
  deriving DecidableEq, Repr

def computeFieldOffsetsAux (offset : Nat) : List CFieldSpec → List (String × Nat) × Nat
  | [] => ([], offset)
  | f :: fs =>
    let aligned := alignUp offset f.kind.align64
    let (rest, endOff) := computeFieldOffsetsAux (aligned + f.kind.size64) fs
    ((f.name, aligned) :: rest, endOff)

def CStructSpec.alignOf (s : CStructSpec) : Nat :=
  s.fields.foldl (fun acc f => max acc f.kind.align64) 1

def CStructSpec.fieldOffsets (s : CStructSpec) : List (String × Nat) :=
  (computeFieldOffsetsAux 0 s.fields).1

def CStructSpec.sizeOf (s : CStructSpec) : Nat :=
  let rawEnd := (computeFieldOffsetsAux 0 s.fields).2
  alignUp rawEnd s.alignOf

def CStructSpec.payloadBytes (s : CStructSpec) : Nat :=
  s.fields.foldl (fun acc f => acc + f.kind.size64) 0

def CStructSpec.paddingBytes (s : CStructSpec) : Nat :=
  s.sizeOf - s.payloadBytes

structure CEnumItem where
  name  : String
  value : Nat
  doc   : String
  deriving DecidableEq, Repr

structure CEnumSpec where
  name  : String
  items : List CEnumItem
  doc   : String
  deriving DecidableEq, Repr

structure CParamSpec where
  cType : String
  name  : String
  deriving DecidableEq, Repr

inductive CFuncGroup where
  | context
  | lexicon
  | pattern
  | compositionGraph
  | scopedCallbacks
  | runtimeChannel
  deriving DecidableEq, Repr

def CFuncGroup.labelEn : CFuncGroup → String
  | .context          => "Context Management"
  | .lexicon          => "Lexicon Authoring & Lifecycle"
  | .pattern          => "Pattern Authoring & Direct Compilation"
  | .compositionGraph => "Modular Composition & Graph Lifecycle"
  | .scopedCallbacks  => "Scoped Callback Context Actions"
  | .runtimeChannel   => "Runtime Execution & First-Class Channel Control"

def allFuncGroups : List CFuncGroup :=
  [.context, .lexicon, .pattern, .compositionGraph, .scopedCallbacks, .runtimeChannel]

structure CFuncSpec where
  name          : String
  group         : CFuncGroup
  retType       : String
  params        : List CParamSpec
  doc           : String
  preconditions : List String
  statusMatrix  : List (String × String)
  backing       : List BackingRef
  deriving DecidableEq, Repr

structure CContractItem where
  key     : String
  doc     : String
  backing : List BackingRef
  deriving DecidableEq, Repr

structure CScopedMatrixRow where
  key        : String
  funcName   : String
  inCh       : String
  outConcept : String
  outNone    : String
  outOfScope : String
  backing    : List BackingRef
  deriving DecidableEq, Repr

structure CFirewallRow where
  key          : String
  source       : String
  invalidInput : String
  coreAction   : String
  diagCode     : OGMR.DiagnosticCode
  cDiagName    : String
  backing      : List BackingRef
  deriving DecidableEq, Repr

/-! ## 1. Opaque Pointer Handles (12) & Value IDs (4) -/

def opaqueHandles : List (String × String × String) := [
  ("OgmrContext",            "Engine & Immutable Assets", "Owns allocator configuration, numerical/activation guards, and Context-global Measure/Concept ID allocation."),
  ("OgmrLexicon",            "Engine & Immutable Assets", "Compiled immutable arbitrage-free lexicon with canonical 4-tuple all-pairs conversion routes; thread-safe for concurrent reads."),
  ("OgmrPattern",            "Engine & Immutable Assets", "Compiled immutable reusable subgraph G = (V, E) (zero automatic IN entries permitted); thread-safe for concurrent reads."),
  ("OgmrGraph",              "Engine & Immutable Assets", "Compiled immutable executable Core IR graph with at least one automatic IN entry; thread-safe for concurrent reads."),
  ("OgmrLexiconBuilder",     "Authoring Builders",        "Single-owner mutable lexicon builder supporting atomic multi-source diamond import; left intact across Build calls."),
  ("OgmrPatternBuilder",     "Authoring Builders",        "Single-owner mutable pattern builder compiling to either an OgmrPattern or directly to an OgmrGraph."),
  ("OgmrCompositionBuilder", "Authoring Builders",        "Single-owner mutable composition builder flattening multi-instance pattern wires into an OgmrGraph."),
  ("OgmrRun",                "Runtime & Channel",         "Single-owner mutable execution instance with zero-callback Create/Release and per-Run non-reentrancy."),
  ("OgmrChannel",            "Runtime & Channel",         "First-class arena-owned boundary channel handle (NULL = none; zero reference counting; valid until ogmrRunRelease)."),
  ("OgmrOpenContext",        "Scoped Callback Tokens",    "Stack-frame-scoped non-owning token valid strictly during an active openChannel callback."),
  ("OgmrStepContext",        "Scoped Callback Tokens",    "Stack-frame-scoped non-owning token valid strictly during an active stepChannel callback."),
  ("OgmrLocusSink",          "Scoped Callback Tokens",    "Stack-frame-scoped non-owning output sink valid strictly during an active mergeLoci callback.")
]

def valueIds : List (String × String × String) := [
  ("OgmrMeasureId",  "uint32_t", "Context-global monotonic measure identifier (0 = OGMR_MEASURE_ID_NONE)."),
  ("OgmrConceptId",  "uint32_t", "Context-global monotonic concept identifier (0 = OGMR_CONCEPT_ID_NONE)."),
  ("OgmrNodeId",     "uint32_t", "1-based local node identifier within an OgmrPattern (0 = OGMR_NODE_ID_NONE)."),
  ("OgmrInstanceId", "uint32_t", "1-based local instance identifier within an OgmrComposition (0 = OGMR_INSTANCE_ID_NONE).")
]

/-! ## 2. General ABI Contracts & Mechanically Projected Tier-2 → Tier-3 Tables -/

def tcbAbi3A : BackingRef :=
  .tcb .gate3aC11Abi "C11 macro, enum and layout assertions plus typed export and callback signature checks"

def tcbHostGuard : BackingRef :=
  .tcb .gate4Conformance "Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling"

def tcbUtf8View : BackingRef :=
  .tcb .gate4Conformance "UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check"

def tcbReleaseSafe : BackingRef :=
  .tcb .gate4Conformance "NULL-safe release no-ops and order-independent internal refcounting"

def tcbScopePtr : BackingRef :=
  .tcb .gate4Conformance "Stack-frame C pointer lifetime enforcement for scoped callback contexts"

def tcbChannelArena : BackingRef :=
  .tcb .gate4Conformance "Raw OgmrChannel arena memory validity until ogmrRunRelease and O(1) owning-Run pointer lookup"

def tcbCallbackStack : BackingRef :=
  .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit"

def generalAbiContracts : List CContractItem := [
  { key := "outputClearing",
    doc := "Every function accepting a non-NULL output handle or ID pointer (`out*`) unconditionally clears it to `NULL` or `0` (`OGMR_*_ID_NONE`) on entry before validating any other arguments.",
    backing := [.tcb .gate4Conformance "Output-pointer clearing to NULL / 0 on function entry"] },
  { key := "nullSafeRelease",
    doc := "All eight `ogmr*Release` functions accept `NULL` as a safe no-op. Compiled immutable assets (`OgmrLexicon`, `OgmrPattern`, `OgmrGraph`) are retained internally by dependent objects and may be released in any order.",
    backing := [tcbReleaseSafe] },
  { key := "locusAlignment",
    doc := "Every non-empty `OgmrBytesView.data` passed by Core to an Adapter callback is aligned to at least `max(16, alignof(max_align_t))` bytes (16 bytes on 64-bit platforms; `data == NULL` when `size == 0`), allowing direct safe casts to standard-layout structs.",
    backing := [.tcb .gate4Conformance "Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices"] },
  { key := "countBeforePtr",
    doc := "All array spans follow the count-before-pointer convention (`count`, `ptr`), requiring `count == 0 || ptr != NULL`.",
    backing := [.tcb .gate4Conformance "Count-before-pointer span validation (count == 0 || ptr != NULL)"] },
  { key := "concurrency",
    doc := "Compiled immutable assets (`OgmrLexicon`, `OgmrPattern`, `OgmrGraph`) may be shared concurrently across threads without locks. Mutable builders, `OgmrContext` ID allocation, and each `OgmrRun` require external synchronization if shared across threads.",
    backing := [.tcb .gate4Conformance "Host memory allocator & thread-safe immutable handle sharing"] }
]

def allocatorContract : List CContractItem := [
  { key := "allThreeRequired",
    doc := "When `OgmrContextDesc.allocator` is non-NULL, all three callbacks (`allocate`, `reallocate`, `deallocate`) MUST be non-NULL; otherwise `ogmrContextCreate` returns `OGMR_STATUS_INVALID_ARGUMENT`.",
    backing := [.tcb .gate4Conformance "Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime"] },
  { key := "powerOfTwoAlign",
    doc := "Core guarantees `alignment` is always a non-zero power of 2; `size` is NOT guaranteed to be a multiple of `alignment`.",
    backing := [.tcb .gate4Conformance "Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime"] },
  { key := "nonZeroAndFailure",
    doc := "`allocate` and `reallocate` are never called with `size == 0` or `newSize == 0`. `reallocate` receives a non-NULL `ptr` with its original `(oldSize, alignment)` and MUST leave `ptr` untouched if it returns `NULL`. `deallocate` is never called with `NULL`.",
    backing := [.tcb .gate4Conformance "Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime"] },
  { key := "userdataLifetime",
    doc := "`allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Pattern, Graph, Builder, and Run derived from it.",
    backing := [.tcb .gate4Conformance "Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime"] }
]

/-- Mechanical bijection mapping Tier-2 abstract scoped action keys to C11 export names. -/
def scopedActionToCFunc : String → String
  | "openSetLocus" => "ogmrOpenContextSetLocus"
  | "openClose"    => "ogmrOpenContextClose"
  | "stepSetLocus" => "ogmrStepContextSetLocus"
  | "stepAddMatch" => "ogmrStepContextAddMatch"
  | "stepClose"    => "ogmrStepContextClose"
  | "locusWrite"   => "ogmrLocusSinkWrite"
  | other          => other

/-- Mechanically projected C11 scoped callback validity matrix derived directly from Tier 2
    `OGMR.Interface.Spec.abstractScopedMatrix` (preserving exact keys, cells, and `BackingRef`s). -/
def scopedContextMatrix : List CScopedMatrixRow :=
  OGMR.Interface.Spec.abstractScopedMatrix.map fun r =>
    { key        := r.key
    , funcName   := scopedActionToCFunc r.key
    , inCh       := r.inCh
    , outConcept := r.outConcept
    , outNone    := r.outNone
    , outOfScope := r.outOfScope
    , backing    := r.backing }

def diagCodeToC : Option DiagnosticCode → String × Nat
  | none                     => ("OGMR_DIAGNOSTIC_CODE_NONE", 0)
  | some .bandwidthClamped   => ("OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED", 1)
  | some .suppliedClamped    => ("OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED", 2)
  | some .consumedClamped    => ("OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED", 3)
  | some .matchGainClamped   => ("OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED", 4)
  | some .activationLimitHit => ("OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", 5)

/-- Mechanically projected C11 IEEE-754 sanitization & diagnostic firewall table derived directly
    from Tier 2 `OGMR.Interface.Spec.abstractSanitizationFirewall` + `diagCodeToC`. -/
def clampingFirewallTable : List CFirewallRow :=
  OGMR.Interface.Spec.abstractSanitizationFirewall.map fun r =>
    { key          := r.key
    , source       := r.source
    , invalidInput := r.invalidInput
    , coreAction   := r.coreAction
    , diagCode     := r.diagCode
    , cDiagName    := (diagCodeToC (some r.diagCode)).1
    , backing      := r.backing }

/-! ## 3. Authoritative Enumerations (All 7 `*_FORCE32` 4-Byte Enums) -/

def allEnums : List CEnumSpec := [
  { name := "OgmrStatus"
  , doc := "Uniform C11 status codes across authoring, scoped callback, and runtime APIs."
  , items := [
      { name := "OGMR_STATUS_OK",                value := 0,          doc := "Operation succeeded." },
      { name := "OGMR_STATUS_INVALID_ARGUMENT",  value := 1,          doc := "NULL pointer, empty name, NaN/invalid float, invalid range or arity, B <= 0, negative/non-finite dTau, cross-Context asset, or 0 sentinel ID." },
      { name := "OGMR_STATUS_INVALID_STATE",     value := 2,          doc := "Expired callback context, non-ACTIVE Run, closed channel, or disallowed operation on IN / terminal OUT(NONE) channel." },
      { name := "OGMR_STATUS_VALIDATION_FAILED", value := 3,          doc := "Lexicon arbitrage cycle, sub-Markov weight sum > 1, unreachable measure conversion, non-contractive infinite-bandwidth cycle, or zero auto-IN entries." },
      { name := "OGMR_STATUS_ALREADY_EXISTS",    value := 4,          doc := "Duplicate measure/concept name within a Lexicon namespace or conflicting Import distinct-ID name collision." },
      { name := "OGMR_STATUS_REENTRANT_CALL",    value := 5,          doc := "Runtime call targeting a Run executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder." },
      { name := "OGMR_STATUS_NOT_FOUND",         value := 6,          doc := "Unknown non-zero measure/concept/node/instance ID." },
      { name := "OGMR_STATUS_OUT_OF_MEMORY",     value := 7,          doc := "Memory allocation failed (allocator returned NULL)." },
      { name := "OGMR_STATUS_FORCE32",           value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] },
  { name := "OgmrExitKind"
  , doc := "Outgoing edge exit discipline on internal channels and composition wires."
  , items := [
      { name := "OGMR_EXIT_KIND_NONE",    value := 0,          doc := "Outgoing edge from an internal node without a concept (conceptId == 0)." },
      { name := "OGMR_EXIT_KIND_FLOW",    value := 1,          doc := "Static pre-split FLOW edge from a world-action node (conceptId != 0)." },
      { name := "OGMR_EXIT_KIND_MATCH",   value := 2,          doc := "Objective contact/target coupling MATCH edge from a world-action node." },
      { name := "OGMR_EXIT_KIND_REST",    value := 3,          doc := "Residual complement REST edge from a world-action node." },
      { name := "OGMR_EXIT_KIND_FORCE32", value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] },
  { name := "OgmrStepMode"
  , doc := "Intra-step LIF threshold-crossing timing mode."
  , items := [
      { name := "OGMR_STEP_MODE_FIXED",         value := 0,          doc := "Single-step Refill-Then-Slice execution. The qualified semigroup law requires constant inflow, a stationary consumption fraction and a semigroup world action." },
      { name := "OGMR_STEP_MODE_EXACT_SUBSTEP", value := 1,          doc := "Intra-step LIF threshold crossing splits at tau0 (exact linear root for gamma <= 0; when dTau > 0, amt > 0, gamma > 0, and evalAt(0) < theta <= evalAt(dTau), native runtimes solve the analytical exponential crossing and refine to binary64 precision, whereas the Lean 4 rational reference evaluator computes a 32-step endpoint bracket of width dTau / 2^32 on the configured DecayModel) and propagates remDt = dTau - tau0 downstream (at most 1 ordinary Stage-2 delivery per finite-bandwidth channel per step, in addition to any Stage-0 Wake)." },
      { name := "OGMR_STEP_MODE_FORCE32",       value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] },
  { name := "OgmrRunState"
  , doc := "Lifecycle state of an OgmrRun (0 = FINISHED for zero-initialized safety)."
  , items := [
      { name := "OGMR_RUN_STATE_FINISHED",  value := 0,          doc := "Naturally drained terminal state (also returned for NULL handle)." },
      { name := "OGMR_RUN_STATE_ACTIVE",    value := 1,          doc := "Live run accepting ogmrRunStep, ogmrRunCancel, and ogmrChannelWake." },
      { name := "OGMR_RUN_STATE_CANCELLED", value := 2,          doc := "Explicitly cancelled via ogmrRunCancel." },
      { name := "OGMR_RUN_STATE_FORCE32",   value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] },
  { name := "OgmrChannelDirection"
  , doc := "Boundary channel direction relative to the Core flow graph."
  , items := [
      { name := "OGMR_CHANNEL_DIRECTION_IN",      value := 0,          doc := "Auto-opened concept-less World -> Graph supply channel." },
      { name := "OGMR_CHANNEL_DIRECTION_OUT",     value := 1,          doc := "Graph -> World action channel (conceptId != 0) or terminal dissipation sink (conceptId == 0)." },
      { name := "OGMR_CHANNEL_DIRECTION_FORCE32", value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] },
  { name := "OgmrCloseReason"
  , doc := "Cause reported in closeChannel for every boundary channel teardown."
  , items := [
      { name := "OGMR_CLOSE_REASON_DEPLETED",  value := 0,          doc := "Natural measure depletion or quiescent Run drain." },
      { name := "OGMR_CLOSE_REASON_BY_WORLD",  value := 1,          doc := "Closed by Adapter (Open/StepContextClose) or IN openChannel returning B_eff == 0." },
      { name := "OGMR_CLOSE_REASON_CANCELLED", value := 2,          doc := "Host invoked ogmrRunCancel." },
      { name := "OGMR_CLOSE_REASON_FORCE32",   value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] },
  { name := "OgmrDiagnosticCode"
  , doc := "Runtime clamping and activation-budget diagnostic codes."
  , items := [
      { name := "OGMR_DIAGNOSTIC_CODE_NONE",                 value := 0,          doc := "Sentinel / no diagnostic." },
      { name := "OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED",    value := 1,          doc := "openChannel returned NaN or < 0.0; clamped to 0.0." },
      { name := "OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED",     value := 2,          doc := "IN stepChannel returned NaN, +-INFINITY, < 0.0, or > budget; clamped." },
      { name := "OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED",     value := 3,          doc := "OUT(concept) stepChannel returned NaN, +-INFINITY, < 0.0, or > budget; clamped." },
      { name := "OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED",   value := 4,          doc := "Sum of step AddMatch gains exceeded 1.0; normalized proportionally." },
      { name := "OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", value := 5,          doc := "Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work preserved for next step." },
      { name := "OGMR_DIAGNOSTIC_CODE_FORCE32",              value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }
]

/-! ## 4. Authoritative Standard-Layout Structs (All 16) -/

def structBytesView : CStructSpec :=
  { name := "OgmrBytesView", doc := "Non-owning opaque byte slice representing a world Locus x (16-byte aligned when non-empty from Core)."
  , fields := [
      { name := "data", cType := "const void*", kind := .ptr,   doc := "Pointer to bytes (NULL permitted iff size == 0)." },
      { name := "size", cType := "size_t",      kind := .sizeT, doc := "Byte length." }
    ] }

def structStringView : CStructSpec :=
  { name := "OgmrStringView", doc := "Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings)."
  , fields := [
      { name := "data",   cType := "const char*", kind := .ptr,   doc := "UTF-8 byte pointer (NULL permitted iff length == 0)." },
      { name := "length", cType := "size_t",      kind := .sizeT, doc := "UTF-8 byte count (not codepoints) or OGMR_STRLEN." }
    ] }

def structRange : CStructSpec :=
  { name := "OgmrRange", doc := "Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints."
  , fields := [
      { name := "min", cType := "double", kind := .f64, doc := "Lower bound (not NaN, not +INFINITY, min <= max)." },
      { name := "max", cType := "double", kind := .f64, doc := "Upper bound (not NaN, not -INFINITY, min <= max)." }
    ] }

def structAllocator : CStructSpec :=
  { name := "OgmrAllocator", doc := "Optional custom aligned memory allocator (copied by value into OgmrContext)."
  , fields := [
      { name := "userdata",   cType := "void*",            kind := .ptr, doc := "Opaque allocator context (must outlive OgmrContext and all derived objects)." },
      { name := "allocate",   cType := "OgmrAllocateFn",   kind := .ptr, doc := "Required aligned allocation callback." },
      { name := "reallocate", cType := "OgmrReallocateFn", kind := .ptr, doc := "Required aligned reallocation callback." },
      { name := "deallocate", cType := "OgmrDeallocateFn", kind := .ptr, doc := "Required aligned deallocation callback." }
    ] }

def structContextDesc : CStructSpec :=
  { name := "OgmrContextDesc", doc := "Engine-level numerical and DoS safety configuration (zero-init uses safe defaults)."
  , fields := [
      { name := "allocator",             cType := "const OgmrAllocator*", kind := .ptr, doc := "Custom allocator or NULL for standard system heap." },
      { name := "maxActivationsPerStep", cType := "uint32_t",             kind := .u32, doc := "Synchronous cascade/LIF activation cap per step (0 = default 65536)." },
      { name := "quantumEpsilon",        cType := "double",               kind := .f64, doc := "Dimensionless relative dust ratio (<0/NaN/Inf invalid; 0.0 = default 1e-9)." }
    ] }

def structConceptDesc : CStructSpec :=
  { name := "OgmrConceptDesc", doc := "Lexicon concept descriptor (32 bytes, zero padding)."
  , fields := [
      { name := "name",            cType := "OgmrStringView",   kind := .stringView, doc := "Required non-empty UTF-8 concept name unique within the Concept namespace." },
      { name := "measureId",       cType := "OgmrMeasureId",    kind := .u32,        doc := "Optional bound measure (0 = unbound dimensionless operator; else must exist in builder)." },
      { name := "paramRangeCount", cType := "uint32_t",         kind := .u32,        doc := "Concept parameter arity." },
      { name := "paramRanges",     cType := "const OgmrRange*", kind := .ptr,        doc := "Parameter clamp ranges (count-before-pointer; NULL allowed iff paramRangeCount == 0)." }
    ] }

def structNodeDesc : CStructSpec :=
  { name := "OgmrNodeDesc", doc := "Surface graph node descriptor (40 bytes)."
  , fields := [
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32, doc := "0 = inherit from bound concept (required non-zero if conceptId == 0 or concept is unbound)." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32, doc := "0 = internal/auto-IN node; non-zero = auto world-OUT action node." },
      { name := "threshold",  cType := "double",        kind := .f64, doc := "Finite LIF threshold Theta >= 0.0." },
      { name := "leak",       cType := "double",        kind := .f64, doc := "Finite LIF leak rate gamma >= 0.0 (permitted > 0 when Theta == 0; ignored on lowering)." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32, doc := "Must equal 0 if conceptId == 0, else concept.paramRangeCount." },
      { name := "params",     cType := "const double*", kind := .ptr, doc := "Finite parameter values clamped to concept.paramRanges during compilation." }
    ] }

def structChannelDesc : CStructSpec :=
  { name := "OgmrChannelDesc", doc := "Pure internal directed measure queue descriptor (32 bytes)."
  , fields := [
      { name := "fromNodeId", cType := "OgmrNodeId",   kind := .u32,    doc := "1-based source node ID (must != 0)." },
      { name := "toNodeId",   cType := "OgmrNodeId",   kind := .u32,    doc := "1-based target node ID (must != 0)." },
      { name := "exitKind",   cType := "OgmrExitKind", kind := .enum32, doc := "NONE for internal source; FLOW, MATCH, or REST for concept source." },
      { name := "weight",     cType := "double",       kind := .f64,    doc := "Finite sub-Markovian weight in [0.0, 1.0]." },
      { name := "bandwidth",  cType := "double",       kind := .f64,    doc := "Strictly positive channel capacity in (0.0, +INFINITY]." }
    ] }

def structWireDesc : CStructSpec :=
  { name := "OgmrWireDesc", doc := "Direct inter-pattern wire descriptor in a Composition (40 bytes)."
  , fields := [
      { name := "fromInstanceId", cType := "OgmrInstanceId", kind := .u32,    doc := "1-based source instance ID." },
      { name := "fromNodeId",     cType := "OgmrNodeId",     kind := .u32,    doc := "1-based source node ID within source Pattern." },
      { name := "exitKind",       cType := "OgmrExitKind",   kind := .enum32, doc := "Validated against source node conceptId." },
      { name := "toInstanceId",   cType := "OgmrInstanceId", kind := .u32,    doc := "1-based target instance ID." },
      { name := "toNodeId",       cType := "OgmrNodeId",     kind := .u32,    doc := "1-based target node ID within target Pattern." },
      { name := "weight",         cType := "double",         kind := .f64,    doc := "Finite sub-Markovian weight in [0.0, 1.0]." },
      { name := "bandwidth",      cType := "double",         kind := .f64,    doc := "Strictly positive wire capacity in (0.0, +INFINITY]." }
    ] }

def structRunDesc : CStructSpec :=
  { name := "OgmrRunDesc", doc := "Optional per-Run configuration copied by value on ogmrRunCreate (32 bytes)."
  , fields := [
      { name := "initialLocus", cType := "OgmrBytesView", kind := .bytesView, doc := "Initial locus copied by Core and passed to canonical automatic IN opens." },
      { name := "sourceTag",    cType := "uint64_t",      kind := .u64,       doc := "Opaque host owner/caster tag (0 is valid and uninterpreted by Core)." },
      { name := "stepMode",     cType := "OgmrStepMode",  kind := .enum32,    doc := "FIXED (0) or EXACT_SUBSTEP (1)." }
    ] }

def structChannelOpen : CStructSpec :=
  { name := "OgmrChannelOpen", doc := "Pure channel creation payload (64 bytes single cache line, zero padding, zero graph origin IDs)."
  , fields := [
      { name := "channel",           cType := "OgmrChannel",          kind := .ptr,       doc := "First-class arena-owned channel handle." },
      { name := "direction",         cType := "OgmrChannelDirection", kind := .enum32,    doc := "IN or OUT." },
      { name := "measureId",         cType := "OgmrMeasureId",        kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",         cType := "OgmrConceptId",        kind := .u32,       doc := "0 = automatic IN or terminal OUT(NONE) sink." },
      { name := "paramCount",        cType := "uint32_t",             kind := .u32,       doc := "Clamped parameter count (0 for IN and OUT(NONE))." },
      { name := "params",            cType := "const double*",        kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "topologyBandwidth", cType := "double",               kind := .f64,       doc := "Core-derived transitive unit-consistent bottleneck in [0.0, +INFINITY] (strictly positive in (0.0, +INFINITY] on all IN entries and reachable OUT nodes; exact 0.0 on dead unfed cyclic router SCCs; non-zero finite bounds outside binary64 range clamp to [DBL_TRUE_MIN, DBL_MAX]; +INFINITY is reserved strictly for unbounded topological capacity)." },
      { name := "locus",             cType := "OgmrBytesView",        kind := .bytesView, doc := "16-byte aligned initial context locus." },
      { name := "sourceTag",         cType := "uint64_t",             kind := .u64,       doc := "Run sourceTag." }
    ] }

def structChannelStep : CStructSpec :=
  { name := "OgmrChannelStep", doc := "Unified measure transfer payload for all effective bandwidths in [0, +INFINITY] (72 bytes, zero padding)."
  , fields := [
      { name := "channel",    cType := "OgmrChannel",          kind := .ptr,       doc := "First-class arena-owned channel handle." },
      { name := "direction",  cType := "OgmrChannelDirection", kind := .enum32,    doc := "IN or OUT." },
      { name := "measureId",  cType := "OgmrMeasureId",        kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId",        kind := .u32,       doc := "0 = IN or terminal OUT(NONE) sink." },
      { name := "paramCount", cType := "uint32_t",             kind := .u32,       doc := "Clamped parameter count." },
      { name := "params",     cType := "const double*",        kind := .ptr,       doc := "Immutable clamped parameter array." },
      { name := "dTau",       cType := "double",               kind := .f64,       doc := "Exact active duration (0.0 on Stage-0 wake; sub-step on EXACT_SUBSTEP or early depletion)." },
      { name := "budget",     cType := "double",               kind := .f64,       doc := "Finite IN and OUT(concept) budgets are downward-safe finite binary64 transfer caps (<= exact real capacity, clamped at DBL_MAX). Unlimited IN uses +INFINITY and Stage-0 wake uses 0.0. On OUT(NONE) sinks, excesses above DBL_MAX carry over across ticks in exact DBL_MAX chunks (<= 1 step/tick per sink), and the final <= DBL_MAX remainder projects via IEEE-754 RNE double (delivering budget = 0.0 rather than suppressing the callback when 0 < remainder < 0.5 * DBL_TRUE_MIN)." },
      { name := "locus",      cType := "OgmrBytesView",        kind := .bytesView, doc := "16-byte aligned live context locus." },
      { name := "sourceTag",  cType := "uint64_t",             kind := .u64,       doc := "Run sourceTag." }
    ] }

def structChannelClose : CStructSpec :=
  { name := "OgmrChannelClose", doc := "Guaranteed channel teardown payload (64 bytes single cache line)."
  , fields := [
      { name := "channel",    cType := "OgmrChannel",          kind := .ptr,       doc := "First-class channel handle (remains arena-valid until ogmrRunRelease)." },
      { name := "direction",  cType := "OgmrChannelDirection", kind := .enum32,    doc := "IN or OUT." },
      { name := "measureId",  cType := "OgmrMeasureId",        kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId",        kind := .u32,       doc := "0 = IN or terminal OUT(NONE) sink." },
      { name := "reason",     cType := "OgmrCloseReason",      kind := .enum32,    doc := "DEPLETED, BY_WORLD, or CANCELLED." },
      { name := "paramCount", cType := "uint32_t",             kind := .u32,       doc := "Clamped parameter count." },
      { name := "params",     cType := "const double*",        kind := .ptr,       doc := "Immutable clamped parameter array." },
      { name := "locus",      cType := "OgmrBytesView",        kind := .bytesView, doc := "16-byte aligned final context locus." },
      { name := "sourceTag",  cType := "uint64_t",             kind := .u64,       doc := "Run sourceTag." }
    ] }

def structLocusMergeEntry : CStructSpec :=
  { name := "OgmrLocusMergeEntry", doc := "Weighted locus entry passed to N-ary mergeLoci (24 bytes, zero padding)."
  , fields := [
      { name := "locus",  cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned incoming branch locus." },
      { name := "weight", cType := "double",        kind := .f64,       doc := "Unnormalized positive scalar measure weight (need not sum to 1)." }
    ] }

def structDiagnostic : CStructSpec :=
  { name := "OgmrDiagnostic", doc := "Runtime clamping and activation-budget diagnostic payload (32 bytes)."
  , fields := [
      { name := "code",     cType := "OgmrDiagnosticCode", kind := .enum32, doc := "Diagnostic code (1..5)." },
      { name := "channel",  cType := "OgmrChannel",        kind := .ptr,    doc := "Triggering channel handle (NULL for ACTIVATION_LIMIT_HIT)." },
      { name := "reported", cType := "double",             kind := .f64,    doc := "Raw Adapter return value, gain sum, or activation cap." },
      { name := "clamped",  cType := "double",             kind := .f64,    doc := "Sanitized value applied by Core." }
    ] }

def structAdapter : CStructSpec :=
  { name := "OgmrAdapter", doc := "Pure-callback Adapter VTable copied by value on ogmrRunCreate (48 bytes, zero padding)."
  , fields := [
      { name := "userdata",     cType := "void*",              kind := .ptr, doc := "Opaque host world pointer (never touched by ogmrRunCreate or ogmrRunRelease)." },
      { name := "openChannel",  cType := "OgmrOpenChannelFn",  kind := .ptr, doc := "Required: returns authoritative effective bandwidth B_eff in [0.0, +INFINITY]." },
      { name := "stepChannel",  cType := "OgmrStepChannelFn",  kind := .ptr, doc := "Required: returns finite supplied/consumed amount in [0.0, budget]." },
      { name := "closeChannel", cType := "OgmrCloseChannelFn", kind := .ptr, doc := "Required: guaranteed channel teardown (revert reversible world modulations here)." },
      { name := "mergeLoci",    cType := "OgmrMergeLociFn",    kind := .ptr, doc := "Optional: N-ary weighted barycenter (NULL = select max-weight locus)." },
      { name := "onDiagnostic", cType := "OgmrDiagnosticFn",   kind := .ptr, doc := "Optional: receives runtime clamping and activation-limit diagnostics." }
    ] }

def allStructs : List CStructSpec := [
  structBytesView, structStringView, structRange, structAllocator,
  structContextDesc, structConceptDesc, structNodeDesc, structChannelDesc,
  structWireDesc, structRunDesc, structChannelOpen, structChannelStep,
  structChannelClose, structLocusMergeEntry, structDiagnostic, structAdapter
]

/-! ## 5. Complete 36-Function Core Export Table with Preconditions & Status Matrices -/

def allFunctions : List CFuncSpec := [
  -- Context (2)
  { name := "ogmrContextCreate", group := .context, retType := "OgmrStatus",
    params := [{ cType := "const OgmrContextDesc*", name := "desc" }, { cType := "OgmrContext*", name := "outContext" }],
    doc := "Creates a new `OgmrContext` owning allocator configuration, numerical/DoS safety guards, and global Measure/Concept ID allocation.",
    preconditions := ["`outContext` MUST be non-NULL (cleared to `NULL` on entry).", "`desc` may be `NULL` (uses default system heap, `maxActivationsPerStep = 65536`, `quantumEpsilon = 1e-9`).", "If `desc->allocator` is non-NULL, all three allocator callbacks MUST be non-NULL.", "`desc->quantumEpsilon` MUST be finite and `>= 0.0` (`0.0` selects default `1e-9`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Context created and written to `*outContext`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`outContext == NULL`, incomplete custom allocator, or negative/NaN/infinite `quantumEpsilon`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocator failed to allocate the context.")
    ],
    backing := [tcbAbi3A, tcbHostGuard, .tcb .gate4Conformance "Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime"] },
  { name := "ogmrContextRelease", group := .context, retType := "void",
    params := [{ cType := "OgmrContext", name := "context" }],
    doc := "Releases an `OgmrContext` handle. Passing `NULL` is a safe no-op; dependent objects internally retain what they need.",
    preconditions := ["`context` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },

  -- Lexicon (8)
  { name := "ogmrLexiconBuilderCreate", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrContext", name := "context" }, { cType := "OgmrLexiconBuilder*", name := "outBuilder" }],
    doc := "Creates a mutable `OgmrLexiconBuilder` associated with `context`.",
    preconditions := ["`context` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] },
  { name := "ogmrLexiconBuilderImport", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrLexicon", name := "sourceLexicon" }],
    doc := "Atomically imports all measures, concepts, and conversion edges from `sourceLexicon` into `builder`, preserving Context-unique IDs. Diamond re-imports of the same ID are idempotent; distinct IDs colliding on the same name within a namespace fail atomically without modifying `builder`.",
    preconditions := ["`builder` and `sourceLexicon` MUST be non-NULL and belong to the same `OgmrContext`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "All symbols and conversions merged."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, `sourceLexicon == NULL`, or cross-Context mismatch."),
      ("OGMR_STATUS_ALREADY_EXISTS", "Distinct IDs share the same name within the Measure or Concept namespace (`builder` unmodified)."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (`builder` unmodified).")
    ],
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.lexiconBuilderImport_collision_iff, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrLexiconBuilderAddMeasure", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrStringView", name := "name" }, { cType := "OgmrMeasureId*", name := "outMeasureId" }],
    doc := "Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`.",
    preconditions := ["`builder` and `outMeasureId` MUST be non-NULL (`*outMeasureId` cleared to `0` on entry).", "`name` MUST be non-empty (`data != NULL`, resolved length `> 0`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Measure registered and ID written to `*outMeasureId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL handle/output or empty/invalid `name`."),
      ("OGMR_STATUS_ALREADY_EXISTS", "A measure with exact UTF-8 `name` already exists in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed or Context measure ID space (`UINT32_MAX`) exhausted.")
    ],
    backing := [.proven `OGMR.validateLexicon_sound, .proven `OGMR.lexiconBuilder_import_and_build_sound, tcbAbi3A, tcbUtf8View, tcbHostGuard] },
  { name := "ogmrLexiconBuilderAddConversion", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrMeasureId", name := "fromMeasureId" }, { cType := "OgmrMeasureId", name := "toMeasureId" }, { cType := "double", name := "rate" }, { cType := "double", name := "loss" }],
    doc := "Adds a directed conversion edge `(fromMeasureId -> toMeasureId)` with conversion rate `rate` and fractional waste `loss`. Parallel edges between the same measure pair are permitted; compilation selects the canonical optimal route.",
    preconditions := ["`builder != NULL`, `fromMeasureId != 0`, `toMeasureId != 0`.", "`rate` finite and `> 0.0`; `loss` finite and `0.0 <= loss < 1.0`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Conversion edge added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, sentinel `0` ID, or out-of-domain `rate` / `loss`."),
      ("OGMR_STATUS_NOT_FOUND", "`fromMeasureId` or `toMeasureId` is not registered in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validConvEdgeParams_iff, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrLexiconBuilderAddConcept", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "const OgmrConceptDesc*", name := "desc" }, { cType := "OgmrConceptId*", name := "outConceptId" }],
    doc := "Registers a new concept with a non-empty unique UTF-8 name in the Concept namespace, optional bound measure (`0` = unbound dimensionless operator), and validated parameter ranges (unbounded `-INFINITY`/`+INFINITY` endpoints allowed).",
    preconditions := ["`builder`, `desc`, and `outConceptId` MUST be non-NULL (`*outConceptId` cleared to `0` on entry).", "`desc->name` MUST be non-empty; `desc->paramRangeCount == 0 || desc->paramRanges != NULL`.", "Each `OgmrRange` MUST satisfy `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Concept registered and ID written to `*outConceptId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, empty or malformed UTF-8 `name`, NULL `paramRanges` with non-zero count, or invalid `OgmrRange`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `desc->measureId` is not registered in `builder`."),
      ("OGMR_STATUS_ALREADY_EXISTS", "A concept with exact UTF-8 `desc->name` already exists in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed or Context concept ID space (`UINT32_MAX`) exhausted.")
    ],
    backing := [.proven `OGMR.validateLexicon_sound, .proven `OGMR.ParamRange.clamp_contains, tcbAbi3A, tcbUtf8View, tcbHostGuard] },
  { name := "ogmrLexiconBuilderBuild", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrLexicon*", name := "outLexicon" }],
    doc := "Runs global Bellman-Ford no-arbitrage validation (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical 4-tuple all-pairs conversion routes into an immutable `OgmrLexicon`. Leaves `builder` intact for further edits.",
    preconditions := ["`builder` and `outLexicon` MUST be non-NULL (`*outLexicon` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable `OgmrLexicon` built and written to `*outLexicon`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outLexicon == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "An arbitrage cycle (`prod(rate / (1 - loss)) > 1`) exists in the conversion graph."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.theorem2_no_arbitrage_iff, .proven `OGMR.compileApsp_canonical_optimal_and_invariant, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrLexiconBuilderRelease", group := .lexicon, retType := "void",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }],
    doc := "Releases a mutable `OgmrLexiconBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },
  { name := "ogmrLexiconRelease", group := .lexicon, retType := "void",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }],
    doc := "Releases an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Patterns, Graphs, and Builders).",
    preconditions := ["`lexicon` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },

  -- Pattern (7)
  { name := "ogmrPatternBuilderCreate", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrPatternBuilder*", name := "outBuilder" }],
    doc := "Creates a pure `G = (V, E)` `OgmrPatternBuilder` bound to compiled `lexicon`.",
    preconditions := ["`lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Pattern builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] },
  { name := "ogmrPatternBuilderAddNode", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "const OgmrNodeDesc*", name := "desc" }, { cType := "OgmrNodeId*", name := "outNodeId" }],
    doc := "Adds a surface node to `builder`, enforcing strict measure agreement with any bound concept and exact parameter arity, and writes its 1-based local `OgmrNodeId`.",
    preconditions := ["`builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).", "`threshold` and `leak` MUST be finite and `>= 0.0`.", "If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramRangeCount`, and all `params[i]` MUST be finite (negative values are permitted and clamped to the declared `OgmrRange`). If `concept` is measure-bound, `measureId` MUST be `0` (inherit) or equal `concept.measureId`; if `concept` is unbound, `measureId` MUST be a non-zero registered measure ID."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node added and 1-based ID written to `*outNodeId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, missing measure on internal or unbound-concept node, bound-measure mismatch, wrong `paramCount`, negative/non-finite `threshold` or `leak`, or non-finite concept `params[i]`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validatePattern_node_contracts_sound, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrPatternBuilderAddChannel", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "const OgmrChannelDesc*", name := "desc" }],
    doc := "Adds a directed internal measure queue `(fromNodeId -> toNodeId)` with strictly positive bandwidth `B in (0, +INFINITY]` and finite sub-Markovian weight in `[0, 1]`.",
    preconditions := ["`builder` and `desc` MUST be non-NULL; `fromNodeId != 0` and `toNodeId != 0`.", "`exitKind == OGMR_EXIT_KIND_NONE` iff source node has `conceptId == 0`; otherwise `FLOW`, `MATCH`, or `REST`.", "`weight` finite in `[0.0, 1.0]`; `bandwidth > 0.0` (finite or `+INFINITY`, not `NaN`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Internal channel added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, sentinel `0` node ID, mismatched `exitKind`, invalid `weight`, or `bandwidth <= 0` / `NaN`."),
      ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` or `toNodeId` does not exist in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validatePattern_rejects_nonpos_bandwidth, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrPatternBuilderBuild", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "OgmrPattern*", name := "outPattern" }],
    doc := "Validates and compiles a reusable immutable `OgmrPattern` (zero automatic `IN` entries permitted for composable sub-modules). Leaves `builder` intact.",
    preconditions := ["`builder` and `outPattern` MUST be non-NULL (`*outPattern` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable `OgmrPattern` compiled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outPattern == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "Empty pattern, outgoing weight sum `> 1.0`, unreachable measure conversion, or non-contractive infinite-bandwidth cycle."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.authoring_builder_and_composition_sound, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrPatternBuilderBuildGraph", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "OgmrGraph*", name := "outGraph" }],
    doc := "Compiles a standalone pattern directly into an executable Core IR `OgmrGraph`: deduces canonical automatic `IN` entries (requiring `>= 1`) and automatic `OUT` nodes, validates weight sums, APSP reachability, and contractive zero-latency cycles, and derives transitive `topologyBandwidth`.",
    preconditions := ["`builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Executable `OgmrGraph` compiled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outGraph == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "Zero automatic `IN` entries, outgoing weight sum `> 1.0`, unreachable conversion, or non-contractive infinite-bandwidth cycle."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.lowerGraph_wellTyped, .proven `OGMR.validateGraph_zeroLatencyCycles_contractive, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrPatternBuilderRelease", group := .pattern, retType := "void",
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }],
    doc := "Releases an `OgmrPatternBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },
  { name := "ogmrPatternRelease", group := .pattern, retType := "void",
    params := [{ cType := "OgmrPattern", name := "pattern" }],
    doc := "Releases a compiled `OgmrPattern` (`NULL`-safe no-op; retained internally by dependent Compositions).",
    preconditions := ["`pattern` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },

  -- Composition & Graph (6)
  { name := "ogmrCompositionBuilderCreate", group := .compositionGraph, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrCompositionBuilder*", name := "outBuilder" }],
    doc := "Creates a modular `OgmrCompositionBuilder` targeting unified compiled `lexicon`.",
    preconditions := ["`lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Composition builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] },
  { name := "ogmrCompositionBuilderAddInstance", group := .compositionGraph, retType := "OgmrStatus",
    params := [{ cType := "OgmrCompositionBuilder", name := "builder" }, { cType := "OgmrPattern", name := "pattern" }, { cType := "OgmrInstanceId*", name := "outInstanceId" }],
    doc := "Instantiates `pattern` inside `builder` and writes its 1-based local `OgmrInstanceId`. All Measure and Concept IDs referenced by `pattern` MUST belong to the same `OgmrContext` and be present in `builder`'s target `OgmrLexicon`.",
    preconditions := ["`builder`, `pattern`, and `outInstanceId` MUST be non-NULL (`*outInstanceId` cleared to `0` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Pattern instantiated and ID written to `*outInstanceId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer or cross-Context `pattern`."),
      ("OGMR_STATUS_NOT_FOUND", "A Measure or Concept ID used by `pattern` is absent from `builder`'s target `OgmrLexicon`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrCompositionBuilderAddWire", group := .compositionGraph, retType := "OgmrStatus",
    params := [{ cType := "OgmrCompositionBuilder", name := "builder" }, { cType := "const OgmrWireDesc*", name := "desc" }],
    doc := "Adds a direct inter-instance internal channel `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` with strictly positive bandwidth `B > 0`.",
    preconditions := ["`builder` and `desc` MUST be non-NULL; all four instance/node IDs MUST be non-zero.", "`exitKind`, `weight in [0, 1]`, and `bandwidth > 0` follow the same rules as `ogmrPatternBuilderAddChannel`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Wire added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, sentinel `0` ID, mismatched `exitKind`, invalid `weight`, or `bandwidth <= 0` / `NaN`."),
      ("OGMR_STATUS_NOT_FOUND", "Unknown instance ID or node ID within the referenced Pattern."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrCompositionBuilderBuildGraph", group := .compositionGraph, retType := "OgmrStatus",
    params := [{ cType := "OgmrCompositionBuilder", name := "builder" }, { cType := "OgmrGraph*", name := "outGraph" }],
    doc := "Flattens all instances and wires losslessly (with zero origin-ID leakage) into a pure Core IR `OgmrGraph`, re-validating combined weight sums, global APSP reachability, automatic `IN` entries (`>= 1`), and contractive zero-latency cycles. Leaves `builder` intact.",
    preconditions := ["`builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Executable `OgmrGraph` compiled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outGraph == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "No instances, zero automatic `IN` entries, combined weight sum `> 1.0`, unreachable cross-instance conversion, or non-contractive infinite-bandwidth cycle."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrCompositionBuilderRelease", group := .compositionGraph, retType := "void",
    params := [{ cType := "OgmrCompositionBuilder", name := "builder" }],
    doc := "Releases an `OgmrCompositionBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },
  { name := "ogmrGraphRelease", group := .compositionGraph, retType := "void",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Releases a compiled `OgmrGraph` (`NULL`-safe no-op; retained internally by active Runs).",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReleaseSafe] },

  -- Scoped Callback Actions (6)
  { name := "ogmrOpenContextSetLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOpenContext", name := "context" }, { cType := "OgmrBytesView", name := "locus" }],
    doc := "Updates the initial channel locus inside `openChannel` (Core copies bytes immediately; last write wins).",
    preconditions := ["`context` MUST be the live token of an active `openChannel` invocation for an `IN` or `OUT(concept)` channel.", "`locus.size == 0 || locus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Initial locus updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `locus.size > 0 && locus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `openChannel` scope or on a terminal `OUT(NONE)` sink."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, tcbAbi3A, tcbScopePtr, tcbHostGuard] },
  { name := "ogmrOpenContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOpenContext", name := "context" }],
    doc := "Immediately closes an `IN` or `OUT(concept)` channel during `openChannel`. Ignores the returned bandwidth, skips `stepChannel` (zero `FLOW`, zero absorption), routes arriving `Q` directly to `REST`, and invokes `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`.",
    preconditions := ["`context` MUST be the live token of an active `openChannel` invocation for an `IN` or `OUT(concept)` channel."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immediate close scheduled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `openChannel` scope or on an unrefusable terminal `OUT(NONE)` sink.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_openShouldClose_exact_trace_and_rest, tcbAbi3A, tcbScopePtr] },
  { name := "ogmrStepContextSetLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrStepContext", name := "context" }, { cType := "OgmrBytesView", name := "locus" }],
    doc := "Updates the live channel locus `x(tau)` inside `stepChannel` (Core copies bytes immediately; last write wins).",
    preconditions := ["`context` MUST be the live token of an active `stepChannel` invocation for an `IN` or `OUT(concept)` channel.", "`locus.size == 0 || locus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Live locus updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `locus.size > 0 && locus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `stepChannel` scope or on a terminal `OUT(NONE)` sink."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, tcbAbi3A, tcbScopePtr, tcbHostGuard] },
  { name := "ogmrStepContextAddMatch", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrStepContext", name := "context" }, { cType := "OgmrBytesView", name := "hitLocus" }, { cType := "double", name := "gain" }],
    doc := "Appends a dimensionless contact/target coupling share (`gain >= 0`) on an `OUT(concept)` step (callable `0..N` times per step, preserving invocation order). Acts on `r_slice` while open, or `r_slice + q_after` when closing. If cumulative gains exceed `1.0`, Core normalizes them proportionally and emits `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`.",
    preconditions := ["`context` MUST be the live token of an active `stepChannel` invocation for an `OUT(concept)` channel.", "`hitLocus.size == 0 || hitLocus.data != NULL`; `gain` finite and `>= 0.0`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Match entry appended."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`, invalid `hitLocus`, or `gain` is `NaN`, `+-INFINITY`, or `< 0.0`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `stepChannel` scope, on an `IN` channel, or on a terminal `OUT(NONE)` sink."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to append match entry.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_normalizeMatches_ratio_exact, .proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, tcbAbi3A, tcbScopePtr, tcbHostGuard] },
  { name := "ogmrStepContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrStepContext", name := "context" }],
    doc := "Requests channel closure at the end of the current `stepChannel` invocation, unsealing buffered measure into `P = r_slice + q_after` on `OUT(concept)` channels and delivering `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`.",
    preconditions := ["`context` MUST be the live token of an active `stepChannel` invocation for an `IN` or `OUT(concept)` channel."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Close scheduled for end of step."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `stepChannel` scope or on an unrefusable terminal `OUT(NONE)` sink.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.theorem1_conservation, tcbAbi3A, tcbScopePtr] },
  { name := "ogmrLocusSinkWrite", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrLocusSink", name := "sink" }, { cType := "OgmrBytesView", name := "locus" }],
    doc := "Writes the merged barycenter locus inside `mergeLoci` (Core copies bytes immediately; last write wins). Ignored if `mergeLoci` returns `OGMR_FALSE`; if `mergeLoci` returns `OGMR_TRUE` without calling this function, Core falls back to the maximum-weight entry.",
    preconditions := ["`sink` MUST be the live token of an active `mergeLoci` invocation.", "`locus.size == 0 || locus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Merged locus written."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL` or `locus.size > 0 && locus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `mergeLoci` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.maxWeightLocus_mem_and_max, .proven `OGMR.maxWeightLocus_first_tie_break, tcbAbi3A, tcbScopePtr, tcbHostGuard] },

  -- Runtime & First-Class Channel (7)
  { name := "ogmrRunCreate", group := .runtimeChannel, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "const OgmrAdapter*", name := "adapter" }, { cType := "const OgmrRunDesc*", name := "desc" }, { cType := "OgmrRun*", name := "outRun" }],
    doc := "Creates an `ACTIVE` `OgmrRun` by copying `*adapter` and `*desc` by value. NEVER invokes any Adapter callback during creation; automatic `IN` channels open in canonical topological order on the first `ogmrRunStep` call.",
    preconditions := ["`graph`, `adapter`, and `outRun` MUST be non-NULL (`*outRun` cleared to `NULL` on entry).", "`adapter->openChannel`, `adapter->stepChannel`, and `adapter->closeChannel` MUST be non-NULL (`mergeLoci` and `onDiagnostic` are optional).", "`desc` may be `NULL` (empty `initialLocus`, `sourceTag = 0`, `OGMR_STEP_MODE_FIXED`); if non-NULL, `initialLocus` and `stepMode` MUST be valid."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Active Run created and written to `*outRun`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL required pointer, missing required Adapter callback, invalid `initialLocus`, or unknown `stepMode`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.engine_createRunCore_zero_callbacks, tcbAbi3A, tcbHostGuard] },
  { name := "ogmrRunStep", group := .runtimeChannel, retType := "OgmrStatus",
    params := [{ cType := "OgmrRun", name := "run" }, { cType := "double", name := "dTau" }],
    doc := "Advances an `ACTIVE` Run by finite time increment `dTau >= 0.0` (`0.0` performs a pure event/wakeup drain) through deterministic Stages 0..3.",
    preconditions := ["`run != NULL`, `run` is `OGMR_RUN_STATE_ACTIVE`, and `dTau` is finite and `>= 0.0`.", "MUST NOT be called reentrantly from inside an Adapter callback executing on `run`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Step completed cleanly (Run may now be `ACTIVE` or `FINISHED`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`, or `dTau` is `NaN`, negative, or infinite."),
      ("OGMR_STATUS_INVALID_STATE", "`run` has already reached `FINISHED` or `CANCELLED`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Invoked from inside an Adapter callback executing on `run`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed during step. Core pre-reserves IN-step token staging before dispatching IN callbacks; if OOM occurs after one or more Adapter callbacks have already executed, committed world callbacks remain intact, the Run stays valid and ACTIVE for inspection, retry, or `ogmrRunCancel`, and a subsequent retry does not roll back already-dispatched world side effects.")
    ],
    backing := [.proven `OGMR.engine_stepRun_preserves_inv, .proven `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, tcbAbi3A, tcbHostGuard, tcbCallbackStack] },
  { name := "ogmrRunCancel", group := .runtimeChannel, retType := "OgmrStatus",
    params := [{ cType := "OgmrRun", name := "run" }],
    doc := "Explicitly cancels an `ACTIVE` Run: directly delivers `closeChannel(OGMR_CLOSE_REASON_CANCELLED)` to every open `IN`, `OUT(concept)`, and `OUT(NONE)` channel (zero `stepChannel` calls, zero cascades) and transitions to `OGMR_RUN_STATE_CANCELLED`.",
    preconditions := ["`run != NULL` and `run` is `OGMR_RUN_STATE_ACTIVE`.", "MUST NOT be called reentrantly from inside an Adapter callback executing on `run`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "All open channels closed with `CANCELLED` and Run transitioned to `CANCELLED`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "`run` has already reached `FINISHED` or `CANCELLED`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Invoked from inside an Adapter callback executing on `run`.")
    ],
    backing := [.proven `OGMR.engine_cancelRun_exact_trace, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, tcbAbi3A, tcbHostGuard, tcbCallbackStack] },
  { name := "ogmrRunRelease", group := .runtimeChannel, retType := "void",
    params := [{ cType := "OgmrRun", name := "run" }],
    doc := "Destroys `run` and its entire `OgmrChannel` arena (`NULL`-safe no-op). NEVER invokes any Adapter callbacks; call `ogmrRunCancel` beforehand if open channels require close notifications. Must not be called from inside an Adapter callback executing on `run`; if violated, Core enforces a defensive no-op leaving `run` and its channel arena intact.",
    preconditions := ["`run` may be `NULL`; MUST NOT be called from inside an Adapter callback executing on `run` (if violated, Core enforces a defensive no-op leaving `run` and its channel arena intact)."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, tcbAbi3A, tcbReleaseSafe, tcbCallbackStack] },
  { name := "ogmrRunGetState", group := .runtimeChannel, retType := "OgmrRunState",
    params := [{ cType := "OgmrRun", name := "run" }],
    doc := "Returns `OGMR_RUN_STATE_FINISHED` (`0`) for `NULL` or naturally drained runs, `OGMR_RUN_STATE_ACTIVE` (`1`), or `OGMR_RUN_STATE_CANCELLED` (`2`).",
    preconditions := ["`run` may be `NULL`."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_runGetState_exact, tcbAbi3A] },
  { name := "ogmrChannelGetRun", group := .runtimeChannel, retType := "OgmrRun",
    params := [{ cType := "OgmrChannel", name := "channel" }],
    doc := "Resolves the owning `OgmrRun` of a first-class `OgmrChannel` handle in `O(1)`. Returns `NULL` iff `channel == NULL`.",
    preconditions := ["`channel` may be `NULL`; non-NULL handles remain valid until their owning `OgmrRun` is passed to `ogmrRunRelease`."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_channelGetRun_exact, tcbAbi3A, tcbChannelArena] },
  { name := "ogmrChannelWake", group := .runtimeChannel, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannel", name := "channel" }],
    doc := "Delivers a payload-free 1-bit Stage-0 wakeup signal to `channel`'s owning `OgmrRun`. On the next `ogmrRunStep`, Stage 0 invokes `stepChannel(dTau = 0.0, budget = 0.0, context)` so all world/locus/close mutations occur strictly inside Core's callback.",
    preconditions := ["`channel != NULL`, its owning `OgmrRun` is `ACTIVE`, and `channel` is an open `IN` or `OUT(concept)` channel.", "MUST NOT be called reentrantly from inside an Adapter callback executing on `channel`'s owning Run."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Channel marked for Stage-0 wakeup on its owning Run."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`channel == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "`channel` is already closed, is a terminal `OUT(NONE)` sink, or its owning Run is not `ACTIVE` (arena-safe until `ogmrRunRelease`)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Invoked from inside an Adapter callback executing on `channel`'s owning Run.")
    ],
    backing := [.proven `OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState, .proven `OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, tcbAbi3A, tcbChannelArena, tcbCallbackStack] }
]

/-! ## 6. Minimal Complete C11 Usage Sketch -/

def c11UsageSketch : String :=
"```c
#include <math.h>
#include <ogmr/ogmr.h>

static double on_open(void* ud, const OgmrChannelOpen* info, OgmrOpenContext ctx) {
    (void)ud; (void)ctx;
    return info->topologyBandwidth; /* or any authoritative B_eff in [0.0, +INFINITY] */
}

static double on_step(void* ud, const OgmrChannelStep* info, OgmrStepContext ctx) {
    (void)ud;
    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
        ogmrStepContextClose(ctx);
        return 100.0; /* supply a 100-unit pulse and close IN */
    }
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
        return 0.0;   /* terminal unhandled dissipation sink (return ignored) */
    }
    return info->budget; /* absorb full slice budget */
}

static void on_close(void* ud, const OgmrChannelClose* info) {
    (void)ud; (void)info; /* revert reversible modulations here */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    ogmrContextCreate(NULL, &ctx);

    OgmrLexiconBuilder lb = NULL;
    ogmrLexiconBuilderCreate(ctx, &lb);
    OgmrMeasureId mMana = 0;
    ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ \"mana\", OGMR_STRLEN }, &mMana);

    OgmrConceptDesc cDesc = { { \"burn\", OGMR_STRLEN }, mMana, 0, NULL };
    OgmrConceptId cBurn = 0;
    ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn);

    OgmrLexicon lex = NULL;
    ogmrLexiconBuilderBuild(lb, &lex);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = NULL;
    ogmrPatternBuilderCreate(lex, &pb);
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    ogmrPatternBuilderAddNode(pb, &inDesc, &nIn);
    ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn);

    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, (double)INFINITY };
    ogmrPatternBuilderAddChannel(pb, &edge);

    OgmrGraph graph = NULL;
    ogmrPatternBuilderBuildGraph(pb, &graph);
    ogmrPatternBuilderRelease(pb);

    OgmrAdapter adapter = { NULL, on_open, on_step, on_close, NULL, NULL };
    OgmrRun run = NULL;
    ogmrRunCreate(graph, &adapter, NULL, &run);
    while (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
        ogmrRunStep(run, 1.0 / 60.0);
    }

    ogmrRunRelease(run);
    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}
```"

/-! ## 7. Kernel-Checked ABI Consistency, Lean↔C11 Enum Bijections & All-16 Struct Layouts -/

theorem abi_function_count_eq_36 : allFunctions.length = 36 := rfl

theorem abi_handle_count_eq_12 : opaqueHandles.length = 12 := rfl

theorem abi_value_id_count_eq_4 : valueIds.length = 4 := rfl

theorem abi_enum_count_eq_7 : allEnums.length = 7 := rfl

theorem abi_struct_count_eq_16 : allStructs.length = 16 := rfl

theorem abi_names_all_unique :
    (allFunctions.map CFuncSpec.name).Nodup ∧
    (allStructs.map CStructSpec.name).Nodup ∧
    (allEnums.map CEnumSpec.name).Nodup := by
  decide +kernel

/-! ### Mechanical Bijections Between All 7 Lean Semantic Enums and C11 `Ogmr*` Enumerations -/

def apiStatusToC : ApiStatus → String × Nat
  | .ok               => ("OGMR_STATUS_OK", 0)
  | .invalidArgument  => ("OGMR_STATUS_INVALID_ARGUMENT", 1)
  | .invalidState     => ("OGMR_STATUS_INVALID_STATE", 2)
  | .validationFailed => ("OGMR_STATUS_VALIDATION_FAILED", 3)
  | .alreadyExists    => ("OGMR_STATUS_ALREADY_EXISTS", 4)
  | .reentrantCall    => ("OGMR_STATUS_REENTRANT_CALL", 5)
  | .notFound         => ("OGMR_STATUS_NOT_FOUND", 6)
  | .outOfMemory      => ("OGMR_STATUS_OUT_OF_MEMORY", 7)

def exitKindToC : Option ExitKind → String × Nat
  | none          => ("OGMR_EXIT_KIND_NONE", 0)
  | some .flow    => ("OGMR_EXIT_KIND_FLOW", 1)
  | some .match_  => ("OGMR_EXIT_KIND_MATCH", 2)
  | some .rest    => ("OGMR_EXIT_KIND_REST", 3)

def stepModeToC : StepMode → String × Nat
  | .fixed        => ("OGMR_STEP_MODE_FIXED", 0)
  | .exactSubstep => ("OGMR_STEP_MODE_EXACT_SUBSTEP", 1)

/-- Explicit 0/1 swap lock: C11 maps `OGMR_RUN_STATE_FINISHED = 0` (zero-init safety) and
    `OGMR_RUN_STATE_ACTIVE = 1`, whereas Lean `RunStatus` lists `active | finished | cancelled`. -/
def runStatusToC : RunStatus → String × Nat
  | .finished  => ("OGMR_RUN_STATE_FINISHED", 0)
  | .active    => ("OGMR_RUN_STATE_ACTIVE", 1)
  | .cancelled => ("OGMR_RUN_STATE_CANCELLED", 2)

def channelDirToC : ChannelDirection → String × Nat
  | .inp => ("OGMR_CHANNEL_DIRECTION_IN", 0)
  | .out => ("OGMR_CHANNEL_DIRECTION_OUT", 1)

def closeReasonToC : CloseReason → String × Nat
  | .depleted  => ("OGMR_CLOSE_REASON_DEPLETED", 0)
  | .byWorld   => ("OGMR_CLOSE_REASON_BY_WORLD", 1)
  | .cancelled => ("OGMR_CLOSE_REASON_CANCELLED", 2)

def enumItemsWithoutForce32 (name : String) : List (String × Nat) :=
  match allEnums.find? (fun e => e.name == name) with
  | none => []
  | some e => (e.items.filter (fun it => it.value != 0x7FFFFFFF)).map (fun it => (it.name, it.value))

/-- Kernel-checked total bijection between ALL 7 Lean semantic types and ALL 7 C11 `*_FORCE32`
    enumerations in `allEnums` (including the explicit `RunStatus` ↔ `OgmrRunState` 0/1 mapping!). -/
theorem abi_all_7_enums_bijective_to_lean :
    (∀ s1 s2 : ApiStatus, apiStatusToC s1 = apiStatusToC s2 → s1 = s2) ∧
    (∀ e1 e2 : Option ExitKind, exitKindToC e1 = exitKindToC e2 → e1 = e2) ∧
    (∀ m1 m2 : StepMode, stepModeToC m1 = stepModeToC m2 → m1 = m2) ∧
    (∀ r1 r2 : RunStatus, runStatusToC r1 = runStatusToC r2 → r1 = r2) ∧
    (∀ d1 d2 : ChannelDirection, channelDirToC d1 = channelDirToC d2 → d1 = d2) ∧
    (∀ c1 c2 : CloseReason, closeReasonToC c1 = closeReasonToC c2 → c1 = c2) ∧
    (∀ g1 g2 : Option DiagnosticCode, diagCodeToC g1 = diagCodeToC g2 → g1 = g2) ∧
    enumItemsWithoutForce32 "OgmrStatus" =
      [.ok, .invalidArgument, .invalidState, .validationFailed, .alreadyExists, .reentrantCall, .notFound, .outOfMemory].map apiStatusToC ∧
    enumItemsWithoutForce32 "OgmrExitKind" =
      [none, some .flow, some .match_, some .rest].map exitKindToC ∧
    enumItemsWithoutForce32 "OgmrStepMode" =
      [.fixed, .exactSubstep].map stepModeToC ∧
    enumItemsWithoutForce32 "OgmrRunState" =
      [.finished, .active, .cancelled].map runStatusToC ∧
    enumItemsWithoutForce32 "OgmrChannelDirection" =
      [.inp, .out].map channelDirToC ∧
    enumItemsWithoutForce32 "OgmrCloseReason" =
      [.depleted, .byWorld, .cancelled].map closeReasonToC ∧
    enumItemsWithoutForce32 "OgmrDiagnosticCode" =
      [none, some .bandwidthClamped, some .suppliedClamped, some .consumedClamped, some .matchGainClamped, some .activationLimitHit].map diagCodeToC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [apiStatusToC] at h)
  · intro a b h; cases a with
    | none => cases b with | none => rfl | some b => cases b <;> simp [exitKindToC] at h
    | some a => cases b with | none => cases a <;> simp [exitKindToC] at h | some b => cases a <;> cases b <;> first | rfl | simp [exitKindToC] at h
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [stepModeToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [runStatusToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [channelDirToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [closeReasonToC] at h)
  · intro a b h; cases a with
    | none => cases b with | none => rfl | some b => cases b <;> simp [diagCodeToC] at h
    | some a => cases b with | none => cases a <;> simp [diagCodeToC] at h | some b => cases a <;> cases b <;> first | rfl | simp [diagCodeToC] at h

/-- Mechanical lockstep between Tier-2 `OGMR.Interface.Spec` and Tier-3 C11 `AbiSpec`:
    1. Scoped callback matrix keys & backing are projected directly from `abstractScopedMatrix`,
       and every projected C11 function name exists in `allFunctions` with zero duplicates;
    2. Sanitization firewall keys, codes, & backing are projected directly from `abstractSanitizationFirewall`
       and match every non-zero enumerator of `OgmrDiagnosticCode`;
    3. `OgmrStatus` matches `abstractStatuses.map (apiStatusToC ∘ AbstractStatusRow.apiStatus)` identically;
    4. Every exported function and contract item carries non-empty formal/TCB backing. -/
theorem abi_tables_lockstep_with_interface_spec :
    (scopedContextMatrix.map CScopedMatrixRow.key) = (OGMR.Interface.Spec.abstractScopedMatrix.map ScopedMatrixRow.key) ∧
    (scopedContextMatrix.map CScopedMatrixRow.funcName).Nodup ∧
    (scopedContextMatrix.all (fun r => (allFunctions.map CFuncSpec.name).contains r.funcName)) = true ∧
    (clampingFirewallTable.map CFirewallRow.key) = (OGMR.Interface.Spec.abstractSanitizationFirewall.map FirewallRow.key) ∧
    (clampingFirewallTable.map (fun r => (r.cDiagName, (diagCodeToC (some r.diagCode)).2))) =
      (enumItemsWithoutForce32 "OgmrDiagnosticCode").tail ∧
    (OGMR.Interface.Spec.abstractStatuses.map (fun r => apiStatusToC r.apiStatus)) =
      enumItemsWithoutForce32 "OgmrStatus" ∧
    (allFunctions.all (fun fn => !fn.backing.isEmpty)) = true ∧
    (generalAbiContracts.all (fun c => !c.backing.isEmpty)) = true ∧
    (allocatorContract.all (fun c => !c.backing.isEmpty)) = true := by
  decide +kernel

/-- Kernel-checked 64-bit `sizeof`, `alignof`, and `paddingBytes` verification for ALL 16 structs! -/
theorem abi_all_16_struct_layouts_verified :
    structBytesView.sizeOf = 16 ∧ structBytesView.alignOf = 8 ∧ structBytesView.paddingBytes = 0 ∧
    structStringView.sizeOf = 16 ∧ structStringView.alignOf = 8 ∧ structStringView.paddingBytes = 0 ∧
    structRange.sizeOf = 16 ∧ structRange.alignOf = 8 ∧ structRange.paddingBytes = 0 ∧
    structAllocator.sizeOf = 32 ∧ structAllocator.alignOf = 8 ∧ structAllocator.paddingBytes = 0 ∧
    structContextDesc.sizeOf = 24 ∧ structContextDesc.alignOf = 8 ∧ structContextDesc.paddingBytes = 4 ∧
    structConceptDesc.sizeOf = 32 ∧ structConceptDesc.alignOf = 8 ∧ structConceptDesc.paddingBytes = 0 ∧
    structNodeDesc.sizeOf = 40 ∧ structNodeDesc.alignOf = 8 ∧ structNodeDesc.paddingBytes = 4 ∧
    structChannelDesc.sizeOf = 32 ∧ structChannelDesc.alignOf = 8 ∧ structChannelDesc.paddingBytes = 4 ∧
    structWireDesc.sizeOf = 40 ∧ structWireDesc.alignOf = 8 ∧ structWireDesc.paddingBytes = 4 ∧
    structRunDesc.sizeOf = 32 ∧ structRunDesc.alignOf = 8 ∧ structRunDesc.paddingBytes = 4 ∧
    structChannelOpen.sizeOf = 64 ∧ structChannelOpen.alignOf = 8 ∧ structChannelOpen.paddingBytes = 0 ∧
    structChannelStep.sizeOf = 72 ∧ structChannelStep.alignOf = 8 ∧ structChannelStep.paddingBytes = 0 ∧
    structChannelClose.sizeOf = 64 ∧ structChannelClose.alignOf = 8 ∧ structChannelClose.paddingBytes = 4 ∧
    structLocusMergeEntry.sizeOf = 24 ∧ structLocusMergeEntry.alignOf = 8 ∧ structLocusMergeEntry.paddingBytes = 0 ∧
    structDiagnostic.sizeOf = 32 ∧ structDiagnostic.alignOf = 8 ∧ structDiagnostic.paddingBytes = 4 ∧
    structAdapter.sizeOf = 48 ∧ structAdapter.alignOf = 8 ∧ structAdapter.paddingBytes = 0 := by
  decide +kernel

/-! ## 8. Automated C11 `_Static_assert` ABI Conformance Test Generator -/

def joinLines (xs : List String) : String :=
  String.intercalate "\n" xs

def emitParamList (ps : List CParamSpec) : String :=
  if ps.isEmpty then "void"
  else String.intercalate ", " (ps.map (fun p => s!"{p.cType} {p.name}"))

structure CCallbackTypedefSpec where
  name    : String
  retType : String
  params  : List CParamSpec
  deriving DecidableEq, Repr

/-- All 8 C11 callback function-pointer typedefs locked by Gate 3A. -/
def allCallbackTypedefs : List CCallbackTypedefSpec := [
  { name := "OgmrAllocateFn", retType := "void*",
    params := [{ cType := "void*", name := "userdata" }, { cType := "size_t", name := "size" }, { cType := "size_t", name := "alignment" }] },
  { name := "OgmrReallocateFn", retType := "void*",
    params := [{ cType := "void*", name := "userdata" }, { cType := "void*", name := "ptr" }, { cType := "size_t", name := "oldSize" }, { cType := "size_t", name := "newSize" }, { cType := "size_t", name := "alignment" }] },
  { name := "OgmrDeallocateFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "void*", name := "ptr" }, { cType := "size_t", name := "size" }, { cType := "size_t", name := "alignment" }] },
  { name := "OgmrOpenChannelFn", retType := "double",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrChannelOpen*", name := "openInfo" }, { cType := "OgmrOpenContext", name := "context" }] },
  { name := "OgmrStepChannelFn", retType := "double",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrChannelStep*", name := "stepInfo" }, { cType := "OgmrStepContext", name := "context" }] },
  { name := "OgmrCloseChannelFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrChannelClose*", name := "closeInfo" }] },
  { name := "OgmrMergeLociFn", retType := "OgmrBool",
    params := [{ cType := "void*", name := "userdata" }, { cType := "uint32_t", name := "entryCount" }, { cType := "const OgmrLocusMergeEntry*", name := "entries" }, { cType := "OgmrLocusSink", name := "sink" }] },
  { name := "OgmrDiagnosticFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrDiagnostic*", name := "diagnostic" }] }
]

/-- Emits a freestanding C11 conformance test checking 1:1 agreement between Lean `AbiSpec`
    and `native/include/ogmr/ogmr.h` (version macros & packing, constants/sentinels, all 12 opaque handles,
    all 4 value IDs, all 7 enums, all 8 callback typedef signatures, all 16 struct sizes/alignments/
    field offsets/exact field types, and exact C11 function-pointer signatures for all 36 exported core functions). -/
def emitAbiVerifyC : String :=
  let versionBitLines : List String :=
    ((List.range 12).map (fun k =>
      s!"_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << {k})) == (1u << {k}), \"OGMR_MAKE_VERSION patch bit {k} mismatch\");")) ++
    ((List.range 10).map (fun k =>
      s!"_Static_assert(OGMR_MAKE_VERSION(0u, (1u << {k}), 0u) == (1u << {12 + k}), \"OGMR_MAKE_VERSION minor bit {k} mismatch\");")) ++
    ((List.range 10).map (fun k =>
      s!"_Static_assert(OGMR_MAKE_VERSION((1u << {k}), 0u, 0u) == (1u << {22 + k}), \"OGMR_MAKE_VERSION major bit {k} mismatch\");")) ++
    [ "_Static_assert(OGMR_MAKE_VERSION(0x400u, 0u, 0u) == 0u, \"OGMR_MAKE_VERSION major overflow mask mismatch\");",
      "_Static_assert(OGMR_MAKE_VERSION(0u, 0x400u, 0u) == 0u, \"OGMR_MAKE_VERSION minor overflow mask mismatch\");",
      "_Static_assert(OGMR_MAKE_VERSION(0u, 0u, 0x1000u) == 0u, \"OGMR_MAKE_VERSION patch overflow mask mismatch\");" ]
  let headerLines : List String := [
    "/* AUTO-GENERATED FROM LEAN 4 (formal/OGMR/Bindings/AbiSpec.lean via ogmr_spec_gen) -- DO NOT EDIT MANUALLY */",
    "#include <stdalign.h>",
    "#include <stddef.h>",
    "#include <stdint.h>",
    "#include \"ogmr/ogmr.h\"",
    "",
    "#if defined(_WIN32) || defined(__CYGWIN__)",
    "#  define OGMR_EXPECTED_CALL __cdecl",
    "#else",
    "#  define OGMR_EXPECTED_CALL",
    "#endif",
    "",
    s!"_Static_assert(OGMR_VERSION_MAJOR == {versionMajor}u, \"OGMR_VERSION_MAJOR mismatch\");",
    s!"_Static_assert(OGMR_VERSION_MINOR == {versionMinor}u, \"OGMR_VERSION_MINOR mismatch\");",
    "_Static_assert(((OGMR_VERSION_PATCH) == 0 || (OGMR_VERSION_PATCH) > 0) && ((uint64_t)(OGMR_VERSION_PATCH) <= 0xFFFu), \"OGMR_VERSION_PATCH must lie in [0, 4095]\");",
    s!"_Static_assert(OGMR_MAKE_VERSION({versionMajor}u, {versionMinor}u, 0u) == (({versionMajor}u << 22) | ({versionMinor}u << 12) | 0u), \"OGMR_MAKE_VERSION baseline packing mismatch\");",
    "_Static_assert(OGMR_MAKE_VERSION(1u, 2u, 3u) == ((1u << 22) | (2u << 12) | 3u), \"OGMR_MAKE_VERSION asymmetric packing mismatch\");",
    "_Static_assert(OGMR_MAKE_VERSION(0x3FFu, 0x3FFu, 0xFFFu) == 0xFFFFFFFFu, \"OGMR_MAKE_VERSION full-range packing mismatch\");"
  ] ++ versionBitLines ++ [
    "_Static_assert(OGMR_VERSION == (((uint32_t)(OGMR_VERSION_MAJOR) << 22) | ((uint32_t)(OGMR_VERSION_MINOR) << 12) | (uint32_t)(OGMR_VERSION_PATCH)), \"OGMR_VERSION packing mismatch\");",
    "_Static_assert(sizeof(OgmrBool) == 4, \"OgmrBool must be 4 bytes\");",
    "_Static_assert(OGMR_FALSE == 0u, \"OGMR_FALSE must be 0\");",
    "_Static_assert(OGMR_TRUE == 1u, \"OGMR_TRUE must be 1\");",
    "_Static_assert(OGMR_STRLEN == SIZE_MAX, \"OGMR_STRLEN must equal SIZE_MAX\");",
    "_Static_assert(OGMR_MEASURE_ID_NONE == 0u, \"OGMR_MEASURE_ID_NONE must be 0\");",
    "_Static_assert(OGMR_CONCEPT_ID_NONE == 0u, \"OGMR_CONCEPT_ID_NONE must be 0\");",
    "_Static_assert(OGMR_NODE_ID_NONE == 0u, \"OGMR_NODE_ID_NONE must be 0\");",
    "_Static_assert(OGMR_INSTANCE_ID_NONE == 0u, \"OGMR_INSTANCE_ID_NONE must be 0\");",
    ""
  ]
  let handleLines : List String :=
    "/* All 12 opaque pointer handles */" ::
    (opaqueHandles.map (fun (h, _, _) =>
      s!"_Static_assert(sizeof({h}) == sizeof(void*), \"{h} must be an opaque pointer handle\");")) ++
    [ "" ]
  let idLines : List String :=
    "/* All 4 32-bit value IDs */" ::
    (valueIds.map (fun (idName, _, _) =>
      s!"_Static_assert(sizeof({idName}) == 4, \"{idName} must be 4 bytes\");")) ++
    [ "" ]
  let enumLines : List String := allEnums.flatMap (fun e =>
    let head := s!"_Static_assert(sizeof({e.name}) == 4, \"{e.name} must be 4 bytes\");"
    let vals := e.items.map (fun it =>
      s!"_Static_assert((uint32_t){it.name} == {it.value}u, \"{it.name} value mismatch\");")
    head :: vals ++ [""])
  let structLines : List String :=
    "/* 64-bit LP64/LLP64 struct layout checks (documented verified ABI is 64-bit; typedef/field-type checks remain unconditional on all targets) */" ::
    (allStructs.flatMap (fun s =>
      let sz := s!"_Static_assert(sizeof({s.name}) == {s.sizeOf}, \"sizeof({s.name}) != {s.sizeOf}\");"
      let al := s!"_Static_assert(alignof({s.name}) == {s.alignOf}, \"alignof({s.name}) != {s.alignOf}\");"
      let offs := s.fieldOffsets.map (fun (fname, off) =>
        s!"_Static_assert(offsetof({s.name}, {fname}) == {off}, \"offsetof({s.name}, {fname}) != {off}\");")
      let fTypedefs := s.fields.map (fun f =>
        s!"typedef {f.cType} CheckFieldType_{s.name}_{f.name};")
      [ "#if UINTPTR_MAX > 0xFFFFFFFFu", sz, al ] ++ offs ++ [ "#endif" ] ++ fTypedefs ++ [""]))
  let cbTypedefLines : List String :=
    s!"/* Exact C11 typedef signature checks for all {allCallbackTypedefs.length} callback function-pointer types */" ::
    (allCallbackTypedefs.map (fun cb =>
      s!"typedef {cb.retType} (OGMR_EXPECTED_CALL *CheckCb_{cb.name})({emitParamList cb.params});")) ++
    [ "" ]
  let handleBodyLines : List String :=
    "    /* Exact opaque handle pointer-to-struct type checks (rejects uintptr_t, void*, or swapped handles) */" ::
    (opaqueHandles.map (fun (h, _, _) =>
      s!"    \{ struct {h}Impl** ph1 = ({h}*)0; {h}* ph2 = (struct {h}Impl**)0; (void)ph1; (void)ph2; }"))
  let idBodyLines : List String :=
    "    /* Exact uint32_t value-ID and OgmrBool type checks (rejects signed int32_t or width mismatch) */" ::
    "    { uint32_t* pb1 = (OgmrBool*)0; OgmrBool* pb2 = (uint32_t*)0; (void)pb1; (void)pb2; }" ::
    (valueIds.map (fun (idName, _, _) =>
      s!"    \{ uint32_t* pi1 = ({idName}*)0; {idName}* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }"))
  let cbBodyLines : List String :=
    allCallbackTypedefs.map (fun cb =>
      s!"    \{ CheckCb_{cb.name}* p1 = ({cb.name}*)0; {cb.name}* p2 = (CheckCb_{cb.name}*)0; (void)p1; (void)p2; }")
  let fieldBodyLines : List String :=
    allStructs.flatMap (fun s =>
      let checks := s.fields.map (fun f =>
        s!"        CheckFieldType_{s.name}_{f.name}* pf_{f.name} = &dummy.{f.name}; (void)pf_{f.name};")
      [ s!"    \{ {s.name} dummy = \{0};" ] ++ checks ++ [ "    }" ])
  let fnLines : List String :=
    s!"/* Exact C11 function-pointer signature checks for all {allFunctions.length} exported core API functions */" ::
    (allFunctions.map (fun f =>
      s!"typedef {f.retType} (OGMR_EXPECTED_CALL *CheckFn_{f.name})({emitParamList f.params});")) ++
    [ "",
      "typedef void (OGMR_EXPECTED_CALL *OgmrOpaqueFnPtr)(void);",
      "size_t ogmr_abi_verify_signatures_and_link(void);",
      "size_t ogmr_abi_verify_signatures_and_link(void) {",
      "    volatile OgmrOpaqueFnPtr sink = (OgmrOpaqueFnPtr)0;",
      "    size_t count = 0u;" ] ++
    handleBodyLines ++
    idBodyLines ++
    cbBodyLines ++
    fieldBodyLines ++
    (allFunctions.map (fun f =>
      s!"    \{ CheckFn_{f.name} p_{f.name} = &{f.name}; sink = (OgmrOpaqueFnPtr)p_{f.name}; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }")) ++
    [ "    return count;",
      "}",
      "",
      "void ogmr_abi_verify_signatures_compile_only(void);",
      "void ogmr_abi_verify_signatures_compile_only(void) {",
      "    (void)ogmr_abi_verify_signatures_and_link();",
      "}",
      "" ]
  joinLines (headerLines ++ handleLines ++ idLines ++ enumLines ++ structLines ++ cbTypedefLines ++ fnLines)

end OGMR.AbiSpec
