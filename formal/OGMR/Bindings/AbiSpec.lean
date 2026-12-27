import OGMR.Spec.Attr
import OGMR.Runtime.Adapter
import OGMR.Runtime.Graph
import OGMR.Runtime.Engine.State
import OGMR.Interface.InterfaceSpec
import OGMR.Interface.JsonCodec

/-!
  # OGMR.Bindings.AbiSpec — Attribute-Reflected C11 Surface API & Binary ABI Specification (v1.0.0)

  Single source of truth for `native/include/ogmr/ogmr.h` (spec baseline `1.0`, `MAJOR.MINOR` locked;
  `OGMR_VERSION_PATCH` is an independent native implementation patch counter).

  Every extensible ABI entity is declared as an independent `@[ogmr_spec_item <slot> <order>]`
  definition — zero monolithic `allFunctions` / `allStructs` / `allEnums` / `generalAbiContracts`
  aggregation lists:
  - 14 opaque pointer handles (`abiOpaqueHandle`) and 5 value IDs (`abiValueId`, including 64-bit `OgmrChannelId`)
  - 3 header conventions (`abiHeaderConvention`), 9 general ABI contracts (`abiGeneralContract`,
    each carrying its own `title`), and 4 custom allocator rules (`abiAllocatorContract`)
  - 8 `*_FORCE32` 4-byte enumerations (`abiEnum`) linked via kernel-checked total bijections to
    their exact Lean semantic types (`ApiStatus`, `Option ExitKind`, `StepMode`, `RunStatus`,
    `FlowKind`, `CloseReason`, `Option DiagnosticCode`, `Option JsonErrorCode`)
  - 29 standard-layout structures (`abiStruct`) with kernel-checked 64-bit model `sizeof`,
    `alignof`, and padding (plus C11 `_Static_assert` field `offsetof` verification)
  - 84 exported core C11 functions (`abiFunction`) with preconditions, behavioral contracts,
    `OgmrStatus` matrices, and explicit CompCert-style `BackingRef` witnesses
  - 13 callback function-pointer typedefs (`abiCallbackTypedef`) and minimal C11 sketch (`abiUsageSketch`)
  - Scoped callback and sanitization firewall tables (`@[ogmr_spec_list]`) **mechanically projected**
    from Tier 2 `OGMR.Interface.Spec` via total inductive mappings (zero string-key `match` fallbacks)
  - Direct single-source-of-truth C11 public header generator (`emitOgmrH`) producing
    `native/include/ogmr/ogmr.h`, paired with the freestanding C11 `_Static_assert` ABI conformance
    test emitter (`emitAbiVerifyC`), both driven directly by attribute-reflected items from `SpecGen.lean`.
-/

namespace OGMR.AbiSpec

open OGMR
open OGMR.Spec.Attr
open OGMR.Interface.Spec

abbrev versionMajor : Nat := specVersionMajor
abbrev versionMinor : Nat := specVersionMinor
abbrev versionString : String := specVersionString
/-- Independent 12-bit (`0..4095`) native implementation patch counter emitted into `ogmr.h`
    without modifying `formalRev`, Tiers 0-2 proofs, or `spec/*.md`. -/
def nativeVersionPatch : Nat := 0

inductive CTypeKind where
  | ptr
  | u32
  | u64
  | sizeT
  | f64
  | enum32
  | bytesView
  | stringView
  | range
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
  | .range      => 16

def CTypeKind.align64 : CTypeKind → Nat
  | .ptr        => 8
  | .u32        => 4
  | .u64        => 8
  | .sizeT      => 8
  | .f64        => 8
  | .enum32     => 4
  | .bytesView  => 8
  | .stringView => 8
  | .range      => 8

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

inductive CEnumRole where
  | none
  | status
  | diagnosticCode
  deriving DecidableEq, Repr

structure CEnumSpec where
  name  : String
  items : List CEnumItem
  doc   : String
  role  : CEnumRole := .none
  deriving DecidableEq, Repr

def CEnumSpec.itemsWithoutForce32 (e : CEnumSpec) : List (String × Nat) :=
  (e.items.filter (fun it => it.value != 0x7FFFFFFF)).map (fun it => (it.name, it.value))

structure CParamSpec where
  cType : String
  name  : String
  deriving DecidableEq, Repr

inductive CFuncGroup where
  | context
  | lexicon
  | pattern
  | graph
  | adapter
  | scopedCallbacks
  | execution
  deriving DecidableEq, Repr

def CFuncGroup.all : List CFuncGroup :=
  [.context, .lexicon, .pattern, .graph, .adapter, .scopedCallbacks, .execution]

theorem CFuncGroup.all_complete : ∀ g : CFuncGroup, g ∈ CFuncGroup.all := by
  intro g; cases g <;> decide

def CFuncGroup.labelEn : CFuncGroup → String
  | .context         => "Context Management"
  | .lexicon         => "Lexicon Authoring, Inspection & Lifecycle"
  | .pattern         => "Pattern Authoring, Inspection & Lifecycle"
  | .graph           => "Graph Composition, Inspection & Lifecycle"
  | .adapter         => "Stateless Adapter Building & Lifecycle"
  | .scopedCallbacks => "Scoped Callback Context Actions"
  | .execution       => "Execution Lifecycle"

structure CFuncSpec where
  name               : String
  group              : CFuncGroup
  retType            : String
  params             : List CParamSpec
  doc                : String
  preconditions      : List String
  statusMatrix       : List (String × String)
  backing            : List BackingRef
  isMutableBuilderOp : Bool := false
  deriving DecidableEq, Repr

structure CCallbackTypedefSpec where
  name    : String
  retType : String
  params  : List CParamSpec
  deriving DecidableEq, Repr

structure CHandleSpec where
  name             : String
  category         : String
  doc              : String
  isMutableBuilder : Bool := false
  deriving DecidableEq, Repr

structure CValueIdSpec where
  name           : String
  underlyingType : String
  sizeBytes      : Nat
  sentinelMacro  : String
  doc            : String
  deriving DecidableEq, Repr

structure CContractItem where
  key     : String
  title   : String := ""
  doc     : String
  backing : List BackingRef
  deriving DecidableEq, Repr

structure CScopedMatrixRow where
  key          : String
  scopedAction : ScopedAction
  funcName     : String
  inCh         : String
  outConcept   : String
  outNone      : String
  outOfScope   : String
  backing      : List BackingRef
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

instance : SpecRecord CContractItem where
  recordKey c   := c.key
  enTexts c     := [c.doc]
  backingRefs c := c.backing

instance : SpecRecord CHandleSpec where
  recordKey h := h.name
  enTexts h   := [h.category, h.doc]

instance : SpecRecord CValueIdSpec where
  recordKey v := v.name
  enTexts v   := [v.underlyingType, v.sentinelMacro, v.doc]

instance : SpecRecord CScopedMatrixRow where
  recordKey r   := r.key
  enTexts r     := [r.funcName, r.inCh, r.outConcept, r.outNone, r.outOfScope]
  backingRefs r := r.backing
  scopeName r   := r.funcName

instance : SpecRecord CFirewallRow where
  recordKey r   := r.key
  enTexts r     := [r.source, r.invalidInput, r.coreAction, r.cDiagName]
  backingRefs r := r.backing
  scopeName r   := r.cDiagName

instance : SpecRecord CEnumSpec where
  recordKey e := e.name
  enTexts e   := e.doc :: e.items.flatMap fun it => [it.name, it.doc]

instance : SpecRecord CStructSpec where
  recordKey s := s.name
  enTexts s   := s.doc :: s.fields.flatMap fun f => [f.name, f.cType, f.doc]

instance : SpecRecord CFuncSpec where
  recordKey fn   := fn.name
  enTexts fn     :=
    fn.retType :: fn.doc :: fn.preconditions ++
    fn.params.flatMap (fun p => [p.cType, p.name]) ++
    fn.statusMatrix.flatMap (fun (st, c) => [st, c])
  backingRefs fn := fn.backing
  scopeName fn   := fn.name

instance : SpecRecord CCallbackTypedefSpec where
  recordKey cb := cb.name
  enTexts cb   := cb.retType :: cb.params.flatMap fun p => [p.cType, p.name]

/-! ## 1. Opaque Pointer Handles (14) & Value IDs (5) (`@[ogmr_spec_item]`) -/

@[ogmr_spec_item abiOpaqueHandle 10]
def handleOgmrContext : CHandleSpec :=
  { name := "OgmrContext", category := "Shared Immutable & Root",
    doc := "Root handle owning allocator policy, activation and precision settings, and Context-global Measure/Concept ID allocation." }

@[ogmr_spec_item abiOpaqueHandle 20]
def handleOgmrLexicon : CHandleSpec :=
  { name := "OgmrLexicon", category := "Shared Immutable & Root",
    doc := "Compiled immutable arbitrage-free lexicon with precomputed canonical optimal conversion routes, supporting read-only queries and canonical JSON export." }

@[ogmr_spec_item abiOpaqueHandle 30]
def handleOgmrPattern : CHandleSpec :=
  { name := "OgmrPattern", category := "Shared Immutable & Root",
    doc := "Compiled immutable reusable subgraph G = (V, E) for composition in OgmrGraphBuilder, supporting read-only queries and canonical JSON export." }

@[ogmr_spec_item abiOpaqueHandle 40]
def handleOgmrGraph : CHandleSpec :=
  { name := "OgmrGraph", category := "Shared Immutable & Root",
    doc := "Compiled immutable executable graph (requires >= 1 automatic IN entry), supporting read-only entry inspection." }

@[ogmr_spec_item abiOpaqueHandle 50]
def handleOgmrAdapter : CHandleSpec :=
  { name := "OgmrAdapter", category := "Shared Immutable & Root",
    doc := "Stateless immutable callback dispatch table reusable across Executions and worlds; world userdata is supplied per Step/Cancel call." }

@[ogmr_spec_item abiOpaqueHandle 60]
def handleOgmrLexiconBuilder : CHandleSpec :=
  { name := "OgmrLexiconBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Lexicon builder supporting atomic diamond import, atomic LoadJson, Clear reuse, and intact-across-Build editing." }

@[ogmr_spec_item abiOpaqueHandle 70]
def handleOgmrPatternBuilder : CHandleSpec :=
  { name := "OgmrPatternBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Pattern builder supporting atomic LoadJson, Clear reuse, and compilation to OgmrPattern or directly to OgmrGraph." }

@[ogmr_spec_item abiOpaqueHandle 80]
def handleOgmrGraphBuilder : CHandleSpec :=
  { name := "OgmrGraphBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Graph composition builder supporting multi-instance wiring, atomic LoadJson, Clear reuse, and compilation into OgmrGraph." }

@[ogmr_spec_item abiOpaqueHandle 90]
def handleOgmrAdapterBuilder : CHandleSpec :=
  { name := "OgmrAdapterBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Stateless adapter builder supporting callback setters, Clear reuse, and intact-across-Build compilation into OgmrAdapter." }

@[ogmr_spec_item abiOpaqueHandle 100]
def handleOgmrExecution : CHandleSpec :=
  { name := "OgmrExecution", category := "Single-Owner Mutable",
    doc := "Execution instance receiving per-call world userdata on Step/Cancel, with callback-free Create/Release and per-Execution non-reentrancy." }

@[ogmr_spec_item abiOpaqueHandle 110]
def handleOgmrChannelOpenContext : CHandleSpec :=
  { name := "OgmrChannelOpenContext", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning token valid only during an active inChannelOpen or outChannelOpen callback." }

@[ogmr_spec_item abiOpaqueHandle 120]
def handleOgmrInChannelContext : CHandleSpec :=
  { name := "OgmrInChannelContext", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning token valid only during an active inChannelStep callback." }

@[ogmr_spec_item abiOpaqueHandle 130]
def handleOgmrOutChannelContext : CHandleSpec :=
  { name := "OgmrOutChannelContext", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning token valid only during an active outChannelPulse or outChannelStream callback on OUT(concept) (NULL on read-only OUT(NONE))." }

@[ogmr_spec_item abiOpaqueHandle 140]
def handleOgmrLocusSink : CHandleSpec :=
  { name := "OgmrLocusSink", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning write sink valid only during an active mergeLoci callback." }

@[ogmr_spec_item abiValueId 10]
def valueIdOgmrMeasureId : CValueIdSpec :=
  { name := "OgmrMeasureId", underlyingType := "uint32_t", sizeBytes := 4,
    sentinelMacro := "OGMR_MEASURE_ID_NONE",
    doc := "Context-global monotonic measure identifier (0 = OGMR_MEASURE_ID_NONE)." }

@[ogmr_spec_item abiValueId 20]
def valueIdOgmrConceptId : CValueIdSpec :=
  { name := "OgmrConceptId", underlyingType := "uint32_t", sizeBytes := 4,
    sentinelMacro := "OGMR_CONCEPT_ID_NONE",
    doc := "Context-global monotonic concept identifier (0 = OGMR_CONCEPT_ID_NONE)." }

@[ogmr_spec_item abiValueId 30]
def valueIdOgmrNodeId : CValueIdSpec :=
  { name := "OgmrNodeId", underlyingType := "uint32_t", sizeBytes := 4,
    sentinelMacro := "OGMR_NODE_ID_NONE",
    doc := "1-based local node identifier within an OgmrPattern (0 = OGMR_NODE_ID_NONE)." }

@[ogmr_spec_item abiValueId 40]
def valueIdOgmrInstanceId : CValueIdSpec :=
  { name := "OgmrInstanceId", underlyingType := "uint32_t", sizeBytes := 4,
    sentinelMacro := "OGMR_INSTANCE_ID_NONE",
    doc := "1-based local instance identifier within an OgmrGraphBuilder (0 = OGMR_INSTANCE_ID_NONE)." }

@[ogmr_spec_item abiValueId 50]
def valueIdOgmrChannelId : CValueIdSpec :=
  { name := "OgmrChannelId", underlyingType := "uint64_t", sizeBytes := 8,
    sentinelMacro := "OGMR_CHANNEL_ID_NONE",
    doc := "1-based monotonic per-Execution channel correlation key (0 = OGMR_CHANNEL_ID_NONE)." }

/-! ## 2. Header Conventions, General ABI Contracts, Allocator Rules & Tier-2 -> Tier-3 Mechanical Projections -/

def tcbAbi3A : BackingRef :=
  .tcb .gate3aC11Abi "C11 macro, enum and layout assertions plus typed export and callback signature checks"

def tcbHostGuard : BackingRef :=
  .tcb .gate4Conformance "Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling"

def tcbUtf8View : BackingRef :=
  .tcb .gate4Conformance "UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check"

def tcbRefcountSafe : BackingRef :=
  .tcb .gate4Conformance "NULL-safe AddRef/Release no-ops and order-independent atomic reference counting"

def tcbScopePtr : BackingRef :=
  .tcb .gate4Conformance "Stack-frame C pointer lifetime enforcement for scoped callback contexts"

def tcbCallbackStack : BackingRef :=
  .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit"

def tcbJsonHost : BackingRef :=
  .tcb .gate4Conformance "Host JSON syntax parsing, schema checking, and OgmrContext-allocated serialization via OgmrStringSinkFn"

def tcbReadOnlyQuery : BackingRef :=
  .tcb .gate4Conformance "Read-only query bounds checks and borrowed view lifetime tied to owning immutable handle"

def tcbAllocator : BackingRef :=
  .tcb .gate4Conformance "Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime"

@[ogmr_spec_item abiHeaderConvention 10]
def headerConvVersionMacros : CContractItem :=
  { key := "versionMacros",
    title := "Version Macros",
    doc := s!"`OGMR_VERSION_MAJOR = {versionMajor}` and `OGMR_VERSION_MINOR = {versionMinor}` are locked by C11 `_Static_assert` to spec baseline `v{specVersionString}`. `OGMR_VERSION_PATCH` is an independent 12-bit (`0..4095`) native patch counter starting at `0` (emitted from Tier 3 `AbiSpec.nativeVersionPatch` into `ogmr.h`). It advances for bug fixes and optimizations without modifying `formalRev`, Tiers 0-2 proofs, or `spec/*.md`.",
    backing := [tcbAbi3A] }

@[ogmr_spec_item abiHeaderConvention 20]
def headerConvLinkageAndCallConv : CContractItem :=
  { key := "linkageAndCallConv",
    title := "Linkage & Calling Convention",
    doc := "Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`.",
    backing := [tcbAbi3A] }

@[ogmr_spec_item abiHeaderConvention 30]
def headerConvScalarSentinels : CContractItem :=
  { key := "scalarSentinels",
    title := "Scalar Sentinels",
    doc := "`OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`; all five value ID types use `0` (`OGMR_*_ID_NONE`) as their absence sentinel (`OgmrChannelId` is 64-bit `uint64_t`).",
    backing := [tcbAbi3A] }

@[ogmr_spec_item abiGeneralContract 10]
def contractOutputClearing : CContractItem :=
  { key := "outputClearing",
    title := "Output-Pointer Entry Clearing",
    doc := "Every function accepting a non-NULL output handle, value ID, or output struct pointer (`out*`, including `*Info`, `OgmrConversionRoute`, and `OgmrJsonError`) clears or zero-initializes it on entry (`NULL`, `0` / `OGMR_*_ID_NONE`, or all-zero fields) before validating other arguments.",
    backing := [.tcb .gate4Conformance "Output-pointer clearing to NULL / 0 / zero-initialized struct on function entry"] }

@[ogmr_spec_item abiGeneralContract 20]
def contractNullSafeRelease : CContractItem :=
  { key := "nullSafeRelease",
    title := "NULL-Safe AddRef/Release & Order Independence",
    doc := "All `ogmr*AddRef` and `ogmr*Release` functions accept `NULL` as a safe no-op. Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrPattern`, `OgmrGraph`, `OgmrAdapter`) use internal atomic reference counting, are retained internally by dependent objects, and may be released in any order.",
    backing := [tcbRefcountSafe] }

@[ogmr_spec_item abiGeneralContract 30]
def contractLocusAlignment : CContractItem :=
  { key := "locusAlignment",
    title := "16-Byte Locus Alignment",
    doc := "Every non-empty `OgmrBytesView.data` passed by Core to an Adapter callback is aligned to at least `max(16, alignof(max_align_t))` bytes (16 bytes on 64-bit platforms; `data == NULL` when `size == 0`). This satisfies C11 alignment requirements for standard-layout structs; host code remains responsible for effective-type, representation, and lifetime rules.",
    backing := [.tcb .gate4Conformance "Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices"] }

@[ogmr_spec_item abiGeneralContract 40]
def contractCountBeforePtr : CContractItem :=
  { key := "countBeforePtr",
    title := "Count-Before-Pointer Spans",
    doc := "All array spans follow the count-before-pointer convention (`count`, `ptr`), requiring `count == 0 || ptr != NULL`.",
    backing := [.tcb .gate4Conformance "Count-before-pointer span validation (count == 0 || ptr != NULL)"] }

@[ogmr_spec_item abiGeneralContract 50]
def contractConcurrency : CContractItem :=
  { key := "concurrency",
    title := "Concurrency & Thread-Safety Model",
    doc := "Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrPattern`, `OgmrGraph`, `OgmrAdapter`) are thread-safe for concurrent reads without external locks (`OgmrAdapter` is stateless; world userdata is supplied per Step/Cancel call). Single-owner mutable builders (`OgmrLexiconBuilder`, `OgmrPatternBuilder`, `OgmrGraphBuilder`, `OgmrAdapterBuilder`) and each `OgmrExecution` require external synchronization if accessed across threads. World `void* userdata` passed to `ogmrExecutionStep` or `ogmrExecutionCancel` need only remain valid for the duration of that single call.",
    backing := [.tcb .gate4Conformance "Host memory allocator & thread-safe immutable handle sharing"] }

@[ogmr_spec_item abiGeneralContract 60]
def contractBorrowedViews : CContractItem :=
  { key := "borrowedViews",
    title := "Borrowed Query & Sink View Lifetimes",
    doc := "Read-only query outputs (`*Info` structs containing `OgmrStringView`, `const OgmrMeasureId*`, `const OgmrParamDesc*`, or `const double*`) perform no heap allocation and remain valid and thread-safe while the queried `OgmrLexicon` or `OgmrPattern` handle stays alive. Callback payload pointers and their embedded views (`inLocus`, `outLocus`, `params`, `entries`) are borrowed only for the duration of the enclosing callback. UTF-8 slices passed to `OgmrStringSinkFn` by `ogmrLexiconDumpJson` or `ogmrPatternDumpJson` are valid only during that synchronous callback and are freed via the `OgmrContext` allocator before return.",
    backing := [tcbReadOnlyQuery, tcbJsonHost] }

@[ogmr_spec_item abiGeneralContract 70]
def contractCompileTimeExactness : CContractItem :=
  { key := "compileTimeExactness",
    title := "Compile-Time Exact Validation & Single-Rounding Materialization",
    doc := "Build-time validation and compilation (`ogmrLexiconBuilderBuild`, `ogmrPatternBuilderBuild`, `ogmrPatternBuilderBuildGraph`, `ogmrGraphBuilderBuild`) run in exact rational arithmetic over the supplied IEEE-754 inputs. This covers sub-Markovian weight sums, no-arbitrage cycle checks, canonical APSP routes, parallel infinite-edge merging, zero-latency cycle contraction, and topology bandwidth solving. Finite positive `topologyBandwidth` values are materialized with a single round-to-nearest-even conversion clamped to `[DBL_TRUE_MIN, DBL_MAX]`.",
    backing := [.tcb .gate4Conformance "Exact rational build-time validation, APSP, topology bandwidth solver, and single-rounding binary64 materialization"] }

@[ogmr_spec_item abiGeneralContract 80]
def contractRuntimeBinary64Boundary : CContractItem :=
  { key := "runtimeBinary64Boundary",
    title := "Runtime IEEE-754 Binary64 ABI Boundary & Non-Creation",
    doc := "Each `ogmrExecutionStep` terminates in bounded work (capped by `maxActivationsPerStep` and finite graph size), never creates measure, and commits post-callback state with zero heap allocation. Downward-safe internal debits ensure total flows, consumptions, matches, residuals, and dissipations never exceed supplied measure. At the callback boundary, `budget` reports the downward-safe post-`FLOW` budget (capped at `DBL_MAX`) on `OUT(concept)`, coalesced or discrete dissipation on `OUT(NONE)`, and the `inChannelStep` cap (`0.0` at `dTau == 0.0`, else `B_eff * dTau`, or `+INFINITY` when unbounded and `dTau > 0.0`) on `IN`. Sink overflows above `DBL_MAX` drain in `DBL_MAX` chunks plus a residual callback, capped at `20` callbacks per sink per step and saturating above `16 * DBL_MAX`. Payouts with `budget <= DBL_MAX` may round downward by `< 1 ULP` without dropping overflow, and sub-`DBL_TRUE_MIN` boundary amounts round downward without altering internal routing. All `double` inputs are evaluated at their exact IEEE-754 binary64 values.",
    backing := [.tcb .gate4Conformance "Runtime binary64 ABI boundary: bounded termination, strict non-creation, downward-safe budget/dTau projection, zero-allocation post-callback commit, <=20-callback overflow saturation, and <1 ULP callback quantization"] }

@[ogmr_spec_item abiGeneralContract 90]
def contractRuntimePrecisionAndDecay : CContractItem :=
  { key := "runtimePrecisionAndDecay",
    title := "Runtime Fixed-Width Precision & Analytical LIF Decay",
    doc := "Runtime numerical arithmetic uses fixed-width, heap-free representations. Core reserves fallible staging storage before callback settlement and commits the resulting state without heap allocation (matching the `OUT_OF_MEMORY` contract). Within its representable domain, node accumulators, channel queues, and persistent buffers conserve remainders without creating measure or dropping positive balances as dust. For LIF nodes with `leak > 0.0`, native runtimes evaluate analytical exponential decay `exp(-leak * dTau)`, whereas the Lean 4 reference model uses rational Pade `[0/3]` decay. Near-threshold firing differences between these two decay formulas and out-of-domain precision edges (such as deep cancellation or non-dyadic reconvergence) are explicit host-runtime TCB boundaries kept downward-safe against measure creation. Fixed-width runtime arithmetic operates over a bounded relative exponent window; ultra-sparse sub-window remainders beyond that dynamic range remain conservatively buffered for subsequent-tick drain, preserving strict non-creation and causal capacity (with bounded downward-safe rounding on sub-window complements and remainders rather than unbounded exact-rational conservation).",
    backing := [.tcb .gate4Conformance "Fixed-width heap-free runtime arithmetic with pre-reserved fallible staging and zero-allocation post-callback commit, conservative remainder conservation, analytical exponential LIF decay vs rational Pade [0/3] reference, and out-of-domain conservative non-creation"] }

@[ogmr_spec_item abiAllocatorContract 10]
def allocContractAllThreeRequired : CContractItem :=
  { key := "allThreeRequired",
    doc := "When `OgmrContextDesc.allocator` is non-NULL, all three callbacks (`allocate`, `reallocate`, `deallocate`) MUST be non-NULL; otherwise `ogmrContextCreate` returns `OGMR_STATUS_INVALID_ARGUMENT`.",
    backing := [tcbAllocator] }

@[ogmr_spec_item abiAllocatorContract 20]
def allocContractPowerOfTwoAlign : CContractItem :=
  { key := "powerOfTwoAlign",
    doc := "Core always passes a non-zero power-of-2 `alignment`; `size` is NOT required to be a multiple of `alignment`.",
    backing := [tcbAllocator] }

@[ogmr_spec_item abiAllocatorContract 30]
def allocContractNonZeroAndFailure : CContractItem :=
  { key := "nonZeroAndFailure",
    doc := "`allocate` and `reallocate` are never called with `size == 0` or `newSize == 0`. `reallocate` receives a non-NULL `ptr` with its original `(oldSize, alignment)` and MUST leave `ptr` untouched if it returns `NULL`. `deallocate` is never called with `NULL`.",
    backing := [tcbAllocator] }

@[ogmr_spec_item abiAllocatorContract 40]
def allocContractUserdataLifetime : CContractItem :=
  { key := "userdataLifetime",
    doc := "`allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Pattern, Graph, Adapter, Builder, and Execution derived from it (including temporary JSON parse/dump buffers).",
    backing := [tcbAllocator] }

/-- Exhaustive mechanical bijection mapping Tier-2 `ScopedAction` constructors to C11 export names. -/
def scopedActionToCFunc : ScopedAction → String
  | .openSetBandwidth => "ogmrChannelOpenContextSetBandwidth"
  | .openSetOutLocus  => "ogmrChannelOpenContextSetOutLocus"
  | .openClose        => "ogmrChannelOpenContextClose"
  | .inSupply         => "ogmrInChannelContextSupply"
  | .inSetOutLocus    => "ogmrInChannelContextSetOutLocus"
  | .inClose          => "ogmrInChannelContextClose"
  | .outConsume       => "ogmrOutChannelContextConsume"
  | .outAddMatch      => "ogmrOutChannelContextAddMatch"
  | .outSetOutLocus   => "ogmrOutChannelContextSetOutLocus"
  | .outClose         => "ogmrOutChannelContextClose"
  | .locusWrite       => "ogmrLocusSinkWrite"

/-- Exhaustive C11 projection for the `OUT(NONE)` column of `scopedContextMatrix`:
    projects the C11 `NULL`-context contract for `OgmrOutChannelContext` actions on `OUT(NONE)`. -/
def scopedActionOutNoneC (fallback : String) : ScopedAction → String
  | .openSetBandwidth => fallback
  | .openSetOutLocus  => fallback
  | .openClose        => fallback
  | .inSupply         => fallback
  | .inSetOutLocus    => fallback
  | .inClose          => fallback
  | .outConsume       => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle)"
  | .outAddMatch      => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle)"
  | .outSetOutLocus   => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle)"
  | .outClose         => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle)"
  | .locusWrite       => fallback

/-- Mechanically projected C11 scoped callback validity matrix derived directly from Tier 2
    `OGMR.Interface.Spec.abstractScopedMatrix` (preserving exact keys, cells, and `BackingRef`s,
    with C11 `NULL`-context projection for `OgmrOutChannelContext` actions on `OUT(NONE)`). -/
@[ogmr_spec_list abiScopedAction 10]
def scopedContextMatrix : List CScopedMatrixRow :=
  OGMR.Interface.Spec.abstractScopedMatrix.map fun r =>
    { key          := r.key
    , scopedAction := r.scopedAction
    , funcName     := scopedActionToCFunc r.scopedAction
    , inCh         := r.inCh
    , outConcept   := r.outConcept
    , outNone      := scopedActionOutNoneC r.outNone r.scopedAction
    , outOfScope   := r.outOfScope
    , backing      := r.backing }

def diagCodeToC : Option DiagnosticCode → String × Nat
  | none                     => ("OGMR_DIAGNOSTIC_CODE_NONE", 0)
  | some .bandwidthClamped   => ("OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED", 1)
  | some .suppliedClamped    => ("OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED", 2)
  | some .consumedClamped    => ("OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED", 3)
  | some .matchGainClamped   => ("OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED", 4)
  | some .activationLimitHit => ("OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", 5)

/-- Exhaustive C11 projection for the `source` column of `clampingFirewallTable`:
    specializes the abstract `AddMatch` label to `ogmrOutChannelContextAddMatch` on Tier 3. -/
def firewallSourceC (fallback : String) : OGMR.DiagnosticCode → String
  | .bandwidthClamped   => fallback
  | .suppliedClamped    => fallback
  | .consumedClamped    => fallback
  | .matchGainClamped   => "Cumulative per-step `ogmrOutChannelContextAddMatch` gains"
  | .activationLimitHit => fallback

/-- Mechanically projected C11 IEEE-754 sanitization & diagnostic firewall table derived directly
    from Tier 2 `OGMR.Interface.Spec.abstractSanitizationFirewall` + `diagCodeToC`. -/
@[ogmr_spec_list abiFirewall 10]
def clampingFirewallTable : List CFirewallRow :=
  OGMR.Interface.Spec.abstractSanitizationFirewall.map fun r =>
    { key          := r.key
    , source       := firewallSourceC r.source r.diagCode
    , invalidInput := r.invalidInput
    , coreAction   := r.coreAction
    , diagCode     := r.diagCode
    , cDiagName    := (diagCodeToC (some r.diagCode)).1
    , backing      := r.backing }

/-! ## 3. Authoritative Enumerations (8 Individual `@[ogmr_spec_item abiEnum]` Defs) -/

@[ogmr_spec_item abiEnum 10]
def enumOgmrStatus : CEnumSpec :=
  { name := "OgmrStatus"
  , role := .status
  , doc := "Uniform C11 status codes across authoring, JSON interchange, read-only query, scoped callback, and execution APIs."
  , items := [
      { name := "OGMR_STATUS_OK",                value := 0,          doc := "Operation succeeded." },
      { name := "OGMR_STATUS_INVALID_ARGUMENT",  value := 1,          doc := "NULL required pointer, empty name, NaN/invalid float, invalid range/whitelist/arity, out-of-bounds index, bandwidth < 0.0, negative/non-finite dTau, cross-Context asset or live foreign callback token, or 0 sentinel ID." },
      { name := "OGMR_STATUS_INVALID_STATE",     value := 2,          doc := "Expired callback token (regardless of former Context) or terminal Execution (FINISHED/CANCELLED)." },
      { name := "OGMR_STATUS_VALIDATION_FAILED", value := 3,          doc := "Lexicon arbitrage cycle, sub-Markov weight sum > 1, unreachable measure conversion, non-contractive zero-latency cycle, missing automatic IN entry, missing required Adapter callback, or malformed/invalid JSON payload." },
      { name := "OGMR_STATUS_ALREADY_EXISTS",    value := 4,          doc := "Duplicate measure/concept name within a Lexicon namespace or conflicting distinct-ID name collision during atomic Import." },
      { name := "OGMR_STATUS_REENTRANT_CALL",    value := 5,          doc := "Execution call targeting an Execution executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder." },
      { name := "OGMR_STATUS_NOT_FOUND",         value := 6,          doc := "Unknown non-zero measure/concept/node/instance ID or absent symbol name in read-only lookup queries." },
      { name := "OGMR_STATUS_OUT_OF_MEMORY",     value := 7,          doc := "Memory allocation failed (allocator returned NULL)." },
      { name := "OGMR_STATUS_FORCE32",           value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 20]
def enumOgmrExitKind : CEnumSpec :=
  { name := "OgmrExitKind"
  , doc := "Outgoing edge exit discipline on pattern channels and graph composition channels."
  , items := [
      { name := "OGMR_EXIT_KIND_NONE",    value := 0,          doc := "Outgoing edge from an internal node without a concept (conceptId == 0)." },
      { name := "OGMR_EXIT_KIND_FLOW",    value := 1,          doc := "Static pre-split FLOW edge from a world-action node (conceptId != 0), sliced from dq (capped by Q and remaining per-tick B_eff * dTau)." },
      { name := "OGMR_EXIT_KIND_MATCH",   value := 2,          doc := "Objective contact/target coupling MATCH edge from a world-action node." },
      { name := "OGMR_EXIT_KIND_REST",    value := 3,          doc := "Residual complement REST edge from a world-action node." },
      { name := "OGMR_EXIT_KIND_FORCE32", value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 30]
def enumOgmrStepMode : CEnumSpec :=
  { name := "OgmrStepMode"
  , doc := "Intra-step LIF threshold-crossing timing mode."
  , items := [
      { name := "OGMR_STEP_MODE_FIXED",         value := 0,          doc := "Single-step Refill-Then-Slice execution with uniform start-of-step LIF decay." },
      { name := "OGMR_STEP_MODE_EXACT_SUBSTEP", value := 1,          doc := "Splits intra-step LIF threshold crossings at tau0 and propagates remaining step time (dTau - tau0) downstream (exact linear crossing for leak == 0.0; analytical exponential crossing for leak > 0.0)." },
      { name := "OGMR_STEP_MODE_FORCE32",       value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 40]
def enumOgmrExecutionState : CEnumSpec :=
  { name := "OgmrExecutionState"
  , doc := "Lifecycle state of an OgmrExecution (0 = FINISHED for zero-initialized safety)."
  , items := [
      { name := "OGMR_EXECUTION_STATE_FINISHED",  value := 0,          doc := "Naturally drained terminal state with no remaining buffered or in-flight measure (also returned for NULL)." },
      { name := "OGMR_EXECUTION_STATE_ACTIVE",    value := 1,          doc := "Live execution accepting ogmrExecutionStep and ogmrExecutionCancel." },
      { name := "OGMR_EXECUTION_STATE_CANCELLED", value := 2,          doc := "Explicitly cancelled via ogmrExecutionCancel." },
      { name := "OGMR_EXECUTION_STATE_FORCE32",   value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 50]
def enumOgmrFlowKind : CEnumSpec :=
  { name := "OgmrFlowKind"
  , doc := "Graph-derived delivery regime reported to outChannelOpen for OUT(concept) channels."
  , items := [
      { name := "OGMR_FLOW_KIND_CONTINUOUS", value := 0,          doc := "Continuous stream arriving from an IN entry, finite-bandwidth internal pipe, or streaming FLOW exit." },
      { name := "OGMR_FLOW_KIND_PULSE",      value := 1,          doc := "Discrete quantum arriving from a .lif threshold firing or an unsealing OUT channel close." },
      { name := "OGMR_FLOW_KIND_FORCE32",    value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 60]
def enumOgmrCloseReason : CEnumSpec :=
  { name := "OgmrCloseReason"
  , doc := "Cause reported in inChannelClose / outChannelClose for every opened boundary channel teardown."
  , items := [
      { name := "OGMR_CLOSE_REASON_DEPLETED",  value := 0,          doc := "Natural measure depletion, instantaneous pulse settlement, or quiescent Execution drain." },
      { name := "OGMR_CLOSE_REASON_BY_WORLD",  value := 1,          doc := "Explicitly closed by Adapter via ogmrChannelOpenContextClose, ogmrInChannelContextClose, or ogmrOutChannelContextClose (in outChannelStream)." },
      { name := "OGMR_CLOSE_REASON_CANCELLED", value := 2,          doc := "Host invoked ogmrExecutionCancel." },
      { name := "OGMR_CLOSE_REASON_FORCE32",   value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 70]
def enumOgmrDiagnosticCode : CEnumSpec :=
  { name := "OgmrDiagnosticCode"
  , role := .diagnosticCode
  , doc := "Runtime clamping and activation-budget diagnostic codes."
  , items := [
      { name := "OGMR_DIAGNOSTIC_CODE_NONE",                 value := 0,          doc := "Sentinel / no diagnostic." },
      { name := "OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED",    value := 1,          doc := "inChannelOpen or outChannelOpen bandwidth was NaN, -INFINITY, or < 0.0; clamped to 0.0 (sealed hold)." },
      { name := "OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED",     value := 2,          doc := "inChannelStep supplied amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]." },
      { name := "OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED",     value := 3,          doc := "outChannelPulse or outChannelStream consumed amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]." },
      { name := "OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED",   value := 4,          doc := "Sum of step ogmrOutChannelContextAddMatch gains exceeded 1.0; normalized proportionally preserving pairwise ratios." },
      { name := "OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", value := 5,          doc := "Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work preserved for next step." },
      { name := "OGMR_DIAGNOSTIC_CODE_FORCE32",              value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 80]
def enumOgmrJsonErrorCode : CEnumSpec :=
  { name := "OgmrJsonErrorCode"
  , doc := "Structured error codes reported in OgmrJsonError by builder LoadJson operations."
  , items := [
      { name := "OGMR_JSON_ERROR_NONE",               value := 0,          doc := "No error (zero-initialized sentinel)." },
      { name := "OGMR_JSON_ERROR_SYNTAX",             value := 1,          doc := "RFC-8259 lexical or syntactic JSON parse error." },
      { name := "OGMR_JSON_ERROR_SCHEMA_TYPE",        value := 2,          doc := "JSON value has an unexpected structural or primitive type." },
      { name := "OGMR_JSON_ERROR_MISSING_FIELD",      value := 3,          doc := "Required JSON object field or non-inheritable measure/parameter is missing." },
      { name := "OGMR_JSON_ERROR_UNKNOWN_FIELD",      value := 4,          doc := "Unrecognized JSON object field or unknown named concept parameter." },
      { name := "OGMR_JSON_ERROR_UNRESOLVED_REF",     value := 5,          doc := "Unknown measure, concept, pattern, instance, or node index/name reference." },
      { name := "OGMR_JSON_ERROR_DUPLICATE_NAME",     value := 6,          doc := "Duplicate measure, concept, whitelist entry, parameter, local node, or instance name." },
      { name := "OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE", value := 7,          doc := "Empty name, invalid range, non-finite scalar, weight outside [0, 1], bandwidth < 0, or negative threshold/leak." },
      { name := "OGMR_JSON_ERROR_VALIDATION_FAILED",  value := 8,          doc := "Semantic graph/lexicon invariant violation (e.g., parameter count mismatch, incompatible exitKind, or static validation failure)." },
      { name := "OGMR_JSON_ERROR_FORCE32",            value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

/-! ## 4. Authoritative Standard-Layout Structs (29 Individual `@[ogmr_spec_item abiStruct]` Defs) -/

-- Primitives & Allocator (5)

@[ogmr_spec_item abiStruct 10]
def structBytesView : CStructSpec :=
  { name := "OgmrBytesView", doc := "Non-owning opaque byte slice representing a world locus (16-byte aligned when non-empty from Core)."
  , fields := [
      { name := "data", cType := "const void*", kind := .ptr,   doc := "Pointer to bytes (NULL permitted iff size == 0)." },
      { name := "size", cType := "size_t",      kind := .sizeT, doc := "Byte length." }
    ] }

@[ogmr_spec_item abiStruct 20]
def structStringView : CStructSpec :=
  { name := "OgmrStringView", doc := "Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings)."
  , fields := [
      { name := "data",   cType := "const char*", kind := .ptr,   doc := "UTF-8 byte pointer (NULL permitted iff length == 0)." },
      { name := "length", cType := "size_t",      kind := .sizeT, doc := "UTF-8 byte count (not codepoints) or OGMR_STRLEN." }
    ] }

@[ogmr_spec_item abiStruct 30]
def structRange : CStructSpec :=
  { name := "OgmrRange", doc := "Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints."
  , fields := [
      { name := "min", cType := "double", kind := .f64, doc := "Lower bound (not NaN, not +INFINITY, min <= max)." },
      { name := "max", cType := "double", kind := .f64, doc := "Upper bound (not NaN, not -INFINITY, min <= max)." }
    ] }

@[ogmr_spec_item abiStruct 40]
def structAllocator : CStructSpec :=
  { name := "OgmrAllocator", doc := "Optional custom aligned memory allocator (copied by value into OgmrContext)."
  , fields := [
      { name := "userdata",   cType := "void*",            kind := .ptr, doc := "Opaque allocator context (must outlive OgmrContext and all derived objects)." },
      { name := "allocate",   cType := "OgmrAllocateFn",   kind := .ptr, doc := "Required aligned allocation callback." },
      { name := "reallocate", cType := "OgmrReallocateFn", kind := .ptr, doc := "Required aligned reallocation callback." },
      { name := "deallocate", cType := "OgmrDeallocateFn", kind := .ptr, doc := "Required aligned deallocation callback." }
    ] }

@[ogmr_spec_item abiStruct 50]
def structContextDesc : CStructSpec :=
  { name := "OgmrContextDesc", doc := "Engine-level step-activation budget and numerical precision configuration (zero-init uses safe defaults)."
  , fields := [
      { name := "allocator",             cType := "const OgmrAllocator*", kind := .ptr, doc := "Custom allocator or NULL for standard system heap." },
      { name := "maxActivationsPerStep", cType := "uint32_t",             kind := .u32, doc := "Synchronous cascade/LIF activation cap per step (0 = default 65536)." },
      { name := "quantumEpsilon",        cType := "double",               kind := .f64, doc := "Dimensionless relative dust ratio (<0/NaN/Inf invalid; 0.0 = default 1e-9)." }
    ] }

-- Authoring Inputs (*Desc) & JSON Helpers (8)

@[ogmr_spec_item abiStruct 60]
def structParamDesc : CStructSpec :=
  { name := "OgmrParamDesc", doc := "Concept parameter descriptor with optional UTF-8 name and closed clamp interval."
  , fields := [
      { name := "name",  cType := "OgmrStringView", kind := .stringView, doc := "Optional UTF-8 parameter name (empty = positional only; non-empty names must be unique within a Concept)." },
      { name := "range", cType := "OgmrRange",      kind := .range,      doc := "Validated closed parameter clamp interval [min, max]." }
    ] }

@[ogmr_spec_item abiStruct 70]
def structConceptDesc : CStructSpec :=
  { name := "OgmrConceptDesc", doc := "Lexicon concept descriptor with static measure whitelist and parameter specs."
  , fields := [
      { name := "name",                cType := "OgmrStringView",       kind := .stringView, doc := "Required non-empty UTF-8 concept name unique within the Concept namespace." },
      { name := "allowedMeasureCount", cType := "uint32_t",             kind := .u32,        doc := "Measure whitelist count (0 = accept any measure; 1 = unique bound measure with auto-inherit; >=2 = explicit whitelist)." },
      { name := "paramCount",          cType := "uint32_t",             kind := .u32,        doc := "Concept parameter arity." },
      { name := "allowedMeasures",     cType := "const OgmrMeasureId*", kind := .ptr,        doc := "Distinct registered non-zero measure IDs (count-before-pointer; NULL allowed iff allowedMeasureCount == 0)." },
      { name := "params",              cType := "const OgmrParamDesc*", kind := .ptr,        doc := "Parameter descriptors (count-before-pointer; NULL allowed iff paramCount == 0)." }
    ] }

@[ogmr_spec_item abiStruct 80]
def structNodeDesc : CStructSpec :=
  { name := "OgmrNodeDesc", doc := "Pattern node descriptor."
  , fields := [
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32, doc := "0 = auto-inherit when concept has exactly 1 allowed measure; otherwise explicit registered measure ID satisfying concept whitelist." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32, doc := "0 = internal node (becomes an automatic IN entry in OgmrGraph iff total in-degree is 0); non-zero = OUT(concept) action node." },
      { name := "threshold",  cType := "double",        kind := .f64, doc := "Finite LIF threshold >= 0.0." },
      { name := "leak",       cType := "double",        kind := .f64, doc := "Finite LIF leak rate >= 0.0 (permitted > 0.0 when threshold == 0.0; ignored on lowering)." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32, doc := "Must equal 0 if conceptId == 0, else concept.paramCount." },
      { name := "params",     cType := "const double*", kind := .ptr, doc := "Finite parameter values clamped to concept.params[i].range during compilation." }
    ] }

@[ogmr_spec_item abiStruct 90]
def structChannelDesc : CStructSpec :=
  { name := "OgmrChannelDesc", doc := "Directed internal channel descriptor connecting two nodes in a Pattern."
  , fields := [
      { name := "fromNodeId", cType := "OgmrNodeId",   kind := .u32,    doc := "1-based source node ID (must != 0)." },
      { name := "toNodeId",   cType := "OgmrNodeId",   kind := .u32,    doc := "1-based target node ID (must != 0)." },
      { name := "exitKind",   cType := "OgmrExitKind", kind := .enum32, doc := "NONE for internal source; FLOW, MATCH, or REST for concept source." },
      { name := "weight",     cType := "double",       kind := .f64,    doc := "Finite sub-Markovian weight in [0.0, 1.0]." },
      { name := "bandwidth",  cType := "double",       kind := .f64,    doc := "Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote infinite bandwidth)." }
    ] }

@[ogmr_spec_item abiStruct 100]
def structGraphChannelDesc : CStructSpec :=
  { name := "OgmrGraphChannelDesc", doc := "Inter-instance internal channel descriptor for OgmrGraphBuilder."
  , fields := [
      { name := "fromInstanceId", cType := "OgmrInstanceId", kind := .u32,    doc := "1-based source instance ID (must != 0)." },
      { name := "fromNodeId",     cType := "OgmrNodeId",     kind := .u32,    doc := "1-based source node ID within source Pattern (must != 0)." },
      { name := "exitKind",       cType := "OgmrExitKind",   kind := .enum32, doc := "Validated against source node conceptId." },
      { name := "toInstanceId",   cType := "OgmrInstanceId", kind := .u32,    doc := "1-based target instance ID (must != 0)." },
      { name := "toNodeId",       cType := "OgmrNodeId",     kind := .u32,    doc := "1-based target node ID within target Pattern (must != 0)." },
      { name := "weight",         cType := "double",         kind := .f64,    doc := "Finite sub-Markovian weight in [0.0, 1.0]." },
      { name := "bandwidth",      cType := "double",         kind := .f64,    doc := "Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote infinite bandwidth)." }
    ] }

@[ogmr_spec_item abiStruct 110]
def structNamedPattern : CStructSpec :=
  { name := "OgmrNamedPattern", doc := "Named compiled Pattern entry supplied to ogmrGraphBuilderLoadJson."
  , fields := [
      { name := "name",    cType := "OgmrStringView", kind := .stringView, doc := "Required non-empty unique UTF-8 pattern identifier referenced by graph JSON instances." },
      { name := "pattern", cType := "OgmrPattern",    kind := .ptr,        doc := "Required non-NULL compiled OgmrPattern handle from the same OgmrContext." }
    ] }

@[ogmr_spec_item abiStruct 120]
def structJsonError : CStructSpec :=
  { name := "OgmrJsonError", doc := "Pure-value JSON parse/validation diagnostic output."
  , fields := [
      { name := "byteOffset", cType := "size_t",            kind := .sizeT,  doc := "0-based UTF-8 byte offset of the failure in the JSON input (0 if unavailable)." },
      { name := "line",       cType := "uint32_t",          kind := .u32,    doc := "1-based source line number (0 if unavailable)." },
      { name := "column",     cType := "uint32_t",          kind := .u32,    doc := "1-based source column number (0 if unavailable)." },
      { name := "code",       cType := "OgmrJsonErrorCode", kind := .enum32, doc := "Structured error category (OGMR_JSON_ERROR_NONE on success)." }
    ] }

@[ogmr_spec_item abiStruct 130]
def structExecutionDesc : CStructSpec :=
  { name := "OgmrExecutionDesc", doc := "Optional per-Execution configuration (Core copies *desc and any initialLocus bytes during ogmrExecutionCreate)."
  , fields := [
      { name := "initialLocus", cType := "OgmrBytesView", kind := .bytesView, doc := "Initial locus copied by Core and passed as inLocus to canonical automatic IN opens." },
      { name := "sourceTag",    cType := "uint64_t",      kind := .u64,       doc := "Opaque host owner/caster tag (0 is valid and uninterpreted by Core)." },
      { name := "stepMode",     cType := "OgmrStepMode",  kind := .enum32,    doc := "OGMR_STEP_MODE_FIXED (0) or OGMR_STEP_MODE_EXACT_SUBSTEP (1)." }
    ] }

-- Read-Only Query Outputs (*Info & ConversionRoute) (7)

@[ogmr_spec_item abiStruct 140]
def structMeasureInfo : CStructSpec :=
  { name := "OgmrMeasureInfo", doc := "Read-only measure metadata borrowed from an OgmrLexicon."
  , fields := [
      { name := "id",   cType := "OgmrMeasureId",  kind := .u32,        doc := "Context-unique measure identifier." },
      { name := "name", cType := "OgmrStringView", kind := .stringView, doc := "Borrowed UTF-8 measure name valid while the owning OgmrLexicon is alive." }
    ] }

@[ogmr_spec_item abiStruct 150]
def structConceptInfo : CStructSpec :=
  { name := "OgmrConceptInfo", doc := "Read-only concept metadata borrowed from an OgmrLexicon."
  , fields := [
      { name := "id",                  cType := "OgmrConceptId",        kind := .u32,        doc := "Context-unique concept identifier." },
      { name := "allowedMeasureCount", cType := "uint32_t",             kind := .u32,        doc := "Measure whitelist count (0 = any measure)." },
      { name := "name",                cType := "OgmrStringView",       kind := .stringView, doc := "Borrowed UTF-8 concept name valid while the owning OgmrLexicon is alive." },
      { name := "allowedMeasures",     cType := "const OgmrMeasureId*", kind := .ptr,        doc := "Borrowed whitelist array (NULL when allowedMeasureCount == 0)." },
      { name := "paramCount",          cType := "uint32_t",             kind := .u32,        doc := "Concept parameter arity." },
      { name := "params",              cType := "const OgmrParamDesc*", kind := .ptr,        doc := "Borrowed parameter descriptor array (NULL when paramCount == 0)." }
    ] }

@[ogmr_spec_item abiStruct 160]
def structConversionInfo : CStructSpec :=
  { name := "OgmrConversionInfo", doc := "Read-only raw directed conversion edge metadata from an OgmrLexicon."
  , fields := [
      { name := "fromMeasureId", cType := "OgmrMeasureId", kind := .u32, doc := "Source measure identifier." },
      { name := "toMeasureId",   cType := "OgmrMeasureId", kind := .u32, doc := "Target measure identifier." },
      { name := "rate",          cType := "double",        kind := .f64, doc := "Direct conversion rate (> 0.0)." },
      { name := "loss",          cType := "double",        kind := .f64, doc := "Direct fractional conversion waste in [0.0, 1.0)." }
    ] }

@[ogmr_spec_item abiStruct 170]
def structConversionRoute : CStructSpec :=
  { name := "OgmrConversionRoute", doc := "Compiled canonical optimal all-pairs conversion route summary."
  , fields := [
      { name := "reachable", cType := "OgmrBool", kind := .u32, doc := "OGMR_TRUE if a directed path exists from fromId to toId, else OGMR_FALSE." },
      { name := "hops",      cType := "uint32_t", kind := .u32, doc := "Minimum-hop count along the canonical optimal route (0 for self-route or unreachable)." },
      { name := "rate",      cType := "double",   kind := .f64, doc := "Cumulative optimal conversion rate product (1.0 for self-route; 0.0 if unreachable)." },
      { name := "retention", cType := "double",   kind := .f64, doc := "Cumulative retention product prod(1 - loss) in (0.0, 1.0] (1.0 for self-route; 0.0 if unreachable)." }
    ] }

@[ogmr_spec_item abiStruct 180]
def structNodeInfo : CStructSpec :=
  { name := "OgmrNodeInfo", doc := "Read-only node metadata borrowed from an OgmrPattern."
  , fields := [
      { name := "id",         cType := "OgmrNodeId",    kind := .u32, doc := "1-based local node identifier within the Pattern." },
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32, doc := "Resolved Context-unique measure identifier." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32, doc := "0 for internal node, else Context-unique concept identifier." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32, doc := "Parameter count (0 for internal node)." },
      { name := "threshold",  cType := "double",        kind := .f64, doc := "LIF threshold >= 0.0." },
      { name := "leak",       cType := "double",        kind := .f64, doc := "LIF leak rate >= 0.0." },
      { name := "params",     cType := "const double*", kind := .ptr, doc := "Borrowed parameter array valid while the owning OgmrPattern is alive (NULL when paramCount == 0)." }
    ] }

@[ogmr_spec_item abiStruct 190]
def structChannelInfo : CStructSpec :=
  { name := "OgmrChannelInfo", doc := "Read-only internal channel metadata from an OgmrPattern."
  , fields := [
      { name := "fromNodeId", cType := "OgmrNodeId",   kind := .u32,    doc := "1-based source node identifier." },
      { name := "toNodeId",   cType := "OgmrNodeId",   kind := .u32,    doc := "1-based target node identifier." },
      { name := "exitKind",   cType := "OgmrExitKind", kind := .enum32, doc := "Exit discipline (NONE, FLOW, MATCH, or REST)." },
      { name := "weight",     cType := "double",       kind := .f64,    doc := "Sub-Markovian edge weight in [0.0, 1.0]." },
      { name := "bandwidth",  cType := "double",       kind := .f64,    doc := "Positive internal channel capacity in (0.0, +INFINITY]." }
    ] }

@[ogmr_spec_item abiStruct 200]
def structGraphEntryInfo : CStructSpec :=
  { name := "OgmrGraphEntryInfo", doc := "Read-only canonical automatic IN entry preview from a compiled OgmrGraph."
  , fields := [
      { name := "measureId",         cType := "OgmrMeasureId", kind := .u32, doc := "Context-unique measure identifier of the automatic IN entry." },
      { name := "topologyBandwidth", cType := "double",        kind := .f64, doc := "Core-derived positive transitive bottleneck bandwidth in (0.0, +INFINITY]." }
    ] }

-- Runtime Callback Payloads (9)

@[ogmr_spec_item abiStruct 210]
def structInChannelOpenInfo : CStructSpec :=
  { name := "OgmrInChannelOpenInfo", doc := "Automatic IN boundary channel opening payload delivered to optional inChannelOpen."
  , fields := [
      { name := "channelId",         cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId",         cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "topologyBandwidth", cType := "double",        kind := .f64,       doc := "Core-derived transitive downstream drain capacity in (0.0, +INFINITY]." },
      { name := "inLocus",           cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned initial Execution arrival locus (isolated from outLocus)." },
      { name := "sourceTag",         cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 220]
def structInChannelStepInfo : CStructSpec :=
  { name := "OgmrInChannelStepInfo", doc := "Continuous IN boundary supply step payload delivered to inChannelStep."
  , fields := [
      { name := "channelId", cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId", cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "dTau",      cType := "double",        kind := .f64,       doc := "Step duration in binary64 (>= 0.0)." },
      { name := "budget",    cType := "double",        kind := .f64,       doc := "Supply ceiling for this step: 0.0 when dTau == 0.0, else B_eff * dTau (+INFINITY when B_eff == +INFINITY and dTau > 0.0)." },
      { name := "inLocus",   cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned fixed initial arrival locus (never overwritten by outLocus)." },
      { name := "outLocus",  cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned persistent world-owned outLocus (tracks inLocus until set via ogmrChannelOpenContextSetOutLocus or ogmrInChannelContextSetOutLocus)." },
      { name := "sourceTag", cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 230]
def structInChannelCloseInfo : CStructSpec :=
  { name := "OgmrInChannelCloseInfo", doc := "IN boundary channel teardown payload delivered to optional inChannelClose."
  , fields := [
      { name := "channelId", cType := "OgmrChannelId",   kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId", cType := "OgmrMeasureId",   kind := .u32,       doc := "Context-unique measure ID." },
      { name := "reason",    cType := "OgmrCloseReason", kind := .enum32,    doc := "BY_WORLD or CANCELLED." },
      { name := "inLocus",   cType := "OgmrBytesView",   kind := .bytesView, doc := "16-byte aligned fixed arrival locus." },
      { name := "outLocus",  cType := "OgmrBytesView",   kind := .bytesView, doc := "16-byte aligned final persistent world-owned outLocus." },
      { name := "sourceTag", cType := "uint64_t",        kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 240]
def structOutChannelOpenInfo : CStructSpec :=
  { name := "OgmrOutChannelOpenInfo", doc := "OUT(concept) boundary channel creation payload delivered to outChannelOpen (never called for OUT(NONE))."
  , fields := [
      { name := "channelId",         cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "flowKind",          cType := "OgmrFlowKind",  kind := .enum32,    doc := "Graph-derived delivery regime: OGMR_FLOW_KIND_CONTINUOUS or OGMR_FLOW_KIND_PULSE." },
      { name := "measureId",         cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",         cType := "OgmrConceptId", kind := .u32,       doc := "Non-zero Context-unique concept ID." },
      { name := "paramCount",        cType := "uint32_t",      kind := .u32,       doc := "Clamped parameter count." },
      { name := "params",            cType := "const double*", kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "topologyBandwidth", cType := "double",        kind := .f64,       doc := "Core-derived transitive unit-consistent bottleneck capacity in [0.0, +INFINITY]." },
      { name := "inLocus",           cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned upstream arrival context locus (isolated from outLocus)." },
      { name := "sourceTag",         cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 250]
def structOutChannelPulseInfo : CStructSpec :=
  { name := "OgmrOutChannelPulseInfo", doc := "Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId == 0 denotes discrete read-only OUT(NONE) dissipation)."
  , fields := [
      { name := "channelId",  cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32,       doc := "Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for discrete read-only OUT(NONE)." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32,       doc := "Clamped parameter count (0 for OUT(NONE))." },
      { name := "params",     cType := "const double*", kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "budget",     cType := "double",        kind := .f64,       doc := "Downward-safe post-FLOW budget (1 - flowWeight) * Q for OUT(concept), or Q for discrete OUT(NONE)." },
      { name := "flowWeight", cType := "double",        kind := .f64,       doc := "Static pre-split FLOW fraction in [0.0, 1.0] (0.0 on OUT(NONE))." },
      { name := "inLocus",    cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned upstream arrival locus (never overwritten by outLocus)." },
      { name := "outLocus",   cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned persistent world-owned outLocus (equals inLocus on OUT(NONE))." },
      { name := "sourceTag",  cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 260]
def structOutChannelStreamInfo : CStructSpec :=
  { name := "OgmrOutChannelStreamInfo", doc := "Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite B_eff, or coalesced continuous OUT(NONE) when conceptId == 0)."
  , fields := [
      { name := "channelId",  cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32,       doc := "Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for continuous read-only OUT(NONE)." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32,       doc := "Clamped parameter count (0 for OUT(NONE))." },
      { name := "params",     cType := "const double*", kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "dTau",       cType := "double",        kind := .f64,       doc := "Effective step duration in binary64 (>= 0.0; remaining sub-step duration under EXACT_SUBSTEP)." },
      { name := "budget",     cType := "double",        kind := .f64,       doc := "Downward-safe post-FLOW sliced budget (1 - flowWeight) * dq (capped by Q and remaining per-tick B_eff * dTau) for OUT(concept), or coalesced dissipation for OUT(NONE)." },
      { name := "flowWeight", cType := "double",        kind := .f64,       doc := "Static pre-split FLOW fraction in [0.0, 1.0] (0.0 on OUT(NONE))." },
      { name := "inLocus",    cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned upstream arrival locus (never overwritten by outLocus)." },
      { name := "outLocus",   cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned persistent world-owned outLocus (tracks inLocus until set; equals inLocus on OUT(NONE))." },
      { name := "sourceTag",  cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 270]
def structOutChannelCloseInfo : CStructSpec :=
  { name := "OgmrOutChannelCloseInfo", doc := "OUT(concept) teardown payload delivered to outChannelClose (paired 1:1 with outChannelOpen under natural termination and cancellation; skipped on Release; never called for OUT(NONE))."
  , fields := [
      { name := "channelId",  cType := "OgmrChannelId",   kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId",  cType := "OgmrMeasureId",   kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId",   kind := .u32,       doc := "Non-zero Context-unique concept ID." },
      { name := "reason",     cType := "OgmrCloseReason", kind := .enum32,    doc := "DEPLETED, BY_WORLD, or CANCELLED." },
      { name := "paramCount", cType := "uint32_t",        kind := .u32,       doc := "Clamped parameter count." },
      { name := "params",     cType := "const double*",   kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "inLocus",    cType := "OgmrBytesView",   kind := .bytesView, doc := "16-byte aligned final upstream arrival locus." },
      { name := "outLocus",   cType := "OgmrBytesView",   kind := .bytesView, doc := "16-byte aligned final persistent world-owned outLocus." },
      { name := "sourceTag",  cType := "uint64_t",        kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 280]
def structLocusMergeEntry : CStructSpec :=
  { name := "OgmrLocusMergeEntry", doc := "Weighted locus entry passed to N-ary mergeLoci."
  , fields := [
      { name := "locus",  cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned incoming branch locus." },
      { name := "weight", cType := "double",        kind := .f64,       doc := "Unnormalized positive scalar measure weight (need not sum to 1)." }
    ] }

@[ogmr_spec_item abiStruct 290]
def structDiagnostic : CStructSpec :=
  { name := "OgmrDiagnostic", doc := "Runtime clamping and activation-budget diagnostic payload."
  , fields := [
      { name := "code",      cType := "OgmrDiagnosticCode", kind := .enum32, doc := "Diagnostic code (1..5)." },
      { name := "channelId", cType := "OgmrChannelId",      kind := .u64,    doc := "Triggering channel correlation ID (OGMR_CHANNEL_ID_NONE for ACTIVATION_LIMIT_HIT)." },
      { name := "reported",  cType := "double",             kind := .f64,    doc := "Raw Adapter submitted value, gain sum, or activation cap." },
      { name := "clamped",   cType := "double",             kind := .f64,    doc := "Clamped value applied by Core." }
    ] }

/-! ## 5. Exported C11 Functions (84 Individual `@[ogmr_spec_item abiFunction]` Defs) -/

-- 5.1 Context (3)

@[ogmr_spec_item abiFunction 10]
def fnOgmrContextCreate : CFuncSpec :=
  { name := "ogmrContextCreate", group := .context, retType := "OgmrStatus",
    params := [{ cType := "const OgmrContextDesc*", name := "desc" }, { cType := "OgmrContext*", name := "outContext" }],
    doc := "Creates a reference-counted `OgmrContext` owning allocator configuration, activation-budget and precision settings, and global Measure/Concept ID allocation.",
    preconditions := ["`outContext` MUST be non-NULL (cleared to `NULL` on entry).", "`desc` may be `NULL` (uses default system heap, `maxActivationsPerStep = 65536`, `quantumEpsilon = 1e-9`).", "If `desc->allocator` is non-NULL, all three allocator callbacks MUST be non-NULL.", "`desc->quantumEpsilon` MUST be finite and `>= 0.0` (`0.0` selects default `1e-9`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Context created with reference count 1 and written to `*outContext`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`outContext == NULL`, incomplete custom allocator, or negative/NaN/infinite `quantumEpsilon`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocator failed to allocate the context.")
    ],
    backing := [tcbAbi3A, tcbHostGuard, tcbAllocator] }

@[ogmr_spec_item abiFunction 20]
def fnOgmrContextAddRef : CFuncSpec :=
  { name := "ogmrContextAddRef", group := .context, retType := "void",
    params := [{ cType := "OgmrContext", name := "context" }],
    doc := "Atomically increments the reference count of `context` (`NULL`-safe no-op).",
    preconditions := ["`context` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 30]
def fnOgmrContextRelease : CFuncSpec :=
  { name := "ogmrContextRelease", group := .context, retType := "void",
    params := [{ cType := "OgmrContext", name := "context" }],
    doc := "Atomically decrements the reference count of `context` and destroys it at zero (`NULL`-safe no-op; dependent objects retain internal references).",
    preconditions := ["`context` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.2 LexiconBuilder (9)

@[ogmr_spec_item abiFunction 40]
def fnOgmrLexiconBuilderCreate : CFuncSpec :=
  { name := "ogmrLexiconBuilderCreate", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrContext", name := "context" }, { cType := "OgmrLexiconBuilder*", name := "outBuilder" }],
    doc := "Creates a single-owner mutable `OgmrLexiconBuilder` associated with `context`.",
    preconditions := ["`context` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 50]
def fnOgmrLexiconBuilderImport : CFuncSpec :=
  { name := "ogmrLexiconBuilderImport", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrLexicon", name := "sourceLexicon" }],
    doc := "Atomically imports all measures, concepts, and conversions from `sourceLexicon`, preserving IDs. Repeated imports of the same ID are idempotent; distinct-ID name collisions fail atomically.",
    preconditions := ["`builder` and `sourceLexicon` MUST be non-NULL and belong to the same `OgmrContext`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "All symbols and conversions merged."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, `sourceLexicon == NULL`, or cross-Context mismatch."),
      ("OGMR_STATUS_ALREADY_EXISTS", "Distinct IDs share the same name within the Measure or Concept namespace (`builder` unmodified)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (`builder` unmodified).")
    ],
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.lexiconBuilderImport_collision_iff, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 60]
def fnOgmrLexiconBuilderAddMeasure : CFuncSpec :=
  { name := "ogmrLexiconBuilderAddMeasure", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrStringView", name := "name" }, { cType := "OgmrMeasureId*", name := "outMeasureId" }],
    doc := "Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`.",
    preconditions := ["`builder` and `outMeasureId` MUST be non-NULL (`*outMeasureId` cleared to `0` on entry).", "`name` MUST be non-empty (`data != NULL`, resolved length `> 0`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Measure registered and ID written to `*outMeasureId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL handle/output or empty/invalid `name`."),
      ("OGMR_STATUS_ALREADY_EXISTS", "A measure with the same UTF-8 `name` already exists in `builder`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed or Context measure ID space (`UINT32_MAX`) exhausted.")
    ],
    backing := [.proven `OGMR.validateLexicon_sound, .proven `OGMR.lexiconBuilder_import_and_build_sound, tcbAbi3A, tcbUtf8View, tcbHostGuard] }

@[ogmr_spec_item abiFunction 70]
def fnOgmrLexiconBuilderAddConversion : CFuncSpec :=
  { name := "ogmrLexiconBuilderAddConversion", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrMeasureId", name := "fromId" }, { cType := "OgmrMeasureId", name := "toId" }, { cType := "double", name := "rate" }, { cType := "double", name := "loss" }],
    doc := "Adds a directed conversion edge `(fromId -> toId)` with conversion `rate` and fractional `loss`. Parallel edges are permitted; compilation selects the canonical optimal route.",
    preconditions := ["`builder != NULL`, `fromId != 0`, `toId != 0`.", "`rate` finite and `> 0.0`; `loss` finite and `0.0 <= loss < 1.0`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Conversion edge added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, sentinel `0` ID, or out-of-domain `rate` / `loss`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "`fromId` or `toId` is not registered in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validConvEdgeParams_iff, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 80]
def fnOgmrLexiconBuilderAddConcept : CFuncSpec :=
  { name := "ogmrLexiconBuilderAddConcept", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "const OgmrConceptDesc*", name := "desc" }, { cType := "OgmrConceptId*", name := "outConceptId" }],
    doc := "Registers a named concept in `builder` with an optional measure whitelist and validated parameter range descriptors, writing its Context-unique `OgmrConceptId`.",
    preconditions := ["`builder`, `desc`, and `outConceptId` MUST be non-NULL (`*outConceptId` cleared to `0` on entry).", "`desc->name` MUST be non-empty; `desc->allowedMeasureCount == 0 || desc->allowedMeasures != NULL`; `desc->paramCount == 0 || desc->params != NULL`.", "Every entry in `desc->allowedMeasures` MUST be non-zero, distinct, and already registered in `builder`.", "Each `desc->params[i].range` MUST satisfy `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`, and all non-empty parameter names MUST be unique within the concept."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Concept registered and ID written to `*outConceptId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, empty/invalid `name`, NULL span with non-zero count, sentinel `0` or duplicate entry in `allowedMeasures`, invalid `OgmrRange`, or duplicate non-empty parameter name."),
      ("OGMR_STATUS_NOT_FOUND", "A non-zero measure ID in `desc->allowedMeasures` is not registered in `builder`."),
      ("OGMR_STATUS_ALREADY_EXISTS", "A concept with the same UTF-8 `desc->name` already exists in `builder`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed or Context concept ID space (`UINT32_MAX`) exhausted.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validateLexicon_sound, .proven `OGMR.ParamRange.clamp_contains, tcbAbi3A, tcbUtf8View, tcbHostGuard] }

@[ogmr_spec_item abiFunction 90]
def fnOgmrLexiconBuilderLoadJson : CFuncSpec :=
  { name := "ogmrLexiconBuilderLoadJson", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "uint32_t", name := "importCount" }, { cType := "const OgmrLexicon*", name := "imports" }, { cType := "OgmrStringView", name := "json" }, { cType := "OgmrJsonError*", name := "outError" }],
    doc := "Parses and validates a Lexicon JSON document (optionally importing `imports` first) and atomically replaces `builder` on success. Leaves `builder` untouched on failure and fills `*outError`.",
    preconditions := ["`builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).", "`importCount == 0 || imports != NULL`; every `imports[i]` MUST be non-NULL and belong to the same `OgmrContext` as `builder`.", "`json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "JSON parsed, validated, and atomically loaded into `builder`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, invalid `imports` span or NULL/cross-Context import handle, or invalid `json` view (`length > 0 && data == NULL`)."),
      ("OGMR_STATUS_VALIDATION_FAILED", "JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; `builder` unmodified)."),
      ("OGMR_STATUS_ALREADY_EXISTS", "Distinct-ID name collision across `imports` (`builder` unmodified)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (`builder` unmodified).")
    ],
    backing := [.proven `OGMR.json_builder_load_atomic_sound, .proven `OGMR.lexicon_json_roundtrip_complete, .proven `OGMR.builders_clear_preserves_inv, .proven `OGMR.lexiconBuilder_import_and_build_sound, tcbAbi3A, tcbUtf8View, tcbJsonHost, tcbHostGuard] }

@[ogmr_spec_item abiFunction 100]
def fnOgmrLexiconBuilderClear : CFuncSpec :=
  { name := "ogmrLexiconBuilderClear", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }],
    doc := "Clears all staged measures, concepts, and conversions while keeping capacity and `OgmrContext` binding. Context IDs are never recycled and previously built lexicons stay unaffected.",
    preconditions := ["`builder` MUST be non-NULL."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Builder cleared for reuse."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.builders_clear_preserves_inv, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 110]
def fnOgmrLexiconBuilderBuild : CFuncSpec :=
  { name := "ogmrLexiconBuilderBuild", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrLexicon*", name := "outLexicon" }],
    doc := "Validates global no-arbitrage (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical optimal conversion routes into an immutable `OgmrLexicon`. Leaves `builder` intact.",
    preconditions := ["`builder` and `outLexicon` MUST be non-NULL (`*outLexicon` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable `OgmrLexicon` built and written to `*outLexicon`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outLexicon == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "An arbitrage cycle (`prod(rate / (1 - loss)) > 1`) exists in the conversion graph."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.theorem2_no_arbitrage_iff, .proven `OGMR.compileApsp_canonical_optimal_and_invariant, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 120]
def fnOgmrLexiconBuilderRelease : CFuncSpec :=
  { name := "ogmrLexiconBuilderRelease", group := .lexicon, retType := "void",
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }],
    doc := "Releases a single-owner mutable `OgmrLexiconBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.3 Lexicon Lifecycle, Read-Only Queries & JSON Dump (14)

@[ogmr_spec_item abiFunction 130]
def fnOgmrLexiconAddRef : CFuncSpec :=
  { name := "ogmrLexiconAddRef", group := .lexicon, retType := "void",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }],
    doc := "Atomically increments the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op).",
    preconditions := ["`lexicon` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 140]
def fnOgmrLexiconRelease : CFuncSpec :=
  { name := "ogmrLexiconRelease", group := .lexicon, retType := "void",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }],
    doc := "Atomically decrements the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Patterns, Graphs, and Builders).",
    preconditions := ["`lexicon` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 150]
def fnOgmrLexiconFindMeasure : CFuncSpec :=
  { name := "ogmrLexiconFindMeasure", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrStringView", name := "name" }, { cType := "OgmrMeasureId*", name := "outId" }],
    doc := "Looks up a measure by UTF-8 `name` in `lexicon` and writes its Context-unique `OgmrMeasureId` to `*outId`.",
    preconditions := ["`lexicon` and `outId` MUST be non-NULL (`*outId` cleared to `0` on entry).", "`name` MUST be non-empty (`data != NULL`, resolved length `> 0`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Measure found and ID written to `*outId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outId == NULL`, or empty/invalid `name`."),
      ("OGMR_STATUS_NOT_FOUND", "No measure named `name` exists in `lexicon`.")
    ],
    backing := [.proven `OGMR.validateLexicon_sound, tcbAbi3A, tcbUtf8View, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 160]
def fnOgmrLexiconFindConcept : CFuncSpec :=
  { name := "ogmrLexiconFindConcept", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrStringView", name := "name" }, { cType := "OgmrConceptId*", name := "outId" }],
    doc := "Looks up a concept by UTF-8 `name` in `lexicon` and writes its Context-unique `OgmrConceptId` to `*outId`.",
    preconditions := ["`lexicon` and `outId` MUST be non-NULL (`*outId` cleared to `0` on entry).", "`name` MUST be non-empty (`data != NULL`, resolved length `> 0`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Concept found and ID written to `*outId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outId == NULL`, or empty/invalid `name`."),
      ("OGMR_STATUS_NOT_FOUND", "No concept named `name` exists in `lexicon`.")
    ],
    backing := [.proven `OGMR.validateLexicon_sound, tcbAbi3A, tcbUtf8View, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 170]
def fnOgmrLexiconGetMeasureCount : CFuncSpec :=
  { name := "ogmrLexiconGetMeasureCount", group := .lexicon, retType := "uint32_t",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }],
    doc := "Returns the number of measures in `lexicon`, or `0` if `lexicon == NULL`.",
    preconditions := ["`lexicon` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 180]
def fnOgmrLexiconGetMeasureAt : CFuncSpec :=
  { name := "ogmrLexiconGetMeasureAt", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrMeasureInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for the `index`-th measure (0-based, ascending by `OgmrMeasureId`) into `*outInfo`. Borrowed `outInfo->name` stays valid while `lexicon` is alive.",
    preconditions := ["`lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrLexiconGetMeasureCount(lexicon)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Measure metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.lexiconBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 190]
def fnOgmrLexiconGetMeasureInfo : CFuncSpec :=
  { name := "ogmrLexiconGetMeasureInfo", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrMeasureId", name := "id" }, { cType := "OgmrMeasureInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for measure `id` into `*outInfo`. Borrowed `outInfo->name` stays valid while `lexicon` is alive.",
    preconditions := ["`lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`id != OGMR_MEASURE_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Measure metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outInfo == NULL`, or `id == OGMR_MEASURE_ID_NONE`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `id` is not present in `lexicon`.")
    ],
    backing := [.proven `OGMR.lexiconBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 200]
def fnOgmrLexiconGetConceptCount : CFuncSpec :=
  { name := "ogmrLexiconGetConceptCount", group := .lexicon, retType := "uint32_t",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }],
    doc := "Returns the number of concepts in `lexicon`, or `0` if `lexicon == NULL`.",
    preconditions := ["`lexicon` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 210]
def fnOgmrLexiconGetConceptAt : CFuncSpec :=
  { name := "ogmrLexiconGetConceptAt", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrConceptInfo*", name := "outInfo" }],
    doc := "Writes metadata for the 0-based `index`-th concept (ascending by `OgmrConceptId`) into `*outInfo`. Borrowed views (`name`, `allowedMeasures`, `params`) live as long as `lexicon`.",
    preconditions := ["`lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrLexiconGetConceptCount(lexicon)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Concept metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.lexiconBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 220]
def fnOgmrLexiconGetConceptInfo : CFuncSpec :=
  { name := "ogmrLexiconGetConceptInfo", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrConceptId", name := "id" }, { cType := "OgmrConceptInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for concept `id` into `*outInfo`. Borrowed views stay valid while `lexicon` is alive.",
    preconditions := ["`lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`id != OGMR_CONCEPT_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Concept metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outInfo == NULL`, or `id == OGMR_CONCEPT_ID_NONE`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `id` is not present in `lexicon`.")
    ],
    backing := [.proven `OGMR.lexiconBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 230]
def fnOgmrLexiconGetConversionCount : CFuncSpec :=
  { name := "ogmrLexiconGetConversionCount", group := .lexicon, retType := "uint32_t",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }],
    doc := "Returns the number of raw directed conversion edges stored in `lexicon`, or `0` if `lexicon == NULL`.",
    preconditions := ["`lexicon` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 240]
def fnOgmrLexiconGetConversionAt : CFuncSpec :=
  { name := "ogmrLexiconGetConversionAt", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrConversionInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for the `index`-th raw conversion edge (0-based) into `*outInfo`.",
    preconditions := ["`lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrLexiconGetConversionCount(lexicon)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Conversion edge metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.lexiconBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 250]
def fnOgmrLexiconGetConversionRoute : CFuncSpec :=
  { name := "ogmrLexiconGetConversionRoute", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrMeasureId", name := "fromId" }, { cType := "OgmrMeasureId", name := "toId" }, { cType := "OgmrConversionRoute*", name := "outRoute" }],
    doc := "Queries the compiled canonical optimal conversion route from `fromId` to `toId`. Unreachable pairs return `reachable == OGMR_FALSE`; self-routes return `hops == 0, rate == 1.0, retention == 1.0`.",
    preconditions := ["`lexicon` and `outRoute` MUST be non-NULL (`*outRoute` zero-initialized on entry).", "`fromId != OGMR_MEASURE_ID_NONE` and `toId != OGMR_MEASURE_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Route summary written to `*outRoute` (`reachable` is `OGMR_TRUE` or `OGMR_FALSE`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`, `outRoute == NULL`, or sentinel `0` measure ID."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `fromId` or `toId` is not present in `lexicon`.")
    ],
    backing := [.proven `OGMR.compileApsp_canonical_optimal_and_invariant, .proven `OGMR.compileApsp_self_identity, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 260]
def fnOgmrLexiconDumpJson : CFuncSpec :=
  { name := "ogmrLexiconDumpJson", group := .lexicon, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrStringSinkFn", name := "sink" }, { cType := "void*", name := "userdata" }],
    doc := "Serializes `lexicon` to canonical UTF-8 JSON using its `OgmrContext` allocator, delivers it synchronously to `sink(userdata, text)`, and frees temporary buffers before returning.",
    preconditions := ["`lexicon` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Canonical JSON delivered synchronously to `sink`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `sink == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while serializing JSON (`sink` not called).")
    ],
    backing := [.proven `OGMR.lexicon_json_roundtrip_complete, tcbAbi3A, tcbJsonHost, tcbHostGuard] }

-- 5.4 PatternBuilder (8)

@[ogmr_spec_item abiFunction 270]
def fnOgmrPatternBuilderCreate : CFuncSpec :=
  { name := "ogmrPatternBuilderCreate", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrPatternBuilder*", name := "outBuilder" }],
    doc := "Creates an `OgmrPatternBuilder` bound to `lexicon`.",
    preconditions := ["`lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Pattern builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 280]
def fnOgmrPatternBuilderAddNode : CFuncSpec :=
  { name := "ogmrPatternBuilderAddNode", group := .pattern, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "const OgmrNodeDesc*", name := "desc" }, { cType := "OgmrNodeId*", name := "outNodeId" }],
    doc := "Adds a node to `builder`, validating its measure against the concept whitelist and checking parameter arity, and writes its 1-based local `OgmrNodeId`.",
    preconditions := ["`builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).", "`threshold` and `leak` MUST be finite and `>= 0.0`.", "If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramCount`, all `params[i]` MUST be finite (clamped to `concept.params[i].range` on build), and `measureId` MUST satisfy the concept's `allowedMeasures` whitelist (`0` permitted iff `allowedMeasureCount == 1`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node added and 1-based ID written to `*outNodeId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, missing measure when not uniquely auto-inheritable, measure excluded by concept whitelist, wrong `paramCount`, negative/non-finite `threshold` or `leak`, or non-finite concept `params[i]`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validatePattern_node_contracts_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 290]
def fnOgmrPatternBuilderAddChannel : CFuncSpec :=
  { name := "ogmrPatternBuilderAddChannel", group := .pattern, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "const OgmrChannelDesc*", name := "desc" }],
    doc := "Adds a directed internal channel `(fromNodeId -> toNodeId)` with `bandwidth >= 0.0` (`0.0` and `+INFINITY` both denote unbounded infinite capacity) and finite sub-Markovian `weight` in `[0.0, 1.0]`.",
    preconditions := ["`builder` and `desc` MUST be non-NULL; `fromNodeId != 0` and `toNodeId != 0`.", "`exitKind == OGMR_EXIT_KIND_NONE` iff source node has `conceptId == 0`; otherwise `FLOW`, `MATCH`, or `REST`.", "`weight` finite in `[0.0, 1.0]`; `bandwidth >= 0.0` (`0.0` and `+INFINITY` lower to infinite bandwidth; `< 0.0` or `NaN` rejected)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Internal channel added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, sentinel `0` node ID, mismatched `exitKind`, invalid `weight`, or `bandwidth < 0` / `NaN`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` or `toNodeId` does not exist in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validatePattern_rejects_nonpos_bandwidth, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 300]
def fnOgmrPatternBuilderLoadJson : CFuncSpec :=
  { name := "ogmrPatternBuilderLoadJson", group := .pattern, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "OgmrStringView", name := "json" }, { cType := "OgmrJsonError*", name := "outError" }],
    doc := "Parses and validates a Pattern JSON document against `builder`'s bound `OgmrLexicon` and atomically replaces `builder` on success. Leaves `builder` untouched on failure and fills `*outError`.",
    preconditions := ["`builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).", "`json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "JSON parsed, validated, and atomically loaded into `builder`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or invalid `json` view (`length > 0 && data == NULL`)."),
      ("OGMR_STATUS_VALIDATION_FAILED", "JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; `builder` unmodified)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (`builder` unmodified).")
    ],
    backing := [.proven `OGMR.json_pattern_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .proven `OGMR.pattern_json_roundtrip_complete, tcbAbi3A, tcbUtf8View, tcbJsonHost, tcbHostGuard] }

@[ogmr_spec_item abiFunction 310]
def fnOgmrPatternBuilderClear : CFuncSpec :=
  { name := "ogmrPatternBuilderClear", group := .pattern, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }],
    doc := "Clears all staged nodes and channels while keeping capacity and `OgmrLexicon` binding, restarting `OgmrNodeId` numbering at `1`. Previously built patterns and graphs stay unaffected.",
    preconditions := ["`builder` MUST be non-NULL."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Pattern builder cleared for reuse."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.builders_clear_preserves_inv, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 320]
def fnOgmrPatternBuilderBuild : CFuncSpec :=
  { name := "ogmrPatternBuilderBuild", group := .pattern, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "OgmrPattern*", name := "outPattern" }],
    doc := "Validates and compiles a reusable immutable `OgmrPattern` fragment for graph composition. Leaves `builder` intact.",
    preconditions := ["`builder` and `outPattern` MUST be non-NULL (`*outPattern` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable `OgmrPattern` compiled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outPattern == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "Empty pattern, outgoing weight sum `> 1.0`, unreachable measure conversion, or non-contractive infinite-bandwidth cycle."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.authoring_builder_and_composition_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 330]
def fnOgmrPatternBuilderBuildGraph : CFuncSpec :=
  { name := "ogmrPatternBuilderBuildGraph", group := .pattern, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }, { cType := "OgmrGraph*", name := "outGraph" }],
    doc := "Compiles a standalone pattern directly into an executable `OgmrGraph`, validating weights, conversion reachability, zero-latency cycles, and at least one automatic `IN` entry. Leaves `builder` intact.",
    preconditions := ["`builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Executable `OgmrGraph` compiled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outGraph == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "Missing automatic `IN` entry, outgoing weight sum `> 1.0`, unreachable conversion, or non-contractive infinite-bandwidth cycle."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.lowerGraph_wellTyped, .proven `OGMR.validateGraph_zeroLatencyCycles_contractive, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 340]
def fnOgmrPatternBuilderRelease : CFuncSpec :=
  { name := "ogmrPatternBuilderRelease", group := .pattern, retType := "void",
    params := [{ cType := "OgmrPatternBuilder", name := "builder" }],
    doc := "Releases a single-owner mutable `OgmrPatternBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.5 Pattern Lifecycle, Read-Only Queries & JSON Dump (8)

@[ogmr_spec_item abiFunction 350]
def fnOgmrPatternAddRef : CFuncSpec :=
  { name := "ogmrPatternAddRef", group := .pattern, retType := "void",
    params := [{ cType := "OgmrPattern", name := "pattern" }],
    doc := "Atomically increments the reference count of an immutable `OgmrPattern` (`NULL`-safe no-op).",
    preconditions := ["`pattern` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 360]
def fnOgmrPatternRelease : CFuncSpec :=
  { name := "ogmrPatternRelease", group := .pattern, retType := "void",
    params := [{ cType := "OgmrPattern", name := "pattern" }],
    doc := "Atomically decrements the reference count of an immutable `OgmrPattern` (`NULL`-safe no-op; retained internally by dependent GraphBuilders).",
    preconditions := ["`pattern` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 370]
def fnOgmrPatternGetNodeCount : CFuncSpec :=
  { name := "ogmrPatternGetNodeCount", group := .pattern, retType := "uint32_t",
    params := [{ cType := "OgmrPattern", name := "pattern" }],
    doc := "Returns the number of nodes in `pattern`, or `0` if `pattern == NULL`.",
    preconditions := ["`pattern` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 380]
def fnOgmrPatternGetNodeAt : CFuncSpec :=
  { name := "ogmrPatternGetNodeAt", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPattern", name := "pattern" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrNodeInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for the `index`-th node (0-based, `id = index + 1`) into `*outInfo`. Borrowed `outInfo->params` stays valid while `pattern` is alive.",
    preconditions := ["`pattern` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrPatternGetNodeCount(pattern)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 390]
def fnOgmrPatternGetNodeInfo : CFuncSpec :=
  { name := "ogmrPatternGetNodeInfo", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPattern", name := "pattern" }, { cType := "OgmrNodeId", name := "nodeId" }, { cType := "OgmrNodeInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for 1-based `nodeId` into `*outInfo`. Borrowed `outInfo->params` stays valid while `pattern` is alive.",
    preconditions := ["`pattern` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`nodeId != OGMR_NODE_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL`, `outInfo == NULL`, or `nodeId == OGMR_NODE_ID_NONE`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `nodeId` exceeds `ogmrPatternGetNodeCount(pattern)`.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 400]
def fnOgmrPatternGetChannelCount : CFuncSpec :=
  { name := "ogmrPatternGetChannelCount", group := .pattern, retType := "uint32_t",
    params := [{ cType := "OgmrPattern", name := "pattern" }],
    doc := "Returns the number of internal channels in `pattern`, or `0` if `pattern == NULL`.",
    preconditions := ["`pattern` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 410]
def fnOgmrPatternGetChannelAt : CFuncSpec :=
  { name := "ogmrPatternGetChannelAt", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPattern", name := "pattern" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrChannelInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for the `index`-th internal channel (0-based) into `*outInfo`.",
    preconditions := ["`pattern` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrPatternGetChannelCount(pattern)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Channel metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.patternBuilderBuild_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 420]
def fnOgmrPatternDumpJson : CFuncSpec :=
  { name := "ogmrPatternDumpJson", group := .pattern, retType := "OgmrStatus",
    params := [{ cType := "OgmrPattern", name := "pattern" }, { cType := "OgmrStringSinkFn", name := "sink" }, { cType := "void*", name := "userdata" }],
    doc := "Serializes `pattern` to canonical UTF-8 JSON using its `OgmrContext` allocator, delivers it synchronously to `sink(userdata, text)`, and frees temporary buffers before returning.",
    preconditions := ["`pattern` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Canonical JSON delivered synchronously to `sink`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL` or `sink == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while serializing JSON (`sink` not called).")
    ],
    backing := [.proven `OGMR.pattern_json_roundtrip_complete, tcbAbi3A, tcbJsonHost, tcbHostGuard] }

-- 5.6 GraphBuilder (7)

@[ogmr_spec_item abiFunction 430]
def fnOgmrGraphBuilderCreate : CFuncSpec :=
  { name := "ogmrGraphBuilderCreate", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrGraphBuilder*", name := "outBuilder" }],
    doc := "Creates a single-owner mutable `OgmrGraphBuilder` targeting unified compiled `lexicon`.",
    preconditions := ["`lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Graph builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 440]
def fnOgmrGraphBuilderAddInstance : CFuncSpec :=
  { name := "ogmrGraphBuilderAddInstance", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "OgmrPattern", name := "pattern" }, { cType := "OgmrInstanceId*", name := "outInstanceId" }],
    doc := "Instantiates `pattern` in `builder` and writes its 1-based `OgmrInstanceId`. All Measure and Concept IDs in `pattern` must share `builder`'s `OgmrContext` and target `OgmrLexicon`.",
    preconditions := ["`builder`, `pattern`, and `outInstanceId` MUST be non-NULL (`*outInstanceId` cleared to `0` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Pattern instantiated and ID written to `*outInstanceId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer or cross-Context `pattern`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "A Measure or Concept ID used by `pattern` is absent from `builder`'s target `OgmrLexicon`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 450]
def fnOgmrGraphBuilderAddChannel : CFuncSpec :=
  { name := "ogmrGraphBuilderAddChannel", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "const OgmrGraphChannelDesc*", name := "desc" }],
    doc := "Adds an inter-instance internal channel `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` with `bandwidth >= 0.0` (`0.0` and `+INFINITY` denote infinite capacity) and `weight` in `[0.0, 1.0]`.",
    preconditions := ["`builder` and `desc` MUST be non-NULL; all four instance/node IDs MUST be non-zero.", "`exitKind`, `weight in [0, 1]`, and `bandwidth >= 0` (`0.0` == `+INFINITY`) follow the same rules as `ogmrPatternBuilderAddChannel`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Inter-instance channel added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, sentinel `0` ID, mismatched `exitKind`, invalid `weight`, or `bandwidth < 0` / `NaN`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "Unknown instance ID or node ID within the referenced Pattern."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 460]
def fnOgmrGraphBuilderLoadJson : CFuncSpec :=
  { name := "ogmrGraphBuilderLoadJson", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "uint32_t", name := "patternCount" }, { cType := "const OgmrNamedPattern*", name := "patterns" }, { cType := "OgmrStringView", name := "json" }, { cType := "OgmrJsonError*", name := "outError" }],
    doc := "Parses and validates a Graph JSON document referencing `patterns` and atomically replaces `builder` on success. Leaves `builder` untouched on failure and fills `*outError` if non-NULL.",
    preconditions := ["`builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).", "`patternCount == 0 || patterns != NULL`; every `patterns[i]` MUST have a non-empty unique UTF-8 `name` and a non-NULL `pattern` from the same `OgmrContext`.", "`json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "JSON parsed, validated, and atomically loaded into `builder`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, invalid `patterns` span, empty/duplicate pattern name, NULL/cross-Context pattern handle, or invalid `json` view."),
      ("OGMR_STATUS_VALIDATION_FAILED", "JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; `builder` unmodified)."),
      ("OGMR_STATUS_NOT_FOUND", "A Measure or Concept ID used by a referenced pattern is absent from `builder`'s target `OgmrLexicon` (`builder` unmodified)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (`builder` unmodified).")
    ],
    backing := [.proven `OGMR.json_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbUtf8View, tcbJsonHost, tcbHostGuard] }

@[ogmr_spec_item abiFunction 470]
def fnOgmrGraphBuilderClear : CFuncSpec :=
  { name := "ogmrGraphBuilderClear", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }],
    doc := "Clears all staged instances and channels while keeping capacity and `OgmrLexicon` binding, restarting `OgmrInstanceId` numbering at `1`. Previously built graphs stay unaffected.",
    preconditions := ["`builder` MUST be non-NULL."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Graph builder cleared for reuse."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.builders_clear_preserves_inv, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 480]
def fnOgmrGraphBuilderBuild : CFuncSpec :=
  { name := "ogmrGraphBuilderBuild", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "OgmrGraph*", name := "outGraph" }],
    doc := "Flattens instances and channels into an executable `OgmrGraph` with unified node topology, validating weights, reachability, at least one automatic `IN` entry, and zero-latency cycles. Leaves `builder` intact.",
    preconditions := ["`builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Executable `OgmrGraph` compiled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outGraph == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "No instances, missing automatic `IN` entry, combined weight sum `> 1.0`, unreachable cross-instance conversion, or non-contractive infinite-bandwidth cycle."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.builders_status_matrix_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 490]
def fnOgmrGraphBuilderRelease : CFuncSpec :=
  { name := "ogmrGraphBuilderRelease", group := .graph, retType := "void",
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }],
    doc := "Releases a single-owner mutable `OgmrGraphBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.7 Graph Lifecycle & Entry Preview (4)

@[ogmr_spec_item abiFunction 500]
def fnOgmrGraphAddRef : CFuncSpec :=
  { name := "ogmrGraphAddRef", group := .graph, retType := "void",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Atomically increments the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op).",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 510]
def fnOgmrGraphRelease : CFuncSpec :=
  { name := "ogmrGraphRelease", group := .graph, retType := "void",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Atomically decrements the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op; retained internally by active Executions).",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 520]
def fnOgmrGraphGetEntryCount : CFuncSpec :=
  { name := "ogmrGraphGetEntryCount", group := .graph, retType := "uint32_t",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Returns the number of canonical automatic `IN` entries in `graph`, or `0` if `graph == NULL`.",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [.proven `OGMR.lowerGraph_wellTyped, tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 530]
def fnOgmrGraphGetEntryAt : CFuncSpec :=
  { name := "ogmrGraphGetEntryAt", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrGraphEntryInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata (`measureId` and Core-derived `topologyBandwidth`) for the `index`-th canonical automatic `IN` entry (0-based, in canonical opening order) into `*outInfo`.",
    preconditions := ["`graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrGraphGetEntryCount(graph)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Automatic IN entry metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.lowerGraph_topoBandwidth_and_clamped_params, .proven `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

-- 5.8 AdapterBuilder & Stateless Immutable Adapter (15)

@[ogmr_spec_item abiFunction 540]
def fnOgmrAdapterBuilderCreate : CFuncSpec :=
  { name := "ogmrAdapterBuilderCreate", group := .adapter, retType := "OgmrStatus",
    params := [{ cType := "OgmrContext", name := "context" }, { cType := "OgmrAdapterBuilder*", name := "outBuilder" }],
    doc := "Creates a single-owner mutable `OgmrAdapterBuilder` associated with `context` (all callbacks initialized to `NULL`).",
    preconditions := ["`context` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Adapter builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 550]
def fnOgmrAdapterBuilderSetInChannelOpen : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetInChannelOpen", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrInChannelOpenFn", name := "fn" }],
    doc := "Configures or clears (`NULL` = default `+INFINITY` bandwidth, `outLocus = inLocus`, stay open) the optional `inChannelOpen` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` for default open behavior)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 555]
def fnOgmrAdapterBuilderSetInChannelStep : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetInChannelStep", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrInChannelStepFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the required `inChannelStep` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to clear)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 560]
def fnOgmrAdapterBuilderSetInChannelClose : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetInChannelClose", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrInChannelCloseFn", name := "fn" }],
    doc := "Configures or clears (`NULL` = no-op) the optional `inChannelClose` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to ignore IN close events)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 565]
def fnOgmrAdapterBuilderSetOutChannelOpen : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetOutChannelOpen", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrOutChannelOpenFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the required `outChannelOpen` callback on `builder` (invoked only for `OUT(concept)` with `conceptId != 0`).",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to clear)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 570]
def fnOgmrAdapterBuilderSetOutChannelPulse : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetOutChannelPulse", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrOutChannelPulseFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the required `outChannelPulse` callback on `builder` (handles instantaneous `PULSE` with `B_eff == +INFINITY` and discrete `OUT(NONE)`).",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to clear)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 575]
def fnOgmrAdapterBuilderSetOutChannelStream : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetOutChannelStream", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrOutChannelStreamFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the required `outChannelStream` callback on `builder` (handles `CONTINUOUS`, `PULSE` with finite `B_eff`, and coalesced continuous `OUT(NONE)`).",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to clear)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 580]
def fnOgmrAdapterBuilderSetOutChannelClose : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetOutChannelClose", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrOutChannelCloseFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the required `outChannelClose` callback on `builder` (paired 1:1 with `outChannelOpen` under natural termination and cancellation; `ogmrExecutionRelease` skips callbacks; never called for `OUT(NONE)`).",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to clear)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 585]
def fnOgmrAdapterBuilderSetMergeLoci : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetMergeLoci", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrMergeLociFn", name := "fn" }],
    doc := "Configures or clears (`NULL` = maximum-weight fallback) the optional N-ary `mergeLoci` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` for default max-weight fallback)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.maxWeightLocus_mem_and_max, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 590]
def fnOgmrAdapterBuilderSetDiagnostic : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetDiagnostic", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrDiagnosticFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the optional runtime clamping and activation-limit `diagnostic` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to disable diagnostics)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 600]
def fnOgmrAdapterBuilderClear : CFuncSpec :=
  { name := "ogmrAdapterBuilderClear", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }],
    doc := "Clears all configured callbacks on `builder` back to `NULL` while retaining its `OgmrContext` binding. Previously built `OgmrAdapter` handles are unaffected.",
    preconditions := ["`builder` MUST be non-NULL."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Adapter builder cleared for reuse."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 610]
def fnOgmrAdapterBuilderBuild : CFuncSpec :=
  { name := "ogmrAdapterBuilderBuild", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrAdapter*", name := "outAdapter" }],
    doc := "Validates that `inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, and `outChannelClose` are set and compiles a stateless immutable `OgmrAdapter` reusable across Executions and worlds. Leaves `builder` intact.",
    preconditions := ["`builder` and `outAdapter` MUST be non-NULL (`*outAdapter` cleared to `NULL` on entry).", "`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, and `outChannelClose` MUST be configured (`inChannelOpen`, `inChannelClose`, `mergeLoci`, and `diagnostic` are optional)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable stateless `OgmrAdapter` compiled and written to `*outAdapter`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outAdapter == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "One or more required callbacks (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) is `NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 620]
def fnOgmrAdapterBuilderRelease : CFuncSpec :=
  { name := "ogmrAdapterBuilderRelease", group := .adapter, retType := "void",
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }],
    doc := "Releases a single-owner mutable `OgmrAdapterBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 630]
def fnOgmrAdapterAddRef : CFuncSpec :=
  { name := "ogmrAdapterAddRef", group := .adapter, retType := "void",
    params := [{ cType := "OgmrAdapter", name := "adapter" }],
    doc := "Atomically increments the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op).",
    preconditions := ["`adapter` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 640]
def fnOgmrAdapterRelease : CFuncSpec :=
  { name := "ogmrAdapterRelease", group := .adapter, retType := "void",
    params := [{ cType := "OgmrAdapter", name := "adapter" }],
    doc := "Atomically decrements the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op; retained internally by active Executions).",
    preconditions := ["`adapter` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.9 Scoped Callback Context Actions (11)

@[ogmr_spec_item abiFunction 650]
def fnOgmrChannelOpenContextSetBandwidth : CFuncSpec :=
  { name := "ogmrChannelOpenContextSetBandwidth", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannelOpenContext", name := "context" }, { cType := "double", name := "bandwidth" }],
    doc := "Sets the effective boundary bandwidth `B_eff` on an opening `IN` or `OUT(concept)` channel (last write wins; default `+INFINITY`; explicit `0.0` holds buffer sealed). Values `< 0.0`, `-INFINITY`, or `NaN` clamp to `0.0` with `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Effective bandwidth recorded (clamped to `0.0` if `< 0.0`, `-INFINITY`, or `NaN`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `inChannelOpen` / `outChannelOpen` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_diag_bandwidthClamped_on_open, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 655]
def fnOgmrChannelOpenContextSetOutLocus : CFuncSpec :=
  { name := "ogmrChannelOpenContextSetOutLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannelOpenContext", name := "context" }, { cType := "OgmrBytesView", name := "outLocus" }],
    doc := "Initializes the persistent world-owned `outLocus` inside `inChannelOpen` or `outChannelOpen` (copied immediately; last write wins), isolated from `inLocus`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation.", "`outLocus.size == 0 || outLocus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Initial persistent `outLocus` recorded."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `outLocus.size > 0 && outLocus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `inChannelOpen` / `outChannelOpen` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 660]
def fnOgmrChannelOpenContextClose : CFuncSpec :=
  { name := "ogmrChannelOpenContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannelOpenContext", name := "context" }],
    doc := "Requests immediate closure of the opening channel with `OGMR_CLOSE_REASON_BY_WORLD`. On `inChannelOpen`, skips stepping and delivers `inChannelClose`; on `outChannelOpen`, skips stepping, routes arriving measure to `REST` preserving `flowKind`, and delivers `outChannelClose`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immediate close scheduled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `inChannelOpen` / `outChannelOpen` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_openAutoInStep_exact_trace, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 665]
def fnOgmrInChannelContextSupply : CFuncSpec :=
  { name := "ogmrInChannelContextSupply", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrInChannelContext", name := "context" }, { cType := "double", name := "amount" }],
    doc := "Submits continuous external supply measure on an `IN` channel during `inChannelStep` (last write wins; default `0.0`). Values `< 0.0`, non-finite, or `> budget` clamp to `[0.0, budget]` with `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelStep` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Supply amount recorded (clamped to `[0.0, budget]` if out of range or non-finite)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `inChannelStep` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_stepInChannel_supply_clamped, .proven `OGMR.engine_diag_suppliedClamped_on_inStep, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 670]
def fnOgmrInChannelContextSetOutLocus : CFuncSpec :=
  { name := "ogmrInChannelContextSetOutLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrInChannelContext", name := "context" }, { cType := "OgmrBytesView", name := "outLocus" }],
    doc := "Updates the persistent world-owned `outLocus` inside `inChannelStep` (copied immediately; last write wins), isolated from `inLocus` and propagated on emitted tokens.",
    preconditions := ["`context` MUST be the live token of an active `inChannelStep` invocation.", "`outLocus.size == 0 || outLocus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Persistent `outLocus` updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `outLocus.size > 0 && outLocus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `inChannelStep` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 675]
def fnOgmrInChannelContextClose : CFuncSpec :=
  { name := "ogmrInChannelContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrInChannelContext", name := "context" }],
    doc := "Schedules `IN` channel closure at the end of `inChannelStep` and delivers optional `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelStep` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Close scheduled for end of step."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `inChannelStep` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_stepInChOne_exact_trace, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 680]
def fnOgmrOutChannelContextConsume : CFuncSpec :=
  { name := "ogmrOutChannelContextConsume", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }, { cType := "double", name := "amount" }],
    doc := "Records external consumption drawn from `budget` on an `OUT(concept)` channel during `outChannelPulse` or `outChannelStream` (last write wins; default `0.0`). Values `< 0.0`, non-finite, or `> budget` clamp to `[0.0, budget]` with `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED`.",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)` (`NULL` is passed on read-only `OUT(NONE)`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Consumed amount recorded (clamped to `[0.0, budget]` if out of range or non-finite)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` (including read-only `OUT(NONE)` invocations)."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `outChannelPulse` / `outChannelStream` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.controlVolume_conservation, .proven `OGMR.controlVolume_adversarial_safety, .proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 685]
def fnOgmrOutChannelContextAddMatch : CFuncSpec :=
  { name := "ogmrOutChannelContextAddMatch", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }, { cType := "OgmrBytesView", name := "hitLocus" }, { cType := "double", name := "gain" }],
    doc := "Appends a target coupling share (`gain >= 0.0`) on an `OUT(concept)` `outChannelPulse` or `outChannelStream` call, applied to the unconsumed residual pool (plus unsealed remainder on close); gains summing above `1.0` normalize proportionally with `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`.",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.", "`hitLocus.size == 0 || hitLocus.data != NULL`; `gain` finite and `>= 0.0`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Match entry appended."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`, invalid `hitLocus`, or `gain` is `NaN`, `+-INFINITY`, or `< 0.0`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `outChannelPulse` / `outChannelStream` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to append match entry.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_normalizeMatches_ratio_exact, .proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 690]
def fnOgmrOutChannelContextSetOutLocus : CFuncSpec :=
  { name := "ogmrOutChannelContextSetOutLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }, { cType := "OgmrBytesView", name := "outLocus" }],
    doc := "Updates the persistent world-owned `outLocus` inside `outChannelPulse` or `outChannelStream` on `OUT(concept)` (copied immediately; last write wins), isolated from `inLocus` and carried on subsequent callbacks and downstream exits.",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.", "`outLocus.size == 0 || outLocus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Persistent `outLocus` updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `outLocus.size > 0 && outLocus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `outChannelPulse` / `outChannelStream` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 695]
def fnOgmrOutChannelContextClose : CFuncSpec :=
  { name := "ogmrOutChannelContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }],
    doc := "During `outChannelStream`, schedules channel closure at the end of the step, unsealing buffered remainder `q_after` into the `MATCH`/`REST` pool (`PULSE` origin) and delivering `outChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`. During `outChannelPulse`, performs a pure no-op returning `OGMR_STATUS_OK` (pulse channels always close with `OGMR_CLOSE_REASON_DEPLETED`).",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Close scheduled (`outChannelStream`) or no-op accepted (`outChannelPulse`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` (including read-only `OUT(NONE)` invocations)."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `outChannelPulse` / `outChannelStream` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_outChannelPulse_close_noop, .proven `OGMR.controlVolume_close_unsealing, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 700]
def fnOgmrLocusSinkWrite : CFuncSpec :=
  { name := "ogmrLocusSinkWrite", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrLocusSink", name := "sink" }, { cType := "OgmrBytesView", name := "locus" }],
    doc := "Copies a merged locus payload into an active `OgmrLocusSink` during `mergeLoci` (last write wins; ignored if `mergeLoci` returns `OGMR_FALSE`).",
    preconditions := ["`sink` MUST be the live non-NULL token of an active `mergeLoci` invocation.", "`locus.size == 0 || locus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Locus written to sink."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL` or `locus.size > 0 && locus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Called outside active `mergeLoci` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.maxWeightLocus_mem_and_max, .proven `OGMR.maxWeightLocus_first_tie_break, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

-- 5.10 Execution Lifecycle (5)

@[ogmr_spec_item abiFunction 710]
def fnOgmrExecutionCreate : CFuncSpec :=
  { name := "ogmrExecutionCreate", group := .execution, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "OgmrAdapter", name := "adapter" }, { cType := "const OgmrExecutionDesc*", name := "desc" }, { cType := "OgmrExecution*", name := "outExecution" }],
    doc := "Creates an `ACTIVE` `OgmrExecution` binding `graph` and `adapter` (copying `*desc` and `initialLocus` bytes). Invokes no Adapter callbacks; automatic `IN` channels open on the first step.",
    preconditions := ["`graph`, `adapter`, and `outExecution` MUST be non-NULL (`*outExecution` cleared to `NULL` on entry), and `graph` and `adapter` MUST belong to the same `OgmrContext`.", "`desc` may be `NULL` (empty `initialLocus`, `sourceTag = 0`, `OGMR_STEP_MODE_FIXED`); if non-NULL, `initialLocus` and `stepMode` MUST be valid."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Active Execution created and written to `*outExecution`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL required pointer, cross-Context `graph` / `adapter`, invalid `initialLocus`, or unknown `stepMode`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.engine_createRunCore_zero_callbacks, .proven `OGMR.channelId_allocSeq_valid_and_distinct, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 720]
def fnOgmrExecutionStep : CFuncSpec :=
  { name := "ogmrExecutionStep", group := .execution, retType := "OgmrStatus",
    params := [{ cType := "OgmrExecution", name := "execution" }, { cType := "double", name := "dTau" }, { cType := "void*", name := "userdata" }],
    doc := "Advances an `ACTIVE` Execution by `dTau >= 0.0` (`0.0` runs an instantaneous pulse step without draining finite channels), forwarding `userdata` to every Adapter callback invoked during the call.",
    preconditions := ["`execution != NULL`, `execution` is `OGMR_EXECUTION_STATE_ACTIVE`, and `dTau` is finite and `>= 0.0`.", "`userdata` is forwarded uninterpreted to Adapter callbacks and only needs to remain valid during this call.", "MUST NOT be called reentrantly from inside an Adapter callback executing on `execution`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Step completed cleanly (Execution may now be `ACTIVE` or `FINISHED`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`, or `dTau` is `NaN`, negative, or infinite."),
      ("OGMR_STATUS_INVALID_STATE", "`execution` has already reached `FINISHED` or `CANCELLED`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Invoked from inside an Adapter callback executing on `execution`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed during step. Core pre-reserves IN-step token staging before dispatching IN callbacks. If OOM occurs after one or more Adapter callbacks have already executed, those world side effects are not rolled back, and the Execution remains valid and ACTIVE for inspection, retry, or `ogmrExecutionCancel`.")
    ],
    backing := [.proven `OGMR.engine_stepRun_preserves_inv, .proven `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, tcbAbi3A, tcbHostGuard, tcbCallbackStack] }

@[ogmr_spec_item abiFunction 730]
def fnOgmrExecutionCancel : CFuncSpec :=
  { name := "ogmrExecutionCancel", group := .execution, retType := "OgmrStatus",
    params := [{ cType := "OgmrExecution", name := "execution" }, { cType := "void*", name := "userdata" }],
    doc := "Cancels an `ACTIVE` Execution, delivering `inChannelClose` / `outChannelClose` with `OGMR_CLOSE_REASON_CANCELLED` and `userdata` to all open `IN` and `OUT(concept)` channels (without stepping or cascading) and transitioning to `CANCELLED`.",
    preconditions := ["`execution != NULL` and `execution` is `OGMR_EXECUTION_STATE_ACTIVE`.", "`userdata` is forwarded uninterpreted to `inChannelClose` / `outChannelClose` callbacks for the duration of this call.", "MUST NOT be called reentrantly from inside an Adapter callback executing on `execution`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "All open channels closed with `CANCELLED` and Execution transitioned to `CANCELLED`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "`execution` has already reached `FINISHED` or `CANCELLED`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Invoked from inside an Adapter callback executing on `execution`.")
    ],
    backing := [.proven `OGMR.engine_cancelRun_exact_trace, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, tcbAbi3A, tcbHostGuard, tcbCallbackStack] }

@[ogmr_spec_item abiFunction 740]
def fnOgmrExecutionGetState : CFuncSpec :=
  { name := "ogmrExecutionGetState", group := .execution, retType := "OgmrExecutionState",
    params := [{ cType := "OgmrExecution", name := "execution" }],
    doc := "Returns `OGMR_EXECUTION_STATE_FINISHED` (`0`) for `NULL` or naturally drained Executions, `OGMR_EXECUTION_STATE_ACTIVE` (`1`), or `OGMR_EXECUTION_STATE_CANCELLED` (`2`).",
    preconditions := ["`execution` may be `NULL`."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_runGetState_exact, tcbAbi3A] }

@[ogmr_spec_item abiFunction 750]
def fnOgmrExecutionRelease : CFuncSpec :=
  { name := "ogmrExecutionRelease", group := .execution, retType := "void",
    params := [{ cType := "OgmrExecution", name := "execution" }],
    doc := "Destroys `execution` (`NULL`-safe no-op) without invoking Adapter callbacks. Call `ogmrExecutionCancel` beforehand if open channels require close notifications.",
    preconditions := ["`execution` may be `NULL`; MUST NOT be called from inside an Adapter callback executing on `execution` (if violated, Core treats the call as a no-op leaving `execution` intact)."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, tcbAbi3A, tcbRefcountSafe, tcbCallbackStack] }

/-! ## 6. Callback Function-Pointer Typedefs (13 Individual `@[ogmr_spec_item abiCallbackTypedef]` Defs) -/

@[ogmr_spec_item abiCallbackTypedef 10]
def cbOgmrAllocateFn : CCallbackTypedefSpec :=
  { name := "OgmrAllocateFn", retType := "void*",
    params := [{ cType := "void*", name := "userdata" }, { cType := "size_t", name := "size" }, { cType := "size_t", name := "alignment" }] }

@[ogmr_spec_item abiCallbackTypedef 20]
def cbOgmrReallocateFn : CCallbackTypedefSpec :=
  { name := "OgmrReallocateFn", retType := "void*",
    params := [{ cType := "void*", name := "userdata" }, { cType := "void*", name := "ptr" }, { cType := "size_t", name := "oldSize" }, { cType := "size_t", name := "newSize" }, { cType := "size_t", name := "alignment" }] }

@[ogmr_spec_item abiCallbackTypedef 30]
def cbOgmrDeallocateFn : CCallbackTypedefSpec :=
  { name := "OgmrDeallocateFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "void*", name := "ptr" }, { cType := "size_t", name := "size" }, { cType := "size_t", name := "alignment" }] }

@[ogmr_spec_item abiCallbackTypedef 40]
def cbOgmrInChannelOpenFn : CCallbackTypedefSpec :=
  { name := "OgmrInChannelOpenFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrInChannelOpenInfo*", name := "info" }, { cType := "OgmrChannelOpenContext", name := "context" }] }

@[ogmr_spec_item abiCallbackTypedef 50]
def cbOgmrInChannelStepFn : CCallbackTypedefSpec :=
  { name := "OgmrInChannelStepFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrInChannelStepInfo*", name := "info" }, { cType := "OgmrInChannelContext", name := "context" }] }

@[ogmr_spec_item abiCallbackTypedef 60]
def cbOgmrInChannelCloseFn : CCallbackTypedefSpec :=
  { name := "OgmrInChannelCloseFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrInChannelCloseInfo*", name := "info" }] }

@[ogmr_spec_item abiCallbackTypedef 70]
def cbOgmrOutChannelOpenFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelOpenFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelOpenInfo*", name := "info" }, { cType := "OgmrChannelOpenContext", name := "context" }] }

@[ogmr_spec_item abiCallbackTypedef 80]
def cbOgmrOutChannelPulseFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelPulseFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelPulseInfo*", name := "info" }, { cType := "OgmrOutChannelContext", name := "context" }] }

@[ogmr_spec_item abiCallbackTypedef 90]
def cbOgmrOutChannelStreamFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelStreamFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelStreamInfo*", name := "info" }, { cType := "OgmrOutChannelContext", name := "context" }] }

@[ogmr_spec_item abiCallbackTypedef 100]
def cbOgmrOutChannelCloseFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelCloseFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelCloseInfo*", name := "info" }] }

@[ogmr_spec_item abiCallbackTypedef 110]
def cbOgmrMergeLociFn : CCallbackTypedefSpec :=
  { name := "OgmrMergeLociFn", retType := "OgmrBool",
    params := [{ cType := "void*", name := "userdata" }, { cType := "uint32_t", name := "entryCount" }, { cType := "const OgmrLocusMergeEntry*", name := "entries" }, { cType := "OgmrLocusSink", name := "sink" }] }

@[ogmr_spec_item abiCallbackTypedef 120]
def cbOgmrDiagnosticFn : CCallbackTypedefSpec :=
  { name := "OgmrDiagnosticFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrDiagnostic*", name := "diagnostic" }] }

@[ogmr_spec_item abiCallbackTypedef 130]
def cbOgmrStringSinkFn : CCallbackTypedefSpec :=
  { name := "OgmrStringSinkFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "OgmrStringView", name := "text" }] }

/-! ## 7. Minimal Complete C11 Usage Sketch (`@[ogmr_spec_item abiUsageSketch]`) -/

@[ogmr_spec_item abiUsageSketch 10]
def c11UsageSketch : String :=
"```c
#include <ogmr/ogmr.h>

static void on_in_channel_step(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    (void)ud; (void)info;
    ogmrInChannelContextSupply(ctx, 100.0); /* supply 100 units into the continuous IN stream */
    ogmrInChannelContextClose(ctx);         /* and close IN */
}

static void on_out_channel_open(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    (void)ud; (void)info; (void)ctx;
    /* Optional: inspect info->flowKind (CONTINUOUS vs PULSE) and configure B_eff or outLocus */
}

static void on_out_channel_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* discrete read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void on_out_channel_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* continuous read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void on_out_channel_close(void* ud, const OgmrOutChannelCloseInfo* info) {
    (void)ud; (void)info; /* revert reversible modulations using info->channelId / info->outLocus */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrPatternBuilder pb = NULL;
    OgmrGraph graph = NULL;
    OgmrAdapterBuilder ab = NULL;
    OgmrAdapter adapter = NULL;
    OgmrExecution exec = NULL;

    if (ogmrContextCreate(NULL, &ctx) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderCreate(ctx, &lb) != OGMR_STATUS_OK) goto cleanup;
    OgmrMeasureId mMana = 0;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ \"mana\", OGMR_STRLEN }, &mMana) != OGMR_STATUS_OK) goto cleanup;

    OgmrConceptDesc cDesc = { { \"burn\", OGMR_STRLEN }, 1, 0, &mMana, NULL };
    OgmrConceptId cBurn = 0;
    if (ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderCreate(lex, &pb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrPatternBuilderAddNode(pb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    /* bandwidth = 0.0 lowers to infinite (+INFINITY) capacity */
    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrPatternBuilderAddChannel(pb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderBuildGraph(pb, &graph) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrAdapterBuilderCreate(ctx, &ab) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetInChannelStep(ab, on_in_channel_step) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelOpen(ab, on_out_channel_open) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelPulse(ab, on_out_channel_pulse) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelStream(ab, on_out_channel_stream) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelClose(ab, on_out_channel_close) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderBuild(ab, &adapter) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrExecutionCreate(graph, adapter, NULL, &exec) != OGMR_STATUS_OK) goto cleanup;
    while (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
        if (ogmrExecutionStep(exec, 1.0 / 60.0, NULL) != OGMR_STATUS_OK) {
            break; /* stop cleanly on OOM or error instead of spinning */
        }
    }

cleanup:
    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(adapter);
    ogmrAdapterBuilderRelease(ab);
    ogmrGraphRelease(graph);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```"

/-! ## 8. Kernel-Checked Lean <-> C11 Enum Bijections, Tier-2 Lockstep & All-29 Struct Layouts -/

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

/-- Explicit 0/1 swap lock: C11 maps `OGMR_EXECUTION_STATE_FINISHED = 0` (zero-init safety) and
    `OGMR_EXECUTION_STATE_ACTIVE = 1`, whereas Lean `RunStatus` lists `active | finished | cancelled`. -/
def runStatusToC : RunStatus → String × Nat
  | .finished  => ("OGMR_EXECUTION_STATE_FINISHED", 0)
  | .active    => ("OGMR_EXECUTION_STATE_ACTIVE", 1)
  | .cancelled => ("OGMR_EXECUTION_STATE_CANCELLED", 2)

def flowKindToC : FlowKind → String × Nat
  | .continuous => ("OGMR_FLOW_KIND_CONTINUOUS", 0)
  | .pulse      => ("OGMR_FLOW_KIND_PULSE", 1)

def closeReasonToC : CloseReason → String × Nat
  | .depleted  => ("OGMR_CLOSE_REASON_DEPLETED", 0)
  | .byWorld   => ("OGMR_CLOSE_REASON_BY_WORLD", 1)
  | .cancelled => ("OGMR_CLOSE_REASON_CANCELLED", 2)

def jsonErrorCodeToC : Option JsonErrorCode → String × Nat
  | none                    => ("OGMR_JSON_ERROR_NONE", 0)
  | some .«syntax»          => ("OGMR_JSON_ERROR_SYNTAX", 1)
  | some .schemaType        => ("OGMR_JSON_ERROR_SCHEMA_TYPE", 2)
  | some .missingField      => ("OGMR_JSON_ERROR_MISSING_FIELD", 3)
  | some .unknownField      => ("OGMR_JSON_ERROR_UNKNOWN_FIELD", 4)
  | some .unresolvedRef     => ("OGMR_JSON_ERROR_UNRESOLVED_REF", 5)
  | some .duplicateName     => ("OGMR_JSON_ERROR_DUPLICATE_NAME", 6)
  | some .valueOutOfRange   => ("OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE", 7)
  | some .validationFailed  => ("OGMR_JSON_ERROR_VALIDATION_FAILED", 8)

/-- Kernel-checked total bijection between ALL 8 Lean semantic types and ALL 8 C11 `*_FORCE32`
    enumerations (including the explicit `RunStatus` <-> `OgmrExecutionState` 0/1 mapping and
    `Option JsonErrorCode` <-> `OgmrJsonErrorCode`). -/
theorem abi_all_enums_bijective_with_lean :
    (∀ s1 s2 : ApiStatus, apiStatusToC s1 = apiStatusToC s2 → s1 = s2) ∧
    (∀ e1 e2 : Option ExitKind, exitKindToC e1 = exitKindToC e2 → e1 = e2) ∧
    (∀ m1 m2 : StepMode, stepModeToC m1 = stepModeToC m2 → m1 = m2) ∧
    (∀ r1 r2 : RunStatus, runStatusToC r1 = runStatusToC r2 → r1 = r2) ∧
    (∀ f1 f2 : FlowKind, flowKindToC f1 = flowKindToC f2 → f1 = f2) ∧
    (∀ c1 c2 : CloseReason, closeReasonToC c1 = closeReasonToC c2 → c1 = c2) ∧
    (∀ g1 g2 : Option DiagnosticCode, diagCodeToC g1 = diagCodeToC g2 → g1 = g2) ∧
    (∀ j1 j2 : Option JsonErrorCode, jsonErrorCodeToC j1 = jsonErrorCodeToC j2 → j1 = j2) ∧
    enumOgmrStatus.itemsWithoutForce32 =
      [.ok, .invalidArgument, .invalidState, .validationFailed, .alreadyExists, .reentrantCall, .notFound, .outOfMemory].map apiStatusToC ∧
    enumOgmrExitKind.itemsWithoutForce32 =
      [none, some .flow, some .match_, some .rest].map exitKindToC ∧
    enumOgmrStepMode.itemsWithoutForce32 =
      [.fixed, .exactSubstep].map stepModeToC ∧
    enumOgmrExecutionState.itemsWithoutForce32 =
      [.finished, .active, .cancelled].map runStatusToC ∧
    enumOgmrFlowKind.itemsWithoutForce32 =
      [.continuous, .pulse].map flowKindToC ∧
    enumOgmrCloseReason.itemsWithoutForce32 =
      [.depleted, .byWorld, .cancelled].map closeReasonToC ∧
    enumOgmrDiagnosticCode.itemsWithoutForce32 =
      [none, some .bandwidthClamped, some .suppliedClamped, some .consumedClamped, some .matchGainClamped, some .activationLimitHit].map diagCodeToC ∧
    enumOgmrJsonErrorCode.itemsWithoutForce32 =
      [none, some .«syntax», some .schemaType, some .missingField, some .unknownField, some .unresolvedRef, some .duplicateName, some .valueOutOfRange, some .validationFailed].map jsonErrorCodeToC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [apiStatusToC] at h)
  · intro a b h; cases a with
    | none => cases b with | none => rfl | some b => cases b <;> simp [exitKindToC] at h
    | some a => cases b with | none => cases a <;> simp [exitKindToC] at h | some b => cases a <;> cases b <;> first | rfl | simp [exitKindToC] at h
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [stepModeToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [runStatusToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [flowKindToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [closeReasonToC] at h)
  · intro a b h; cases a with
    | none => cases b with | none => rfl | some b => cases b <;> simp [diagCodeToC] at h
    | some a => cases b with | none => cases a <;> simp [diagCodeToC] at h | some b => cases a <;> cases b <;> first | rfl | simp [diagCodeToC] at h
  · intro a b h; cases a with
    | none => cases b with | none => rfl | some b => cases b <;> simp [jsonErrorCodeToC] at h
    | some a => cases b with | none => cases a <;> simp [jsonErrorCodeToC] at h | some b => cases a <;> cases b <;> first | rfl | simp [jsonErrorCodeToC] at h

/-- Mechanical lockstep between Tier-2 `OGMR.Interface.Spec` and Tier-3 C11 `AbiSpec`:
    1. `scopedActionToCFunc` is injective on `ScopedAction` and maps every action to its exact
       individual `CFuncSpec` definition;
    2. Scoped callback matrix keys & backing are projected directly from `abstractScopedMatrix`;
    3. Sanitization firewall keys, codes, & backing are projected directly from `abstractSanitizationFirewall`
       and match every non-zero enumerator of `enumOgmrDiagnosticCode`;
    4. `enumOgmrStatus` matches `abstractStatuses.map (apiStatusToC ∘ AbstractStatusRow.apiStatus)` identically. -/
theorem abi_tables_lockstep_with_interface_spec :
    (∀ a1 a2 : ScopedAction, scopedActionToCFunc a1 = scopedActionToCFunc a2 → a1 = a2) ∧
    (scopedContextMatrix.map CScopedMatrixRow.key) = (OGMR.Interface.Spec.abstractScopedMatrix.map ScopedMatrixRow.key) ∧
    (scopedContextMatrix.map CScopedMatrixRow.funcName) =
      [ fnOgmrChannelOpenContextSetBandwidth.name, fnOgmrChannelOpenContextSetOutLocus.name,
        fnOgmrChannelOpenContextClose.name,
        fnOgmrInChannelContextSupply.name, fnOgmrInChannelContextSetOutLocus.name, fnOgmrInChannelContextClose.name,
        fnOgmrOutChannelContextConsume.name, fnOgmrOutChannelContextAddMatch.name,
        fnOgmrOutChannelContextSetOutLocus.name, fnOgmrOutChannelContextClose.name,
        fnOgmrLocusSinkWrite.name ] ∧
    (clampingFirewallTable.map CFirewallRow.key) = (OGMR.Interface.Spec.abstractSanitizationFirewall.map FirewallRow.key) ∧
    (clampingFirewallTable.map (fun r => (r.cDiagName, (diagCodeToC (some r.diagCode)).2))) =
      enumOgmrDiagnosticCode.itemsWithoutForce32.tail ∧
    (OGMR.Interface.Spec.abstractStatuses.map (fun r => apiStatusToC r.apiStatus)) =
      enumOgmrStatus.itemsWithoutForce32 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro a1 a2 h; cases a1 <;> cases a2 <;> first | rfl | (simp [scopedActionToCFunc] at h)

/-- Kernel-checked 64-bit `sizeof`, `alignof`, and `paddingBytes` verification for ALL 29 structs! -/
theorem abi_all_struct_layouts_verified :
    (structBytesView.sizeOf = 16 ∧ structBytesView.alignOf = 8 ∧ structBytesView.paddingBytes = 0) ∧
    (structStringView.sizeOf = 16 ∧ structStringView.alignOf = 8 ∧ structStringView.paddingBytes = 0) ∧
    (structRange.sizeOf = 16 ∧ structRange.alignOf = 8 ∧ structRange.paddingBytes = 0) ∧
    (structAllocator.sizeOf = 32 ∧ structAllocator.alignOf = 8 ∧ structAllocator.paddingBytes = 0) ∧
    (structContextDesc.sizeOf = 24 ∧ structContextDesc.alignOf = 8 ∧ structContextDesc.paddingBytes = 4) ∧
    (structParamDesc.sizeOf = 32 ∧ structParamDesc.alignOf = 8 ∧ structParamDesc.paddingBytes = 0) ∧
    (structConceptDesc.sizeOf = 40 ∧ structConceptDesc.alignOf = 8 ∧ structConceptDesc.paddingBytes = 0) ∧
    (structNodeDesc.sizeOf = 40 ∧ structNodeDesc.alignOf = 8 ∧ structNodeDesc.paddingBytes = 4) ∧
    (structChannelDesc.sizeOf = 32 ∧ structChannelDesc.alignOf = 8 ∧ structChannelDesc.paddingBytes = 4) ∧
    (structGraphChannelDesc.sizeOf = 40 ∧ structGraphChannelDesc.alignOf = 8 ∧ structGraphChannelDesc.paddingBytes = 4) ∧
    (structNamedPattern.sizeOf = 24 ∧ structNamedPattern.alignOf = 8 ∧ structNamedPattern.paddingBytes = 0) ∧
    (structJsonError.sizeOf = 24 ∧ structJsonError.alignOf = 8 ∧ structJsonError.paddingBytes = 4) ∧
    (structExecutionDesc.sizeOf = 32 ∧ structExecutionDesc.alignOf = 8 ∧ structExecutionDesc.paddingBytes = 4) ∧
    (structMeasureInfo.sizeOf = 24 ∧ structMeasureInfo.alignOf = 8 ∧ structMeasureInfo.paddingBytes = 4) ∧
    (structConceptInfo.sizeOf = 48 ∧ structConceptInfo.alignOf = 8 ∧ structConceptInfo.paddingBytes = 4) ∧
    (structConversionInfo.sizeOf = 24 ∧ structConversionInfo.alignOf = 8 ∧ structConversionInfo.paddingBytes = 0) ∧
    (structConversionRoute.sizeOf = 24 ∧ structConversionRoute.alignOf = 8 ∧ structConversionRoute.paddingBytes = 0) ∧
    (structNodeInfo.sizeOf = 40 ∧ structNodeInfo.alignOf = 8 ∧ structNodeInfo.paddingBytes = 0) ∧
    (structChannelInfo.sizeOf = 32 ∧ structChannelInfo.alignOf = 8 ∧ structChannelInfo.paddingBytes = 4) ∧
    (structGraphEntryInfo.sizeOf = 16 ∧ structGraphEntryInfo.alignOf = 8 ∧ structGraphEntryInfo.paddingBytes = 4) ∧
    (structInChannelOpenInfo.sizeOf = 48 ∧ structInChannelOpenInfo.alignOf = 8 ∧ structInChannelOpenInfo.paddingBytes = 4) ∧
    (structInChannelStepInfo.sizeOf = 72 ∧ structInChannelStepInfo.alignOf = 8 ∧ structInChannelStepInfo.paddingBytes = 4) ∧
    (structInChannelCloseInfo.sizeOf = 56 ∧ structInChannelCloseInfo.alignOf = 8 ∧ structInChannelCloseInfo.paddingBytes = 0) ∧
    (structOutChannelOpenInfo.sizeOf = 64 ∧ structOutChannelOpenInfo.alignOf = 8 ∧ structOutChannelOpenInfo.paddingBytes = 0) ∧
    (structOutChannelPulseInfo.sizeOf = 88 ∧ structOutChannelPulseInfo.alignOf = 8 ∧ structOutChannelPulseInfo.paddingBytes = 4) ∧
    (structOutChannelStreamInfo.sizeOf = 96 ∧ structOutChannelStreamInfo.alignOf = 8 ∧ structOutChannelStreamInfo.paddingBytes = 4) ∧
    (structOutChannelCloseInfo.sizeOf = 72 ∧ structOutChannelCloseInfo.alignOf = 8 ∧ structOutChannelCloseInfo.paddingBytes = 0) ∧
    (structLocusMergeEntry.sizeOf = 24 ∧ structLocusMergeEntry.alignOf = 8 ∧ structLocusMergeEntry.paddingBytes = 0) ∧
    (structDiagnostic.sizeOf = 32 ∧ structDiagnostic.alignOf = 8 ∧ structDiagnostic.paddingBytes = 4) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 9. Attribute-Reflected C11 Public Header (`ogmr.h`) & `_Static_assert` ABI Verifier Emitters -/

def joinLines (xs : List String) : String :=
  String.intercalate "\n" xs

def emitParamList (ps : List CParamSpec) : String :=
  if ps.isEmpty then "void"
  else String.intercalate ", " (ps.map (fun p => s!"{p.cType} {p.name}"))

private def cSanitizeComment (s : String) : String :=
  let noTicks := s.replace "`" ""
  let noNest := (noTicks.replace "*/" "* /").replace "/*" "/ *"
  let flat := (((noNest.replace "\r\n" " ").replace "\r" " ").replace "\n" " ").trimAscii.toString
  if flat.endsWith "\\" then flat ++ " " else flat

private def wrapWordsAux (maxWidth : Nat) (cur : String) (acc : List String) : List String → List String
  | [] => if cur.isEmpty then acc.reverse else (cur :: acc).reverse
  | w :: ws =>
    if cur.isEmpty then
      wrapWordsAux maxWidth w acc ws
    else if cur.length + 1 + w.length ≤ maxWidth then
      wrapWordsAux maxWidth (cur ++ " " ++ w) acc ws
    else
      wrapWordsAux maxWidth w (cur :: acc) ws

private def cCommentBlock (indent : String) (s : String) : List String :=
  let clean := cSanitizeComment s
  let words := (clean.splitOn " ").filter (fun w => !w.isEmpty)
  let budget := if indent.length + 6 < 96 then 96 - indent.length - 6 else 20
  match wrapWordsAux budget "" [] words with
  | [] => []
  | [line] => [s!"{indent}/* {line} */"]
  | first :: rest =>
    let safeLine (l : String) : String := if l.endsWith "\\" then l ++ " " else l
    [s!"{indent}/* {safeLine first}"] ++
      (rest.map (fun l => s!"{indent} * {safeLine l}")) ++
      [s!"{indent} */"]

private def emitHandleGroupsAux (prevCat : Option String) : List CHandleSpec → List String
  | [] => []
  | h :: hs =>
    let hdr : List String :=
      if prevCat == some h.category then []
      else
        let sep := if prevCat.isNone then [] else [""]
        sep ++ [s!"/* --- {h.category} --- */", ""]
    hdr ++ cCommentBlock "" h.doc ++ [s!"typedef struct {h.name}Impl* {h.name};"] ++
      emitHandleGroupsAux (some h.category) hs

private def cEnumValLiteral (v : Nat) : String :=
  if v == 0x7FFFFFFF then "0x7FFFFFFF" else toString v

private def cZeroLiteral (sizeBytes : Nat) : String :=
  if sizeBytes == 8 then "0ull" else "0u"

/-- Emits the authoritative pure-ASCII C11 public header `native/include/ogmr/ogmr.h` directly
    from attribute-reflected Lean `AbiSpec` entities (single source of truth). -/
def emitOgmrH
    (handles   : List CHandleSpec)
    (vIds      : List CValueIdSpec)
    (enums     : List CEnumSpec)
    (structs   : List CStructSpec)
    (callbacks : List CCallbackTypedefSpec)
    (functions : List CFuncSpec) : String :=
  let preamble : List String := [
    "/* AUTO-GENERATED FROM LEAN 4 (formal/OGMR/Bindings/AbiSpec.lean via ogmr_spec_gen) -- DO NOT EDIT MANUALLY */",
    s!"/* OGMR Core C11 ABI -- v{versionMajor}.{versionMinor}.{nativeVersionPatch} (Spec v{versionString}) */",
    "/*",
    " * Normative specification: see spec/c-api.md (and spec/interface.md, spec/runtime.md, spec/theory.md).",
    " * Key host integration invariants:",
    " *  - Natural platform struct packing is REQUIRED (do not include under #pragma pack(1)).",
    " *  - Output pointers (*out*) are cleared/zeroed on entry; all ogmr*AddRef(NULL) and",
    " *    ogmr*Release(NULL) calls are safe no-ops.",
    " *  - Custom OgmrAllocator (if non-NULL) requires all 3 callbacks; alignment is a non-zero power of 2;",
    " *    reallocate must leave ptr untouched on NULL failure; allocator.userdata must outlive OgmrContext",
    " *    and every derived Lexicon, Pattern, Graph, Adapter, Builder, and Execution.",
    " *  - Shared immutable handles (OgmrContext, OgmrLexicon, OgmrPattern, OgmrGraph, OgmrAdapter) are",
    " *    thread-safe for concurrent reads with order-independent atomic refcounting; OgmrAdapter is",
    " *    stateless and receives per-call world userdata on ogmrExecutionStep / ogmrExecutionCancel.",
    " *  - Single-owner mutable builders and each OgmrExecution require external synchronization;",
    " *    non-reentrancy is enforced per OgmrExecution (and per builder during allocator callbacks).",
    " *  - Scoped tokens (OgmrChannelOpenContext, OgmrInChannelContext, OgmrOutChannelContext, OgmrLocusSink) are valid only",
    " *    during their enclosing callback (OgmrOutChannelContext is NULL on read-only OUT(NONE) calls).",
    " *  - Callback payload pointers and their embedded views (inLocus, outLocus, params, entries) are",
    " *    borrowed only for the duration of the enclosing callback.",
    " */",
    "",
    "#ifndef OGMR_H",
    "#define OGMR_H",
    "",
    "#include <stddef.h>",
    "#include <stdint.h>",
    "",
    "/* ========================================================================= */",
    "/* 1. ABI Export, Calling Convention & Version                               */",
    "/* ========================================================================= */",
    "",
    s!"#define OGMR_VERSION_MAJOR {versionMajor}u",
    s!"#define OGMR_VERSION_MINOR {versionMinor}u",
    s!"#define OGMR_VERSION_PATCH {nativeVersionPatch}u",
    "",
    "#define OGMR_MAKE_VERSION(major, minor, patch) \\",
    "    ((((uint32_t)(major) & 0x3FFu) << 22) | (((uint32_t)(minor) & 0x3FFu) << 12) | ((uint32_t)(patch) & 0xFFFu))",
    "",
    "#define OGMR_VERSION \\",
    "    OGMR_MAKE_VERSION(OGMR_VERSION_MAJOR, OGMR_VERSION_MINOR, OGMR_VERSION_PATCH)",
    "",
    "#ifndef OGMR_API",
    "#  if defined(OGMR_STATIC)",
    "#    define OGMR_API",
    "#  elif defined(_WIN32) || defined(__CYGWIN__)",
    "#    if defined(OGMR_EXPORTS)",
    "#      define OGMR_API __declspec(dllexport)",
    "#    else",
    "#      define OGMR_API __declspec(dllimport)",
    "#    endif",
    "#  elif (defined(__GNUC__) && __GNUC__ >= 4) || defined(__clang__)",
    "#    define OGMR_API __attribute__((visibility(\"default\")))",
    "#  else",
    "#    define OGMR_API",
    "#  endif",
    "#endif",
    "",
    "#ifndef OGMR_CALL",
    "#  if defined(_WIN32) || defined(__CYGWIN__)",
    "#    define OGMR_CALL __cdecl",
    "#  else",
    "#    define OGMR_CALL",
    "#  endif",
    "#endif",
    "",
    "#ifdef __cplusplus",
    "extern \"C\" {",
    "#endif",
    "",
    "/* ========================================================================= */",
    "/* 2. Fundamental Value Types & Sentinels                                    */",
    "/* ========================================================================= */",
    "",
    "typedef uint32_t OgmrBool;",
    "#define OGMR_FALSE ((OgmrBool)0u)",
    "#define OGMR_TRUE  ((OgmrBool)1u)",
    "#define OGMR_STRLEN SIZE_MAX",
    ""
  ]
  let valueIdLines : List String :=
    (vIds.flatMap fun v =>
      cCommentBlock "" v.doc ++ [
        s!"typedef {v.underlyingType} {v.name};",
        s!"#define {v.sentinelMacro} (({v.name}){cZeroLiteral v.sizeBytes})"
      ]) ++ [""]
  let handleLines : List String := [
    "/* ========================================================================= */",
    s!"/* 3. Opaque Handles ({handles.length})                                                   */",
    "/* ========================================================================= */",
    ""
  ] ++ emitHandleGroupsAux none handles ++ [""]
  let enumLines : List String := [
    "/* ========================================================================= */",
    s!"/* 4. Enumerations ({enums.length} *_FORCE32 4-Byte Enums)                                */",
    "/* ========================================================================= */",
    ""
  ] ++ (enums.flatMap fun e =>
    let n := e.items.length
    let body := (e.items.zip (List.range n)).flatMap fun (it, i) =>
      let comma := if i + 1 < n then "," else ""
      let itemComment := if it.value == 0x7FFFFFFF then [] else cCommentBlock "    " it.doc
      itemComment ++ [s!"    {it.name} = {cEnumValLiteral it.value}{comma}"]
    cCommentBlock "" e.doc ++ [s!"typedef enum {e.name} \{"] ++ body ++ [s!"} {e.name};", ""])
  let structFwdLines : List String := [
    "/* ========================================================================= */",
    s!"/* 5. Callback Typedefs ({callbacks.length}) & Standard-Layout Structs ({structs.length})                   */",
    "/* ========================================================================= */",
    ""
  ] ++ (structs.map fun s => s!"typedef struct {s.name} {s.name};") ++ [""]
  let cbLines : List String :=
    (callbacks.map fun cb =>
      s!"typedef {cb.retType} (OGMR_CALL *{cb.name})({emitParamList cb.params});") ++ [""]
  let structDefLines : List String := structs.flatMap fun s =>
    let fields := s.fields.flatMap fun f =>
      cCommentBlock "    " f.doc ++ [s!"    {f.cType} {f.name};"]
    cCommentBlock "" s.doc ++ [s!"struct {s.name} \{"] ++ fields ++ ["};", ""]
  let fnLines : List String := [
    "/* ========================================================================= */",
    s!"/* 6. Exported C11 Functions ({functions.length})                                            */",
    "/* ========================================================================= */",
    ""
  ] ++ (CFuncGroup.all.flatMap fun grp =>
    let fns := functions.filter (fun f => f.group == grp)
    if fns.isEmpty then []
    else
      [s!"/* --- {grp.labelEn} ({fns.length}) --- */", ""] ++
      (fns.flatMap fun f =>
        cCommentBlock "" f.doc ++ [
          s!"OGMR_API {f.retType} OGMR_CALL {f.name}({emitParamList f.params});",
          ""
        ]))
  let epilogue : List String := [
    "#ifdef __cplusplus",
    "} /* extern \"C\" */",
    "#endif",
    "",
    "#endif /* OGMR_H */",
    ""
  ]
  joinLines (preamble ++ valueIdLines ++ handleLines ++ enumLines ++ structFwdLines ++ cbLines ++ structDefLines ++ fnLines ++ epilogue)

/-- Emits a freestanding C11 conformance test checking 1:1 agreement between attribute-reflected
    Lean `AbiSpec` entities and `native/include/ogmr/ogmr.h` (version macros & packing, sentinels,
    all opaque handles, 32-bit and 64-bit value IDs, enums, callback typedef signatures, 64-bit
    struct layouts and exact field types, and exact C11 function-pointer signatures for every
    reflected exported API). -/
def emitAbiVerifyC
    (handles   : List CHandleSpec)
    (vIds      : List CValueIdSpec)
    (enums     : List CEnumSpec)
    (structs   : List CStructSpec)
    (callbacks : List CCallbackTypedefSpec)
    (functions : List CFuncSpec) : String :=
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
    "_Static_assert(OGMR_STRLEN == SIZE_MAX, \"OGMR_STRLEN must equal SIZE_MAX\");"
  ] ++ (vIds.map (fun idSpec =>
      s!"_Static_assert({idSpec.sentinelMacro} == {cZeroLiteral idSpec.sizeBytes}, \"{idSpec.sentinelMacro} must be 0\");")) ++ [
    ""
  ]
  let handleLines : List String :=
    s!"/* All {handles.length} opaque pointer handles */" ::
    (handles.map (fun h =>
      s!"_Static_assert(sizeof({h.name}) == sizeof(void*), \"{h.name} must be an opaque pointer handle\");")) ++
    [ "" ]
  let idLines : List String :=
    s!"/* All {vIds.length} value IDs (32-bit and 64-bit) */" ::
    (vIds.map (fun idSpec =>
      s!"_Static_assert(sizeof({idSpec.name}) == {idSpec.sizeBytes}, \"{idSpec.name} must be {idSpec.sizeBytes} bytes\");")) ++
    [ "" ]
  let enumLines : List String := enums.flatMap (fun e =>
    let head := s!"_Static_assert(sizeof({e.name}) == 4, \"{e.name} must be 4 bytes\");"
    let vals := e.items.map (fun it =>
      s!"_Static_assert((uint32_t){it.name} == {it.value}u, \"{it.name} value mismatch\");")
    head :: vals ++ [""])
  let structLines : List String :=
    "/* 64-bit LP64/LLP64 struct layout checks (documented verified ABI is 64-bit; typedef/field-type checks remain unconditional on all targets) */" ::
    (structs.flatMap (fun s =>
      let sz := s!"_Static_assert(sizeof({s.name}) == {s.sizeOf}, \"sizeof({s.name}) != {s.sizeOf}\");"
      let al := s!"_Static_assert(alignof({s.name}) == {s.alignOf}, \"alignof({s.name}) != {s.alignOf}\");"
      let offs := s.fieldOffsets.map (fun (fname, off) =>
        s!"_Static_assert(offsetof({s.name}, {fname}) == {off}, \"offsetof({s.name}, {fname}) != {off}\");")
      let fTypedefs := s.fields.map (fun f =>
        s!"typedef {f.cType} CheckFieldType_{s.name}_{f.name};")
      [ "#if UINTPTR_MAX > 0xFFFFFFFFu", sz, al ] ++ offs ++ [ "#endif" ] ++ fTypedefs ++ [""]))
  let cbTypedefLines : List String :=
    s!"/* Exact C11 typedef signature checks for all {callbacks.length} callback function-pointer types */" ::
    (callbacks.map (fun cb =>
      s!"typedef {cb.retType} (OGMR_EXPECTED_CALL *CheckCb_{cb.name})({emitParamList cb.params});")) ++
    [ "" ]
  let handleBodyLines : List String :=
    "    /* Exact opaque handle pointer-to-struct type checks (rejects uintptr_t, void*, or swapped handles) */" ::
    (handles.map (fun h =>
      s!"    \{ struct {h.name}Impl** ph1 = ({h.name}*)0; {h.name}* ph2 = (struct {h.name}Impl**)0; (void)ph1; (void)ph2; }"))
  let idBodyLines : List String :=
    "    /* Exact value-ID (uint32_t / uint64_t) and OgmrBool type checks (rejects signedness or width mismatch) */" ::
    "    { uint32_t* pb1 = (OgmrBool*)0; OgmrBool* pb2 = (uint32_t*)0; (void)pb1; (void)pb2; }" ::
    (vIds.map (fun idSpec =>
      s!"    \{ {idSpec.underlyingType}* pi1 = ({idSpec.name}*)0; {idSpec.name}* pi2 = ({idSpec.underlyingType}*)0; (void)pi1; (void)pi2; }"))
  let cbBodyLines : List String :=
    callbacks.map (fun cb =>
      s!"    \{ CheckCb_{cb.name}* p1 = ({cb.name}*)0; {cb.name}* p2 = (CheckCb_{cb.name}*)0; (void)p1; (void)p2; }")
  let fieldBodyLines : List String :=
    structs.flatMap (fun s =>
      let checks := s.fields.map (fun f =>
        s!"        CheckFieldType_{s.name}_{f.name}* pf_{f.name} = &dummy.{f.name}; (void)pf_{f.name};")
      [ s!"    \{ {s.name} dummy = \{0};" ] ++ checks ++ [ "    }" ])
  let fnLines : List String :=
    s!"/* Exact C11 function-pointer signature checks for all {functions.length} exported C11 API functions */" ::
    (functions.map (fun f =>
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
    (functions.map (fun f =>
      s!"    \{ CheckFn_{f.name} p_{f.name} = &{f.name}; sink = (OgmrOpaqueFnPtr)p_{f.name}; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }")) ++
    [ "    return count;",
      "}",
      "" ]
  joinLines (headerLines ++ handleLines ++ idLines ++ enumLines ++ structLines ++ cbTypedefLines ++ fnLines)

end OGMR.AbiSpec
