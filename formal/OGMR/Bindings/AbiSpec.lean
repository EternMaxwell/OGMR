import OGMR.Spec.Attr
import OGMR.Runtime.Adapter
import OGMR.Runtime.Graph
import OGMR.Runtime.Engine.State
import OGMR.Interface.InterfaceSpec
import OGMR.Interface.JsonCodec
import OGMR.Interface.AdapterSpecialization

/-!
  # OGMR.Bindings.AbiSpec — Attribute-Reflected C11 Surface API & Binary ABI Specification (v1.0.0)

  Single source of truth for `native/include/ogmr/ogmr.h` (spec baseline `1.0`, `MAJOR.MINOR` locked;
  `OGMR_VERSION_PATCH` is an independent native implementation patch counter).

  Every extensible ABI entity is declared as an independent `@[ogmr_spec_item <slot> <order>]`
  definition — zero monolithic `allFunctions` / `allStructs` / `allEnums` / `generalAbiContracts`
  aggregation lists:
  - 12 opaque pointer handles (`abiOpaqueHandle`) and 5 value IDs (`abiValueId`, including 64-bit `OgmrChannelId`)
  - 3 header conventions (`abiHeaderConvention`), 9 general ABI contracts (`abiGeneralContract`,
    each carrying its own `title`), and 4 custom allocator rules (`abiAllocatorContract`)
  - 11 `*_FORCE32` 4-byte enumerations (`abiEnum`) linked via kernel-checked total bijections to
    their exact Lean semantic types (`ApiStatus`, `Option ExitKind`, `StepMode`, `RunStatus`,
    `FlowKind`, `CloseReason`, `Option DiagnosticCode`, `Option JsonErrorCode`,
    `ValidationErrorCode`, `AdapterStrictFlagValue`, `UnhandledLocusPolicy`)
  - 33 standard-layout structures (`abiStruct`) with kernel-checked 64-bit model `sizeof`,
    `alignof`, and padding (plus C11 `_Static_assert` field `offsetof` verification)
  - 89 exported core C11 functions (`abiFunction`) with preconditions, behavioral contracts,
    `OgmrStatus` matrices, and explicit CompCert-style `BackingRef` witnesses
  - 15 callback function-pointer typedefs (`abiCallbackTypedef`) and minimal C11 sketch (`abiUsageSketch`)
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
open OGMR.AdapterSpec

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
  | graph
  | adapter
  | scopedCallbacks
  | execution
  deriving DecidableEq, Repr

def CFuncGroup.all : List CFuncGroup :=
  [.context, .lexicon, .graph, .adapter, .scopedCallbacks, .execution]

theorem CFuncGroup.all_complete : ∀ g : CFuncGroup, g ∈ CFuncGroup.all := by
  intro g; cases g <;> decide

def CFuncGroup.labelEn : CFuncGroup → String
  | .context         => "Context Management"
  | .lexicon         => "Lexicon Authoring, Inspection & Lifecycle"
  | .graph           => "Graph Authoring, Composition, Inspection & Lifecycle"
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
  doc     : String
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
  enTexts cb   := cb.doc :: cb.retType :: cb.params.flatMap fun p => [p.cType, p.name]

/-! ## 1. Opaque Pointer Handles (12) & Value IDs (5) (`@[ogmr_spec_item]`) -/

@[ogmr_spec_item abiOpaqueHandle 10]
def handleOgmrContext : CHandleSpec :=
  { name := "OgmrContext", category := "Shared Immutable & Root",
    doc := "Root handle owning allocator policy, activation and precision settings, and Context-global Measure/Concept ID allocation." }

@[ogmr_spec_item abiOpaqueHandle 20]
def handleOgmrLexicon : CHandleSpec :=
  { name := "OgmrLexicon", category := "Shared Immutable & Root",
    doc := "Compiled immutable arbitrage-free lexicon with precomputed canonical optimal conversion routes, supporting read-only queries and canonical JSON export." }

@[ogmr_spec_item abiOpaqueHandle 30]
def handleOgmrGraph : CHandleSpec :=
  { name := "OgmrGraph", category := "Shared Immutable & Root",
    doc := "Compiled immutable flow graph G = (V, E) retaining its lossless authored surface, direct child subgraph instance DAG, node/channel provenance, and compiled Core IR (when entryCount >= 1); reusable in OgmrGraphBuilder for any entryCount >= 0, executable in ogmrExecutionCreate when entryCount >= 1, supporting read-only introspection and canonical flat JSON export." }

@[ogmr_spec_item abiOpaqueHandle 40]
def handleOgmrAdapter : CHandleSpec :=
  { name := "OgmrAdapter", category := "Shared Immutable & Root",
    doc := "Stateless immutable callback dispatch table (global fallbacks plus optional (locusTag, measureId, conceptId) specializations, strictFlags, classifyLocus, and unhandledLocusPolicy) reusable across Executions and worlds; world userdata is supplied per Step/Cancel call." }

@[ogmr_spec_item abiOpaqueHandle 50]
def handleOgmrLexiconBuilder : CHandleSpec :=
  { name := "OgmrLexiconBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Lexicon builder supporting atomic diamond import, atomic LoadJson, Clear reuse, and intact-across-Build editing." }

@[ogmr_spec_item abiOpaqueHandle 60]
def handleOgmrGraphBuilder : CHandleSpec :=
  { name := "OgmrGraphBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Unified graph authoring and nested subgraph composition builder supporting direct nodes, child OgmrGraph instances, unified channels, atomic LoadJson, Clear reuse, structured GetLastError diagnostics, and compilation into OgmrGraph." }

@[ogmr_spec_item abiOpaqueHandle 70]
def handleOgmrAdapterBuilder : CHandleSpec :=
  { name := "OgmrAdapterBuilder", category := "Single-Owner Mutable", isMutableBuilder := true,
    doc := "Stateless adapter builder supporting global callback setters, specialized IN/OUT/mergeLoci handlers, strictFlags, classifyLocus, unhandledLocusPolicy, Clear reuse, and intact-across-Build compilation into OgmrAdapter." }

@[ogmr_spec_item abiOpaqueHandle 80]
def handleOgmrExecution : CHandleSpec :=
  { name := "OgmrExecution", category := "Single-Owner Mutable",
    doc := "Execution instance receiving per-call world userdata on Step/Cancel, with zero Adapter callbacks on Create/Release and per-Execution non-reentrancy." }

@[ogmr_spec_item abiOpaqueHandle 90]
def handleOgmrChannelOpenContext : CHandleSpec :=
  { name := "OgmrChannelOpenContext", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning token valid only during an active inChannelOpen or outChannelOpen callback." }

@[ogmr_spec_item abiOpaqueHandle 100]
def handleOgmrInChannelContext : CHandleSpec :=
  { name := "OgmrInChannelContext", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning token valid only during an active inChannelStep callback." }

@[ogmr_spec_item abiOpaqueHandle 110]
def handleOgmrOutChannelContext : CHandleSpec :=
  { name := "OgmrOutChannelContext", category := "Scoped Callback Tokens",
    doc := "Stack-frame-scoped non-owning token valid only during an active outChannelPulse or outChannelStream callback on OUT(concept) (NULL on read-only OUT(NONE))." }

@[ogmr_spec_item abiOpaqueHandle 120]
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
    doc := "1-based local node identifier within an OgmrGraph or OgmrGraphBuilder (0 = OGMR_NODE_ID_NONE)." }

@[ogmr_spec_item abiValueId 40]
def valueIdOgmrInstanceId : CValueIdSpec :=
  { name := "OgmrInstanceId", underlyingType := "uint32_t", sizeBytes := 4,
    sentinelMacro := "OGMR_INSTANCE_ID_NONE",
    doc := "1-based local child subgraph instance identifier within an OgmrGraph or OgmrGraphBuilder (0 = OGMR_INSTANCE_ID_NONE)." }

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

def tcbAdapterBuild : BackingRef :=
  .tcb .gate4Conformance "ogmrAdapterBuilderBuild validation of global fallback / specialized handler completeness (rejecting partial global IN or OUT callback sets) and stateless immutable OgmrAdapter compilation"

@[ogmr_spec_item abiHeaderConvention 10]
def headerConvVersionMacros : CContractItem :=
  { key := "versionMacros",
    title := "Version Macros",
    doc := s!"`OGMR_VERSION_MAJOR = {versionMajor}` and `OGMR_VERSION_MINOR = {versionMinor}` lock the C11 header to specification baseline `v{specVersionString}`. `OGMR_VERSION_PATCH` is an independent 12-bit (`0..4095`) native implementation patch counter starting at `0` for bug fixes and optimizations without changing protocol semantics or binary ABI. `OGMR_MAKE_VERSION(major, minor, patch)` packs `(major:10 | minor:10 | patch:12)` into a `uint32_t` (`OGMR_VERSION`). Freestanding C11 `_Static_assert` checks macro values, enum widths and values, and 64-bit struct `sizeof`/`alignof`/`offsetof`; typed function-pointer assignments check exported-function and callback signature compatibility.",
    backing := [tcbAbi3A] }

@[ogmr_spec_item abiHeaderConvention 20]
def headerConvLinkageAndCallConv : CContractItem :=
  { key := "linkageAndCallConv",
    title := "Linkage & Calling Convention",
    doc := "Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`, and every callback function pointer uses `OGMR_CALL`. `OGMR_API` selects static linkage (`OGMR_STATIC`), Windows DLL import/export (`__declspec(dllimport)` / `__declspec(dllexport)` via `OGMR_EXPORTS`), or ELF/Mach-O default symbol visibility; `OGMR_CALL` selects `__cdecl` on Windows/Cygwin and the default C ABI elsewhere. Natural platform struct packing is required (do not include `ogmr.h` under `#pragma pack(1)`).",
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
    doc := "Every function accepting a non-NULL output handle, value ID, or output struct pointer (`out*`, including `*Info`, `OgmrConversionRoute`, `OgmrJsonError`, and `OgmrValidationError`) clears or zero-initializes it on entry (`NULL`, `0` / `OGMR_*_ID_NONE`, or all-zero fields) before validating other arguments.",
    backing := [.tcb .gate4Conformance "Output-pointer clearing to NULL / 0 / zero-initialized struct on function entry"] }

@[ogmr_spec_item abiGeneralContract 20]
def contractNullSafeRelease : CContractItem :=
  { key := "nullSafeRelease",
    title := "NULL-Safe AddRef/Release & Order Independence",
    doc := "All `ogmr*AddRef` and `ogmr*Release` functions accept `NULL` as a safe no-op. Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrGraph`, `OgmrAdapter`) use internal atomic reference counting, are retained internally by dependent objects, and may be released in any order. Once a handle's last reference is released (or a single-owner builder or `OgmrExecution` is passed to `ogmr*Release`), its usable lifetime ends and the pointer MUST NOT be passed to any API function (for example, `ogmrExecutionGetState` accepts `NULL` or a live `OgmrExecution`, never a released handle).",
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
    doc := "Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrGraph`, `OgmrAdapter`) are thread-safe for concurrent reads without external locks (`OgmrAdapter` is stateless; world userdata is supplied per Step/Cancel call). Single-owner mutable builders (`OgmrLexiconBuilder`, `OgmrGraphBuilder`, `OgmrAdapterBuilder`) and each `OgmrExecution` require external synchronization if accessed across threads. World `void* userdata` passed to `ogmrExecutionStep` or `ogmrExecutionCancel` need only remain valid for the duration of that single call.",
    backing := [.tcb .gate4Conformance "Host memory allocator & thread-safe immutable handle sharing"] }

@[ogmr_spec_item abiGeneralContract 60]
def contractBorrowedViews : CContractItem :=
  { key := "borrowedViews",
    title := "Borrowed Query & Sink View Lifetimes",
    doc := "Read-only query outputs (`*Info` structs containing `OgmrStringView`, `const OgmrMeasureId*`, `const OgmrParamDesc*`, `const double*`, or the borrowed child `OgmrGraph` handle in `OgmrInstanceInfo.graph`) perform no heap allocation and remain valid and thread-safe while the queried `OgmrLexicon` or `OgmrGraph` handle stays alive (call `ogmrGraphAddRef` to retain a borrowed child `OgmrGraph` independently). Callback payload pointers and their embedded views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) are borrowed only for the duration of the enclosing callback. UTF-8 slices passed to `OgmrStringSinkFn` by `ogmrLexiconDumpJson` or `ogmrGraphDumpJson` are valid only during that synchronous callback and are freed via the `OgmrContext` allocator before return.",
    backing := [tcbReadOnlyQuery, tcbJsonHost] }

@[ogmr_spec_item abiGeneralContract 70]
def contractCompileTimeExactness : CContractItem :=
  { key := "compileTimeExactness",
    title := "Compile-Time Exact Validation & Single-Rounding Materialization",
    doc := "Build-time validation and compilation (`ogmrLexiconBuilderBuild`, `ogmrGraphBuilderBuild`) run in exact rational arithmetic over the supplied IEEE-754 inputs. This covers sub-Markovian weight sums, no-arbitrage cycle checks, canonical APSP routes, parallel infinite-edge merging, zero-latency cycle contraction, and topology bandwidth solving. Outgoing `(node, exit)` binary64 weight sums in `(1, 1 + n * 2^-52]` (for example, `0.1 + 0.9`, whose exact IEEE-754 binary64 sum is `1 + 2^-55`) are accepted and lowered into Core IR via a deterministic water-filling projection that repeatedly decrements the largest current positive weight by 1 representable binary64 ULP, breaking equal-weight ties by smallest edge index, until the exact rational sum is `<= 1`, preserving strictly positive weights and exact authored weights in `OgmrGraph`. Finite positive `topologyBandwidth` values are materialized with a single round-to-nearest-even conversion clamped to `[DBL_TRUE_MIN, DBL_MAX]`.",
    backing := [.tcb .gate4Conformance "Exact rational build-time validation, APSP, topology bandwidth solver, and single-rounding binary64 materialization"] }

def tcbRuntimeBinary64 : BackingRef :=
  .tcb .gate4Conformance "Runtime binary64 ABI boundary: bounded termination, non-creation, downward-safe budget/dTau/cancelResidual projection, zero-allocation post-callback commit, <=16*DBL_MAX per-slot overflow saturation, <=1 ULP callback quantization, and sub-DBL_TRUE_MIN retained/omitted without zero-valued callbacks on continuous OUT(NONE) flushes and ogmrExecutionCancel slots (discrete spills project sub-DBL_TRUE_MIN downward to 0.0)"

@[ogmr_spec_item abiGeneralContract 80]
def contractRuntimeBinary64Boundary : CContractItem :=
  { key := "runtimeBinary64Boundary",
    title := "Runtime IEEE-754 Binary64 ABI Boundary & Non-Creation",
    doc := "Each `ogmrExecutionStep` terminates in bounded work (capped by `maxActivationsPerStep` and finite graph size), enforces non-creation, and commits post-callback state with zero heap allocation. All `double` inputs are evaluated at their exact IEEE-754 binary64 values, and downward-safe internal debits ensure total flows, consumptions, matches, residuals, and dissipations never exceed supplied measure. At the callback boundary, `budget` reports the downward-safe post-`FLOW` budget (capped at `DBL_MAX`) on `OUT(concept)`, coalesced or discrete dissipation on `OUT(NONE)`, and the `inChannelStep` ceiling on `IN` (`0.0` when `dTau == 0.0`, `+INFINITY` when unbounded `B_eff == +INFINITY` and `dTau > 0.0`, and for finite `B_eff` with `dTau > 0.0`, the downward-safe binary64 projection of the mathematical product `B_eff * dTau` saturated at `DBL_MAX` on finite overflow, e.g., `B_eff = DBL_MAX, dTau = 2.0` publishes `DBL_MAX`). For any `OUT(NONE)` output sink or `ogmrExecutionCancel` residual slot, values exceeding `DBL_MAX` drain in at most `16` finite `DBL_MAX` callbacks plus up to `4` representable residual parts (capped at `20` callbacks per sink per step or per cancelled slot, never emitting `INFINITY`); any excess above `16 * DBL_MAX` saturates in the authoritative internal ledger without further callback dispatch. Finite payouts (`<= DBL_MAX`) project downward (`<= exact`, within `<= 1 ULP`). Positive internal remainders below `DBL_TRUE_MIN` (`2^-1074`) are retained or omitted without emitting zero-valued callbacks on continuous `OUT(NONE)` flushes and `ogmrExecutionCancel` residual slots; on discrete `OUT(NONE)` spills, a positive sub-`DBL_TRUE_MIN` remainder projects downward to `0.0` at the C11 callback boundary.",
    backing := [tcbRuntimeBinary64] }

@[ogmr_spec_item abiGeneralContract 90]
def contractRuntimePrecisionAndDecay : CContractItem :=
  { key := "runtimePrecisionAndDecay",
    title := "Runtime Fixed-Width Precision & Analytical LIF Decay",
    doc := "Runtime numerical arithmetic uses fixed-width, heap-free representations. Core reserves fallible staging storage before callback settlement and commits the resulting state with zero heap allocation (matching the `OGMR_STATUS_OUT_OF_MEMORY` contract). For LIF nodes with `leak > 0.0`, the C11 runtime evaluates analytical exponential decay `exp(-leak * dTau)` (and analytical exponential threshold crossing under `OGMR_STEP_MODE_EXACT_SUBSTEP`). Within its bounded relative exponent window, node accumulators, channel queues, and persistent buffers conserve remainders without creating measure or dropping positive balances as dust. Ultra-sparse sub-window remainders beyond that dynamic range (as well as deep cancellation or non-dyadic reconvergence) remain conservatively buffered for subsequent-tick drain with downward-safe rounding, preserving non-creation and causal capacity. See [verification.md#tcb-tier3](verification.md#tcb-tier3) for formal reference-model and TCB comparisons.",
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
    doc := "`allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Graph, Adapter, Builder, and Execution derived from it (including temporary JSON parse/dump buffers).",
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
  | .outConsume       => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token)"
  | .outAddMatch      => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token)"
  | .outSetOutLocus   => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token)"
  | .outClose         => "`NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token)"
  | .locusWrite       => fallback

/-- C11 projection for the `Out-of-Scope` column of `scopedContextMatrix`. -/
def scopedActionOutOfScopeC : String :=
  "`OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token)"

/-- Mechanically projected C11 scoped callback validity matrix derived directly from Tier 2
    `OGMR.Interface.Spec.abstractScopedMatrix` (preserving exact keys, cells, and `BackingRef`s,
    with C11 `NULL`-context and cross-Context projections). -/
@[ogmr_spec_list abiScopedAction 10]
def scopedContextMatrix : List CScopedMatrixRow :=
  OGMR.Interface.Spec.abstractScopedMatrix.map fun r =>
    { key          := r.key
    , scopedAction := r.scopedAction
    , funcName     := scopedActionToCFunc r.scopedAction
    , inCh         := r.inCh
    , outConcept   := r.outConcept
    , outNone      := scopedActionOutNoneC r.outNone r.scopedAction
    , outOfScope   := scopedActionOutOfScopeC
    , backing      := r.backing }

def diagCodeToC : Option DiagnosticCode → String × Nat
  | none                     => ("OGMR_DIAGNOSTIC_CODE_NONE", 0)
  | some .bandwidthClamped   => ("OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED", 1)
  | some .suppliedClamped    => ("OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED", 2)
  | some .consumedClamped    => ("OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED", 3)
  | some .matchGainClamped   => ("OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED", 4)
  | some .activationLimitHit => ("OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", 5)
  | some .unhandledLocus     => ("OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS", 6)

/-- Exhaustive C11 projection for the `source` column of `clampingFirewallTable`:
    specializes each diagnostic row to its C11 entry point on Tier 3. -/
def firewallSourceC : OGMR.DiagnosticCode → String
  | .bandwidthClamped   => "`ogmrChannelOpenContextSetBandwidth` (`bandwidth`)"
  | .suppliedClamped    => "`ogmrInChannelContextSupply` (`amount`)"
  | .consumedClamped    => "`ogmrOutChannelContextConsume` (`amount`)"
  | .matchGainClamped   => "`ogmrOutChannelContextAddMatch` (`gain`)"
  | .activationLimitHit => "`ogmrExecutionStep` (`maxActivationsPerStep`)"
  | .unhandledLocus     => "Channel open / `OUT(NONE)` dispatch (classified `locusTag`)"

/-- Exhaustive C11 projection for the `invalidInput` column of `clampingFirewallTable`:
    focuses on IEEE-754 `NaN`/`+-INFINITY`, `DBL_MAX`-capped bounds, and C11 immediate rejections. -/
def firewallInvalidInputC : OGMR.DiagnosticCode → String
  | .bandwidthClamped   => "`NaN`, `-INFINITY`, or `< 0.0`"
  | .suppliedClamped    => "`NaN`, `+-INFINITY`, `< 0.0`, or finite `> budget`"
  | .consumedClamped    => "`NaN`, `+-INFINITY`, `< 0.0`, or finite `> budget`"
  | .matchGainClamped   => "Per-callback sum `> 1.0` (`NaN`, `+-INFINITY`, or `< 0.0` rejected immediately with `OGMR_STATUS_INVALID_ARGUMENT`)"
  | .activationLimitHit => "Step activation cap reached with ready work remaining"
  | .unhandledLocus     => "Classified `locusTag` has no matching global or specialized handler under configured `strictFlags`"

/-- Exhaustive C11 projection for the `coreAction` column of `clampingFirewallTable`:
    records only the C11 / IEEE-754 delta and links Tier 1 Section 4 for full clamping semantics. -/
def firewallCoreActionC : OGMR.DiagnosticCode → String
  | .bandwidthClamped   => "Clamps to `0.0` (`+INFINITY` stays unbounded; cf. `ogmrGraphBuilderAddChannel`, which rejects `NaN`/`< 0.0` with `OGMR_STATUS_INVALID_ARGUMENT` and lowers `0.0` to `+INFINITY`); see [runtime.md](runtime.md#input-clamping-and-diagnostics)"
  | .suppliedClamped    => "`NaN`/`+-INFINITY`/`< 0.0` -> `0.0`; finite `> budget` -> published `budget` (`0.0` at `dTau == 0.0`, `DBL_MAX`-saturated for finite `B_eff`); see [runtime.md](runtime.md#input-clamping-and-diagnostics)"
  | .consumedClamped    => "`NaN`/`+-INFINITY`/`< 0.0` -> `0.0`; finite `> budget` -> published `budget` (capped at `DBL_MAX`); see [runtime.md](runtime.md#input-clamping-and-diagnostics)"
  | .matchGainClamped   => "Rejects invalid `gain` before appending; normalizes per-callback sum `> 1.0` per [runtime.md](runtime.md#input-clamping-and-diagnostics)"
  | .activationLimitHit => "Defers remaining ready work with `channelId == OGMR_CHANNEL_ID_NONE`; see [runtime.md](runtime.md#input-clamping-and-diagnostics)"
  | .unhandledLocus     => "Emits `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` (`reported = (double)locusTag`, `clamped = 0.0`, `channelId = OGMR_CHANNEL_ID_NONE` for `OUT(NONE)`), skips `open`/`close`, routes `OUT(concept)` per `unhandledLocusPolicy` (`REST` preserving `flowKind`, or direct `OUT(NONE)`), closes `IN` with zero supply, and records unhandled `OUT(NONE)` directly into `dissipated`"

/-- Mechanically projected C11 IEEE-754 sanitization & diagnostic firewall table derived directly
    from Tier 2 `OGMR.Interface.Spec.abstractSanitizationFirewall` + `diagCodeToC`. -/
@[ogmr_spec_list abiFirewall 10]
def clampingFirewallTable : List CFirewallRow :=
  OGMR.Interface.Spec.abstractSanitizationFirewall.map fun r =>
    { key          := r.key
    , source       := firewallSourceC r.diagCode
    , invalidInput := firewallInvalidInputC r.diagCode
    , coreAction   := firewallCoreActionC r.diagCode
    , diagCode     := r.diagCode
    , cDiagName    := (diagCodeToC (some r.diagCode)).1
    , backing      := r.backing }

/-! ## 3. Authoritative Enumerations (11 Individual `@[ogmr_spec_item abiEnum]` Defs) -/

@[ogmr_spec_item abiEnum 10]
def enumOgmrStatus : CEnumSpec :=
  { name := "OgmrStatus"
  , role := .status
  , doc := "Uniform C11 status codes across authoring, JSON interchange, read-only query, scoped callback, and execution APIs."
  , items := [
      { name := "OGMR_STATUS_OK",                value := 0,          doc := "Operation succeeded." },
      { name := "OGMR_STATUS_INVALID_ARGUMENT",  value := 1,          doc := "NULL required pointer, empty name, invalid range/whitelist/arity, out-of-bounds index, cross-Context asset or live foreign callback token, 0 sentinel ID, unknown strictFlags bit or enum value, forbidden handler key/NULL combination, or NaN/invalid float, negative/non-finite dTau, or bandwidth < 0.0 on non-clamping operations (authored internal channels, dTau, ogmrOutChannelContextAddMatch gains, and builder scalars; by contrast, ogmrChannelOpenContextSetBandwidth, ogmrInChannelContextSupply, and ogmrOutChannelContextConsume clamp out-of-range/non-finite values with diagnostics)." },
      { name := "OGMR_STATUS_INVALID_STATE",     value := 2,          doc := "Expired callback token (regardless of former Context), wrong callback scope or disallowed action for the active channel role, or terminal Execution (FINISHED/CANCELLED)." },
      { name := "OGMR_STATUS_VALIDATION_FAILED", value := 3,          doc := "Lexicon arbitrage cycle, empty 0-node graph, sub-Markov weight sum > 1 + n * 2^-52, unreachable measure conversion, non-contractive zero-latency cycle, 0-entry graph or insufficient Adapter coverage in ogmrAdapterValidateGraph / ogmrExecutionCreate, incomplete or partial Adapter callback set in ogmrAdapterBuilderBuild, or malformed/invalid/cyclic JSON payload (builder build errors inspectable via ogmr*BuilderGetLastError)." },
      { name := "OGMR_STATUS_ALREADY_EXISTS",    value := 4,          doc := "Duplicate measure/concept name within a Lexicon namespace or conflicting distinct-ID name collision during atomic Import." },
      { name := "OGMR_STATUS_REENTRANT_CALL",    value := 5,          doc := "Execution call targeting an Execution executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder." },
      { name := "OGMR_STATUS_NOT_FOUND",         value := 6,          doc := "Unknown non-zero measure/concept/node/instance ID or absent symbol name in read-only lookup queries." },
      { name := "OGMR_STATUS_OUT_OF_MEMORY",     value := 7,          doc := "Memory allocation failed (allocator returned NULL)." },
      { name := "OGMR_STATUS_FORCE32",           value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 20]
def enumOgmrExitKind : CEnumSpec :=
  { name := "OgmrExitKind"
  , doc := "Outgoing edge exit discipline on internal graph channels."
  , items := [
      { name := "OGMR_EXIT_KIND_NONE",    value := 0,          doc := "Outgoing edge from an internal node without a concept (conceptId == 0)." },
      { name := "OGMR_EXIT_KIND_FLOW",    value := 1,          doc := "Static pre-split FLOW edge from a world-action node (conceptId != 0), sliced from dq (Q when B_eff == +INFINITY, else min(Q, max(0, B_eff * t_avail - D)) under Tier 1's piecewise available-window t_avail and earlier current-tick discharge D settlement rule)." },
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
  , doc := "Runtime clamping, activation-budget, and unhandled-locus diagnostic codes."
  , items := [
      { name := "OGMR_DIAGNOSTIC_CODE_NONE",                 value := 0,          doc := "Sentinel / no diagnostic." },
      { name := "OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED",    value := 1,          doc := "inChannelOpen or outChannelOpen bandwidth was NaN, -INFINITY, or < 0.0; clamped to 0.0 (sealed hold)." },
      { name := "OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED",     value := 2,          doc := "inChannelStep supplied amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]." },
      { name := "OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED",     value := 3,          doc := "outChannelPulse or outChannelStream consumed amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]." },
      { name := "OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED",   value := 4,          doc := "Sum of ogmrOutChannelContextAddMatch gains appended during one outChannelPulse or outChannelStream callback exceeded 1.0; normalized proportionally preserving pairwise ratios." },
      { name := "OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", value := 5,          doc := "Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work preserved for next step." },
      { name := "OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS",      value := 6,          doc := "Classified runtime locusTag had no matching global or specialized handler under configured strictFlags (reported = (double)locusTag, clamped = 0.0; channelId = channel ID for IN/OUT(concept) or OGMR_CHANNEL_ID_NONE for OUT(NONE))." },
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
      { name := "OGMR_JSON_ERROR_UNRESOLVED_REF",     value := 5,          doc := "Unknown measure, concept, external graph, inline subgraph, instance, or node index/name reference." },
      { name := "OGMR_JSON_ERROR_DUPLICATE_NAME",     value := 6,          doc := "Duplicate measure, concept, whitelist entry, parameter, inline subgraph, local node, or instance name." },
      { name := "OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE", value := 7,          doc := "Empty name, invalid range, non-finite scalar, weight outside [0, 1], bandwidth < 0, or negative threshold/leak." },
      { name := "OGMR_JSON_ERROR_VALIDATION_FAILED",  value := 8,          doc := "Semantic graph/lexicon invariant violation (e.g., empty 0-node graph, cyclic or over-depth (> 64) inline subgraphs, parameter count mismatch, incompatible exitKind, or static validation failure)." },
      { name := "OGMR_JSON_ERROR_FORCE32",            value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 90]
def enumOgmrValidationErrorCode : CEnumSpec :=
  { name := "OgmrValidationErrorCode"
  , doc := "Structured static validation error codes reported in OgmrValidationError by authoring builders and ogmrAdapterValidateGraph."
  , items := [
      { name := "OGMR_VALIDATION_ERROR_NONE",                   value := 0,          doc := "No validation error (zero-initialized sentinel)." },
      { name := "OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE",        value := 1,          doc := "Conversion graph contains a conversion cycle whose compounded conversion gain (prod(rate / (1 - loss))) exceeds 1." },
      { name := "OGMR_VALIDATION_ERROR_EMPTY_GRAPH",            value := 2,          doc := "Graph has no nodes at ogmrGraphBuilderBuild (or zero automatic IN entries at ogmrAdapterValidateGraph; non-empty 0-entry graphs are valid reusable subgraphs rejected only when validated for Execution)." },
      { name := "OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW",   value := 3,          doc := "Outgoing (node, exit) weight sum exceeds the 1 + n * 2^-52 binary64 rounding tolerance." },
      { name := "OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE",     value := 4,          doc := "Infinite-bandwidth zero-latency cycle fails contraction (< 1)." },
      { name := "OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION", value := 5,          doc := "Channel connects two measures with no valid conversion route in the bound Lexicon." },
      { name := "OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE",      value := 6,          doc := "Node measure is excluded by its concept's allowedMeasures whitelist." },
      { name := "OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE",     value := 7,          doc := "Explicit measureId is not registered in the bound Lexicon, measureId is omitted (0) without a single-element concept whitelist for auto-inheritance, or a referenced child-graph measure is absent from the builder's target Lexicon." },
      { name := "OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT",    value := 8,          doc := "Node parameter count does not match its concept's parameter specification." },
      { name := "OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND",      value := 9,          doc := "Channel exitKind is incompatible with its source node's concept presence." },
      { name := "OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT",     value := 10,         doc := "Concept ID is not registered in the bound Lexicon (on direct node authoring or subgraph instantiation)." },
      { name := "OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE",   value := 11,         doc := "Automatic IN entry measureId is not covered by the Adapter under its configured strictFlags and classifyLocus (measureId set)." },
      { name := "OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT",  value := 12,         doc := "OUT(concept) node (measureId, conceptId) is not covered by the Adapter under its configured strictFlags and classifyLocus (nodeId, measureId, conceptId set)." },
      { name := "OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE",     value := 13,         doc := "OUT(NONE)-emitting node measureId is not covered by the Adapter under its configured strictFlags, classifyLocus, and unhandledLocusPolicy (nodeId, measureId set)." },
      { name := "OGMR_VALIDATION_ERROR_FORCE32",                value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 100]
def enumOgmrAdapterStrictFlags : CEnumSpec :=
  { name := "OgmrAdapterStrictFlags"
  , doc := "Bitmask constants controlling static and runtime fallback restrictions on OgmrAdapter (passed as uint32_t to ogmrAdapterBuilderSetStrictFlags; default 0 = OGMR_ADAPTER_STRICT_NONE)."
  , items := [
      { name := "OGMR_ADAPTER_STRICT_NONE",              value := 0,          doc := "No strict fallback restrictions (v1.0-compatible default; global fallbacks permitted everywhere)." },
      { name := "OGMR_ADAPTER_STRICT_IN",                value := 1,          doc := "Disallow global (0, 0) IN fallback; require specialized InHandler(L, m) coverage for automatic IN entries." },
      { name := "OGMR_ADAPTER_STRICT_OUT_CONCEPT",       value := 2,          doc := "Disallow global (0, 0, 0) OUT fallback for OUT(concept) nodes; concept-wildcard (L, 0, c) handlers remain permitted." },
      { name := "OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT", value := 4,          doc := "Disallow both global (0, 0, 0) fallback and (L, 0, c) concept-wildcard handlers; require exact (L, m, c) OUT(concept) handlers (implies OGMR_ADAPTER_STRICT_OUT_CONCEPT)." },
      { name := "OGMR_ADAPTER_STRICT_OUT_NONE",          value := 8,          doc := "Disallow default OutHandler(0, 0, 0) and global outChannelPulse/outChannelStream fallback for OUT(NONE); require per-measure OutHandler(L, m, 0)." },
      { name := "OGMR_ADAPTER_STRICT_LOCUS_TOTAL",       value := 16,         doc := "Require locus-wildcard (L == 0) coverage during static validation alongside any locus-specific (L != 0) handlers, guaranteeing total runtime dispatch with zero UNHANDLED_LOCUS occurrences." },
      { name := "OGMR_ADAPTER_STRICT_DEFAULT",           value := 3,          doc := "Recommended strict preset combining OGMR_ADAPTER_STRICT_IN | OGMR_ADAPTER_STRICT_OUT_CONCEPT (0x03)." },
      { name := "OGMR_ADAPTER_STRICT_ALL",               value := 31,         doc := "Mask of all five defined strict bits (0x1F)." },
      { name := "OGMR_ADAPTER_STRICT_FORCE32",           value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

@[ogmr_spec_item abiEnum 110]
def enumOgmrUnhandledLocusPolicy : CEnumSpec :=
  { name := "OgmrUnhandledLocusPolicy"
  , doc := "Runtime routing policy applied when an arriving OUT(concept) channel's classified locusTag has no matching handler (default 0 = OGMR_UNHANDLED_LOCUS_POLICY_REST)."
  , items := [
      { name := "OGMR_UNHANDLED_LOCUS_POLICY_REST",     value := 0,          doc := "Emit OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS and route arriving OUT(concept) measure to the node's REST exit preserving flowKind (unrouted REST spills to OUT(NONE) as usual)." },
      { name := "OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE", value := 1,          doc := "Emit OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS and dissipate arriving OUT(concept) measure directly to OUT(NONE), bypassing downstream REST edges." },
      { name := "OGMR_UNHANDLED_LOCUS_POLICY_FORCE32",  value := 0x7FFFFFFF, doc := "Forces 32-bit enumeration width." }
    ] }

/-! ## 4. Authoritative Standard-Layout Structs (33 Individual `@[ogmr_spec_item abiStruct]` Defs) -/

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

-- Authoring Inputs (*Desc) & JSON Helpers (7)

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
  { name := "OgmrNodeDesc", doc := "Graph node descriptor for ogmrGraphBuilderAddNode."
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
  { name := "OgmrChannelDesc", doc := "Directed internal channel descriptor connecting any two unified nodes (local or instantiated) in OgmrGraphBuilder."
  , fields := [
      { name := "fromNodeId", cType := "OgmrNodeId",   kind := .u32,    doc := "1-based unified source node ID in OgmrGraphBuilder (must != 0)." },
      { name := "toNodeId",   cType := "OgmrNodeId",   kind := .u32,    doc := "1-based unified target node ID in OgmrGraphBuilder (must != 0)." },
      { name := "exitKind",   cType := "OgmrExitKind", kind := .enum32, doc := "NONE for internal source; FLOW, MATCH, or REST for concept source." },
      { name := "weight",     cType := "double",       kind := .f64,    doc := "Finite sub-Markovian weight in [0.0, 1.0]." },
      { name := "bandwidth",  cType := "double",       kind := .f64,    doc := "Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote infinite bandwidth)." }
    ] }

@[ogmr_spec_item abiStruct 110]
def structNamedGraph : CStructSpec :=
  { name := "OgmrNamedGraph", doc := "Named compiled OgmrGraph entry supplied to ogmrGraphBuilderLoadJson for external subgraph references."
  , fields := [
      { name := "name",  cType := "OgmrStringView", kind := .stringView, doc := "Required non-empty unique UTF-8 graph identifier referenced by graph JSON instances." },
      { name := "graph", cType := "OgmrGraph",      kind := .ptr,        doc := "Required non-NULL compiled OgmrGraph handle from the same OgmrContext." }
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

-- Read-Only Query Outputs (*Info & ConversionRoute) (8)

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
  { name := "OgmrNodeInfo", doc := "Read-only node metadata and provenance borrowed from an OgmrGraph."
  , fields := [
      { name := "id",           cType := "OgmrNodeId",     kind := .u32, doc := "1-based local node identifier within the OgmrGraph." },
      { name := "instanceId",   cType := "OgmrInstanceId", kind := .u32, doc := "0 for a direct local node, or the owning 1-based child OgmrInstanceId." },
      { name := "sourceNodeId", cType := "OgmrNodeId",     kind := .u32, doc := "0 for a direct local node, or the 1-based OgmrNodeId within the child OgmrGraph when instanceId != 0." },
      { name := "measureId",    cType := "OgmrMeasureId",  kind := .u32, doc := "Resolved Context-unique measure identifier." },
      { name := "conceptId",    cType := "OgmrConceptId",  kind := .u32, doc := "0 for internal node, else Context-unique concept identifier." },
      { name := "paramCount",   cType := "uint32_t",       kind := .u32, doc := "Parameter count (0 for internal node)." },
      { name := "threshold",    cType := "double",         kind := .f64, doc := "LIF threshold >= 0.0." },
      { name := "leak",         cType := "double",         kind := .f64, doc := "LIF leak rate >= 0.0." },
      { name := "params",       cType := "const double*",  kind := .ptr, doc := "Borrowed parameter array valid while the owning OgmrGraph is alive (NULL when paramCount == 0)." }
    ] }

@[ogmr_spec_item abiStruct 190]
def structChannelInfo : CStructSpec :=
  { name := "OgmrChannelInfo", doc := "Read-only internal channel metadata and provenance from an OgmrGraph."
  , fields := [
      { name := "fromNodeId", cType := "OgmrNodeId",     kind := .u32,    doc := "1-based unified source node identifier within the OgmrGraph." },
      { name := "toNodeId",   cType := "OgmrNodeId",     kind := .u32,    doc := "1-based unified target node identifier within the OgmrGraph." },
      { name := "exitKind",   cType := "OgmrExitKind",   kind := .enum32, doc := "Exit discipline (NONE, FLOW, MATCH, or REST)." },
      { name := "instanceId", cType := "OgmrInstanceId", kind := .u32,    doc := "0 for a direct channel added via ogmrGraphBuilderAddChannel, or the owning 1-based child OgmrInstanceId for an expanded child channel." },
      { name := "weight",     cType := "double",         kind := .f64,    doc := "Authored sub-Markovian edge weight in [0.0, 1.0]." },
      { name := "bandwidth",  cType := "double",         kind := .f64,    doc := "Positive internal channel capacity in (0.0, +INFINITY]." }
    ] }

@[ogmr_spec_item abiStruct 195]
def structInstanceInfo : CStructSpec :=
  { name := "OgmrInstanceInfo", doc := "Read-only direct child subgraph instance metadata borrowed from an OgmrGraph."
  , fields := [
      { name := "id",          cType := "OgmrInstanceId", kind := .u32, doc := "1-based local child subgraph instance identifier within the parent OgmrGraph." },
      { name := "firstNodeId", cType := "OgmrNodeId",     kind := .u32, doc := "1-based starting OgmrNodeId in the parent OgmrGraph for this instance's contiguous node slice." },
      { name := "nodeCount",   cType := "uint32_t",       kind := .u32, doc := "Number of nodes contributed by this child instance (matches ogmrGraphGetNodeCount(graph))." },
      { name := "graph",       cType := "OgmrGraph",      kind := .ptr, doc := "Borrowed non-NULL child OgmrGraph handle valid while the parent OgmrGraph is alive (call ogmrGraphAddRef to retain independently)." }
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
      { name := "entryIndex",        cType := "uint32_t",      kind := .u32,       doc := "0-based canonical automatic IN entry index in [0, entryCount)." },
      { name := "entryCount",        cType := "uint32_t",      kind := .u32,       doc := "Total number of automatic IN entries in the Graph." },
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
      { name := "budget",    cType := "double",        kind := .f64,       doc := "Published binary64 supply ceiling for this step: 0.0 when dTau == 0.0, +INFINITY when unbounded (B_eff == +INFINITY) and dTau > 0.0, and for finite B_eff with dTau > 0.0, the downward-safe binary64 projection of the mathematical product B_eff * dTau saturated at DBL_MAX on finite overflow (e.g., B_eff = DBL_MAX, dTau = 2.0 publishes DBL_MAX)." },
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
  { name := "OgmrOutChannelPulseInfo", doc := "Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId == 0 denotes discrete read-only OUT(NONE) dissipation). Downstream exit weights are never exposed."
  , fields := [
      { name := "channelId",  cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32,       doc := "Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for discrete read-only OUT(NONE)." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32,       doc := "Clamped parameter count (0 for OUT(NONE))." },
      { name := "params",     cType := "const double*", kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "budget",     cType := "double",        kind := .f64,       doc := "Downward-safe post-FLOW budget (1 - W_flow) * Q (capped at DBL_MAX) for OUT(concept), or the downward-safe binary64 projection of the discrete OUT(NONE) spill (possibly overflow-chunked across up to 20 callbacks, or 0.0 for positive sub-DBL_TRUE_MIN remainders; see Section 1.1)." },
      { name := "inLocus",    cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned upstream arrival locus (never overwritten by outLocus)." },
      { name := "outLocus",   cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned persistent world-owned outLocus (equals inLocus on OUT(NONE))." },
      { name := "sourceTag",  cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 260]
def structOutChannelStreamInfo : CStructSpec :=
  { name := "OgmrOutChannelStreamInfo", doc := "Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite B_eff, or coalesced continuous OUT(NONE) when conceptId == 0). Downstream exit weights are never exposed."
  , fields := [
      { name := "channelId",  cType := "OgmrChannelId", kind := .u64,       doc := "1-based monotonic per-Execution channel correlation key." },
      { name := "measureId",  cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID." },
      { name := "conceptId",  cType := "OgmrConceptId", kind := .u32,       doc := "Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for continuous read-only OUT(NONE)." },
      { name := "paramCount", cType := "uint32_t",      kind := .u32,       doc := "Clamped parameter count (0 for OUT(NONE))." },
      { name := "params",     cType := "const double*", kind := .ptr,       doc := "Immutable clamped parameter array (NULL when paramCount == 0)." },
      { name := "dTau",       cType := "double",        kind := .f64,       doc := "Downward-safe binary64 projection of the channel's available time window (t_avail >= 0.0) on OUT(concept), subject to Tier 1's piecewise t_avail and earlier current-tick discharge (D) settlement rule, or longest pending active window on coalesced continuous OUT(NONE)." },
      { name := "budget",     cType := "double",        kind := .f64,       doc := "Downward-safe post-FLOW sliced budget (1 - W_flow) * dq (with dq = Q when B_eff == +INFINITY, else min(Q, max(0, B_eff * t_avail - D)) under Tier 1's piecewise t_avail and earlier current-tick discharge (D) settlement rule; capped at DBL_MAX) for OUT(concept), or coalesced dissipation for OUT(NONE)." },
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
      { name := "weight", cType := "double",        kind := .f64,       doc := "Unnormalized non-negative binary64 measure weight (need not sum to 1). Core selects entries and evaluates the default first-maximum-weight fallback using internal logical positive weights, then may commonly rescale entries[i].weight to fit binary64; extremely small relative weights can project to 0.0, so custom mergeLoci callbacks must tolerate 0.0 weight entries." }
    ] }

@[ogmr_spec_item abiStruct 290]
def structDiagnostic : CStructSpec :=
  { name := "OgmrDiagnostic", doc := "Runtime clamping, activation-budget, and unhandled-locus diagnostic payload."
  , fields := [
      { name := "code",      cType := "OgmrDiagnosticCode", kind := .enum32, doc := "Diagnostic code (1..6)." },
      { name := "channelId", cType := "OgmrChannelId",      kind := .u64,    doc := "Triggering channel correlation ID (OGMR_CHANNEL_ID_NONE for ACTIVATION_LIMIT_HIT and OUT(NONE) UNHANDLED_LOCUS)." },
      { name := "reported",  cType := "double",             kind := .f64,    doc := "Raw Adapter submitted value, gain sum, activation cap, or (double)locusTag for UNHANDLED_LOCUS." },
      { name := "clamped",   cType := "double",             kind := .f64,    doc := "Clamped value applied by Core (0.0 for UNHANDLED_LOCUS)." },
      { name := "sourceTag", cType := "uint64_t",           kind := .u64,    doc := "Execution sourceTag." }
    ] }

@[ogmr_spec_item abiStruct 300]
def structValidationError : CStructSpec :=
  { name := "OgmrValidationError", doc := "Zero-allocation structured static validation error reported via builder GetLastError and ogmrAdapterValidateGraph."
  , fields := [
      { name := "code",        cType := "OgmrValidationErrorCode", kind := .enum32, doc := "Structured validation error code (OGMR_VALIDATION_ERROR_NONE when none)." },
      { name := "instanceId",  cType := "OgmrInstanceId",          kind := .u32,    doc := "0 for a direct local node, a non-instance error, or a JSON validation error inside an inline nested subgraph; otherwise the owning 1-based child OgmrInstanceId." },
      { name := "nodeId",      cType := "OgmrNodeId",              kind := .u32,    doc := "Offending unified 1-based builder OgmrNodeId (0 when not applicable or when a JSON validation error occurred inside an inline nested subgraph rather than at a root-graph node)." },
      { name := "exitKind",    cType := "OgmrExitKind",            kind := .enum32, doc := "Offending exit kind (OGMR_EXIT_KIND_NONE when not applicable)." },
      { name := "measureId",   cType := "OgmrMeasureId",           kind := .u32,    doc := "Primary or source measure ID involved (0 when not applicable)." },
      { name := "toMeasureId", cType := "OgmrMeasureId",           kind := .u32,    doc := "Target measure ID for unreachable conversion or cycle (0 when not applicable)." },
      { name := "conceptId",   cType := "OgmrConceptId",           kind := .u32,    doc := "Offending concept ID (0 when not applicable)." },
      { name := "value",       cType := "double",                  kind := .f64,    doc := "Offending numeric value such as overflowing weight sum or cycle gain (0.0 when not applicable). For OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE, while exact rational validation proves cycle gain > 1, this binary64 double diagnostic may round to 1.0 for sub-ULP arbitrage gains (e.g., rate 1, loss 2^-54), so callers MUST key on code == OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE rather than asserting value > 1.0." }
    ] }

@[ogmr_spec_item abiStruct 310]
def structCancelResidualInfo : CStructSpec :=
  { name := "OgmrCancelResidualInfo", doc := "Topology-agnostic positive residual measure drained during ogmrExecutionCancel, delivered to optional cancelResidual."
  , fields := [
      { name := "measureId", cType := "OgmrMeasureId", kind := .u32,       doc := "Context-unique measure ID of the cancelled residual." },
      { name := "amount",    cType := "double",        kind := .f64,       doc := "Downward-safe finite positive residual amount in [DBL_TRUE_MIN, DBL_MAX], governed by the binary64 overflow chunking, downward projection, and sub-DBL_TRUE_MIN omission rules in Section 1.1." },
      { name := "locus",     cType := "OgmrBytesView", kind := .bytesView, doc := "16-byte aligned locus where the residual was held (output channel outLocus, node locus or initLocus, internal buffer locus, or token locus)." },
      { name := "sourceTag", cType := "uint64_t",      kind := .u64,       doc := "Execution sourceTag." }
    ] }

-- Specialized Adapter Handler Bundles (2)

@[ogmr_spec_item abiStruct 320]
def structInHandler : CStructSpec :=
  { name := "OgmrInHandler", doc := "Specialized IN channel handler bundle registered via ogmrAdapterBuilderSetInHandler."
  , fields := [
      { name := "open",  cType := "OgmrInChannelOpenFn",  kind := .ptr, doc := "Optional IN open callback (NULL = default +INFINITY bandwidth, outLocus = inLocus, stay open)." },
      { name := "step",  cType := "OgmrInChannelStepFn",  kind := .ptr, doc := "Required non-NULL IN step callback." },
      { name := "close", cType := "OgmrInChannelCloseFn", kind := .ptr, doc := "Optional IN close callback (NULL = no-op)." }
    ] }

@[ogmr_spec_item abiStruct 330]
def structOutHandler : CStructSpec :=
  { name := "OgmrOutHandler", doc := "Unified specialized OUT handler bundle registered via ogmrAdapterBuilderSetOutHandler for both OUT(concept) (conceptId != 0) and OUT(NONE) (conceptId == 0)."
  , fields := [
      { name := "open",   cType := "OgmrOutChannelOpenFn",   kind := .ptr, doc := "Required non-NULL when conceptId != 0; MUST be NULL when conceptId == 0 (OUT(NONE))." },
      { name := "pulse",  cType := "OgmrOutChannelPulseFn",  kind := .ptr, doc := "Required non-NULL pulse settlement callback." },
      { name := "stream", cType := "OgmrOutChannelStreamFn", kind := .ptr, doc := "Required non-NULL stream settlement callback." },
      { name := "close",  cType := "OgmrOutChannelCloseFn",  kind := .ptr, doc := "Required non-NULL when conceptId != 0; MUST be NULL when conceptId == 0 (OUT(NONE))." }
    ] }

/-! ## 5. Exported C11 Functions (89 Individual `@[ogmr_spec_item abiFunction]` Defs) -/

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

-- 5.2 LexiconBuilder (10)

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
    doc := "Atomically imports all measures, concepts, and conversions from `sourceLexicon`, preserving IDs. Repeated imports of the same ID are idempotent; resets the previous `GetLastError` diagnostic on entry, and on failure leaves prior staged authored content and Context ID allocator state unchanged.",
    preconditions := ["`builder` and `sourceLexicon` MUST be non-NULL and belong to the same `OgmrContext`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "All symbols and conversions merged."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, `sourceLexicon == NULL`, or cross-Context mismatch."),
      ("OGMR_STATUS_ALREADY_EXISTS", "Distinct IDs share the same name within the Measure or Concept namespace (leaves prior staged authored content and Context ID allocator state unchanged)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (leaves prior staged authored content and Context ID allocator state unchanged).")
    ],
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.lexiconBuilderImport_collision_iff, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 60]
def fnOgmrLexiconBuilderAddMeasure : CFuncSpec :=
  { name := "ogmrLexiconBuilderAddMeasure", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrStringView", name := "name" }, { cType := "OgmrMeasureId*", name := "outMeasureId" }],
    doc := "Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content and Context ID allocator state unchanged.",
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
    doc := "Adds a directed conversion edge `(fromId -> toId)` with conversion `rate` and fractional `loss`. Parallel edges are permitted; compilation selects the canonical optimal route. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content and Context ID allocator state unchanged.",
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
    doc := "Registers a named concept in `builder` with an optional measure whitelist and validated parameter range descriptors, writing its Context-unique `OgmrConceptId`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content and Context ID allocator state unchanged.",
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
    doc := "Parses and validates an `ogmr-lexicon/1.0.0` UTF-8 JSON document (`OGMR_STRLEN` permitted; see `spec/interface.md` Section 4 and `spec/schemas/`), optionally importing `imports` first, and atomically replaces staged content on success. Resets the previous `GetLastError` diagnostic on entry; temporary parse buffers use the `OgmrContext` allocator and are freed before return. On failure, leaves prior staged authored content and Context ID allocator state unchanged, populates `*outError` (`OgmrJsonError`, if non-NULL), and records any semantic validation failure in `ogmrLexiconBuilderGetLastError`.",
    preconditions := ["`builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).", "`importCount == 0 || imports != NULL`; every `imports[i]` MUST be non-NULL and belong to the same `OgmrContext` as `builder`.", "`json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "JSON parsed, validated, and atomically loaded into `builder`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, invalid `imports` span or NULL/cross-Context import handle, or invalid `json` view (`length > 0 && data == NULL`)."),
      ("OGMR_STATUS_VALIDATION_FAILED", "JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; semantic failures also update `GetLastError`; leaves prior staged authored content and Context ID allocator state unchanged)."),
      ("OGMR_STATUS_ALREADY_EXISTS", "Distinct-ID name collision across `imports` (leaves prior staged authored content and Context ID allocator state unchanged)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (leaves prior staged authored content and Context ID allocator state unchanged).")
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
    doc := "Validates global no-arbitrage in exact rational arithmetic (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical optimal conversion routes into an immutable `OgmrLexicon`. Preserves prior staged authored content, resets `ogmrLexiconBuilderGetLastError` on entry (when accepted), and records a structured `OgmrValidationError` whenever validation fails (non-validation failures such as a `NULL` `outLexicon` returning `OGMR_STATUS_INVALID_ARGUMENT` or `OGMR_STATUS_OUT_OF_MEMORY` do not produce a validation error; always key on `code`, see `OgmrValidationError.value`).",
    preconditions := ["`builder` and `outLexicon` MUST be non-NULL (`*outLexicon` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable `OgmrLexicon` built and written to `*outLexicon`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outLexicon == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "A conversion cycle with exact rational `prod(rate / (1 - loss)) > 1` exists (recorded as `OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE` in `GetLastError`; key on `code` rather than `value > 1.0`)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.builder_lastError_contract_sound, .proven `OGMR.theorem2_no_arbitrage_iff, .proven `OGMR.compileApsp_canonical_optimal_and_invariant, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 115]
def fnOgmrLexiconBuilderGetLastError : CFuncSpec :=
  { name := "ogmrLexiconBuilderGetLastError", group := .lexicon, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrLexiconBuilder", name := "builder" }, { cType := "OgmrValidationError*", name := "outError" }],
    doc := "Copies the most recent structured static validation error stored on `builder` into `*outError` without allocating or mutating builder state. Read-only queries preserve the stored diagnostic; an accepted mutable builder operation resets the previous diagnostic on entry and records a new structured validation error when validation fails (zeroed initially and after `Clear` or any non-failing mutable operation).",
    preconditions := ["`builder` and `outError` MUST be non-NULL (`*outError` zero-initialized on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Structured validation error copied into `*outError` (`code == OGMR_VALIDATION_ERROR_NONE` if none)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outError == NULL` (`*outError` zeroed when non-NULL)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.builder_lastError_contract_sound, tcbAbi3A, tcbHostGuard] }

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
    doc := "Atomically decrements the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Graphs and Builders).",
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
    doc := "Serializes `lexicon` to canonical `ogmr-lexicon/1.0.0` UTF-8 JSON (see `spec/interface.md` Section 4 and `spec/schemas/`) using its `OgmrContext` allocator, delivers the borrowed UTF-8 slice synchronously to `OgmrStringSinkFn` `sink(userdata, text)`, and frees all temporary buffers before returning.",
    preconditions := ["`lexicon` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Canonical JSON delivered synchronously to `sink`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `sink == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while serializing JSON (`sink` not called).")
    ],
    backing := [.proven `OGMR.lexicon_json_roundtrip_complete, tcbAbi3A, tcbJsonHost, tcbHostGuard] }

-- 5.4 GraphBuilder (10)

@[ogmr_spec_item abiFunction 270]
def fnOgmrGraphBuilderCreate : CFuncSpec :=
  { name := "ogmrGraphBuilderCreate", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrLexicon", name := "lexicon" }, { cType := "OgmrGraphBuilder*", name := "outBuilder" }],
    doc := "Creates a single-owner mutable `OgmrGraphBuilder` bound to compiled `lexicon`.",
    preconditions := ["`lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Graph builder created."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` or `outBuilder == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 280]
def fnOgmrGraphBuilderAddNode : CFuncSpec :=
  { name := "ogmrGraphBuilderAddNode", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "const OgmrNodeDesc*", name := "desc" }, { cType := "OgmrNodeId*", name := "outNodeId" }],
    doc := "Adds a direct local node (`instanceId == 0`) to `builder`, validating its measure against the concept whitelist and checking parameter arity, and writes its 1-based unified `OgmrNodeId`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content unchanged and records any structured validation error in `GetLastError`.",
    preconditions := ["`builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).", "`threshold` and `leak` MUST be finite and `>= 0.0`.", "If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramCount`, all `params[i]` MUST be finite (clamped to `concept.params[i].range` on build), and `measureId` MUST satisfy the concept's `allowedMeasures` whitelist (`0` permitted iff `allowedMeasureCount == 1`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node added and 1-based unified ID written to `*outNodeId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, missing measure when not uniquely auto-inheritable, measure excluded by concept whitelist, wrong `paramCount`, negative/non-finite `threshold` or `leak`, or non-finite concept `params[i]`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon` (recording `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` or `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` in `GetLastError`)."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.builder_lastError_contract_sound, .proven `OGMR.validatePattern_node_contracts_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 290]
def fnOgmrGraphBuilderAddInstance : CFuncSpec :=
  { name := "ogmrGraphBuilderAddInstance", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "OgmrGraph", name := "graph" }, { cType := "OgmrInstanceId*", name := "outInstanceId" }],
    doc := "Instantiates compiled child `graph` (with any `entryCount >= 0`, including nested child graphs) as a contiguous node slice in `builder`, copying its internal nodes and channels with provenance, and writes its 1-based `OgmrInstanceId`. All Measure and Concept IDs used by `graph` must share `builder`'s `OgmrContext` and exist in `builder`'s target `OgmrLexicon`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content unchanged and records any unresolved Measure/Concept error in `GetLastError`.",
    preconditions := ["`builder`, `graph`, and `outInstanceId` MUST be non-NULL (`*outInstanceId` cleared to `0` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Child graph instantiated and 1-based instance ID written to `*outInstanceId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer or cross-Context `graph`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "A Measure or Concept ID used by `graph` is absent from `builder`'s target `OgmrLexicon` (recording `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` or `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` with the offending `instanceId` and `nodeId` in `GetLastError`)."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.builder_lastError_contract_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 300]
def fnOgmrGraphBuilderGetInstanceNode : CFuncSpec :=
  { name := "ogmrGraphBuilderGetInstanceNode", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "OgmrInstanceId", name := "instanceId" }, { cType := "OgmrNodeId", name := "graphNodeId" }, { cType := "OgmrNodeId*", name := "outNodeId" }],
    doc := "Maps a 1-based `graphNodeId` inside child instance `instanceId` to its unified 1-based `OgmrNodeId` in `builder` (`firstNodeId + (graphNodeId - 1)`) for use in `ogmrGraphBuilderAddChannel`.",
    preconditions := ["`builder` and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).", "`instanceId != OGMR_INSTANCE_ID_NONE` and `graphNodeId != OGMR_NODE_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Unified 1-based `OgmrNodeId` written to `*outNodeId`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, `outNodeId == NULL`, or sentinel `0` `instanceId` / `graphNodeId`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `instanceId` does not exist in `builder`, or `graphNodeId` exceeds the instantiated child graph's node count.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 310]
def fnOgmrGraphBuilderAddChannel : CFuncSpec :=
  { name := "ogmrGraphBuilderAddChannel", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "const OgmrChannelDesc*", name := "desc" }],
    doc := "Adds a direct directed internal channel (`instanceId == 0`) connecting any two unified nodes `(fromNodeId -> toNodeId)` in `builder` (local or instantiated) with `bandwidth >= 0.0` (`0.0` and `+INFINITY` both denote unbounded infinite capacity) and finite sub-Markovian `weight` in `[0.0, 1.0]`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content unchanged and records any `OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND` error in `GetLastError`.",
    preconditions := ["`builder` and `desc` MUST be non-NULL; `fromNodeId != 0` and `toNodeId != 0`.", "`exitKind == OGMR_EXIT_KIND_NONE` iff source node has `conceptId == 0`; otherwise `FLOW`, `MATCH`, or `REST`.", "`weight` finite in `[0.0, 1.0]`; `bandwidth >= 0.0` (`0.0` and `+INFINITY` lower to infinite bandwidth; `< 0.0` or `NaN` rejected)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Internal channel added."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL pointer, sentinel `0` node ID, mismatched `exitKind`, invalid `weight`, or `bandwidth < 0` / `NaN`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` or `toNodeId` does not exist in `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.validatePattern_rejects_nonpos_bandwidth, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 320]
def fnOgmrGraphBuilderLoadJson : CFuncSpec :=
  { name := "ogmrGraphBuilderLoadJson", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "uint32_t", name := "graphCount" }, { cType := "const OgmrNamedGraph*", name := "graphs" }, { cType := "OgmrStringView", name := "json" }, { cType := "OgmrJsonError*", name := "outError" }],
    doc := "Parses and validates an `ogmr-graph/1.0.0` UTF-8 JSON document (`OGMR_STRLEN` permitted; see `spec/interface.md` Section 4 and `spec/schemas/`), resolving external subgraph references from `graphs` (`OgmrNamedGraph` entries must have unique non-empty names and may alias the same `OgmrGraph` handle), and atomically replaces staged content on success. Resets the previous `GetLastError` diagnostic on entry; temporary parse buffers use the `OgmrContext` allocator and are freed before return. On failure, leaves prior staged authored content unchanged, populates `*outError` (`OgmrJsonError`, if non-NULL), and records any semantic validation failure in `ogmrGraphBuilderGetLastError` (zeroing `instanceId` and `nodeId` when the error occurred inside an inline nested subgraph rather than at a root-graph node).",
    preconditions := ["`builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).", "`graphCount == 0 || graphs != NULL`; every `graphs[i]` MUST have a non-empty unique UTF-8 `name` and a non-NULL `graph` from the same `OgmrContext` (distinct names may alias the same `OgmrGraph` handle).", "`json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "JSON parsed, validated, and atomically loaded into `builder`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, invalid `graphs` span, empty/duplicate external graph name, NULL/cross-Context graph handle, or invalid `json` view."),
      ("OGMR_STATUS_VALIDATION_FAILED", "JSON syntax, schema, reference, duplicate-name, range, cyclic/over-depth inline subgraph, empty 0-node graph, or semantic validation error (`*outError` populated if non-NULL; semantic failures also populate `GetLastError`, zeroing `instanceId` and `nodeId` for inline nested subgraphs; leaves prior staged authored content unchanged)."),
      ("OGMR_STATUS_NOT_FOUND", "A Measure or Concept ID used by a referenced external graph is absent from `builder`'s target `OgmrLexicon` (recording `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` or `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` in `GetLastError`, zeroing `instanceId` and `nodeId` if raised inside an inline nested subgraph; leaves prior staged authored content unchanged)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed (leaves prior staged authored content unchanged).")
    ],
    backing := [.proven `OGMR.json_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .proven `OGMR.graph_json_roundtrip_complete, .proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.builders_status_matrix_sound, .proven `OGMR.builder_lastError_contract_sound, tcbAbi3A, tcbUtf8View, tcbJsonHost, tcbHostGuard] }

@[ogmr_spec_item abiFunction 330]
def fnOgmrGraphBuilderClear : CFuncSpec :=
  { name := "ogmrGraphBuilderClear", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }],
    doc := "Clears all staged nodes, child instances, and channels while keeping capacity and `OgmrLexicon` binding, restarting both `OgmrNodeId` and `OgmrInstanceId` numbering at `1`. Previously built graphs stay unaffected.",
    preconditions := ["`builder` MUST be non-NULL."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Graph builder cleared for reuse."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.builders_clear_preserves_inv, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 340]
def fnOgmrGraphBuilderBuild : CFuncSpec :=
  { name := "ogmrGraphBuilderBuild", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "OgmrGraph*", name := "outGraph" }],
    doc := "Validates and compiles staged nodes, child subgraph instances, and channels into an immutable `OgmrGraph` retaining its lossless authored surface, child instance DAG, and bidirectional provenance. Tolerates outgoing `(node, exit)` binary64 weight sums in `(1, 1 + n * 2^-52]` via 1-ULP downward weight projection into Core IR (see Section 1.1) while preserving authored weights unchanged. Compiles Core IR whenever `entryCount >= 1`; non-empty 0-entry graphs succeed as reusable subgraphs (`entryCount == 0`, rejected at `ogmrAdapterValidateGraph` and `ogmrExecutionCreate`). Preserves prior staged authored content, resets `ogmrGraphBuilderGetLastError` on entry (when accepted), and records a structured `OgmrValidationError` whenever validation fails (non-validation failures such as a `NULL` `outGraph` returning `OGMR_STATUS_INVALID_ARGUMENT` or `OGMR_STATUS_OUT_OF_MEMORY` do not produce a validation error).",
    preconditions := ["`builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable `OgmrGraph` compiled (executable iff `ogmrGraphGetEntryCount(*outGraph) >= 1`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outGraph == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "Empty 0-node graph (`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`), combined weight sum `> 1 + n * 2^-52`, unreachable measure conversion, or non-contractive infinite-bandwidth cycle (inspectable via `ogmrGraphBuilderGetLastError`)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, .proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.snapExitWeightsDown_sound, .proven `OGMR.builder_lastError_contract_sound, .proven `OGMR.builders_status_matrix_sound, .proven `OGMR.lowerGraph_wellTyped, .proven `OGMR.validateGraph_zeroLatencyCycles_contractive, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 350]
def fnOgmrGraphBuilderGetLastError : CFuncSpec :=
  { name := "ogmrGraphBuilderGetLastError", group := .graph, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }, { cType := "OgmrValidationError*", name := "outError" }],
    doc := "Copies the most recent structured static validation error stored on `builder` into `*outError` without allocating or mutating builder state. Read-only queries (including `ogmrGraphBuilderGetInstanceNode` and `ogmrGraphBuilderGetLastError`) preserve the stored diagnostic; an accepted mutable builder operation resets the previous diagnostic on entry and records a new structured validation error when validation fails (zeroed initially and after `Clear` or any non-failing mutable operation).",
    preconditions := ["`builder` and `outError` MUST be non-NULL (`*outError` zero-initialized on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Structured validation error copied into `*outError` (`code == OGMR_VALIDATION_ERROR_NONE` if none)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outError == NULL` (`*outError` zeroed when non-NULL)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.builder_lastError_contract_sound, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 360]
def fnOgmrGraphBuilderRelease : CFuncSpec :=
  { name := "ogmrGraphBuilderRelease", group := .graph, retType := "void",
    params := [{ cType := "OgmrGraphBuilder", name := "builder" }],
    doc := "Releases a single-owner mutable `OgmrGraphBuilder` (`NULL`-safe no-op).",
    preconditions := ["`builder` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.5 Graph Lifecycle, Cold-Path Introspection & JSON Dump (13)

@[ogmr_spec_item abiFunction 370]
def fnOgmrGraphAddRef : CFuncSpec :=
  { name := "ogmrGraphAddRef", group := .graph, retType := "void",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Atomically increments the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op).",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 380]
def fnOgmrGraphRelease : CFuncSpec :=
  { name := "ogmrGraphRelease", group := .graph, retType := "void",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Atomically decrements the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op; retained internally by dependent GraphBuilders, parent OgmrGraphs, and active Executions).",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

@[ogmr_spec_item abiFunction 390]
def fnOgmrGraphGetNodeCount : CFuncSpec :=
  { name := "ogmrGraphGetNodeCount", group := .graph, retType := "uint32_t",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Returns the total number of unified nodes in `graph`, or `0` if `graph == NULL`.",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 400]
def fnOgmrGraphGetNodeAt : CFuncSpec :=
  { name := "ogmrGraphGetNodeAt", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrNodeInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata and provenance (`id = index + 1`, `instanceId`, `sourceNodeId`) for the `index`-th unified node (0-based) into `*outInfo`. Borrowed `outInfo->params` stays valid while `graph` is alive.",
    preconditions := ["`graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrGraphGetNodeCount(graph)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 410]
def fnOgmrGraphGetNodeInfo : CFuncSpec :=
  { name := "ogmrGraphGetNodeInfo", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "OgmrNodeId", name := "nodeId" }, { cType := "OgmrNodeInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata and provenance for 1-based unified `nodeId` into `*outInfo`. Borrowed `outInfo->params` stays valid while `graph` is alive.",
    preconditions := ["`graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`nodeId != OGMR_NODE_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Node metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`, `outInfo == NULL`, or `nodeId == OGMR_NODE_ID_NONE`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `nodeId` exceeds `ogmrGraphGetNodeCount(graph)`.")
    ],
    backing := [.proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 420]
def fnOgmrGraphGetChannelCount : CFuncSpec :=
  { name := "ogmrGraphGetChannelCount", group := .graph, retType := "uint32_t",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Returns the total number of internal channels in `graph`, or `0` if `graph == NULL`.",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 430]
def fnOgmrGraphGetChannelAt : CFuncSpec :=
  { name := "ogmrGraphGetChannelAt", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrChannelInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata and provenance (`instanceId == 0` for direct channels or owning 1-based child `OgmrInstanceId`) for the `index`-th internal channel (0-based) into `*outInfo`.",
    preconditions := ["`graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrGraphGetChannelCount(graph)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Channel metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 440]
def fnOgmrGraphGetInstanceCount : CFuncSpec :=
  { name := "ogmrGraphGetInstanceCount", group := .graph, retType := "uint32_t",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Returns the number of direct child subgraph instances recorded in `graph`, or `0` if `graph == NULL`.",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 450]
def fnOgmrGraphGetInstanceAt : CFuncSpec :=
  { name := "ogmrGraphGetInstanceAt", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "uint32_t", name := "index" }, { cType := "OgmrInstanceInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for the `index`-th direct child subgraph instance (0-based, `id = index + 1`) into `*outInfo`. Borrowed `outInfo->graph` stays valid while `graph` is alive (call `ogmrGraphAddRef` to retain independently).",
    preconditions := ["`graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`index < ogmrGraphGetInstanceCount(graph)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Child instance metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`, `outInfo == NULL`, or `index` out of bounds.")
    ],
    backing := [.proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 460]
def fnOgmrGraphGetInstanceInfo : CFuncSpec :=
  { name := "ogmrGraphGetInstanceInfo", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "OgmrInstanceId", name := "instanceId" }, { cType := "OgmrInstanceInfo*", name := "outInfo" }],
    doc := "Writes read-only metadata for 1-based direct child subgraph `instanceId` into `*outInfo`. Borrowed `outInfo->graph` stays valid while `graph` is alive (call `ogmrGraphAddRef` to retain independently).",
    preconditions := ["`graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).", "`instanceId != OGMR_INSTANCE_ID_NONE`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Child instance metadata written to `*outInfo`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`, `outInfo == NULL`, or `instanceId == OGMR_INSTANCE_ID_NONE`."),
      ("OGMR_STATUS_NOT_FOUND", "Non-zero `instanceId` exceeds `ogmrGraphGetInstanceCount(graph)`.")
    ],
    backing := [.proven `OGMR.graphAsset_provenance_bidirectional_sound, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 470]
def fnOgmrGraphGetEntryCount : CFuncSpec :=
  { name := "ogmrGraphGetEntryCount", group := .graph, retType := "uint32_t",
    params := [{ cType := "OgmrGraph", name := "graph" }],
    doc := "Returns the number of canonical automatic `IN` entries in `graph` (`0` for `graph == NULL` or a valid 0-entry reusable subgraph).",
    preconditions := ["`graph` may be `NULL`."],
    statusMatrix := [],
    backing := [.proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.lowerGraph_wellTyped, tcbAbi3A, tcbReadOnlyQuery] }

@[ogmr_spec_item abiFunction 480]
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

@[ogmr_spec_item abiFunction 490]
def fnOgmrGraphDumpJson : CFuncSpec :=
  { name := "ogmrGraphDumpJson", group := .graph, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "OgmrStringSinkFn", name := "sink" }, { cType := "void*", name := "userdata" }],
    doc := "Serializes `graph` to canonical flat `ogmr-graph/1.0.0` UTF-8 JSON (see `spec/interface.md` Section 4 and `spec/schemas/`) using its `OgmrContext` allocator, delivers the borrowed UTF-8 slice synchronously to `OgmrStringSinkFn` `sink(userdata, text)`, and frees all temporary buffers before returning.",
    preconditions := ["`graph` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Canonical flat JSON delivered synchronously to `sink`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL` or `sink == NULL`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while serializing JSON (`sink` not called).")
    ],
    backing := [.proven `OGMR.graph_json_roundtrip_complete, tcbAbi3A, tcbJsonHost, tcbHostGuard] }

-- 5.6 AdapterBuilder & Stateless Immutable Adapter (23)

@[ogmr_spec_item abiFunction 540]
def fnOgmrAdapterBuilderCreate : CFuncSpec :=
  { name := "ogmrAdapterBuilderCreate", group := .adapter, retType := "OgmrStatus",
    params := [{ cType := "OgmrContext", name := "context" }, { cType := "OgmrAdapterBuilder*", name := "outBuilder" }],
    doc := "Creates a single-owner mutable `OgmrAdapterBuilder` associated with `context` (all callbacks and specialized handlers cleared, `strictFlags = OGMR_ADAPTER_STRICT_NONE`, `unhandledLocusPolicy = OGMR_UNHANDLED_LOCUS_POLICY_REST`).",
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
    doc := "Configures or clears (`NULL` = default `+INFINITY` bandwidth, `outLocus = inLocus`, stay open) the optional global fallback `inChannelOpen` callback on `builder`.",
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
    doc := "Configures or clears (`NULL`) the global fallback `inChannelStep` callback on `builder` (required when global `inChannelOpen`/`inChannelClose` are set or no specialized `IN` handler is registered).",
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
    doc := "Configures or clears (`NULL` = no-op) the optional global fallback `inChannelClose` callback on `builder`.",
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
    doc := "Configures or clears (`NULL`) the global fallback `outChannelOpen` callback on `builder` (invoked only for `OUT(concept)` with `conceptId != 0`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).",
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
    doc := "Configures or clears (`NULL`) the global fallback `outChannelPulse` callback on `builder` (handles instantaneous `PULSE` with `B_eff == +INFINITY` and discrete `OUT(NONE)`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).",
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
    doc := "Configures or clears (`NULL`) the global fallback `outChannelStream` callback on `builder` (handles `CONTINUOUS`, `PULSE` with finite `B_eff`, and coalesced continuous `OUT(NONE)`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).",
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
    doc := "Configures or clears (`NULL`) the global fallback `outChannelClose` callback on `builder` (paired 1:1 with `outChannelOpen` under natural termination and cancellation; `ogmrExecutionRelease` skips callbacks; never called for `OUT(NONE)`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).",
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
    doc := "Configures or clears the optional global N-ary `mergeLoci` callback on `builder` (invoked when no locus-specific `mergeLociForLocus` override applies). Core uses the deterministic first-maximum-weight fallback whenever `mergeLoci` is `NULL`, returns `OGMR_FALSE`, or does not call `ogmrLocusSinkWrite` successfully.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to select the deterministic first-maximum-weight fallback)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.maxWeightLocus_mem_and_max, .proven `OGMR.maxWeightLocus_first_tie_break, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 590]
def fnOgmrAdapterBuilderSetDiagnostic : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetDiagnostic", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrDiagnosticFn", name := "fn" }],
    doc := "Configures or clears (`NULL`) the optional runtime clamping, activation-limit, and unhandled-locus `diagnostic` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to disable diagnostics)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 595]
def fnOgmrAdapterBuilderSetCancelResidual : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetCancelResidual", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrCancelResidualFn", name := "fn" }],
    doc := "Configures or clears (`NULL` suppresses `cancelResidual` notifications only; open-channel `inChannelClose` / `outChannelClose` callbacks still run during `ogmrExecutionCancel`) the optional topology-agnostic `cancelResidual` callback on `builder`.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to suppress `cancelResidual` notifications while still running open-channel close callbacks during `ogmrExecutionCancel`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.engine_cancelRun_exact_trace, .proven `OGMR.engine_cancelRun_zero_residual, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 596]
def fnOgmrAdapterBuilderSetStrictFlags : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetStrictFlags", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "uint32_t", name := "strictFlags" }],
    doc := "Configures the 5-bit `OgmrAdapterStrictFlags` bitmask on `builder` controlling which global or wildcard fallbacks are permitted during static graph validation and runtime handler dispatch (default `OGMR_ADAPTER_STRICT_NONE = 0`; reset to `0` by `ogmrAdapterBuilderClear`). Rejects any unknown bit outside `OGMR_ADAPTER_STRICT_ALL` (`0x1F`).",
    preconditions := ["`builder` MUST be non-NULL.", "`(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) == 0`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Strict flags updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or unknown bit set (`(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) != 0`)."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 597]
def fnOgmrAdapterBuilderSetUnhandledLocusPolicy : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetUnhandledLocusPolicy", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrUnhandledLocusPolicy", name := "policy" }],
    doc := "Configures the runtime routing policy applied when an arriving `OUT(concept)` channel's classified `locusTag` has no matching handler (default `OGMR_UNHANDLED_LOCUS_POLICY_REST`; reset to `REST` by `ogmrAdapterBuilderClear`).",
    preconditions := ["`builder` MUST be non-NULL.", "`policy` MUST be `OGMR_UNHANDLED_LOCUS_POLICY_REST` (`0`) or `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` (`1`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Unhandled-locus policy updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or unknown `policy` enumerator."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_unhandledLocus_conservation, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 598]
def fnOgmrAdapterBuilderSetClassifyLocus : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetClassifyLocus", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "OgmrClassifyLocusFn", name := "fn" }],
    doc := "Configures or clears (`NULL` = disabled, treating every locus as tag `0`) the optional stateless `classifyLocus` callback on `builder`. When `NULL`, locus-specific `(locusTag != 0)` handlers and `mergeLociForLocus` overrides are unreachable and excluded from static graph coverage.",
    preconditions := ["`builder` MUST be non-NULL (`fn` may be `NULL` to disable locus classification)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Classifier callback updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_unclassified_ignores_nonzero_locus_handlers, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 599]
def fnOgmrAdapterBuilderSetInHandler : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetInHandler", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "uint32_t", name := "locusTag" }, { cType := "OgmrMeasureId", name := "measureId" }, { cType := "const OgmrInHandler*", name := "handler" }],
    doc := "Registers, replaces, or removes (`handler == NULL`, idempotent) a specialized `IN` channel handler bundle for `(locusTag, measureId)` on `builder` (`locusTag == 0` matches any locus; `measureId` MUST be non-zero). Precedence at channel open: `(L, m)` [when `L != 0`] > `(0, m)` > global `(0, 0)` [when `!STRICT_IN`].",
    preconditions := ["`builder` MUST be non-NULL and `measureId != OGMR_MEASURE_ID_NONE`.", "If `handler != NULL`, `handler->step` MUST be non-NULL (`handler->open` and `handler->close` are optional); `handler == NULL` removes any registration for `(locusTag, measureId)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Specialized IN handler registered, replaced, or removed."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, `measureId == OGMR_MEASURE_ID_NONE`, or `handler != NULL && handler->step == NULL`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while inserting handler entry.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone, .proven `OGMR.AdapterSpec.adapterSpec_handler_pinning_open_close_pairing, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 600]
def fnOgmrAdapterBuilderSetOutHandler : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetOutHandler", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "uint32_t", name := "locusTag" }, { cType := "OgmrMeasureId", name := "measureId" }, { cType := "OgmrConceptId", name := "conceptId" }, { cType := "const OgmrOutHandler*", name := "handler" }],
    doc := "Registers, replaces, or removes (`handler == NULL`, idempotent) a specialized `OUT` handler bundle for `(locusTag, measureId, conceptId)` on `builder`. When `conceptId != 0` (`OUT(concept)`), `locusTag` and `measureId` may be `0` or non-zero and `handler != NULL` requires all four callbacks (`open`, `pulse`, `stream`, `close`) non-NULL. When `conceptId == 0` (`OUT(NONE)`), keys `(0, 0, 0)`, `(0, m, 0)`, and `(L, m, 0)` are valid while `(L != 0, 0, 0)` is rejected to prevent diamond ambiguity, and `handler != NULL` requires `open == NULL && close == NULL && pulse != NULL && stream != NULL`.",
    preconditions := ["`builder` MUST be non-NULL.", "When `conceptId == OGMR_CONCEPT_ID_NONE`, `(locusTag != 0 && measureId == OGMR_MEASURE_ID_NONE)` is forbidden.", "If `handler != NULL`: for `conceptId != 0`, `open`, `pulse`, `stream`, and `close` MUST all be non-NULL; for `conceptId == 0`, `open` and `close` MUST be `NULL` while `pulse` and `stream` MUST be non-NULL."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Specialized OUT handler registered, replaced, or removed."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`, forbidden `OUT(NONE)` key `(locusTag != 0, 0, 0)`, or invalid NULL/non-NULL callback combination in `*handler`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while inserting handler entry.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone, .proven `OGMR.AdapterSpec.adapterSpec_handler_pinning_open_close_pairing, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 601]
def fnOgmrAdapterBuilderSetMergeLociForLocus : CFuncSpec :=
  { name := "ogmrAdapterBuilderSetMergeLociForLocus", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }, { cType := "uint32_t", name := "locusTag" }, { cType := "OgmrMergeLociFn", name := "fn" }],
    doc := "Registers, replaces, or removes (`fn == NULL`, idempotent) a locus-specific `mergeLoci` override for non-zero `locusTag` on `builder`. Invoked when `classifyLocus != NULL` and all `entryCount >= 2` incoming merge entries classify to the same non-zero `locusTag` (if that override returns `OGMR_FALSE` or omits a successful `ogmrLocusSinkWrite`, Core falls back directly to the deterministic first-maximum-weight entry without invoking global `mergeLoci`); otherwise Core falls back to global `mergeLoci` and then the deterministic first-maximum-weight fallback.",
    preconditions := ["`builder` MUST be non-NULL and `locusTag != 0` (`fn == NULL` removes any override for `locusTag`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Locus-specific mergeLoci override updated or removed."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `locusTag == 0`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed while inserting override entry.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_mergeLoci_locus_dispatch, .proven `OGMR.maxWeightLocus_mem_and_max, .proven `OGMR.maxWeightLocus_first_tie_break, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 605]
def fnOgmrAdapterBuilderClear : CFuncSpec :=
  { name := "ogmrAdapterBuilderClear", group := .adapter, retType := "OgmrStatus", isMutableBuilderOp := true,
    params := [{ cType := "OgmrAdapterBuilder", name := "builder" }],
    doc := "Clears all global callbacks, specialized `IN`/`OUT` handlers, `classifyLocus`, `mergeLociForLocus` overrides, resets `strictFlags` to `OGMR_ADAPTER_STRICT_NONE` (`0`) and `unhandledLocusPolicy` to `OGMR_UNHANDLED_LOCUS_POLICY_REST` (`0`), while retaining its `OgmrContext` binding. Previously built `OgmrAdapter` handles are unaffected.",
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
    doc := "Validates global/specialized handler completeness and compiles a stateless immutable `OgmrAdapter` reusable across Executions and worlds. Global `IN` fallback must be either valid (`inChannelStep != NULL`) or completely unset (`inChannelOpen == NULL && inChannelStep == NULL && inChannelClose == NULL` with at least one `ogmrAdapterBuilderSetInHandler` registration). Global `OUT` fallback must be either complete (all four of `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose` non-NULL) or completely unset (all four `NULL`). Partial global `IN` or `OUT` callback sets and adapters with no global or specialized `IN` handler are rejected with `OGMR_STATUS_VALIDATION_FAILED`. Leaves `builder` intact.",
    preconditions := ["`builder` and `outAdapter` MUST be non-NULL (`*outAdapter` cleared to `NULL` on entry).", "Global `IN` callbacks must either provide `inChannelStep != NULL` or leave all three global `IN` callbacks `NULL` with at least one specialized `IN` handler registered.", "Global `OUT` callbacks (`outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) must be either all 4 non-NULL or all 4 `NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immutable stateless `OgmrAdapter` compiled and written to `*outAdapter`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` or `outAdapter == NULL`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "Partial global `IN` callback set (`inChannelStep == NULL` while `inChannelOpen` or `inChannelClose` is non-NULL), partial global `OUT` callback set (1 to 3 of the 4 global `OUT` callbacks set), or neither global `inChannelStep` nor any specialized `IN` handler is configured."),
      ("OGMR_STATUS_REENTRANT_CALL", "Same-thread allocator callback reentry into `builder`."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone, tcbAbi3A, tcbHostGuard, tcbAdapterBuild] }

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

@[ogmr_spec_item abiFunction 635]
def fnOgmrAdapterValidateGraph : CFuncSpec :=
  { name := "ogmrAdapterValidateGraph", group := .adapter, retType := "OgmrStatus",
    params := [{ cType := "OgmrAdapter", name := "adapter" }, { cType := "OgmrGraph", name := "graph" }, { cType := "OgmrValidationError*", name := "outError" }],
    doc := "Pure, thread-safe read-only pre-flight check performing the exact static coverage validation run by `ogmrExecutionCreate`. Verifies that `adapter` and `graph` share the same `OgmrContext`, `ogmrGraphGetEntryCount(graph) >= 1`, and every automatic `IN` entry, `OUT(concept)` node, and static `OUT(NONE)` emission requirement is covered on the compiled projected graph under `adapter`'s `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` (locus-specific `L != 0` handlers never satisfy static coverage when `classifyLocus == NULL` or `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` is enabled). Static `OUT(NONE)` requirements cover all five emission sources: (1) incomplete projected routing splits (`< 1.0` after binary64 1-ULP downward projection on conceptless `NONE` or concept `MATCH`/`REST`), (2) LIF threshold storage or positive leakage (`threshold > 0.0` or `leak > 0.0`), (3) lossy measure conversion hops along positive-weight edges' canonical routes (including intermediate hop source measures attributed to the edge's source `nodeId`), (4a) non-LIF nodes reachable along zero-latency positive-weight non-LIF edges from any directed non-LIF zero-latency cycle (quantum cutoff) and (4b) concept nodes lying on any positive-weight infinite-bandwidth directed cycle including LIF-mediated cycles (blocked re-entry), and (5) concept nodes with uncovered `(0, m, c)` dispatch when `unhandledLocusPolicy == OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE`. When `outError != NULL`, zeroes `*outError` on entry and populates structured failure fields on `OGMR_STATUS_VALIDATION_FAILED`.",
    preconditions := ["`adapter` and `graph` MUST be non-NULL and belong to the same `OgmrContext`.", "`outError` is optional (`NULL` permitted; if non-NULL, zero-initialized to `OGMR_VALIDATION_ERROR_NONE` on entry)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "`graph` is executable (`entryCount >= 1`) and fully covered by `adapter` under its configured `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` (`*outError` zeroed if non-NULL)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`adapter == NULL`, `graph == NULL`, or cross-Context `adapter` / `graph`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "`graph` has zero automatic `IN` entries (`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`), or an automatic `IN` entry (`OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE`), `OUT(concept)` node (`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT`), or `OUT(NONE)`-emitting node/conversion hop (`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE`) lacks static coverage (`*outError` populated if non-NULL).")
    ],
    backing := [.proven `OGMR.AdapterSpec.adapterSpec_strictLocusTotal_guarantees_runtime_total, .proven `OGMR.AdapterSpec.adapterSpec_bin64_projection_requires_outNone, .proven `OGMR.AdapterSpec.adapterSpec_unclassified_ignores_nonzero_locus_handlers, tcbAbi3A, tcbReadOnlyQuery, tcbHostGuard] }

@[ogmr_spec_item abiFunction 640]
def fnOgmrAdapterRelease : CFuncSpec :=
  { name := "ogmrAdapterRelease", group := .adapter, retType := "void",
    params := [{ cType := "OgmrAdapter", name := "adapter" }],
    doc := "Atomically decrements the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op; retained internally by active Executions).",
    preconditions := ["`adapter` may be `NULL`."],
    statusMatrix := [],
    backing := [tcbAbi3A, tcbRefcountSafe] }

-- 5.7 Scoped Callback Context Actions (11)

@[ogmr_spec_item abiFunction 650]
def fnOgmrChannelOpenContextSetBandwidth : CFuncSpec :=
  { name := "ogmrChannelOpenContextSetBandwidth", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannelOpenContext", name := "context" }, { cType := "double", name := "bandwidth" }],
    doc := "Sets the effective boundary bandwidth `B_eff` on an opening `IN` or `OUT(concept)` channel (last write wins; default `+INFINITY`; explicit `0.0` holds buffer sealed). Values `< 0.0`, `-INFINITY`, or `NaN` clamp to `0.0` with `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Effective bandwidth recorded (clamped to `0.0` if `< 0.0`, `-INFINITY`, or `NaN`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `context` is a live callback token belonging to another `OgmrContext`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `inChannelOpen` / `outChannelOpen` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_diag_bandwidthClamped_on_open, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 655]
def fnOgmrChannelOpenContextSetOutLocus : CFuncSpec :=
  { name := "ogmrChannelOpenContextSetOutLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannelOpenContext", name := "context" }, { cType := "OgmrBytesView", name := "outLocus" }],
    doc := "Initializes the persistent world-owned `outLocus` inside `inChannelOpen` or `outChannelOpen` (copied immediately; last write wins), isolated from `inLocus`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation.", "`outLocus.size == 0 || outLocus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Initial persistent `outLocus` recorded."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`, `context` is a live callback token belonging to another `OgmrContext`, or `outLocus.size > 0 && outLocus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `inChannelOpen` / `outChannelOpen` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_out_locus_fiber_isolation, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 660]
def fnOgmrChannelOpenContextClose : CFuncSpec :=
  { name := "ogmrChannelOpenContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrChannelOpenContext", name := "context" }],
    doc := "Requests immediate closure of the opening channel with `OGMR_CLOSE_REASON_BY_WORLD`. On `inChannelOpen`, skips stepping and delivers `inChannelClose`; on `outChannelOpen`, skips stepping, routes arriving measure to `REST` preserving `flowKind`, and delivers `outChannelClose`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Immediate close scheduled."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `context` is a live callback token belonging to another `OgmrContext`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `inChannelOpen` / `outChannelOpen` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_openAutoInStep_exact_trace, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 665]
def fnOgmrInChannelContextSupply : CFuncSpec :=
  { name := "ogmrInChannelContextSupply", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrInChannelContext", name := "context" }, { cType := "double", name := "amount" }],
    doc := "Submits continuous external supply measure on an `IN` channel during `inChannelStep` (last write wins; default `0.0`). Values `< 0.0`, non-finite, or `> budget` clamp to `[0.0, budget]` with `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelStep` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Supply amount recorded (clamped to `[0.0, budget]` if out of range or non-finite)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `context` is a live callback token belonging to another `OgmrContext`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `inChannelStep` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_stepInChannel_supply_clamped, .proven `OGMR.engine_diag_suppliedClamped_on_inStep, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 670]
def fnOgmrInChannelContextSetOutLocus : CFuncSpec :=
  { name := "ogmrInChannelContextSetOutLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrInChannelContext", name := "context" }, { cType := "OgmrBytesView", name := "outLocus" }],
    doc := "Updates the persistent world-owned `outLocus` inside `inChannelStep` (copied immediately; last write wins), isolated from `inLocus` and propagated on emitted tokens.",
    preconditions := ["`context` MUST be the live token of an active `inChannelStep` invocation.", "`outLocus.size == 0 || outLocus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Persistent `outLocus` updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`, `context` is a live callback token belonging to another `OgmrContext`, or `outLocus.size > 0 && outLocus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `inChannelStep` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_out_locus_fiber_isolation, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 675]
def fnOgmrInChannelContextClose : CFuncSpec :=
  { name := "ogmrInChannelContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrInChannelContext", name := "context" }],
    doc := "Schedules `IN` channel closure at the end of the current `inChannelStep` callback and delivers optional `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`.",
    preconditions := ["`context` MUST be the live token of an active `inChannelStep` invocation."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Schedules `inChannelClose(BY_WORLD)` at the end of the current `inChannelStep` callback."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` or `context` is a live callback token belonging to another `OgmrContext`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `inChannelStep` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_stepInChOne_exact_trace, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 680]
def fnOgmrOutChannelContextConsume : CFuncSpec :=
  { name := "ogmrOutChannelContextConsume", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }, { cType := "double", name := "amount" }],
    doc := "Records external consumption drawn from `budget` on an `OUT(concept)` channel during `outChannelPulse` or `outChannelStream` (last write wins; default `0.0`). Values `< 0.0`, non-finite, or `> budget` clamp to `[0.0, budget]` with `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED`.",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)` (`NULL` is passed on read-only `OUT(NONE)`)."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Consumed amount recorded (clamped to `[0.0, budget]` if out of range or non-finite)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` (including read-only `OUT(NONE)` invocations) or `context` is a live callback token belonging to another `OgmrContext`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `outChannelPulse` / `outChannelStream` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.controlVolume_conservation, .proven `OGMR.controlVolume_adversarial_safety, .proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 685]
def fnOgmrOutChannelContextAddMatch : CFuncSpec :=
  { name := "ogmrOutChannelContextAddMatch", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }, { cType := "OgmrBytesView", name := "hitLocus" }, { cType := "double", name := "gain" }],
    doc := "Appends a target coupling share (`gain >= 0.0`) on an `OUT(concept)` `outChannelPulse` or `outChannelStream` call, applied to the unconsumed residual pool (plus unsealed remainder on close); if the gains appended during that single output callback sum above `1.0`, Core normalizes them proportionally with `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`.",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.", "`hitLocus.size == 0 || hitLocus.data != NULL`; `gain` finite and `>= 0.0`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Match entry appended."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` (including read-only `OUT(NONE)` invocations), `context` is a live callback token belonging to another `OgmrContext`, invalid `hitLocus`, or `gain` is `NaN`, `+-INFINITY`, or `< 0.0`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `outChannelPulse` / `outChannelStream` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to append match entry.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_normalizeMatches_ratio_exact, .proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, .tcb .gate4Conformance "IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`", tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 690]
def fnOgmrOutChannelContextSetOutLocus : CFuncSpec :=
  { name := "ogmrOutChannelContextSetOutLocus", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }, { cType := "OgmrBytesView", name := "outLocus" }],
    doc := "Updates the persistent world-owned `outLocus` inside `outChannelPulse` or `outChannelStream` on `OUT(concept)` (copied immediately; last write wins), isolated from `inLocus` and carried on subsequent callbacks and downstream exits.",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.", "`outLocus.size == 0 || outLocus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Persistent `outLocus` updated."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` (including read-only `OUT(NONE)` invocations), `context` is a live callback token belonging to another `OgmrContext`, or `outLocus.size > 0 && outLocus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `outChannelPulse` / `outChannelStream` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.engine_out_locus_fiber_isolation, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

@[ogmr_spec_item abiFunction 695]
def fnOgmrOutChannelContextClose : CFuncSpec :=
  { name := "ogmrOutChannelContextClose", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrOutChannelContext", name := "context" }],
    doc := "On `outChannelStream`, schedules channel closure (`OGMR_CLOSE_REASON_BY_WORLD`) and `q_after` unsealing into the `MATCH`/`REST` pool (`PULSE` origin) at the end of the current output settlement, before subsequent cascade processing. During `outChannelPulse`, performs a pure no-op returning `OGMR_STATUS_OK` (pulse channels always close with `OGMR_CLOSE_REASON_DEPLETED`).",
    preconditions := ["`context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Close scheduled (`outChannelStream`) or no-op accepted (`outChannelPulse`)."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` (including read-only `OUT(NONE)` invocations) or `context` is a live callback token belonging to another `OgmrContext`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `outChannelPulse` / `outChannelStream` scope.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.ApiContract.api_outChannelPulse_close_noop, .proven `OGMR.controlVolume_close_unsealing, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact, tcbAbi3A, tcbScopePtr] }

@[ogmr_spec_item abiFunction 700]
def fnOgmrLocusSinkWrite : CFuncSpec :=
  { name := "ogmrLocusSinkWrite", group := .scopedCallbacks, retType := "OgmrStatus",
    params := [{ cType := "OgmrLocusSink", name := "sink" }, { cType := "OgmrBytesView", name := "locus" }],
    doc := "Copies a merged locus payload into an active `OgmrLocusSink` during `mergeLoci` (last successful write wins). Core falls back to the deterministic first-maximum-weight input locus whenever `mergeLoci` is `NULL`, returns `OGMR_FALSE`, or does not call `ogmrLocusSinkWrite` successfully.",
    preconditions := ["`sink` MUST be the live non-NULL token of an active `mergeLoci` invocation.", "`locus.size == 0 || locus.data != NULL`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Locus written to sink."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL`, `sink` is a live callback token belonging to another `OgmrContext`, or `locus.size > 0 && locus.data == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "Expired token or called outside active `mergeLoci` scope."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Failed to copy locus buffer.")
    ],
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .proven `OGMR.maxWeightLocus_mem_and_max, .proven `OGMR.maxWeightLocus_first_tie_break, tcbAbi3A, tcbScopePtr, tcbHostGuard] }

-- 5.8 Execution Lifecycle (5)

@[ogmr_spec_item abiFunction 710]
def fnOgmrExecutionCreate : CFuncSpec :=
  { name := "ogmrExecutionCreate", group := .execution, retType := "OgmrStatus",
    params := [{ cType := "OgmrGraph", name := "graph" }, { cType := "OgmrAdapter", name := "adapter" }, { cType := "const OgmrExecutionDesc*", name := "desc" }, { cType := "OgmrExecution*", name := "outExecution" }],
    doc := "Creates an `ACTIVE` `OgmrExecution` binding executable `graph` (`ogmrGraphGetEntryCount(graph) >= 1`) and `adapter` (copying `*desc` and `initialLocus` bytes). Runs the exact static graph coverage check of `ogmrAdapterValidateGraph` before allocating execution state, and invokes no Adapter callbacks; automatic `IN` channels open on the first step. Rejects valid 0-entry reusable graphs and uncovered graphs under `adapter`'s `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` with `OGMR_STATUS_VALIDATION_FAILED`.",
    preconditions := ["`graph`, `adapter`, and `outExecution` MUST be non-NULL (`*outExecution` cleared to `NULL` on entry), and `graph` and `adapter` MUST belong to the same `OgmrContext`.", "`graph` MUST have at least one automatic `IN` entry (`ogmrGraphGetEntryCount(graph) >= 1`) and pass `ogmrAdapterValidateGraph(adapter, graph, ...)`.", "`desc` may be `NULL` (empty `initialLocus`, `sourceTag = 0`, `OGMR_STEP_MODE_FIXED`); if non-NULL, `initialLocus` and `stepMode` MUST be valid."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "Active Execution created and written to `*outExecution`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "NULL required pointer, cross-Context `graph` / `adapter`, invalid `initialLocus`, or unknown `stepMode`."),
      ("OGMR_STATUS_VALIDATION_FAILED", "`graph` has zero automatic `IN` entries (`ogmrGraphGetEntryCount(graph) == 0`), or `adapter` fails static graph coverage validation under its configured `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` (inspectable via `ogmrAdapterValidateGraph`)."),
      ("OGMR_STATUS_OUT_OF_MEMORY", "Allocation failed.")
    ],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_createRun_rejects_zero_entry_graph, .proven `OGMR.AdapterSpec.adapterSpec_strictLocusTotal_guarantees_runtime_total, .proven `OGMR.engine_createRunCore_zero_callbacks, .proven `OGMR.channelId_allocSeq_valid_and_distinct, tcbAbi3A, tcbHostGuard] }

@[ogmr_spec_item abiFunction 720]
def fnOgmrExecutionStep : CFuncSpec :=
  { name := "ogmrExecutionStep", group := .execution, retType := "OgmrStatus",
    params := [{ cType := "OgmrExecution", name := "execution" }, { cType := "double", name := "dTau" }, { cType := "void*", name := "userdata" }],
    doc := "Advances an `ACTIVE` Execution by `dTau >= 0.0`, forwarding `userdata` to every Adapter callback invoked during the call. A zero-duration step (`dTau == 0.0`) provides zero finite-bandwidth transfer capacity: open `IN` channels still receive zero-budget steps, instantaneous work and explicit closure/unsealing may run, and Stage 3 protects continuous concept channels from ordinary depletion closure (see Tier 1 Section 4).",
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
    doc := "Cancels an `ACTIVE` Execution, delivering `inChannelClose` / `outChannelClose` with `OGMR_CLOSE_REASON_CANCELLED` and `userdata` to all open `IN` and `OUT(concept)` channels, then draining all positive held residual measure in canonical four-pass order (`outChannels`, `nodeAcc`, `intBufs`, `pendingTokens`) into the `cancelled` ledger column while invoking optional `cancelResidual` (without stepping or cascading), zeroing physical held measure, and transitioning to `CANCELLED`. Binary64 overflow chunking, downward projection, and sub-`DBL_TRUE_MIN` omission for drained residual slots follow Section 1.1.",
    preconditions := ["`execution != NULL` and `execution` is `OGMR_EXECUTION_STATE_ACTIVE`.", "`userdata` is forwarded uninterpreted to `inChannelClose`, `outChannelClose`, and optional `cancelResidual` callbacks for the duration of this call.", "MUST NOT be called reentrantly from inside an Adapter callback executing on `execution`."],
    statusMatrix := [
      ("OGMR_STATUS_OK", "All open channels closed with `CANCELLED`, positive held residuals drained into `cancelled` (and delivered to optional `cancelResidual`), and Execution transitioned to `CANCELLED`."),
      ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`."),
      ("OGMR_STATUS_INVALID_STATE", "`execution` has already reached `FINISHED` or `CANCELLED`."),
      ("OGMR_STATUS_REENTRANT_CALL", "Invoked from inside an Adapter callback executing on `execution`.")
    ],
    backing := [.proven `OGMR.engine_cancelRun_exact_trace, .proven `OGMR.engine_cancelRun_zero_residual, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, tcbAbi3A, tcbHostGuard, tcbCallbackStack, tcbRuntimeBinary64] }

@[ogmr_spec_item abiFunction 740]
def fnOgmrExecutionGetState : CFuncSpec :=
  { name := "ogmrExecutionGetState", group := .execution, retType := "OgmrExecutionState",
    params := [{ cType := "OgmrExecution", name := "execution" }],
    doc := "Returns `OGMR_EXECUTION_STATE_FINISHED` (`0`) for `NULL` or naturally drained Executions, `OGMR_EXECUTION_STATE_ACTIVE` (`1`), or `OGMR_EXECUTION_STATE_CANCELLED` (`2`). Accepts `NULL` or a live handle only (never a released handle).",
    preconditions := ["`execution` MUST be `NULL` or a live (unreleased) `OgmrExecution` handle."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_runGetState_exact, tcbAbi3A] }

@[ogmr_spec_item abiFunction 750]
def fnOgmrExecutionRelease : CFuncSpec :=
  { name := "ogmrExecutionRelease", group := .execution, retType := "void",
    params := [{ cType := "OgmrExecution", name := "execution" }],
    doc := "Destroys `execution` (`NULL`-safe no-op) without invoking Adapter callbacks, ending the handle's usable lifetime. Call `ogmrExecutionCancel` beforehand if open channels require close notifications.",
    preconditions := ["`execution` may be `NULL`; MUST NOT be called from inside an Adapter callback executing on `execution` (if violated, Core treats the call as a no-op leaving `execution` intact)."],
    statusMatrix := [],
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, tcbAbi3A, tcbRefcountSafe, tcbCallbackStack] }

/-! ## 6. Callback Function-Pointer Typedefs (15 Individual `@[ogmr_spec_item abiCallbackTypedef]` Defs) -/

@[ogmr_spec_item abiCallbackTypedef 10]
def cbOgmrAllocateFn : CCallbackTypedefSpec :=
  { name := "OgmrAllocateFn", retType := "void*",
    params := [{ cType := "void*", name := "userdata" }, { cType := "size_t", name := "size" }, { cType := "size_t", name := "alignment" }],
    doc := "Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Allocates at least size bytes (never 0) aligned to non-zero power-of-two alignment (size need not be a multiple of alignment), returning NULL on failure; userdata must outlive OgmrContext and all derived objects." }

@[ogmr_spec_item abiCallbackTypedef 20]
def cbOgmrReallocateFn : CCallbackTypedefSpec :=
  { name := "OgmrReallocateFn", retType := "void*",
    params := [{ cType := "void*", name := "userdata" }, { cType := "void*", name := "ptr" }, { cType := "size_t", name := "oldSize" }, { cType := "size_t", name := "newSize" }, { cType := "size_t", name := "alignment" }],
    doc := "Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Resizes non-NULL ptr from oldSize to non-zero newSize with the original power-of-two alignment, returning the new pointer or NULL on failure while leaving ptr untouched; userdata must outlive OgmrContext and all derived objects." }

@[ogmr_spec_item abiCallbackTypedef 30]
def cbOgmrDeallocateFn : CCallbackTypedefSpec :=
  { name := "OgmrDeallocateFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "void*", name := "ptr" }, { cType := "size_t", name := "size" }, { cType := "size_t", name := "alignment" }],
    doc := "Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Frees non-NULL ptr previously allocated with (size, alignment); Core never passes NULL; userdata must outlive OgmrContext and all derived objects." }

@[ogmr_spec_item abiCallbackTypedef 40]
def cbOgmrInChannelOpenFn : CCallbackTypedefSpec :=
  { name := "OgmrInChannelOpenFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrInChannelOpenInfo*", name := "info" }, { cType := "OgmrChannelOpenContext", name := "context" }],
    doc := "Optional Adapter callback (NULL defaults to +INFINITY bandwidth, outLocus = inLocus, and remaining open). Invoked once per automatic IN entry on the first step to configure B_eff, initial outLocus, or immediate close via context; info, its borrowed inLocus view, and context are valid only during the call, and userdata is the per-call ogmrExecutionStep pointer." }

@[ogmr_spec_item abiCallbackTypedef 50]
def cbOgmrInChannelStepFn : CCallbackTypedefSpec :=
  { name := "OgmrInChannelStepFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrInChannelStepInfo*", name := "info" }, { cType := "OgmrInChannelContext", name := "context" }],
    doc := "IN supply callback (required inside OgmrInHandler and when configuring the global IN fallback). Invoked once per active IN channel each step to submit supply via ogmrInChannelContextSupply, update outLocus, or close; info, its borrowed locus views, and context are valid only during the call, and userdata is the per-call ogmrExecutionStep pointer." }

@[ogmr_spec_item abiCallbackTypedef 60]
def cbOgmrInChannelCloseFn : CCallbackTypedefSpec :=
  { name := "OgmrInChannelCloseFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrInChannelCloseInfo*", name := "info" }],
    doc := "Optional Adapter callback (NULL ignores IN close notifications). Invoked once when an open IN channel closes (BY_WORLD or CANCELLED; skipped on ogmrExecutionRelease); info and its borrowed inLocus/outLocus views are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 70]
def cbOgmrOutChannelOpenFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelOpenFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelOpenInfo*", name := "info" }, { cType := "OgmrChannelOpenContext", name := "context" }],
    doc := "OUT(concept) open callback (required when configuring the global OUT fallback or a specialized OUT(concept) OgmrOutHandler; MUST be NULL for OUT(NONE) OgmrOutHandler). Invoked when an OUT(concept) channel opens (never for OUT(NONE)) to configure B_eff, initial outLocus, or immediate close via context; info, borrowed params/inLocus views, and context are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 80]
def cbOgmrOutChannelPulseFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelPulseFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelPulseInfo*", name := "info" }, { cType := "OgmrOutChannelContext", name := "context" }],
    doc := "OUT pulse callback (required inside OgmrOutHandler and when configuring the global OUT fallback). Delivers instantaneous OUT(concept) pulses (B_eff == +INFINITY, non-NULL context) and discrete read-only OUT(NONE) dissipations (conceptId == 0, context == NULL); info, borrowed params/locus views, and context are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 90]
def cbOgmrOutChannelStreamFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelStreamFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelStreamInfo*", name := "info" }, { cType := "OgmrOutChannelContext", name := "context" }],
    doc := "OUT stream callback (required inside OgmrOutHandler and when configuring the global OUT fallback). Delivers time-stepped OUT(concept) slices (non-NULL context) and coalesced continuous read-only OUT(NONE) dissipations (conceptId == 0, context == NULL); info, borrowed params/locus views, and context are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 100]
def cbOgmrOutChannelCloseFn : CCallbackTypedefSpec :=
  { name := "OgmrOutChannelCloseFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrOutChannelCloseInfo*", name := "info" }],
    doc := "OUT(concept) close callback (required when configuring the global OUT fallback or a specialized OUT(concept) OgmrOutHandler; MUST be NULL for OUT(NONE) OgmrOutHandler). Paired 1:1 with outChannelOpen under natural termination (DEPLETED/BY_WORLD) and cancellation (CANCELLED), skipped on ogmrExecutionRelease, and never called for OUT(NONE); info and its borrowed params/locus views are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 110]
def cbOgmrMergeLociFn : CCallbackTypedefSpec :=
  { name := "OgmrMergeLociFn", retType := "OgmrBool",
    params := [{ cType := "void*", name := "userdata" }, { cType := "uint32_t", name := "entryCount" }, { cType := "const OgmrLocusMergeEntry*", name := "entries" }, { cType := "OgmrLocusSink", name := "sink" }],
    doc := "Optional Adapter callback (NULL selects deterministic first-maximum-weight fallback; may also be registered per non-zero locusTag via ogmrAdapterBuilderSetMergeLociForLocus). Merges entryCount >= 2 loci whose internal logical weights are positive by writing via ogmrLocusSinkWrite and returning OGMR_TRUE; returning OGMR_FALSE or omitting a successful write triggers the deterministic first-maximum-weight fallback computed over internal logical positive weights. Core may commonly rescale entries[i].weight to fit binary64 so extremely small relative weights can project to 0.0; custom mergeLoci callbacks must tolerate 0.0 weight entries. Entries, nested locus views, and sink are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 120]
def cbOgmrDiagnosticFn : CCallbackTypedefSpec :=
  { name := "OgmrDiagnosticFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrDiagnostic*", name := "diagnostic" }],
    doc := "Optional Adapter callback (NULL disables runtime diagnostics). Receives read-only clamping, activation-limit, and unhandled-locus notifications during stepping; diagnostic is borrowed only for the duration of the call." }

@[ogmr_spec_item abiCallbackTypedef 125]
def cbOgmrCancelResidualFn : CCallbackTypedefSpec :=
  { name := "OgmrCancelResidualFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "const OgmrCancelResidualInfo*", name := "info" }],
    doc := "Optional Adapter callback (NULL suppresses residual notifications only; open-channel close callbacks still run during ogmrExecutionCancel). Receives topology-agnostic positive held residuals drained during ogmrExecutionCancel; info and its borrowed locus view are valid only during the call." }

@[ogmr_spec_item abiCallbackTypedef 127]
def cbOgmrClassifyLocusFn : CCallbackTypedefSpec :=
  { name := "OgmrClassifyLocusFn", retType := "uint32_t",
    params := [{ cType := "void*", name := "userdata" }, { cType := "OgmrBytesView", name := "locus" }],
    doc := "Optional stateless locus classifier callback (NULL disables locus classification and treats every locus as tag 0). Invoked with the live per-call ogmrExecutionStep or ogmrExecutionCancel userdata under the Execution non-reentrancy guard to map a 16-byte aligned locus view to a uint32_t locusTag (0 = wildcard/unclassified; non-zero selects locus-specialized handlers and mergeLociForLocus overrides); locus is borrowed only for the duration of the call." }

@[ogmr_spec_item abiCallbackTypedef 130]
def cbOgmrStringSinkFn : CCallbackTypedefSpec :=
  { name := "OgmrStringSinkFn", retType := "void",
    params := [{ cType := "void*", name := "userdata" }, { cType := "OgmrStringView", name := "text" }],
    doc := "Required synchronous JSON output callback passed to ogmrLexiconDumpJson and ogmrGraphDumpJson (MUST be non-NULL). Receives a borrowed UTF-8 JSON slice text valid only during the call (allocated via the owning OgmrContext allocator and freed before the dump function returns); userdata is forwarded uninterpreted." }

/-! ## 7. Minimal Complete C11 Usage Sketch (`@[ogmr_spec_item abiUsageSketch]`) -/

@[ogmr_spec_item abiUsageSketch 10]
def c11UsageSketch : String :=
"```c
#include <ogmr/ogmr.h>

static void OGMR_CALL on_in_channel_step(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    (void)ud; (void)info;
    ogmrInChannelContextSupply(ctx, 100.0); /* supply 100 units into the continuous IN stream */
    ogmrInChannelContextClose(ctx);         /* and close IN */
}

static void OGMR_CALL on_out_channel_open(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    (void)ud; (void)info; (void)ctx;
    /* Optional: inspect info->flowKind (CONTINUOUS vs PULSE) and configure B_eff or outLocus */
}

static void OGMR_CALL on_out_channel_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* discrete read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void OGMR_CALL on_out_channel_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* continuous read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void OGMR_CALL on_out_channel_close(void* ud, const OgmrOutChannelCloseInfo* info) {
    (void)ud; (void)info; /* revert reversible modulations using info->channelId / info->outLocus */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrGraphBuilder gb = NULL;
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

    if (ogmrGraphBuilderCreate(lex, &gb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrGraphBuilderAddNode(gb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrGraphBuilderAddNode(gb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    /* bandwidth = 0.0 lowers to infinite (+INFINITY) capacity */
    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrGraphBuilderAddChannel(gb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrGraphBuilderBuild(gb, &graph) != OGMR_STATUS_OK) goto cleanup;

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
    ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```"

/-! ## 8. Kernel-Checked Lean <-> C11 Enum Bijections, Tier-2 Lockstep & All-33 Struct Layouts -/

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

def validationErrorCodeToC : ValidationErrorCode → String × Nat
  | .none                  => ("OGMR_VALIDATION_ERROR_NONE", 0)
  | .arbitrageCycle        => ("OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE", 1)
  | .emptyGraph            => ("OGMR_VALIDATION_ERROR_EMPTY_GRAPH", 2)
  | .exitWeightOverflow    => ("OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW", 3)
  | .zeroLatencyCycle      => ("OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE", 4)
  | .unreachableConversion => ("OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION", 5)
  | .unallowedMeasure      => ("OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE", 6)
  | .unresolvedMeasure     => ("OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE", 7)
  | .invalidParamCount     => ("OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT", 8)
  | .invalidExitKind       => ("OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND", 9)
  | .unresolvedConcept     => ("OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT", 10)
  | .unhandledInMeasure    => ("OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE", 11)
  | .unhandledOutConcept   => ("OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT", 12)
  | .unhandledOutNone      => ("OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE", 13)

def adapterStrictFlagValueToC : AdapterStrictFlagValue → String × Nat
  | .none            => ("OGMR_ADAPTER_STRICT_NONE", 0)
  | .in_             => ("OGMR_ADAPTER_STRICT_IN", 1)
  | .outConcept      => ("OGMR_ADAPTER_STRICT_OUT_CONCEPT", 2)
  | .outConceptExact => ("OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT", 4)
  | .outNone         => ("OGMR_ADAPTER_STRICT_OUT_NONE", 8)
  | .locusTotal      => ("OGMR_ADAPTER_STRICT_LOCUS_TOTAL", 16)
  | .default_        => ("OGMR_ADAPTER_STRICT_DEFAULT", 3)
  | .all             => ("OGMR_ADAPTER_STRICT_ALL", 31)

def unhandledLocusPolicyToC : UnhandledLocusPolicy → String × Nat
  | .rest    => ("OGMR_UNHANDLED_LOCUS_POLICY_REST", 0)
  | .outNone => ("OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE", 1)

/-- Kernel-checked total bijection between ALL 11 Lean semantic types and ALL 11 C11 `*_FORCE32`
    enumerations (including the explicit `RunStatus` <-> `OgmrExecutionState` 0/1 mapping,
    `Option JsonErrorCode` <-> `OgmrJsonErrorCode`, `ValidationErrorCode` <-> `OgmrValidationErrorCode`,
    `AdapterStrictFlagValue` <-> `OgmrAdapterStrictFlags`, and
    `UnhandledLocusPolicy` <-> `OgmrUnhandledLocusPolicy`). -/
theorem abi_all_enums_bijective_with_lean :
    (∀ s1 s2 : ApiStatus, apiStatusToC s1 = apiStatusToC s2 → s1 = s2) ∧
    (∀ e1 e2 : Option ExitKind, exitKindToC e1 = exitKindToC e2 → e1 = e2) ∧
    (∀ m1 m2 : StepMode, stepModeToC m1 = stepModeToC m2 → m1 = m2) ∧
    (∀ r1 r2 : RunStatus, runStatusToC r1 = runStatusToC r2 → r1 = r2) ∧
    (∀ f1 f2 : FlowKind, flowKindToC f1 = flowKindToC f2 → f1 = f2) ∧
    (∀ c1 c2 : CloseReason, closeReasonToC c1 = closeReasonToC c2 → c1 = c2) ∧
    (∀ g1 g2 : Option DiagnosticCode, diagCodeToC g1 = diagCodeToC g2 → g1 = g2) ∧
    (∀ j1 j2 : Option JsonErrorCode, jsonErrorCodeToC j1 = jsonErrorCodeToC j2 → j1 = j2) ∧
    (∀ v1 v2 : ValidationErrorCode, validationErrorCodeToC v1 = validationErrorCodeToC v2 → v1 = v2) ∧
    (∀ a1 a2 : AdapterStrictFlagValue, adapterStrictFlagValueToC a1 = adapterStrictFlagValueToC a2 → a1 = a2) ∧
    (∀ p1 p2 : UnhandledLocusPolicy, unhandledLocusPolicyToC p1 = unhandledLocusPolicyToC p2 → p1 = p2) ∧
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
      [none, some .bandwidthClamped, some .suppliedClamped, some .consumedClamped, some .matchGainClamped, some .activationLimitHit, some .unhandledLocus].map diagCodeToC ∧
    enumOgmrJsonErrorCode.itemsWithoutForce32 =
      [none, some .«syntax», some .schemaType, some .missingField, some .unknownField, some .unresolvedRef, some .duplicateName, some .valueOutOfRange, some .validationFailed].map jsonErrorCodeToC ∧
    enumOgmrValidationErrorCode.itemsWithoutForce32 =
      [.none, .arbitrageCycle, .emptyGraph, .exitWeightOverflow, .zeroLatencyCycle, .unreachableConversion, .unallowedMeasure, .unresolvedMeasure, .invalidParamCount, .invalidExitKind, .unresolvedConcept, .unhandledInMeasure, .unhandledOutConcept, .unhandledOutNone].map validationErrorCodeToC ∧
    enumOgmrAdapterStrictFlags.itemsWithoutForce32 =
      [.none, .in_, .outConcept, .outConceptExact, .outNone, .locusTotal, .default_, .all].map adapterStrictFlagValueToC ∧
    enumOgmrUnhandledLocusPolicy.itemsWithoutForce32 =
      [.rest, .outNone].map unhandledLocusPolicyToC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩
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
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [validationErrorCodeToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [adapterStrictFlagValueToC] at h)
  · intro a b h; cases a <;> cases b <;> first | rfl | (simp [unhandledLocusPolicyToC] at h)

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

/-- Kernel-checked 64-bit `sizeof`, `alignof`, and `paddingBytes` verification for ALL 33 structs! -/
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
    (structNamedGraph.sizeOf = 24 ∧ structNamedGraph.alignOf = 8 ∧ structNamedGraph.paddingBytes = 0) ∧
    (structJsonError.sizeOf = 24 ∧ structJsonError.alignOf = 8 ∧ structJsonError.paddingBytes = 4) ∧
    (structExecutionDesc.sizeOf = 32 ∧ structExecutionDesc.alignOf = 8 ∧ structExecutionDesc.paddingBytes = 4) ∧
    (structMeasureInfo.sizeOf = 24 ∧ structMeasureInfo.alignOf = 8 ∧ structMeasureInfo.paddingBytes = 4) ∧
    (structConceptInfo.sizeOf = 48 ∧ structConceptInfo.alignOf = 8 ∧ structConceptInfo.paddingBytes = 4) ∧
    (structConversionInfo.sizeOf = 24 ∧ structConversionInfo.alignOf = 8 ∧ structConversionInfo.paddingBytes = 0) ∧
    (structConversionRoute.sizeOf = 24 ∧ structConversionRoute.alignOf = 8 ∧ structConversionRoute.paddingBytes = 0) ∧
    (structNodeInfo.sizeOf = 48 ∧ structNodeInfo.alignOf = 8 ∧ structNodeInfo.paddingBytes = 0) ∧
    (structChannelInfo.sizeOf = 32 ∧ structChannelInfo.alignOf = 8 ∧ structChannelInfo.paddingBytes = 0) ∧
    (structInstanceInfo.sizeOf = 24 ∧ structInstanceInfo.alignOf = 8 ∧ structInstanceInfo.paddingBytes = 4) ∧
    (structGraphEntryInfo.sizeOf = 16 ∧ structGraphEntryInfo.alignOf = 8 ∧ structGraphEntryInfo.paddingBytes = 4) ∧
    (structInChannelOpenInfo.sizeOf = 56 ∧ structInChannelOpenInfo.alignOf = 8 ∧ structInChannelOpenInfo.paddingBytes = 4) ∧
    (structInChannelStepInfo.sizeOf = 72 ∧ structInChannelStepInfo.alignOf = 8 ∧ structInChannelStepInfo.paddingBytes = 4) ∧
    (structInChannelCloseInfo.sizeOf = 56 ∧ structInChannelCloseInfo.alignOf = 8 ∧ structInChannelCloseInfo.paddingBytes = 0) ∧
    (structOutChannelOpenInfo.sizeOf = 64 ∧ structOutChannelOpenInfo.alignOf = 8 ∧ structOutChannelOpenInfo.paddingBytes = 0) ∧
    (structOutChannelPulseInfo.sizeOf = 80 ∧ structOutChannelPulseInfo.alignOf = 8 ∧ structOutChannelPulseInfo.paddingBytes = 4) ∧
    (structOutChannelStreamInfo.sizeOf = 88 ∧ structOutChannelStreamInfo.alignOf = 8 ∧ structOutChannelStreamInfo.paddingBytes = 4) ∧
    (structOutChannelCloseInfo.sizeOf = 72 ∧ structOutChannelCloseInfo.alignOf = 8 ∧ structOutChannelCloseInfo.paddingBytes = 0) ∧
    (structLocusMergeEntry.sizeOf = 24 ∧ structLocusMergeEntry.alignOf = 8 ∧ structLocusMergeEntry.paddingBytes = 0) ∧
    (structDiagnostic.sizeOf = 40 ∧ structDiagnostic.alignOf = 8 ∧ structDiagnostic.paddingBytes = 4) ∧
    (structValidationError.sizeOf = 40 ∧ structValidationError.alignOf = 8 ∧ structValidationError.paddingBytes = 4) ∧
    (structCancelResidualInfo.sizeOf = 40 ∧ structCancelResidualInfo.alignOf = 8 ∧ structCancelResidualInfo.paddingBytes = 4) ∧
    (structInHandler.sizeOf = 24 ∧ structInHandler.alignOf = 8 ∧ structInHandler.paddingBytes = 0) ∧
    (structOutHandler.sizeOf = 32 ∧ structOutHandler.alignOf = 8 ∧ structOutHandler.paddingBytes = 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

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
    " *    and every derived Lexicon, Graph, Adapter, Builder, and Execution.",
    " *  - Shared immutable handles (OgmrContext, OgmrLexicon, OgmrGraph, OgmrAdapter) are",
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
    (callbacks.flatMap fun cb =>
      cCommentBlock "" cb.doc ++ [s!"typedef {cb.retType} (OGMR_CALL *{cb.name})({emitParamList cb.params});"]) ++ [""]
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
