import { loadNativeAddon } from "./load-addon.ts";

/* ========================================================================= */
/* 1. Authoritative Enumerations & Value Sentinels                           */
/* ========================================================================= */

export const Status = {
  OK: 0,
  INVALID_ARGUMENT: 1,
  INVALID_STATE: 2,
  VALIDATION_FAILED: 3,
  ALREADY_EXISTS: 4,
  REENTRANT_CALL: 5,
  NOT_FOUND: 6,
  OUT_OF_MEMORY: 7,
} as const;
export type Status = (typeof Status)[keyof typeof Status];

export const ExitKind = {
  NONE: 0,
  FLOW: 1,
  MATCH: 2,
  REST: 3,
} as const;
export type ExitKind = (typeof ExitKind)[keyof typeof ExitKind];

export const StepMode = {
  FIXED: 0,
  EXACT_SUBSTEP: 1,
} as const;
export type StepMode = (typeof StepMode)[keyof typeof StepMode];

export const ExecutionState = {
  FINISHED: 0,
  ACTIVE: 1,
  CANCELLED: 2,
} as const;
export type ExecutionState = (typeof ExecutionState)[keyof typeof ExecutionState];

export const FlowKind = {
  CONTINUOUS: 0,
  PULSE: 1,
} as const;
export type FlowKind = (typeof FlowKind)[keyof typeof FlowKind];

export const CloseReason = {
  DEPLETED: 0,
  BY_WORLD: 1,
  CANCELLED: 2,
} as const;
export type CloseReason = (typeof CloseReason)[keyof typeof CloseReason];

export const DiagnosticCode = {
  NONE: 0,
  BANDWIDTH_CLAMPED: 1,
  SUPPLIED_CLAMPED: 2,
  CONSUMED_CLAMPED: 3,
  MATCH_GAIN_CLAMPED: 4,
  ACTIVATION_LIMIT_HIT: 5,
  UNHANDLED_LOCUS: 6,
} as const;
export type DiagnosticCode = (typeof DiagnosticCode)[keyof typeof DiagnosticCode];

export const JsonErrorCode = {
  NONE: 0,
  SYNTAX: 1,
  SCHEMA_TYPE: 2,
  MISSING_FIELD: 3,
  UNKNOWN_FIELD: 4,
  UNRESOLVED_REF: 5,
  DUPLICATE_NAME: 6,
  VALUE_OUT_OF_RANGE: 7,
  VALIDATION_FAILED: 8,
} as const;
export type JsonErrorCode = (typeof JsonErrorCode)[keyof typeof JsonErrorCode];

export const ValidationErrorCode = {
  NONE: 0,
  ARBITRAGE_CYCLE: 1,
  EMPTY_GRAPH: 2,
  EXIT_WEIGHT_OVERFLOW: 3,
  ZERO_LATENCY_CYCLE: 4,
  UNREACHABLE_CONVERSION: 5,
  UNALLOWED_MEASURE: 6,
  UNRESOLVED_MEASURE: 7,
  INVALID_PARAM_COUNT: 8,
  INVALID_EXIT_KIND: 9,
  UNRESOLVED_CONCEPT: 10,
  UNHANDLED_IN_MEASURE: 11,
  UNHANDLED_OUT_CONCEPT: 12,
  UNHANDLED_OUT_NONE: 13,
} as const;
export type ValidationErrorCode =
  (typeof ValidationErrorCode)[keyof typeof ValidationErrorCode];

export const AdapterStrictFlags = {
  NONE: 0,
  IN: 1,
  OUT_CONCEPT: 2,
  OUT_CONCEPT_EXACT: 4,
  OUT_NONE: 8,
  LOCUS_TOTAL: 16,
  DEFAULT: 3,
  ALL: 31,
} as const;
export type AdapterStrictFlags =
  (typeof AdapterStrictFlags)[keyof typeof AdapterStrictFlags];

export const UnhandledLocusPolicy = {
  REST: 0,
  OUT_NONE: 1,
} as const;
export type UnhandledLocusPolicy =
  (typeof UnhandledLocusPolicy)[keyof typeof UnhandledLocusPolicy];

export type MeasureId = number;
export type ConceptId = number;
export type NodeId = number;
export type InstanceId = number;
export type ChannelId = bigint;
export type LocusTag = number;

export const MEASURE_ID_NONE: MeasureId = 0;
export const CONCEPT_ID_NONE: ConceptId = 0;
export const NODE_ID_NONE: NodeId = 0;
export const INSTANCE_ID_NONE: InstanceId = 0;
export const CHANNEL_ID_NONE: ChannelId = 0n;
export const LOCUS_TAG_ANY: LocusTag = 0;

/* ========================================================================= */
/* 2. Public Interfaces, Version & Structured Errors                         */
/* ========================================================================= */

export interface VersionInfo {
  readonly major: number;
  readonly minor: number;
  readonly patch: number;
  readonly packed: number;
}

export interface JsonError {
  readonly byteOffset: number;
  readonly line: number;
  readonly column: number;
  readonly code: JsonErrorCode;
}

export interface ValidationError {
  readonly code: ValidationErrorCode;
  readonly instanceId: InstanceId;
  readonly nodeId: NodeId;
  readonly exitKind: ExitKind;
  readonly measureId: MeasureId;
  readonly toMeasureId: MeasureId;
  readonly conceptId: ConceptId;
  readonly value: number;
}

export class OgmrError extends Error {
  readonly status: Status;
  readonly jsonError: JsonError | undefined;
  readonly validationError: ValidationError | undefined;

  constructor(
    status: Status,
    message: string,
    jsonError?: JsonError,
    validationError?: ValidationError,
  ) {
    super(message);
    this.name = "OgmrError";
    this.status = status;
    this.jsonError = jsonError;
    this.validationError = validationError;
  }
}

export interface ContextDesc {
  readonly maxActivationsPerStep?: number;
  readonly quantumEpsilon?: number;
}

export interface ParamDesc {
  readonly name?: string;
  readonly min: number;
  readonly max: number;
}

export interface ConceptDesc {
  readonly name: string;
  readonly allowedMeasures?: readonly MeasureId[];
  readonly params?: readonly ParamDesc[];
}

export interface MeasureInfo {
  readonly id: MeasureId;
  readonly name: string;
}

export interface ParamInfo {
  readonly name: string;
  readonly min: number;
  readonly max: number;
}

export interface ConceptInfo {
  readonly id: ConceptId;
  readonly name: string;
  readonly allowedMeasures: readonly MeasureId[];
  readonly params: readonly ParamInfo[];
}

export interface ConversionInfo {
  readonly fromMeasureId: MeasureId;
  readonly toMeasureId: MeasureId;
  readonly rate: number;
  readonly loss: number;
}

export interface ConversionRoute {
  readonly reachable: boolean;
  readonly hops: number;
  readonly rate: number;
  readonly retention: number;
}

export interface NodeDesc {
  readonly measureId?: MeasureId;
  readonly conceptId?: ConceptId;
  readonly threshold?: number;
  readonly leak?: number;
  readonly params?: readonly number[] | Float64Array;
}

export interface ChannelDesc {
  readonly fromNodeId: NodeId;
  readonly toNodeId: NodeId;
  readonly exitKind?: ExitKind;
  readonly weight?: number;
  readonly bandwidth?: number;
}

export interface NodeInfo {
  readonly id: NodeId;
  readonly instanceId: InstanceId;
  readonly sourceNodeId: NodeId;
  readonly measureId: MeasureId;
  readonly conceptId: ConceptId;
  readonly threshold: number;
  readonly leak: number;
  readonly params: readonly number[];
}

export interface ChannelInfo {
  readonly fromNodeId: NodeId;
  readonly toNodeId: NodeId;
  readonly exitKind: ExitKind;
  readonly instanceId: InstanceId;
  readonly weight: number;
  readonly bandwidth: number;
}

export interface NamedGraph {
  readonly name: string;
  readonly graph: Graph;
}

export interface InstanceInfo {
  readonly id: InstanceId;
  readonly firstNodeId: NodeId;
  readonly nodeCount: number;
  readonly graph: Graph;
}

export interface GraphEntryInfo {
  readonly measureId: MeasureId;
  readonly topologyBandwidth: number;
}

export interface ExecutionDesc {
  readonly initialLocus?: Uint8Array;
  readonly sourceTag?: bigint | number;
  readonly stepMode?: StepMode;
}

export interface InChannelOpenInfo {
  readonly channelId: ChannelId;
  readonly entryIndex: number;
  readonly entryCount: number;
  readonly measureId: MeasureId;
  readonly topologyBandwidth: number;
  readonly inLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface InChannelStepInfo {
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly dTau: number;
  readonly budget: number;
  readonly inLocus: Uint8Array;
  readonly outLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface InChannelCloseInfo {
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly reason: CloseReason;
  readonly inLocus: Uint8Array;
  readonly outLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface OutChannelOpenInfo {
  readonly channelId: ChannelId;
  readonly flowKind: FlowKind;
  readonly measureId: MeasureId;
  readonly conceptId: ConceptId;
  readonly params: readonly number[];
  readonly topologyBandwidth: number;
  readonly inLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface OutChannelPulseInfo {
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly conceptId: ConceptId;
  readonly params: readonly number[];
  readonly budget: number;
  readonly inLocus: Uint8Array;
  readonly outLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface OutChannelStreamInfo {
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly conceptId: ConceptId;
  readonly params: readonly number[];
  readonly dTau: number;
  readonly budget: number;
  readonly inLocus: Uint8Array;
  readonly outLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface OutChannelCloseInfo {
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly conceptId: ConceptId;
  readonly reason: CloseReason;
  readonly params: readonly number[];
  readonly inLocus: Uint8Array;
  readonly outLocus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface LocusMergeEntry {
  readonly locus: Uint8Array;
  readonly weight: number;
}

export interface DiagnosticInfo {
  readonly code: DiagnosticCode;
  readonly channelId: ChannelId;
  readonly reported: number;
  readonly clamped: number;
  readonly sourceTag: bigint;
}
export type Diagnostic = DiagnosticInfo;

export interface CancelResidualInfo {
  readonly measureId: MeasureId;
  readonly amount: number;
  readonly locus: Uint8Array;
  readonly sourceTag: bigint;
}

export interface ChannelOpenContext {
  setBandwidth(bandwidth: number): void;
  setOutLocus(outLocus: Uint8Array): void;
  close(): void;
}

export interface InChannelContext {
  supply(amount: number): void;
  setOutLocus(outLocus: Uint8Array): void;
  close(): void;
}

export interface OutChannelContext {
  consume(amount: number): void;
  addMatch(hitLocus: Uint8Array, gain: number): void;
  setOutLocus(outLocus: Uint8Array): void;
  close(): void;
}

export interface LocusSink {
  write(bytes: Uint8Array): void;
}

export type InChannelOpenFn<W = unknown> = (
  world: W,
  info: InChannelOpenInfo,
  ctx: ChannelOpenContext,
) => void;

export type InChannelStepFn<W = unknown> = (
  world: W,
  info: InChannelStepInfo,
  ctx: InChannelContext,
) => void;

export type InChannelCloseFn<W = unknown> = (
  world: W,
  info: InChannelCloseInfo,
) => void;

export type OutChannelOpenFn<W = unknown> = (
  world: W,
  info: OutChannelOpenInfo,
  ctx: ChannelOpenContext,
) => void;

export type OutChannelPulseFn<W = unknown> = (
  world: W,
  info: OutChannelPulseInfo,
  ctx: OutChannelContext | null,
) => void;

export type OutChannelStreamFn<W = unknown> = (
  world: W,
  info: OutChannelStreamInfo,
  ctx: OutChannelContext | null,
) => void;

export type OutChannelCloseFn<W = unknown> = (
  world: W,
  info: OutChannelCloseInfo,
) => void;

export type MergeLociFn<W = unknown> = (
  world: W,
  entries: readonly LocusMergeEntry[],
  sink: LocusSink,
) => boolean;

export type DiagnosticFn<W = unknown> = (
  world: W,
  diagnostic: DiagnosticInfo,
) => void;

export type CancelResidualFn<W = unknown> = (
  world: W,
  info: CancelResidualInfo,
) => void;

export type ClassifyLocusFn<W = unknown> = (
  world: W,
  locus: Uint8Array,
) => LocusTag;

export interface InHandler<W = unknown> {
  readonly open?: InChannelOpenFn<W> | null;
  readonly step: InChannelStepFn<W>;
  readonly close?: InChannelCloseFn<W> | null;
}

export interface OutHandler<W = unknown> {
  readonly open?: OutChannelOpenFn<W> | null;
  readonly pulse: OutChannelPulseFn<W>;
  readonly stream: OutChannelStreamFn<W>;
  readonly close?: OutChannelCloseFn<W> | null;
}

export interface OutConceptHandler<W = unknown> extends OutHandler<W> {
  readonly open: OutChannelOpenFn<W>;
  readonly close: OutChannelCloseFn<W>;
}

export interface OutNoneHandler<W = unknown> extends OutHandler<W> {
  readonly open?: null;
  readonly close?: null;
}

/* ========================================================================= */
/* 3. Native Addon Loading & Internal Handle Registry                        */
/* ========================================================================= */

type NativeHandle = object;

interface NativeNamedGraph {
  readonly name: string;
  readonly graph: NativeHandle;
}

interface NativeInstanceInfo {
  readonly id: InstanceId;
  readonly firstNodeId: NodeId;
  readonly nodeCount: number;
  readonly graph: NativeHandle;
}

interface OgmrNativeAddon {
  readonly version: VersionInfo;
  _setErrorFactory(
    fn: (
      status: Status,
      message: string,
      jsonError?: JsonError,
      validationError?: ValidationError,
    ) => OgmrError,
  ): void;

  contextCreate(desc?: ContextDesc): NativeHandle;
  contextAddRef(ctx: NativeHandle): void;
  contextRelease(ctx: NativeHandle): void;

  lexiconBuilderCreate(ctx: NativeHandle): NativeHandle;
  lexiconBuilderImport(builder: NativeHandle, source: NativeHandle): void;
  lexiconBuilderAddMeasure(builder: NativeHandle, name: string): MeasureId;
  lexiconBuilderAddConversion(
    builder: NativeHandle,
    fromId: MeasureId,
    toId: MeasureId,
    rate: number,
    loss?: number,
  ): void;
  lexiconBuilderAddConcept(builder: NativeHandle, desc: ConceptDesc): ConceptId;
  lexiconBuilderLoadJson(
    builder: NativeHandle,
    json: string,
    imports?: readonly NativeHandle[],
  ): void;
  lexiconBuilderClear(builder: NativeHandle): void;
  lexiconBuilderBuild(builder: NativeHandle): NativeHandle;
  lexiconBuilderGetLastError(builder: NativeHandle): ValidationError;
  lexiconBuilderRelease(builder: NativeHandle): void;

  lexiconAddRef(lex: NativeHandle): void;
  lexiconRelease(lex: NativeHandle): void;
  lexiconFindMeasure(lex: NativeHandle, name: string): MeasureId;
  lexiconFindConcept(lex: NativeHandle, name: string): ConceptId;
  lexiconGetMeasureCount(lex: NativeHandle): number;
  lexiconGetMeasureAt(lex: NativeHandle, index: number): MeasureInfo;
  lexiconGetMeasureInfo(lex: NativeHandle, id: MeasureId): MeasureInfo;
  lexiconGetConceptCount(lex: NativeHandle): number;
  lexiconGetConceptAt(lex: NativeHandle, index: number): ConceptInfo;
  lexiconGetConceptInfo(lex: NativeHandle, id: ConceptId): ConceptInfo;
  lexiconGetConversionCount(lex: NativeHandle): number;
  lexiconGetConversionAt(lex: NativeHandle, index: number): ConversionInfo;
  lexiconGetConversionRoute(
    lex: NativeHandle,
    fromId: MeasureId,
    toId: MeasureId,
  ): ConversionRoute;
  lexiconDumpJson(lex: NativeHandle): string;

  graphBuilderCreate(lex: NativeHandle): NativeHandle;
  graphBuilderAddNode(builder: NativeHandle, desc: NodeDesc): NodeId;
  graphBuilderAddInstance(
    builder: NativeHandle,
    graph: NativeHandle,
  ): InstanceId;
  graphBuilderGetInstanceNode(
    builder: NativeHandle,
    instanceId: InstanceId,
    graphNodeId: NodeId,
  ): NodeId;
  graphBuilderAddChannel(builder: NativeHandle, desc: ChannelDesc): void;
  graphBuilderLoadJson(
    builder: NativeHandle,
    json: string,
    graphs?: readonly NativeNamedGraph[],
  ): void;
  graphBuilderClear(builder: NativeHandle): void;
  graphBuilderBuild(builder: NativeHandle): NativeHandle;
  graphBuilderGetLastError(builder: NativeHandle): ValidationError;
  graphBuilderRelease(builder: NativeHandle): void;

  graphAddRef(graph: NativeHandle): void;
  graphRelease(graph: NativeHandle): void;
  graphGetNodeCount(graph: NativeHandle): number;
  graphGetNodeAt(graph: NativeHandle, index: number): NodeInfo;
  graphGetNodeInfo(graph: NativeHandle, nodeId: NodeId): NodeInfo;
  graphGetChannelCount(graph: NativeHandle): number;
  graphGetChannelAt(graph: NativeHandle, index: number): ChannelInfo;
  graphGetInstanceCount(graph: NativeHandle): number;
  graphGetInstanceAt(graph: NativeHandle, index: number): NativeInstanceInfo;
  graphGetInstanceInfo(
    graph: NativeHandle,
    instanceId: InstanceId,
  ): NativeInstanceInfo;
  graphGetEntryCount(graph: NativeHandle): number;
  graphGetEntryAt(graph: NativeHandle, index: number): GraphEntryInfo;
  graphDumpJson(graph: NativeHandle): string;

  adapterBuilderCreate(ctx: NativeHandle): NativeHandle;
  adapterBuilderSetInChannelOpen(
    builder: NativeHandle,
    fn: InChannelOpenFn<never> | null,
  ): void;
  adapterBuilderSetInChannelStep(
    builder: NativeHandle,
    fn: InChannelStepFn<never> | null,
  ): void;
  adapterBuilderSetInChannelClose(
    builder: NativeHandle,
    fn: InChannelCloseFn<never> | null,
  ): void;
  adapterBuilderSetOutChannelOpen(
    builder: NativeHandle,
    fn: OutChannelOpenFn<never> | null,
  ): void;
  adapterBuilderSetOutChannelPulse(
    builder: NativeHandle,
    fn: OutChannelPulseFn<never> | null,
  ): void;
  adapterBuilderSetOutChannelStream(
    builder: NativeHandle,
    fn: OutChannelStreamFn<never> | null,
  ): void;
  adapterBuilderSetOutChannelClose(
    builder: NativeHandle,
    fn: OutChannelCloseFn<never> | null,
  ): void;
  adapterBuilderSetMergeLoci(
    builder: NativeHandle,
    fn: MergeLociFn<never> | null,
  ): void;
  adapterBuilderSetDiagnostic(
    builder: NativeHandle,
    fn: DiagnosticFn<never> | null,
  ): void;
  adapterBuilderSetCancelResidual(
    builder: NativeHandle,
    fn: CancelResidualFn<never> | null,
  ): void;
  adapterBuilderSetStrictFlags(
    builder: NativeHandle,
    strictFlags: number,
  ): void;
  adapterBuilderSetUnhandledLocusPolicy(
    builder: NativeHandle,
    policy: UnhandledLocusPolicy,
  ): void;
  adapterBuilderSetClassifyLocus(
    builder: NativeHandle,
    fn: ClassifyLocusFn<never> | null,
  ): void;
  adapterBuilderSetInHandler(
    builder: NativeHandle,
    locusTag: LocusTag,
    measureId: MeasureId,
    handler: InHandler<never> | null,
  ): void;
  adapterBuilderSetOutHandler(
    builder: NativeHandle,
    locusTag: LocusTag,
    measureId: MeasureId,
    conceptId: ConceptId,
    handler: OutHandler<never> | null,
  ): void;
  adapterBuilderSetMergeLociForLocus(
    builder: NativeHandle,
    locusTag: LocusTag,
    fn: MergeLociFn<never> | null,
  ): void;
  adapterBuilderClear(builder: NativeHandle): void;
  adapterBuilderBuild(builder: NativeHandle, keepAlive?: unknown): NativeHandle;
  adapterBuilderRelease(builder: NativeHandle): void;

  adapterAddRef(adapter: NativeHandle): void;
  adapterValidateGraph(
    adapter: NativeHandle,
    graph: NativeHandle,
  ): ValidationError | null;
  adapterRelease(adapter: NativeHandle): void;

  executionCreate(
    graph: NativeHandle,
    adapter: NativeHandle,
    desc?: ExecutionDesc,
  ): NativeHandle;
  executionStep(
    exec: NativeHandle,
    dTau: number,
    world?: unknown,
    keepAlive?: unknown,
  ): void;
  executionCancel(
    exec: NativeHandle,
    world?: unknown,
    keepAlive?: unknown,
  ): void;
  executionGetState(exec: NativeHandle): ExecutionState;
  executionRelease(exec: NativeHandle): boolean;
}

const addon = loadNativeAddon<OgmrNativeAddon>();

addon._setErrorFactory(
  (
    status: Status,
    message: string,
    jsonError?: JsonError,
    validationError?: ValidationError,
  ) => new OgmrError(status, message, jsonError, validationError),
);

export const VERSION: VersionInfo = Object.freeze({ ...addon.version });

const INTERNAL_CTOR = Symbol("ogmr.internalCtor");
const nativeHandles = new WeakMap<object, NativeHandle>();
const adapterCallbacks = new WeakMap<
  object,
  Readonly<AdapterCallbackBag<unknown>>
>();

interface AdapterCallbackBag<W> {
  inChannelOpen?: InChannelOpenFn<W> | null;
  inChannelStep?: InChannelStepFn<W> | null;
  inChannelClose?: InChannelCloseFn<W> | null;
  outChannelOpen?: OutChannelOpenFn<W> | null;
  outChannelPulse?: OutChannelPulseFn<W> | null;
  outChannelStream?: OutChannelStreamFn<W> | null;
  outChannelClose?: OutChannelCloseFn<W> | null;
  mergeLoci?: MergeLociFn<W> | null;
  diagnostic?: DiagnosticFn<W> | null;
  cancelResidual?: CancelResidualFn<W> | null;
  classifyLocus?: ClassifyLocusFn<W> | null;
  inHandlers?: Map<string, InHandler<W>>;
  outHandlers?: Map<string, OutHandler<W>>;
  mergeLociForLocus?: Map<LocusTag, MergeLociFn<W>>;
}

function requireHandle(instance: object, typeName: string): NativeHandle {
  const handle = nativeHandles.get(instance);
  if (handle === undefined) {
    throw new TypeError(`Invalid ${typeName} instance`);
  }
  return handle;
}

/* ========================================================================= */
/* 4. Target-Class API (1:1 with OGMR C11 Handles)                           */
/* ========================================================================= */

export class Context {
  constructor(desc?: ContextDesc) {
    nativeHandles.set(this, addon.contextCreate(desc));
  }

  addRef(): void {
    addon.contextAddRef(requireHandle(this, "Context"));
  }

  release(): void {
    addon.contextRelease(requireHandle(this, "Context"));
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

export class Lexicon {
  constructor(token: symbol, handle: object) {
    if (token !== INTERNAL_CTOR) {
      throw new TypeError("Lexicon must be constructed via LexiconBuilder.build()");
    }
    nativeHandles.set(this, handle);
  }

  findMeasure(name: string): MeasureId {
    return addon.lexiconFindMeasure(requireHandle(this, "Lexicon"), name);
  }

  findConcept(name: string): ConceptId {
    return addon.lexiconFindConcept(requireHandle(this, "Lexicon"), name);
  }

  getMeasureCount(): number {
    return addon.lexiconGetMeasureCount(requireHandle(this, "Lexicon"));
  }

  getMeasureAt(index: number): MeasureInfo {
    return addon.lexiconGetMeasureAt(requireHandle(this, "Lexicon"), index);
  }

  getMeasureInfo(id: MeasureId): MeasureInfo {
    return addon.lexiconGetMeasureInfo(requireHandle(this, "Lexicon"), id);
  }

  getConceptCount(): number {
    return addon.lexiconGetConceptCount(requireHandle(this, "Lexicon"));
  }

  getConceptAt(index: number): ConceptInfo {
    return addon.lexiconGetConceptAt(requireHandle(this, "Lexicon"), index);
  }

  getConceptInfo(id: ConceptId): ConceptInfo {
    return addon.lexiconGetConceptInfo(requireHandle(this, "Lexicon"), id);
  }

  getConversionCount(): number {
    return addon.lexiconGetConversionCount(requireHandle(this, "Lexicon"));
  }

  getConversionAt(index: number): ConversionInfo {
    return addon.lexiconGetConversionAt(requireHandle(this, "Lexicon"), index);
  }

  getConversionRoute(fromId: MeasureId, toId: MeasureId): ConversionRoute {
    return addon.lexiconGetConversionRoute(requireHandle(this, "Lexicon"), fromId, toId);
  }

  dumpJson(): string {
    return addon.lexiconDumpJson(requireHandle(this, "Lexicon"));
  }

  addRef(): void {
    addon.lexiconAddRef(requireHandle(this, "Lexicon"));
  }

  release(): void {
    addon.lexiconRelease(requireHandle(this, "Lexicon"));
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

export class LexiconBuilder {
  constructor(context: Context) {
    nativeHandles.set(
      this,
      addon.lexiconBuilderCreate(requireHandle(context, "Context")),
    );
  }

  import(sourceLexicon: Lexicon): this {
    addon.lexiconBuilderImport(
      requireHandle(this, "LexiconBuilder"),
      requireHandle(sourceLexicon, "Lexicon"),
    );
    return this;
  }

  addMeasure(name: string): MeasureId {
    return addon.lexiconBuilderAddMeasure(
      requireHandle(this, "LexiconBuilder"),
      name,
    );
  }

  addConversion(
    fromId: MeasureId,
    toId: MeasureId,
    rate: number,
    loss = 0.0,
  ): this {
    addon.lexiconBuilderAddConversion(
      requireHandle(this, "LexiconBuilder"),
      fromId,
      toId,
      rate,
      loss,
    );
    return this;
  }

  addConcept(desc: ConceptDesc): ConceptId {
    return addon.lexiconBuilderAddConcept(
      requireHandle(this, "LexiconBuilder"),
      desc,
    );
  }

  loadJson(json: string, imports?: readonly Lexicon[]): this {
    const rawImports = imports?.map((lex) => requireHandle(lex, "Lexicon"));
    addon.lexiconBuilderLoadJson(
      requireHandle(this, "LexiconBuilder"),
      json,
      rawImports,
    );
    return this;
  }

  clear(): this {
    addon.lexiconBuilderClear(requireHandle(this, "LexiconBuilder"));
    return this;
  }

  build(): Lexicon {
    const handle = addon.lexiconBuilderBuild(requireHandle(this, "LexiconBuilder"));
    return new Lexicon(INTERNAL_CTOR, handle);
  }

  getLastError(): ValidationError {
    return addon.lexiconBuilderGetLastError(requireHandle(this, "LexiconBuilder"));
  }

  release(): void {
    addon.lexiconBuilderRelease(requireHandle(this, "LexiconBuilder"));
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

function wrapInstanceInfo(raw: NativeInstanceInfo): InstanceInfo {
  return {
    id: raw.id,
    firstNodeId: raw.firstNodeId,
    nodeCount: raw.nodeCount,
    graph: new Graph(INTERNAL_CTOR, raw.graph),
  };
}

export class Graph {
  constructor(token: symbol, handle: object) {
    if (token !== INTERNAL_CTOR) {
      throw new TypeError("Graph must be constructed via GraphBuilder.build()");
    }
    nativeHandles.set(this, handle);
  }

  getNodeCount(): number {
    return addon.graphGetNodeCount(requireHandle(this, "Graph"));
  }

  getNodeAt(index: number): NodeInfo {
    return addon.graphGetNodeAt(requireHandle(this, "Graph"), index);
  }

  getNodeInfo(nodeId: NodeId): NodeInfo {
    return addon.graphGetNodeInfo(requireHandle(this, "Graph"), nodeId);
  }

  getChannelCount(): number {
    return addon.graphGetChannelCount(requireHandle(this, "Graph"));
  }

  getChannelAt(index: number): ChannelInfo {
    return addon.graphGetChannelAt(requireHandle(this, "Graph"), index);
  }

  getInstanceCount(): number {
    return addon.graphGetInstanceCount(requireHandle(this, "Graph"));
  }

  getInstanceAt(index: number): InstanceInfo {
    return wrapInstanceInfo(
      addon.graphGetInstanceAt(requireHandle(this, "Graph"), index),
    );
  }

  getInstanceInfo(instanceId: InstanceId): InstanceInfo {
    return wrapInstanceInfo(
      addon.graphGetInstanceInfo(requireHandle(this, "Graph"), instanceId),
    );
  }

  getEntryCount(): number {
    return addon.graphGetEntryCount(requireHandle(this, "Graph"));
  }

  getEntryAt(index: number): GraphEntryInfo {
    return addon.graphGetEntryAt(requireHandle(this, "Graph"), index);
  }

  dumpJson(): string {
    return addon.graphDumpJson(requireHandle(this, "Graph"));
  }

  addRef(): void {
    addon.graphAddRef(requireHandle(this, "Graph"));
  }

  release(): void {
    addon.graphRelease(requireHandle(this, "Graph"));
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

export class GraphBuilder {
  constructor(lexicon: Lexicon) {
    nativeHandles.set(
      this,
      addon.graphBuilderCreate(requireHandle(lexicon, "Lexicon")),
    );
  }

  addNode(desc: NodeDesc): NodeId {
    return addon.graphBuilderAddNode(
      requireHandle(this, "GraphBuilder"),
      desc,
    );
  }

  addInstance(graph: Graph): InstanceId {
    return addon.graphBuilderAddInstance(
      requireHandle(this, "GraphBuilder"),
      requireHandle(graph, "Graph"),
    );
  }

  getInstanceNode(instanceId: InstanceId, graphNodeId: NodeId): NodeId {
    return addon.graphBuilderGetInstanceNode(
      requireHandle(this, "GraphBuilder"),
      instanceId,
      graphNodeId,
    );
  }

  addChannel(desc: ChannelDesc): this {
    addon.graphBuilderAddChannel(requireHandle(this, "GraphBuilder"), desc);
    return this;
  }

  loadJson(json: string, graphs?: readonly NamedGraph[]): this {
    const rawGraphs = graphs?.map((entry) => ({
      name: entry.name,
      graph: requireHandle(entry.graph, "Graph"),
    }));
    addon.graphBuilderLoadJson(
      requireHandle(this, "GraphBuilder"),
      json,
      rawGraphs,
    );
    return this;
  }

  clear(): this {
    addon.graphBuilderClear(requireHandle(this, "GraphBuilder"));
    return this;
  }

  build(): Graph {
    const handle = addon.graphBuilderBuild(requireHandle(this, "GraphBuilder"));
    return new Graph(INTERNAL_CTOR, handle);
  }

  getLastError(): ValidationError {
    return addon.graphBuilderGetLastError(requireHandle(this, "GraphBuilder"));
  }

  release(): void {
    addon.graphBuilderRelease(requireHandle(this, "GraphBuilder"));
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

export class Adapter<W = unknown> {
  declare readonly _worldType?: (world: W) => void;
  private _ownedRefs: number;

  constructor(token: symbol, handle: object) {
    if (token !== INTERNAL_CTOR) {
      throw new TypeError("Adapter must be constructed via AdapterBuilder.build()");
    }
    nativeHandles.set(this, handle);
    this._ownedRefs = 1;
  }

  addRef(): void {
    addon.adapterAddRef(requireHandle(this, "Adapter"));
    if (this._ownedRefs > 0) {
      this._ownedRefs++;
    }
  }

  /**
   * Pure read-only pre-flight check running the exact static graph coverage
   * validation performed by `new Execution(graph, adapter)`.
   *
   * Returns `null` when `graph` is executable and fully covered under this
   * adapter's configured `strictFlags`, `classifyLocus`, and
   * `unhandledLocusPolicy`, or a structured `ValidationError` when static
   * validation fails (`EMPTY_GRAPH`, `UNHANDLED_IN_MEASURE`,
   * `UNHANDLED_OUT_CONCEPT`, or `UNHANDLED_OUT_NONE`). Throws `OgmrError`
   * (`Status.INVALID_ARGUMENT`) on invalid arguments such as cross-Context
   * or released handles.
   */
  validateGraph(graph: Graph): ValidationError | null {
    return addon.adapterValidateGraph(
      requireHandle(this, "Adapter"),
      requireHandle(graph, "Graph"),
    );
  }

  release(): void {
    addon.adapterRelease(requireHandle(this, "Adapter"));
    if (this._ownedRefs > 0) {
      this._ownedRefs--;
      if (this._ownedRefs === 0) {
        adapterCallbacks.delete(this);
      }
    }
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

export class AdapterBuilder<W = unknown> {
  private _callbacks: AdapterCallbackBag<W> = {};

  constructor(context: Context) {
    nativeHandles.set(
      this,
      addon.adapterBuilderCreate(requireHandle(context, "Context")),
    );
  }

  setInChannelOpen(fn: InChannelOpenFn<W> | null): this {
    addon.adapterBuilderSetInChannelOpen(
      requireHandle(this, "AdapterBuilder"),
      fn as InChannelOpenFn<never> | null,
    );
    this._callbacks.inChannelOpen = fn;
    return this;
  }

  setInChannelStep(fn: InChannelStepFn<W> | null): this {
    addon.adapterBuilderSetInChannelStep(
      requireHandle(this, "AdapterBuilder"),
      fn as InChannelStepFn<never> | null,
    );
    this._callbacks.inChannelStep = fn;
    return this;
  }

  setInChannelClose(fn: InChannelCloseFn<W> | null): this {
    addon.adapterBuilderSetInChannelClose(
      requireHandle(this, "AdapterBuilder"),
      fn as InChannelCloseFn<never> | null,
    );
    this._callbacks.inChannelClose = fn;
    return this;
  }

  setOutChannelOpen(fn: OutChannelOpenFn<W> | null): this {
    addon.adapterBuilderSetOutChannelOpen(
      requireHandle(this, "AdapterBuilder"),
      fn as OutChannelOpenFn<never> | null,
    );
    this._callbacks.outChannelOpen = fn;
    return this;
  }

  setOutChannelPulse(fn: OutChannelPulseFn<W> | null): this {
    addon.adapterBuilderSetOutChannelPulse(
      requireHandle(this, "AdapterBuilder"),
      fn as OutChannelPulseFn<never> | null,
    );
    this._callbacks.outChannelPulse = fn;
    return this;
  }

  setOutChannelStream(fn: OutChannelStreamFn<W> | null): this {
    addon.adapterBuilderSetOutChannelStream(
      requireHandle(this, "AdapterBuilder"),
      fn as OutChannelStreamFn<never> | null,
    );
    this._callbacks.outChannelStream = fn;
    return this;
  }

  setOutChannelClose(fn: OutChannelCloseFn<W> | null): this {
    addon.adapterBuilderSetOutChannelClose(
      requireHandle(this, "AdapterBuilder"),
      fn as OutChannelCloseFn<never> | null,
    );
    this._callbacks.outChannelClose = fn;
    return this;
  }

  setMergeLoci(fn: MergeLociFn<W> | null): this {
    addon.adapterBuilderSetMergeLoci(
      requireHandle(this, "AdapterBuilder"),
      fn as MergeLociFn<never> | null,
    );
    this._callbacks.mergeLoci = fn;
    return this;
  }

  setDiagnostic(fn: DiagnosticFn<W> | null): this {
    addon.adapterBuilderSetDiagnostic(
      requireHandle(this, "AdapterBuilder"),
      fn as DiagnosticFn<never> | null,
    );
    this._callbacks.diagnostic = fn;
    return this;
  }

  setCancelResidual(fn: CancelResidualFn<W> | null): this {
    addon.adapterBuilderSetCancelResidual(
      requireHandle(this, "AdapterBuilder"),
      fn as CancelResidualFn<never> | null,
    );
    this._callbacks.cancelResidual = fn ?? undefined;
    return this;
  }

  setStrictFlags(strictFlags: number): this {
    addon.adapterBuilderSetStrictFlags(
      requireHandle(this, "AdapterBuilder"),
      strictFlags,
    );
    return this;
  }

  setUnhandledLocusPolicy(policy: UnhandledLocusPolicy): this {
    addon.adapterBuilderSetUnhandledLocusPolicy(
      requireHandle(this, "AdapterBuilder"),
      policy,
    );
    return this;
  }

  setClassifyLocus(fn: ClassifyLocusFn<W> | null): this {
    addon.adapterBuilderSetClassifyLocus(
      requireHandle(this, "AdapterBuilder"),
      fn as ClassifyLocusFn<never> | null,
    );
    this._callbacks.classifyLocus = fn;
    return this;
  }

  setInHandler(
    locusTag: LocusTag,
    measureId: MeasureId,
    handler: InHandler<W> | null,
  ): this {
    const key = `${locusTag}:${measureId}`;
    if (handler == null) {
      addon.adapterBuilderSetInHandler(
        requireHandle(this, "AdapterBuilder"),
        locusTag,
        measureId,
        null,
      );
      this._callbacks.inHandlers?.delete(key);
      return this;
    }
    const snapshot =
      typeof handler === "object"
        ? ({
            open: handler.open,
            step: handler.step,
            close: handler.close,
          } as InHandler<W>)
        : handler;
    addon.adapterBuilderSetInHandler(
      requireHandle(this, "AdapterBuilder"),
      locusTag,
      measureId,
      snapshot as InHandler<never>,
    );
    (this._callbacks.inHandlers ??= new Map()).set(key, snapshot);
    return this;
  }

  setOutHandler(
    locusTag: LocusTag,
    measureId: MeasureId,
    conceptId: ConceptId,
    handler: OutHandler<W> | null,
  ): this {
    const key = `${locusTag}:${measureId}:${conceptId}`;
    if (handler == null) {
      addon.adapterBuilderSetOutHandler(
        requireHandle(this, "AdapterBuilder"),
        locusTag,
        measureId,
        conceptId,
        null,
      );
      this._callbacks.outHandlers?.delete(key);
      return this;
    }
    const snapshot =
      typeof handler === "object"
        ? ({
            open: handler.open,
            pulse: handler.pulse,
            stream: handler.stream,
            close: handler.close,
          } as OutHandler<W>)
        : handler;
    addon.adapterBuilderSetOutHandler(
      requireHandle(this, "AdapterBuilder"),
      locusTag,
      measureId,
      conceptId,
      snapshot as OutHandler<never>,
    );
    (this._callbacks.outHandlers ??= new Map()).set(key, snapshot);
    return this;
  }

  setMergeLociForLocus(locusTag: LocusTag, fn: MergeLociFn<W> | null): this {
    addon.adapterBuilderSetMergeLociForLocus(
      requireHandle(this, "AdapterBuilder"),
      locusTag,
      fn as MergeLociFn<never> | null,
    );
    if (fn == null) {
      this._callbacks.mergeLociForLocus?.delete(locusTag);
    } else {
      (this._callbacks.mergeLociForLocus ??= new Map()).set(locusTag, fn);
    }
    return this;
  }

  clear(): this {
    addon.adapterBuilderClear(requireHandle(this, "AdapterBuilder"));
    this._callbacks = {};
    return this;
  }

  build(): Adapter<W> {
    const handle = addon.adapterBuilderBuild(
      requireHandle(this, "AdapterBuilder"),
      this._callbacks,
    );
    const adapter = new Adapter<W>(INTERNAL_CTOR, handle);
    const snapshot: AdapterCallbackBag<W> = {
      ...this._callbacks,
      inHandlers: this._callbacks.inHandlers
        ? new Map(this._callbacks.inHandlers)
        : undefined,
      outHandlers: this._callbacks.outHandlers
        ? new Map(this._callbacks.outHandlers)
        : undefined,
      mergeLociForLocus: this._callbacks.mergeLociForLocus
        ? new Map(this._callbacks.mergeLociForLocus)
        : undefined,
    };
    adapterCallbacks.set(
      adapter,
      Object.freeze(snapshot) as Readonly<AdapterCallbackBag<unknown>>,
    );
    return adapter;
  }

  release(): void {
    addon.adapterBuilderRelease(requireHandle(this, "AdapterBuilder"));
    this._callbacks = {};
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

export interface ExecutionHandle extends Disposable {
  getState(): ExecutionState;
  release(): void;
}

export class Execution<W = unknown> implements ExecutionHandle {
  private _callbacks: Readonly<AdapterCallbackBag<unknown>> | null;

  constructor(graph: Graph, adapter: Adapter<W>, desc?: ExecutionDesc) {
    const callbacks = adapterCallbacks.get(adapter) ?? null;
    nativeHandles.set(
      this,
      addon.executionCreate(
        requireHandle(graph, "Graph"),
        requireHandle(adapter, "Adapter"),
        desc,
      ),
    );
    this._callbacks = callbacks;
  }

  /**
   * Advances an active execution by `dTau >= 0`, delivering per-call `world`
   * to adapter callbacks.
   *
   * Exception policy: if a JS callback throws, the first thrown JS value
   * (including primitives) is preserved and rethrown after Core finishes the
   * call. Further non-teardown callbacks are suppressed and newly opening
   * channels are rejected before entering JS, while required `inChannelClose` /
   * `outChannelClose` teardown callbacks for channels already opened in JS are
   * still delivered (clearing any secondary teardown exception without
   * overwriting the first).
   */
  step(
    dTau: number,
    ...args: undefined extends W ? [world?: W] : [world: W]
  ): void {
    addon.executionStep(
      requireHandle(this, "Execution"),
      dTau,
      args[0],
      this._callbacks,
    );
  }

  /**
   * Cancels an active execution, delivering `inChannelClose` /
   * `outChannelClose` with `CloseReason.CANCELLED` to every channel previously
   * opened in JS, and then draining all positive held residual measure into
   * the optional `cancelResidual` callback (if configured) before zeroing
   * physical stores and transitioning to `ExecutionState.CANCELLED`.
   *
   * Exception policy: if a teardown callback throws, remaining already-opened
   * channels still receive their `inChannelClose` / `outChannelClose`
   * notifications while subsequent `cancelResidual` invocations are suppressed
   * (Core still drains and zeroes all remaining physical stores); the first
   * thrown JS value (including `undefined`) is preserved and rethrown once
   * cancellation completes.
   */
  cancel(...args: undefined extends W ? [world?: W] : [world: W]): void {
    addon.executionCancel(
      requireHandle(this, "Execution"),
      args[0],
      this._callbacks,
    );
  }

  getState(): ExecutionState {
    return addon.executionGetState(requireHandle(this, "Execution"));
  }

  /**
   * Releases the native execution handle without invoking any adapter
   * callbacks (zero-callback release semantics). Call `cancel()` first if open
   * channels require teardown notifications.
   */
  release(): void {
    if (addon.executionRelease(requireHandle(this, "Execution"))) {
      this._callbacks = null;
    }
  }

  [Symbol.dispose](): void {
    this.release();
  }
}

/* ========================================================================= */
/* 5. Convenience Locus Serialization Helpers                                */
/* ========================================================================= */

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder("utf-8", { fatal: true });

export function encodeJsonLocus(value: unknown): Uint8Array {
  if (value === undefined) {
    return new Uint8Array(0);
  }
  return textEncoder.encode(JSON.stringify(value));
}

export function decodeJsonLocus<T = unknown>(bytes: Uint8Array): T | undefined {
  if (bytes.byteLength === 0) {
    return undefined;
  }
  return JSON.parse(textDecoder.decode(bytes)) as T;
}
