/**
 * Polymorphic Typed Binary Locus Codec for OGMR opaque `Uint8Array` loci (`kits/locus.ts`).
 *
 * Geometry and relational scopes live INSIDE the opaque binary Locus rather than in concept
 * mode-dispatch parameters. Encodes 3 domain locus families deterministically with zero external
 * dependencies:
 *   - Spatial (`0x01`): 2-byte header + 9 little-endian IEEE-754 float64 frame coordinates
 *     (`pos`, `forward`, `normal`) + optional `SpatialShape`, `pairPos`, and length-prefixed
 *     UTF-8 identifiers (`entityId`, `sourceId`, `pairEntityId`, `tag`).
 *   - Social (`0x02`): 2-byte header + 1-byte `SocialScope` + length-prefixed UTF-8 strings
 *     (`actorId`, optional `targetActorId`, `factionId`, `fromActor`, `topic`) and optional u32
 *     `depth` -- ZERO spatial coordinates.
 *   - Occult (`0x03`): 2-byte header + 1-byte `OccultScope` + length-prefixed UTF-8 strings
 *     (`entityId`, optional `targetEntityId`, `groupId`, `fromEntity`, `rite`) -- ZERO spatial
 *     coordinates.
 */
import { LOCUS_TAG_ANY, type LocusTag } from '@ogmr/node';
import { addScaled, isFiniteVec, norm, scale, ZERO, type Vec3 } from './vec.ts';

/**
 * Geometric shape carried directly inside a `SpatialLocusData`.
 *
 * - `point`: point locus (default when `shape` is omitted).
 * - `polygon`: regular N-gon of circumradius `radius` in the plane orthogonal to `normal`;
 *   when `Math.floor(sides) < 3 || Math.floor(sides) >= 16`, interpreted as a disk (2D) or sphere (3D).
 * - `cone`: cone/sector centered at `pos` pointing along `forward` with full aperture `angle` in
 *   radians (`halfAngle = angle * 0.5`) and length `range`.
 * - `wall`: box centered at `pos` spanning `width` perpendicular to `forward` (and along `normal` in 3D)
 *   and `thickness` along `forward`.
 * - `ring`: annulus/shell between `innerRadius` and `outerRadius` around `pos`.
 */
export type SpatialShape =
  | { kind: 'point' }
  | { kind: 'polygon'; sides: number; radius: number }
  | { kind: 'cone'; angle: number; range: number }
  | { kind: 'wall'; width: number; thickness: number }
  | { kind: 'ring'; innerRadius: number; outerRadius: number };

export interface SpatialLocusData {
  kind: 'spatial';
  pos: Vec3;
  forward: Vec3;
  normal: Vec3;
  /** Omitted or `{ kind: 'point' }` represents a point locus. */
  shape?: SpatialShape;
  /** Attached/hit/caster entity id. */
  entityId?: string;
  /** Original caster/source entity id. */
  sourceId?: string;
  /** Optional second endpoint for tether/swap/pair operations. */
  pairPos?: Vec3;
  /** Optional second entity id for tether/swap/pair operations. */
  pairEntityId?: string;
  /** Optional short surface/material/event label. */
  tag?: string;
}

export type SocialScope = 'actor' | 'neighbors' | 'faction' | 'rivals' | 'city' | 'edge';

export interface SocialLocusData {
  kind: 'social';
  /** Relational scope over the social graph (default `'actor'`). */
  scope: SocialScope;
  actorId: string;
  /** Target actor for `'edge'` scope or directed pact/debate operations. */
  targetActorId?: string;
  /** Faction identifier for `'faction'` or `'rivals'` scopes. */
  factionId?: string;
  /** Integer hop depth for `'neighbors'` scope (default 1 when interpreted). */
  depth?: number;
  /** Originating speaker actorId (for speaker-binding operations). */
  fromActor?: string;
  topic?: string;
}

export type OccultScope = 'entity' | 'bloodline' | 'covenant' | 'sanctum' | 'relic' | 'pair';

export interface OccultLocusData {
  kind: 'occult';
  /** Relational scope over the occult graph (default `'entity'`). */
  scope: OccultScope;
  entityId: string;
  /** Target entity for `'pair'` scope (e.g. transfusion / vow binding). */
  targetEntityId?: string;
  /** Group identifier for `'bloodline'`, `'covenant'`, or `'sanctum'` scopes. */
  groupId?: string;
  /** Originating ritualist entityId (for ritualist-binding operations). */
  fromEntity?: string;
  rite?: string;
}

export type SandboxLocus = SpatialLocusData | SocialLocusData | OccultLocusData;

/**
 * Non-zero OGMR `LocusTag` values (`1..5`) for `SpatialLocusData` shapes.
 * Tag `0` remains reserved for `LOCUS_TAG_ANY`.
 */
export const SPATIAL_LOCUS_TAG = {
  POINT: 1,
  POLYGON: 2,
  CONE: 3,
  WALL: 4,
  RING: 5,
} as const;
export type SpatialLocusTag = (typeof SPATIAL_LOCUS_TAG)[keyof typeof SPATIAL_LOCUS_TAG];

/**
 * Non-zero OGMR `LocusTag` values (`1..6`) for `SocialLocusData` scopes.
 * Tag `0` remains reserved for `LOCUS_TAG_ANY`.
 */
export const SOCIAL_LOCUS_TAG = {
  ACTOR: 1,
  NEIGHBORS: 2,
  FACTION: 3,
  RIVALS: 4,
  CITY: 5,
  EDGE: 6,
} as const;
export type SocialLocusTag = (typeof SOCIAL_LOCUS_TAG)[keyof typeof SOCIAL_LOCUS_TAG];

/**
 * Non-zero OGMR `LocusTag` values (`1..6`) for `OccultLocusData` scopes.
 * Tag `0` remains reserved for `LOCUS_TAG_ANY`.
 */
export const OCCULT_LOCUS_TAG = {
  ENTITY: 1,
  BLOODLINE: 2,
  COVENANT: 3,
  SANCTUM: 4,
  RELIC: 5,
  PAIR: 6,
} as const;
export type OccultLocusTag = (typeof OCCULT_LOCUS_TAG)[keyof typeof OCCULT_LOCUS_TAG];

const TAG_SPATIAL = 0x01;
const TAG_SOCIAL = 0x02;
const TAG_OCCULT = 0x03;

const SPATIAL_FLAG_ENTITY = 0x01;
const SPATIAL_FLAG_SOURCE = 0x02;
const SPATIAL_FLAG_TAG = 0x04;
const SPATIAL_FLAG_SHAPE = 0x08;
const SPATIAL_FLAG_PAIR_POS = 0x10;
const SPATIAL_FLAG_PAIR_ENTITY = 0x20;
const SPATIAL_FLAGS_MASK =
  SPATIAL_FLAG_ENTITY |
  SPATIAL_FLAG_SOURCE |
  SPATIAL_FLAG_TAG |
  SPATIAL_FLAG_SHAPE |
  SPATIAL_FLAG_PAIR_POS |
  SPATIAL_FLAG_PAIR_ENTITY;
const SPATIAL_FIXED_BYTES = 2 + 9 * 8; // 74 bytes

const SHAPE_TAG_POINT = 0x00;
const SHAPE_TAG_POLYGON = 0x01;
const SHAPE_TAG_CONE = 0x02;
const SHAPE_TAG_WALL = 0x03;
const SHAPE_TAG_RING = 0x04;

const SOCIAL_FLAG_FROM = 0x01;
const SOCIAL_FLAG_TOPIC = 0x02;
const SOCIAL_FLAG_TARGET = 0x04;
const SOCIAL_FLAG_FACTION = 0x08;
const SOCIAL_FLAG_DEPTH = 0x10;
const SOCIAL_FLAGS_MASK =
  SOCIAL_FLAG_FROM |
  SOCIAL_FLAG_TOPIC |
  SOCIAL_FLAG_TARGET |
  SOCIAL_FLAG_FACTION |
  SOCIAL_FLAG_DEPTH;

const SOCIAL_SCOPES: readonly SocialScope[] = ['actor', 'neighbors', 'faction', 'rivals', 'city', 'edge'];
const SOCIAL_SCOPE_TO_TAG: Readonly<Record<SocialScope, number>> = {
  actor: 0x00,
  neighbors: 0x01,
  faction: 0x02,
  rivals: 0x03,
  city: 0x04,
  edge: 0x05,
};

const OCCULT_FLAG_FROM = 0x01;
const OCCULT_FLAG_RITE = 0x02;
const OCCULT_FLAG_TARGET = 0x04;
const OCCULT_FLAG_GROUP = 0x08;
const OCCULT_FLAGS_MASK =
  OCCULT_FLAG_FROM |
  OCCULT_FLAG_RITE |
  OCCULT_FLAG_TARGET |
  OCCULT_FLAG_GROUP;

const OCCULT_SCOPES: readonly OccultScope[] = ['entity', 'bloodline', 'covenant', 'sanctum', 'relic', 'pair'];
const OCCULT_SCOPE_TO_TAG: Readonly<Record<OccultScope, number>> = {
  entity: 0x00,
  bloodline: 0x01,
  covenant: 0x02,
  sanctum: 0x03,
  relic: 0x04,
  pair: 0x05,
};

const canonicalFloat = (x: number): number => (x === 0 ? 0 : x);

const canonicalVec3 = (v: Vec3): Vec3 => [
  canonicalFloat(v[0]),
  canonicalFloat(v[1]),
  canonicalFloat(v[2]),
];

function cloneShape(shape: SpatialShape): SpatialShape {
  switch (shape.kind) {
    case 'point':
      return { kind: 'point' };
    case 'polygon':
      return { kind: 'polygon', sides: canonicalFloat(shape.sides), radius: canonicalFloat(shape.radius) };
    case 'cone':
      return { kind: 'cone', angle: canonicalFloat(shape.angle), range: canonicalFloat(shape.range) };
    case 'wall':
      return { kind: 'wall', width: canonicalFloat(shape.width), thickness: canonicalFloat(shape.thickness) };
    case 'ring':
      return {
        kind: 'ring',
        innerRadius: canonicalFloat(shape.innerRadius),
        outerRadius: canonicalFloat(shape.outerRadius),
      };
  }
}

function shapeByteLength(shape: SpatialShape): number {
  return shape.kind === 'point' ? 1 : 1 + 16;
}

function writeShape(out: Uint8Array, view: DataView, offset: number, shape: SpatialShape): number {
  switch (shape.kind) {
    case 'point':
      out[offset] = SHAPE_TAG_POINT;
      return offset + 1;
    case 'polygon':
      out[offset] = SHAPE_TAG_POLYGON;
      view.setFloat64(offset + 1, canonicalFloat(shape.sides), true);
      view.setFloat64(offset + 9, canonicalFloat(shape.radius), true);
      return offset + 17;
    case 'cone':
      out[offset] = SHAPE_TAG_CONE;
      view.setFloat64(offset + 1, canonicalFloat(shape.angle), true);
      view.setFloat64(offset + 9, canonicalFloat(shape.range), true);
      return offset + 17;
    case 'wall':
      out[offset] = SHAPE_TAG_WALL;
      view.setFloat64(offset + 1, canonicalFloat(shape.width), true);
      view.setFloat64(offset + 9, canonicalFloat(shape.thickness), true);
      return offset + 17;
    case 'ring':
      out[offset] = SHAPE_TAG_RING;
      view.setFloat64(offset + 1, canonicalFloat(shape.innerRadius), true);
      view.setFloat64(offset + 9, canonicalFloat(shape.outerRadius), true);
      return offset + 17;
  }
}

function readShape(
  bytes: Uint8Array,
  view: DataView,
  offset: number,
): { shape: SpatialShape; next: number } | null {
  if (offset >= bytes.byteLength) return null;
  const tag = bytes[offset]!;
  if (tag === SHAPE_TAG_POINT) {
    return { shape: { kind: 'point' }, next: offset + 1 };
  }
  if (offset + 17 > bytes.byteLength) return null;
  const a = view.getFloat64(offset + 1, true);
  const b = view.getFloat64(offset + 9, true);
  if (!Number.isFinite(a) || !Number.isFinite(b) || a < 0 || b < 0) return null;
  const ca = canonicalFloat(a);
  const cb = canonicalFloat(b);
  switch (tag) {
    case SHAPE_TAG_POLYGON:
      return { shape: { kind: 'polygon', sides: ca, radius: cb }, next: offset + 17 };
    case SHAPE_TAG_CONE:
      return { shape: { kind: 'cone', angle: ca, range: cb }, next: offset + 17 };
    case SHAPE_TAG_WALL:
      return { shape: { kind: 'wall', width: ca, thickness: cb }, next: offset + 17 };
    case SHAPE_TAG_RING:
      return { shape: { kind: 'ring', innerRadius: ca, outerRadius: cb }, next: offset + 17 };
    default:
      return null;
  }
}

function utf8ByteLength(str: string): number {
  let bytes = 0;
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    if (c < 0x80) {
      bytes += 1;
    } else if (c < 0x800) {
      bytes += 2;
    } else if (c >= 0xd800 && c <= 0xdbff && i + 1 < str.length) {
      const c2 = str.charCodeAt(i + 1);
      if (c2 >= 0xdc00 && c2 <= 0xdfff) {
        bytes += 4;
        i++;
      } else {
        bytes += 3;
      }
    } else {
      bytes += 3;
    }
  }
  return bytes;
}

function writeU32Str(out: Uint8Array, view: DataView, offset: number, str: string, byteLen: number): number {
  view.setUint32(offset, byteLen, true);
  let pos = offset + 4;
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    if (c < 0x80) {
      out[pos++] = c;
    } else if (c < 0x800) {
      out[pos++] = 0xc0 | (c >> 6);
      out[pos++] = 0x80 | (c & 0x3f);
    } else if (c >= 0xd800 && c <= 0xdbff && i + 1 < str.length) {
      const c2 = str.charCodeAt(i + 1);
      if (c2 >= 0xdc00 && c2 <= 0xdfff) {
        const cp = 0x10000 + ((c - 0xd800) << 10) + (c2 - 0xdc00);
        out[pos++] = 0xf0 | (cp >> 18);
        out[pos++] = 0x80 | ((cp >> 12) & 0x3f);
        out[pos++] = 0x80 | ((cp >> 6) & 0x3f);
        out[pos++] = 0x80 | (cp & 0x3f);
        i++;
      } else {
        out[pos++] = 0xef;
        out[pos++] = 0xbf;
        out[pos++] = 0xbd;
      }
    } else if (c >= 0xd800 && c <= 0xdfff) {
      out[pos++] = 0xef;
      out[pos++] = 0xbf;
      out[pos++] = 0xbd;
    } else {
      out[pos++] = 0xe0 | (c >> 12);
      out[pos++] = 0x80 | ((c >> 6) & 0x3f);
      out[pos++] = 0x80 | (c & 0x3f);
    }
  }
  return pos;
}

function decodeUtf8Strict(bytes: Uint8Array, start: number, end: number): string | null {
  let out = '';
  let i = start;
  while (i < end) {
    const b0 = bytes[i++]!;
    if (b0 < 0x80) {
      out += String.fromCharCode(b0);
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i >= end) return null;
      const b1 = bytes[i++]!;
      if ((b1 & 0xc0) !== 0x80) return null;
      out += String.fromCharCode(((b0 & 0x1f) << 6) | (b1 & 0x3f));
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      if (i + 1 >= end) return null;
      const b1 = bytes[i++]!;
      const b2 = bytes[i++]!;
      if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80) return null;
      if (b0 === 0xe0 && b1 < 0xa0) return null;
      if (b0 === 0xed && b1 >= 0xa0) return null;
      out += String.fromCharCode(((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f));
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      if (i + 2 >= end) return null;
      const b1 = bytes[i++]!;
      const b2 = bytes[i++]!;
      const b3 = bytes[i++]!;
      if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80 || (b3 & 0xc0) !== 0x80) return null;
      if (b0 === 0xf0 && b1 < 0x90) return null;
      if (b0 === 0xf4 && b1 >= 0x90) return null;
      const cp = ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f);
      out += String.fromCodePoint(cp);
    } else {
      return null;
    }
  }
  return out;
}

function readU32Str(bytes: Uint8Array, view: DataView, offset: number): { value: string; next: number } | null {
  if (offset + 4 > bytes.byteLength) return null;
  const len = view.getUint32(offset, true);
  const start = offset + 4;
  if (len > bytes.byteLength - start) return null;
  const end = start + len;
  const value = decodeUtf8Strict(bytes, start, end);
  return value === null ? null : { value, next: end };
}

export function isSpatialLocus(loc: SandboxLocus | null | undefined): loc is SpatialLocusData {
  return loc !== null && loc !== undefined && loc.kind === 'spatial';
}

export function isSocialLocus(loc: SandboxLocus | null | undefined): loc is SocialLocusData {
  return loc !== null && loc !== undefined && loc.kind === 'social';
}

export function isOccultLocus(loc: SandboxLocus | null | undefined): loc is OccultLocusData {
  return loc !== null && loc !== undefined && loc.kind === 'occult';
}

/**
 * Strict codec-consistent classifier for binary `SpatialLocusData` buffers.
 *
 * Returns a non-zero `SPATIAL_LOCUS_TAG` (`1..5`) if and only if `decodeLocus(bytes)`
 * succeeds with a valid `SpatialLocusData` (validating header flags, finite frame
 * coordinates, optional shape bounds/finiteness, optional `pairPos`, strict UTF-8
 * strings, and zero trailing bytes). Never throws; returns `LOCUS_TAG_ANY` (`0`)
 * for non-spatial, malformed, truncated, or trailing-byte buffers.
 */
export function classifySpatialLocus(bytes: Uint8Array): LocusTag {
  const decoded = decodeLocus(bytes);
  if (!isSpatialLocus(decoded)) {
    return LOCUS_TAG_ANY;
  }
  const shape = decoded.shape;
  if (!shape || shape.kind === 'point') {
    return SPATIAL_LOCUS_TAG.POINT;
  }
  switch (shape.kind) {
    case 'polygon':
      return SPATIAL_LOCUS_TAG.POLYGON;
    case 'cone':
      return SPATIAL_LOCUS_TAG.CONE;
    case 'wall':
      return SPATIAL_LOCUS_TAG.WALL;
    case 'ring':
      return SPATIAL_LOCUS_TAG.RING;
  }
}

/**
 * Strict codec-consistent classifier for binary `SocialLocusData` buffers.
 *
 * Returns a non-zero `SOCIAL_LOCUS_TAG` (`1..6`) if and only if `decodeLocus(bytes)`
 * succeeds with a valid `SocialLocusData` (validating header flags, scope tag,
 * mandatory `actorId` and optional UTF-8 strings, optional `depth`, and zero trailing
 * bytes). Never throws; returns `LOCUS_TAG_ANY` (`0`) otherwise.
 */
export function classifySocialLocus(bytes: Uint8Array): LocusTag {
  const decoded = decodeLocus(bytes);
  if (!isSocialLocus(decoded)) {
    return LOCUS_TAG_ANY;
  }
  switch (decoded.scope) {
    case 'actor':
      return SOCIAL_LOCUS_TAG.ACTOR;
    case 'neighbors':
      return SOCIAL_LOCUS_TAG.NEIGHBORS;
    case 'faction':
      return SOCIAL_LOCUS_TAG.FACTION;
    case 'rivals':
      return SOCIAL_LOCUS_TAG.RIVALS;
    case 'city':
      return SOCIAL_LOCUS_TAG.CITY;
    case 'edge':
      return SOCIAL_LOCUS_TAG.EDGE;
  }
}

/**
 * Strict codec-consistent classifier for binary `OccultLocusData` buffers.
 *
 * Returns a non-zero `OCCULT_LOCUS_TAG` (`1..6`) if and only if `decodeLocus(bytes)`
 * succeeds with a valid `OccultLocusData` (validating header flags, scope tag,
 * mandatory `entityId` and optional UTF-8 strings, and zero trailing bytes).
 * Never throws; returns `LOCUS_TAG_ANY` (`0`) otherwise.
 */
export function classifyOccultLocus(bytes: Uint8Array): LocusTag {
  const decoded = decodeLocus(bytes);
  if (!isOccultLocus(decoded)) {
    return LOCUS_TAG_ANY;
  }
  switch (decoded.scope) {
    case 'entity':
      return OCCULT_LOCUS_TAG.ENTITY;
    case 'bloodline':
      return OCCULT_LOCUS_TAG.BLOODLINE;
    case 'covenant':
      return OCCULT_LOCUS_TAG.COVENANT;
    case 'sanctum':
      return OCCULT_LOCUS_TAG.SANCTUM;
    case 'relic':
      return OCCULT_LOCUS_TAG.RELIC;
    case 'pair':
      return OCCULT_LOCUS_TAG.PAIR;
  }
}

/** Construct a canonical `SpatialLocusData` with normalised `forward` and `normal`. */
export function makeSpatialLocusData(
  pos: Vec3,
  forward: Vec3 = [1, 0, 0],
  normal: Vec3 = [0, 0, 1],
  opts: Omit<SpatialLocusData, 'kind' | 'pos' | 'forward' | 'normal'> = {},
): SpatialLocusData {
  const safePos: Vec3 = isFiniteVec(pos) ? canonicalVec3(pos) : [0, 0, 0];
  const safeFwd: Vec3 = canonicalVec3(norm(isFiniteVec(forward) ? forward : [1, 0, 0], [1, 0, 0]));
  const safeNrm: Vec3 = canonicalVec3(norm(isFiniteVec(normal) ? normal : [0, 0, 1], [0, 0, 1]));
  return {
    kind: 'spatial',
    pos: safePos,
    forward: safeFwd,
    normal: safeNrm,
    ...(opts.shape !== undefined ? { shape: cloneShape(opts.shape) } : {}),
    ...(opts.entityId !== undefined ? { entityId: opts.entityId } : {}),
    ...(opts.sourceId !== undefined ? { sourceId: opts.sourceId } : {}),
    ...(opts.pairPos !== undefined && isFiniteVec(opts.pairPos) ? { pairPos: canonicalVec3(opts.pairPos) } : {}),
    ...(opts.pairEntityId !== undefined ? { pairEntityId: opts.pairEntityId } : {}),
    ...(opts.tag !== undefined ? { tag: opts.tag } : {}),
  };
}

/** Construct a 0D `SocialLocusData` (zero spatial coordinates). */
export function makeSocialLocusData(
  actorId: string,
  opts: Omit<SocialLocusData, 'kind' | 'actorId' | 'scope'> & { scope?: SocialScope } = {},
): SocialLocusData {
  const depth =
    opts.depth !== undefined && Number.isFinite(opts.depth)
      ? Math.max(0, Math.floor(opts.depth))
      : undefined;
  return {
    kind: 'social',
    scope: opts.scope ?? 'actor',
    actorId,
    ...(opts.targetActorId !== undefined ? { targetActorId: opts.targetActorId } : {}),
    ...(opts.factionId !== undefined ? { factionId: opts.factionId } : {}),
    ...(depth !== undefined ? { depth } : {}),
    ...(opts.fromActor !== undefined ? { fromActor: opts.fromActor } : {}),
    ...(opts.topic !== undefined ? { topic: opts.topic } : {}),
  };
}

/** Construct a 0D `OccultLocusData` (zero spatial coordinates). */
export function makeOccultLocusData(
  entityId: string,
  opts: Omit<OccultLocusData, 'kind' | 'entityId' | 'scope'> & { scope?: OccultScope } = {},
): OccultLocusData {
  return {
    kind: 'occult',
    scope: opts.scope ?? 'entity',
    entityId,
    ...(opts.targetEntityId !== undefined ? { targetEntityId: opts.targetEntityId } : {}),
    ...(opts.groupId !== undefined ? { groupId: opts.groupId } : {}),
    ...(opts.fromEntity !== undefined ? { fromEntity: opts.fromEntity } : {}),
    ...(opts.rite !== undefined ? { rite: opts.rite } : {}),
  };
}

/** Return a copy of a `SpatialLocusData` with a new `SpatialShape`. */
export function withSpatialShape(loc: SpatialLocusData, shape: SpatialShape): SpatialLocusData {
  return {
    ...loc,
    pos: canonicalVec3(loc.pos),
    forward: canonicalVec3(loc.forward),
    normal: canonicalVec3(loc.normal),
    ...(loc.pairPos !== undefined ? { pairPos: canonicalVec3(loc.pairPos) } : {}),
    shape: cloneShape(shape),
  };
}

/** Return a copy of a `SocialLocusData` with an updated `SocialScope` and optional metadata. */
export function withSocialScope(
  loc: SocialLocusData,
  scope: SocialScope,
  extra: Partial<Pick<SocialLocusData, 'targetActorId' | 'factionId' | 'depth' | 'fromActor' | 'topic'>> = {},
): SocialLocusData {
  const next: SocialLocusData = {
    kind: 'social',
    scope,
    actorId: loc.actorId,
  };
  const targetActorId = 'targetActorId' in extra ? extra.targetActorId : loc.targetActorId;
  const factionId = 'factionId' in extra ? extra.factionId : loc.factionId;
  const rawDepth = 'depth' in extra ? extra.depth : loc.depth;
  const fromActor = 'fromActor' in extra ? extra.fromActor : loc.fromActor;
  const topic = 'topic' in extra ? extra.topic : loc.topic;

  if (targetActorId !== undefined) next.targetActorId = targetActorId;
  if (factionId !== undefined) next.factionId = factionId;
  if (rawDepth !== undefined && Number.isFinite(rawDepth)) next.depth = Math.max(0, Math.floor(rawDepth));
  if (fromActor !== undefined) next.fromActor = fromActor;
  if (topic !== undefined) next.topic = topic;
  return next;
}

/** Return a copy of an `OccultLocusData` with an updated `OccultScope` and optional metadata. */
export function withOccultScope(
  loc: OccultLocusData,
  scope: OccultScope,
  extra: Partial<Pick<OccultLocusData, 'targetEntityId' | 'groupId' | 'fromEntity' | 'rite'>> = {},
): OccultLocusData {
  const next: OccultLocusData = {
    kind: 'occult',
    scope,
    entityId: loc.entityId,
  };
  const targetEntityId = 'targetEntityId' in extra ? extra.targetEntityId : loc.targetEntityId;
  const groupId = 'groupId' in extra ? extra.groupId : loc.groupId;
  const fromEntity = 'fromEntity' in extra ? extra.fromEntity : loc.fromEntity;
  const rite = 'rite' in extra ? extra.rite : loc.rite;

  if (targetEntityId !== undefined) next.targetEntityId = targetEntityId;
  if (groupId !== undefined) next.groupId = groupId;
  if (fromEntity !== undefined) next.fromEntity = fromEntity;
  if (rite !== undefined) next.rite = rite;
  return next;
}

/**
 * Effective radial extent of a locus: returns polygon `radius`, cone `range`, wall half-width,
 * ring `outerRadius`, or `pointDefault` (0.75 m) for a point locus. Returns 0 for non-spatial loci.
 */
export function locusEffectiveRadius(loc: SandboxLocus, pointDefault = 0.75): number {
  if (loc.kind !== 'spatial') return 0;
  const shape = loc.shape;
  if (!shape || shape.kind === 'point') {
    return Number.isFinite(pointDefault) ? Math.max(0, pointDefault) : 0.75;
  }
  switch (shape.kind) {
    case 'polygon':
      return Number.isFinite(shape.radius) ? Math.max(0, shape.radius) : 0;
    case 'cone':
      return Number.isFinite(shape.range) ? Math.max(0, shape.range) : 0;
    case 'wall':
      return Number.isFinite(shape.width) ? Math.max(0, shape.width * 0.5) : 0;
    case 'ring':
      return Number.isFinite(shape.outerRadius) ? Math.max(0, shape.outerRadius) : 0;
  }
}

/** Deterministically encode a polymorphic `SandboxLocus` into an opaque `Uint8Array`. */
export function encodeLocus(loc: SandboxLocus): Uint8Array {
  if (loc.kind === 'spatial') {
    let flags = 0;
    let totalLen = SPATIAL_FIXED_BYTES;

    const hasShape = loc.shape !== undefined;
    if (hasShape) {
      flags |= SPATIAL_FLAG_SHAPE;
      totalLen += shapeByteLength(loc.shape!);
    }
    const hasPairPos = loc.pairPos !== undefined;
    if (hasPairPos) {
      flags |= SPATIAL_FLAG_PAIR_POS;
      totalLen += 24;
    }

    const entityLen =
      loc.entityId !== undefined ? ((flags |= SPATIAL_FLAG_ENTITY), utf8ByteLength(loc.entityId)) : -1;
    const sourceLen =
      loc.sourceId !== undefined ? ((flags |= SPATIAL_FLAG_SOURCE), utf8ByteLength(loc.sourceId)) : -1;
    const pairEntityLen =
      loc.pairEntityId !== undefined
        ? ((flags |= SPATIAL_FLAG_PAIR_ENTITY), utf8ByteLength(loc.pairEntityId))
        : -1;
    const tagLen = loc.tag !== undefined ? ((flags |= SPATIAL_FLAG_TAG), utf8ByteLength(loc.tag)) : -1;

    if (entityLen >= 0) totalLen += 4 + entityLen;
    if (sourceLen >= 0) totalLen += 4 + sourceLen;
    if (pairEntityLen >= 0) totalLen += 4 + pairEntityLen;
    if (tagLen >= 0) totalLen += 4 + tagLen;

    const out = new Uint8Array(totalLen);
    const view = new DataView(out.buffer);
    out[0] = TAG_SPATIAL;
    out[1] = flags;
    view.setFloat64(2, canonicalFloat(loc.pos[0]), true);
    view.setFloat64(10, canonicalFloat(loc.pos[1]), true);
    view.setFloat64(18, canonicalFloat(loc.pos[2]), true);
    view.setFloat64(26, canonicalFloat(loc.forward[0]), true);
    view.setFloat64(34, canonicalFloat(loc.forward[1]), true);
    view.setFloat64(42, canonicalFloat(loc.forward[2]), true);
    view.setFloat64(50, canonicalFloat(loc.normal[0]), true);
    view.setFloat64(58, canonicalFloat(loc.normal[1]), true);
    view.setFloat64(66, canonicalFloat(loc.normal[2]), true);

    let offset = SPATIAL_FIXED_BYTES;
    if (hasShape) offset = writeShape(out, view, offset, loc.shape!);
    if (hasPairPos) {
      view.setFloat64(offset, canonicalFloat(loc.pairPos![0]), true);
      view.setFloat64(offset + 8, canonicalFloat(loc.pairPos![1]), true);
      view.setFloat64(offset + 16, canonicalFloat(loc.pairPos![2]), true);
      offset += 24;
    }
    if (loc.entityId !== undefined) offset = writeU32Str(out, view, offset, loc.entityId, entityLen);
    if (loc.sourceId !== undefined) offset = writeU32Str(out, view, offset, loc.sourceId, sourceLen);
    if (loc.pairEntityId !== undefined) {
      offset = writeU32Str(out, view, offset, loc.pairEntityId, pairEntityLen);
    }
    if (loc.tag !== undefined) offset = writeU32Str(out, view, offset, loc.tag, tagLen);
    return out;
  }

  if (loc.kind === 'social') {
    let flags = 0;
    const scopeTag = SOCIAL_SCOPE_TO_TAG[loc.scope ?? 'actor'] ?? 0x00;
    const actorLen = utf8ByteLength(loc.actorId);
    const targetLen =
      loc.targetActorId !== undefined
        ? ((flags |= SOCIAL_FLAG_TARGET), utf8ByteLength(loc.targetActorId))
        : -1;
    const factionLen =
      loc.factionId !== undefined ? ((flags |= SOCIAL_FLAG_FACTION), utf8ByteLength(loc.factionId)) : -1;
    const hasDepth = loc.depth !== undefined;
    if (hasDepth) flags |= SOCIAL_FLAG_DEPTH;
    const fromLen =
      loc.fromActor !== undefined ? ((flags |= SOCIAL_FLAG_FROM), utf8ByteLength(loc.fromActor)) : -1;
    const topicLen =
      loc.topic !== undefined ? ((flags |= SOCIAL_FLAG_TOPIC), utf8ByteLength(loc.topic)) : -1;

    let totalLen = 3 + 4 + actorLen;
    if (targetLen >= 0) totalLen += 4 + targetLen;
    if (factionLen >= 0) totalLen += 4 + factionLen;
    if (hasDepth) totalLen += 4;
    if (fromLen >= 0) totalLen += 4 + fromLen;
    if (topicLen >= 0) totalLen += 4 + topicLen;

    const out = new Uint8Array(totalLen);
    const view = new DataView(out.buffer);
    out[0] = TAG_SOCIAL;
    out[1] = flags;
    out[2] = scopeTag;
    let offset = writeU32Str(out, view, 3, loc.actorId, actorLen);
    if (loc.targetActorId !== undefined) offset = writeU32Str(out, view, offset, loc.targetActorId, targetLen);
    if (loc.factionId !== undefined) offset = writeU32Str(out, view, offset, loc.factionId, factionLen);
    if (hasDepth) {
      const safeDepth = Number.isFinite(loc.depth!) ? Math.max(0, Math.floor(loc.depth!)) >>> 0 : 0;
      view.setUint32(offset, safeDepth, true);
      offset += 4;
    }
    if (loc.fromActor !== undefined) offset = writeU32Str(out, view, offset, loc.fromActor, fromLen);
    if (loc.topic !== undefined) offset = writeU32Str(out, view, offset, loc.topic, topicLen);
    return out;
  }

  let flags = 0;
  const scopeTag = OCCULT_SCOPE_TO_TAG[loc.scope ?? 'entity'] ?? 0x00;
  const entityLen = utf8ByteLength(loc.entityId);
  const targetLen =
    loc.targetEntityId !== undefined
      ? ((flags |= OCCULT_FLAG_TARGET), utf8ByteLength(loc.targetEntityId))
      : -1;
  const groupLen =
    loc.groupId !== undefined ? ((flags |= OCCULT_FLAG_GROUP), utf8ByteLength(loc.groupId)) : -1;
  const fromLen =
    loc.fromEntity !== undefined ? ((flags |= OCCULT_FLAG_FROM), utf8ByteLength(loc.fromEntity)) : -1;
  const riteLen = loc.rite !== undefined ? ((flags |= OCCULT_FLAG_RITE), utf8ByteLength(loc.rite)) : -1;

  let totalLen = 3 + 4 + entityLen;
  if (targetLen >= 0) totalLen += 4 + targetLen;
  if (groupLen >= 0) totalLen += 4 + groupLen;
  if (fromLen >= 0) totalLen += 4 + fromLen;
  if (riteLen >= 0) totalLen += 4 + riteLen;

  const out = new Uint8Array(totalLen);
  const view = new DataView(out.buffer);
  out[0] = TAG_OCCULT;
  out[1] = flags;
  out[2] = scopeTag;
  let offset = writeU32Str(out, view, 3, loc.entityId, entityLen);
  if (loc.targetEntityId !== undefined) offset = writeU32Str(out, view, offset, loc.targetEntityId, targetLen);
  if (loc.groupId !== undefined) offset = writeU32Str(out, view, offset, loc.groupId, groupLen);
  if (loc.fromEntity !== undefined) offset = writeU32Str(out, view, offset, loc.fromEntity, fromLen);
  if (loc.rite !== undefined) offset = writeU32Str(out, view, offset, loc.rite, riteLen);
  return out;
}

/**
 * Strictly decode an opaque `Uint8Array` back into a `SandboxLocus`.
 * Returns `null` on empty/truncated buffers, unknown tags/flags, trailing garbage bytes,
 * invalid UTF-8, negative shape extents, or non-finite coordinates.
 */
export function decodeLocus(bytes: Uint8Array): SandboxLocus | null {
  if (bytes.byteLength < 2) return null;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const kindTag = bytes[0]!;
  const flags = bytes[1]!;

  if (kindTag === TAG_SPATIAL) {
    if ((flags & ~SPATIAL_FLAGS_MASK) !== 0 || bytes.byteLength < SPATIAL_FIXED_BYTES) return null;
    const px = view.getFloat64(2, true);
    const py = view.getFloat64(10, true);
    const pz = view.getFloat64(18, true);
    const fx = view.getFloat64(26, true);
    const fy = view.getFloat64(34, true);
    const fz = view.getFloat64(42, true);
    const nx = view.getFloat64(50, true);
    const ny = view.getFloat64(58, true);
    const nz = view.getFloat64(66, true);
    if (
      !Number.isFinite(px) ||
      !Number.isFinite(py) ||
      !Number.isFinite(pz) ||
      !Number.isFinite(fx) ||
      !Number.isFinite(fy) ||
      !Number.isFinite(fz) ||
      !Number.isFinite(nx) ||
      !Number.isFinite(ny) ||
      !Number.isFinite(nz)
    ) {
      return null;
    }

    let offset = SPATIAL_FIXED_BYTES;
    let shape: SpatialShape | undefined;
    let pairPos: Vec3 | undefined;
    let entityId: string | undefined;
    let sourceId: string | undefined;
    let pairEntityId: string | undefined;
    let tag: string | undefined;

    if ((flags & SPATIAL_FLAG_SHAPE) !== 0) {
      const r = readShape(bytes, view, offset);
      if (!r) return null;
      shape = r.shape;
      offset = r.next;
    }
    if ((flags & SPATIAL_FLAG_PAIR_POS) !== 0) {
      if (offset + 24 > bytes.byteLength) return null;
      const qx = view.getFloat64(offset, true);
      const qy = view.getFloat64(offset + 8, true);
      const qz = view.getFloat64(offset + 16, true);
      if (!Number.isFinite(qx) || !Number.isFinite(qy) || !Number.isFinite(qz)) return null;
      pairPos = [canonicalFloat(qx), canonicalFloat(qy), canonicalFloat(qz)];
      offset += 24;
    }
    if ((flags & SPATIAL_FLAG_ENTITY) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      entityId = r.value;
      offset = r.next;
    }
    if ((flags & SPATIAL_FLAG_SOURCE) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      sourceId = r.value;
      offset = r.next;
    }
    if ((flags & SPATIAL_FLAG_PAIR_ENTITY) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      pairEntityId = r.value;
      offset = r.next;
    }
    if ((flags & SPATIAL_FLAG_TAG) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      tag = r.value;
      offset = r.next;
    }
    if (offset !== bytes.byteLength) return null;

    return {
      kind: 'spatial',
      pos: [canonicalFloat(px), canonicalFloat(py), canonicalFloat(pz)],
      forward: [canonicalFloat(fx), canonicalFloat(fy), canonicalFloat(fz)],
      normal: [canonicalFloat(nx), canonicalFloat(ny), canonicalFloat(nz)],
      ...(shape !== undefined ? { shape } : {}),
      ...(entityId !== undefined ? { entityId } : {}),
      ...(sourceId !== undefined ? { sourceId } : {}),
      ...(pairPos !== undefined ? { pairPos } : {}),
      ...(pairEntityId !== undefined ? { pairEntityId } : {}),
      ...(tag !== undefined ? { tag } : {}),
    };
  }

  if (kindTag === TAG_SOCIAL) {
    if ((flags & ~SOCIAL_FLAGS_MASK) !== 0 || bytes.byteLength < 3) return null;
    const scope = SOCIAL_SCOPES[bytes[2]!];
    if (scope === undefined) return null;

    const actorRes = readU32Str(bytes, view, 3);
    if (!actorRes) return null;
    let offset = actorRes.next;
    let targetActorId: string | undefined;
    let factionId: string | undefined;
    let depth: number | undefined;
    let fromActor: string | undefined;
    let topic: string | undefined;

    if ((flags & SOCIAL_FLAG_TARGET) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      targetActorId = r.value;
      offset = r.next;
    }
    if ((flags & SOCIAL_FLAG_FACTION) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      factionId = r.value;
      offset = r.next;
    }
    if ((flags & SOCIAL_FLAG_DEPTH) !== 0) {
      if (offset + 4 > bytes.byteLength) return null;
      depth = view.getUint32(offset, true);
      offset += 4;
    }
    if ((flags & SOCIAL_FLAG_FROM) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      fromActor = r.value;
      offset = r.next;
    }
    if ((flags & SOCIAL_FLAG_TOPIC) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      topic = r.value;
      offset = r.next;
    }
    if (offset !== bytes.byteLength) return null;

    return {
      kind: 'social',
      scope,
      actorId: actorRes.value,
      ...(targetActorId !== undefined ? { targetActorId } : {}),
      ...(factionId !== undefined ? { factionId } : {}),
      ...(depth !== undefined ? { depth } : {}),
      ...(fromActor !== undefined ? { fromActor } : {}),
      ...(topic !== undefined ? { topic } : {}),
    };
  }

  if (kindTag === TAG_OCCULT) {
    if ((flags & ~OCCULT_FLAGS_MASK) !== 0 || bytes.byteLength < 3) return null;
    const scope = OCCULT_SCOPES[bytes[2]!];
    if (scope === undefined) return null;

    const entityRes = readU32Str(bytes, view, 3);
    if (!entityRes) return null;
    let offset = entityRes.next;
    let targetEntityId: string | undefined;
    let groupId: string | undefined;
    let fromEntity: string | undefined;
    let rite: string | undefined;

    if ((flags & OCCULT_FLAG_TARGET) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      targetEntityId = r.value;
      offset = r.next;
    }
    if ((flags & OCCULT_FLAG_GROUP) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      groupId = r.value;
      offset = r.next;
    }
    if ((flags & OCCULT_FLAG_FROM) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      fromEntity = r.value;
      offset = r.next;
    }
    if ((flags & OCCULT_FLAG_RITE) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      rite = r.value;
      offset = r.next;
    }
    if (offset !== bytes.byteLength) return null;

    return {
      kind: 'occult',
      scope,
      entityId: entityRes.value,
      ...(targetEntityId !== undefined ? { targetEntityId } : {}),
      ...(groupId !== undefined ? { groupId } : {}),
      ...(fromEntity !== undefined ? { fromEntity } : {}),
      ...(rite !== undefined ? { rite } : {}),
    };
  }

  return null;
}

function pickDominantString(weights: Map<string, number>): string | undefined {
  let bestKey: string | undefined;
  let bestWeight = -1;
  for (const [key, weight] of weights) {
    if (weight > bestWeight) {
      bestWeight = weight;
      bestKey = key;
    }
  }
  return bestKey;
}

function cloneSandboxLocus(loc: SandboxLocus): SandboxLocus {
  if (loc.kind === 'spatial') {
    return {
      kind: 'spatial',
      pos: canonicalVec3(loc.pos),
      forward: canonicalVec3(norm(loc.forward)),
      normal: canonicalVec3(norm(loc.normal, [0, 0, 1])),
      ...(loc.shape !== undefined ? { shape: cloneShape(loc.shape) } : {}),
      ...(loc.entityId !== undefined ? { entityId: loc.entityId } : {}),
      ...(loc.sourceId !== undefined ? { sourceId: loc.sourceId } : {}),
      ...(loc.pairPos !== undefined ? { pairPos: canonicalVec3(loc.pairPos) } : {}),
      ...(loc.pairEntityId !== undefined ? { pairEntityId: loc.pairEntityId } : {}),
      ...(loc.tag !== undefined ? { tag: loc.tag } : {}),
    };
  }
  return { ...loc };
}

/**
 * 0-homogeneous weighted merge of spatial loci:
 * - Rescales all positive weights by `maxWeight` before summing to eliminate overflow/underflow
 *   and ensure scaling all weights by any `c > 0` yields the same merged locus.
 * - Computes weighted average `pos` and weighted normalised `forward` / `normal` with canonical
 *   floats (`-0 -> +0`).
 * - Preserves dominant-weight `shape`, `pairPos`, `pairEntityId`, `entityId`, `sourceId`, and `tag`.
 */
export function mergeSpatialLociWeighted(
  entries: ReadonlyArray<{ locus: SpatialLocusData; weight: number }>,
): SpatialLocusData {
  if (entries.length === 0) {
    throw new RangeError('mergeSpatialLociWeighted: entries must be non-empty');
  }

  let maxWeight = 0;
  for (const { weight } of entries) {
    if (Number.isFinite(weight) && weight > maxWeight) {
      maxWeight = weight;
    }
  }

  if (!(maxWeight > 0)) {
    const fallback = entries[0]!.locus;
    return cloneSandboxLocus(fallback) as SpatialLocusData;
  }

  let totalScaled = 0;
  let posSum: Vec3 = ZERO;
  let fwdSum: Vec3 = ZERO;
  let nrmSum: Vec3 = ZERO;
  let dominant = entries[0]!.locus;
  let dominantWeight = -1;
  const entityWeights = new Map<string, number>();
  const sourceWeights = new Map<string, number>();
  const tagWeights = new Map<string, number>();

  for (const { locus, weight } of entries) {
    if (!Number.isFinite(weight) || !(weight > 0)) continue;
    const w = weight / maxWeight;
    totalScaled += w;
    posSum = addScaled(posSum, locus.pos, w);
    fwdSum = addScaled(fwdSum, norm(locus.forward), w);
    nrmSum = addScaled(nrmSum, norm(locus.normal, [0, 0, 1]), w);
    if (w > dominantWeight) {
      dominantWeight = w;
      dominant = locus;
    }
    if (locus.entityId !== undefined) {
      entityWeights.set(locus.entityId, (entityWeights.get(locus.entityId) ?? 0) + w);
    }
    if (locus.sourceId !== undefined) {
      sourceWeights.set(locus.sourceId, (sourceWeights.get(locus.sourceId) ?? 0) + w);
    }
    if (locus.tag !== undefined) {
      tagWeights.set(locus.tag, (tagWeights.get(locus.tag) ?? 0) + w);
    }
  }

  const entityId = pickDominantString(entityWeights);
  const sourceId = pickDominantString(sourceWeights);
  const tag = pickDominantString(tagWeights);

  return {
    kind: 'spatial',
    pos: canonicalVec3(scale(posSum, 1 / totalScaled)),
    forward: canonicalVec3(norm(fwdSum, norm(dominant.forward))),
    normal: canonicalVec3(norm(nrmSum, norm(dominant.normal, [0, 0, 1]))),
    ...(dominant.shape !== undefined ? { shape: cloneShape(dominant.shape) } : {}),
    ...(entityId !== undefined ? { entityId } : {}),
    ...(sourceId !== undefined ? { sourceId } : {}),
    ...(dominant.pairPos !== undefined ? { pairPos: canonicalVec3(dominant.pairPos) } : {}),
    ...(dominant.pairEntityId !== undefined ? { pairEntityId: dominant.pairEntityId } : {}),
    ...(tag !== undefined ? { tag } : {}),
  };
}

/**
 * 0-homogeneous polymorphic weighted locus merger for OGMR adapters:
 * - Spatial entries merge via `mergeSpatialLociWeighted`.
 * - Non-spatial (`social`/`occult`) or mixed entries select the highest positive-weight entry
 *   deterministically (rescaled by `maxWeight` for 0-homogeneity).
 */
export function mergeLoci(
  entries: ReadonlyArray<{ locus: SandboxLocus; weight: number }>,
): SandboxLocus | null {
  if (entries.length === 0) return null;
  let allSpatial = true;
  for (const e of entries) {
    if (e.locus.kind !== 'spatial') {
      allSpatial = false;
      break;
    }
  }
  if (allSpatial) {
    return mergeSpatialLociWeighted(
      entries as ReadonlyArray<{ locus: SpatialLocusData; weight: number }>,
    );
  }

  let maxWeight = 0;
  for (const e of entries) {
    if (Number.isFinite(e.weight) && e.weight > maxWeight) {
      maxWeight = e.weight;
    }
  }
  if (!(maxWeight > 0)) {
    return cloneSandboxLocus(entries[0]!.locus);
  }

  let best = entries[0]!.locus;
  let bestScaled = -1;
  for (const e of entries) {
    if (!Number.isFinite(e.weight) || !(e.weight > 0)) continue;
    const w = e.weight / maxWeight;
    if (w > bestScaled) {
      bestScaled = w;
      best = e.locus;
    }
  }
  return cloneSandboxLocus(best);
}

/** Convenience wrapper decoding `Uint8Array` merge entries, merging, and re-encoding. */
export function mergeEncodedLoci(
  entries: ReadonlyArray<{ locus: Uint8Array; weight: number }>,
): Uint8Array | null {
  const decoded: Array<{ locus: SandboxLocus; weight: number }> = [];
  for (const entry of entries) {
    const loc = decodeLocus(entry.locus);
    if (loc !== null) decoded.push({ locus: loc, weight: entry.weight });
  }
  const merged = mergeLoci(decoded);
  return merged ? encodeLocus(merged) : null;
}
