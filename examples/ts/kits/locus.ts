/**
 * Polymorphic Binary Locus Codec for OGMR v1.0.0 opaque `Uint8Array` loci (`kits/locus.ts`).
 *
 * Encodes spatial (2D/3D) and native 0D graph (`social`, `occult`) loci into compact,
 * deterministic binary payloads with zero external/DOM dependencies:
 *   - Spatial (`0x01`): 2-byte header + 9 little-endian IEEE-754 float64 coordinates
 *     (`pos`, `forward`, `normal`) + optional length-prefixed UTF-8 tags (`entityId`, `sourceId`, `tag`).
 *   - Social (`0x02`): 2-byte header + length-prefixed UTF-8 strings (`actorId`, `fromActor?`, `topic?`)
 *     with ZERO spatial coordinates.
 *   - Occult (`0x03`): 2-byte header + length-prefixed UTF-8 strings (`entityId`, `fromEntity?`, `rite?`)
 *     with ZERO spatial coordinates.
 */
import { addScaled, norm, scale, ZERO, type Vec3 } from './vec.ts';

export interface SpatialLocusData {
  kind: 'spatial';
  pos: Vec3;
  forward: Vec3;
  normal: Vec3;
  entityId?: string;
  sourceId?: string;
  tag?: string;
}

export interface SocialLocusData {
  kind: 'social';
  actorId: string;
  fromActor?: string;
  topic?: string;
}

export interface OccultLocusData {
  kind: 'occult';
  entityId: string;
  fromEntity?: string;
  rite?: string;
}

export type SandboxLocus = SpatialLocusData | SocialLocusData | OccultLocusData;

const TAG_SPATIAL = 0x01;
const TAG_SOCIAL = 0x02;
const TAG_OCCULT = 0x03;

const SPATIAL_FLAG_ENTITY = 0x01;
const SPATIAL_FLAG_SOURCE = 0x02;
const SPATIAL_FLAG_TAG = 0x04;
const SPATIAL_FLAGS_MASK = SPATIAL_FLAG_ENTITY | SPATIAL_FLAG_SOURCE | SPATIAL_FLAG_TAG;
const SPATIAL_FIXED_BYTES = 2 + 9 * 8; // 74 bytes

const SOCIAL_FLAG_FROM = 0x01;
const SOCIAL_FLAG_TOPIC = 0x02;
const SOCIAL_FLAGS_MASK = SOCIAL_FLAG_FROM | SOCIAL_FLAG_TOPIC;

const OCCULT_FLAG_FROM = 0x01;
const OCCULT_FLAG_RITE = 0x02;
const OCCULT_FLAGS_MASK = OCCULT_FLAG_FROM | OCCULT_FLAG_RITE;

const canonicalFloat = (x: number): number => (x === 0 ? 0 : x);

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
        // Lone high surrogate -> U+FFFD
        out[pos++] = 0xef;
        out[pos++] = 0xbf;
        out[pos++] = 0xbd;
      }
    } else if (c >= 0xd800 && c <= 0xdfff) {
      // Lone surrogate -> U+FFFD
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
      if (b0 === 0xe0 && b1 < 0xa0) return null; // overlong
      if (b0 === 0xed && b1 >= 0xa0) return null; // UTF-16 surrogate
      out += String.fromCharCode(((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f));
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      if (i + 2 >= end) return null;
      const b1 = bytes[i++]!;
      const b2 = bytes[i++]!;
      const b3 = bytes[i++]!;
      if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80 || (b3 & 0xc0) !== 0x80) return null;
      if (b0 === 0xf0 && b1 < 0x90) return null; // overlong
      if (b0 === 0xf4 && b1 >= 0x90) return null; // > U+10FFFF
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
  const end = start + len;
  if (end > bytes.byteLength) return null;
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

/** Deterministically encode a polymorphic `SandboxLocus` into an opaque `Uint8Array`. */
export function encodeLocus(loc: SandboxLocus): Uint8Array {
  if (loc.kind === 'spatial') {
    let flags = 0;
    let totalLen = SPATIAL_FIXED_BYTES;
    const entityLen = loc.entityId !== undefined ? ((flags |= SPATIAL_FLAG_ENTITY), utf8ByteLength(loc.entityId)) : -1;
    const sourceLen = loc.sourceId !== undefined ? ((flags |= SPATIAL_FLAG_SOURCE), utf8ByteLength(loc.sourceId)) : -1;
    const tagLen = loc.tag !== undefined ? ((flags |= SPATIAL_FLAG_TAG), utf8ByteLength(loc.tag)) : -1;
    if (entityLen >= 0) totalLen += 4 + entityLen;
    if (sourceLen >= 0) totalLen += 4 + sourceLen;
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
    if (loc.entityId !== undefined) offset = writeU32Str(out, view, offset, loc.entityId, entityLen);
    if (loc.sourceId !== undefined) offset = writeU32Str(out, view, offset, loc.sourceId, sourceLen);
    if (loc.tag !== undefined) offset = writeU32Str(out, view, offset, loc.tag, tagLen);
    return out;
  }

  if (loc.kind === 'social') {
    let flags = 0;
    const actorLen = utf8ByteLength(loc.actorId);
    const fromLen = loc.fromActor !== undefined ? ((flags |= SOCIAL_FLAG_FROM), utf8ByteLength(loc.fromActor)) : -1;
    const topicLen = loc.topic !== undefined ? ((flags |= SOCIAL_FLAG_TOPIC), utf8ByteLength(loc.topic)) : -1;

    let totalLen = 2 + 4 + actorLen;
    if (fromLen >= 0) totalLen += 4 + fromLen;
    if (topicLen >= 0) totalLen += 4 + topicLen;

    const out = new Uint8Array(totalLen);
    const view = new DataView(out.buffer);
    out[0] = TAG_SOCIAL;
    out[1] = flags;
    let offset = writeU32Str(out, view, 2, loc.actorId, actorLen);
    if (loc.fromActor !== undefined) offset = writeU32Str(out, view, offset, loc.fromActor, fromLen);
    if (loc.topic !== undefined) offset = writeU32Str(out, view, offset, loc.topic, topicLen);
    return out;
  }

  let flags = 0;
  const entityLen = utf8ByteLength(loc.entityId);
  const fromLen = loc.fromEntity !== undefined ? ((flags |= OCCULT_FLAG_FROM), utf8ByteLength(loc.fromEntity)) : -1;
  const riteLen = loc.rite !== undefined ? ((flags |= OCCULT_FLAG_RITE), utf8ByteLength(loc.rite)) : -1;

  let totalLen = 2 + 4 + entityLen;
  if (fromLen >= 0) totalLen += 4 + fromLen;
  if (riteLen >= 0) totalLen += 4 + riteLen;

  const out = new Uint8Array(totalLen);
  const view = new DataView(out.buffer);
  out[0] = TAG_OCCULT;
  out[1] = flags;
  let offset = writeU32Str(out, view, 2, loc.entityId, entityLen);
  if (loc.fromEntity !== undefined) offset = writeU32Str(out, view, offset, loc.fromEntity, fromLen);
  if (loc.rite !== undefined) offset = writeU32Str(out, view, offset, loc.rite, riteLen);
  return out;
}

/** Decode an opaque `Uint8Array` back into a `SandboxLocus`, returning `null` if empty or malformed. */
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
      !Number.isFinite(px) || !Number.isFinite(py) || !Number.isFinite(pz) ||
      !Number.isFinite(fx) || !Number.isFinite(fy) || !Number.isFinite(fz) ||
      !Number.isFinite(nx) || !Number.isFinite(ny) || !Number.isFinite(nz)
    ) {
      return null;
    }

    let offset = SPATIAL_FIXED_BYTES;
    let entityId: string | undefined;
    let sourceId: string | undefined;
    let tag: string | undefined;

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
    if ((flags & SPATIAL_FLAG_TAG) !== 0) {
      const r = readU32Str(bytes, view, offset);
      if (!r) return null;
      tag = r.value;
      offset = r.next;
    }
    if (offset !== bytes.byteLength) return null;

    return {
      kind: 'spatial',
      pos: [px, py, pz],
      forward: [fx, fy, fz],
      normal: [nx, ny, nz],
      ...(entityId !== undefined ? { entityId } : {}),
      ...(sourceId !== undefined ? { sourceId } : {}),
      ...(tag !== undefined ? { tag } : {}),
    };
  }

  if (kindTag === TAG_SOCIAL) {
    if ((flags & ~SOCIAL_FLAGS_MASK) !== 0) return null;
    const actorRes = readU32Str(bytes, view, 2);
    if (!actorRes) return null;
    let offset = actorRes.next;
    let fromActor: string | undefined;
    let topic: string | undefined;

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
      actorId: actorRes.value,
      ...(fromActor !== undefined ? { fromActor } : {}),
      ...(topic !== undefined ? { topic } : {}),
    };
  }

  if (kindTag === TAG_OCCULT) {
    if ((flags & ~OCCULT_FLAGS_MASK) !== 0) return null;
    const entityRes = readU32Str(bytes, view, 2);
    if (!entityRes) return null;
    let offset = entityRes.next;
    let fromEntity: string | undefined;
    let rite: string | undefined;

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
      entityId: entityRes.value,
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

/**
 * Weighted merge of spatial loci: computes the weighted centroid of `pos`, weighted normalised
 * `forward` and `normal`, and preserves dominant `entityId`, `sourceId`, and `tag`.
 */
export function mergeSpatialLociWeighted(
  entries: ReadonlyArray<{ locus: SpatialLocusData; weight: number }>,
): SpatialLocusData {
  if (entries.length === 0) {
    throw new RangeError('mergeSpatialLociWeighted: entries must be non-empty');
  }

  let totalWeight = 0;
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
    totalWeight += weight;
    posSum = addScaled(posSum, locus.pos, weight);
    fwdSum = addScaled(fwdSum, norm(locus.forward), weight);
    nrmSum = addScaled(nrmSum, norm(locus.normal, [0, 0, 1]), weight);
    if (weight > dominantWeight) {
      dominantWeight = weight;
      dominant = locus;
    }
    if (locus.entityId !== undefined) {
      entityWeights.set(locus.entityId, (entityWeights.get(locus.entityId) ?? 0) + weight);
    }
    if (locus.sourceId !== undefined) {
      sourceWeights.set(locus.sourceId, (sourceWeights.get(locus.sourceId) ?? 0) + weight);
    }
    if (locus.tag !== undefined) {
      tagWeights.set(locus.tag, (tagWeights.get(locus.tag) ?? 0) + weight);
    }
  }

  if (!(totalWeight > 0)) {
    const fallback = entries.at(-1)!.locus;
    return {
      kind: 'spatial',
      pos: [fallback.pos[0], fallback.pos[1], fallback.pos[2]],
      forward: norm(fallback.forward),
      normal: norm(fallback.normal, [0, 0, 1]),
      ...(fallback.entityId !== undefined ? { entityId: fallback.entityId } : {}),
      ...(fallback.sourceId !== undefined ? { sourceId: fallback.sourceId } : {}),
      ...(fallback.tag !== undefined ? { tag: fallback.tag } : {}),
    };
  }

  const entityId = pickDominantString(entityWeights);
  const sourceId = pickDominantString(sourceWeights);
  const tag = pickDominantString(tagWeights);

  return {
    kind: 'spatial',
    pos: scale(posSum, 1 / totalWeight),
    forward: norm(fwdSum, norm(dominant.forward)),
    normal: norm(nrmSum, norm(dominant.normal, [0, 0, 1])),
    ...(entityId !== undefined ? { entityId } : {}),
    ...(sourceId !== undefined ? { sourceId } : {}),
    ...(tag !== undefined ? { tag } : {}),
  };
}

/**
 * Polymorphic weighted locus merger for OGMR v1.0.0 adapters:
 * - Spatial entries merge via `mergeSpatialLociWeighted`.
 * - Non-spatial (`social`/`occult`) or mixed entries select the highest-weight entry deterministically.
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
  let best = entries[0]!.locus;
  let bestWeight = -1;
  for (const e of entries) {
    if (Number.isFinite(e.weight) && e.weight > bestWeight) {
      bestWeight = e.weight;
      best = e.locus;
    }
  }
  return best;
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
