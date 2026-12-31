/**
 * OGMR v1.0.0 Interactive Sandbox & Blueprint Studio HTTP/SSE Server (`examples/ts/viz/server.ts`).
 *
 *   node examples/ts/viz/server.ts   -> http://127.0.0.1:5178
 *   Overview Matrix      -> http://127.0.0.1:5178/overview
 *
 * Endpoints:
 * - GET    /api/catalogue              -> multi-lexicon presets metadata, 8 worlds, wand cards, counts
 * - GET    /api/lexicons               -> all 5 layered OGMR v1.0.0 lexicons, worldLexicon map & APSP routes
 * - GET    /api/graph/preset           -> canonical `ogmr-graph/1.0.0` preset or compiled `?cards=...`
 * - GET    /api/magic/preset           -> alias for `/api/graph/preset`
 * - POST   /api/graph/inspect          -> native OGMR runtime validation, AUTO IN entries, APSP routes, compatibility & world support
 * - POST   /api/magic/inspect          -> alias for `/api/graph/inspect`
 * - POST   /api/session                -> create stateful 30 Hz live world session
 * - GET    /api/session/:id            -> snapshot current live session frame
 * - GET    /api/session/:id/stream     -> SSE 30 Hz live frame & Blueprint pulse stream
 * - POST   /api/session/:id/cast       -> compile & cast `ogmr-graph/1.0.0` into live session
 * - POST   /api/session/:id/control    -> pause, step, speed, reset, switch-world, world-action, move-input, move, aim, aim-preset, select-actor, spawn, cancel-all
 * - DELETE /api/session/:id            -> dispose session immediately
 * - GET    /api/trace & /api/summary   -> deterministic trace & overview matrix payload
 */
import { readFile } from 'node:fs/promises';
import { createServer, type IncomingMessage, type Server } from 'node:http';
import type { AddressInfo } from 'node:net';
import { extname, isAbsolute, relative, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Context, VERSION } from '@ogmr/node';
import { buildLexiconRegistry } from '../presets/lexicon.ts';
import { createOccultAdapter } from '../worlds/occult/adapter.ts';
import { createSocialAdapter } from '../worlds/social/adapter.ts';
import { createSpatialAdapter } from '../worlds/spatial-adapter.ts';
import {
  CARD_GROUPS,
  CARD_NAMES,
  CATALOGUE_METADATA,
  PRESET_COUNTS,
  resolveCatalogueEntry,
  WORLD_META,
  WORLD_NAMES,
  worldMeta,
  type CatalogueEntry,
  type CustomWandCatalogueEntry,
} from './catalogue.ts';
import {
  inspectGraphForWorld,
  serializeLexiconRegistry,
  type GraphValidatorAdapter,
} from './lexicons-api.ts';
import { SessionManager, type SharedSceneAdapters } from './session.ts';
import { recordTrace, toTraceSummary, type TraceResult } from './trace.ts';

const DEFAULT_HOST = '127.0.0.1';
const DEFAULT_PORT = 5178;
const PUBLIC_DIR = resolve(fileURLToPath(new URL('./public/', import.meta.url)));

function resolveStudioHost(rawHost = process.env.OGMR_STUDIO_HOST): string {
  const trimmed = rawHost?.trim();
  return trimmed && trimmed.length > 0 ? trimmed : DEFAULT_HOST;
}

function resolveStudioPort(
  rawPort =
    process.env.OGMR_STUDIO_PORT?.trim() ||
    process.env.PORT?.trim() ||
    undefined,
): number {
  if (rawPort === undefined || rawPort.trim() === '') {
    return DEFAULT_PORT;
  }
  const trimmed = rawPort.trim();
  if (!/^\d+$/.test(trimmed)) {
    throw new RangeError(
      `Invalid Studio port "${rawPort}": expected an integer between 1 and 65535`,
    );
  }
  const parsed = Number(trimmed);
  if (!Number.isInteger(parsed) || parsed < 1 || parsed > 65535) {
    throw new RangeError(
      `Invalid Studio port "${rawPort}": expected an integer between 1 and 65535`,
    );
  }
  return parsed;
}

function formatUrlHost(host: string): string {
  return host.includes(':') && !host.startsWith('[') ? `[${host}]` : host;
}

export type PublicAssetResolution =
  | { readonly ok: true; readonly filePath: string }
  | { readonly ok: false; readonly status: 400 | 403; readonly error: string };

/**
 * Safely maps a raw HTTP pathname into `PUBLIC_DIR`, rejecting malformed percent-encoding,
 * null bytes, absolute paths, and `..` / sibling-prefix traversal escapes.
 */
export function resolvePublicAssetPath(rawPathname: string): PublicAssetResolution {
  let decodedPath: string;
  try {
    decodedPath = decodeURIComponent(rawPathname);
  } catch {
    return { ok: false, status: 400, error: 'Malformed URL path encoding' };
  }
  if (decodedPath.includes('\0')) {
    return { ok: false, status: 400, error: 'Invalid null byte in path' };
  }
  const rel =
    decodedPath === '/'
      ? 'index.html'
      : decodedPath === '/overview'
        ? 'overview.html'
        : decodedPath.replace(/^[/\\]+/, '');
  const filePath = resolve(PUBLIC_DIR, rel);
  const relToPublic = relative(PUBLIC_DIR, filePath);
  if (
    relToPublic === '' ||
    relToPublic.startsWith('..') ||
    isAbsolute(relToPublic)
  ) {
    return { ok: false, status: 403, error: 'Forbidden' };
  }
  return { ok: true, filePath };
}

const MIME_TYPES: Readonly<Record<string, string>> = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
};

class HttpError extends Error {
  readonly status: number;

  constructor(status: number, message: string) {
    super(message);
    this.name = 'HttpError';
    this.status = status;
  }
}

async function readRawRequestText(req: IncomingMessage): Promise<string> {
  const chunks: Buffer[] = [];
  let total = 0;
  for await (const chunk of req) {
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
    total += buf.length;
    if (total > 2_000_000) {
      throw new HttpError(413, 'Request body too large');
    }
    chunks.push(buf);
  }
  return Buffer.concat(chunks).toString('utf8').trim();
}

function parseJsonObjectBody(raw: string): Record<string, unknown> {
  if (!raw) return {};
  try {
    const parsed: unknown = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
      throw new HttpError(400, 'JSON body must be an object');
    }
    return parsed as Record<string, unknown>;
  } catch (err) {
    if (err instanceof HttpError) throw err;
    throw new HttpError(400, 'Invalid JSON body');
  }
}

async function readJsonBody(req: IncomingMessage): Promise<Record<string, unknown>> {
  const raw = await readRawRequestText(req);
  return parseJsonObjectBody(raw);
}

/**
 * Extracts the verbatim raw JSON token slice for a top-level object property
 * from a JSON object body string so duplicate object keys and numeric overflow
 * (e.g. `1e400`) inside inline object payloads reach the native OGMR runtime untouched.
 */
function extractTopLevelRawJsonField(raw: string, fieldName: string): string | null {
  const len = raw.length;
  let i = 0;
  const skipWs = (): void => {
    while (i < len) {
      const c = raw.charCodeAt(i);
      if (c === 32 || c === 9 || c === 10 || c === 13) i++;
      else break;
    }
  };
  const skipString = (): boolean => {
    if (i >= len || raw.charCodeAt(i) !== 34) return false;
    i++;
    while (i < len) {
      const c = raw.charCodeAt(i);
      if (c === 92) {
        i += 2;
      } else if (c === 34) {
        i++;
        return true;
      } else {
        i++;
      }
    }
    return false;
  };

  skipWs();
  if (i >= len || raw.charCodeAt(i) !== 123) return null; // '{'
  i++;

  let found: string | null = null;
  while (i < len) {
    skipWs();
    if (i < len && raw.charCodeAt(i) === 125) return found; // '}'
    const keyStart = i;
    if (!skipString()) return null;
    const keyEnd = i;
    let decodedKey: string;
    try {
      decodedKey = JSON.parse(raw.slice(keyStart, keyEnd)) as string;
    } catch {
      return null;
    }
    skipWs();
    if (i >= len || raw.charCodeAt(i) !== 58) return null; // ':'
    i++;
    skipWs();
    const valStart = i;
    if (i >= len) return null;
    const ch = raw.charCodeAt(i);
    if (ch === 123 || ch === 91) {
      // '{' or '['
      let depth = 0;
      while (i < len) {
        const c = raw.charCodeAt(i);
        if (c === 34) {
          if (!skipString()) return null;
          continue;
        }
        if (c === 123 || c === 91) depth++;
        else if (c === 125 || c === 93) {
          depth--;
          i++;
          if (depth === 0) break;
          continue;
        }
        i++;
      }
      if (depth !== 0) return null;
    } else if (ch === 34) {
      if (!skipString()) return null;
    } else {
      while (i < len) {
        const c = raw.charCodeAt(i);
        if (c === 44 || c === 125 || c === 32 || c === 9 || c === 10 || c === 13) break;
        i++;
      }
    }
    const valEnd = i;
    if (decodedKey === fieldName) {
      found = raw.slice(valStart, valEnd);
    }
    skipWs();
    if (i < len && raw.charCodeAt(i) === 44) {
      i++;
      continue;
    }
    if (i < len && raw.charCodeAt(i) === 125) {
      return found;
    }
    return null;
  }
  return found;
}

/**
 * Extracts the verbatim raw graph payload from `"graph"` (or legacy alias `"magic"`),
 * preserving raw JSON strings and extracting exact inline JSON slices so duplicate keys,
 * raw subgraph key declaration order, and numeric overflow reach the native OGMR runtime verbatim.
 */
function extractRawGraphInput(rawBody: string, body: Record<string, unknown>): unknown {
  const hasGraphKey = Object.prototype.hasOwnProperty.call(body, 'graph');
  const fieldName = hasGraphKey ? 'graph' : 'magic';
  const rawProp = hasGraphKey ? body.graph : body.magic;
  if (typeof rawProp === 'string') {
    // Pass raw JSON text verbatim straight to the native OGMR runtime without re-parsing.
    return rawProp;
  }
  if (rawProp !== null && typeof rawProp === 'object') {
    return extractTopLevelRawJsonField(rawBody, fieldName) ?? rawProp;
  }
  return rawProp;
}

export interface StudioServerHandle {
  readonly server: Server;
  close(): Promise<void>;
}

export interface RunningStudioServer extends StudioServerHandle {
  readonly host: string;
  readonly port: number;
  readonly url: string;
}

interface TraceParams {
  world: string;
  preset?: string;
  budget: number;
  actions: string[];
  yaw?: number;
  actorId?: string;
}

export function createStudioServer(): StudioServerHandle {
  const ctx = new Context();
  const cleanupStack: Array<() => void> = [() => ctx.release()];

  let registry: ReturnType<typeof buildLexiconRegistry>;
  let spatialAdapter: ReturnType<typeof createSpatialAdapter>;
  let socialAdapter: ReturnType<typeof createSocialAdapter>;
  let occultAdapter: ReturnType<typeof createOccultAdapter>;
  let sessions: SessionManager;

  try {
    registry = buildLexiconRegistry(ctx);
    cleanupStack.push(() => registry.dispose());

    spatialAdapter = createSpatialAdapter(ctx, registry.alchemy);
    cleanupStack.push(() => spatialAdapter.release());

    socialAdapter = createSocialAdapter(ctx, registry.social);
    cleanupStack.push(() => socialAdapter.release());

    occultAdapter = createOccultAdapter(ctx, registry.occult);
    cleanupStack.push(() => occultAdapter.release());

    const sharedAdaptersInit: SharedSceneAdapters = {
      spatialAdapter,
      socialAdapter,
      occultAdapter,
    };
    sessions = new SessionManager(ctx, registry, sharedAdaptersInit);
    cleanupStack.push(() => sessions.disposeAll());
  } catch (err) {
    for (let i = cleanupStack.length - 1; i >= 0; i--) {
      try {
        cleanupStack[i]!();
      } catch {
        // Preserve primary startup error
      }
    }
    throw err;
  }

  const sharedAdapters: SharedSceneAdapters = {
    spatialAdapter,
    socialAdapter,
    occultAdapter,
  };

  const adapterForWorld = (world: string): GraphValidatorAdapter => {
    if (world === 'social') return socialAdapter;
    if (world === 'occult') return occultAdapter;
    return spatialAdapter;
  };

  const lexiconSchema = serializeLexiconRegistry(registry);
  const traceCache = new Map<string, TraceResult>();
  let resourcesReleased = false;

  const releaseResources = (): void => {
    if (resourcesReleased) return;
    resourcesReleased = true;
    let hasErr = false;
    let firstErr: unknown = undefined;
    const capture = (fn: () => void): void => {
      try {
        fn();
      } catch (err) {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      }
    };
    capture(() => sessions.disposeAll());
    capture(() => traceCache.clear());
    capture(() => spatialAdapter.release());
    capture(() => socialAdapter.release());
    capture(() => occultAdapter.release());
    capture(() => registry.dispose());
    capture(() => ctx.release());
    if (hasErr) {
      throw firstErr;
    }
  };

  const runCachedTrace = (
    entry: CatalogueEntry | CustomWandCatalogueEntry,
    p: TraceParams,
  ): TraceResult => {
    const cacheKey = JSON.stringify([
      entry.id,
      p.world,
      p.preset ?? '',
      p.budget,
      p.actions,
      p.yaw ?? 0,
      p.actorId ?? '',
    ]);
    const cached = traceCache.get(cacheKey);
    if (cached) return cached;

    const trace = recordTrace(ctx, registry, p.world, entry.graph(), {
      ...(p.preset ? { preset: p.preset } : {}),
      budget: p.budget,
      actions: p.actions,
      ...(p.yaw !== undefined ? { yaw: p.yaw } : {}),
      ...(p.actorId ? { actorId: p.actorId } : {}),
      ...sharedAdapters,
    });
    if (traceCache.size >= 400) traceCache.clear();
    traceCache.set(cacheKey, trace);
    return trace;
  };

  const server = createServer(async (req, res) => {
    const url = new URL(req.url ?? '/', 'http://localhost');
    const method = (req.method ?? 'GET').toUpperCase();

    const json = (statusCode: number, body: unknown): void => {
      res.writeHead(statusCode, {
        'content-type': 'application/json; charset=utf-8',
        'cache-control': 'no-store',
      });
      res.end(JSON.stringify(body));
    };

    try {
      // ---- 1. Catalogue & Lexicon Schema ----
      if (method === 'GET' && url.pathname === '/api/catalogue') {
        return json(200, {
          entries: CATALOGUE_METADATA,
          worlds: WORLD_NAMES,
          worldMeta: WORLD_META,
          cards: CARD_NAMES,
          cardGroups: CARD_GROUPS,
          counts: PRESET_COUNTS,
        });
      }

      if (method === 'GET' && url.pathname === '/api/lexicons') {
        return json(200, lexiconSchema);
      }

      // ---- 2. Preset Graph Fetch & Live Native Inspection ----
      if (
        method === 'GET' &&
        (url.pathname === '/api/graph/preset' || url.pathname === '/api/magic/preset')
      ) {
        const entry = resolveCatalogueEntry(url.searchParams);
        if (!entry) return json(404, { error: 'Unknown preset or cards' });
        const graph = entry.graph();
        const wandExtra =
          'dropped' in entry
            ? { dropped: entry.dropped, mana: entry.mana, summary: entry.summary }
            : {};
        return json(200, {
          id: entry.id,
          title: entry.title,
          what: entry.what,
          kind: entry.kind,
          domain: entry.domain,
          group: entry.group,
          lexicon: entry.lexicon,
          preset: entry.preset ?? null,
          cards: entry.cards ?? null,
          stats: entry.stats,
          graph,
          ...(url.pathname === '/api/magic/preset' ? { magic: graph } : {}),
          ...wandExtra,
        });
      }

      if (
        method === 'POST' &&
        (url.pathname === '/api/graph/inspect' || url.pathname === '/api/magic/inspect')
      ) {
        const rawBody = await readRawRequestText(req);
        const body = parseJsonObjectBody(rawBody);
        const world = typeof body.world === 'string' && body.world ? body.world : 'rpg';
        const graphInput = extractRawGraphInput(rawBody, body);
        return json(
          200,
          inspectGraphForWorld(registry, world, graphInput, {
            adapter: adapterForWorld(world),
          }),
        );
      }

      // ---- 3. Stateful Live Interactive Sessions & SSE ----
      if (method === 'POST' && url.pathname === '/api/session') {
        const body = await readJsonBody(req);
        const world = typeof body.world === 'string' && body.world ? body.world : 'rpg';
        const s = sessions.create(world);
        return json(200, { sessionId: s.id, frame: s.buildFrame() });
      }

      const sessMatch = /^\/api\/session\/([a-f0-9]+)(?:\/(stream|cast|control))?$/.exec(
        url.pathname,
      );
      if (sessMatch) {
        const sid = sessMatch[1]!;
        const sub = sessMatch[2];
        const s = sessions.get(sid);
        if (!s) return json(404, { error: 'Session not found' });

        if (method === 'GET' && !sub) {
          return json(200, { sessionId: s.id, frame: s.buildFrame() });
        }

        if (method === 'GET' && sub === 'stream') {
          res.writeHead(200, {
            'content-type': 'text/event-stream; charset=utf-8',
            'cache-control': 'no-cache, no-transform',
            connection: 'keep-alive',
          });
          res.write(': connected\n\n');
          s.addSubscriber(res);
          req.on('close', () => s.removeSubscriber(res));
          return;
        }

        if (method === 'POST' && sub === 'cast') {
          const rawBody = await readRawRequestText(req);
          const body = parseJsonObjectBody(rawBody);
          const graphInput = extractRawGraphInput(rawBody, body);
          let aimPos: [number, number] | [number, number, number] | undefined;
          if (Array.isArray(body.aimPos)) {
            if (body.aimPos.length === 3) {
              const x = Number(body.aimPos[0]);
              const y = Number(body.aimPos[1]);
              const z = Number(body.aimPos[2]);
              if (Number.isFinite(x) && Number.isFinite(y) && Number.isFinite(z)) {
                aimPos = [x, y, z];
              }
            } else if (body.aimPos.length === 2) {
              const u = Number(body.aimPos[0]);
              const v = Number(body.aimPos[1]);
              if (Number.isFinite(u) && Number.isFinite(v)) {
                aimPos = [u, v];
              }
            }
          }
          const result = s.cast(graphInput, {
            ...(body.budget !== undefined ? { budget: Number(body.budget) } : {}),
            ...(aimPos !== undefined ? { aimPos } : {}),
            ...(body.panelIdx !== undefined ? { panelIdx: Number(body.panelIdx) } : {}),
            ...(typeof body.actorId === 'string' ? { actorId: body.actorId } : {}),
            ...(typeof body.preset === 'string' && body.preset.trim().length > 0
              ? { preset: body.preset.trim() }
              : {}),
          });
          return json(result.ok ? 200 : 400, { ...result, frame: s.buildFrame() });
        }

        if (method === 'POST' && sub === 'control') {
          const body = await readJsonBody(req);
          const result = s.control(body);
          return json(200, { ...result, frame: s.buildFrame() });
        }

        if (method === 'DELETE' && !sub) {
          sessions.remove(sid);
          return json(200, { ok: true });
        }
      }

      // ---- 4. Deterministic Trace & Overview Matrix Summary ----
      if (method === 'GET' && (url.pathname === '/api/trace' || url.pathname === '/api/summary')) {
        const entry = resolveCatalogueEntry(url.searchParams);
        const world = url.searchParams.get('world') ?? '';
        const meta = worldMeta(world);
        if (!entry || !meta) {
          return json(404, { error: 'Unknown preset or world' });
        }

        const askedPreset = url.searchParams.get('preset') ?? url.searchParams.get('aim') ?? undefined;
        const budgetRaw = url.searchParams.get('budget');
        const parsedBudget =
          budgetRaw !== null && Number.isFinite(Number(budgetRaw))
            ? Math.max(10, Math.min(2000, Number(budgetRaw)))
            : (entry.budget ?? 300);
        const actionsRaw = url.searchParams.get('actions');
        const actions = actionsRaw ? actionsRaw.split(',').filter(Boolean) : [];
        const yawRaw = url.searchParams.get('yaw');
        const yaw =
          yawRaw !== null && Number.isFinite(Number(yawRaw)) ? Number(yawRaw) : undefined;
        const actorId = url.searchParams.get('actor') ?? undefined;
        const preset = askedPreset || entry.preset;

        const trace = runCachedTrace(entry, {
          world: meta.id,
          ...(preset ? { preset } : {}),
          budget: parsedBudget,
          actions,
          ...(yaw !== undefined ? { yaw } : {}),
          ...(actorId ? { actorId } : {}),
        });

        if (url.pathname === '/api/summary') {
          return json(200, toTraceSummary(trace));
        }

        const wandExtra =
          'dropped' in entry
            ? { dropped: entry.dropped, mana: entry.mana, summary: entry.summary }
            : {};
        return json(200, {
          ...trace,
          entry: {
            id: entry.id,
            title: entry.title,
            what: entry.what,
            kind: entry.kind,
            domain: entry.domain,
            lexicon: entry.lexicon,
            cards: entry.cards ?? null,
            preset: entry.preset ?? meta.presets[0]?.id ?? 'ahead',
            ...wandExtra,
          },
        });
      }

      // ---- 5. Static Studio Frontend Assets (`viz/public/`) ----
      if (method === 'GET' || method === 'HEAD') {
        const rawPathname = (req.url ?? '/').split('?', 1)[0] ?? '/';
        const resolved = resolvePublicAssetPath(rawPathname);
        if (!resolved.ok) {
          return json(resolved.status, { error: resolved.error });
        }
        const content = await readFile(resolved.filePath);
        res.writeHead(200, {
          'content-type': MIME_TYPES[extname(resolved.filePath)] ?? 'application/octet-stream',
          'cache-control': 'no-store',
        });
        res.end(method === 'HEAD' ? undefined : content);
        return;
      }

      return json(405, { error: 'Method not allowed' });
    } catch (err) {
      if (err instanceof HttpError) {
        return json(err.status, { error: err.message });
      }
      const missing = (err as NodeJS.ErrnoException)?.code === 'ENOENT';
      return json(missing ? 404 : 500, {
        error: missing ? 'Not found' : err instanceof Error ? err.message : String(err),
      });
    }
  });

  let closingViaHandle = false;
  server.on('close', () => {
    if (!closingViaHandle) {
      releaseResources();
    }
  });

  const close = (): Promise<void> =>
    new Promise((resolveClose, rejectClose) => {
      const finish = (closeErr?: Error): void => {
        let hasReleaseErr = false;
        let releaseErr: unknown = undefined;
        try {
          releaseResources();
        } catch (err) {
          hasReleaseErr = true;
          releaseErr = err;
        }
        if (closeErr) rejectClose(closeErr);
        else if (hasReleaseErr) rejectClose(releaseErr);
        else resolveClose();
      };
      if (!server.listening) {
        finish();
        return;
      }
      closingViaHandle = true;
      server.closeAllConnections?.();
      server.close((err) => finish(err));
    });

  return { server, close };
}

/**
 * Creates and starts listening on `host` and `port` (defaults to
 * `OGMR_STUDIO_HOST || "127.0.0.1"` and `OGMR_STUDIO_PORT || PORT || 5178`;
 * pass `port = 0` for an ephemeral OS-assigned test port).
 */
export async function startStudioServer(
  port?: number,
  host?: string,
): Promise<RunningStudioServer> {
  const listenHost =
    host !== undefined && host.trim().length > 0 ? host.trim() : resolveStudioHost();
  const listenPort = port === undefined ? resolveStudioPort() : port;
  if (!Number.isInteger(listenPort) || listenPort < 0 || listenPort > 65535) {
    throw new RangeError(
      `Invalid Studio port ${String(listenPort)}: expected an integer between 0 and 65535`,
    );
  }

  const handle = createStudioServer();
  try {
    await new Promise<void>((resolveListen, rejectListen) => {
      handle.server.once('error', rejectListen);
      handle.server.listen(listenPort, listenHost, () => {
        handle.server.off('error', rejectListen);
        resolveListen();
      });
    });
  } catch (err) {
    try {
      await handle.close();
    } catch {
      // Preserve primary listen error
    }
    throw err;
  }

  const addr = handle.server.address() as AddressInfo | null;
  const boundHost = addr?.address ?? listenHost;
  const boundPort = addr?.port ?? listenPort;
  return {
    server: handle.server,
    host: boundHost,
    port: boundPort,
    url: `http://${formatUrlHost(boundHost)}:${boundPort}`,
    close: handle.close,
  };
}

function isMainEntry(): boolean {
  const argv1 = process.argv[1];
  if (!argv1) return false;
  const selfPath = resolve(fileURLToPath(import.meta.url));
  const entryPath = resolve(argv1);
  if (process.platform === 'win32') {
    return selfPath.toLowerCase() === entryPath.toLowerCase();
  }
  return selfPath === entryPath;
}

if (isMainEntry()) {
  const running = await startStudioServer();
  console.log(
    `OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} Interactive Sandbox & Blueprint Studio on ${running.url}  (overview: ${running.url}/overview)`,
  );

  let shuttingDown = false;
  const shutdown = async (signal: string): Promise<void> => {
    if (shuttingDown) return;
    shuttingDown = true;
    console.log(`\nReceived ${signal}, shutting down OGMR Studio server...`);
    try {
      await running.close();
    } finally {
      process.exit(0);
    }
  };

  process.on('SIGINT', () => {
    void shutdown('SIGINT');
  });
  process.on('SIGTERM', () => {
    void shutdown('SIGTERM');
  });
}
