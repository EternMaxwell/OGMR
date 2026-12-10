/**
 * Interactive OGMR 0013 Game Sandbox & Blueprint Node Studio Server (`viz/server.ts`).
 *
 *   npm run viz        -> http://localhost:5178
 *   Overview Matrix    -> http://localhost:5178/overview
 *
 * Endpoints:
 * - GET  /api/catalogue              -> preset entries, 8 worlds metadata, card names
 * - GET  /api/lexicons               -> full LexiconRegistry schema (signals, modulations, scopes & ranges)
 * - GET  /api/magic/preset?id=...    -> editable Magic JSON for any preset (or ?cards=...)
 * - POST /api/magic/inspect          -> project, canonicalise, validate & compute live BindingPlan
 * - POST /api/session                -> create stateful 30 Hz live game sandbox session
 * - GET  /api/session/:id/stream     -> SSE real-time game frame & Blueprint execution pulse stream
 * - POST /api/session/:id/cast       -> live cast edited Blueprint Magic into running world
 * - POST /api/session/:id/control    -> WASD move, aim, spawn, world action, pause/step/speed/reset/switch-world
 * - DELETE /api/session/:id          -> dispose session
 * - GET  /api/trace & /api/summary   -> deterministic trace & overview matrix (retained for /overview & tests)
 */
import { createServer, type IncomingMessage } from 'node:http';
import { readFile } from 'node:fs/promises';
import { extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { pin } from '../src/format/compose.ts';
import { projectMagic } from '../src/format/magic.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { CARD_GROUPS, CARD_NAMES, createWorld, customEntry, ENTRIES, NOITA_AUDIT, WORLD_META, type Entry } from './catalogue.ts';
import { inspectMagicForWorld, serializeLexicons } from './lexicons-api.ts';
import { SessionManager } from './session.ts';
import { record, type Trace } from './trace.ts';

const reg = makeRegistry();
const PORT = Number(process.env.PORT ?? 5178);
const PUBLIC = fileURLToPath(new URL('./public/', import.meta.url));
const TYPES: Record<string, string> = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
};

const lexiconSchema = serializeLexicons(reg);

class HttpError extends Error {
  readonly status: number;
  constructor(status: number, message: string) {
    super(message);
    this.status = status;
  }
}

interface RunParams {
  world: string;
  preset?: string;
  budget?: number;
  actions?: string[];
  yaw?: number;
  actorId?: string;
}

function runTrace(cache: Map<string, Trace>, entry: Entry, p: RunParams): Trace {
  const key = JSON.stringify([entry.id, p.world, p.preset ?? '', p.budget ?? 300, p.actions ?? [], p.yaw ?? 0, p.actorId ?? '']);
  const hit = cache.get(key);
  if (hit) return hit;
  const scene = createWorld(p.world);
  if (!scene) throw new Error(`unknown world '${p.world}'`);
  try {
    for (const act of p.actions ?? []) scene.act?.(act);
    const castOverride: Record<string, unknown> = {};
    if (p.yaw !== undefined && Number.isFinite(p.yaw) && p.yaw !== 0) castOverride.yaw = p.yaw;
    if (p.actorId) {
      castOverride.actorId = p.actorId;
      castOverride.entityId = p.actorId;
    }
    const t = record(scene, reg, entry.magic(), {
      ...(p.preset ? { preset: p.preset } : {}),
      ...(p.budget !== undefined ? { budget: p.budget } : {}),
      ...(Object.keys(castOverride).length ? { castOverride } : {}),
    });
    if (cache.size > 400) cache.clear();
    cache.set(key, t);
    return t;
  } finally {
    scene.dispose?.();
  }
}

function summary(t: Trace): unknown {
  const paths = new Map<number, { payload: string | null; at: Array<[number, readonly number[]]> }>();
  const path = (id: number, instance: number, node: number) => {
    let p = paths.get(id);
    if (!p) paths.set(id, (p = { payload: t.nodes[`${instance}:${node}`]?.payload ?? null, at: [] }));
    return p;
  };
  for (const f of t.frames) {
    for (const c of f.view.carriers) if (c.pos) path(c.id, c.instance, c.node).at.push([f.t, c.pos]);
  }
  for (const e of t.events) {
    if ((e.type === 'carrier-spawn' || e.type === 'carrier-contact' || e.type === 'carrier-end') && e.id !== undefined && e.pos) {
      path(e.id, e.instance ?? 0, e.nodeIdx ?? 0).at.push([e.t - 1e-6, e.pos]);
    }
  }
  const areas = new Map<string, Record<string, unknown>>();
  for (const f of t.frames) {
    for (const em of f.view.emitters) {
      if (!em.pos) continue;
      const parts = (em.parts as Array<{ concept: string; sign: number }>) ?? [];
      let a = areas.get(`e${em.id}`);
      if (!a) {
        a = {
          kind: 'emitter', pos: em.pos, forward: em.forward, radius: em.radius ?? 1, coneCos: em.coneCos ?? -1,
          concept: parts[0]?.concept, sign: parts[0]?.sign ?? 1, path: [],
        };
        areas.set(`e${em.id}`, a);
      }
      a.radius = Math.max(a.radius as number, em.radius ?? 1);
      a.pos = em.pos;
      (a.path as unknown[]).push(em.pos);
    }
    for (const m of f.view.modifiers) {
      if (!m.pos || areas.has(`m${m.id}`)) continue;
      areas.set(`m${m.id}`, {
        kind: 'modifier', pos: m.pos, forward: m.forward, radius: m.radius ?? 1, coneCos: m.coneCos ?? -1,
        concept: m.concept, strength: m.strength,
      });
    }
    for (const g of f.view.gates) {
      if (!g.pos || areas.has(`g${g.id}`)) continue;
      areas.set(`g${g.id}`, {
        kind: 'gate', pos: g.pos, forward: g.forward, radius: g.radius ?? 1, coneCos: g.coneCos ?? -1,
        trigger: g.trigger,
      });
    }
  }
  const keep = new Set(['activate', 'carrier-contact', 'carrier-end', 'fire', 'join']);
  return {
    world: t.world,
    domain: t.domain,
    panels: t.panels,
    cast: t.cast,
    result: t.result,
    first: t.frames[0]!.draw,
    last: t.frames.at(-1)!.draw,
    paths: [...paths.values()].map((p) => ({ payload: p.payload, pts: p.at.sort((a, b) => a[0] - b[0]).map((x) => x[1]) })),
    areas: [...areas.values()],
    events: t.events
      .filter((e) => keep.has(e.type) && !(e.type === 'activate' && e.role !== 'emit'))
      .map((e) => ({ t: e.t, type: e.type, detail: e.detail, pos: e.pos, forward: e.forward, node: e.node, role: e.role })),
    delivered: t.frames.at(-1)!.delivered,
    net: t.frames.at(-1)!.net,
  };
}

function entryFrom(q: URLSearchParams): Entry | null {
  const cards = q.get('cards');
  if (cards) return customEntry(cards.split(/[\s,]+/).filter(Boolean));
  return ENTRIES.find((e) => e.id === q.get('id')) ?? null;
}

async function readJsonBody(req: IncomingMessage): Promise<Record<string, unknown>> {
  const chunks: Buffer[] = [];
  let total = 0;
  for await (const chunk of req) {
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
    total += buf.length;
    if (total > 2_000_000) throw new HttpError(413, 'request body too large');
    chunks.push(buf);
  }
  const raw = Buffer.concat(chunks).toString('utf8').trim();
  if (!raw) return {};
  try {
    const parsed: unknown = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) throw new HttpError(400, 'JSON body must be an object');
    return parsed as Record<string, unknown>;
  } catch (e) {
    if (e instanceof HttpError) throw e;
    throw new HttpError(400, 'invalid JSON body');
  }
}

export function createViewerServer() {
  const sessions = new SessionManager(reg);
  const cache = new Map<string, Trace>();

  const server = createServer(async (req, res) => {
    const url = new URL(req.url ?? '/', 'http://localhost');
    const method = (req.method ?? 'GET').toUpperCase();
    const json = (code: number, body: unknown): void => {
      res.writeHead(code, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' });
      res.end(JSON.stringify(body));
    };

    try {
      // ---- Static catalogue & lexicon schema ----
      if (method === 'GET' && url.pathname === '/api/catalogue') {
        return json(200, {
          entries: ENTRIES.map(({ magic: _m, ...e }) => e),
          worlds: WORLD_META.map((w) => w.id),
          worldMeta: WORLD_META,
          cards: CARD_NAMES,
          cardGroups: CARD_GROUPS,
          noitaAudit: {
            totalCatalogue: NOITA_AUDIT.totalCatalogue,
            totalExpressible: NOITA_AUDIT.totalExpressible,
            implementedExpressible: NOITA_AUDIT.implementedExpressible,
            implementedHostDemos: NOITA_AUDIT.implementedHostDemos,
            implementedSingleSpells: NOITA_AUDIT.implementedSingleSpells,
            implementedGodWands: NOITA_AUDIT.implementedGodWands,
            totalPresets: NOITA_AUDIT.totalPresets,
          },
        });
      }

      if (method === 'GET' && url.pathname === '/api/lexicons') {
        return json(200, lexiconSchema);
      }

      if (method === 'GET' && url.pathname === '/api/magic/preset') {
        const entry = entryFrom(url.searchParams);
        if (!entry) return json(404, { error: 'unknown preset' });
        const raw = entry.magic();
        const pinned = pin(projectMagic(raw, reg), reg);
        return json(200, {
          id: entry.id,
          title: entry.title,
          what: entry.what,
          kind: entry.kind,
          lexicon: pinned.lexicon,
          preset: entry.preset ?? null,
          cards: entry.cards ?? null,
          magic: pinned,
        });
      }

      if (method === 'POST' && url.pathname === '/api/magic/inspect') {
        const body = await readJsonBody(req);
        const world = String(body.world ?? 'rpg');
        return json(200, inspectMagicForWorld(reg, world, body.magic));
      }

      if (method === 'POST' && url.pathname === '/api/magic/canonicalize') {
        const body = await readJsonBody(req);
        const canon = canonicalizeMagic(body.magic, reg);
        return json(200, { magic: canon });
      }

      // ---- Stateful Live Game Sandbox Sessions ----
      if (method === 'POST' && url.pathname === '/api/session') {
        const body = await readJsonBody(req);
        const world = typeof body.world === 'string' ? body.world : 'rpg';
        const s = sessions.create(world);
        return json(200, { sessionId: s.id, frame: s.buildFrame() });
      }

      const sessMatch = /^\/api\/session\/([a-f0-9]+)(?:\/(stream|cast|control))?$/.exec(url.pathname);
      if (sessMatch) {
        const sid = sessMatch[1]!;
        const sub = sessMatch[2];
        const s = sessions.get(sid);
        if (!s) return json(404, { error: 'session not found' });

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
          const body = await readJsonBody(req);
          const result = s.cast(body.magic, {
            ...(body.budget !== undefined ? { budget: Number(body.budget) } : {}),
            ...(Array.isArray(body.aimPos) ? { aimPos: body.aimPos as [number, number] } : {}),
            ...(body.panelIdx !== undefined ? { panelIdx: Number(body.panelIdx) } : {}),
            ...(typeof body.actorId === 'string' ? { actorId: body.actorId } : {}),
          });
          return json(result.ok ? 200 : 400, { ...result, frame: s.buildFrame() });
        }
        if (method === 'POST' && sub === 'control') {
          const body = await readJsonBody(req);
          const r = s.control(body);
          return json(200, { ...r, frame: s.buildFrame() });
        }
        if (method === 'DELETE' && !sub) {
          sessions.remove(sid);
          return json(200, { ok: true });
        }
        if (method === 'GET' && !sub) {
          return json(200, { frame: s.buildFrame() });
        }
      }

      // ---- Legacy deterministic trace & overview matrix ----
      if (method === 'GET' && (url.pathname === '/api/trace' || url.pathname === '/api/summary')) {
        const entry = entryFrom(url.searchParams);
        const world = url.searchParams.get('world') ?? '';
        const meta = WORLD_META.find((w) => w.id === world);
        if (!entry || !meta) return json(404, { error: 'unknown example or world' });
        const askedPreset = url.searchParams.get('preset') ?? url.searchParams.get('aim') ?? undefined;
        const budgetRaw = url.searchParams.get('budget');
        const budget = budgetRaw !== null && Number.isFinite(Number(budgetRaw)) ? Math.max(10, Math.min(2000, Number(budgetRaw))) : 300;
        const actionsRaw = url.searchParams.get('actions');
        const actions = actionsRaw ? actionsRaw.split(',').filter(Boolean) : [];
        const yawRaw = url.searchParams.get('yaw');
        const yaw = yawRaw !== null && Number.isFinite(Number(yawRaw)) ? Number(yawRaw) : undefined;
        const actorId = url.searchParams.get('actor') ?? undefined;
        const preset = askedPreset || entry.preset;
        const t = runTrace(cache, entry, { world, ...(preset ? { preset } : {}), budget, actions, ...(yaw !== undefined ? { yaw } : {}), ...(actorId ? { actorId } : {}) });
        const extra = 'dropped' in entry ? { dropped: (entry as { dropped: string[] }).dropped } : {};
        return json(
          200,
          url.pathname === '/api/trace'
            ? {
                ...t,
                entry: {
                  id: entry.id,
                  title: entry.title,
                  what: entry.what,
                  lexicon: entry.lexicon ?? t.magic.lexicon,
                  cards: entry.cards ?? null,
                  preset: entry.preset ?? meta.presets[0]?.id ?? 'ahead',
                  ...extra,
                },
              }
            : summary(t),
        );
      }

      // ---- Static files ----
      const rel = url.pathname === '/' ? 'index.html' : url.pathname === '/overview' ? 'overview.html' : url.pathname.slice(1);
      const file = normalize(join(PUBLIC, rel));
      if (!file.startsWith(PUBLIC)) return json(403, { error: 'forbidden' });
      const body = await readFile(file);
      res.writeHead(200, { 'content-type': TYPES[extname(file)] ?? 'application/octet-stream', 'cache-control': 'no-store' });
      res.end(body);
    } catch (e) {
      if (e instanceof HttpError) return json(e.status, { error: e.message });
      const missing = (e as NodeJS.ErrnoException).code === 'ENOENT';
      json(missing ? 404 : 500, { error: missing ? 'not found' : (e instanceof Error ? e.message : String(e)) });
    }
  });

  server.on('close', () => {
    sessions.disposeAll();
    cache.clear();
  });
  return server;
}

if (import.meta.main) {
  const server = createViewerServer();
  server.listen(PORT, () => console.log(`OGMR 0013 Interactive Sandbox & Blueprint Studio on http://localhost:${PORT}  (overview: http://localhost:${PORT}/overview)`));
}
