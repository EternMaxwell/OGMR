/**
 * The OGMR viewer: a small local web server that runs any example (or a card list you type) in any
 * test world, records it, and serves the trace to a browser page that draws and replays it.
 *
 *   node viz/server.ts            then open http://localhost:5178
 *
 * No dependencies: node:http plus the repository's own code. Nothing leaves the machine.
 */
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { CARD_NAMES, customEntry, ENTRIES, WORLDS, type Entry } from './catalogue.ts';
import { record, type Trace } from './trace.ts';
import { AIMS, type Aim } from '../worlds/scenes.ts';

const reg = makeRegistry();
const PORT = Number(process.env.PORT ?? 5178);
const PUBLIC = fileURLToPath(new URL('./public/', import.meta.url));
const TYPES: Record<string, string> = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8' };

const cache = new Map<string, Trace>();

function trace(entry: Entry, world: string, aim: Aim | undefined): Trace {
  const key = `${entry.id}@${world}@${aim ?? ''}`;
  const hit = cache.get(key);
  if (hit) return hit;
  const scene = WORLDS[world]!();
  try {
    const t = record(scene, reg, entry.magic(), aim ? { aim } : {});
    if (cache.size > 400) cache.clear();
    cache.set(key, t);
    return t;
  } finally {
    scene.dispose?.();
  }
}

/** The overview needs only the start and end of the world, carrier paths and markers. */
function summary(t: Trace): unknown {
  // Carrier paths in time order: recorded positions plus the spawn / contact / end points between frames.
  const paths = new Map<number, { payload: string | null; native: boolean; at: Array<[number, readonly number[]]> }>();
  const path = (id: number, spell: number, slot: number, native: boolean) => {
    let p = paths.get(id);
    if (!p) paths.set(id, (p = { payload: t.nodes[`${spell}:${slot}`]?.payload ?? null, native, at: [] }));
    return p;
  };
  for (const f of t.frames) for (const c of f.view.carriers) path(c.id, c.spell, c.slot, c.native).at.push([f.t, c.pos]);
  for (const e of t.events)
    if ((e.type === 'carrier-spawn' || e.type === 'carrier-contact' || e.type === 'carrier-end') && e.id !== undefined && e.pos)
      path(e.id, e.spell!, e.slot!, e.detail === 'native').at.push([e.t - 1e-6, e.pos]);
  // Lasting areas: each emitter / modifier / react once, at its largest extent.
  const areas = new Map<string, Record<string, unknown>>();
  for (const f of t.frames) {
    for (const em of f.view.emitters) {
      let a = areas.get(`e${em.id}`);
      if (!a) areas.set(`e${em.id}`, (a = { kind: em.emulated ? 'emulated' : 'emitter', pos: em.pos, forward: em.forward, radius: em.radius, coneCos: em.coneCos, concept: em.parts[0]?.concept, sign: em.parts[0]?.sign ?? 1, path: [] }));
      // An area that follows a carrier sweeps a path: keep where it was, at its largest radius.
      a.radius = Math.max(a.radius as number, em.radius);
      a.pos = em.pos;
      (a.path as unknown[]).push(em.pos);
    }
    for (const m of f.view.modifiers) if (!areas.has(`m${m.id}`)) areas.set(`m${m.id}`, { kind: 'modifier', pos: m.pos, forward: m.forward, radius: m.radius, coneCos: m.coneCos, concept: m.concept, strength: m.strength });
    for (const r of f.view.reacts) if (!areas.has(`r${r.id}`)) areas.set(`r${r.id}`, { kind: 'react', pos: r.pos, forward: r.forward, radius: r.radius, coneCos: r.coneCos, trigger: r.trigger });
  }
  const keep = new Set(['activate', 'carrier-contact', 'carrier-end', 'fire', 'join']);
  return {
    world: t.world, panels: t.panels, cast: t.cast, result: t.result,
    first: t.frames[0]!.draw, last: t.frames.at(-1)!.draw,
    paths: [...paths.values()].map((p) => ({ payload: p.payload, native: p.native, pts: p.at.sort((a, b) => a[0] - b[0]).map((x) => x[1]) })),
    areas: [...areas.values()],
    events: t.events.filter((e) => keep.has(e.type) && !(e.type === 'activate' && e.role !== 'emit')).map((e) => ({ t: e.t, type: e.type, detail: e.detail, pos: e.pos, forward: e.forward, node: e.node, role: e.role })),
    delivered: t.frames.at(-1)!.delivered,
    net: t.frames.at(-1)!.net,
  };
}

function entryFrom(q: URLSearchParams): Entry | null {
  const cards = q.get('cards');
  if (cards) return customEntry(cards.split(/[\s,]+/).filter(Boolean));
  return ENTRIES.find((e) => e.id === q.get('id')) ?? null;
}

const server = createServer(async (req, res) => {
  const url = new URL(req.url ?? '/', 'http://localhost');
  const json = (code: number, body: unknown): void => {
    res.writeHead(code, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' });
    res.end(JSON.stringify(body));
  };
  try {
    if (url.pathname === '/api/catalogue')
      return json(200, { entries: ENTRIES.map(({ magic: _m, ...e }) => e), worlds: Object.keys(WORLDS), cards: CARD_NAMES, aims: AIMS });
    if (url.pathname === '/api/trace' || url.pathname === '/api/summary') {
      const entry = entryFrom(url.searchParams);
      const world = url.searchParams.get('world') ?? '';
      if (!entry || !WORLDS[world]) return json(404, { error: 'unknown example or world' });
      const asked = url.searchParams.get('aim');
      const t = trace(entry, world, AIMS.includes(asked as Aim) ? (asked as Aim) : entry.aim);
      const extra = 'dropped' in entry ? { dropped: (entry as { dropped: string[] }).dropped } : {};
      return json(200, url.pathname === '/api/trace' ? { ...t, entry: { id: entry.id, title: entry.title, what: entry.what, cards: entry.cards ?? null, aim: entry.aim ?? 'ahead', ...extra } } : summary(t));
    }
    const rel = url.pathname === '/' ? 'index.html' : url.pathname === '/overview' ? 'overview.html' : url.pathname.slice(1);
    const file = normalize(join(PUBLIC, rel));
    if (!file.startsWith(PUBLIC)) return json(403, { error: 'forbidden' });
    const body = await readFile(file);
    res.writeHead(200, { 'content-type': TYPES[extname(file)] ?? 'application/octet-stream', 'cache-control': 'no-store' });
    res.end(body);
  } catch (e) {
    const missing = (e as NodeJS.ErrnoException).code === 'ENOENT';
    json(missing ? 404 : 500, { error: missing ? 'not found' : String((e as Error).stack ?? e) });
  }
});

server.listen(PORT, () => console.log(`OGMR viewer on http://localhost:${PORT}  (overview: http://localhost:${PORT}/overview)`));
