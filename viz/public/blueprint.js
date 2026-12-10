/**
 * Blender / Unreal Blueprint-style Visual Node Editor for OGMR 0.8 (`viz/public/blueprint.js`).
 *
 * Supports editing BOTH non-collapsible layers cleanly:
 * - `spell` mode: single-stage atomic Spell DAG (<= 1 driver + <= 4 leaves, `Entry` -> `emit` / `modulate` / `propagate` / `gate` / `port` + driver->leaf wires)
 * - `magic` mode: unbounded Magic orchestration (`Entry` -> `MagicInstance` cards sharing `SpellDef`s + `Port -> In` links + `join: all`)
 *
 * Features:
 * - Infinite pan/zoom dot-grid canvas, draggable nodes, live Bezier wire dragging with cycle check
 *   and transparent topological re-indexing (preserving visual positions!)
 * - Right-click Blender-style "Add Node" menu + quick toolbar
 * - Data-driven Inspector powered 100% by `/api/lexicons` (dynamic scopes, inherited params, channels, aspects/modifiers)
 * - Live execution pulse glowing synced from running game world
 * - 30-step Undo stack (Ctrl+Z)
 */
import { conceptColor, shortName } from './render.js';

let SPELL_DRIVERS = 1;
let SPELL_LEAVES = 4;
let SPELL_MAX = SPELL_DRIVERS + SPELL_LEAVES;
const isDriver = (role) => role === 'propagate' || role === 'gate';
const EVENTS = ['start', 'end', 'contact', 'expire'];
const EVENT_COLOR = {
  entry: '#fde047',
  start: '#38bdf8',
  end: '#f59e0b',
  contact: '#22d3ee',
  expire: '#a855f7',
  port: '#ec4899',
};

const clone = (x) => JSON.parse(JSON.stringify(x));
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const r3 = (v) => Math.round(v * 1000) / 1000;

export class BlueprintEditor {
  constructor(opts) {
    this.viewport = opts.viewport;
    this.worldEl = opts.worldEl;
    this.wiresSvg = opts.wiresSvg;
    this.nodesEl = opts.nodesEl;
    this.inspectorEl = opts.inspectorEl;
    this.addbarEl = opts.addbarEl;
    this.defPillsEl = opts.defPillsEl;
    this.lexSelectEl = opts.lexSelectEl;
    this.ctxMenuEl = opts.ctxMenuEl;
    this.onChange = opts.onChange;
    this.onModeChange = opts.onModeChange ?? (() => {});
    this.onNotify = opts.onNotify ?? (() => {});
    this.onOpenPresetPicker = opts.onOpenPresetPicker ?? (() => {});

    this.schema = null;
    this.lexMap = new Map();
    this.magic = null;
    this.plan = null;

    this.mode = 'spell'; // 'spell' | 'magic'
    this.activeDef = 0;
    this.selection = null; // { kind: 'node'|'entry'|'edge'|'inst'|'mEntry'|'link', ... }

    // Pan/zoom transform per layer key (`magic` or `def:k`)
    this.views = new Map();
    this.positions = new Map(); // key -> { x, y }
    this.undoStack = [];

    this.draggingNode = null;
    this.panning = null;
    this.wireDrag = null; // { fromPinKey, fromMeta, x1, y1, x2, y2 }

    this.bindViewportEvents();
  }

  setSchema(schema) {
    this.schema = schema;
    if (Number.isInteger(schema.spellDrivers)) SPELL_DRIVERS = schema.spellDrivers;
    if (Number.isInteger(schema.spellLeaves)) SPELL_LEAVES = schema.spellLeaves;
    if (Number.isInteger(schema.spellNodes)) SPELL_MAX = schema.spellNodes;
    this.lexMap.clear();
    for (const l of schema.lexicons) this.lexMap.set(l.id, l);
    this.lexSelectEl.innerHTML = schema.lexicons
      .map((l) => `<option value="${l.id}">${l.id}</option>`)
      .join('');
    this.lexSelectEl.onchange = () => {
      if (!this.magic || this.mode !== 'spell') return;
      this.pushUndo();
      const def = this.magic.defs[this.activeDef];
      if (!def) return;
      const nextLex = this.lexSelectEl.value;
      if (this.magic.defs.length === 1) {
        this.magic.lexicon = nextLex;
        delete def.lexicon;
      } else {
        def.lexicon = nextLex;
      }
      this.emitChange();
      this.render();
    };
  }

  lexiconOfDef(defIdx) {
    const def = this.magic?.defs[defIdx];
    const id = def?.lexicon ?? this.magic?.lexicon ?? 'ogmr.physical';
    return this.lexMap.get(id) ?? this.lexMap.get('ogmr.physical') ?? [...this.lexMap.values()][0];
  }

  getView() {
    const key = this.mode === 'magic' ? 'magic' : `def:${this.activeDef}`;
    let v = this.views.get(key);
    if (!v) this.views.set(key, (v = { tx: 40, ty: 50, scale: 1 }));
    return v;
  }

  applyTransform() {
    const v = this.getView();
    this.worldEl.style.transform = `translate(${v.tx}px, ${v.ty}px) scale(${v.scale})`;
  }

  screenToWorld(clientX, clientY) {
    const rect = this.viewport.getBoundingClientRect();
    const v = this.getView();
    return {
      x: (clientX - rect.left - v.tx) / v.scale,
      y: (clientY - rect.top - v.ty) / v.scale,
    };
  }

  setMagic(magic, { resetLayout = false, selectMode = null } = {}) {
    this.magic = clone(magic);
    this.activeDef = clamp(this.activeDef, 0, Math.max(0, this.magic.defs.length - 1));
    if (selectMode) this.mode = selectMode;
    else if (resetLayout) this.mode = this.magic.instances.length > 1 ? 'magic' : 'spell';
    this.selection = null;
    if (resetLayout) {
      this.positions.clear();
      this.views.clear();
      this.autoLayout(true);
    }
    this.render();
    if (resetLayout) {
      requestAnimationFrame(() => {
        this.renderWires();
        this.fitView();
        setTimeout(() => { this.renderWires(); this.fitView(); }, 40);
      });
    }
  }

  setPlan(plan) {
    this.plan = plan;
    // Patch status badges in place without disrupting active drag
    if (!plan) return;
    if (this.mode === 'spell') {
      for (const el of this.nodesEl.querySelectorAll('.bp-node[data-node-idx]')) {
        const idx = Number(el.dataset.nodeIdx);
        const st = plan.nodeStatus?.[`${this.activeDef}:${idx}`];
        const badge = el.querySelector('.bp-node-head .st');
        if (badge && st) {
          badge.className = `st badge ${st.status}`;
          badge.textContent = st.label;
        }
      }
    }
  }

  updatePulses(pulses) {
    const hotDef = new Set();
    const hotInst = new Set();
    for (const p of pulses ?? []) {
      if (p.intensity > 0.08) {
        hotDef.add(p.defKey);
        const instPart = p.key.startsWith('i:') ? p.key.slice(2) : p.key.split(':')[0];
        hotInst.add(instPart);
      }
    }
    for (const el of this.nodesEl.querySelectorAll('.bp-node[data-node-idx]')) {
      const k = `${this.activeDef}:${el.dataset.nodeIdx}`;
      el.classList.toggle('pulsing', hotDef.has(k));
    }
    for (const el of this.nodesEl.querySelectorAll('.bp-node[data-inst-idx]')) {
      el.classList.toggle('pulsing', hotInst.has(el.dataset.instIdx));
    }
  }

  setMode(mode, defIdx = null) {
    this.mode = mode;
    if (defIdx !== null) this.activeDef = clamp(defIdx, 0, Math.max(0, (this.magic?.defs.length ?? 1) - 1));
    this.selection = null;
    this.ensurePositions();
    this.onModeChange(this.mode, this.activeDef);
    this.render();
    requestAnimationFrame(() => this.fitView());
  }

  pushUndo() {
    if (!this.magic) return;
    this.undoStack.push({
      magic: clone(this.magic),
      mode: this.mode,
      activeDef: this.activeDef,
    });
    if (this.undoStack.length > 35) this.undoStack.shift();
  }

  undo() {
    const prev = this.undoStack.pop();
    if (!prev) return;
    this.magic = prev.magic;
    this.mode = prev.mode;
    this.activeDef = clamp(prev.activeDef, 0, Math.max(0, this.magic.defs.length - 1));
    this.selection = null;
    this.ensurePositions();
    this.onModeChange(this.mode, this.activeDef);
    this.emitChange();
    this.render();
  }

  emitChange() {
    this.onChange?.(clone(this.magic));
  }

  // ---- Position Management & Auto Layout ----

  posKeySpell(defIdx, id) {
    return `s:${defIdx}:${id}`;
  }
  posKeyMagic(id) {
    return `m:${id}`;
  }

  ensurePositions() {
    if (!this.magic) return;
    if (this.mode === 'spell') {
      const def = this.magic.defs[this.activeDef];
      if (!def) return;
      const missing = !this.positions.has(this.posKeySpell(this.activeDef, 'entry'))
        || def.nodes.some((_, i) => !this.positions.has(this.posKeySpell(this.activeDef, i)));
      if (missing) this.layoutSpell(this.activeDef, false);
    } else {
      const missing = !this.positions.has(this.posKeyMagic('entry'))
        || this.magic.instances.some((_, i) => !this.positions.has(this.posKeyMagic(i)));
      if (missing) this.layoutMagic(false);
    }
  }

  autoLayout(all = false) {
    if (!this.magic) return;
    if (all || this.mode === 'spell') {
      if (all) {
        for (let d = 0; d < this.magic.defs.length; d++) this.layoutSpell(d, true);
      } else {
        this.layoutSpell(this.activeDef, true);
      }
    }
    if (all || this.mode === 'magic') this.layoutMagic(true);
    if (!all) {
      this.render();
      requestAnimationFrame(() => this.fitView());
    }
  }

  layoutSpell(defIdx, overwrite) {
    const def = this.magic.defs[defIdx];
    if (!def) return;
    const set = (id, x, y) => {
      const k = this.posKeySpell(defIdx, id);
      if (overwrite || !this.positions.has(k)) this.positions.set(k, { x, y });
    };
    // Topological layer depth
    const col = def.nodes.map((_, i) => ((def.entry[i] ?? 0) > 1e-6 ? 1 : 0));
    for (let pass = 0; pass < def.nodes.length; pass++) {
      for (const e of def.edges) {
        if (col[e.from] + 1 > col[e.to]) col[e.to] = col[e.from] + 1;
      }
    }
    for (let i = 0; i < col.length; i++) if (col[i] === 0) col[i] = 1;
    const byCol = new Map();
    col.forEach((c, i) => {
      const arr = byCol.get(c) ?? [];
      arr.push(i);
      byCol.set(c, arr);
    });
    let maxColH = 0;
    for (const [c, list] of byCol) {
      const pitchY = 212;
      const totalH = (list.length - 1) * pitchY;
      const topY = Math.max(28, 220 - totalH / 2);
      maxColH = Math.max(maxColH, topY + totalH);
      list.forEach((ni, row) => {
        set(ni, 40 + c * 272, topY + row * pitchY);
      });
    }
    set('entry', 24, Math.max(120, Math.round(maxColH / 2)));
  }

  layoutMagic(overwrite) {
    const m = this.magic;
    const set = (id, x, y) => {
      const k = this.posKeyMagic(id);
      if (overwrite || !this.positions.has(k)) this.positions.set(k, { x, y });
    };
    const col = m.instances.map((_, i) => ((m.entry[i] ?? 0) > 1e-6 ? 1 : 0));
    for (let pass = 0; pass < m.instances.length; pass++) {
      for (const l of m.links) {
        if (col[l.from.instance] + 1 > col[l.to]) col[l.to] = col[l.from.instance] + 1;
      }
    }
    for (let i = 0; i < col.length; i++) if (col[i] === 0) col[i] = 1;
    const byCol = new Map();
    col.forEach((c, i) => {
      const arr = byCol.get(c) ?? [];
      arr.push(i);
      byCol.set(c, arr);
    });
    let maxColH = 0;
    for (const [c, list] of byCol) {
      const pitchY = 215;
      const totalH = (list.length - 1) * pitchY;
      const topY = Math.max(28, 210 - totalH / 2);
      maxColH = Math.max(maxColH, topY + totalH);
      list.forEach((ii, row) => {
        set(ii, 40 + c * 285, topY + row * pitchY);
      });
    }
    set('entry', 24, Math.max(120, Math.round(maxColH / 2)));
  }

  fitView() {
    const cards = [...this.nodesEl.querySelectorAll('.bp-node')];
    if (!cards.length) return;
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (const c of cards) {
      const x = parseFloat(c.style.left) || 0;
      const y = parseFloat(c.style.top) || 0;
      const w = c.offsetWidth || 214;
      const h = c.offsetHeight || 120;
      minX = Math.min(minX, x);
      minY = Math.min(minY, y);
      maxX = Math.max(maxX, x + w);
      maxY = Math.max(maxY, y + h);
    }
    const vw = this.viewport.clientWidth || 500;
    const vh = this.viewport.clientHeight || 400;
    const pad = 42;
    const gw = Math.max(120, maxX - minX);
    const gh = Math.max(120, maxY - minY);
    const scale = clamp(Math.min((vw - pad * 2) / gw, (vh - pad * 2) / gh), 0.18, 1.1);
    const v = this.getView();
    v.scale = scale;
    v.tx = (vw - gw * scale) / 2 - minX * scale;
    v.ty = (vh - gh * scale) / 2 - minY * scale;
    this.applyTransform();
  }

  // ---- Node Defaults ----

  defaultNode(role, lex) {
    const sig0 = lex.signals[0]?.ref ?? 'ogmr.physical:heat';
    const mod0 = lex.modulations[0]?.ref ?? 'ogmr.physical:gravity';
    const pickScope = (prefer) => {
      const found = lex.scopes.find((s) => prefer.includes(s.name)) ?? lex.scopes[0];
      if (!found) return undefined;
      const args = {};
      for (const p of found.params) args[p.key] = p.default;
      return { concept: found.ref, args };
    };
    switch (role) {
      case 'emit':
        return {
          role: 'emit',
          onset: 0,
          duration: 0,
          scope: pickScope(['sphere', 'hops', 'bloodline', 'volume', 'direct']),
          channels: [{ concept: sig0, weight: 1, value: 1 }],
          aspects: [],
        };
      case 'modulate':
        return {
          role: 'modulate',
          onset: 0,
          duration: 4,
          scope: pickScope(['sphere', 'faction', 'covenant', 'volume', 'direct']),
          channels: [{ concept: mod0, weight: 1, value: 0.6 }],
        };
      case 'propagate': {
        const sc = pickScope(['ballistic', 'rumor-spread', 'ritual-thread', 'throw']);
        if (sc && sc.args.speed === 0) sc.args.speed = 18;
        return {
          role: 'propagate',
          onset: 0,
          duration: 3,
          count: 1,
          perContact: 1,
          scope: sc,
          modifiers: [],
        };
      }
      case 'gate': {
        const th = lex.signals[0]?.senseRange?.default ?? lex.ranges.threshold.default;
        return {
          role: 'gate',
          onset: 0,
          duration: 5,
          trigger: 'periodic',
          sensor: null,
          polarity: 1,
          threshold: th,
          cooldown: 1,
          perFire: 0.35,
          scope: pickScope(['sphere', 'hops', 'covenant', 'volume', 'direct']),
          aspects: [],
        };
      }
      case 'port': {
        const def = this.magic?.defs[this.activeDef];
        const used = new Set((def?.nodes ?? []).filter((n) => n.role === 'port').map((n) => n.port));
        let p = 0;
        while (used.has(p)) p++;
        return { role: 'port', onset: 0, port: p };
      }
    }
  }

  addSpellNode(role, atPos = null) {
    const def = this.magic?.defs[this.activeDef];
    if (!def) return;
    const drivers = def.nodes.filter((n) => isDriver(n.role)).length;
    const leaves = def.nodes.length - drivers;
    if (isDriver(role) && drivers >= SPELL_DRIVERS) {
      this.onNotify('Single-stage Spell allows at most 1 driver (propagate/gate). Chain extra stages via Port in Magic Graph!');
      return;
    }
    if (!isDriver(role) && leaves >= SPELL_LEAVES) {
      this.onNotify(`At most ${SPELL_LEAVES} leaf nodes per Spell. Use Magic Graph to compose more stages!`);
      return;
    }
    if (def.nodes.length >= SPELL_MAX) {
      this.onNotify(`Spell limit reached (${SPELL_MAX} nodes). Wire to a Port and add another Instance in Magic Graph!`);
      return;
    }
    this.pushUndo();
    const lex = this.lexiconOfDef(this.activeDef);
    const node = this.defaultNode(role, lex);
    const idx = def.nodes.length;
    def.nodes.push(node);
    def.entry.push(idx === 0 ? 1 : 0);
    // Find a clean non-overlapping spawn coordinate if not placed via right-click
    let pos = atPos;
    if (!pos) {
      let maxX = 240;
      let refY = 90;
      for (let i = 0; i < idx; i++) {
        const p = this.positions.get(this.posKeySpell(this.activeDef, i));
        if (p && p.x >= maxX) { maxX = p.x; refY = p.y; }
      }
      pos = { x: maxX + 250, y: refY };
      // Avoid exact collision if multiple nodes added in a row
      const collides = (x, y) => {
        for (let i = 0; i < idx; i++) {
          const p = this.positions.get(this.posKeySpell(this.activeDef, i));
          if (p && Math.abs(p.x - x) < 180 && Math.abs(p.y - y) < 130) return true;
        }
        return false;
      };
      let tries = 0;
      while (collides(pos.x, pos.y) && tries++ < 8) pos.y += 185;
    }
    this.positions.set(this.posKeySpell(this.activeDef, idx), pos);
    this.selection = { kind: 'node', index: idx };
    this.emitChange();
    this.render();
  }

  deleteSpellNode(idx) {
    const def = this.magic?.defs[this.activeDef];
    if (!def || idx < 0 || idx >= def.nodes.length) return;
    this.pushUndo();
    // Preserve remaining visual positions
    const oldPos = def.nodes.map((_, i) => this.positions.get(this.posKeySpell(this.activeDef, i)));
    def.nodes.splice(idx, 1);
    def.entry.splice(idx, 1);
    def.edges = def.edges
      .filter((e) => e.from !== idx && e.to !== idx)
      .map((e) => ({ ...e, from: e.from > idx ? e.from - 1 : e.from, to: e.to > idx ? e.to - 1 : e.to }));
    oldPos.splice(idx, 1);
    oldPos.forEach((p, i) => {
      if (p) this.positions.set(this.posKeySpell(this.activeDef, i), p);
    });
    this.positions.delete(this.posKeySpell(this.activeDef, def.nodes.length));
    this.selection = null;
    this.emitChange();
    this.render();
  }

  addMagicInstance(reuseDefIdx = null, atPos = null) {
    if (!this.magic) return;
    this.pushUndo();
    let defIdx = reuseDefIdx;
    if (defIdx === null) {
      const lex = this.lexiconOfDef(0);
      defIdx = this.magic.defs.length;
      this.magic.defs.push({
        nodes: [this.defaultNode('emit', lex)],
        entry: [1],
        edges: [],
      });
    }
    const instIdx = this.magic.instances.length;
    this.magic.instances.push({ spell: defIdx, join: 'each', window: 1 });
    this.magic.entry.push(instIdx === 0 ? 1 : 0);
    const pos = atPos ?? { x: 280 + (instIdx % 3) * 260, y: 90 + Math.floor(instIdx / 3) * 170 };
    this.positions.set(this.posKeyMagic(instIdx), pos);
    this.selection = { kind: 'inst', index: instIdx };
    this.emitChange();
    this.render();
  }

  deleteMagicInstance(idx) {
    if (!this.magic || this.magic.instances.length <= 1) {
      this.onNotify('A Magic must keep at least 1 instance.');
      return;
    }
    this.pushUndo();
    const oldPos = this.magic.instances.map((_, i) => this.positions.get(this.posKeyMagic(i)));
    this.magic.instances.splice(idx, 1);
    this.magic.entry.splice(idx, 1);
    this.magic.links = this.magic.links
      .filter((l) => l.from.instance !== idx && l.to !== idx)
      .map((l) => ({
        ...l,
        from: { instance: l.from.instance > idx ? l.from.instance - 1 : l.from.instance, port: l.from.port },
        to: l.to > idx ? l.to - 1 : l.to,
      }));
    oldPos.splice(idx, 1);
    oldPos.forEach((p, i) => { if (p) this.positions.set(this.posKeyMagic(i), p); });
    this.positions.delete(this.posKeyMagic(this.magic.instances.length));
    this.selection = null;
    this.emitChange();
    this.render();
  }

  /**
   * Append another Magic's SpellDef(s), Instance(s), and internal Links into the currently edited Magic.
   * - If a Magic instance with an open `port` is currently selected, auto-wires the open port -> inserted root(s).
   * - Otherwise superposes onto CAST BUDGET (`entry`) so the user can cast both immediately or re-wire freely.
   */
  insertPresetIntoMagic(incoming, { title = 'Spell', atPos = null, keepMode = false } = {}) {
    if (!this.magic || !incoming?.defs?.length || !incoming?.instances?.length) return false;
    this.pushUndo();

    const m = this.magic;
    const defOffset = m.defs.length;
    const instOffset = m.instances.length;
    const addedDefs = incoming.defs.length;
    const addedInsts = incoming.instances.length;

    // 1. Append SpellDefs preserving per-def lexicon (supports cross-lexicon / cross-family Magics!)
    for (const rawDef of incoming.defs) {
      const d = clone(rawDef);
      const dLex = d.lexicon ?? incoming.lexicon;
      if (dLex && dLex !== m.lexicon) d.lexicon = dLex;
      else delete d.lexicon;
      m.defs.push(d);
    }

    // 2. Append Instances with remapped def indices
    for (const rawInst of incoming.instances) {
      m.instances.push({
        spell: rawInst.spell + defOffset,
        join: rawInst.join ?? 'each',
        window: rawInst.window ?? 1,
      });
    }

    // 3. Remap and append internal links of the incoming sub-graph
    for (const l of incoming.links ?? []) {
      m.links.push({
        from: { instance: l.from.instance + instOffset, port: l.from.port },
        to: l.to + instOffset,
        weight: l.weight,
      });
    }

    // 4. Identify incoming root instances (entry > 0, or instance 0 fallback)
    const inRoots = [];
    for (let i = 0; i < addedInsts; i++) {
      if ((incoming.entry?.[i] ?? 0) > 1e-6) inRoots.push(i);
    }
    if (!inRoots.length) inRoots.push(0);

    // 5. Check if selected Magic instance has an open port we should auto-wire into!
    let autoWired = null;
    if (this.selection?.kind === 'inst') {
      const selIdx = this.selection.index;
      const selInst = m.instances[selIdx];
      const selDef = selInst ? m.defs[selInst.spell] : null;
      if (selDef) {
        const ports = selDef.nodes.filter((n) => n.role === 'port').map((n) => n.port);
        for (const pNum of ports) {
          const used = m.links
            .filter((l) => l.from.instance === selIdx && l.from.port === pNum)
            .reduce((s, l) => s + l.weight, 0);
          if (used < 0.99) {
            const avail = Math.max(0.05, 1 - used);
            const eachW = r3(avail / inRoots.length);
            for (const rIdx of inRoots) {
              m.links.push({ from: { instance: selIdx, port: pNum }, to: instOffset + rIdx, weight: eachW });
            }
            autoWired = { fromInst: selIdx, port: pNum, toInst: instOffset + inRoots[0] };
            break;
          }
        }
      }
    }

    // 6. Assign entry weights: 0 when fed by an auto-wired port, else clean proportional superpose
    if (autoWired) {
      for (let i = 0; i < addedInsts; i++) m.entry.push(0);
    } else {
      const activeOld = m.entry.filter((w) => (w ?? 0) > 1e-6).length;
      const newShare = activeOld > 0 ? 1 / (activeOld + 1) : 1;
      const oldScale = 1 - newShare;
      for (let i = 0; i < instOffset; i++) m.entry[i] = r3((m.entry[i] ?? 0) * oldScale);
      const inRootSum = inRoots.reduce((s, rIdx) => s + (incoming.entry?.[rIdx] || 1 / inRoots.length), 0) || 1;
      for (let i = 0; i < addedInsts; i++) {
        const isRoot = inRoots.includes(i);
        m.entry.push(isRoot ? r3(newShare * ((incoming.entry?.[i] || 1 / inRoots.length) / inRootSum)) : 0);
      }
      this.normalizeEntryWeights(m.entry);
    }

    // 7. Lay out each newly added SpellDef and position new Magic instances cleanly without overlap
    for (let d = defOffset; d < m.defs.length; d++) this.layoutSpell(d, true);

    let baseX = 325;
    let baseY = 120;
    if (atPos) {
      baseX = atPos.x;
      baseY = atPos.y;
    } else if (autoWired) {
      const srcPos = this.positions.get(this.posKeyMagic(autoWired.fromInst)) ?? { x: 325, y: 120 };
      baseX = srcPos.x + 285;
      baseY = srcPos.y;
    } else {
      let maxY = 28;
      let refX = 325;
      for (let i = 0; i < instOffset; i++) {
        const p = this.positions.get(this.posKeyMagic(i));
        if (p) {
          if (p.y >= maxY) { maxY = p.y; refX = p.x; }
        }
      }
      baseX = refX;
      baseY = instOffset > 0 ? maxY + 215 : 120;
    }
    // Topological columns inside the inserted sub-graph
    const subCol = Array(addedInsts).fill(0);
    for (let pass = 0; pass < addedInsts; pass++) {
      for (const l of incoming.links ?? []) {
        if (subCol[l.from.instance] + 1 > subCol[l.to]) subCol[l.to] = subCol[l.from.instance] + 1;
      }
    }
    const rowCount = new Map();
    for (let i = 0; i < addedInsts; i++) {
      const c = subCol[i];
      const row = rowCount.get(c) ?? 0;
      rowCount.set(c, row + 1);
      this.positions.set(this.posKeyMagic(instOffset + i), { x: baseX + c * 285, y: baseY + row * 215 });
    }

    if (!keepMode) this.mode = 'magic';
    this.selection = { kind: 'inst', index: instOffset };
    this.onModeChange(this.mode, this.activeDef);
    this.emitChange();
    this.render();
    requestAnimationFrame(() => this.fitView());

    if (autoWired) {
      this.onNotify(`Inserted "${title}" & wired I${autoWired.fromInst}:Port ${autoWired.port} → I${autoWired.toInst}`);
    } else {
      this.onNotify(`Added "${title}" into Magic Graph (+${addedDefs} def, +${addedInsts} inst)`);
    }
    return true;
  }

  /**
   * Replace the currently open SpellDef (`this.activeDef`) with a single SpellDef from a preset,
   * preserving all other SpellDefs, Instances, and valid Magic Links in the active graph.
   */
  replaceActiveDefWithPreset(incoming, { title = 'Spell', defIdx = 0 } = {}) {
    if (!this.magic || !incoming?.defs?.length) return false;
    const targetDef = clamp(this.activeDef, 0, this.magic.defs.length - 1);
    const srcIdx = clamp(defIdx, 0, incoming.defs.length - 1);
    const srcDef = incoming.defs[srcIdx];
    if (!srcDef) return false;

    this.pushUndo();
    const copy = clone(srcDef);
    const dLex = copy.lexicon ?? incoming.lexicon;
    if (dLex && dLex !== this.magic.lexicon) copy.lexicon = dLex;
    else delete copy.lexicon;

    this.magic.defs[targetDef] = copy;

    // Prune any Magic links referencing ports that no longer exist on this replaced SpellDef
    const validPorts = new Set(copy.nodes.filter((n) => n.role === 'port').map((n) => n.port));
    const instsUsing = new Set(this.magic.instances.map((x, i) => (x.spell === targetDef ? i : -1)).filter((i) => i >= 0));
    this.magic.links = this.magic.links.filter((l) => !instsUsing.has(l.from.instance) || validPorts.has(l.from.port));

    // Reset node positions for this def so the loaded Flow DAG lays out cleanly
    for (const key of [...this.positions.keys()]) {
      if (key.startsWith(`s:${targetDef}:`)) this.positions.delete(key);
    }
    this.mode = 'spell';
    this.activeDef = targetDef;
    this.selection = null;
    this.layoutSpell(targetDef, true);
    this.onModeChange(this.mode, this.activeDef);
    this.emitChange();
    this.render();
    requestAnimationFrame(() => this.fitView());

    const multiNote = incoming.defs.length > 1 ? ` (Def #${srcIdx} of ${incoming.defs.length}; use '+ Add to Graph' for all)` : '';
    this.onNotify(`Loaded "${title}" into Def #${targetDef}${multiNote}`);
    return true;
  }

  // ---- Topological Connect (handles arbitrary acyclic direction smoothly!) ----

  connectSpellWire(fromMeta, toIdx) {
    const def = this.magic?.defs[this.activeDef];
    if (!def) return;
    if (fromMeta.kind === 'entry') {
      this.pushUndo();
      def.entry[toIdx] = r3(Math.max(0.25, def.entry[toIdx] || 0.5));
      this.normalizeEntryWeights(def.entry);
      this.selection = { kind: 'entry', to: toIdx };
      this.emitChange();
      this.render();
      return;
    }
    const fromIdx = fromMeta.nodeIdx;
    const event = fromMeta.event;
    if (fromIdx === toIdx) {
      this.onNotify('Cannot wire a node to itself (DAG must be acyclic).');
      return;
    }
    if (!isDriver(def.nodes[fromIdx]?.role) || isDriver(def.nodes[toIdx]?.role)) {
      this.onNotify('Single-stage Spell edges go from Driver (propagate/gate) → Leaf only. Chain drivers in Magic Graph!');
      return;
    }
    // Check if adding fromIdx -> toIdx creates a cycle
    const n = def.nodes.length;
    const adj = Array.from({ length: n }, () => []);
    for (const e of def.edges) adj[e.from].push(e.to);
    adj[fromIdx].push(toIdx);

    const indeg = Array(n).fill(0);
    for (let u = 0; u < n; u++) for (const v of adj[u]) indeg[v]++;
    const q = [];
    for (let i = 0; i < n; i++) if (indeg[i] === 0) q.push(i);
    const order = [];
    while (q.length) {
      const u = q.shift();
      order.push(u);
      for (const v of adj[u]) {
        indeg[v]--;
        if (indeg[v] === 0) q.push(v);
      }
    }
    if (order.length < n) {
      this.onNotify('Cycle blocked: OGMR Spell Flow DAGs must be acyclic!');
      return;
    }

    this.pushUndo();
    const existing = def.edges.find((e) => e.from === fromIdx && e.event === event && e.to === toIdx);
    if (!existing) {
      const usedOut = def.edges.filter((e) => e.from === fromIdx).reduce((s, e) => s + e.weight, 0);
      const w = usedOut < 0.95 ? r3(Math.min(1, 1 - usedOut)) : 0.5;
      def.edges.push({ from: fromIdx, event, to: toIdx, weight: w });
      this.capOutgoing(def.edges, fromIdx);
    }

    // If fromIdx > toIdx, transparently re-index nodes in topological order while keeping visual positions!
    if (fromIdx > toIdx) {
      const inv = Array(n);
      order.forEach((oldI, newI) => (inv[oldI] = newI));
      const oldPos = def.nodes.map((_, i) => this.positions.get(this.posKeySpell(this.activeDef, i)));
      def.nodes = order.map((i) => def.nodes[i]);
      def.entry = order.map((i) => def.entry[i] ?? 0);
      def.edges = def.edges.map((e) => ({ ...e, from: inv[e.from], to: inv[e.to] }));
      order.forEach((oldI, newI) => {
        if (oldPos[oldI]) this.positions.set(this.posKeySpell(this.activeDef, newI), oldPos[oldI]);
      });
      this.selection = { kind: 'edge', from: inv[fromIdx], event, to: inv[toIdx] };
    } else {
      this.selection = { kind: 'edge', from: fromIdx, event, to: toIdx };
    }

    this.emitChange();
    this.render();
  }

  connectMagicWire(fromMeta, toInst) {
    const m = this.magic;
    if (!m) return;
    if (fromMeta.kind === 'mEntry') {
      this.pushUndo();
      m.entry[toInst] = r3(Math.max(0.25, m.entry[toInst] || 0.5));
      this.normalizeEntryWeights(m.entry);
      this.selection = { kind: 'mEntry', to: toInst };
      this.emitChange();
      this.render();
      return;
    }
    const fromInst = fromMeta.instIdx;
    const port = fromMeta.port;
    if (fromInst === toInst) {
      this.onNotify('Cannot link an instance to itself.');
      return;
    }
    const n = m.instances.length;
    const adj = Array.from({ length: n }, () => []);
    for (const l of m.links) adj[l.from.instance].push(l.to);
    adj[fromInst].push(toInst);
    const indeg = Array(n).fill(0);
    for (let u = 0; u < n; u++) for (const v of adj[u]) indeg[v]++;
    const q = [];
    for (let i = 0; i < n; i++) if (indeg[i] === 0) q.push(i);
    const order = [];
    while (q.length) {
      const u = q.shift();
      order.push(u);
      for (const v of adj[u]) {
        indeg[v]--;
        if (indeg[v] === 0) q.push(v);
      }
    }
    if (order.length < n) {
      this.onNotify('Cycle blocked: OGMR Magic graphs must be acyclic!');
      return;
    }

    this.pushUndo();
    const exists = m.links.find((l) => l.from.instance === fromInst && l.from.port === port && l.to === toInst);
    if (!exists) {
      const used = m.links.filter((l) => l.from.instance === fromInst && l.from.port === port).reduce((s, l) => s + l.weight, 0);
      m.links.push({ from: { instance: fromInst, port }, to: toInst, weight: used < 0.95 ? r3(1 - used) : 0.5 });
      const same = m.links.filter((l) => l.from.instance === fromInst && l.from.port === port);
      const sum = same.reduce((s, l) => s + l.weight, 0);
      if (sum > 1 + 1e-6) same.forEach((l) => (l.weight = r3(l.weight / sum)));
    }

    if (fromInst > toInst) {
      const inv = Array(n);
      order.forEach((oldI, newI) => (inv[oldI] = newI));
      const oldPos = m.instances.map((_, i) => this.positions.get(this.posKeyMagic(i)));
      m.instances = order.map((i) => m.instances[i]);
      m.entry = order.map((i) => m.entry[i] ?? 0);
      m.links = m.links.map((l) => ({ ...l, from: { instance: inv[l.from.instance], port: l.from.port }, to: inv[l.to] }));
      order.forEach((oldI, newI) => {
        if (oldPos[oldI]) this.positions.set(this.posKeyMagic(newI), oldPos[oldI]);
      });
      this.selection = { kind: 'link', fromInst: inv[fromInst], port, to: inv[toInst] };
    } else {
      this.selection = { kind: 'link', fromInst, port, to: toInst };
    }
    this.emitChange();
    this.render();
  }

  normalizeEntryWeights(arr) {
    const s = arr.reduce((a, b) => a + Math.max(0, b || 0), 0);
    if (s > 1 + 1e-6) {
      for (let i = 0; i < arr.length; i++) arr[i] = r3((arr[i] || 0) / s);
    }
  }

  capOutgoing(edges, fromIdx) {
    const out = edges.filter((e) => e.from === fromIdx);
    const s = out.reduce((a, e) => a + e.weight, 0);
    if (s > 1 + 1e-6) out.forEach((e) => (e.weight = r3(e.weight / s)));
  }

  deleteSelected() {
    if (!this.selection || !this.magic) return;
    const sel = this.selection;
    if (sel.kind === 'node') return this.deleteSpellNode(sel.index);
    if (sel.kind === 'inst') return this.deleteMagicInstance(sel.index);
    if (sel.kind === 'entry') {
      this.pushUndo();
      this.magic.defs[this.activeDef].entry[sel.to] = 0;
      this.selection = null;
      this.emitChange();
      this.render();
    } else if (sel.kind === 'edge') {
      this.pushUndo();
      const def = this.magic.defs[this.activeDef];
      def.edges = def.edges.filter((e) => !(e.from === sel.from && e.event === sel.event && e.to === sel.to));
      this.selection = null;
      this.emitChange();
      this.render();
    } else if (sel.kind === 'mEntry') {
      this.pushUndo();
      this.magic.entry[sel.to] = 0;
      this.selection = null;
      this.emitChange();
      this.render();
    } else if (sel.kind === 'link') {
      this.pushUndo();
      this.magic.links = this.magic.links.filter((l) => !(l.from.instance === sel.fromInst && l.from.port === sel.port && l.to === sel.to));
      this.selection = null;
      this.emitChange();
      this.render();
    }
  }

  // ---- Rendering ----

  render() {
    if (!this.magic || !this.schema) return;
    this.ensurePositions();
    this.applyTransform();
    this.renderToolbar();
    if (this.mode === 'spell') this.renderSpellNodes();
    else this.renderMagicNodes();
    this.renderWires();
    this.renderInspector();
  }

  renderToolbar() {
    // Def pills
    const defCounts = this.magic.defs.map((_, d) => this.magic.instances.filter((x) => x.spell === d).length);
    this.defPillsEl.innerHTML = this.magic.defs
      .map((d, i) => {
        const lexShort = (d.lexicon ?? this.magic.lexicon).split('.').at(-1);
        return `<button class="def-pill ${this.mode === 'spell' && this.activeDef === i ? 'active' : ''}" data-def="${i}" title="Edit SpellDef #${i} (${defCounts[i]} instance(s))">Def ${i} <span style="opacity:.65">(${lexShort}${defCounts[i] > 1 ? ` ×${defCounts[i]}` : ''})</span></button>`;
      })
      .join('');
    for (const b of this.defPillsEl.querySelectorAll('.def-pill')) {
      b.onclick = () => this.setMode('spell', Number(b.dataset.def));
    }

    // Lexicon dropdown visibility
    this.lexSelectEl.style.display = this.mode === 'spell' ? '' : 'none';
    if (this.mode === 'spell') {
      const def = this.magic.defs[this.activeDef];
      this.lexSelectEl.value = def?.lexicon ?? this.magic.lexicon;
    }

    // Add bar
    if (this.mode === 'spell') {
      const def = this.magic.defs[this.activeDef];
      const drivers = (def?.nodes ?? []).filter((n) => isDriver(n.role)).length;
      const leaves = (def?.nodes.length ?? 0) - drivers;
      const disDrv = drivers >= SPELL_DRIVERS ? 'disabled' : '';
      const disLeaf = leaves >= SPELL_LEAVES ? 'disabled' : '';
      this.addbarEl.innerHTML = `
        <span style="color:var(--muted)">Add:</span>
        <button class="btn-sm" data-add="emit" ${disLeaf} style="border-color:rgba(245,158,11,.5)">+ Emit</button>
        <button class="btn-sm" data-add="modulate" ${disLeaf} style="border-color:rgba(168,85,247,.5)">+ Modulate</button>
        <button class="btn-sm" data-add="propagate" ${disDrv} title="${disDrv ? '1 driver max per Spell — chain stages in Magic Graph' : 'Add propagate driver (max 1 per Spell)'}" style="border-color:rgba(56,189,248,.5)">+ Propagate</button>
        <button class="btn-sm" data-add="gate" ${disDrv} title="${disDrv ? '1 driver max per Spell — chain stages in Magic Graph' : 'Add gate driver (max 1 per Spell)'}" style="border-color:rgba(16,185,129,.5)">+ Gate</button>
        <button class="btn-sm" data-add="port" ${disLeaf} style="border-color:rgba(236,72,153,.5)">+ Port</button>
        <button class="btn-sm btn-warn" id="bp-load-def-preset" title="Load any single Spell preset into Def #${this.activeDef} without replacing the rest of the Magic">⇄ Load Spell → Def #${this.activeDef}</button>
        <button class="btn-sm btn-ok" id="bp-append-preset-from-spell" title="Insert a Spell preset as a new Instance in the current Magic Graph">+ Add Spell to Graph</button>
        <span class="node-counter ${drivers >= SPELL_DRIVERS && leaves >= SPELL_LEAVES ? 'full' : ''}">${drivers}/${SPELL_DRIVERS} drv · ${leaves}/${SPELL_LEAVES} leaf</span>
      `;
      for (const b of this.addbarEl.querySelectorAll('[data-add]')) {
        b.onclick = () => this.addSpellNode(b.dataset.add);
      }
      this.addbarEl.querySelector('#bp-load-def-preset').onclick = () => {
        this.onOpenPresetPicker({ mode: 'replace-def', defIdx: this.activeDef });
      };
      this.addbarEl.querySelector('#bp-append-preset-from-spell').onclick = () => {
        this.onOpenPresetPicker({ mode: 'append' });
      };
    } else {
      const defsOpts = this.magic.defs.map((_, i) => `<option value="${i}">Def #${i}</option>`).join('');
      this.addbarEl.innerHTML = `
        <button class="btn-sm btn-ok" id="bp-insert-spell-preset" title="Pick any Noita/OGMR Spell preset and insert it into this Magic Graph (auto-wires to selected Port!)">+ Insert Spell…</button>
        <button class="btn-sm btn-accent" id="bp-add-inst-new">+ Blank Instance</button>
        <span style="color:var(--muted);margin-left:3px">Share:</span>
        <select id="bp-reuse-def" style="font-size:11px;padding:2px 5px">${defsOpts}</select>
        <button class="btn-sm" id="bp-add-inst-reuse" style="border-color:rgba(99,102,241,.6)">+ Instantiate</button>
        <span class="node-counter">${this.magic.instances.length} inst · ${this.magic.defs.length} def · ${this.magic.links.length} link</span>
      `;
      this.addbarEl.querySelector('#bp-insert-spell-preset').onclick = () => {
        this.onOpenPresetPicker({ mode: 'append' });
      };
      this.addbarEl.querySelector('#bp-add-inst-new').onclick = () => this.addMagicInstance(null);
      this.addbarEl.querySelector('#bp-add-inst-reuse').onclick = () => {
        const d = Number(this.addbarEl.querySelector('#bp-reuse-def').value);
        this.addMagicInstance(d);
      };
    }
  }

  summarizeNode(n) {
    const scopeTxt = n.scope ? `<span class="bp-tag">${shortName(n.scope.concept)}${Object.entries(n.scope.args ?? {}).slice(0, 2).map(([k, v]) => ` ${k}=${r3(v)}`).join('')}</span>` : '';
    if (n.role === 'emit') {
      const chs = n.channels.map((c) => `<span class="bp-tag" style="border-color:${conceptColor(c.concept, c.value)}">${c.value < 0 ? '−' : ''}${shortName(c.concept)} ${Math.round(c.weight * 100)}%</span>`).join('');
      const dur = n.duration > 0.001 ? `${r3(n.duration)}s` : 'instant';
      return `<div class="bp-summary">${dur}${n.onset > 0 ? ` · +${r3(n.onset)}s` : ''}${n.aspects?.length ? ` · ${n.aspects.length} aspect(s)` : ''}</div><div class="bp-tags">${scopeTxt}${chs || '<span class="muted">no channels</span>'}</div>`;
    }
    if (n.role === 'modulate') {
      const chs = n.channels.map((c) => `<span class="bp-tag" style="border-color:${conceptColor(c.concept)}">${shortName(c.concept)} ${c.value >= 0 ? '+' : ''}${r3(c.value)}</span>`).join('');
      return `<div class="bp-summary">${r3(n.duration)}s${n.onset > 0 ? ` · +${r3(n.onset)}s` : ''}</div><div class="bp-tags">${scopeTxt}${chs}</div>`;
    }
    if (n.role === 'propagate') {
      const mods = (n.modifiers ?? []).slice(0, 3).map((m) => `<span class="bp-tag">${shortName(m.concept)} ${r3(m.value)}</span>`).join('');
      return `<div class="bp-summary">${r3(n.duration)}s · ×${r3(n.count)} · hit ${Math.round(n.perContact * 100)}%</div><div class="bp-tags">${scopeTxt}${mods}</div>`;
    }
    if (n.role === 'gate') {
      const trig = n.trigger === 'sense' ? `sense ${shortName(n.sensor) || 'none'} ${n.polarity > 0 ? '>' : '<'} ${r3(n.threshold)}` : `every ${r3(n.cooldown)}s`;
      return `<div class="bp-summary">${r3(n.duration)}s · ${trig}</div><div class="bp-tags">${scopeTxt}</div>`;
    }
    return `<div class="bp-summary">Relays flux out to Magic Link <b>Port ${n.port}</b></div>`;
  }

  renderSpellNodes() {
    const def = this.magic.defs[this.activeDef];
    if (!def) { this.nodesEl.innerHTML = ''; return; }
    const html = [];

    // Entry source card
    const ePos = this.positions.get(this.posKeySpell(this.activeDef, 'entry')) ?? { x: 24, y: 120 };
    const eSum = def.entry.reduce((s, w) => s + (w || 0), 0);
    html.push(`
      <div class="bp-node entry-node role-entry" data-entry-card="1" style="left:${ePos.x}px;top:${ePos.y}px">
        <div class="bp-node-head"><span>ENTRY FLUX</span><span class="idx">${Math.round(eSum * 100)}%</span></div>
        <div class="bp-node-body">
          <div class="bp-summary">Initial spell budget entry</div>
          <div class="bp-pins-row">
            <div class="bp-pins-col out">
              <div class="bp-pin out ev-entry" data-out-pin="entry" data-kind="entry"><span>entry</span><span class="dot"></span></div>
            </div>
          </div>
        </div>
      </div>
    `);

    def.nodes.forEach((n, i) => {
      const pos = this.positions.get(this.posKeySpell(this.activeDef, i)) ?? { x: 260 + i * 230, y: 120 };
      const sel = this.selection?.kind === 'node' && this.selection.index === i;
      const st = this.plan?.nodeStatus?.[`${this.activeDef}:${i}`];
      let outPins = '';
      if (n.role === 'propagate') {
        outPins = EVENTS.map((ev) => `<div class="bp-pin out ev-${ev}" data-out-pin="n:${i}:${ev}" data-kind="node" data-node="${i}" data-event="${ev}"><span>${ev}</span><span class="dot"></span></div>`).join('');
      } else if (n.role === 'gate') {
        outPins = `<div class="bp-pin out ev-start" data-out-pin="n:${i}:start" data-kind="node" data-node="${i}" data-event="start"><span>fire</span><span class="dot"></span></div>`;
      }
      html.push(`
        <div class="bp-node role-${n.role} ${sel ? 'selected' : ''}" data-node-idx="${i}" style="left:${pos.x}px;top:${pos.y}px">
          <div class="bp-node-head">
            <span class="idx">#${i}</span>
            <span>${n.role.toUpperCase()}</span>
            ${st ? `<span class="st badge ${st.status}">${st.label}</span>` : '<span class="st"></span>'}
          </div>
          <div class="bp-node-body">
            ${this.summarizeNode(n)}
            <div class="bp-pins-row">
              <div class="bp-pins-col">
                <div class="bp-pin in" data-in-pin="in:${i}" data-node="${i}"><span class="dot"></span><span>in</span></div>
              </div>
              <div class="bp-pins-col out">${outPins}</div>
            </div>
          </div>
        </div>
      `);
    });

    this.nodesEl.innerHTML = html.join('');
    this.bindNodeCards();
  }

  renderMagicNodes() {
    const m = this.magic;
    const html = [];
    const ePos = this.positions.get(this.posKeyMagic('entry')) ?? { x: 24, y: 120 };
    const eSum = m.entry.reduce((s, w) => s + (w || 0), 0);
    html.push(`
      <div class="bp-node entry-node role-entry" data-entry-card="1" style="left:${ePos.x}px;top:${ePos.y}px">
        <div class="bp-node-head"><span>CAST BUDGET</span><span class="idx">${Math.round(eSum * 100)}%</span></div>
        <div class="bp-node-body">
          <div class="bp-summary">Magic entry allocation</div>
          <div class="bp-pins-row">
            <div class="bp-pins-col out">
              <div class="bp-pin out ev-entry" data-out-pin="mEntry" data-kind="mEntry"><span>entry</span><span class="dot"></span></div>
            </div>
          </div>
        </div>
      </div>
    `);

    const defUseCount = m.defs.map((_, d) => m.instances.filter((x) => x.spell === d).length);
    m.instances.forEach((inst, i) => {
      const def = m.defs[inst.spell];
      const pos = this.positions.get(this.posKeyMagic(i)) ?? { x: 260 + i * 260, y: 120 };
      const sel = this.selection?.kind === 'inst' && this.selection.index === i;
      const lexName = (def?.lexicon ?? m.lexicon).split('.').at(-1);
      const roles = (def?.nodes ?? []).map((n) => n.role).join(' → ');
      const ports = (def?.nodes ?? []).filter((n) => n.role === 'port').map((n) => n.port);
      const shared = defUseCount[inst.spell] > 1;

      const outPins = ports.map((p) =>
        `<div class="bp-pin out ev-port" data-out-pin="m:${i}:${p}" data-kind="inst" data-inst="${i}" data-port="${p}"><span>port ${p}</span><span class="dot"></span></div>`,
      ).join('');

      html.push(`
        <div class="bp-node inst-node role-inst ${sel ? 'selected' : ''}" data-inst-idx="${i}" style="left:${pos.x}px;top:${pos.y}px">
          <div class="bp-node-head">
            <span class="idx">I${i}</span>
            <span>Def #${inst.spell}</span>
            <span class="st badge ${inst.join === 'all' ? 'bridge' : 'ok'}">${inst.join === 'all' ? `ALL (${r3(inst.window)}s)` : 'EACH'}</span>
          </div>
          <div class="bp-node-body">
            <div class="bp-tags">
              <span class="bp-tag">${lexName}</span>
              ${shared ? `<span class="bp-tag" style="border-color:#818cf8;color:#c7d2fe">shared ×${defUseCount[inst.spell]}</span>` : ''}
              <span class="bp-tag">${def?.nodes.length ?? 0} nodes</span>
            </div>
            <div class="bp-summary">${roles || '<span class="muted">empty def</span>'}</div>
            <div style="display:flex;justify-content:flex-end">
              <button class="btn-sm btn-accent" data-dive-def="${inst.spell}" style="font-size:10px;padding:1px 6px">Edit SpellDef #${inst.spell} ▸</button>
            </div>
            <div class="bp-pins-row">
              <div class="bp-pins-col">
                <div class="bp-pin in" data-in-pin="min:${i}" data-inst="${i}"><span class="dot"></span><span>flux in</span></div>
              </div>
              <div class="bp-pins-col out">${outPins}</div>
            </div>
          </div>
        </div>
      `);
    });

    this.nodesEl.innerHTML = html.join('');
    this.bindNodeCards();
  }

  pinWorldCenter(selector) {
    const el = this.nodesEl.querySelector(selector);
    if (!el) return null;
    const dot = el.querySelector('.dot') ?? el;
    const r = dot.getBoundingClientRect();
    return this.screenToWorld(r.left + r.width / 2, r.top + r.height / 2);
  }

  bezierD(x1, y1, x2, y2) {
    const dx = Math.max(48, Math.abs(x2 - x1) * 0.52);
    return `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
  }

  renderWires() {
    if (!this.magic) return;
    const wires = [];

    if (this.mode === 'spell') {
      const def = this.magic.defs[this.activeDef];
      if (def) {
        def.entry.forEach((w, to) => {
          if (!(w > 1e-6)) return;
          const a = this.pinWorldCenter('[data-out-pin="entry"]');
          const b = this.pinWorldCenter(`[data-in-pin="in:${to}"]`);
          if (a && b) {
            wires.push({
              a, b, color: EVENT_COLOR.entry, label: `${Math.round(w * 100)}%`,
              sel: this.selection?.kind === 'entry' && this.selection.to === to,
              meta: { kind: 'entry', to },
            });
          }
        });
        for (const e of def.edges) {
          const a = this.pinWorldCenter(`[data-out-pin="n:${e.from}:${e.event}"]`);
          const b = this.pinWorldCenter(`[data-in-pin="in:${e.to}"]`);
          if (a && b) {
            wires.push({
              a, b, color: EVENT_COLOR[e.event] ?? '#94a3b8', label: `${Math.round(e.weight * 100)}%`,
              sel: this.selection?.kind === 'edge' && this.selection.from === e.from && this.selection.event === e.event && this.selection.to === e.to,
              meta: { kind: 'edge', from: e.from, event: e.event, to: e.to },
            });
          }
        }
      }
    } else {
      this.magic.entry.forEach((w, to) => {
        if (!(w > 1e-6)) return;
        const a = this.pinWorldCenter('[data-out-pin="mEntry"]');
        const b = this.pinWorldCenter(`[data-in-pin="min:${to}"]`);
        if (a && b) {
          wires.push({
            a, b, color: EVENT_COLOR.entry, label: `${Math.round(w * 100)}%`,
            sel: this.selection?.kind === 'mEntry' && this.selection.to === to,
            meta: { kind: 'mEntry', to },
          });
        }
      });
      for (const l of this.magic.links) {
        const a = this.pinWorldCenter(`[data-out-pin="m:${l.from.instance}:${l.from.port}"]`);
        const b = this.pinWorldCenter(`[data-in-pin="min:${l.to}"]`);
        if (a && b) {
          wires.push({
            a, b, color: EVENT_COLOR.port, label: `${Math.round(l.weight * 100)}%`,
            sel: this.selection?.kind === 'link' && this.selection.fromInst === l.from.instance && this.selection.port === l.from.port && this.selection.to === l.to,
            meta: { kind: 'link', fromInst: l.from.instance, port: l.from.port, to: l.to },
          });
        }
      }
    }

    const parts = wires.map((w, idx) => {
      const d = this.bezierD(w.a.x, w.a.y, w.b.x, w.b.y);
      const mx = (w.a.x + w.b.x) / 2;
      const my = (w.a.y + w.b.y) / 2;
      return `
        <path class="bp-wire-hit" d="${d}" data-wire-idx="${idx}" />
        <path class="bp-wire ${w.sel ? 'selected' : ''}" d="${d}" stroke="${w.color}" />
        <g class="bp-wire-pill" data-wire-idx="${idx}" transform="translate(${mx},${my})">
          <rect x="-17" y="-9" width="34" height="18" rx="9" fill="#0d131f" stroke="${w.sel ? '#facc15' : w.color}" stroke-width="1.2" />
          <text text-anchor="middle" y="3.5" fill="#e6edf3" font-size="9.5" font-weight="600">${w.label}</text>
        </g>
      `;
    });

    if (this.wireDrag) {
      const d = this.bezierD(this.wireDrag.x1, this.wireDrag.y1, this.wireDrag.x2, this.wireDrag.y2);
      parts.push(`<path class="bp-wire-draft" d="${d}" />`);
    }

    this.wiresSvg.innerHTML = parts.join('');
    for (const el of this.wiresSvg.querySelectorAll('[data-wire-idx]')) {
      el.addEventListener('mousedown', (ev) => {
        ev.stopPropagation();
        const w = wires[Number(el.dataset.wireIdx)];
        if (w) {
          this.selection = w.meta;
          this.render();
        }
      });
    }
  }

  // ---- Node & Viewport Interaction ----

  bindNodeCards() {
    for (const card of this.nodesEl.querySelectorAll('.bp-node')) {
      const head = card.querySelector('.bp-node-head');
      const isEntry = card.dataset.entryCard === '1';
      const nodeIdx = card.dataset.nodeIdx !== undefined ? Number(card.dataset.nodeIdx) : null;
      const instIdx = card.dataset.instIdx !== undefined ? Number(card.dataset.instIdx) : null;

      card.addEventListener('mousedown', (ev) => {
        if (ev.target.closest('.bp-pin') || ev.target.closest('button')) return;
        ev.stopPropagation();
        if (nodeIdx !== null && !(this.selection?.kind === 'node' && this.selection.index === nodeIdx)) {
          this.selection = { kind: 'node', index: nodeIdx };
          this.render();
        } else if (instIdx !== null && !(this.selection?.kind === 'inst' && this.selection.index === instIdx)) {
          this.selection = { kind: 'inst', index: instIdx };
          this.render();
        }
      });

      if (instIdx !== null) {
        card.addEventListener('dblclick', (ev) => {
          if (ev.target.closest('.bp-pin')) return;
          this.setMode('spell', this.magic.instances[instIdx].spell);
        });
      }

      head.addEventListener('mousedown', (ev) => {
        if (ev.button !== 0) return;
        ev.stopPropagation();
        const key = isEntry
          ? (this.mode === 'spell' ? this.posKeySpell(this.activeDef, 'entry') : this.posKeyMagic('entry'))
          : nodeIdx !== null ? this.posKeySpell(this.activeDef, nodeIdx) : this.posKeyMagic(instIdx);
        const startPos = this.positions.get(key) ?? { x: parseFloat(card.style.left) || 0, y: parseFloat(card.style.top) || 0 };
        const startWorld = this.screenToWorld(ev.clientX, ev.clientY);
        this.draggingNode = { key, card, startPos, startWorld };
      });
    }

    for (const btn of this.nodesEl.querySelectorAll('[data-dive-def]')) {
      btn.onclick = (ev) => {
        ev.stopPropagation();
        this.setMode('spell', Number(btn.dataset.diveDef));
      };
    }

    // Output pins start wire drag
    for (const pin of this.nodesEl.querySelectorAll('[data-out-pin]')) {
      pin.addEventListener('mousedown', (ev) => {
        if (ev.button !== 0) return;
        ev.stopPropagation();
        const kind = pin.dataset.kind;
        const fromMeta =
          kind === 'entry' ? { kind: 'entry' }
          : kind === 'mEntry' ? { kind: 'mEntry' }
          : kind === 'node' ? { kind: 'node', nodeIdx: Number(pin.dataset.node), event: pin.dataset.event }
          : { kind: 'inst', instIdx: Number(pin.dataset.inst), port: Number(pin.dataset.port) };
        const p = this.pinWorldCenter(`[data-out-pin="${pin.dataset.outPin}"]`) ?? this.screenToWorld(ev.clientX, ev.clientY);
        this.wireDrag = { fromMeta, x1: p.x, y1: p.y, x2: p.x, y2: p.y };
        this.renderWires();
      });
    }
  }

  bindViewportEvents() {
    this.viewport.addEventListener('mousedown', (ev) => {
      this.closeCtxMenu();
      if (ev.button === 1 || (ev.button === 0 && !ev.target.closest('.bp-node') && !ev.target.closest('.bp-wire-pill'))) {
        if (ev.button === 0 && !ev.target.closest('.bp-node') && !ev.target.closest('.bp-wire-pill') && !ev.target.closest('.bp-wire-hit')) {
          this.selection = null;
          this.renderInspector();
          this.renderWires();
          for (const el of this.nodesEl.querySelectorAll('.bp-node.selected')) el.classList.remove('selected');
        }
        const v = this.getView();
        this.panning = { startX: ev.clientX, startY: ev.clientY, tx: v.tx, ty: v.ty };
        this.viewport.classList.add('panning');
      }
    });

    window.addEventListener('mousemove', (ev) => {
      if (this.draggingNode) {
        const w = this.screenToWorld(ev.clientX, ev.clientY);
        const nx = Math.round(this.draggingNode.startPos.x + (w.x - this.draggingNode.startWorld.x));
        const ny = Math.round(this.draggingNode.startPos.y + (w.y - this.draggingNode.startWorld.y));
        this.positions.set(this.draggingNode.key, { x: nx, y: ny });
        this.draggingNode.card.style.left = `${nx}px`;
        this.draggingNode.card.style.top = `${ny}px`;
        this.renderWires();
      } else if (this.panning) {
        const v = this.getView();
        v.tx = this.panning.tx + (ev.clientX - this.panning.startX);
        v.ty = this.panning.ty + (ev.clientY - this.panning.startY);
        this.applyTransform();
      } else if (this.wireDrag) {
        const w = this.screenToWorld(ev.clientX, ev.clientY);
        this.wireDrag.x2 = w.x;
        this.wireDrag.y2 = w.y;
        this.renderWires();
      }
    });

    window.addEventListener('mouseup', (ev) => {
      if (this.draggingNode) {
        this.draggingNode = null;
      }
      if (this.panning) {
        this.panning = null;
        this.viewport.classList.remove('panning');
      }
      if (this.wireDrag) {
        const drag = this.wireDrag;
        this.wireDrag = null;
        const targetPin = document.elementFromPoint(ev.clientX, ev.clientY)?.closest('[data-in-pin]');
        const targetCard = !targetPin ? document.elementFromPoint(ev.clientX, ev.clientY)?.closest('.bp-node[data-node-idx], .bp-node[data-inst-idx]') : null;
        if (this.mode === 'spell') {
          const toIdx = targetPin ? Number(targetPin.dataset.node) : targetCard?.dataset.nodeIdx !== undefined ? Number(targetCard.dataset.nodeIdx) : null;
          if (toIdx !== null) this.connectSpellWire(drag.fromMeta, toIdx);
          else this.renderWires();
        } else {
          const toInst = targetPin ? Number(targetPin.dataset.inst) : targetCard?.dataset.instIdx !== undefined ? Number(targetCard.dataset.instIdx) : null;
          if (toInst !== null) this.connectMagicWire(drag.fromMeta, toInst);
          else this.renderWires();
        }
      }
    });

    this.viewport.addEventListener('wheel', (ev) => {
      ev.preventDefault();
      const v = this.getView();
      const rect = this.viewport.getBoundingClientRect();
      const mx = ev.clientX - rect.left;
      const my = ev.clientY - rect.top;
      const factor = ev.deltaY < 0 ? 1.12 : 0.89;
      const next = clamp(v.scale * factor, 0.3, 2.0);
      v.tx = mx - ((mx - v.tx) / v.scale) * next;
      v.ty = my - ((my - v.ty) / v.scale) * next;
      v.scale = next;
      this.applyTransform();
    }, { passive: false });

    // Right-click Blender-style Add Node menu
    this.viewport.addEventListener('contextmenu', (ev) => {
      ev.preventDefault();
      const worldPos = this.screenToWorld(ev.clientX, ev.clientY);
      this.openCtxMenu(ev.clientX, ev.clientY, worldPos);
    });
    window.addEventListener('click', (ev) => {
      if (!ev.target.closest('.ctx-menu')) this.closeCtxMenu();
    });

    // Keyboard shortcuts inside editor
    window.addEventListener('keydown', (ev) => {
      if (ev.target.matches('input, select, textarea')) return;
      if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'z') {
        ev.preventDefault();
        this.undo();
      } else if (ev.key === 'Delete' || ev.key === 'Backspace') {
        if (this.selection) {
          ev.preventDefault();
          this.deleteSelected();
        }
      }
    });
  }

  openCtxMenu(cx, cy, worldPos) {
    const m = this.ctxMenuEl;
    if (this.mode === 'spell') {
      const nodes = this.magic?.defs[this.activeDef]?.nodes ?? [];
      const drivers = nodes.filter((n) => isDriver(n.role)).length;
      const leaves = nodes.length - drivers;
      const fullDrv = drivers >= SPELL_DRIVERS;
      const fullLeaf = leaves >= SPELL_LEAVES;
      m.innerHTML = `
        <div class="ctx-head">Atomic Spell (${drivers}/${SPELL_DRIVERS} drv · ${leaves}/${SPELL_LEAVES} leaf)</div>
        <button class="ctx-item" data-r="emit" ${fullLeaf ? 'disabled' : ''}><span class="ctx-dot" style="background:var(--role-emit)"></span>Emit (Signal)</button>
        <button class="ctx-item" data-r="modulate" ${fullLeaf ? 'disabled' : ''}><span class="ctx-dot" style="background:var(--role-modulate)"></span>Modulate (Field)</button>
        <button class="ctx-item" data-r="propagate" ${fullDrv ? 'disabled' : ''}><span class="ctx-dot" style="background:var(--role-propagate)"></span>Propagate (Driver)</button>
        <button class="ctx-item" data-r="gate" ${fullDrv ? 'disabled' : ''}><span class="ctx-dot" style="background:var(--role-gate)"></span>Gate (Driver)</button>
        <button class="ctx-item" data-r="port" ${fullLeaf ? 'disabled' : ''}><span class="ctx-dot" style="background:var(--role-port)"></span>Port (Magic Output)</button>
        <div class="ctx-head" style="margin-top:4px;border-top:1px solid var(--line);padding-top:5px">Presets</div>
        <button class="ctx-item" data-preset="replace-def"><span class="ctx-dot" style="background:#f59e0b"></span>Load Spell Preset into Def #${this.activeDef}…</button>
        <button class="ctx-item" data-preset="append"><span class="ctx-dot" style="background:#10b981"></span>Insert Spell into Magic Graph…</button>
      `;
      for (const b of m.querySelectorAll('[data-r]')) {
        b.onclick = () => { this.closeCtxMenu(); this.addSpellNode(b.dataset.r, worldPos); };
      }
      m.querySelector('[data-preset="replace-def"]').onclick = () => {
        this.closeCtxMenu();
        this.onOpenPresetPicker({ mode: 'replace-def', defIdx: this.activeDef });
      };
      m.querySelector('[data-preset="append"]').onclick = () => {
        this.closeCtxMenu();
        this.onOpenPresetPicker({ mode: 'append' });
      };
    } else {
      m.innerHTML = `
        <div class="ctx-head">Add Magic Instance</div>
        <button class="ctx-item" data-a="preset"><span class="ctx-dot" style="background:#10b981"></span>Insert Spell Preset here…</button>
        <button class="ctx-item" data-a="new"><span class="ctx-dot" style="background:var(--role-inst)"></span>Blank Instance (New Def)</button>
        ${this.magic.defs.map((_, d) => `<button class="ctx-item" data-reuse="${d}"><span class="ctx-dot" style="background:#818cf8"></span>Instantiate Def #${d}</button>`).join('')}
      `;
      m.querySelector('[data-a="preset"]').onclick = () => {
        this.closeCtxMenu();
        this.onOpenPresetPicker({ mode: 'append', atPos: worldPos });
      };
      m.querySelector('[data-a="new"]').onclick = () => { this.closeCtxMenu(); this.addMagicInstance(null, worldPos); };
      for (const b of m.querySelectorAll('[data-reuse]')) {
        b.onclick = () => { this.closeCtxMenu(); this.addMagicInstance(Number(b.dataset.reuse), worldPos); };
      }
    }
    m.style.left = `${Math.min(window.innerWidth - 190, cx)}px`;
    m.style.top = `${Math.min(window.innerHeight - 210, cy)}px`;
    m.classList.add('open');
  }

  closeCtxMenu() {
    this.ctxMenuEl.classList.remove('open');
  }

  // ---- Data-Driven Node / Wire / Instance Inspector ----

  sliderHtml(id, label, val, min, max, step = null, isLog = false) {
    const st = step ?? (max - min <= 2 ? 0.01 : max - min <= 20 ? 0.05 : 0.25);
    if (isLog && min > 0) {
      const lo = Math.log(min);
      const hi = Math.log(max);
      const u = clamp((Math.log(Math.max(min, val)) - lo) / (hi - lo), 0, 1);
      return `
        <div class="field">
          <div class="field-row">
            <span>${label}</span>
            <input type="number" class="field-num" data-num-for="${id}" min="${min}" max="${max}" step="any" value="${r3(val)}">
          </div>
          <input type="range" data-log="1" data-min="${min}" data-max="${max}" data-bind="${id}" min="0" max="1" step="0.005" value="${u}">
        </div>
      `;
    }
    return `
      <div class="field">
        <div class="field-row">
          <span>${label}</span>
          <input type="number" class="field-num" data-num-for="${id}" min="${min}" max="${max}" step="${st}" value="${r3(val)}">
        </div>
        <input type="range" data-bind="${id}" min="${min}" max="${max}" step="${st}" value="${clamp(val, min, max)}">
      </div>
    `;
  }

  bindSlider(container, bindKey, onValue) {
    const el = container.querySelector(`[data-bind="${bindKey}"]`);
    if (!el) return;
    const numEl = container.querySelector(`[data-num-for="${bindKey}"]`);
    const isLog = el.dataset.log === '1';
    const mn = Number(isLog ? el.dataset.min : el.min);
    const mx = Number(isLog ? el.dataset.max : el.max);
    const apply = (v) => {
      v = r3(clamp(v, mn, mx));
      onValue(v);
      this.emitChange();
      if (this.mode === 'spell') this.renderSpellNodes();
      else this.renderMagicNodes();
      this.renderWires();
      return v;
    };
    el.addEventListener('pointerdown', () => this.pushUndo());
    el.addEventListener('input', () => {
      let v = Number(el.value);
      if (isLog) v = Math.exp(Math.log(mn) + v * (Math.log(mx) - Math.log(mn)));
      v = apply(v);
      if (numEl) numEl.value = String(v);
    });
    if (numEl) {
      numEl.addEventListener('change', () => {
        const raw = Number(numEl.value);
        if (!Number.isFinite(raw)) return;
        this.pushUndo();
        const v = apply(raw);
        numEl.value = String(v);
        el.value = isLog ? String(clamp((Math.log(Math.max(mn, v)) - Math.log(mn)) / (Math.log(mx) - Math.log(mn)), 0, 1)) : String(v);
      });
    }
  }

  renderInspector() {
    const el = this.inspectorEl;
    if (!this.magic || !this.schema) { el.innerHTML = ''; return; }
    const sel = this.selection;

    if (!sel) {
      const totalNodes = this.magic.defs.reduce((s, d) => s + d.nodes.length, 0);
      el.innerHTML = `
        <div class="insp-title"><span>Blueprint Overview</span><span class="badge ok">${this.magic.format}</span></div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Structure</span></div>
          <div class="field-row"><span>Default Lexicon</span><span class="field-val">${this.magic.lexicon}</span></div>
          <div class="field-row"><span>SpellDefs</span><span class="field-val">${this.magic.defs.length}</span></div>
          <div class="field-row"><span>Magic Instances</span><span class="field-val">${this.magic.instances.length}</span></div>
          <div class="field-row"><span>Magic Links</span><span class="field-val">${this.magic.links.length}</span></div>
          <div class="field-row"><span>Total Flow Nodes</span><span class="field-val">${totalNodes}</span></div>
        </div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Quick Tips</span></div>
          <div style="font-size:11px;color:var(--muted);line-height:1.5">
            • Click any <b>Node</b> or <b>Wire</b> to edit its parameters.<br>
            • Drag from a colored <b>Output Pin</b> to another node's <b>In Pin</b> to wire.<br>
            • Right-click empty space to add nodes anywhere.<br>
            • Switch to <b>Magic Graph</b> to chain instances, reuse shared <code>SpellDef</code>s, or build <code>join: all</code> barriers.<br>
            • Press <b>Space</b> or click the Game Canvas to cast your edited magic live!
          </div>
        </div>
      `;
      return;
    }

    // ---- Wire Inspectors ----
    if (sel.kind === 'entry' || sel.kind === 'mEntry') {
      const arr = sel.kind === 'entry' ? this.magic.defs[this.activeDef].entry : this.magic.entry;
      const w = arr[sel.to] ?? 0;
      el.innerHTML = `
        <div class="insp-title"><span>Entry Flux Wire → #${sel.to}</span><button class="btn-sm btn-danger" id="insp-del">Disconnect</button></div>
        <div class="insp-sec">
          ${this.sliderHtml('w', 'Entry Share', w, 0.01, 1, 0.01)}
        </div>
      `;
      el.querySelector('#insp-del').onclick = () => this.deleteSelected();
      this.bindSlider(el, 'w', (v) => { arr[sel.to] = v; this.normalizeEntryWeights(arr); });
      return;
    }

    if (sel.kind === 'edge') {
      const def = this.magic.defs[this.activeDef];
      const edge = def.edges.find((e) => e.from === sel.from && e.event === sel.event && e.to === sel.to);
      if (!edge) { this.selection = null; return this.renderInspector(); }
      const fromRole = def.nodes[edge.from]?.role;
      el.innerHTML = `
        <div class="insp-title"><span>Edge #${edge.from} → #${edge.to}</span><button class="btn-sm btn-danger" id="insp-del">Delete</button></div>
        <div class="insp-sec">
          ${fromRole === 'propagate' ? `
            <div class="field">
              <span style="font-size:11px;color:var(--muted)">Trigger Event</span>
              <select id="edge-ev">${EVENTS.map((ev) => `<option value="${ev}" ${ev === edge.event ? 'selected' : ''}>${ev}</option>`).join('')}</select>
            </div>
          ` : ''}
          ${this.sliderHtml('w', 'Flux Share', edge.weight, 0.01, 1, 0.01)}
        </div>
      `;
      el.querySelector('#insp-del').onclick = () => this.deleteSelected();
      const evSel = el.querySelector('#edge-ev');
      if (evSel) {
        evSel.onchange = () => {
          const nextEv = evSel.value;
          const dup = def.edges.find((e) => e !== edge && e.from === edge.from && e.event === nextEv && e.to === edge.to);
          this.pushUndo();
          if (dup) {
            dup.weight = r3(Math.min(1, dup.weight + edge.weight));
            def.edges = def.edges.filter((e) => e !== edge);
            this.capOutgoing(def.edges, dup.from);
            sel.event = nextEv;
          } else {
            edge.event = nextEv;
            sel.event = nextEv;
          }
          this.emitChange();
          this.render();
        };
      }
      this.bindSlider(el, 'w', (v) => { edge.weight = v; this.capOutgoing(def.edges, edge.from); });
      return;
    }

    if (sel.kind === 'link') {
      const l = this.magic.links.find((x) => x.from.instance === sel.fromInst && x.from.port === sel.port && x.to === sel.to);
      if (!l) { this.selection = null; return this.renderInspector(); }
      el.innerHTML = `
        <div class="insp-title"><span>Link I${l.from.instance}:P${l.from.port} → I${l.to}</span><button class="btn-sm btn-danger" id="insp-del">Delete</button></div>
        <div class="insp-sec">${this.sliderHtml('w', 'Link Weight', l.weight, 0.01, 1, 0.01)}</div>
      `;
      el.querySelector('#insp-del').onclick = () => this.deleteSelected();
      this.bindSlider(el, 'w', (v) => {
        l.weight = v;
        const same = this.magic.links.filter((x) => x.from.instance === l.from.instance && x.from.port === l.from.port);
        const sum = same.reduce((s, x) => s + x.weight, 0);
        if (sum > 1 + 1e-6) same.forEach((x) => (x.weight = r3(x.weight / sum)));
      });
      return;
    }

    // ---- Magic Instance Inspector ----
    if (sel.kind === 'inst') {
      const i = sel.index;
      const inst = this.magic.instances[i];
      if (!inst) return;
      const lex = this.lexiconOfDef(inst.spell);
      const winR = lex.ranges.window;
      el.innerHTML = `
        <div class="insp-title"><span>Magic Instance #${i}</span><button class="btn-sm btn-danger" id="insp-del">Delete</button></div>
        <div class="insp-sec">
          <div class="field">
            <span style="font-size:11px;color:var(--muted)">Referenced SpellDef</span>
            <select id="inst-def">${this.magic.defs.map((_, d) => `<option value="${d}" ${d === inst.spell ? 'selected' : ''}>Def #${d} (${(this.magic.defs[d].lexicon ?? this.magic.lexicon).split('.').at(-1)})</option>`).join('')}</select>
          </div>
          <button class="btn-sm btn-accent" id="inst-dive">Edit SpellDef #${inst.spell} Flow DAG ▸</button>
        </div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Synchronisation &amp; Entry</span></div>
          <div class="field">
            <span style="font-size:11px;color:var(--muted)">Join Barrier</span>
            <select id="inst-join">
              <option value="each" ${inst.join === 'each' ? 'selected' : ''}>each (fire on every arrival)</option>
              <option value="all" ${inst.join === 'all' ? 'selected' : ''}>all (pool all incoming links + mergeLoci)</option>
            </select>
          </div>
          ${inst.join === 'all' ? this.sliderHtml('win', 'Join Window', inst.window, winR.min, winR.max, 0.05) : ''}
          ${this.sliderHtml('ent', 'Entry Budget Share', this.magic.entry[i] ?? 0, 0, 1, 0.01)}
        </div>
      `;
      el.querySelector('#insp-del').onclick = () => this.deleteMagicInstance(i);
      el.querySelector('#inst-dive').onclick = () => this.setMode('spell', inst.spell);
      el.querySelector('#inst-def').onchange = (ev) => {
        this.pushUndo();
        inst.spell = Number(ev.target.value);
        this.emitChange();
        this.render();
      };
      el.querySelector('#inst-join').onchange = (ev) => {
        this.pushUndo();
        inst.join = ev.target.value;
        this.emitChange();
        this.render();
      };
      this.bindSlider(el, 'win', (v) => (inst.window = v));
      this.bindSlider(el, 'ent', (v) => { this.magic.entry[i] = v; this.normalizeEntryWeights(this.magic.entry); });
      return;
    }

    // ---- Spell FlowNode Inspector ----
    if (sel.kind === 'node') {
      const idx = sel.index;
      const def = this.magic.defs[this.activeDef];
      const n = def?.nodes[idx];
      if (!n) return;
      const lex = this.lexiconOfDef(this.activeDef);
      const R = lex.ranges;
      const st = this.plan?.nodeStatus?.[`${this.activeDef}:${idx}`];

      let coreHtml = `
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Role</span>
          <select id="node-role">
            ${['emit', 'modulate', 'propagate', 'gate', 'port'].map((r) => `<option value="${r}" ${r === n.role ? 'selected' : ''}>${r}</option>`).join('')}
          </select>
        </div>
        ${this.sliderHtml('onset', 'Onset (delay)', n.onset, R.onset.min, R.onset.max, 0.05)}
      `;

      if (n.role !== 'port') {
        coreHtml += this.sliderHtml('duration', 'Duration', n.duration, R.duration.min, R.duration.max, 0.05);
      }
      if (n.role === 'propagate') {
        coreHtml += this.sliderHtml('count', 'Count', n.count, R.count.min, R.count.max, null, !!R.count.log);
        coreHtml += this.sliderHtml('perContact', 'Per-Contact Reserve', n.perContact, 0.01, 1, null, true);
      }
      if (n.role === 'gate') {
        const thR = n.sensor ? (lex.signals.find((s) => s.ref === n.sensor)?.senseRange ?? R.threshold) : R.threshold;
        coreHtml += `
          <div class="field">
            <span style="font-size:11px;color:var(--muted)">Trigger</span>
            <select id="gate-trig">
              <option value="periodic" ${n.trigger === 'periodic' ? 'selected' : ''}>periodic</option>
              <option value="sense" ${n.trigger === 'sense' ? 'selected' : ''}>sense</option>
            </select>
          </div>
          ${n.trigger === 'sense' ? `
            <div class="field">
              <span style="font-size:11px;color:var(--muted)">Sensor Signal</span>
              <select id="gate-sensor">
                <option value="">(none)</option>
                ${lex.signals.map((s) => `<option value="${s.ref}" ${s.ref === n.sensor ? 'selected' : ''}>${s.name} (${s.ref.split(':')[0]})</option>`).join('')}
              </select>
            </div>
            <div class="field">
              <span style="font-size:11px;color:var(--muted)">Polarity</span>
              <select id="gate-pol">
                <option value="1" ${n.polarity >= 0 ? 'selected' : ''}>above threshold (+1)</option>
                <option value="-1" ${n.polarity < 0 ? 'selected' : ''}>below threshold (-1)</option>
              </select>
            </div>
            ${this.sliderHtml('threshold', 'Sense Threshold', n.threshold, thR.min, thR.max, null, !!thR.log)}
          ` : ''}
          ${this.sliderHtml('cooldown', 'Cooldown', n.cooldown, R.cooldown.min, R.cooldown.max, null, !!R.cooldown.log)}
          ${this.sliderHtml('perFire', 'Per-Fire Share', n.perFire, 0.01, 1, null, true)}
        `;
      }
      if (n.role === 'port') {
        coreHtml += `
          <div class="field">
            <span style="font-size:11px;color:var(--muted)">Port Index (exposed to Magic Graph)</span>
            <input type="number" id="port-num" min="0" max="16" step="1" value="${n.port}">
          </div>
        `;
      }

      // Scope section
      let scopeHtml = '';
      if (n.role !== 'port') {
        const curScope = lex.scopes.find((s) => s.ref === n.scope?.concept);
        scopeHtml = `
          <div class="insp-sec">
            <div class="insp-sec-head"><span>Scope</span></div>
            <div class="field">
              <select id="node-scope">
                <option value="">(world default locus)</option>
                ${lex.scopes.map((s) => `<option value="${s.ref}" ${s.ref === n.scope?.concept ? 'selected' : ''}>${s.name}</option>`).join('')}
              </select>
            </div>
            ${curScope ? curScope.params.map((p) => this.sliderHtml(`sc_${p.key}`, p.key, n.scope.args?.[p.key] ?? p.default, p.min, p.max, null, !!p.log)).join('') : ''}
          </div>
        `;
      }

      // Channels section (emit / modulate)
      let chanHtml = '';
      if (n.role === 'emit' || n.role === 'modulate') {
        const list = n.role === 'emit' ? lex.signals : lex.modulations;
        const canAdd = n.channels.length < 3 && list.length > 0;
        chanHtml = `
          <div class="insp-sec">
            <div class="insp-sec-head">
              <span>${n.role === 'emit' ? 'Signal Channels' : 'Modulation Channels'} (${n.channels.length}/3)</span>
              <button class="btn-sm" id="add-chan" ${canAdd ? '' : 'disabled'} style="padding:1px 6px;font-size:10.5px">+ Add</button>
            </div>
            ${n.channels.map((c, ci) => {
              const sDecl = n.role === 'emit' ? lex.signals.find((x) => x.ref === c.concept) : null;
              return `
                <div class="ch-card">
                  <div class="ch-top">
                    <select data-ch-c="${ci}">
                      ${list.map((opt) => `<option value="${opt.ref}" ${opt.ref === c.concept ? 'selected' : ''}>${opt.name}</option>`).join('')}
                    </select>
                    ${n.role === 'emit' && sDecl?.signed ? `<button class="btn-sm" data-ch-sign="${ci}" title="Toggle sign">${c.value < 0 ? '−' : '+'}</button>` : ''}
                    <button class="btn-sm btn-danger" data-ch-del="${ci}" style="padding:1px 5px">✕</button>
                  </div>
                  ${this.sliderHtml(`chw_${ci}`, 'weight', c.weight, 0.01, 1, 0.01)}
                  ${n.role === 'modulate' ? this.sliderHtml(`chv_${ci}`, 'strength', c.value, -1, 1, 0.02) : ''}
                </div>
              `;
            }).join('')}
          </div>
        `;
      }

      // Aspects / Modifiers section (emit / gate / propagate)
      let aspHtml = '';
      if (n.role === 'emit' || n.role === 'gate' || n.role === 'propagate') {
        const arr = n.role === 'propagate' ? n.modifiers : n.aspects;
        const canAdd = arr.length < 6 && lex.modulations.length > 0;
        aspHtml = `
          <div class="insp-sec">
            <div class="insp-sec-head">
              <span>${n.role === 'propagate' ? 'Carrier Modifiers (P3)' : 'Aspects (P3)'} (${arr.length}/6)</span>
              <button class="btn-sm" id="add-asp" ${canAdd ? '' : 'disabled'} style="padding:1px 6px;font-size:10.5px">+ Add</button>
            </div>
            ${arr.map((a, ai) => `
              <div class="ch-card">
                <div class="ch-top">
                  <select data-asp-c="${ai}">
                    ${lex.modulations.map((opt) => `<option value="${opt.ref}" ${opt.ref === a.concept ? 'selected' : ''}>${opt.name}</option>`).join('')}
                  </select>
                  <button class="btn-sm btn-danger" data-asp-del="${ai}" style="padding:1px 5px">✕</button>
                </div>
                ${this.sliderHtml(`aspw_${ai}`, 'weight', a.weight, 0.005, 0.5, 0.005)}
                ${this.sliderHtml(`aspv_${ai}`, 'strength', a.value, -1, 1, 0.02)}
              </div>
            `).join('')}
          </div>
        `;
      }

      el.innerHTML = `
        <div class="insp-title">
          <span>Node #${idx} · ${n.role.toUpperCase()}</span>
          <div style="display:flex;gap:5px;align-items:center">
            ${st ? `<span class="badge ${st.status}">${st.label}</span>` : ''}
            <button class="btn-sm btn-danger" id="insp-del">Delete</button>
          </div>
        </div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Core Parameters</span></div>
          ${coreHtml}
        </div>
        ${scopeHtml}
        ${chanHtml}
        ${aspHtml}
      `;

      // Bind handlers
      el.querySelector('#insp-del').onclick = () => this.deleteSpellNode(idx);
      el.querySelector('#node-role').onchange = (ev) => {
        const nextRole = ev.target.value;
        const curIsDriver = isDriver(n.role);
        const nextIsDriver = isDriver(nextRole);
        if (nextIsDriver && !curIsDriver && def.nodes.filter((x) => isDriver(x.role)).length >= SPELL_DRIVERS) {
          ev.target.value = n.role;
          this.onNotify(`Single-stage Spell allows at most ${SPELL_DRIVERS} driver (propagate/gate).`);
          return;
        }
        if (!nextIsDriver && curIsDriver && def.nodes.filter((x) => !isDriver(x.role)).length >= SPELL_LEAVES) {
          ev.target.value = n.role;
          this.onNotify(`Single-stage Spell allows at most ${SPELL_LEAVES} leaves (emit/modulate/port).`);
          return;
        }
        this.pushUndo();
        def.nodes[idx] = this.defaultNode(nextRole, lex);
        if (!nextIsDriver) {
          def.edges = def.edges.filter((e) => e.from !== idx);
        } else {
          // Drivers cannot have incoming edges in a single-stage Spell.
          def.edges = def.edges.filter((e) => e.to !== idx);
          if (nextRole === 'gate') {
            const seenTo = new Map();
            const merged = [];
            for (const e of def.edges) {
              if (e.from !== idx) { merged.push(e); continue; }
              const prev = seenTo.get(e.to);
              if (prev) prev.weight = r3(Math.min(1, prev.weight + e.weight));
              else {
                e.event = 'start';
                seenTo.set(e.to, e);
                merged.push(e);
              }
            }
            def.edges = merged;
            this.capOutgoing(def.edges, idx);
          }
        }
        this.emitChange();
        this.render();
      };
      this.bindSlider(el, 'onset', (v) => (n.onset = v));
      if (n.role !== 'port') this.bindSlider(el, 'duration', (v) => (n.duration = v));
      if (n.role === 'propagate') {
        this.bindSlider(el, 'count', (v) => (n.count = v));
        this.bindSlider(el, 'perContact', (v) => (n.perContact = v));
      }
      if (n.role === 'gate') {
        el.querySelector('#gate-trig').onchange = (ev) => {
          this.pushUndo();
          n.trigger = ev.target.value;
          if (n.trigger === 'sense' && !n.sensor) n.sensor = lex.signals[0]?.ref ?? null;
          if (n.trigger === 'periodic') n.sensor = null;
          this.emitChange();
          this.render();
        };
        const gs = el.querySelector('#gate-sensor');
        if (gs) gs.onchange = () => { this.pushUndo(); n.sensor = gs.value || null; this.emitChange(); this.render(); };
        const gp = el.querySelector('#gate-pol');
        if (gp) gp.onchange = () => { this.pushUndo(); n.polarity = Number(gp.value); this.emitChange(); this.render(); };
        this.bindSlider(el, 'threshold', (v) => (n.threshold = v));
        this.bindSlider(el, 'cooldown', (v) => (n.cooldown = v));
        this.bindSlider(el, 'perFire', (v) => (n.perFire = v));
      }
      if (n.role === 'port') {
        el.querySelector('#port-num').onchange = (ev) => {
          this.pushUndo();
          n.port = Math.max(0, Math.round(Number(ev.target.value) || 0));
          this.emitChange();
          this.render();
        };
      }

      // Scope handlers
      const scSel = el.querySelector('#node-scope');
      if (scSel) {
        scSel.onchange = () => {
          this.pushUndo();
          if (!scSel.value) delete n.scope;
          else {
            const sd = lex.scopes.find((s) => s.ref === scSel.value);
            const args = {};
            for (const p of sd?.params ?? []) args[p.key] = p.default;
            n.scope = { concept: scSel.value, args };
          }
          this.emitChange();
          this.render();
        };
        const curScope = lex.scopes.find((s) => s.ref === n.scope?.concept);
        for (const p of curScope?.params ?? []) {
          this.bindSlider(el, `sc_${p.key}`, (v) => { n.scope.args[p.key] = v; });
        }
      }

      // Channel handlers
      if (n.role === 'emit' || n.role === 'modulate') {
        const list = n.role === 'emit' ? lex.signals : lex.modulations;
        el.querySelector('#add-chan')?.addEventListener('click', () => {
          this.pushUndo();
          const unused = list.find((opt) => !n.channels.some((c) => c.concept === opt.ref)) ?? list[0];
          n.channels.push({ concept: unused.ref, weight: 0.35, value: n.role === 'emit' ? 1 : 0.5 });
          this.emitChange();
          this.render();
        });
        n.channels.forEach((c, ci) => {
          el.querySelector(`[data-ch-c="${ci}"]`).onchange = (ev) => {
            this.pushUndo();
            c.concept = ev.target.value;
            if (n.role === 'emit') {
              const sd = lex.signals.find((x) => x.ref === c.concept);
              if (!sd?.signed) c.value = 1;
            }
            this.emitChange();
            this.render();
          };
          el.querySelector(`[data-ch-sign="${ci}"]`)?.addEventListener('click', () => {
            this.pushUndo();
            c.value = c.value < 0 ? 1 : -1;
            this.emitChange();
            this.render();
          });
          el.querySelector(`[data-ch-del="${ci}"]`).onclick = () => {
            this.pushUndo();
            n.channels.splice(ci, 1);
            this.emitChange();
            this.render();
          };
          this.bindSlider(el, `chw_${ci}`, (v) => (c.weight = v));
          if (n.role === 'modulate') this.bindSlider(el, `chv_${ci}`, (v) => (c.value = v));
        });
      }

      // Aspects / Modifiers handlers
      if (n.role === 'emit' || n.role === 'gate' || n.role === 'propagate') {
        const arr = n.role === 'propagate' ? n.modifiers : n.aspects;
        el.querySelector('#add-asp')?.addEventListener('click', () => {
          this.pushUndo();
          const unused = lex.modulations.find((opt) => !arr.some((a) => a.concept === opt.ref)) ?? lex.modulations[0];
          arr.push({ concept: unused.ref, weight: 0.05, value: 0.5 });
          this.emitChange();
          this.render();
        });
        arr.forEach((a, ai) => {
          el.querySelector(`[data-asp-c="${ai}"]`).onchange = (ev) => {
            this.pushUndo();
            a.concept = ev.target.value;
            this.emitChange();
            this.render();
          };
          el.querySelector(`[data-asp-del="${ai}"]`).onclick = () => {
            this.pushUndo();
            arr.splice(ai, 1);
            this.emitChange();
            this.render();
          };
          this.bindSlider(el, `aspw_${ai}`, (v) => (a.weight = v));
          this.bindSlider(el, `aspv_${ai}`, (v) => (a.value = v));
        });
      }
    }
  }
}
