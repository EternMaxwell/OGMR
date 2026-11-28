# 0007 — The magic layer at any size

- **Status:** accepted (2026-11-28). Follows [0006](0006-unbounded-magic.md).
- **Versions:** unchanged: `ogmr/0.5`, `ogmr-lexicon/0.4`, `ogmr-bridge/0.1`, `ogmr-tensor/0.5` and
  `ogmr-tokens/0.5`. The spec is now edition 5.
- **The canonical form of a magic changes**, and so do hashes of magics with interchangeable
  spells. No 0.5 magic has left this branch, so the version number stays.

## 1. What 0006 left open

0006 made the magic an unbounded graph of spells. Two measurements showed that the graph layer was
not yet sound at that scale.

**Composition order changed the hash.** `superpose(a, b, ½)` and `superpose(b, a, ½)` cast the same
magic but hashed differently. The canonical form placed ready spells by their JSON and broke ties by
input position, so two spells with the same content were ordered by where they happened to be.
Random magics renumbered at random canonicalised differently in **1,328 of 3,000** cases.

**Cost undid "no structural limits".**

| Where | Cost | Example |
|---|---|---|
| Pruning repeated whole rounds until nothing changed | quadratic on a dead tail | 4,000 spells: 14 s |
| The topological order rescanned every spell at each step | quadratic | 4,000 spells: 0.5 s |
| The Performer's queue used `splice` and `shift` | O(n) per activation | 100,000-way fan-out: 110 µs per spell |
| An `all` join checked every incoming port on each arrival | quadratic in fan-in | |

A limit nobody wrote down is still a limit.

## 2. A canonical form of the graph

The canonical form (spec §6) now treats the magic as a graph, in eight steps:

1. **Project**, and drop links below the threshold.
2. **Prune in two passes.**
   - Backward: a port is live if a link from it reaches a spell that still does something, and each
     spell is pruned with its live ports.
   - Forward: a spell is kept if it is fed, by the entry or through a surviving port of a kept spell.

   This is the fixpoint the old rounds reached, because an unfed spell feeds nothing.
3. **Sort siblings**, as before.
4. **Places.** Every relay gets a place: its slot, with identical siblings standing for each other.
5. **Colours.** Spells and ports get structural colours:
   - first the spell's portless content and its entry weight;
   - then exact downstream and upstream ranks (by height and by depth);
   - then colour refinement over spells and ports together, until neither partition splits.
6. **Order spells** topologically, lowest colour first, using a heap.
7. **Number ports.** Identical siblings are ordered by their wiring: link weights and the positions
   of their targets. Then ports are numbered in slot order.
8. **Finish**: merge the links and round.

**How it got there.** The random relabelling test drove each refinement:

| Version | Changed under relabelling |
|---|---|
| Old canonical form | 1,328 / 3,000 |
| Colours from content, entry and neighbours, with edges labelled by relay place | 17 / 3,000 |
| Identical relays numbered by target position, so this tie and the spell-order tie are broken the same way | 10 / 3,000 |
| Ports made vertices of the refinement | **0 / 18,000** |

- **Second row.** Twin bursts behind identical relays still failed. Two independent tie-breaks, one
  for the spell order and one for the port order, could disagree.
- **Third row.** Identical relays wired differently still failed: one fed a burst, the other a burst
  and an `all` join. Because they shared a place, the two bursts looked alike.
- **Fourth row.** As vertices, the ports carry their own wiring into the colours.

The last row is 6,000 magics for each of 3, 5 and 8 kinds of spell, with up to 60 spells and up to
4 links per port. Canonicalising a canonical form again never changed it.

**The known boundary.** Colour refinement cannot tell apart some regular structures of identical
spells; an 8-cycle beside two 4-cycles is the classic case. There, 400 of 400 renumberings serialise
differently. The result is still:
- deterministic, valid and idempotent;
- the same graph each time.

In the reference world it also performs the same. Telling those structures apart in every case
would need a full canonical-labelling search, which is exponential in the worst case, so the spec
names the boundary instead of requiring it. A test pins it down.

## 3. Linear cost

The changes:
- pruning and ordering as above;
- the Performer's queue is a binary heap, and the energy it holds is a running sum;
- an `all` join counts the distinct ports that have arrived.

`npm run scale` measures time per spell; a flat column means linear cost.

| Shape | Spells | Links | Project | Validate | Canonical | Perform |
|---|---|---|---|---|---|---|
| chain | 100,000 | 99,999 | 2.7 µs | 19.4 µs | 24.8 µs | 25.5 µs |
| fan-out from one port | 100,000 | 99,999 | 1.2 µs | 11.5 µs | 14.1 µs | 18.9 µs |
| layers 32 wide | 100,000 | 297,443 | 4.1 µs | 29.0 µs | 36.8 µs | 40.8 µs |

The 1,000-spell and 10,000-spell rows give the same per-spell times, within warm-up noise. A
4,000-spell dead tail now prunes in 12 ms, and a 20,000-spell one in about 90 ms. A test checks that
four times the spells costs less than eight times the time.

Runtime limits still apply to a run as before; they dissipate energy rather than refuse structure.
The 100,000-hop chain, for example, reaches `maxDuration` long before its end.

## 4. Composition

**`wire(m, from, to, weight)`** adds one link from a port to a later spell. With `single` and
`superpose` it builds every magic, including any fan-in. A test rebuilds random magics from single
spells, wiring their links in random order, and gets the same hash each time.

**Indices stay put.** The first `wire` reordered spells when a link pointed backwards. That broke
every index the caller held, and the rebuild test caught it at once. The rule now is that every
operator keeps the indices of its first argument's spells. `wire` refuses a backward link and says
how to fix it ("superpose a target after its sources"). Acyclicity follows from that rule.

**The laws** hold under the canonical form, checked on random magics:
- `superpose` commutes (with α and 1 − α) and associates;
- `attach` associates;
- attaching to two different ports commutes.

## 5. Seeing the graph

- **A graph panel in the viewer** draws the canonical magic:
  - spells in layers by depth, with entry arrows;
  - links from ports, weighted;
  - spells filled once reached and ringed while acting;
  - links brightening with the energy they have carried.
- **`arrive` events now carry `from`**, the port the energy left. The viewer needs it, and so does any
  host that wants to show the wiring.
- **Four composed examples** (`examples/composed.ts`), built only with the operators:

  | Example | Shape |
  |---|---|
  | `zigzag-chain` | 12 spells deep; a spell may be 3 levels deep |
  | `cascade` | a 13-spell tree: one port feeds three spells at each split |
  | `pincer` | fan-in into an `all` join |
  | `generated-payloads` | spells generated in tensor space, wired onto a hand-written trigger |

  All four run on all six worlds.

What watching found:
- **The zig-zag drifted to one side.** Yaw is relative to the previous heading, so alternating
  ±0.9 rad from straight gives headings of 0° and 52°. It now starts with half a turn.
- **The pincer's bolts ran out of time** just short of the goblins. With longer flights they home in,
  end on contact, and the join fires once with the pooled energy.
- **The generated payloads pruned to nothing,** twice:
  - Random tensor samples decode to empty spells.
  - Blends across concepts fade out mid-way. Heat and liquid at t = 0.5 decode to nothing, because
    a concept request far from every concept decodes to zero energy (by the design of 0003).

  Payloads are now generated as a model would make them: blends within one concept, then mutation.
  They decode to two shard rings and two bursts.

## 6. Results

- **201 tests pass**, 13 of them new:
  - `test/canonical-graph.test.ts`: renumbering invariance, the known boundary, the composition laws,
    `wire`, and linear cost;
  - `test/composed.test.ts`: the composed examples on all six worlds;
  - one vector check that `sameAs` pairs agree.
- **Vectors.** `canonical.json` gains six graph cases: two pairs of numberings that must agree, a dead
  tail, and an unfed spell. `performer.json` records `from` on arrivals.
- **The spec, edition 5:**
  - §5.5: four operators and their laws;
  - §6: the graph canonical form, with invariance (§6.2) and cost (§6.3);
  - §9.9: joins count arrived edges;
  - §9.13: `from` on `arrive`.

## 7. Still open

- **Exact canonical labelling** for regular structures, if a use ever needs it.
- **Blends across concepts fade to nothing mid-way.** This is by design for transfer, but a
  generative model blending a fire spell into a water spell passes through an empty spell. A codec
  that crossfades the two channels instead would serve generation better.
- **The graph panel** lays out by simple layering. That is readable to about a hundred spells, not to
  thousands.
- **Carried over:** worlds without creatures, mixed-family magic, fixed-point determinism, and a
  second implementation of the spec.
