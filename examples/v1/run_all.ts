/**
 * Master runner for the OGMR v1.0.0 real-world TypeScript showcase suite.
 *
 * Instantiates ONE Context, ONE shared Lexicon (with lossless JSON round-trip check),
 * and ONE stateless immutable Adapter<SimWorld>, then runs every Gallery, Composed,
 * and Noita Deck-Wand example against the real native `ogmr.dll` engine.
 */
import assert from "node:assert/strict";

import { Context, VERSION } from "../../bindings/node/src/index.ts";
import { runComposedExamples } from "./composed.ts";
import { runGalleryExamples, type ExampleReport } from "./gallery.ts";
import { createShowcaseLexicon } from "./lexicon.ts";
import { runNoitaWandExamples } from "./noita_wands.ts";
import { createWorldAdapter } from "./world.ts";

function pad(text: string, width: number, right = false): string {
  return right ? text.padStart(width) : text.padEnd(width);
}

function printSummaryTable(reports: readonly ExampleReport[]): void {
  const header = [
    pad("Suite", 9),
    pad("Example", 42),
    pad("Ticks", 5, true),
    pad("Inflow", 8, true),
    pad("Absorbed", 9, true),
    pad("Unhandl", 8, true),
    pad("Damage", 8, true),
    "Outcome",
  ].join(" | ");

  console.log("");
  console.log(
    `OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} Real-World Examples Showcase (${reports.length} scenarios, 1 shared stateless Adapter)`,
  );
  console.log("-".repeat(header.length + 28));
  console.log(header);
  console.log("-".repeat(header.length + 28));

  for (const r of reports) {
    console.log(
      [
        pad(r.suite, 9),
        pad(r.id, 42),
        pad(String(r.ticks), 5, true),
        pad(r.inflow.toFixed(1), 8, true),
        pad(r.absorbed.toFixed(1), 9, true),
        pad(r.unhandled.toFixed(2), 8, true),
        pad(r.damage.toFixed(1), 8, true),
        r.summary,
      ].join(" | "),
    );
  }
  console.log("-".repeat(header.length + 28));
}

function main(): void {
  assert.equal(VERSION.major, 1);
  assert.equal(VERSION.minor, 0);
  assert.equal(VERSION.patch, 0);

  using ctx = new Context({ maxActivationsPerStep: 4096, quantumEpsilon: 1e-10 });
  const showcaseLex = createShowcaseLexicon(ctx);
  try {
    using adapter = createWorldAdapter(ctx, showcaseLex);

    const gallery = runGalleryExamples(showcaseLex, adapter);
    const composed = runComposedExamples(showcaseLex, adapter);
    const noita = runNoitaWandExamples(showcaseLex, adapter);

    const all: ExampleReport[] = [...gallery, ...composed, ...noita];
    assert.equal(gallery.length, 8);
    assert.equal(composed.length, 4);
    assert.ok(noita.length >= 9);

    printSummaryTable(all);
    console.log(
      `PASS: ${all.length}/${all.length} OGMR v1.0.0 examples passed (${gallery.length} gallery, ${composed.length} composed, ${noita.length} Noita wands; Lexicon & Pattern JSON round-trips verified).`,
    );
  } finally {
    showcaseLex.lexicon.release();
  }
}

main();
