/**
 * OGMR v1.0.0 Strict JSON Schema Draft 2020-12 & Vector Suite Conformance Audit
 * (`examples/ts/test/schemas.test.ts`).
 *
 * Registers all three schemas (`lexicon.schema.json`, `graph.schema.json`,
 * `vectors.schema.json`) by their `$id` URNs in Ajv Draft 2020-12 strict mode,
 * validates all three conformance vector suites (`lexicon.json`, `graph.json`,
 * `runtime.json`), validates embedded valid lexicon/graph payloads directly,
 * and verifies negative schema rejection across all three schemas.
 *
 * Run via:
 *   node test/schemas.test.ts
 */
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import Ajv2020Module from "ajv/dist/2020.js";
import type { ErrorObject, ValidateFunction } from "ajv/dist/2020.js";
import { resolveSchemasDir, resolveVectorsDir } from "./spec-paths.ts";

const LEXICON_SCHEMA_ID = "urn:ogmr:schema:lexicon:1.0.0";
const GRAPH_SCHEMA_ID = "urn:ogmr:schema:graph:1.0.0";
const VECTORS_SCHEMA_ID = "urn:ogmr:schema:vectors:1.0.0";

interface SchemaDoc {
  readonly $id?: unknown;
  readonly [key: string]: unknown;
}

interface LexiconValidVector {
  readonly name: string;
  readonly prereqLexicons?: readonly unknown[];
  readonly lexicon: unknown;
}

interface LexiconInvalidVector {
  readonly name: string;
  readonly prereqLexicons?: readonly unknown[];
  readonly lexicon: unknown;
}

interface LexiconSuiteDoc {
  readonly format: string;
  readonly valid: readonly LexiconValidVector[];
  readonly invalid: readonly LexiconInvalidVector[];
}

interface GraphValidVector {
  readonly name: string;
  readonly graph: unknown;
}

interface GraphInvalidVector {
  readonly name: string;
  readonly graph: unknown;
}

interface GraphSuiteDoc {
  readonly format: string;
  readonly lexicons: readonly unknown[];
  readonly valid: readonly GraphValidVector[];
  readonly invalid: readonly GraphInvalidVector[];
}

interface RuntimeVectorCase {
  readonly name: string;
  readonly graph: unknown;
}

interface RuntimeSuiteDoc {
  readonly format: string;
  readonly lexicons: readonly unknown[];
  readonly cases: readonly RuntimeVectorCase[];
}

interface AjvLike {
  addSchema(schema: object): unknown;
  getSchema(keyRef: string): ValidateFunction | undefined;
}

type AjvCtor = new (opts?: { strict?: boolean; allErrors?: boolean }) => AjvLike;

function createAjv2020(): AjvLike {
  const mod = Ajv2020Module as unknown as { default?: AjvCtor } | AjvCtor;
  const Ctor: AjvCtor = typeof mod === "function" ? mod : mod.default!;
  return new Ctor({ strict: true, allErrors: true });
}

function readJson<T>(filePath: string): T {
  return JSON.parse(fs.readFileSync(filePath, "utf8")) as T;
}

function formatAjvErrors(errors: ErrorObject[] | null | undefined): string {
  if (!errors || errors.length === 0) return "unknown schema validation failure";
  return errors
    .slice(0, 5)
    .map((err) => `${err.instancePath || "/"} ${err.message ?? err.keyword}`)
    .join("; ");
}

function assertValid(
  validate: ValidateFunction,
  data: unknown,
  label: string,
): void {
  const ok = validate(data);
  assert.equal(
    ok,
    true,
    `${label} failed schema validation: ${formatAjvErrors(validate.errors)}`,
  );
}

function assertRejected(
  validate: ValidateFunction,
  data: unknown,
  label: string,
): void {
  const ok = validate(data);
  assert.equal(
    ok,
    false,
    `${label} unexpectedly passed schema validation`,
  );
}

function main(): void {
  const schemasDir = resolveSchemasDir();
  const vectorsDir = resolveVectorsDir();

  const lexiconSchema = readJson<SchemaDoc>(
    path.join(schemasDir, "lexicon.schema.json"),
  );
  const graphSchema = readJson<SchemaDoc>(
    path.join(schemasDir, "graph.schema.json"),
  );
  const vectorsSchema = readJson<SchemaDoc>(
    path.join(schemasDir, "vectors.schema.json"),
  );

  assert.equal(
    lexiconSchema.$id,
    LEXICON_SCHEMA_ID,
    `lexicon.schema.json must declare $id=${LEXICON_SCHEMA_ID}`,
  );
  assert.equal(
    graphSchema.$id,
    GRAPH_SCHEMA_ID,
    `graph.schema.json must declare $id=${GRAPH_SCHEMA_ID}`,
  );
  assert.equal(
    vectorsSchema.$id,
    VECTORS_SCHEMA_ID,
    `vectors.schema.json must declare $id=${VECTORS_SCHEMA_ID}`,
  );

  const ajv = createAjv2020();
  ajv.addSchema(lexiconSchema);
  ajv.addSchema(graphSchema);
  ajv.addSchema(vectorsSchema);

  const validateLexicon = ajv.getSchema(LEXICON_SCHEMA_ID);
  const validateGraph = ajv.getSchema(GRAPH_SCHEMA_ID);
  const validateVectors = ajv.getSchema(VECTORS_SCHEMA_ID);

  assert.ok(validateLexicon, `Failed to compile ${LEXICON_SCHEMA_ID}`);
  assert.ok(validateGraph, `Failed to compile ${GRAPH_SCHEMA_ID}`);
  assert.ok(validateVectors, `Failed to compile ${VECTORS_SCHEMA_ID}`);

  const lexiconSuite = readJson<LexiconSuiteDoc>(
    path.join(vectorsDir, "lexicon.json"),
  );
  const graphSuite = readJson<GraphSuiteDoc>(
    path.join(vectorsDir, "graph.json"),
  );
  const runtimeSuite = readJson<RuntimeSuiteDoc>(
    path.join(vectorsDir, "runtime.json"),
  );

  assertValid(validateVectors, lexiconSuite, "vectors/lexicon.json");
  assertValid(validateVectors, graphSuite, "vectors/graph.json");
  assertValid(validateVectors, runtimeSuite, "vectors/runtime.json");

  assert.equal(lexiconSuite.format, "ogmr-vectors-lexicon/1.0.0");
  assert.equal(graphSuite.format, "ogmr-vectors-graph/1.0.0");
  assert.equal(runtimeSuite.format, "ogmr-vectors-runtime/1.0.0");

  let directLexiconChecks = 0;
  for (const item of lexiconSuite.valid) {
    for (const prereq of item.prereqLexicons ?? []) {
      assertValid(validateLexicon, prereq, `lexicon.valid[${item.name}].prereq`);
      directLexiconChecks++;
    }
    assertValid(validateLexicon, item.lexicon, `lexicon.valid[${item.name}]`);
    directLexiconChecks++;
  }
  for (const item of lexiconSuite.invalid) {
    for (const prereq of item.prereqLexicons ?? []) {
      assertValid(validateLexicon, prereq, `lexicon.invalid[${item.name}].prereq`);
      directLexiconChecks++;
    }
  }
  for (let i = 0; i < graphSuite.lexicons.length; i++) {
    assertValid(validateLexicon, graphSuite.lexicons[i], `graph.lexicons[${i}]`);
    directLexiconChecks++;
  }
  for (let i = 0; i < runtimeSuite.lexicons.length; i++) {
    assertValid(validateLexicon, runtimeSuite.lexicons[i], `runtime.lexicons[${i}]`);
    directLexiconChecks++;
  }

  let directGraphChecks = 0;
  for (const item of graphSuite.valid) {
    assertValid(validateGraph, item.graph, `graph.valid[${item.name}]`);
    directGraphChecks++;
  }
  for (const item of runtimeSuite.cases) {
    assertValid(validateGraph, item.graph, `runtime.cases[${item.name}]`);
    directGraphChecks++;
  }

  // Verify structurally invalid vector payloads are rejected by their target schemas.
  const structuralLexiconInvalids = [
    "non_positive_conversion_rate",
    "conversion_loss_at_least_one",
  ];
  const lexInvalidByName = new Map(
    lexiconSuite.invalid.map((item) => [item.name, item]),
  );
  for (const caseName of structuralLexiconInvalids) {
    const item = lexInvalidByName.get(caseName);
    assert.ok(item, `Expected structural invalid lexicon vector "${caseName}"`);
    assertRejected(
      validateLexicon,
      item.lexicon,
      `lexicon.invalid[${caseName}]`,
    );
  }

  const structuralGraphInvalids = [
    "concept_none_with_nonempty_params",
    "non_positive_internal_bandwidth",
    "empty_graph_zero_nodes_rejected",
  ];
  const graphInvalidByName = new Map(
    graphSuite.invalid.map((item) => [item.name, item]),
  );
  for (const caseName of structuralGraphInvalids) {
    const item = graphInvalidByName.get(caseName);
    assert.ok(item, `Expected structural invalid graph vector "${caseName}"`);
    assertRejected(validateGraph, item.graph, `graph.invalid[${caseName}]`);
  }

  // Synthetic negative probes ensuring strict rejection across all three schemas.
  const negativeProbes: readonly {
    readonly label: string;
    readonly validate: ValidateFunction;
    readonly payload: unknown;
  }[] = [
    {
      label: "lexicon:missing-format",
      validate: validateLexicon,
      payload: { measures: [{ name: "mana" }] },
    },
    {
      label: "lexicon:unknown-field",
      validate: validateLexicon,
      payload: { format: "ogmr-lexicon/1.0.0", extra: true },
    },
    {
      label: "lexicon:zero-conversion-rate",
      validate: validateLexicon,
      payload: {
        format: "ogmr-lexicon/1.0.0",
        measures: [{ name: "a" }, { name: "b" }],
        conversions: [{ from: "a", to: "b", rate: 0 }],
      },
    },
    {
      label: "lexicon:loss-equals-one",
      validate: validateLexicon,
      payload: {
        format: "ogmr-lexicon/1.0.0",
        measures: [{ name: "a" }, { name: "b" }],
        conversions: [{ from: "a", to: "b", rate: 1, loss: 1 }],
      },
    },
    {
      label: "graph:empty-nodes",
      validate: validateGraph,
      payload: { format: "ogmr-graph/1.0.0", nodes: [] },
    },
    {
      label: "graph:conceptless-missing-measure",
      validate: validateGraph,
      payload: { format: "ogmr-graph/1.0.0", nodes: [{}] },
    },
    {
      label: "graph:conceptless-nonempty-params",
      validate: validateGraph,
      payload: {
        format: "ogmr-graph/1.0.0",
        nodes: [{ measure: "mana", params: [1] }],
      },
    },
    {
      label: "graph:negative-bandwidth",
      validate: validateGraph,
      payload: {
        format: "ogmr-graph/1.0.0",
        nodes: [{ measure: "mana" }, { measure: "mana" }],
        channels: [{ from: 1, to: 2, bandwidth: -0.5 }],
      },
    },
    {
      label: "graph:unknown-field",
      validate: validateGraph,
      payload: {
        format: "ogmr-graph/1.0.0",
        nodes: [{ measure: "mana" }],
        extra: 123,
      },
    },
    {
      label: "vectors:unknown-suite-format",
      validate: validateVectors,
      payload: { format: "ogmr-vectors-unknown/1.0.0", version: "1.0.0" },
    },
    {
      label: "vectors:unknown-field",
      validate: validateVectors,
      payload: { ...lexiconSuite, unexpected: true },
    },
    {
      label: "vectors:empty-graph-lexicons",
      validate: validateVectors,
      payload: { ...graphSuite, lexicons: [] },
    },
  ];

  for (const probe of negativeProbes) {
    assertRejected(probe.validate, probe.payload, probe.label);
  }

  const lexiconVectors = lexiconSuite.valid.length + lexiconSuite.invalid.length;
  const graphVectors = graphSuite.valid.length + graphSuite.invalid.length;
  const runtimeVectors = runtimeSuite.cases.length;
  const totalVectors = lexiconVectors + graphVectors + runtimeVectors;

  assert.ok(lexiconVectors > 0, "lexicon vector suite must be non-empty");
  assert.ok(graphVectors > 0, "graph vector suite must be non-empty");
  assert.ok(runtimeVectors > 0, "runtime vector suite must be non-empty");

  console.log(
    `PASS schema audit: 3 strict Draft 2020-12 schemas (${LEXICON_SCHEMA_ID}, ${GRAPH_SCHEMA_ID}, ${VECTORS_SCHEMA_ID})`,
  );
  console.log(
    `PASS vector suites: ${totalVectors} total vectors ` +
      `(lexicon=${lexiconVectors} [${lexiconSuite.valid.length} valid, ${lexiconSuite.invalid.length} invalid], ` +
      `graph=${graphVectors} [${graphSuite.valid.length} valid, ${graphSuite.invalid.length} invalid], ` +
      `runtime=${runtimeVectors})`,
  );
  console.log(
    `PASS direct payload checks: ${directLexiconChecks} valid lexicons, ${directGraphChecks} valid graphs, ` +
      `${structuralLexiconInvalids.length + structuralGraphInvalids.length} structural invalid vectors + ` +
      `${negativeProbes.length} synthetic negative probes rejected`,
  );
}

main();
