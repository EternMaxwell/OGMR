/**
 * Configurable spec directory resolvers for OGMR schemas and conformance vectors.
 *
 * Resolution order:
 * - Schemas: `OGMR_SCHEMAS_DIR` > `${OGMR_SPEC_DIR}/schemas` > repo `../../../spec/schemas`
 * - Vectors: `OGMR_VECTORS_DIR` > `${OGMR_SPEC_DIR}/vectors` > repo `../../../spec/vectors`
 */
import path from "node:path";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO_SPEC_DIR = path.resolve(HERE, "../../../spec");

function readEnvPath(name: string): string | undefined {
  const raw = process.env[name];
  if (raw === undefined) return undefined;
  const trimmed = raw.trim();
  return trimmed.length > 0 ? path.resolve(trimmed) : undefined;
}

export function resolveSchemasDir(): string {
  const direct = readEnvPath("OGMR_SCHEMAS_DIR");
  if (direct !== undefined) return direct;
  const specRoot = readEnvPath("OGMR_SPEC_DIR");
  if (specRoot !== undefined) return path.join(specRoot, "schemas");
  return path.join(REPO_SPEC_DIR, "schemas");
}

export function resolveVectorsDir(): string {
  const direct = readEnvPath("OGMR_VECTORS_DIR");
  if (direct !== undefined) return direct;
  const specRoot = readEnvPath("OGMR_SPEC_DIR");
  if (specRoot !== undefined) return path.join(specRoot, "vectors");
  return path.join(REPO_SPEC_DIR, "vectors");
}
