import { readFileSync, statSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));

function assertDirectory(dirPath: string, source: string): string {
  let stats;
  try {
    stats = statSync(dirPath);
  } catch (cause) {
    const detail = cause instanceof Error ? cause.message : String(cause);
    throw new Error(
      `Failed to resolve OGMR conformance vectors via ${source}: directory not found at "${dirPath}" (${detail}).`,
      { cause },
    );
  }
  if (!stats.isDirectory()) {
    throw new Error(
      `Invalid ${source}: expected a directory containing spec vectors, got "${dirPath}".`,
    );
  }
  return dirPath;
}

export function resolveVectorsDir(): string {
  const vectorsEnv = process.env.OGMR_VECTORS_DIR;
  if (vectorsEnv !== undefined && vectorsEnv.length > 0) {
    return assertDirectory(path.resolve(vectorsEnv), "OGMR_VECTORS_DIR");
  }

  const specEnv = process.env.OGMR_SPEC_DIR;
  if (specEnv !== undefined && specEnv.length > 0) {
    return assertDirectory(
      path.join(path.resolve(specEnv), "vectors"),
      "OGMR_SPEC_DIR",
    );
  }

  const checkoutFallback = path.resolve(__dirname, "../../../spec/vectors");
  try {
    if (statSync(checkoutFallback).isDirectory()) {
      return checkoutFallback;
    }
  } catch {
    // Fall through to actionable error below.
  }

  throw new Error(
    [
      `Could not locate OGMR spec/vectors directory.`,
      `  searched checkout fallback: ${checkoutFallback}`,
      `Set OGMR_VECTORS_DIR to the vectors directory (or OGMR_SPEC_DIR to the spec directory containing vectors/).`,
    ].join("\n"),
  );
}

export function readVectorJson<T>(fileName: string): T {
  const vectorPath = path.join(resolveVectorsDir(), fileName);
  return JSON.parse(readFileSync(vectorPath, "utf8")) as T;
}
