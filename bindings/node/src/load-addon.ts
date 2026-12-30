import { readFileSync, statSync } from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";

export type AddonResolutionSource =
  | "OGMR_NODE_ADDON"
  | "OGMR_NODE_MANIFEST"
  | "prebuilds";

export interface ResolvedAddon {
  readonly path: string;
  readonly source: AddonResolutionSource;
  readonly platformTag: string;
}

const require = createRequire(import.meta.url);

function detectLinuxLibc(): "gnu" | "musl" {
  try {
    const report = process.report?.getReport() as
      | {
          header?: { glibcVersionRuntime?: unknown };
          sharedObjects?: unknown;
        }
      | undefined;
    const glibc = report?.header?.glibcVersionRuntime;
    if (typeof glibc === "string" && glibc.length > 0) {
      return "gnu";
    }
    if (Array.isArray(report?.sharedObjects)) {
      for (const entry of report.sharedObjects) {
        if (
          typeof entry === "string" &&
          /(?:^|\/)(?:ld-musl|libc\.musl)/i.test(entry)
        ) {
          return "musl";
        }
      }
    }
    if (glibc === undefined && report?.header !== undefined) {
      return "musl";
    }
  } catch {
    // Fall back to gnu when process.report is unavailable.
  }
  return "gnu";
}

export function getPlatformTag(): string {
  const override = process.env.OGMR_NODE_PLATFORM_TAG?.trim();
  if (override !== undefined && override.length > 0) {
    return override;
  }
  if (process.platform === "win32" || process.platform === "darwin") {
    return `${process.platform}-${process.arch}`;
  }
  if (process.platform === "linux") {
    return `linux-${process.arch}-${detectLinuxLibc()}`;
  }
  return `${process.platform}-${process.arch}`;
}

function companionLibraryHint(): string {
  if (process.platform === "win32") {
    return "ogmr.dll (plus the Visual C++ Redistributable matching the build toolchain)";
  }
  if (process.platform === "darwin") {
    return "libogmr.dylib / libogmr.1.dylib";
  }
  return "libogmr.so / libogmr.so.1";
}

function runtimeSummary(platformTag: string): string {
  const napiVersion = process.versions.napi ?? "unknown";
  return `platform=${platformTag}, node=${process.version}, napi=${napiVersion}`;
}

function assertAddonFile(
  candidatePath: string,
  source: AddonResolutionSource,
  platformTag: string,
  extraContext?: string,
): void {
  let stats;
  try {
    stats = statSync(candidatePath);
  } catch (cause) {
    const detail = cause instanceof Error ? cause.message : String(cause);
    const lines = [
      `Failed to resolve @ogmr/node native addon via ${source}: file does not exist or cannot be accessed.`,
      `  path: ${candidatePath}`,
      ...(extraContext !== undefined ? [`  ${extraContext}`] : []),
      `  runtime: ${runtimeSummary(platformTag)}`,
      `  reason: ${detail}`,
      `No fallback lookup was performed because ${source} was explicitly configured.`,
    ];
    throw new Error(lines.join("\n"), { cause });
  }

  if (stats.isDirectory()) {
    const lines = [
      `Invalid ${source}: expected an exact .node binary file path, but got a directory.`,
      `  path: ${candidatePath}`,
      ...(extraContext !== undefined ? [`  ${extraContext}`] : []),
      `  runtime: ${runtimeSummary(platformTag)}`,
      `Point ${source} to an ogmr_node.node file instead of a directory. No fallback lookup was performed.`,
    ];
    throw new Error(lines.join("\n"));
  }

  if (!stats.isFile()) {
    const lines = [
      `Invalid ${source}: path is not a regular file.`,
      `  path: ${candidatePath}`,
      ...(extraContext !== undefined ? [`  ${extraContext}`] : []),
      `  runtime: ${runtimeSummary(platformTag)}`,
      `No fallback lookup was performed.`,
    ];
    throw new Error(lines.join("\n"));
  }

  if (path.extname(candidatePath).toLowerCase() !== ".node") {
    const lines = [
      `Invalid ${source}: native addon path must have a .node extension.`,
      `  path: ${candidatePath}`,
      ...(extraContext !== undefined ? [`  ${extraContext}`] : []),
      `  runtime: ${runtimeSummary(platformTag)}`,
      `No fallback lookup was performed.`,
    ];
    throw new Error(lines.join("\n"));
  }
}

export function resolveAddon(): ResolvedAddon {
  const platformTag = getPlatformTag();

  const addonEnv = process.env.OGMR_NODE_ADDON;
  if (addonEnv !== undefined && addonEnv.length > 0) {
    const addonPath = path.resolve(addonEnv);
    assertAddonFile(addonPath, "OGMR_NODE_ADDON", platformTag);
    return {
      path: addonPath,
      source: "OGMR_NODE_ADDON",
      platformTag,
    };
  }

  const manifestEnv = process.env.OGMR_NODE_MANIFEST;
  if (manifestEnv !== undefined && manifestEnv.length > 0) {
    const manifestPath = path.resolve(manifestEnv);
    let manifestText: string;
    try {
      const stats = statSync(manifestPath);
      if (!stats.isFile()) {
        throw new Error(`manifest path is not a regular file: ${manifestPath}`);
      }
      manifestText = readFileSync(manifestPath, "utf8");
    } catch (cause) {
      const detail = cause instanceof Error ? cause.message : String(cause);
      throw new Error(
        [
          `Failed to read @ogmr/node build manifest via OGMR_NODE_MANIFEST.`,
          `  manifest: ${manifestPath}`,
          `  runtime: ${runtimeSummary(platformTag)}`,
          `  reason: ${detail}`,
          `No fallback lookup was performed because OGMR_NODE_MANIFEST was explicitly configured.`,
        ].join("\n"),
        { cause },
      );
    }

    let parsed: unknown;
    try {
      parsed = JSON.parse(manifestText);
    } catch (cause) {
      const detail = cause instanceof Error ? cause.message : String(cause);
      throw new Error(
        [
          `Failed to parse @ogmr/node build manifest JSON via OGMR_NODE_MANIFEST.`,
          `  manifest: ${manifestPath}`,
          `  runtime: ${runtimeSummary(platformTag)}`,
          `  reason: ${detail}`,
          `Expected a JSON object with a non-empty string "addon" field.`,
        ].join("\n"),
        { cause },
      );
    }

    const rawAddon =
      typeof parsed === "object" && parsed !== null
        ? (parsed as { addon?: unknown }).addon
        : undefined;
    if (typeof rawAddon !== "string" || rawAddon.length === 0) {
      throw new Error(
        [
          `Invalid @ogmr/node build manifest via OGMR_NODE_MANIFEST: missing non-empty string "addon" field.`,
          `  manifest: ${manifestPath}`,
          `  runtime: ${runtimeSummary(platformTag)}`,
        ].join("\n"),
      );
    }

    const addonPath = path.isAbsolute(rawAddon)
      ? rawAddon
      : path.resolve(path.dirname(manifestPath), rawAddon);
    assertAddonFile(
      addonPath,
      "OGMR_NODE_MANIFEST",
      platformTag,
      `manifest: ${manifestPath}`,
    );
    return {
      path: addonPath,
      source: "OGMR_NODE_MANIFEST",
      platformTag,
    };
  }

  const moduleDir = path.dirname(fileURLToPath(import.meta.url));
  const packageRoot = path.resolve(moduleDir, "..");
  const stagedPath = path.join(
    packageRoot,
    "prebuilds",
    platformTag,
    "ogmr_node.node",
  );

  let stagedIsFile = false;
  try {
    stagedIsFile = statSync(stagedPath).isFile();
  } catch {
    stagedIsFile = false;
  }

  if (!stagedIsFile) {
    throw new Error(
      [
        `Could not locate staged @ogmr/node native addon for platform "${platformTag}".`,
        `  searched: ${stagedPath}`,
        `  runtime: ${runtimeSummary(platformTag)}`,
        `  companion runtime (for shared builds): ${companionLibraryHint()}`,
        `To build and stage the native addon locally:`,
        `  cmake -S bindings/node -B bindings/node/build -DCMAKE_BUILD_TYPE=Release`,
        `  cmake --build bindings/node/build --config Release`,
        `  cmake --install bindings/node/build --config Release --prefix bindings/node`,
        `Or point OGMR_NODE_ADDON to an exact ogmr_node.node file, or OGMR_NODE_MANIFEST to a CMake-generated ogmr-node-<Config>.json file.`,
      ].join("\n"),
    );
  }

  return {
    path: stagedPath,
    source: "prebuilds",
    platformTag,
  };
}

export function loadNativeAddon<T>(): T {
  const resolved = resolveAddon();
  if (
    process.env.OGMR_NODE_DEBUG === "1" ||
    process.env.OGMR_NODE_DEBUG === "true"
  ) {
    process.stderr.write(
      `[ogmr/node] loading addon (${resolved.source}, platform=${resolved.platformTag}): ${resolved.path}\n`,
    );
  }

  try {
    return require(resolved.path) as T;
  } catch (cause) {
    const detail = cause instanceof Error ? cause.message : String(cause);
    throw new Error(
      [
        `Failed to load @ogmr/node native addon (${resolved.source}).`,
        `  addon: ${resolved.path}`,
        `  runtime: ${runtimeSummary(resolved.platformTag)}`,
        `  companion runtime (for shared builds): ensure ${companionLibraryHint()} is co-located next to ogmr_node.node`,
        `  cause: ${detail}`,
      ].join("\n"),
      { cause },
    );
  }
}
