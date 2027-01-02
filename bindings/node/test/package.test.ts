import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import zlib from "node:zlib";

import { getPlatformTag } from "../src/load-addon.ts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PACKAGE_ROOT = path.resolve(__dirname, "..");
const TSC_BIN = path.join(PACKAGE_ROOT, "node_modules", "typescript", "bin", "tsc");

interface NpmPackFile {
  readonly path: string;
  readonly size: number;
  readonly mode: number;
}

interface NpmPackEntry {
  readonly id: string;
  readonly name: string;
  readonly version: string;
  readonly filename: string;
  readonly files: readonly NpmPackFile[];
}

function runNpm(args: readonly string[], cwd: string): string {
  const npmExecPath = process.env.npm_execpath;
  if (
    npmExecPath !== undefined &&
    /\.(?:c|m)?js$/i.test(npmExecPath) &&
    fs.existsSync(npmExecPath)
  ) {
    return execFileSync(process.execPath, [npmExecPath, ...args], {
      cwd,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    });
  }

  if (process.platform === "win32") {
    const bundledNpmCli = path.join(
      path.dirname(process.execPath),
      "node_modules",
      "npm",
      "bin",
      "npm-cli.js",
    );
    if (fs.existsSync(bundledNpmCli)) {
      return execFileSync(process.execPath, [bundledNpmCli, ...args], {
        cwd,
        encoding: "utf8",
        stdio: ["ignore", "pipe", "pipe"],
      });
    }
  }

  return execFileSync("npm", [...args], {
    cwd,
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
  });
}

const STRIPPED_ENV_KEYS = new Set([
  "OGMR_NODE_ADDON",
  "OGMR_NODE_MANIFEST",
  "OGMR_NODE_DEBUG",
]);

function makeCleanEnv(
  overrides: Record<string, string | undefined> = {},
  sourceEnv: NodeJS.ProcessEnv = process.env,
  caseInsensitive: boolean = process.platform === "win32",
): NodeJS.ProcessEnv {
  const env: NodeJS.ProcessEnv = {};
  const overrideNorm = new Set(
    Object.keys(overrides).map((k) => (caseInsensitive ? k.toUpperCase() : k)),
  );

  let preservedPlatformTag: string | undefined;
  for (const [key, value] of Object.entries(sourceEnv)) {
    const norm = caseInsensitive ? key.toUpperCase() : key;
    if (STRIPPED_ENV_KEYS.has(norm)) {
      continue;
    }
    if (norm === "OGMR_NODE_PLATFORM_TAG") {
      if (value !== undefined) {
        preservedPlatformTag = value;
      }
      continue;
    }
    if (overrideNorm.has(norm)) {
      continue;
    }
    env[key] = value;
  }

  if (
    preservedPlatformTag !== undefined &&
    !overrideNorm.has("OGMR_NODE_PLATFORM_TAG")
  ) {
    env.OGMR_NODE_PLATFORM_TAG = preservedPlatformTag;
  }

  for (const [key, value] of Object.entries(overrides)) {
    if (value !== undefined) {
      env[key] = value;
    }
  }
  return env;
}

function readAsciiCString(buf: Buffer, offset: number, limit: number = buf.length): string {
  const endBound = Math.min(limit, buf.length);
  if (offset < 0 || offset >= endBound) {
    return "";
  }
  let end = offset;
  while (end < endBound && buf[end] !== 0) {
    end++;
  }
  return buf.subarray(offset, end).toString("ascii");
}

function detectBinaryFormat(buf: Buffer): "pe" | "elf" | "macho" | "unknown" {
  if (buf.length >= 2 && buf.readUInt16LE(0) === 0x5a4d) {
    return "pe";
  }
  if (
    buf.length >= 4 &&
    buf[0] === 0x7f &&
    buf[1] === 0x45 &&
    buf[2] === 0x4c &&
    buf[3] === 0x46
  ) {
    return "elf";
  }
  if (buf.length >= 4) {
    const magicBe = buf.readUInt32BE(0);
    if (
      magicBe === 0xfeedface ||
      magicBe === 0xcefaedfe ||
      magicBe === 0xfeedfacf ||
      magicBe === 0xcffaedfe ||
      magicBe === 0xcafebabe ||
      magicBe === 0xcafebabf
    ) {
      return "macho";
    }
  }
  return "unknown";
}

function parsePeImportedDlls(buf: Buffer, label: string): string[] {
  assert.ok(buf.length >= 0x40, `PE file too small: ${label}`);
  assert.equal(buf.readUInt16LE(0), 0x5a4d, `missing MZ header: ${label}`);

  const peOffset = buf.readUInt32LE(0x3c);
  assert.ok(peOffset + 24 <= buf.length, `truncated PE header: ${label}`);
  assert.equal(
    buf.readUInt32LE(peOffset),
    0x00004550,
    `missing PE\\0\\0 signature: ${label}`,
  );

  const coffOffset = peOffset + 4;
  const numberOfSections = buf.readUInt16LE(coffOffset + 2);
  const sizeOfOptionalHeader = buf.readUInt16LE(coffOffset + 16);
  const optOffset = coffOffset + 20;
  assert.ok(
    optOffset + sizeOfOptionalHeader <= buf.length,
    `truncated PE optional header: ${label}`,
  );

  const magic = buf.readUInt16LE(optOffset);
  let numRvaOffset: number;
  let dataDirOffset: number;
  if (magic === 0x010b) {
    // PE32
    numRvaOffset = optOffset + 92;
    dataDirOffset = optOffset + 96;
  } else if (magic === 0x020b) {
    // PE32+
    numRvaOffset = optOffset + 108;
    dataDirOffset = optOffset + 112;
  } else {
    throw new Error(`Unsupported PE optional header magic 0x${magic.toString(16)} in ${label}`);
  }

  const numberOfRvaAndSizes = buf.readUInt32LE(numRvaOffset);
  if (numberOfRvaAndSizes <= 1) {
    return [];
  }

  const importRva = buf.readUInt32LE(dataDirOffset + 8);
  const importSize = buf.readUInt32LE(dataDirOffset + 12);
  if (importRva === 0 || importSize === 0) {
    return [];
  }

  const sections: {
    virtualAddress: number;
    virtualSize: number;
    sizeOfRawData: number;
    pointerToRawData: number;
  }[] = [];
  const sectionsOffset = optOffset + sizeOfOptionalHeader;
  for (let i = 0; i < numberOfSections; i++) {
    const s = sectionsOffset + i * 40;
    assert.ok(s + 40 <= buf.length, `truncated PE section table: ${label}`);
    sections.push({
      virtualSize: buf.readUInt32LE(s + 8),
      virtualAddress: buf.readUInt32LE(s + 12),
      sizeOfRawData: buf.readUInt32LE(s + 16),
      pointerToRawData: buf.readUInt32LE(s + 20),
    });
  }

  const rvaToOffset = (rva: number): number => {
    for (const sec of sections) {
      const span = Math.max(sec.virtualSize, sec.sizeOfRawData);
      if (rva >= sec.virtualAddress && rva < sec.virtualAddress + span) {
        const delta = rva - sec.virtualAddress;
        if (delta >= sec.sizeOfRawData) {
          return -1;
        }
        return sec.pointerToRawData + delta;
      }
    }
    return -1;
  };

  const descBase = rvaToOffset(importRva);
  assert.ok(descBase >= 0, `could not map PE import table RVA 0x${importRva.toString(16)} in ${label}`);

  const dlls: string[] = [];
  for (let off = descBase; off + 20 <= buf.length; off += 20) {
    const origFirstThunk = buf.readUInt32LE(off);
    const timeDateStamp = buf.readUInt32LE(off + 4);
    const forwarderChain = buf.readUInt32LE(off + 8);
    const nameRva = buf.readUInt32LE(off + 12);
    const firstThunk = buf.readUInt32LE(off + 16);
    if (
      origFirstThunk === 0 &&
      timeDateStamp === 0 &&
      forwarderChain === 0 &&
      nameRva === 0 &&
      firstThunk === 0
    ) {
      break;
    }
    if (nameRva !== 0) {
      const nameOff = rvaToOffset(nameRva);
      if (nameOff >= 0) {
        const dllName = readAsciiCString(buf, nameOff);
        if (dllName.length > 0) {
          dlls.push(dllName);
        }
      }
    }
  }
  return dlls;
}

function parseElfNeededLibs(buf: Buffer, label: string): string[] {
  assert.ok(
    buf.length >= 52 &&
      buf[0] === 0x7f &&
      buf[1] === 0x45 &&
      buf[2] === 0x4c &&
      buf[3] === 0x46,
    `missing ELF header: ${label}`,
  );

  const eiClass = buf[4];
  const eiData = buf[5];
  assert.ok(eiClass === 1 || eiClass === 2, `unsupported ELF class ${eiClass} in ${label}`);
  assert.ok(eiData === 1 || eiData === 2, `unsupported ELF endianness ${eiData} in ${label}`);

  const is64 = eiClass === 2;
  const isLE = eiData === 1;
  const u16 = (off: number) => (isLE ? buf.readUInt16LE(off) : buf.readUInt16BE(off));
  const u32 = (off: number) => (isLE ? buf.readUInt32LE(off) : buf.readUInt32BE(off));
  const i32 = (off: number) => (isLE ? buf.readInt32LE(off) : buf.readInt32BE(off));
  const u64 = (off: number) =>
    Number(isLE ? buf.readBigUInt64LE(off) : buf.readBigUInt64BE(off));
  const i64 = (off: number) => (isLE ? buf.readBigInt64LE(off) : buf.readBigInt64BE(off));

  assert.ok(buf.length >= (is64 ? 64 : 52), `truncated ELF header: ${label}`);
  const ePhoff = is64 ? u64(32) : u32(28);
  const ePhentsize = is64 ? u16(54) : u16(42);
  const ePhnum = is64 ? u16(56) : u16(44);

  const loads: { pOffset: number; pVaddr: number; pFilesz: number }[] = [];
  let dynOffset = -1;
  let dynSize = 0;

  for (let i = 0; i < ePhnum; i++) {
    const ph = ePhoff + i * ePhentsize;
    assert.ok(ph + ePhentsize <= buf.length, `truncated ELF program header: ${label}`);
    const pType = u32(ph);
    const pOffset = is64 ? u64(ph + 8) : u32(ph + 4);
    const pVaddr = is64 ? u64(ph + 16) : u32(ph + 8);
    const pFilesz = is64 ? u64(ph + 32) : u32(ph + 16);
    if (pType === 1) {
      // PT_LOAD
      loads.push({ pOffset, pVaddr, pFilesz });
    } else if (pType === 2) {
      // PT_DYNAMIC
      dynOffset = pOffset;
      dynSize = pFilesz;
    }
  }

  if (dynOffset < 0 || dynSize === 0) {
    return [];
  }

  const neededOffsets: number[] = [];
  let strtabVaddr = -1;
  const entrySize = is64 ? 16 : 8;
  for (let off = dynOffset; off + entrySize <= dynOffset + dynSize; off += entrySize) {
    const dTag = is64 ? i64(off) : BigInt(i32(off));
    const dVal = is64 ? u64(off + 8) : u32(off + 4);
    if (dTag === 0n) {
      break;
    }
    if (dTag === 1n) {
      // DT_NEEDED
      neededOffsets.push(dVal);
    } else if (dTag === 5n) {
      // DT_STRTAB
      strtabVaddr = dVal;
    }
  }

  if (strtabVaddr < 0 || neededOffsets.length === 0) {
    return [];
  }

  let strtabOffset = -1;
  for (const seg of loads) {
    if (strtabVaddr >= seg.pVaddr && strtabVaddr < seg.pVaddr + seg.pFilesz) {
      strtabOffset = seg.pOffset + (strtabVaddr - seg.pVaddr);
      break;
    }
  }
  assert.ok(
    strtabOffset >= 0,
    `could not map ELF DT_STRTAB vaddr 0x${strtabVaddr.toString(16)} in ${label}`,
  );

  return neededOffsets
    .map((nameOff) => readAsciiCString(buf, strtabOffset + nameOff))
    .filter((s) => s.length > 0);
}

const MACHO_DYLIB_CMDS = new Set([
  0x0000000c, // LC_LOAD_DYLIB
  0x80000018, // LC_LOAD_WEAK_DYLIB
  0x8000001f, // LC_REEXPORT_DYLIB
  0x00000020, // LC_LAZY_LOAD_DYLIB
  0x80000023, // LC_LOAD_UPWARD_DYLIB
]);

function parseMachoNeededLibs(buf: Buffer, label: string): string[] {
  assert.ok(buf.length >= 4, `Mach-O file too small: ${label}`);
  const magicBe = buf.readUInt32BE(0);

  if (magicBe === 0xcafebabe || magicBe === 0xcafebabf) {
    // Universal FAT binary (big-endian header)
    const isFat64 = magicBe === 0xcafebabf;
    assert.ok(buf.length >= 8, `truncated FAT header: ${label}`);
    const nfatArch = buf.readUInt32BE(4);
    const entrySize = isFat64 ? 32 : 20;
    const found = new Set<string>();
    for (let i = 0; i < nfatArch; i++) {
      const entryOff = 8 + i * entrySize;
      assert.ok(entryOff + entrySize <= buf.length, `truncated FAT arch table: ${label}`);
      const sliceOffset = isFat64
        ? Number(buf.readBigUInt64BE(entryOff + 8))
        : buf.readUInt32BE(entryOff + 8);
      const sliceSize = isFat64
        ? Number(buf.readBigUInt64BE(entryOff + 16))
        : buf.readUInt32BE(entryOff + 12);
      assert.ok(
        sliceOffset + sliceSize <= buf.length,
        `FAT slice ${i} out of bounds in ${label}`,
      );
      const slice = buf.subarray(sliceOffset, sliceOffset + sliceSize);
      for (const lib of parseMachoNeededLibs(slice, `${label}[slice ${i}]`)) {
        found.add(lib);
      }
    }
    return [...found];
  }

  let is64: boolean;
  let isLE: boolean;
  if (magicBe === 0xfeedface) {
    is64 = false;
    isLE = false;
  } else if (magicBe === 0xcefaedfe) {
    is64 = false;
    isLE = true;
  } else if (magicBe === 0xfeedfacf) {
    is64 = true;
    isLE = false;
  } else if (magicBe === 0xcffaedfe) {
    is64 = true;
    isLE = true;
  } else {
    throw new Error(`Unsupported Mach-O magic 0x${magicBe.toString(16)} in ${label}`);
  }

  const headerSize = is64 ? 32 : 28;
  assert.ok(buf.length >= headerSize, `truncated Mach-O header: ${label}`);
  const u32 = (off: number) => (isLE ? buf.readUInt32LE(off) : buf.readUInt32BE(off));
  const ncmds = u32(16);
  const sizeofcmds = u32(20);
  assert.ok(
    headerSize + sizeofcmds <= buf.length,
    `truncated Mach-O load commands in ${label}`,
  );

  const libs: string[] = [];
  let cmdOff = headerSize;
  for (let i = 0; i < ncmds; i++) {
    assert.ok(cmdOff + 8 <= buf.length, `truncated Mach-O load command ${i} in ${label}`);
    const cmd = u32(cmdOff);
    const cmdsize = u32(cmdOff + 4);
    assert.ok(
      cmdsize >= 8 && cmdOff + cmdsize <= buf.length,
      `invalid Mach-O load command size ${cmdsize} in ${label}`,
    );
    if (MACHO_DYLIB_CMDS.has(cmd)) {
      assert.ok(cmdsize >= 24, `truncated Mach-O dylib_command in ${label}`);
      const nameOffset = u32(cmdOff + 8);
      if (nameOffset >= 24 && nameOffset < cmdsize) {
        const dylibPath = readAsciiCString(buf, cmdOff + nameOffset, cmdOff + cmdsize);
        if (dylibPath.length > 0) {
          libs.push(path.posix.basename(dylibPath));
        }
      }
    }
    cmdOff += cmdsize;
  }
  return libs;
}

function detectRequiredOgmrRuntimeLibFromBuffer(
  tag: string,
  buf: Buffer,
  label: string,
): string | null {
  const format = detectBinaryFormat(buf);
  if (tag.startsWith("win32-")) {
    assert.equal(
      format,
      "pe",
      `expected PE binary for platform tag "${tag}", got "${format}" (${label})`,
    );
    const matches = parsePeImportedDlls(buf, label)
      .filter((name) => /^(?:lib)?ogmr\.dll$/i.test(name))
      .map((name) => name.toLowerCase());
    const unique = [...new Set(matches)];
    assert.ok(
      unique.length <= 1,
      `ambiguous OGMR DLL imports in ${label}: ${unique.join(", ")}`,
    );
    return unique[0] ?? null;
  }

  if (tag.startsWith("linux-")) {
    assert.equal(
      format,
      "elf",
      `expected ELF binary for platform tag "${tag}", got "${format}" (${label})`,
    );
    const matches: string[] = [];
    for (const entry of parseElfNeededLibs(buf, label)) {
      const slashIdx = entry.lastIndexOf("/");
      const base = slashIdx >= 0 ? entry.slice(slashIdx + 1) : entry;
      if (!/^libogmr\.so(?:\.\d+)*$/.test(base)) {
        continue;
      }
      if (slashIdx >= 0) {
        const prefix = entry.slice(0, slashIdx + 1);
        if (prefix !== "$ORIGIN/" && prefix !== "${ORIGIN}/") {
          throw new Error(
            `Non-relocatable ELF DT_NEEDED path for OGMR in ${label}: "${entry}" ` +
              `(expected bare SONAME or direct $ORIGIN/\${ORIGIN} prefix).`,
          );
        }
      }
      matches.push(base);
    }
    const unique = [...new Set(matches)];
    assert.ok(
      unique.length <= 1,
      `ambiguous OGMR ELF DT_NEEDED entries in ${label}: ${unique.join(", ")}`,
    );
    return unique[0] ?? null;
  }

  if (tag.startsWith("darwin-")) {
    assert.equal(
      format,
      "macho",
      `expected Mach-O binary for platform tag "${tag}", got "${format}" (${label})`,
    );
    const matches = parseMachoNeededLibs(buf, label).filter((name) =>
      /^libogmr(?:\.\d+)*\.dylib$/.test(name),
    );
    const unique = [...new Set(matches)];
    assert.ok(
      unique.length <= 1,
      `ambiguous OGMR Mach-O LC_LOAD_DYLIB entries in ${label}: ${unique.join(", ")}`,
    );
    return unique[0] ?? null;
  }

  throw new Error(`Unsupported platform tag OS family "${tag}" for ${label}`);
}

interface TarEntry {
  readonly name: string;
  readonly typeflag: string;
  readonly size: number;
}

function readTarSize(buf: Buffer, offset: number, length: number): number {
  if ((buf[offset] & 0x80) !== 0) {
    let val = 0n;
    for (let i = 1; i < length; i++) {
      val = (val << 8n) | BigInt(buf[offset + i]);
    }
    return Number(val);
  }
  const raw = readAsciiCString(buf.subarray(offset, offset + length), 0).trim();
  return raw.length === 0 ? 0 : Number.parseInt(raw, 8);
}

function readTarEntries(tarballPath: string): TarEntry[] {
  const tarBuf = zlib.gunzipSync(fs.readFileSync(tarballPath));
  const entries: TarEntry[] = [];
  let offset = 0;
  let paxPath: string | null = null;
  let gnuLongName: string | null = null;

  while (offset + 512 <= tarBuf.length) {
    let allZero = true;
    for (let i = 0; i < 512; i++) {
      if (tarBuf[offset + i] !== 0) {
        allZero = false;
        break;
      }
    }
    if (allZero) {
      break;
    }

    const rawName = readAsciiCString(tarBuf.subarray(offset, offset + 100), 0);
    const rawPrefix = readAsciiCString(tarBuf.subarray(offset + 345, offset + 500), 0);
    const size = readTarSize(tarBuf, offset + 124, 12);
    const typeflag = String.fromCharCode(tarBuf[offset + 156]);
    const dataStart = offset + 512;
    const dataEnd = dataStart + size;
    const nextOffset = dataStart + Math.ceil(size / 512) * 512;

    if (typeflag === "x") {
      const paxText = tarBuf.subarray(dataStart, dataEnd).toString("utf8");
      for (const line of paxText.split("\n")) {
        const idx = line.indexOf(" path=");
        if (idx >= 0) {
          paxPath = line.slice(idx + " path=".length);
        }
      }
    } else if (typeflag === "L") {
      gnuLongName = readAsciiCString(tarBuf.subarray(dataStart, dataEnd), 0);
    } else {
      const fallbackName = rawPrefix.length > 0 ? `${rawPrefix}/${rawName}` : rawName;
      const name = paxPath ?? gnuLongName ?? fallbackName;
      paxPath = null;
      gnuLongName = null;
      entries.push({ name, typeflag, size });
    }

    offset = nextOffset;
  }

  return entries;
}

function assertNoSymlinksRecursive(rootDir: string): void {
  if (!fs.existsSync(rootDir)) {
    return;
  }
  const stack = [rootDir];
  while (stack.length > 0) {
    const dir = stack.pop()!;
    for (const entry of fs.readdirSync(dir)) {
      const fullPath = path.join(dir, entry);
      const stat = fs.lstatSync(fullPath);
      assert.ok(
        !stat.isSymbolicLink(),
        `symlink forbidden in prebuilds directory: ${fullPath}`,
      );
      if (stat.isDirectory()) {
        stack.push(fullPath);
      }
    }
  }
}

function isAllowedPackPath(
  entryPath: string,
  expectedPrebuildsByTag: ReadonlyMap<string, readonly string[]>,
): boolean {
  if (
    entryPath === "package.json" ||
    entryPath === "README.md" ||
    entryPath === "LICENSE" ||
    entryPath === "THIRD_PARTY_NOTICES"
  ) {
    return true;
  }
  if (/^dist\/.+\.(?:js|d\.ts)$/.test(entryPath)) {
    return true;
  }
  const prebuildMatch = /^prebuilds\/([^/]+)\/([^/]+)$/.exec(entryPath);
  if (prebuildMatch !== null) {
    const [, tag, fileName] = prebuildMatch;
    const expectedFiles = expectedPrebuildsByTag.get(tag);
    if (expectedFiles !== undefined && expectedFiles.includes(fileName)) {
      return true;
    }
  }
  return false;
}

function buildSyntheticPe64(dllNames: readonly string[]): Buffer {
  const buf = Buffer.alloc(0x600, 0);
  buf.writeUInt16LE(0x5a4d, 0); // MZ
  const peOffset = 0x80;
  buf.writeUInt32LE(peOffset, 0x3c);
  buf.writeUInt32LE(0x00004550, peOffset); // PE\0\0

  const coffOffset = peOffset + 4;
  buf.writeUInt16LE(1, coffOffset + 2); // NumberOfSections
  buf.writeUInt16LE(0xf0, coffOffset + 16); // SizeOfOptionalHeader

  const optOffset = coffOffset + 20;
  buf.writeUInt16LE(0x020b, optOffset); // PE32+
  buf.writeUInt32LE(16, optOffset + 108); // NumberOfRvaAndSizes

  const sectionRva = 0x2000;
  const sectionFileOff = 0x200;
  const sectionSize = 0x400;

  if (dllNames.length > 0) {
    buf.writeUInt32LE(sectionRva, optOffset + 112 + 8); // Import Table RVA
    buf.writeUInt32LE((dllNames.length + 1) * 20, optOffset + 112 + 12);
  }

  const secOff = optOffset + 0xf0;
  buf.writeUInt32LE(sectionSize, secOff + 8); // VirtualSize
  buf.writeUInt32LE(sectionRva, secOff + 12); // VirtualAddress
  buf.writeUInt32LE(sectionSize, secOff + 16); // SizeOfRawData
  buf.writeUInt32LE(sectionFileOff, secOff + 20); // PointerToRawData

  let strCursor = sectionFileOff + (dllNames.length + 1) * 20;
  for (let i = 0; i < dllNames.length; i++) {
    const descOff = sectionFileOff + i * 20;
    const nameRva = sectionRva + (strCursor - sectionFileOff);
    buf.writeUInt32LE(nameRva, descOff + 12); // Name RVA
    buf.writeUInt32LE(sectionRva, descOff + 16); // FirstThunk (non-zero)
    buf.write(dllNames[i], strCursor, "ascii");
    strCursor += dllNames[i].length + 1;
  }
  return buf;
}

function buildSyntheticElf64Le(neededLibs: readonly string[]): Buffer {
  const buf = Buffer.alloc(0x400, 0);
  buf[0] = 0x7f;
  buf[1] = 0x45;
  buf[2] = 0x4c;
  buf[3] = 0x46;
  buf[4] = 2; // ELFCLASS64
  buf[5] = 1; // ELFDATA2LSB

  buf.writeBigUInt64LE(64n, 32); // e_phoff
  buf.writeUInt16LE(56, 54); // e_phentsize
  buf.writeUInt16LE(2, 56); // e_phnum

  const baseVaddr = 0x10000;
  const dynFileOff = 0x100;
  const strtabFileOff = 0x200;

  // Phdr 0: PT_LOAD covering full buffer
  const ph0 = 64;
  buf.writeUInt32LE(1, ph0); // PT_LOAD
  buf.writeBigUInt64LE(0n, ph0 + 8); // p_offset
  buf.writeBigUInt64LE(BigInt(baseVaddr), ph0 + 16); // p_vaddr
  buf.writeBigUInt64LE(BigInt(buf.length), ph0 + 32); // p_filesz

  // Phdr 1: PT_DYNAMIC
  const ph1 = 64 + 56;
  buf.writeUInt32LE(2, ph1); // PT_DYNAMIC
  buf.writeBigUInt64LE(BigInt(dynFileOff), ph1 + 8);
  buf.writeBigUInt64LE(BigInt(baseVaddr + dynFileOff), ph1 + 16);
  buf.writeBigUInt64LE(0x100n, ph1 + 32);

  let dynCursor = dynFileOff;
  buf.writeBigInt64LE(5n, dynCursor); // DT_STRTAB
  buf.writeBigUInt64LE(BigInt(baseVaddr + strtabFileOff), dynCursor + 8);
  dynCursor += 16;

  let strCursor = 1; // reserve byte 0 as empty NUL string
  for (const lib of neededLibs) {
    buf.write(lib, strtabFileOff + strCursor, "ascii");
    buf.writeBigInt64LE(1n, dynCursor); // DT_NEEDED
    buf.writeBigUInt64LE(BigInt(strCursor), dynCursor + 8);
    dynCursor += 16;
    strCursor += lib.length + 1;
  }
  buf.writeBigInt64LE(0n, dynCursor); // DT_NULL
  return buf;
}

function assertPlatformFilesMatchAddon(
  tag: string,
  addonBytes: Buffer,
  presentFiles: readonly string[],
  label: string,
): readonly string[] {
  const requiredCompanion = detectRequiredOgmrRuntimeLibFromBuffer(
    tag,
    addonBytes,
    label,
  );
  const expectedFiles =
    requiredCompanion !== null
      ? ["ogmr_node.node", requiredCompanion].sort()
      : ["ogmr_node.node"];
  assert.deepEqual(
    [...presentFiles].sort(),
    expectedFiles,
    `prebuilds/${tag}/ files must match addon linkage ` +
      `(detected companion=${requiredCompanion ?? "none (static)"})`,
  );
  return expectedFiles;
}

function buildSyntheticMacho64Le(
  dylibPaths: readonly string[],
  cmdType: number = 0x0000000c,
): Buffer {
  const cmds: Buffer[] = [];
  for (const dylibPath of dylibPaths) {
    const rawLen = 24 + dylibPath.length + 1;
    const cmdsize = Math.ceil(rawLen / 8) * 8;
    const cmd = Buffer.alloc(cmdsize, 0);
    cmd.writeUInt32LE(cmdType >>> 0, 0);
    cmd.writeUInt32LE(cmdsize, 4);
    cmd.writeUInt32LE(24, 8); // dylib.name.offset
    cmd.write(dylibPath, 24, "ascii");
    cmds.push(cmd);
  }
  const cmdsBuf = Buffer.concat(cmds);
  const header = Buffer.alloc(32, 0);
  header.writeUInt32LE(0xfeedfacf, 0); // MH_MAGIC_64 little-endian
  header.writeUInt32LE(dylibPaths.length, 16); // ncmds
  header.writeUInt32LE(cmdsBuf.length, 20); // sizeofcmds
  return Buffer.concat([header, cmdsBuf]);
}

function buildSyntheticFat32(slice: Buffer): Buffer {
  const sliceOffset = 0x40;
  const header = Buffer.alloc(sliceOffset, 0);
  header.writeUInt32BE(0xcafebabe, 0); // FAT_MAGIC
  header.writeUInt32BE(1, 4); // nfat_arch
  header.writeUInt32BE(sliceOffset, 8 + 8); // fat_arch[0].offset
  header.writeUInt32BE(slice.length, 8 + 12); // fat_arch[0].size
  return Buffer.concat([header, slice]);
}

describe("@ogmr/node detached packaging and loader contract", () => {
  const platformTag = getPlatformTag();
  let tempRoot = "";
  let packDir = "";
  let consumerDir = "";
  let packEntry: NpmPackEntry;
  let tarballPath = "";
  let installedPkgDir = "";

  before(() => {
    tempRoot = fs.mkdtempSync(path.join(os.tmpdir(), "ogmr-node-pkg-test-"));
    packDir = path.join(tempRoot, "pack");
    consumerDir = path.join(tempRoot, "consumer");
    fs.mkdirSync(packDir, { recursive: true });
    fs.mkdirSync(consumerDir, { recursive: true });

    const packJson = runNpm(
      ["pack", "--json", "--pack-destination", packDir],
      PACKAGE_ROOT,
    );
    const parsed = JSON.parse(packJson) as NpmPackEntry[];
    assert.equal(parsed.length, 1, "npm pack --json must return one package entry");
    packEntry = parsed[0];
    tarballPath = path.join(packDir, packEntry.filename);
    assert.ok(fs.existsSync(tarballPath), `packed tarball missing at ${tarballPath}`);

    fs.writeFileSync(
      path.join(consumerDir, "package.json"),
      JSON.stringify(
        {
          name: "ogmr-detached-consumer",
          version: "1.0.0",
          private: true,
          type: "module",
        },
        null,
        2,
      ) + "\n",
      "utf8",
    );

    runNpm(
      ["install", "--offline", "--no-audit", "--no-fund", tarballPath],
      consumerDir,
    );

    installedPkgDir = path.join(consumerDir, "node_modules", "@ogmr", "node");
    const pkgStat = fs.lstatSync(installedPkgDir);
    assert.ok(
      pkgStat.isDirectory() && !pkgStat.isSymbolicLink(),
      "installed @ogmr/node must be unpacked as real files, not a symlink",
    );
  });

  after(() => {
    if (tempRoot.length > 0) {
      fs.rmSync(tempRoot, { recursive: true, force: true });
    }
  });

  it("tarball contains only allowlisted distribution files, exact per-platform linkage parity, and zero symlinks or build artifacts", () => {
    const filePaths = packEntry.files.map((f) => f.path);
    const fileSet = new Set(filePaths);

    const stagedPrebuildsRoot = path.join(PACKAGE_ROOT, "prebuilds");
    assert.ok(
      fs.existsSync(stagedPrebuildsRoot) && fs.statSync(stagedPrebuildsRoot).isDirectory(),
      `prebuilds directory missing at "${stagedPrebuildsRoot}". ` +
        `Stage via "cmake --install <build> --config Release --prefix bindings/node".`,
    );

    // Zero symlinks in staged prebuilds/, unpacked node_modules/, and inside the .tgz archive.
    assertNoSymlinksRecursive(stagedPrebuildsRoot);
    assertNoSymlinksRecursive(path.join(installedPkgDir, "prebuilds"));

    const tarEntries = readTarEntries(tarballPath);
    assert.ok(tarEntries.length > 0, "packed tarball must contain entries");
    for (const entry of tarEntries) {
      assert.notEqual(
        entry.typeflag,
        "2",
        `tarball contains forbidden symlink entry: "${entry.name}"`,
      );
      assert.notEqual(
        entry.typeflag,
        "1",
        `tarball contains forbidden hardlink entry: "${entry.name}"`,
      );
    }

    // Inspect EVERY staged platform directory independently by binary magic & dynamic imports.
    const stagedTagEntries = fs.readdirSync(stagedPrebuildsRoot).sort();
    assert.ok(
      stagedTagEntries.length > 0,
      `no staged platform directories found under "${stagedPrebuildsRoot}"`,
    );

    const expectedPrebuildsByTag = new Map<string, readonly string[]>();
    for (const tag of stagedTagEntries) {
      assert.ok(
        /^[A-Za-z0-9][A-Za-z0-9._-]*$/.test(tag) && !tag.includes(".."),
        `invalid platform tag directory name under prebuilds/: "${tag}"`,
      );
      const tagDir = path.join(stagedPrebuildsRoot, tag);
      const tagStat = fs.lstatSync(tagDir);
      assert.ok(
        tagStat.isDirectory() && !tagStat.isSymbolicLink(),
        `expected platform directory under prebuilds/, got non-directory: "${tag}"`,
      );

      const addonPath = path.join(tagDir, "ogmr_node.node");
      assert.ok(
        fs.existsSync(addonPath) && fs.lstatSync(addonPath).isFile(),
        `staged native addon missing at "${addonPath}"`,
      );

      const addonBytes = fs.readFileSync(addonPath);
      const requiredCompanion = detectRequiredOgmrRuntimeLibFromBuffer(
        tag,
        addonBytes,
        addonPath,
      );
      const expectedFiles =
        requiredCompanion !== null
          ? ["ogmr_node.node", requiredCompanion].sort()
          : ["ogmr_node.node"];
      expectedPrebuildsByTag.set(tag, expectedFiles);

      const stagedFiles = fs.readdirSync(tagDir).sort();
      assert.deepEqual(
        stagedFiles,
        expectedFiles,
        `staged prebuilds/${tag}/ files must match addon linkage ` +
          `(detected companion=${requiredCompanion ?? "none (static)"})`,
      );

      const platformPrefix = `prebuilds/${tag}/`;
      const tarPlatformFiles = filePaths
        .filter((p) => p.startsWith(platformPrefix))
        .map((p) => p.slice(platformPrefix.length))
        .sort();
      assert.deepEqual(
        tarPlatformFiles,
        expectedFiles,
        `tarball prebuilds/${tag}/ files must match addon linkage ` +
          `(detected companion=${requiredCompanion ?? "none (static)"})`,
      );

      const installedPlatformFiles = fs
        .readdirSync(path.join(installedPkgDir, "prebuilds", tag))
        .sort();
      assert.deepEqual(
        installedPlatformFiles,
        expectedFiles,
        `unpacked prebuilds/${tag}/ files must match addon linkage`,
      );

      if (requiredCompanion !== null) {
        const compStat = fs.lstatSync(path.join(tagDir, requiredCompanion));
        assert.ok(
          compStat.isFile() && !compStat.isSymbolicLink(),
          `companion library "${requiredCompanion}" under prebuilds/${tag}/ must be a regular file`,
        );
      }
    }

    assert.ok(
      expectedPrebuildsByTag.has(platformTag),
      `active host platform "${platformTag}" is missing from staged prebuilds/ ` +
        `(found: ${stagedTagEntries.join(", ")})`,
    );

    const requiredEntries = [
      "package.json",
      "README.md",
      "LICENSE",
      "THIRD_PARTY_NOTICES",
      "dist/index.js",
      "dist/index.d.ts",
      "dist/load-addon.js",
      "dist/load-addon.d.ts",
      ...[...expectedPrebuildsByTag.entries()].flatMap(([tag, files]) =>
        files.map((fileName) => `prebuilds/${tag}/${fileName}`),
      ),
    ];

    for (const required of requiredEntries) {
      assert.ok(
        fileSet.has(required),
        `tarball is missing required file "${required}". ` +
          `Stage native binaries via "cmake --install <build> --config Release --prefix bindings/node" ` +
          `and compile JS via "npm run build". Actual entries: ${filePaths.join(", ")}`,
      );
    }

    const forbiddenPatterns = [
      /^build\//,
      /^src\//,
      /^test\//,
      /^native\//,
      /^node_modules\//,
      /CMakeCache\.txt$/i,
      /CMakeLists\.txt$/i,
      /^tsconfig(?:\.build)?\.json$/,
      /^package-lock\.json$/,
      /\.(?:obj|o|lib|exp|pdb|a|cpp|c|h|hpp)$/i,
    ];

    for (const entryPath of filePaths) {
      assert.ok(
        isAllowedPackPath(entryPath, expectedPrebuildsByTag),
        `tarball contains unexpected non-allowlisted entry: "${entryPath}"`,
      );
      for (const pattern of forbiddenPatterns) {
        assert.ok(
          !pattern.test(entryPath),
          `tarball contains forbidden build/source entry: "${entryPath}"`,
        );
      }
    }

    const unpackedPkgJson = JSON.parse(
      fs.readFileSync(path.join(installedPkgDir, "package.json"), "utf8"),
    ) as { dependencies?: Record<string, string> };
    assert.equal(
      unpackedPkgJson.dependencies,
      undefined,
      "@ogmr/node must declare zero runtime dependencies",
    );
  });

  it("validates PE/MinGW, ELF, and Mach-O parsers, strict cross-platform allowlist, and case-insensitive Windows env sanitization", () => {
    // PE32+ (MinGW libogmr.dll, MSVC OGMR.DLL, and static)
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "win32-x64",
        buildSyntheticPe64(["KERNEL32.dll", "libogmr.dll"]),
        "synthetic-mingw.node",
      ),
      "libogmr.dll",
    );
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "win32-x64",
        buildSyntheticPe64(["KERNEL32.dll", "OGMR.DLL"]),
        "synthetic-msvc.node",
      ),
      "ogmr.dll",
    );
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "win32-x64",
        buildSyntheticPe64(["KERNEL32.dll"]),
        "synthetic-static-win.node",
      ),
      null,
    );

    // ELF64 LE (bare SONAME, $ORIGIN/${ORIGIN} relocatable DT_NEEDED, non-relocatable rejection, static)
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "linux-x64-gnu",
        buildSyntheticElf64Le(["libc.so.6", "libogmr.so.1"]),
        "synthetic-linux.node",
      ),
      "libogmr.so.1",
    );
    const elfOriginBuf = buildSyntheticElf64Le(["libc.so.6", "$ORIGIN/libogmr.so.1"]);
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "linux-x64-gnu",
        elfOriginBuf,
        "synthetic-linux-origin.node",
      ),
      "libogmr.so.1",
    );
    assert.throws(
      () =>
        assertPlatformFilesMatchAddon(
          "linux-x64-gnu",
          elfOriginBuf,
          ["ogmr_node.node"],
          "synthetic-linux-origin.node",
        ),
      /prebuilds\/linux-x64-gnu\/ files must match addon linkage/,
    );
    assert.deepEqual(
      assertPlatformFilesMatchAddon(
        "linux-x64-gnu",
        elfOriginBuf,
        ["ogmr_node.node", "libogmr.so.1"],
        "synthetic-linux-origin.node",
      ),
      ["libogmr.so.1", "ogmr_node.node"],
    );
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "linux-x64-gnu",
        buildSyntheticElf64Le(["libc.so.6", "${ORIGIN}/libogmr.so.1"]),
        "synthetic-linux-braced-origin.node",
      ),
      "libogmr.so.1",
    );
    assert.throws(
      () =>
        detectRequiredOgmrRuntimeLibFromBuffer(
          "linux-x64-gnu",
          buildSyntheticElf64Le(["libc.so.6", "/usr/lib/libogmr.so.1"]),
          "synthetic-linux-abs.node",
        ),
      /Non-relocatable ELF DT_NEEDED path/,
    );
    assert.throws(
      () =>
        detectRequiredOgmrRuntimeLibFromBuffer(
          "linux-x64-gnu",
          buildSyntheticElf64Le(["libc.so.6", "../libogmr.so.1"]),
          "synthetic-linux-rel.node",
        ),
      /Non-relocatable ELF DT_NEEDED path/,
    );
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "linux-x64-gnu",
        buildSyntheticElf64Le(["libc.so.6"]),
        "synthetic-static-linux.node",
      ),
      null,
    );

    // Mach-O 64-bit LE, LC_LOAD_UPWARD_DYLIB (0x80000023), and universal FAT32
    const machoSlice = buildSyntheticMacho64Le([
      "/usr/lib/libSystem.B.dylib",
      "@rpath/libogmr.1.dylib",
    ]);
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "darwin-arm64",
        machoSlice,
        "synthetic-darwin.node",
      ),
      "libogmr.1.dylib",
    );
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "darwin-arm64",
        buildSyntheticFat32(machoSlice),
        "synthetic-darwin-fat.node",
      ),
      "libogmr.1.dylib",
    );
    const machoUpwardBuf = buildSyntheticMacho64Le(
      ["/usr/lib/libSystem.B.dylib", "@rpath/libogmr.1.dylib"],
      0x80000023,
    );
    assert.equal(
      detectRequiredOgmrRuntimeLibFromBuffer(
        "darwin-arm64",
        machoUpwardBuf,
        "synthetic-darwin-upward.node",
      ),
      "libogmr.1.dylib",
    );
    assert.throws(
      () =>
        assertPlatformFilesMatchAddon(
          "darwin-arm64",
          machoUpwardBuf,
          ["ogmr_node.node"],
          "synthetic-darwin-upward.node",
        ),
      /prebuilds\/darwin-arm64\/ files must match addon linkage/,
    );
    assert.deepEqual(
      assertPlatformFilesMatchAddon(
        "darwin-arm64",
        machoUpwardBuf,
        ["ogmr_node.node", "libogmr.1.dylib"],
        "synthetic-darwin-upward.node",
      ),
      ["libogmr.1.dylib", "ogmr_node.node"],
    );

    // Format-to-tag mismatch rejected
    assert.throws(
      () =>
        detectRequiredOgmrRuntimeLibFromBuffer(
          "linux-x64-gnu",
          buildSyntheticPe64(["ogmr.dll"]),
          "mismatched-pe-in-linux.node",
        ),
      /expected ELF binary/,
    );

    // Cross-platform allowlist strictly rejects mismatched or duplicate versioned libraries
    const expectedMap = new Map<string, readonly string[]>([
      ["linux-x64-gnu", ["libogmr.so.1", "ogmr_node.node"]],
      ["darwin-arm64", ["libogmr.1.dylib", "ogmr_node.node"]],
    ]);
    assert.equal(isAllowedPackPath("prebuilds/linux-x64-gnu/libogmr.so.1", expectedMap), true);
    assert.equal(isAllowedPackPath("prebuilds/linux-x64-gnu/ogmr.dll", expectedMap), false);
    assert.equal(isAllowedPackPath("prebuilds/linux-x64-gnu/libogmr.so.1.0.0", expectedMap), false);
    assert.equal(isAllowedPackPath("prebuilds/darwin-arm64/libogmr.1.0.0.dylib", expectedMap), false);
    assert.equal(isAllowedPackPath("prebuilds/unknown-tag/ogmr_node.node", expectedMap), false);

    // Case-insensitive env sanitization on Windows
    const cleanedWin = makeCleanEnv(
      {},
      {
        ogmr_node_addon: "C:\\nonexistent\\bad.node",
        Ogmr_Node_Manifest: "C:\\nonexistent\\bad.json",
        ogmr_node_debug: "1",
        ogmr_node_platform_tag: "win32-x64",
        PATH: "C:\\Windows",
      },
      true,
    );
    assert.equal(
      Object.keys(cleanedWin).some((k) => k.toUpperCase() === "OGMR_NODE_ADDON"),
      false,
      "lowercase ogmr_node_addon must be stripped on Windows",
    );
    assert.equal(
      Object.keys(cleanedWin).some((k) => k.toUpperCase() === "OGMR_NODE_MANIFEST"),
      false,
      "mixed-case Ogmr_Node_Manifest must be stripped on Windows",
    );
    assert.equal(
      Object.keys(cleanedWin).some((k) => k.toUpperCase() === "OGMR_NODE_DEBUG"),
      false,
      "lowercase ogmr_node_debug must be stripped on Windows",
    );
    assert.equal(cleanedWin.OGMR_NODE_PLATFORM_TAG, "win32-x64");

    // Live child process check: lowercase ogmr_node_addon in sourceEnv must not redirect child
    const pollutedSource: NodeJS.ProcessEnv = {
      ...process.env,
      ogmr_node_addon: path.join(consumerDir, "bad-lowercase.node"),
    };
    const childEnv = makeCleanEnv({}, pollutedSource);
    const liveRes = spawnSync(
      process.execPath,
      [
        "--input-type=module",
        "-e",
        "import('@ogmr/node').then((m) => { if (m.VERSION.major !== 1) process.exit(2); });",
      ],
      { cwd: consumerDir, env: childEnv, encoding: "utf8" },
    );
    assert.equal(
      liveRes.status,
      0,
      `detached child redirected by lowercase ogmr_node_addon:\n${liveRes.stderr}`,
    );
  });

  it("loads from unpacked node_modules without OGMR_NODE_ADDON and executes conserved flow", () => {
    const smokeScript = path.join(consumerDir, "smoke.mjs");
    fs.writeFileSync(
      smokeScript,
      `
import assert from "node:assert/strict";
import {
  AdapterBuilder,
  CloseReason,
  Context,
  Execution,
  ExecutionState,
  ExitKind,
  FlowKind,
  GraphBuilder,
  LexiconBuilder,
  StepMode,
  VERSION,
  decodeJsonLocus,
  encodeJsonLocus,
} from "@ogmr/node";

assert.equal(VERSION.major, 1);
assert.equal(VERSION.minor, 1);
assert.equal(VERSION.patch, 0);

const locusBytes = encodeJsonLocus({ room: "alpha", x: 3 });
assert.deepEqual(decodeJsonLocus(locusBytes), { room: "alpha", x: 3 });

const world = {
  supplied: 0,
  consumed: 0,
  inOpened: 0,
  inClosed: 0,
  outOpened: 0,
  outClosed: 0,
  inCloseReason: -1,
  outCloseReason: -1,
  outFlowKind: -1,
};

{
  using ctx = new Context();

  using lb = new LexiconBuilder(ctx);
  const mana = lb.addMeasure("mana");
  const bolt = lb.addConcept({ name: "bolt", allowedMeasures: [mana] });
  using lex = lb.build();

  using gb = new GraphBuilder(lex);
  const nIn = gb.addNode({ measureId: mana, threshold: 0 });
  const nOut = gb.addNode({ measureId: mana, conceptId: bolt, threshold: 0 });
  gb.addChannel({ fromNodeId: nIn, toNodeId: nOut, exitKind: ExitKind.NONE, weight: 1.0 });
  using graph = gb.build();

  using ab = new AdapterBuilder(ctx);
  ab.setInChannelOpen((w) => {
    w.inOpened++;
  })
    .setInChannelStep((w, _info, stepCtx) => {
      if (w.supplied === 0) {
        stepCtx.supply(100.0);
        w.supplied += 100.0;
        stepCtx.close();
      }
    })
    .setInChannelClose((w, info) => {
      w.inClosed++;
      w.inCloseReason = info.reason;
    })
    .setOutChannelOpen((w, info) => {
      w.outOpened++;
      w.outFlowKind = info.flowKind;
    })
    .setOutChannelPulse((w, info, outCtx) => {
      w.consumed += info.budget;
      outCtx?.consume(info.budget);
    })
    .setOutChannelStream((w, info, outCtx) => {
      w.consumed += info.budget;
      outCtx?.consume(info.budget);
    })
    .setOutChannelClose((w, info) => {
      w.outClosed++;
      w.outCloseReason = info.reason;
    });
  using adapter = ab.build();

  using exec = new Execution(graph, adapter, {
    initialLocus: locusBytes,
    sourceTag: 42n,
    stepMode: StepMode.EXACT_SUBSTEP,
  });

  let steps = 0;
  while (exec.getState() === ExecutionState.ACTIVE && steps < 4) {
    exec.step(1.0, world);
    steps++;
  }

  assert.ok(steps >= 1 && steps <= 2, \`expected 1-2 steps to finish, got \${steps}\`);
  assert.equal(exec.getState(), ExecutionState.FINISHED);
}

assert.equal(world.inOpened, 1);
assert.equal(world.inClosed, 1);
assert.equal(world.inCloseReason, CloseReason.BY_WORLD);
assert.equal(world.outOpened, 1);
assert.equal(world.outFlowKind, FlowKind.CONTINUOUS);
assert.equal(world.outClosed, 1);
assert.equal(world.outCloseReason, CloseReason.DEPLETED);
assert.equal(world.supplied, 100.0);
assert.equal(world.consumed, 100.0);
`,
      "utf8",
    );

    const res = spawnSync(process.execPath, [smokeScript], {
      cwd: consumerDir,
      env: makeCleanEnv(),
      encoding: "utf8",
    });

    assert.equal(
      res.status,
      0,
      `detached consumer failed (exit=${res.status}):\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`,
    );
  });

  it("rejects invalid OGMR_NODE_ADDON and OGMR_NODE_MANIFEST without silent fallback, and supports valid manifest & debug logging", () => {
    const importOnly = "import('@ogmr/node').then((m) => { if (m.VERSION.major !== 1) process.exit(2); });";

    // 1. Directory path in OGMR_NODE_ADDON -> must fail explicitly
    const dirRes = spawnSync(process.execPath, ["--input-type=module", "-e", importOnly], {
      cwd: consumerDir,
      env: makeCleanEnv({ OGMR_NODE_ADDON: consumerDir }),
      encoding: "utf8",
    });
    assert.notEqual(dirRes.status, 0, "directory OGMR_NODE_ADDON must fail");
    assert.match(dirRes.stderr, /OGMR_NODE_ADDON/);
    assert.match(dirRes.stderr, /directory/i);

    // 2. Missing file in OGMR_NODE_ADDON -> must fail explicitly
    const missingAddon = path.join(consumerDir, "does-not-exist.node");
    const missingRes = spawnSync(process.execPath, ["--input-type=module", "-e", importOnly], {
      cwd: consumerDir,
      env: makeCleanEnv({ OGMR_NODE_ADDON: missingAddon }),
      encoding: "utf8",
    });
    assert.notEqual(missingRes.status, 0, "missing OGMR_NODE_ADDON must fail");
    assert.match(missingRes.stderr, /OGMR_NODE_ADDON/);
    assert.match(missingRes.stderr, /does not exist|cannot be accessed/i);

    // 3. Non-.node file in OGMR_NODE_ADDON -> must fail explicitly
    const wrongExtRes = spawnSync(process.execPath, ["--input-type=module", "-e", importOnly], {
      cwd: consumerDir,
      env: makeCleanEnv({ OGMR_NODE_ADDON: path.join(consumerDir, "package.json") }),
      encoding: "utf8",
    });
    assert.notEqual(wrongExtRes.status, 0, "non-.node OGMR_NODE_ADDON must fail");
    assert.match(wrongExtRes.stderr, /\.node/);

    // 4. Missing manifest in OGMR_NODE_MANIFEST -> must fail explicitly
    const missingManifestRes = spawnSync(process.execPath, ["--input-type=module", "-e", importOnly], {
      cwd: consumerDir,
      env: makeCleanEnv({ OGMR_NODE_MANIFEST: path.join(consumerDir, "no-manifest.json") }),
      encoding: "utf8",
    });
    assert.notEqual(missingManifestRes.status, 0, "missing OGMR_NODE_MANIFEST must fail");
    assert.match(missingManifestRes.stderr, /OGMR_NODE_MANIFEST/);

    // 5. Valid manifest in OGMR_NODE_MANIFEST + OGMR_NODE_DEBUG=1 -> must succeed and log path
    const manifestPath = path.join(consumerDir, "ogmr-node-Release.json");
    const stagedAddonPath = path.join(
      installedPkgDir,
      "prebuilds",
      platformTag,
      "ogmr_node.node",
    );
    fs.writeFileSync(
      manifestPath,
      JSON.stringify({ addon: stagedAddonPath, platform: platformTag, config: "Release" }),
      "utf8",
    );

    const validManifestRes = spawnSync(process.execPath, ["--input-type=module", "-e", importOnly], {
      cwd: consumerDir,
      env: makeCleanEnv({
        OGMR_NODE_MANIFEST: manifestPath,
        OGMR_NODE_DEBUG: "1",
      }),
      encoding: "utf8",
    });
    assert.equal(
      validManifestRes.status,
      0,
      `valid OGMR_NODE_MANIFEST failed:\n${validManifestRes.stderr}`,
    );
    assert.match(validManifestRes.stderr, /\[ogmr\/node\] loading addon \(OGMR_NODE_MANIFEST/);
    assert.ok(validManifestRes.stderr.includes("ogmr_node.node"));
  });

  it("emitted dist/index.d.ts compiles cleanly from a detached TypeScript consumer", () => {
    assert.ok(fs.existsSync(TSC_BIN), `TypeScript compiler not found at ${TSC_BIN}`);

    const consumerTs = path.join(consumerDir, "consumer.ts");
    const consumerTsConfig = path.join(consumerDir, "tsconfig.json");

    fs.writeFileSync(
      consumerTs,
      `
import {
  AdapterBuilder,
  AdapterStrictFlags,
  CloseReason,
  Context,
  DiagnosticCode,
  Execution,
  ExecutionState,
  ExitKind,
  FlowKind,
  GraphBuilder,
  JsonErrorCode,
  LexiconBuilder,
  LOCUS_TAG_ANY,
  OgmrError,
  Status,
  StepMode,
  UnhandledLocusPolicy,
  ValidationErrorCode,
  VERSION,
  decodeJsonLocus,
  encodeJsonLocus,
} from "@ogmr/node";
import type {
  Adapter,
  ClassifyLocusFn,
  ContextDesc,
  ExecutionDesc,
  Graph,
  InHandler,
  JsonError,
  Lexicon,
  LocusTag,
  OutChannelContext,
  OutChannelStreamInfo,
  OutConceptHandler,
  OutHandler,
  OutNoneHandler,
  ValidationError,
} from "@ogmr/node";

interface MyWorld {
  total: number;
}

export function buildAndStep(desc: ContextDesc, execDesc: ExecutionDesc): number {
  using ctx = new Context(desc);
  using lb = new LexiconBuilder(ctx);
  const mana = lb.addMeasure("mana");
  const beam = lb.addConcept({ name: "beam", allowedMeasures: [mana] });
  const lex: Lexicon = lb.build();
  using _lex = lex;

  using gb = new GraphBuilder(lex);
  const n1 = gb.addNode({ measureId: mana });
  const n2 = gb.addNode({ measureId: mana, conceptId: beam });
  gb.addChannel({ fromNodeId: n1, toNodeId: n2, exitKind: ExitKind.NONE, weight: 1 });
  const graph: Graph = gb.build();
  using _graph = graph;

  const classify: ClassifyLocusFn<MyWorld> = (_w, _locus): LocusTag => LOCUS_TAG_ANY;
  const inH: InHandler<MyWorld> = {
    step: (_w, _info, stepCtx) => {
      stepCtx.supply(10);
      stepCtx.close();
    },
  };
  const outConceptH: OutConceptHandler<MyWorld> = {
    open: () => {},
    pulse: () => {},
    stream: (w: MyWorld, info: OutChannelStreamInfo, outCtx: OutChannelContext | null) => {
      w.total += info.budget;
      outCtx?.consume(info.budget);
    },
    close: (_w, info) => {
      const _closed: boolean = info.reason === CloseReason.DEPLETED;
      void _closed;
    },
  };
  const outNoneH: OutNoneHandler<MyWorld> = {
    pulse: () => {},
    stream: () => {},
  };
  const outAnyH: OutHandler<MyWorld> = outConceptH;

  using ab = new AdapterBuilder<MyWorld>(ctx);
  ab.setStrictFlags(AdapterStrictFlags.DEFAULT | AdapterStrictFlags.LOCUS_TOTAL)
    .setUnhandledLocusPolicy(UnhandledLocusPolicy.REST)
    .setClassifyLocus(classify)
    .setInHandler(LOCUS_TAG_ANY, mana, inH)
    .setOutHandler(LOCUS_TAG_ANY, mana, beam, outAnyH)
    .setOutHandler(LOCUS_TAG_ANY, mana, 0, outNoneH)
    .setMergeLociForLocus(1, () => false);
  const adapter: Adapter<MyWorld> = ab.build();
  using _adapter = adapter;

  const preflight: ValidationError | null = adapter.validateGraph(graph);
  void preflight;

  using exec = new Execution<MyWorld>(graph, adapter, {
    ...execDesc,
    initialLocus: encodeJsonLocus({ tag: "detached" }),
    stepMode: StepMode.FIXED,
  });

  const world: MyWorld = { total: 0 };
  try {
    exec.step(1.0, world);
  } catch (err: unknown) {
    if (err instanceof OgmrError) {
      const _st: Status = err.status;
      const _je: JsonError | undefined = err.jsonError;
      const _ve: ValidationError | undefined = err.validationError;
      void _st;
      void _je;
      void _ve;
    }
  }

  const _enums = [
    VERSION.packed,
    ExecutionState.FINISHED,
    FlowKind.CONTINUOUS,
    DiagnosticCode.UNHANDLED_LOCUS,
    JsonErrorCode.NONE,
    ValidationErrorCode.UNHANDLED_IN_MEASURE,
    ValidationErrorCode.UNHANDLED_OUT_CONCEPT,
    ValidationErrorCode.UNHANDLED_OUT_NONE,
    AdapterStrictFlags.ALL,
    UnhandledLocusPolicy.OUT_NONE,
    decodeJsonLocus<{ tag: string }>(new Uint8Array(0)),
  ];
  void _enums;
  return world.total;
}
`,
      "utf8",
    );

    fs.writeFileSync(
      consumerTsConfig,
      JSON.stringify(
        {
          compilerOptions: {
            target: "es2024",
            lib: ["es2024", "esnext.disposable"],
            module: "nodenext",
            moduleResolution: "nodenext",
            types: [],
            strict: true,
            noEmit: true,
            skipLibCheck: false,
          },
          include: ["consumer.ts"],
        },
        null,
        2,
      ) + "\n",
      "utf8",
    );

    const res = spawnSync(process.execPath, [TSC_BIN, "-p", consumerTsConfig], {
      cwd: consumerDir,
      encoding: "utf8",
    });

    assert.equal(
      res.status,
      0,
      `detached TypeScript consumer check failed (exit=${res.status}):\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`,
    );
  });
});
