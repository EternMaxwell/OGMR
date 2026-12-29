# OGMR Fail-Closed Release Verification Gates (v1.0.0)
# Gates: 1) Lean 4 suite, 2) CMake workflows, 3) C11/C++23 header matrix, 4) DLL export parity (82), 5) Node-API TS binding, typecheck, Studio regression suite & 4-tier behavioral audit (489 primary-world presets + 107 curated presets across all 8 worlds + 11 contrast invariants), 6) JSON schemas & hygiene.
[CmdletBinding()]
param(
    [string]$VsInstallPath = "D:\Program Files\Microsoft Visual Studio\18\Community",
    [string]$LeanBinPath   = "$HOME\.elan\bin",
    [switch]$Full,
    [switch]$StrictGitTracked
)

$ErrorActionPreference = "Stop"
$PSNativeCommandUseErrorActionPreference = $false
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
Set-Location $RepoRoot

function Invoke-Checked([string]$Desc, [scriptblock]$Block) {
    $global:LASTEXITCODE = 0
    & $Block
    if ($LASTEXITCODE -ne 0) { throw "FAILED: $Desc (exit code $LASTEXITCODE)" }
}

if ((Test-Path -LiteralPath $LeanBinPath) -and ($env:PATH -notlike "*$LeanBinPath*")) {
    $env:PATH = "$env:PATH;$LeanBinPath"
}

Write-Host "=== [Gate 1/6] Lean 4 Formal Suite ==="
Push-Location (Join-Path $RepoRoot "formal")
try {
    Invoke-Checked "lake build"            { & lake build }
    Invoke-Checked "ogmr_spec_gen --check" { & lake exe ogmr_spec_gen --check }
    Invoke-Checked "ogmr_verify"           { & lake exe ogmr_verify }
    foreach ($mod in @("OGMR", "SpecGen", "Main")) {
        Invoke-Checked "leanchecker --fresh $mod" { & lake env leanchecker --fresh $mod }
    }
} finally { Pop-Location }

Write-Host "`n=== [Gate 2/6] Native CMake Release Workflows ==="
if (-not (Get-Command cl.exe -ErrorAction SilentlyContinue)) {
    $launchVs = Join-Path $VsInstallPath "Common7\Tools\Launch-VsDevShell.ps1"
    if (-not (Test-Path -LiteralPath $launchVs)) {
        $vswhere = "${env:ProgramFiles(x86)}\Microsoft Visual Studio\Installer\vswhere.exe"
        $found = if (Test-Path -LiteralPath $vswhere) { & $vswhere -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath | Select-Object -First 1 } else { $null }
        if ($found) { $launchVs = Join-Path $found "Common7\Tools\Launch-VsDevShell.ps1" }
    }
    if (-not (Test-Path -LiteralPath $launchVs)) { throw "VS DevShell not found: $launchVs" }
    & $launchVs -Arch amd64 -HostArch amd64 -SkipAutomaticLocation -NoLogo | Out-Null
}

$env:OGMR_REQUIRE_ORACLE = "1"
$presets = if ($Full) { @("release-static", "release-shared", "release-debug", "release-asan") } else { @("release-static", "release-shared") }
Push-Location (Join-Path $RepoRoot "native")
try {
    foreach ($preset in $presets) {
        Write-Host "--- Workflow preset: $preset ---"
        Invoke-Checked "cmake --workflow --preset $preset" { & cmake --workflow --preset $preset }
    }
} finally { Pop-Location }

Write-Host "`n=== [Gate 3/6] C11 / C++23 Header Matrix ==="
$includeDir = Join-Path $RepoRoot "native\include"
$tmpHdr = Join-Path ([System.IO.Path]::GetTempPath()) ("ogmr_hdr_" + [System.Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Force -Path $tmpHdr | Out-Null
try {
    $cFile = Join-Path $tmpHdr "t.c"; $cppFile = Join-Path $tmpHdr "t.cpp"; $objFile = Join-Path $tmpHdr "t.obj"
    Set-Content -Path $cFile   -Value "#include `"ogmr/ogmr.h`"`nint f(void) { return (int)OGMR_VERSION; }`n" -Encoding Ascii
    Set-Content -Path $cppFile -Value "#include `"ogmr/ogmr.h`"`nint f() { return static_cast<int>(OGMR_VERSION); }`n" -Encoding Ascii
    $langs = @(
        @{ Name = "C11";   File = $cFile;   Flags = @("/std:c11", "/W4", "/WX", "/TC") },
        @{ Name = "C++23"; File = $cppFile; Flags = @("/std:c++latest", "/EHsc", "/W4", "/WX", "/TP") }
    )
    $modes = @(@{ Name = "dllimport"; Arg = $null }, @{ Name = "OGMR_STATIC"; Arg = "/DOGMR_STATIC" }, @{ Name = "OGMR_EXPORTS"; Arg = "/DOGMR_EXPORTS" })
    foreach ($lang in $langs) {
        foreach ($mode in $modes) {
            $clArgs = [System.Collections.Generic.List[string]]::new()
            foreach ($x in @("/nologo", "/c", "/I$includeDir")) { $clArgs.Add($x) }
            foreach ($x in $lang.Flags) { $clArgs.Add($x) }
            if ($mode.Arg) { $clArgs.Add($mode.Arg) }
            $clArgs.Add($lang.File)
            $clArgs.Add("/Fo$objFile")
            Invoke-Checked "Header ($($lang.Name) / $($mode.Name))" { & cl.exe @clArgs }
        }
    }
    Write-Host "HEADER_MATRIX_PASS=6/6"
} finally { Remove-Item -Recurse -Force -ErrorAction SilentlyContinue $tmpHdr }

Write-Host "`n=== [Gate 4/6] DLL Export Parity ==="
$dllPath    = Join-Path $RepoRoot "native\build\shared\ogmr.dll"
$headerPath = Join-Path $RepoRoot "native\include\ogmr\ogmr.h"
if (-not (Test-Path -LiteralPath $dllPath)) { throw "Missing shared library: $dllPath" }
$global:LASTEXITCODE = 0
$dumpOut = (& dumpbin.exe /exports $dllPath | Out-String)
if ($LASTEXITCODE -ne 0) { throw "dumpbin /exports failed (exit code $LASTEXITCODE)" }

$fnMatch = [regex]::Match($dumpOut, '(\d+)\s+number of functions')
$nmMatch = [regex]::Match($dumpOut, '(\d+)\s+number of names')
if (-not $fnMatch.Success -or -not $nmMatch.Success) { throw "Failed to parse dumpbin export counts" }
$numFunctions = [int]$fnMatch.Groups[1].Value
if ($numFunctions -ne [int]$nmMatch.Groups[1].Value) { throw "Ordinal-only DLL exports detected" }

$dllSet = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
$inTable = $false
foreach ($line in ($dumpOut -split "`r?`n")) {
    if ($line -match '^\s*ordinal\s+hint\s+RVA\s+name\s*$') { $inTable = $true; continue }
    if (-not $inTable) { continue }
    if ($line -match '^\s*Summary\s*$') { break }
    if ($line -match '^\s*\d+\s+[0-9A-Fa-f]+\s+[0-9A-Fa-f]+\s+(\S+)' -and -not $dllSet.Add($Matches[1])) {
        throw "Duplicate DLL export: $($Matches[1])"
    }
}
if ($dllSet.Count -ne $numFunctions) { throw "Parsed DLL exports ($($dllSet.Count)) != dumpbin count ($numFunctions)" }

$hdrSet = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
foreach ($m in [regex]::Matches([System.IO.File]::ReadAllText($headerPath), 'OGMR_API\s+[^\r\n;]*?\bOGMR_CALL\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(')) {
    if (-not $hdrSet.Add($m.Groups[1].Value)) { throw "Duplicate OGMR_API declaration: $($m.Groups[1].Value)" }
}
if ($hdrSet.Count -ne 82) { throw "Expected 82 OGMR_API declarations in ogmr.h, found $($hdrSet.Count)" }
$missing    = @($hdrSet | Where-Object { -not $dllSet.Contains($_) })
$unexpected = @($dllSet | Where-Object { -not $hdrSet.Contains($_) })
if ($missing.Count -gt 0 -or $unexpected.Count -gt 0) { throw "DLL export mismatch: missing=[$($missing -join ', ')] unexpected=[$($unexpected -join ', ')]" }
Write-Host "DLL_EXPORTS_EXACT_MATCH=$($dllSet.Count)/82"

Write-Host "`n=== [Gate 5/6] Node-API TypeScript Binding, Typecheck, Studio Audit & 4-Tier Behavioral Audit ==="
$nodeBindingDir = Join-Path $RepoRoot "bindings\node"
$tsExamplesDir  = Join-Path $RepoRoot "examples\ts"
if (-not (Get-Command node -ErrorAction SilentlyContinue)) {
    throw "Gate 5 FAILED (fail-closed): 'node' not found in PATH"
}
if (-not (Get-Command npm -ErrorAction SilentlyContinue)) {
    throw "Gate 5 FAILED (fail-closed): 'npm' not found in PATH"
}
if (-not (Test-Path -LiteralPath (Join-Path $nodeBindingDir "CMakeLists.txt"))) {
    throw "Gate 5 FAILED (fail-closed): missing $nodeBindingDir\CMakeLists.txt"
}
Invoke-Checked "Configure bindings/node"     { & cmake -S $nodeBindingDir -B (Join-Path $nodeBindingDir "build") -G Ninja -DCMAKE_BUILD_TYPE=Release }
Invoke-Checked "Build bindings/node"         { & cmake --build (Join-Path $nodeBindingDir "build") --clean-first }
Invoke-Checked "TypeScript strict typecheck" { & npm --prefix $tsExamplesDir run typecheck }
Invoke-Checked "Node-API binding tests"      { & node --expose-gc --test (Join-Path $nodeBindingDir "test\binding.test.ts") }
Invoke-Checked "Studio semantic-preservation audit" { & node (Join-Path $tsExamplesDir "viz\studio-audit.ts") }
Invoke-Checked "4-tier behavioral audit (489 primary-world presets + 107 curated presets across all 8 worlds + 11 contrast invariants)" { & node (Join-Path $tsExamplesDir "presets\audit.ts") }
Write-Host "NODE_BINDING_TYPECHECK_AND_AUDIT_PASS=OK"

Write-Host "`n=== [Gate 6/6] JSON Schemas & Repository Hygiene ==="
$nonAscii = @([System.IO.File]::ReadAllBytes($headerPath) | Where-Object { $_ -gt 0x7F }).Count
if ($nonAscii -ne 0) { throw "ogmr.h contains $nonAscii non-ASCII bytes" }

$incDirs    = @((Join-Path $RepoRoot "native\src"), (Join-Path $RepoRoot "native\include"))
$hotEntries = @("api.cpp", "runtime.cpp", "runtime.hpp", "core_types.hpp", "graph.hpp", "lexicon.hpp", "json.hpp", "alloc.hpp")
$visited    = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::OrdinalIgnoreCase)
$queue      = [System.Collections.Generic.Queue[string]]::new()
foreach ($entry in $hotEntries) {
    $entryPath = (Resolve-Path (Join-Path $incDirs[0] $entry)).Path
    if ($visited.Add($entryPath)) { $queue.Enqueue($entryPath) }
}
while ($queue.Count -gt 0) {
    $cur = $queue.Dequeue(); $curDir = Split-Path -Parent $cur
    foreach ($m in [regex]::Matches([System.IO.File]::ReadAllText($cur), '(?m)^\s*#\s*include\s*["<]([^">]+)[">]')) {
        foreach ($base in @($curDir) + $incDirs) {
            $cand = Join-Path $base $m.Groups[1].Value
            if (Test-Path -LiteralPath $cand -PathType Leaf) {
                $resolved = (Resolve-Path -LiteralPath $cand).Path
                if ($visited.Add($resolved)) { $queue.Enqueue($resolved) }
                break
            }
        }
    }
}
if (@($visited | Where-Object { $_ -match '(?i)(^|[\\/])compile_exact\.hpp$' }).Count -ne 0) { throw "Hot-path transitively includes compile_exact.hpp" }
if (@($visited | Where-Object { $_ -match '(?i)(^|[\\/])yyjson\.h$' }).Count -ne 0) { throw "Hot-path transitively includes yyjson.h" }

$ajvPkg = Join-Path $tsExamplesDir "node_modules\ajv"
if (-not (Get-Command node -ErrorAction SilentlyContinue)) {
    throw "Gate 6 FAILED (fail-closed): 'node' not found in PATH for Ajv2020 schema validation"
}
if (-not (Test-Path -LiteralPath $ajvPkg)) {
    throw "Gate 6 FAILED (fail-closed): missing local Ajv package at $ajvPkg (run npm --prefix examples/ts install)"
}
$ajvScript = @'
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
const { default: Ajv2020 } = await import(pathToFileURL(path.resolve('examples/ts/node_modules/ajv/dist/2020.js')).href);
const ajv = new Ajv2020({ strict: true, allErrors: true });
for (const s of ['lexicon', 'graph', 'vectors']) {
  ajv.addSchema(JSON.parse(fs.readFileSync(`spec/schemas/${s}.schema.json`, 'utf8')));
}
const validate = ajv.getSchema('urn:ogmr:schema:vectors:1.0.0');
if (!validate) throw new Error('missing vectors schema');
let count = 0;
for (const f of ['lexicon', 'graph', 'runtime']) {
  const data = JSON.parse(fs.readFileSync(`spec/vectors/${f}.json`, 'utf8'));
  if (!validate(data)) throw new Error(`${f}.json failed Ajv2020: ${JSON.stringify(validate.errors)}`);
  count += (data.valid?.length ?? 0) + (data.invalid?.length ?? 0) + (data.cases?.length ?? 0);
}
if (count !== 76) throw new Error(`Expected 76 conformance vectors, found ${count}`);
console.log(`AJV2020_STRICT_PASS=3_schemas_${count}_vectors`);
'@
Invoke-Checked "Ajv2020 strict schema & vector check" { & node --input-type=module -e $ajvScript }

$allowedZh = (Resolve-Path (Join-Path $RepoRoot "formal\OGMR\Spec\I18nZh.lean")).Path
$specDir   = (Resolve-Path (Join-Path $RepoRoot "spec")).Path
$cjkExts   = @(".lean", ".c", ".cpp", ".h", ".hpp", ".md", ".py", ".ps1", ".txt", ".json", ".toml", ".ts", ".js", ".html", ".css")
$cjkRoots  = @("formal\OGMR", "formal\OGMR.lean", "formal\SpecGen.lean", "formal\Main.lean", "formal\lakefile.toml", "native\CMakeLists.txt", "native\CMakePresets.json", "native\src", "native\include", "native\tests", "spec", "scripts", "bindings\node", "bindings\node\package.json", "examples\ts", "README.md") |
    ForEach-Object { Join-Path $RepoRoot $_ } | Where-Object { Test-Path $_ }
$cjkHits = @(Get-ChildItem -Recurse -File -Path $cjkRoots | Where-Object {
    $cjkExts -contains $_.Extension.ToLowerInvariant() -and $_.FullName -ne $allowedZh -and
    -not ($_.DirectoryName -eq $specDir -and $_.Name -like "*.zh-CN.md") -and
    -not ($_.FullName -match '[\\/]build[\\/]') -and
    -not ($_.FullName -match '[\\/]node_modules[\\/]') -and
    ([System.IO.File]::ReadAllText($_.FullName) -match '[\u3400-\u4DBF\u4E00-\u9FFF\uF900-\uFAFF]')
})
if ($cjkHits.Count -ne 0) { throw "Unexpected CJK in: $(($cjkHits | ForEach-Object { $_.FullName }) -join ', ')" }

$requiredRoots = @(
    "formal", "native", "bindings\node", "bindings\node\package.json", "spec", "scripts", "README.md",
    "examples\ts", "examples\ts\package.json", "examples\ts\tsconfig.json",
    "examples\ts\kits", "examples\ts\worlds", "examples\ts\presets", "examples\ts\viz",
    "examples\ts\presets\types.ts", "examples\ts\presets\lexicon.ts", "examples\ts\presets\builders.ts", "examples\ts\presets\index.ts",
    "examples\ts\presets\composed.ts", "examples\ts\presets\gallery.ts", "examples\ts\presets\noita.ts", "examples\ts\presets\noita-catalog.ts",
    "examples\ts\presets\wand\compiler.ts", "examples\ts\presets\wand\wands.ts", "examples\ts\presets\audit.ts",
    "examples\ts\kits\index.ts", "examples\ts\kits\locus.ts", "examples\ts\kits\spatial.ts", "examples\ts\kits\physical-carriers.ts",
    "examples\ts\kits\physical-shapes.ts", "examples\ts\kits\vec.ts", "examples\ts\kits\util.ts",
    "examples\ts\worlds\scenes.ts", "examples\ts\worlds\spatial-adapter.ts",
    "examples\ts\worlds\rpg\adapter.ts", "examples\ts\worlds\rigid2d\adapter.ts", "examples\ts\worlds\sand\adapter.ts",
    "examples\ts\worlds\kinematic\adapter.ts", "examples\ts\worlds\rapier\adapter.ts", "examples\ts\worlds\voxel\adapter.ts",
    "examples\ts\worlds\social\adapter.ts", "examples\ts\worlds\occult\adapter.ts",
    "examples\ts\viz\server.ts", "examples\ts\viz\catalogue.ts", "examples\ts\viz\lexicons-api.ts", "examples\ts\viz\session.ts",
    "examples\ts\viz\trace.ts", "examples\ts\viz\draw.ts", "examples\ts\viz\studio-audit.ts",
    "examples\ts\viz\public\index.html", "examples\ts\viz\public\overview.html", "examples\ts\viz\public\style.css",
    "examples\ts\viz\public\app.js", "examples\ts\viz\public\blueprint.js", "examples\ts\viz\public\render.js", "examples\ts\viz\public\overview.js",
    "spec\schemas\lexicon.schema.json", "spec\schemas\graph.schema.json", "spec\schemas\vectors.schema.json",
    "spec\vectors\lexicon.json", "spec\vectors\graph.json", "spec\vectors\runtime.json"
)
$missingRoots = @($requiredRoots | Where-Object { -not (Test-Path -LiteralPath (Join-Path $RepoRoot $_)) })
if ($missingRoots.Count -ne 0) {
    throw "Gate 6 FAILED (fail-closed): missing required v1.0 release path(s): $($missingRoots -join ', ')"
}

$forbiddenLegacy = @(
    "examples\v1", "src", "fixtures", "harness", "lexicons", "test", "bench", "studies", "docs",
    "kits", "worlds", "viz", "package.json", "package-lock.json", "tsconfig.json", "node_modules"
)
$presentLegacy = @($forbiddenLegacy | Where-Object { Test-Path -LiteralPath (Join-Path $RepoRoot $_) })
if ($presentLegacy.Count -ne 0) {
    throw "Gate 6 FAILED (fail-closed): legacy or disallowed top-level path resurfaced: $($presentLegacy -join ', ')"
}

$global:LASTEXITCODE = 0
$gitStatusLines = @(& git status --porcelain --untracked-files=all 2>$null | Where-Object { -not [string]::IsNullOrWhiteSpace($_) })
$gitStatusExit = $LASTEXITCODE
$untrackedLines = @($gitStatusLines | Where-Object { $_.StartsWith('?? ') })
$untrackedCount = $untrackedLines.Count
$trackedPendingCount = $gitStatusLines.Count - $untrackedCount

$untrackedRequired = [System.Collections.Generic.List[string]]::new()
if ($gitStatusExit -eq 0) {
    foreach ($rel in $requiredRoots) {
        $gitRel = $rel.Replace('\', '/')
        $global:LASTEXITCODE = 0
        & git ls-files --error-unmatch -- $gitRel *> $null
        if ($LASTEXITCODE -ne 0) { $untrackedRequired.Add($rel) }
    }
}

$essentialPrefixes = @(
    "formal/", "native/src/", "native/include/", "native/tests/",
    "bindings/node/", "examples/ts/", "spec/", "scripts/"
)
$untrackedEssential = @(
    $untrackedLines |
        ForEach-Object { $_.Substring(3).Trim('"') } |
        Where-Object {
            $p = $_
            $isEssential = ($essentialPrefixes | Where-Object { $p.StartsWith($_, [System.StringComparison]::OrdinalIgnoreCase) }).Count -gt 0
            $isEssential -and ($p -notmatch '(^|/)build/') -and ($p -notmatch '(^|/)node_modules/')
        }
)
if ($StrictGitTracked) {
    if ($gitStatusExit -ne 0) {
        throw "Gate 6 FAILED (-StrictGitTracked): git status unavailable"
    }
    if ($untrackedRequired.Count -gt 0) {
        throw "Gate 6 FAILED (-StrictGitTracked): untracked required release path(s): $($untrackedRequired -join ', ')"
    }
    if ($untrackedEssential.Count -gt 0) {
        throw "Gate 6 FAILED (-StrictGitTracked): untracked essential working-tree file(s): $($untrackedEssential -join ', ')"
    }
}

$treeNote = if ($gitStatusExit -ne 0) {
    "git-status(unavailable)"
} elseif ($gitStatusLines.Count -eq 0) {
    "working-tree(clean, 0 tracked-pending, 0 untracked)"
} elseif ($StrictGitTracked) {
    "working-tree($($gitStatusLines.Count) pending: $trackedPendingCount tracked-modified, $untrackedCount untracked, 0 untracked-required; strict-git-tracked=OK)"
} else {
    "working-tree($($gitStatusLines.Count) pending: $trackedPendingCount tracked-modified, $untrackedCount untracked, $($untrackedRequired.Count) untracked-required; info-only)"
}
Write-Host "SOURCE_INVENTORY_PASS=$($requiredRoots.Count)/$($requiredRoots.Count)_required_0_legacy ($treeNote)"

Invoke-Checked "git diff --check"          { & git diff --check }
Invoke-Checked "git diff --cached --check" { & git diff --cached --check }
Write-Host "HYGIENE_PASS=ogmr.h(7-bit ASCII), hot-path($($visited.Count) files, 0 compile_exact.hpp, 0 yyjson.h), CJK(0), inventory($($requiredRoots.Count)/$($requiredRoots.Count), legacy=0), $treeNote, git-diff(clean)"

Write-Host "`nALL OGMR VERIFICATION GATES PASSED"
