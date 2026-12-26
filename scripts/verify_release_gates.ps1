# OGMR Fail-Closed Release Verification Gates
# Gates: 1) Lean 4 suite, 2) CMake workflows, 3) C11/C++23 header matrix, 4) DLL export parity, 5) Hygiene.
[CmdletBinding()]
param(
    [string]$VsInstallPath = "D:\Program Files\Microsoft Visual Studio\18\Community",
    [string]$LeanBinPath   = "$HOME\.elan\toolchains\leanprover--lean4---v4.36.0\bin",
    [switch]$Full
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

Write-Host "=== [Gate 1/5] Lean 4 Formal Suite ==="
Push-Location (Join-Path $RepoRoot "formal")
try {
    Invoke-Checked "lake build"            { & lake build }
    Invoke-Checked "ogmr_spec_gen --check" { & lake exe ogmr_spec_gen --check }
    Invoke-Checked "ogmr_verify"           { & lake exe ogmr_verify }
    foreach ($mod in @("OGMR", "SpecGen", "Main")) {
        Invoke-Checked "leanchecker --fresh $mod" { & lake env leanchecker --fresh $mod }
    }
} finally { Pop-Location }

Write-Host "`n=== [Gate 2/5] Native CMake Release Workflows ==="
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

Write-Host "`n=== [Gate 3/5] C11 / C++23 Header Matrix ==="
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

Write-Host "`n=== [Gate 4/5] DLL Export Parity ==="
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
if ($hdrSet.Count -ne 36) { throw "Expected 36 OGMR_API declarations in ogmr.h, found $($hdrSet.Count)" }
$missing    = @($hdrSet | Where-Object { -not $dllSet.Contains($_) })
$unexpected = @($dllSet | Where-Object { -not $hdrSet.Contains($_) })
if ($missing.Count -gt 0 -or $unexpected.Count -gt 0) { throw "DLL export mismatch: missing=[$($missing -join ', ')] unexpected=[$($unexpected -join ', ')]" }
Write-Host "DLL_EXPORTS_EXACT_MATCH=$($dllSet.Count)/36"

Write-Host "`n=== [Gate 5/5] Repository Hygiene ==="
$nonAscii = @([System.IO.File]::ReadAllBytes($headerPath) | Where-Object { $_ -gt 0x7F }).Count
if ($nonAscii -ne 0) { throw "ogmr.h contains $nonAscii non-ASCII bytes" }

$incDirs    = @((Join-Path $RepoRoot "native\src"), (Join-Path $RepoRoot "native\include"))
$hotEntries = @("api.cpp", "runtime.cpp", "runtime.hpp", "core_types.hpp", "graph.hpp", "lexicon.hpp", "alloc.hpp")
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

$allowedZh = (Resolve-Path (Join-Path $RepoRoot "formal\OGMR\Spec\I18nZh.lean")).Path
$specDir   = (Resolve-Path (Join-Path $RepoRoot "spec")).Path
$cjkExts   = @(".lean", ".c", ".cpp", ".h", ".hpp", ".md", ".py", ".ps1", ".txt", ".json", ".toml")
$cjkRoots  = @("formal\OGMR", "formal\OGMR.lean", "formal\SpecGen.lean", "formal\Main.lean", "formal\lakefile.toml", "native\CMakeLists.txt", "native\CMakePresets.json", "native\src", "native\include", "native\tests", "spec", "scripts") |
    ForEach-Object { Join-Path $RepoRoot $_ } | Where-Object { Test-Path $_ }
$cjkHits = @(Get-ChildItem -Recurse -File -Path $cjkRoots | Where-Object {
    $cjkExts -contains $_.Extension.ToLowerInvariant() -and $_.FullName -ne $allowedZh -and
    -not ($_.DirectoryName -eq $specDir -and $_.Name -like "*.zh-CN.md") -and
    ([System.IO.File]::ReadAllText($_.FullName) -match '[\u3400-\u4DBF\u4E00-\u9FFF\uF900-\uFAFF]')
})
if ($cjkHits.Count -ne 0) { throw "Unexpected CJK in: $(($cjkHits | ForEach-Object { $_.FullName }) -join ', ')" }

Invoke-Checked "git diff --check"          { & git diff --check }
Invoke-Checked "git diff --cached --check" { & git diff --cached --check }
Write-Host "HYGIENE_PASS=ogmr.h(7-bit ASCII), hot-path($($visited.Count) files, 0 compile_exact.hpp), CJK(0), git-diff(clean)"

Write-Host "`nALL OGMR VERIFICATION GATES PASSED"
