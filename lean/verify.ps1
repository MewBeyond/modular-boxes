#requires -Version 7.2
[CmdletBinding(DefaultParameterSetName = 'Replay')]
param(
    [Parameter(ParameterSetName='Replay')][switch]$Refresh,
    [Parameter(ParameterSetName='Replay')][string]$LeanExe = 'lean',
    [Parameter(ParameterSetName='Replay')][string]$LibrarySearchPath = $env:LEAN_PATH,
    [Parameter(ParameterSetName='Digest', Mandatory)][switch]$HashesOnly
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$utf8 = [Text.UTF8Encoding]::new($false)
$root = [IO.Path]::GetFullPath($PSScriptRoot)
$work = Join-Path (Split-Path -Parent $root) 'work'
$build = Join-Path $work ('verify-' + [Guid]::NewGuid().ToString('N'))
$log = [Collections.Generic.List[string]]::new()
$modules = @(
    'Definitions', 'Interfaces', 'Witness', 'Divisibility', 'Grid'
    'Scales', 'Reduction', 'Divisors', 'Residues', 'HyperbolaLift'
    'Hyperbola', 'Fourier', 'MomentBounds', 'Moment', 'Representatives'
    'PowerLift', 'Sylvester', 'DetBudget', 'CurveLift', 'CurveField'
    'RootDistance', 'PadicClusters', 'ClusterCRT', 'ArchBounds', 'GraphRadii'
    'GraphClusters', 'GraphLift', 'GraphPieces', 'Graph', 'Obstructions'
    'SharpExponents', 'Sharpness', 'RealIntervals', 'RealBounds', 'RealMoment'
)
$audit = @(
    'reduction_interface_exact', 'curve_interface_exact', 'reduction_witness', 'curve_witness'
    'SmoothHit.certificate', 'Lifted.rect_equation', 'rect_reduction', 'box_reduction', 'divisor_cost'
    'squarefree_rectangles', 'squarefree_small', 'squarefree_boxes', 'cilleruelo_garaev', 'prime_boxes'
    'character_normalisation', 'fourth_identity', 'weighted_reciprocal_fourth'
    'detBudget_avoids', 'detBudget_contains', 'curve_constant', 'superelliptic_small', 'superelliptic_boxes', 'linear_curve_lower'
    'near_root', 'padic_clustering', 'ballExp_iff', 'cluster_local', 'cluster_dvd', 'cluster_classes', 'arch_class', 'rescaled_size', 'kerr_mohammadi', 'kerr_mohammadi_threshold'
    'monomial_lower', 'integral_lower', 'threshold_sharp', 'first_term_needed', 'second_term_needed', 'small_degree_absorption'
    'mem_realInterval', 'realInterval_nat', 'cilleruelo_garaev_real', 'squarefree_real', 'weighted_fourth_real', 'superelliptic_real', 'graph_real', 'threshold_real'
)
$sources = @($modules | ForEach-Object { "ModularBoxes/$_.lean" }) + @('Check.lean')
$inputs = $sources + @('.gitattributes', 'verify.ps1', 'lean-toolchain', 'README.md')
$all = @($inputs + @('logs/verify.log') | Sort-Object -CaseSensitive)
$manifest = Join-Path $root 'certs/files.sha256'

function Get-InputDigest([string]$File) {
    return (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $root $File)).Hash.ToLowerInvariant()
}
function Write-CheckLine([string]$Line) {
    $log.Add($Line)
    Write-Host $Line
}
function Get-ManifestText {
    $rows = foreach ($file in $all) {
        "$(Get-InputDigest $file)  $file"
    }
    return ($rows -join [char]10) + [char]10
}
function Confirm-ReleaseFiles {
    $seen = @(Get-ChildItem -LiteralPath $root -File -Recurse -Force |
        ForEach-Object { [IO.Path]::GetRelativePath($root, $_.FullName).Replace('\','/') })
    $expected = $all + @('certs/files.sha256')
    if (Compare-Object -ReferenceObject $expected -DifferenceObject $seen -CaseSensitive) {
        throw 'Unexpected or missing file in the verification bundle.'
    }
    if ([IO.File]::ReadAllText($manifest) -cne (Get-ManifestText)) {
        throw 'SHA-256 inventory mismatch.'
    }
    Write-Host "PASS $($all.Count) relative SHA-256 entries"
}

# A normal replay never replaces the supplied evidence.
if (-not $Refresh) { Confirm-ReleaseFiles }
if ($HashesOnly) { return }
if (-not $LibrarySearchPath) { throw 'Supply the dependency path for Mathlib 4.24.0.' }
$compiler = (Get-Command $LeanExe -CommandType Application | Select-Object -First 1).Source
$separator = [IO.Path]::PathSeparator
$deps = @(foreach ($path in $LibrarySearchPath.Split($separator)) {
    if (-not $path) { continue }
    $item = [IO.Path]::GetFullPath($path)
    if (Test-Path -LiteralPath (Join-Path $item 'ModularBoxes')) {
        throw 'Remove any prebuilt ModularBoxes entry from the dependency path.'
    }
    $item
})
$envNames = @('LEAN_PATH', 'LEAN_NUM_THREADS', 'TMP', 'TEMP', 'TMPDIR')
$oldEnv = @{}
foreach ($key in $envNames) { $oldEnv[$key] = [Environment]::GetEnvironmentVariable($key) }
$oldOutput = [Console]::OutputEncoding
Push-Location -LiteralPath $root
try {
    [Console]::OutputEncoding = $utf8
    $OutputEncoding = $utf8
    $seen = @(Get-ChildItem -LiteralPath $root -File -Recurse -Force -Filter '*.lean' |
        ForEach-Object { [IO.Path]::GetRelativePath($root, $_.FullName).Replace('\','/') })
    if (Compare-Object -ReferenceObject $sources -DifferenceObject $seen -CaseSensitive) {
        throw 'Unlisted or missing source file.'
    }
    $before = @{}
    foreach ($file in $inputs) { $before[$file] = Get-InputDigest $file }
    $forbidden = '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|run_cmd|initialize|set_option)\b'
    foreach ($file in $sources) {
        $text = [IO.File]::ReadAllText((Join-Path $root $file))
        if ($text -cmatch $forbidden -or $text -cmatch '(?m)^\s*#(eval|reduce|exit)\b') {
            throw "Disallowed command in $file"
        }
    }
    Write-CheckLine "PASS source scan including comments ($($sources.Count) files)"
    $null = New-Item -ItemType Directory -Path (Join-Path $build 'ModularBoxes') -Force
    $scratch = (New-Item -ItemType Directory -Path (Join-Path $build 'tmp') -Force).FullName
    $env:TEMP = $env:TMP = $env:TMPDIR = $scratch
    $env:LEAN_NUM_THREADS = '6'
    $env:LEAN_PATH = (@($build) + $deps) -join $separator
    $version = (& $compiler --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '^Lean \(version 4\.24\.0,') {
        throw 'Lean 4.24.0 required.'
    }
    Write-CheckLine 'Lean 4.24.0, fresh build with -DwarningAsError=true'
    foreach ($name in $modules) {
        $file = "ModularBoxes/$name.lean"
        $output = Join-Path $build "ModularBoxes/$name.olean"
        $lines = @(& $compiler -DwarningAsError=true -o $output $file 2>&1)
        if ($LASTEXITCODE -ne 0 -or $lines.Count -ne 0 -or -not (Test-Path -LiteralPath $output)) {
            $lines | ForEach-Object { Write-Host $_ }
            throw "Compilation or diagnostic failure in $file"
        }
        Write-CheckLine "PASS $file"
    }
    $result = @(& $compiler -DwarningAsError=true Check.lean 2>&1 |
        ForEach-Object { $_.ToString() })
    if ($LASTEXITCODE -ne 0 -or ($result -match '(error|warning):')) {
        $result | ForEach-Object { Write-Host $_ }
        throw 'Statement audit failed.'
    }
    $lists = @($result | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' })
    if ($lists.Count -ne $audit.Count) { throw 'Missing or extra kernel reports.' }
    for ($i = 0; $i -lt $audit.Count; $i++) {
        $expected = "'ModularBoxes.$($audit[$i])' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if ($lists[$i] -cne $expected) { throw "Unexpected dependency list for $($audit[$i])" }
    }
    foreach ($line in $result) {
        if ($line -match '([a-zA-Z]:[\\/]|[\\/]Users[\\/]|[\\/]home[\\/]|[\w.-]+@[\w.-]+\.\w+)') {
            throw 'Unexpected path or identifier in diagnostics.'
        }
        $log.Add($line)
    }
    Write-CheckLine "PASS Check.lean ($($audit.Count) exact dependency lists)"
    foreach ($file in $inputs) {
        if ((Get-InputDigest $file) -cne $before[$file]) { throw "Input changed during replay $file" }
    }
    Write-CheckLine 'PASS all inputs stable'
    $record = ($log -join [char]10) + [char]10
    $logFile = Join-Path $root 'logs/verify.log'
    if ($Refresh) {
        $null = New-Item -ItemType Directory -Path 'logs', 'certs' -Force
        [IO.File]::WriteAllText($logFile, $record, $utf8)
        [IO.File]::WriteAllText($manifest, (Get-ManifestText), $utf8)
    } else {
        [IO.File]::WriteAllText((Join-Path $build 'replay.log'), $record, $utf8)
        if ($record -cne [IO.File]::ReadAllText($logFile)) {
            throw 'Fresh statement audit differs from the reference log.'
        }
    }
    Confirm-ReleaseFiles
} finally {
    Pop-Location
    [Console]::OutputEncoding = $oldOutput
    foreach ($key in $envNames) { [Environment]::SetEnvironmentVariable($key, $oldEnv[$key]) }
}
