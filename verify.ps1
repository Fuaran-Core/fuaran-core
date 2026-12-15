#Requires -Version 7.0
# fuaran-core — repo verify gate: format-check + build + test.
# Non-zero exit on the first failing stage. The "is the repo green" command.
[CmdletBinding()]
param(
    [switch] $SkipFormatCheck,
    # Phase 131 — also run the proof leg (proofs/check.ps1): verify proofs/DagFold.fst with the
    # pinned F*/Z3 and hold the committed oracle to a fresh extraction. Opt-in here because it
    # installs a prover; CI's proofs job runs it on every push. The oracle HOST (the Proofs.Oracle
    # differential family) needs no prover and runs in the ordinary suite below, always.
    [switch] $Proofs,
    # Phase 395 — the configuration built and tested. Debug stays the default so a contributor's
    # command is unchanged; publish-packages runs `-Configuration Release` and then packs
    # `--no-build` from that same output, so the bytes the gate verified are the bytes that ship.
    [ValidateSet('Debug', 'Release')]
    [string] $Configuration = 'Debug',
    # Phase 892 — lane selection (`full` runs the whole suite + adoption sample; `selected` runs
    # only the Expecto lists named in `-Manifest`, produced by tools/select-tests.ps1).
    [ValidateSet('full', 'selected')]
    [string] $Lane = 'full',
    [string] $Manifest = ''
)

$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot

$selectedUnits = @()
if ($Lane -eq 'selected') {
    if ([string]::IsNullOrWhiteSpace($Manifest) -or -not (Test-Path -LiteralPath $Manifest)) {
        Write-Host "==== verify: -Lane selected requires an existing -Manifest <file> (got: '$Manifest')" -ForegroundColor Red
        exit 1
    }
    $manifestObj = [System.IO.File]::ReadAllText($Manifest, [System.Text.Encoding]::UTF8) | ConvertFrom-Json
    if ($null -ne $manifestObj.PSObject.Properties['forced']) {
        Write-Host "==== verify: selected manifest is FORCED ($($manifestObj.forced.rule): $($manifestObj.forced.path)) - run -Lane full instead" -ForegroundColor Red
        exit 1
    }
    $selectedUnits = @(
        $manifestObj.units |
            ForEach-Object {
                $u = [string]$_.unit
                if ($u.StartsWith('Fuaran.Core.Tests/')) { $u.Substring('Fuaran.Core.Tests/'.Length) } else { $u }
            } |
            Where-Object { -not [string]::IsNullOrWhiteSpace($_) } |
            Select-Object -Unique
    )
    if ($selectedUnits.Count -eq 0) {
        Write-Host "==== verify: selected manifest at $Manifest names 0 units - refusing empty selected run" -ForegroundColor Red
        exit 1
    }
}

# A skipped stage must not read green: `$LASTEXITCODE` is $null until a native command runs and it
# survives from the previous stage. Each stage seeds it to 0 first, in the GLOBAL scope (a plain
# assignment makes a script-scope copy that hides the real code when this script is invoked with `&`).
if (-not $SkipFormatCheck -and $Lane -ne 'selected') {
    $global:LASTEXITCODE = 0
    dotnet tool restore
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    $global:LASTEXITCODE = 0
    # `samples` is covered too: the adoption sample is code a reader copies (Phase 294).
    dotnet fantomas --check src tests tools samples
    if ($LASTEXITCODE -ne 0) {
        Write-Host '==== verify: fantomas format-check FAILED (run ./run.ps1 to format)' -ForegroundColor Red
        exit $LASTEXITCODE
    }
}

$buildTarget = if ($Lane -eq 'selected') { 'tests/Fuaran.Core.Tests/Fuaran.Core.Tests.fsproj' } else { 'Fuaran.Core.slnx' }
$global:LASTEXITCODE = 0
dotnet build $buildTarget --nologo -c $Configuration
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

# The Fable compile and the cross-pipeline VALUE-parity leg do not run here (Phase 217). The Fable
# compiler belongs to the consumer that owns a Fable toolchain — `fuaran-dotnet`'s `tests/core-fable/`,
# which compiles every public package under Fable and byte-compares `ParityVectors` between .NET and
# node, failing rather than skipping without a JS runtime — and every version cut cites a green run of
# that leg against the candidate packages (STABILITY.md "Fable cleanliness"). What needs no Fable stays
# in the suite below: the .NET half of every parity vector, and the Fable surface's membership
# (`fable-exclusions.json`), including the check that no script here invokes the compiler.

# Phase 400 — the suite names the legs a missing prerequisite skipped (tests/Fuaran.Core.Tests/Program.fs
# writes one line to the file named here), and the final green line repeats it, so a green run says how
# much of the suite it did not read.
$skipReport = Join-Path ([IO.Path]::GetTempPath()) ("fuaran-core-skips-" + [Guid]::NewGuid().ToString('N') + '.txt')
$env:FUARAN_CORE_SKIP_REPORT = $skipReport
$dotnetExe = 'dotnet'
$testExit = 0
$useFallbackLoop = $false
$testCliArgs = @()
if ($Lane -eq 'selected') {
    $testDll = Join-Path $PSScriptRoot "tests/Fuaran.Core.Tests/bin/$Configuration/net10.0/Fuaran.Core.Tests.dll"
    if (-not (Test-Path -LiteralPath $testDll)) {
        Write-Host "==== verify: test dll not found at $testDll" -ForegroundColor Red
        Remove-Item Env:FUARAN_CORE_SKIP_REPORT -ErrorAction SilentlyContinue
        exit 1
    }
    Write-Host "==== verify: selected lane running $($selectedUnits.Count) Expecto list(s) from $Manifest"
    $global:LASTEXITCODE = 0
    $listedAll = @(& $dotnetExe $testDll --list-tests)
    if ($LASTEXITCODE -ne 0) {
        Remove-Item Env:FUARAN_CORE_SKIP_REPORT -ErrorAction SilentlyContinue
        exit $LASTEXITCODE
    }
    $matchedCases = [System.Collections.Generic.List[string]]::new()
    $fallbackUnits = [System.Collections.Generic.List[string]]::new()
    foreach ($u in $selectedUnits) {
        $hits = @(
            $listedAll | Where-Object {
                $_ -eq $u -or $_.StartsWith($u + '.', [System.StringComparison]::Ordinal)
            }
        )
        if ($hits.Count -gt 0) {
            foreach ($h in $hits) { $matchedCases.Add($h) }
        } else {
            $fallbackUnits.Add($u)
        }
    }
    $joinedLen = (($matchedCases | ForEach-Object { $_.Length + 3 }) | Measure-Object -Sum).Sum
    if ($fallbackUnits.Count -eq 0 -and $matchedCases.Count -gt 0 -and $joinedLen -lt 20000) {
        $testCliArgs = @('--', '--run') + $matchedCases.ToArray()
    } else {
        $useFallbackLoop = $true
    }
}
if ($useFallbackLoop) {
    foreach ($u in $selectedUnits) {
        $global:LASTEXITCODE = 0
        $outLines = @(& $dotnetExe $testDll --filter-test-list $u)
        $outLines | ForEach-Object { Write-Host $_ }
        if ($LASTEXITCODE -ne 0) { $testExit = $LASTEXITCODE; break }
        if (@($outLines | Where-Object { $_ -match 'EXPECTO! 0 tests run' }).Count -gt 0) {
            Write-Host "==== verify: selected unit '$u' matched 0 Expecto tests" -ForegroundColor Red
            $testExit = 1; break
        }
    }
} else {
    $global:LASTEXITCODE = 0
    # -p:UseAppHost=false makes `dotnet run` evaluate RunCommand=dotnet on the built DLL rather than
    # starting Fuaran.Core.Tests.exe (which Windows Arm64 power-throttles at ~2x calibration on WireClockLeg).
    dotnet run --project tests/Fuaran.Core.Tests --no-build -c $Configuration -p:UseAppHost=false @testCliArgs
    $testExit = $LASTEXITCODE
}
Remove-Item Env:FUARAN_CORE_SKIP_REPORT -ErrorAction SilentlyContinue
if ($testExit -ne 0) { exit $testExit }
$skipped = if (Test-Path $skipReport) { (Get-Content -Raw $skipReport).Trim() } else { 'unknown (the suite wrote no skip report)' }
Remove-Item $skipReport -ErrorAction SilentlyContinue

# The reference adoption sample (docs/ADOPTION.md) must certify GREEN — it exercises the
# whole adoption path (witness laws + op-algebra + reducer + op-stream) end to end.
if ($Lane -ne 'selected') {
    $global:LASTEXITCODE = 0
    dotnet run --project samples/adoption --no-build -c $Configuration
    if ($LASTEXITCODE -ne 0) {
        Write-Host '==== verify: adoption sample FAILED its conformance report' -ForegroundColor Red
        exit $LASTEXITCODE
    }
}

if ($Proofs) {
    $global:LASTEXITCODE = 0
    pwsh ./proofs/check.ps1 -Runs 3 -SkipOracleHost
    if ($LASTEXITCODE -ne 0) {
        Write-Host '==== verify: the proof leg FAILED (see proofs/README.md)' -ForegroundColor Red
        exit $LASTEXITCODE
    }
}

$laneNote = if ($Lane -eq 'selected') { " [lane=selected, $($selectedUnits.Count) list(s)]" } else { '' }
Write-Host "==== verify: fuaran-core green$laneNote; $skipped" -ForegroundColor Green
exit 0
