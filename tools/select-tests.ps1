#Requires -Version 7.0
# Phase 892 (DECISIONS D311) — Fuaran-Core selected-lane test selector.
#
# Implements the selected-lane manifest contract:
#   pwsh -NoProfile -File tools/select-tests.ps1 --base <sha> --head <sha> [--declared <file>] --out <manifest>
#   pwsh -NoProfile -File tools/select-tests.ps1 --paths <file> [--declared <file>] --out <manifest>
#
# Deliberately omits [CmdletBinding()] / param() so PowerShell common parameters (-OutVariable / -OutBuffer)
# never collide with the `--out` CLI option.

$ErrorActionPreference = 'Stop'

# ---- Parse CLI arguments -------------------------------------------------------------------------
$baseSha = $null
$headSha = $null
$pathsFile = $null
$declaredFile = $null
$outFile = $null
$noBlastCap = $false

$i = 0
while ($i -lt $args.Count) {
    $tok = [string]$args[$i]
    switch ($tok) {
        '--base' {
            if ($i + 1 -ge $args.Count) { [Console]::Error.WriteLine('select-tests: --base requires a value'); exit 2 }
            $baseSha = [string]$args[$i + 1]; $i += 2
        }
        '--head' {
            if ($i + 1 -ge $args.Count) { [Console]::Error.WriteLine('select-tests: --head requires a value'); exit 2 }
            $headSha = [string]$args[$i + 1]; $i += 2
        }
        '--paths' {
            if ($i + 1 -ge $args.Count) { [Console]::Error.WriteLine('select-tests: --paths requires a value'); exit 2 }
            $pathsFile = [string]$args[$i + 1]; $i += 2
        }
        '--declared' {
            if ($i + 1 -ge $args.Count) { [Console]::Error.WriteLine('select-tests: --declared requires a value'); exit 2 }
            $declaredFile = [string]$args[$i + 1]; $i += 2
        }
        '--out' {
            if ($i + 1 -ge $args.Count) { [Console]::Error.WriteLine('select-tests: --out requires a value'); exit 2 }
            $outFile = [string]$args[$i + 1]; $i += 2
        }
        '--no-blast-cap' {
            $noBlastCap = $true; $i += 1
        }
        default {
            [Console]::Error.WriteLine("select-tests: unexpected argument '$tok'")
            exit 2
        }
    }
}

$isPathsMode = -not [string]::IsNullOrWhiteSpace($pathsFile)
$isDiffMode = (-not [string]::IsNullOrWhiteSpace($baseSha)) -or (-not [string]::IsNullOrWhiteSpace($headSha))

if ($isPathsMode -and $isDiffMode) {
    [Console]::Error.WriteLine('select-tests: pass either --base/--head or --paths, not both')
    exit 2
}
if (-not $isPathsMode -and (-not $baseSha -or -not $headSha)) {
    [Console]::Error.WriteLine('select-tests: require --base <sha> --head <sha> or --paths <file>')
    exit 2
}
if ([string]::IsNullOrWhiteSpace($outFile)) {
    [Console]::Error.WriteLine('select-tests: --out <manifest> is required')
    exit 2
}

$repoRoot = if (Test-Path (Join-Path (Get-Location).Path 'Fuaran.Core.slnx')) {
    (Resolve-Path (Get-Location).Path).Path
} else {
    (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
}

$commandText = 'pwsh -NoProfile -File tools/select-tests.ps1' + $(if ($args.Count -gt 0) { ' ' + ($args -join ' ') } else { '' })

# ---- Policy constants ----------------------------------------------------------------------------
# Forcing rules cover every .NET code/test/proof/build/project/config file plus API baselines,
# conformance vectors, sample/tool sources, CI workflows, and executable benchmark harnesses.
$forcingRules = @(
    'src/**',
    'tests/**',
    'proofs/**',
    'api/**',
    'conformance/**',
    'proofs.json',
    'samples/**',
    'tools/**',
    'benchmarks/Fuaran.Core.Wire.Benchmarks/**',
    'benchmarks/run.ps1',
    '.github/**',
    '.gitignore',
    '*.props',
    '**/*.props',
    '*.targets',
    '**/*.targets',
    '*.slnx',
    '**/*.slnx',
    '*.sln',
    '**/*.sln',
    '*.fsproj',
    '**/*.fsproj',
    '*.csproj',
    '**/*.csproj',
    '*.fs',
    '**/*.fs',
    '*.fsi',
    '**/*.fsi',
    '*.fsx',
    '**/*.fsx',
    '*.cs',
    '**/*.cs',
    '**/packages.lock.json',
    'global.json',
    'nuget.config',
    'NuGet.config',
    'NuGet.Config',
    '.config/**',
    '.editorconfig',
    '**/.editorconfig',
    '.fantomasignore',
    '.gitattributes',
    'verify.ps1',
    'run.ps1',
    'gate-reads.json'
)

$em = [string][char]0x2014

# Always-on sweeps: every selected run verifies repository-wide vocabulary/EOL/census invariants (~15.6s).
$alwaysLists = @(
    'Publication boundary',
    "Working copy $em line endings",
    "gate-reads $em the record of what this repository's gate reads"
)

# Non-forced documentation/ledger/contract inputs mapped to the exact Expecto lists that read them.
$derivedSpecMap = @(
    @{ spec = 'DECISIONS.md'; lists = @('Decisions', 'Release ledger', 'GateProbeTag') },
    @{ spec = 'STABILITY.md'; lists = @('Release ledger', 'Package roster', 'Conformance.Families', 'Conformance.witnessSurfaceLaws (Phase 232)', 'ReadmeClaims') },
    @{ spec = 'docs/releases/**'; lists = @('Release ledger', 'Package roster', 'Wire surface', 'ReadmeClaims') },
    @{ spec = 'README.md'; lists = @('Package roster', 'ReadmeClaims', 'Approval switches', 'Projections', 'Proofs.Ladder') },
    @{ spec = 'CONTRIBUTING.md'; lists = @('ReadmeClaims', 'Approval switches', 'Projections') },
    @{ spec = 'SECURITY.md'; lists = @('ReadmeClaims') },
    @{ spec = 'docs/ADOPTION.md'; lists = @('ReadmeClaims') },
    @{ spec = 'docs/conformance-families.md'; lists = @('Conformance.Families', 'Package roster') },
    @{ spec = 'docs/conformance-families.json'; lists = @('Conformance.Families', 'Package roster') },
    @{ spec = 'docs/host-compliance.md'; lists = @('HostCompliance', 'Proofs.Coverage', 'Proofs.Coverage.EvidenceMap') },
    @{ spec = 'docs/host-compliance.schema.json'; lists = @('HostCompliance', 'Proofs.Coverage', 'Proofs.Coverage.EvidenceMap') },
    @{ spec = 'docs/host-evidence-map.md'; lists = @('HostCompliance', 'Proofs.Coverage', 'Proofs.Coverage.EvidenceMap') },
    @{ spec = 'docs/host-evidence-map.json'; lists = @('HostCompliance', 'Proofs.Coverage', 'Proofs.Coverage.EvidenceMap') },
    @{ spec = 'docs/host-premises.md'; lists = @('Proofs.Ladder', 'Proofs.Kit', 'Proofs.Cone', 'Proofs.Oracle') },
    @{ spec = 'docs/idl-stability-classes.md'; lists = @('idl stability classes', "Phase 304 $em the class predicts what an OLD document does under the new vocabulary") },
    @{ spec = 'docs/identity-encoding-spike-vectors.json'; lists = @('CBOR identity spike') },
    @{ spec = 'docs/units.md'; lists = @('Unit') },
    @{ spec = 'fable-exclusions.json'; lists = @('FableSmokeCompleteness', 'Package roster', 'ReadmeClaims') },
    @{ spec = 'copies.json'; lists = @('Approval switches', 'Projections', 'SiblingCorpus', 'SiblingCorpus.pin', 'ReadmeClaims', 'Proofs.Ladder', 'Open slot') },
    @{ spec = 'version-derives.json'; lists = @('Approval switches', 'Projections', 'Open slot') }
)

# ---- Helpers -------------------------------------------------------------------------------------
function Normalize-RelPath([string]$p) {
    return $p.Trim().Replace('\', '/').Trim('/')
}

function Test-GlobMatch([string]$spec, [string]$path) {
    $s = Normalize-RelPath $spec
    $p = Normalize-RelPath $path
    if (-not $s -or -not $p) { return $false }
    if (-not $s.Contains('*')) {
        return ($p -eq $s -or $p.StartsWith($s + '/', [System.StringComparison]::Ordinal))
    }
    $sentinel = [string][char]0
    $pattern = [regex]::Escape($s).Replace('\*\*', $sentinel).Replace('\*', '[^/]*').Replace($sentinel, '.*')
    return [regex]::IsMatch($p, "^$pattern$")
}

function Write-ManifestJson {
    param(
        [string]$OutPath,
        [string]$Base,
        [string]$Head,
        [object[]]$Units,
        [string[]]$Skipped,
        [string[]]$ForcingChecked,
        [hashtable]$Forced,
        [string]$Command
    )
    $parent = Split-Path -Parent $OutPath
    if ($parent -and -not (Test-Path -LiteralPath $parent)) {
        [void](New-Item -ItemType Directory -Force -Path $parent)
    }

    $utf8NoBom = [System.Text.UTF8Encoding]::new($false)
    $nl = "`n"
    $sb = [System.Text.StringBuilder]::new()
    [void]$sb.Append("{$nl")
    [void]$sb.Append('  "base": ').Append((ConvertTo-Json -Compress $Base)).Append(",$nl")
    [void]$sb.Append('  "head": ').Append((ConvertTo-Json -Compress $Head)).Append(",$nl")

    if ($Units.Count -eq 0) {
        [void]$sb.Append("  `"units`": [],$nl")
    } else {
        [void]$sb.Append("  `"units`": [$nl")
        for ($uIdx = 0; $uIdx -lt $Units.Count; $uIdx++) {
            $u = $Units[$uIdx]
            $comma = if ($uIdx + 1 -lt $Units.Count) { ',' } else { '' }
            $uJson = ConvertTo-Json -Compress ([string]$u.unit)
            $sJson = ConvertTo-Json -Compress ([string]$u.source)
            [void]$sb.Append("    { `"unit`": $uJson, `"source`": $sJson }$comma$nl")
        }
        [void]$sb.Append("  ],$nl")
    }

    if ($Skipped.Count -eq 0) {
        [void]$sb.Append("  `"skipped`": [],$nl")
    } else {
        [void]$sb.Append("  `"skipped`": [$nl")
        for ($kIdx = 0; $kIdx -lt $Skipped.Count; $kIdx++) {
            $comma = if ($kIdx + 1 -lt $Skipped.Count) { ',' } else { '' }
            $kJson = ConvertTo-Json -Compress ([string]$Skipped[$kIdx])
            [void]$sb.Append("    $kJson$comma$nl")
        }
        [void]$sb.Append("  ],$nl")
    }

    if ($ForcingChecked.Count -eq 0) {
        [void]$sb.Append("  `"forcingChecked`": [],$nl")
    } else {
        [void]$sb.Append("  `"forcingChecked`": [$nl")
        for ($fIdx = 0; $fIdx -lt $ForcingChecked.Count; $fIdx++) {
            $comma = if ($fIdx + 1 -lt $ForcingChecked.Count) { ',' } else { '' }
            $fJson = ConvertTo-Json -Compress ([string]$ForcingChecked[$fIdx])
            [void]$sb.Append("    $fJson$comma$nl")
        }
        [void]$sb.Append("  ],$nl")
    }

    if ($null -ne $Forced) {
        $rJson = ConvertTo-Json -Compress ([string]$Forced.rule)
        $pJson = ConvertTo-Json -Compress ([string]$Forced.path)
        [void]$sb.Append("  `"forced`": { `"rule`": $rJson, `"path`": $pJson },$nl")
    }

    [void]$sb.Append('  "command": ').Append((ConvertTo-Json -Compress $Command)).Append($nl)
    [void]$sb.Append("}$nl")

    [System.IO.File]::WriteAllText($OutPath, $sb.ToString(), $utf8NoBom)
}

$directTestsPat = [regex]::new(
    '(?s)\[<Tests>\]\s*let\s+(?:rec\s+)?(?:private\s+|internal\s+)?(\w+)[^=\r\n]*=\s*(?:(?:testSequenced(?:Group\s+"[^"]*")?|Lanes\.\w+)\s*(?:<\|>)?\s*\(?\s*)*(?:testList|testLabel|testCase|test)\s+"((?:[^"\\]|\\.)*)"',
    [System.Text.RegularExpressions.RegexOptions]::Compiled
)
$indirTestsPat = [regex]::new(
    '(?m)\[<Tests>\]\s*\r?\n\s*let\s+\w+\s*=\s*(?:testSequenced\s+|Lanes\.\w+\s+)*([a-zA-Z_]\w*)\s*(?:\|>|$)',
    [System.Text.RegularExpressions.RegexOptions]::Compiled
)

function Get-KnownListNames([string]$root) {
    $seen = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
    foreach ($u in $alwaysLists) { [void]$seen.Add($u) }
    foreach ($entry in $derivedSpecMap) {
        foreach ($u in $entry.lists) { [void]$seen.Add($u) }
    }
    $testDir = Join-Path $root 'tests/Fuaran.Core.Tests'
    if (Test-Path -LiteralPath $testDir) {
        $fsFiles = Get-ChildItem -LiteralPath $testDir -Recurse -Filter '*.fs'
        foreach ($f in $fsFiles) {
            $text = [System.IO.File]::ReadAllText($f.FullName, [System.Text.Encoding]::UTF8)
            foreach ($m in $directTestsPat.Matches($text)) {
                $raw = $m.Groups[2].Value -replace '\\"', '"' -replace '\\\\', '\'
                if ($raw) { [void]$seen.Add($raw) }
            }
            foreach ($m in $indirTestsPat.Matches($text)) {
                $bodyName = $m.Groups[1].Value
                if ($bodyName -in @('testList', 'testLabel', 'testCase', 'test', 'testSequenced')) { continue }
                $bodyPat = [regex]::new('(?s)\blet\s+(?:private\s+|internal\s+)?' + [regex]::Escape($bodyName) + '\b[^=\r\n]*=\s*(?:(?:testSequenced(?:Group\s+"[^"]*")?|Lanes\.\w+)\s*(?:<\|>)?\s*\(?\s*)*(?:testList|testLabel|testCase|test)\s+"((?:[^"\\]|\\.)*)"')
                $bm = $bodyPat.Match($text)
                if ($bm.Success) {
                    $raw = $bm.Groups[1].Value -replace '\\"', '"' -replace '\\\\', '\'
                    if ($raw) { [void]$seen.Add($raw) }
                }
            }
        }
    }
    return @($seen | Sort-Object)
}

# ---- Step 1: Resolve changed paths & declared units ----------------------------------------------
$changedPaths = @()
if ($isPathsMode) {
    if (-not (Test-Path -LiteralPath $pathsFile)) {
        [Console]::Error.WriteLine("select-tests: --paths file not found: $pathsFile")
        exit 1
    }
    $changedPaths = @(
        [System.IO.File]::ReadAllLines($pathsFile, [System.Text.Encoding]::UTF8) |
            ForEach-Object { Normalize-RelPath $_ } |
            Where-Object { $_ -ne '' } |
            Select-Object -Unique
    )
    $manifestBase = 'paths'
    $manifestHead = 'paths'
} else {
    $gitOut = & git -C $repoRoot diff --name-only "$baseSha..$headSha" 2>&1
    if ($LASTEXITCODE -ne 0) {
        [Console]::Error.WriteLine("select-tests: git diff --name-only $baseSha..$headSha failed: $($gitOut -join ' ')")
        exit 1
    }
    $changedPaths = @(
        $gitOut |
            ForEach-Object { Normalize-RelPath ([string]$_) } |
            Where-Object { $_ -ne '' } |
            Select-Object -Unique
    )
    $manifestBase = $baseSha
    $manifestHead = $headSha
}

$declaredUnits = @()
if (-not [string]::IsNullOrWhiteSpace($declaredFile) -and (Test-Path -LiteralPath $declaredFile)) {
    $declaredUnits = @(
        [System.IO.File]::ReadAllLines($declaredFile, [System.Text.Encoding]::UTF8) |
            ForEach-Object { $_.Trim() } |
            Where-Object { $_ -ne '' } |
            Select-Object -Unique
    )
}

# ---- Step 2: Check forcing rules first (fast exit) -----------------------------------------------
$forcingChecked = @($forcingRules)
if (-not $noBlastCap) { $forcingChecked += 'blast-radius >= 50%' }

foreach ($rule in $forcingRules) {
    foreach ($p in $changedPaths) {
        if (Test-GlobMatch $rule $p) {
            Write-ManifestJson $outFile $manifestBase $manifestHead @() @() $forcingChecked @{ rule = $rule; path = $p } $commandText
            exit 0
        }
    }
}

# ---- Step 3: Derive units from non-forced paths + declared + always ------------------------------
$unitSource = [ordered]@{}

foreach ($d in $declaredUnits) {
    if (-not $unitSource.Contains($d)) { $unitSource[$d] = 'declared' }
}

foreach ($p in $changedPaths) {
    foreach ($entry in $derivedSpecMap) {
        if (Test-GlobMatch $entry.spec $p) {
            foreach ($u in $entry.lists) {
                if (-not $unitSource.Contains($u)) { $unitSource[$u] = 'derived' }
            }
        }
    }
}

foreach ($u in $alwaysLists) {
    if (-not $unitSource.Contains($u)) { $unitSource[$u] = 'always' }
}

# ---- Step 4: Blast-radius guard ------------------------------------------------------------------
$knownNames = Get-KnownListNames $repoRoot
if (-not $noBlastCap -and $knownNames.Count -gt 0 -and ($unitSource.Count * 2 -ge $knownNames.Count)) {
    $firstPath = ($changedPaths | Select-Object -First 1) ?? '(selection)'
    Write-ManifestJson $outFile $manifestBase $manifestHead @() @() $forcingChecked @{ rule = 'blast-radius >= 50%'; path = $firstPath } $commandText
    exit 0
}

# ---- Step 5: Emit strict Selection.ofJson manifest -----------------------------------------------
$selectedSet = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
$unitsArr = [System.Collections.Generic.List[object]]::new()
foreach ($k in $unitSource.Keys) {
    [void]$selectedSet.Add($k)
    $unitsArr.Add([ordered]@{ unit = $k; source = $unitSource[$k] })
}

$skippedArr = @(
    $knownNames |
        Where-Object { -not $selectedSet.Contains($_) } |
        Sort-Object
)

Write-ManifestJson $outFile $manifestBase $manifestHead $unitsArr.ToArray() $skippedArr $forcingChecked $null $commandText
exit 0
