#Requires -Version 7.0
# THE FABLE COMPILE SMOKE - Phase 800 (DECISIONS.md D332, D335).
#
#     pwsh ./tools/fable-smoke.ps1                 # compile the Fable surface with nullness off
#     pwsh ./tools/fable-smoke.ps1 -Nullness       # the same, with <Nullable>enable</Nullable>
#     pwsh ./tools/fable-smoke.ps1 -ListPackages   # print the surface, one package per line, and stop
#
# Compiles every package this repository declares Fable-clean, in one project, with the compiler the
# tool manifest pins. The surface is DERIVED: every packable project under src/ that
# fable-exclusions.json does not list. FableSmokeCompletenessTests derives the same set on its own and
# holds the two equal, so a new package is compiled here from the commit that adds it.
#
# THE VERDICT IS THE COMPILER'S EXIT CODE. Fable 5.0.0 writes every .js file even when it exits 1, so
# a count of files says nothing about success. The files are read afterwards for one other question,
# whether the compiler was handed every source at all, and only once the exit code is 0.
#
# A COMPILE, NOT A VALUE CHECK. It cannot see transpiled code that computes another number. That is the
# receiving gate's value leg, which every version cut still cites (STABILITY.md "Fable cleanliness").
#
# -Nullness: under Fable the ENTRY project's properties govern every source it compiles, so a consumer
# that turns nullness on turns it on for these packages too. CI runs both settings. A nullness
# WARNING is not a failure; an error is, as the exit code says.
#
# The project is written under obj/fable-smoke/, inside the repository, so it takes this repository's
# SDK, package pins and tool manifest. Exit 0: every package compiled. Exit 1: anything else.
[CmdletBinding()]
param(
    # Compile with nullness on, as a consumer whose project says <Nullable>enable</Nullable> does.
    [switch] $Nullness,
    # Print the derived surface and exit 0. What the suite compares.
    [switch] $ListPackages,
    # The repository root. Defaults to this script's repository; the suite names a synthetic tree.
    [string] $Root
)

$ErrorActionPreference = 'Stop'
# `$Root` and `$root` are one variable: PowerShell names are case-insensitive.
$Root = [IO.Path]::GetFullPath($(if ($Root) { $Root } else { Join-Path $PSScriptRoot '..' }))

function Fail([string] $message) {
    Write-Host "==== fable-smoke: FAILED - $message" -ForegroundColor Red
    exit 1
}

# ---- the surface ---------------------------------------------------------------------------------

$exclusionsFile = Join-Path $Root 'fable-exclusions.json'
if (-not (Test-Path -LiteralPath $exclusionsFile)) { Fail "no fable-exclusions.json under $Root" }
$excluded = @(Get-Content -LiteralPath $exclusionsFile -Raw | ConvertFrom-Json | ForEach-Object { $_.package })

# Packable unless the project says otherwise, which is the SDK's default and this repository's.
$surface = @(
    Get-ChildItem -Path (Join-Path $Root 'src' '*' '*.*proj') -File |
        Where-Object { $_.BaseName -notin $excluded } |
        Where-Object { (Get-Content -LiteralPath $_.FullName -Raw) -notmatch '<IsPackable>\s*false\s*</IsPackable>' } |
        Sort-Object BaseName
)
if ($surface.Count -eq 0) { Fail "no package to compile under $(Join-Path $Root 'src')" }

$notFSharp = @($surface | Where-Object Extension -NE '.fsproj' | ForEach-Object Name)
if ($notFSharp.Count -gt 0) {
    Fail "Fable compiles F# only, and these are not F# projects: $($notFSharp -join ', '). Each needs a fable-exclusions.json entry"
}

if ($ListPackages) {
    $surface | ForEach-Object BaseName
    exit 0
}

# ---- the project --------------------------------------------------------------------------------

$setting = if ($Nullness) { 'enable' } else { 'disable' }
$work = Join-Path $Root 'obj' 'fable-smoke' "nullable-$setting"
$out = Join-Path $work 'out'
# An earlier run's output would answer for this one.
if (Test-Path -LiteralPath $work) { Remove-Item -LiteralPath $work -Recurse -Force }
[void](New-Item -ItemType Directory -Force -Path $work)

$references = $surface | ForEach-Object { "    <ProjectReference Include=`"$($_.FullName)`" />" }
$project = Join-Path $work 'FableSmoke.fsproj'
Set-Content -LiteralPath $project -Value @"
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <OutputType>Exe</OutputType>
    <IsPackable>false</IsPackable>
    <Nullable>$setting</Nullable>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="Program.fs" />
    <PackageReference Include="FSharp.Core" />
$($references -join "`n")
  </ItemGroup>
</Project>
"@
# Fable compiles every source of a referenced project, so the program itself has nothing to touch.
Set-Content -LiteralPath (Join-Path $work 'Program.fs') -Value "module FableSmoke`n`n[<EntryPoint>]`nlet main _ = 0"

# ---- the compile --------------------------------------------------------------------------------

Write-Host "==== fable-smoke: $($surface.Count) packages, nullness $(if ($Nullness) { 'on' } else { 'off' })"
Push-Location $Root
try {
    # Seeded in the global scope so that a stage which never ran cannot read the last one's code.
    $global:LASTEXITCODE = 0
    dotnet tool restore
    if ($LASTEXITCODE -ne 0) { Fail "dotnet tool restore (exit $LASTEXITCODE)" }

    $global:LASTEXITCODE = 0
    dotnet fable $project -o $out --noCache
    if ($LASTEXITCODE -ne 0) { Fail "the Fable compile (exit $LASTEXITCODE): a package this repository ships to Fable consumers does not compile, see the errors above" }
}
finally { Pop-Location }

# ---- was every source compiled? -----------------------------------------------------------------

# The output mirrors the tree from the repository root, the nearest directory above every source.
$missing = @(
    foreach ($p in $surface) {
        [xml] $xml = Get-Content -LiteralPath $p.FullName -Raw
        foreach ($source in @($xml.SelectNodes('//Compile/@Include') | ForEach-Object Value)) {
            $js = Join-Path $out 'src' $p.Directory.Name ([IO.Path]::ChangeExtension($source, '.js'))
            if (-not (Test-Path -LiteralPath $js)) { "$($p.BaseName)/$source" }
        }
    }
)
if ($missing.Count -gt 0) { Fail "the compiler exited 0 and never saw: $($missing -join ', ')" }

Write-Host "==== fable-smoke: green - $($surface.Count) packages compiled, nullness $(if ($Nullness) { 'on' } else { 'off' })" -ForegroundColor Green
exit 0
