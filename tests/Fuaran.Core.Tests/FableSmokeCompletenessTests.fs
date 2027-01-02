module Fuaran.Core.Tests.FableSmokeCompletenessTests

// ---------------------------------------------------------------------------
// Phase 185 — the Fable surface's MEMBERSHIP is derived, not remembered.
// Phase 800 — and every package on it is compiled under Fable here, in CI.
//
// STABILITY.md's claim is "Fable-clean on encode AND decode" for every public
// package. Which packages that claim covers was once a hand-maintained
// `<ProjectReference>` list in an in-repo Fable smoke beside a hand-written
// exclusion COMMENT, and the one thing such a list cannot notice is the package
// nobody added to it: measured by Phase 185, the column-operation package and
// `Fuaran.Core.Idl.Cli` were in neither.
//
// Phase 217 moved the compile and the value-parity run to the consumer that owns
// a Fable toolchain. A construct Fable does not support was then seen only at a
// version cut, so Phase 800 (DECISIONS.md D332) brought the COMPILE back:
// `tools/fable-smoke.ps1` compiles the surface on every push. The value run stays
// with that consumer (STABILITY.md "Fable cleanliness" names it). What this file
// holds is the DECLARATION of the surface, and that the smoke compiles all of it.
// A packable project either ships the `fable/` source distribution (the
// `Directory.Build.props` convention — which is what a Fable consumer actually
// compiles, and so is the act of making the claim) or it carries an entry in
// `fable-exclusions.json` (package, reason, the phase that decided). A new
// packable project is a FAILING TEST NAMING IT at the moment it is added, rather
// than a silent hole in a published claim.
//
// Three things about the checks below are deliberate:
//
//  * They run in BOTH directions. A packable project in neither set fails, AND an
//    exclusion that has gone stale fails — one naming a project that no longer
//    exists, one that stopped being packable, and one whose project SHIPS the
//    `fable/` sources anyway, so that the package makes the claim its entry denies.
//
//  * The derivation covers every project type under `src/`, not just `.fsproj`.
//    A C# project cannot ship F# sources for Fable, so the temptation is to
//    filter it out — but a packable project excused BY THE SHAPE OF THE
//    DERIVATION is excused with no reason on the record. A packable C# project
//    is therefore an ordinary exclusions entry (the C# facade carried one from
//    Phase 128 until Phase 231 removed the package at `0.33.0`).
//
//  * The smoke derives the surface for itself, and the two derivations are held to
//    one set, so neither can leave a package out alone. The compiler has ONE door:
//    the smoke is the only script or workflow that invokes it. The only authored
//    `Fable.Core` reference is the one library reference sanctioned by DECISIONS.md
//    — `Fuaran.Core.Wire`'s, which powers its own `#if FABLE_COMPILER` float-layout
//    arm and is the FIX for the recorded `Json.render` defect, not tooling.
// ---------------------------------------------------------------------------

open System.IO
open System.Text.Json
open System.Text.RegularExpressions
open Expecto

/// A project under `src/`, as this file reads it off disk.
type private SrcProject =
    {
        Name: string
        File: string
        Packable: bool
        /// Ships its F# sources under `fable/` — an `.fsproj` that does not `Content Remove` them.
        ShipsFableSources: bool
    }

/// One `fable-exclusions.json` entry.
type private Exclusion =
    { Package: string
      Reason: string
      Phase: string }

let private root = Snapshots.repoFile ""

let private srcDir = Snapshots.repoFile "src"

let private exclusionsFile = Snapshots.repoFile ("fable-exclusions.json")

let private buildPropsFile = Snapshots.repoFile "Directory.Build.props"

/// The one `<IsPackable>` reading, so the project-level answer and the repository
/// default answer cannot come apart. Matches the PROPERTY element only — the
/// `Condition="'$(IsPackable)' == 'true'"` attribute in `Directory.Build.props` is an
/// ItemGroup guard, not a declaration, and must not be read as one.
let private declaredIsPackable (xml: string) : bool option =
    let m = Regex.Match(xml, @"<IsPackable\s*>\s*([^<]*)\s*</IsPackable\s*>")

    if m.Success then
        Some(m.Groups[1].Value.Trim().ToLowerInvariant() = "true")
    else
        None

/// The opt-out from the `Directory.Build.props` source distribution — the element the two IDL
/// generation projects carry. Read as the ELEMENT, so a comment that mentions it does not count.
let private removesFableSources (xml: string) : bool =
    Regex.IsMatch(xml, @"<Content\s+Remove=""\*\.fs""\s*/>")

/// THE DERIVATION, in one place, over any directory laid out like `src/`: every project directly
/// under it, with whether it is packable and whether it ships the `fable/` sources. A project's
/// own `.?sproj` declaration wins; absent, `repoDefault` applies (the repository default from
/// `Directory.Build.props`); absent there too, the SDK's own default, which is `true`. Deliberately
/// NOT filtered by project type — see the header. Taking the directory is what lets the guard
/// below be proved on a fixture (Phase 230) instead of resting on whatever `src/` happens to hold.
let private packableProjectsIn (repoDefault: bool) (dir: string) : SrcProject list =
    Directory.GetDirectories dir
    |> Array.toList
    |> List.collect (fun projectDir ->
        Directory.GetFiles(projectDir, "*sproj")
        |> Array.toList
        |> List.map (fun file ->
            let xml = File.ReadAllText file
            let packable = declaredIsPackable xml |> Option.defaultValue repoDefault

            { Name = Path.GetFileNameWithoutExtension file
              File = file
              Packable = packable
              ShipsFableSources = packable && file.EndsWith ".fsproj" && not (removesFableSources xml) }))
    |> List.filter _.Packable
    |> List.sortBy _.Name

/// The repository default, read once from `Directory.Build.props`.
let private repoDefaultPackable () : bool =
    declaredIsPackable (File.ReadAllText buildPropsFile) |> Option.defaultValue true

/// Every packable project under this repository's `src/`.
let private packableProjects () : SrcProject list =
    packableProjectsIn (repoDefaultPackable ()) srcDir

/// How many project directories sit directly under `dir`, packable or not.
let private projectDirectoryCount (dir: string) : int =
    Directory.GetDirectories dir |> Array.length

/// The vacuity guard, as a function: does the derivation FILTER over this directory — are there
/// fewer packable projects than project directories? A derivation that excluded nothing has never
/// been shown to work, and over a tree with no unpackable project this reads `false`: the guard
/// cannot fail there, which is why it is proved on a fixture that has one rather than on `src/`.
let private derivationFilters (repoDefault: bool) (dir: string) : bool =
    (packableProjectsIn repoDefault dir).Length < projectDirectoryCount dir

/// Write one project file under `<root>/<name>/<name>.fsproj`.
let private writeProject (root: string) (name: string) (body: string) : unit =
    let dir = Path.Combine(root, name)
    Directory.CreateDirectory dir |> ignore

    File.WriteAllText(
        Path.Combine(dir, name + ".fsproj"),
        "<Project Sdk=\"Microsoft.NET.Sdk\">\n  <PropertyGroup>\n"
        + body
        + "  </PropertyGroup>\n</Project>\n"
    )

/// A src-shaped tree built for one test, in its own directory under the test's output and removed
/// afterwards. Built rather than committed so no `.fsproj` stands anywhere a repository-wide reading
/// of project files (this suite has several) could mistake it for a real project.
///   * `Shipped`     — declares nothing, so it takes the repository default and ships `fable/`.
///   * `OptedOut`    — packable, and removes the `.fs` content: the two IDL generation projects' shape.
///   * `Unpublished` — `<IsPackable>false</IsPackable>`: the project the guard needs to see filtered.
let private withFixtureTree (includeUnpackable: bool) (check: string -> unit) : unit =
    let root =
        Path.Combine(System.AppContext.BaseDirectory, "fable-smoke-fixture-" + System.Guid.NewGuid().ToString("N"))

    try
        writeProject root "Shipped" "    <TargetFramework>net10.0</TargetFramework>\n"
        writeProject root "OptedOut" "    <TargetFramework>net10.0</TargetFramework>\n    <Content Remove=\"*.fs\" />\n"

        if includeUnpackable then
            writeProject
                root
                "Unpublished"
                "    <TargetFramework>net10.0</TargetFramework>\n    <IsPackable>false</IsPackable>\n"

        check root
    finally
        if Directory.Exists root then
            Directory.Delete(root, true)

let private exclusions () : Exclusion list =
    use doc = JsonDocument.Parse(File.ReadAllText exclusionsFile)

    doc.RootElement.EnumerateArray()
    |> Seq.map (fun el ->
        let get name =
            match el.TryGetProperty(name: string) with
            | true, v -> v.GetString()
            | _ -> null

        { Package = get "package"
          Reason = get "reason"
          Phase = get "phase" })
    |> Seq.toList

/// Every repository file of the given extensions, outside build output and dependency folders.
let private repoFiles (extensions: string list) : string list =
    let skipped = [ "bin"; "obj"; "node_modules"; ".git"; "out" ]

    let rec walk (dir: string) : string list =
        let here =
            Directory.GetFiles dir
            |> Array.toList
            |> List.filter (fun f -> extensions |> List.exists (fun e -> f.EndsWith e))

        let below =
            Directory.GetDirectories dir
            |> Array.toList
            |> List.filter (fun d -> not (skipped |> List.contains (Path.GetFileName d)))
            |> List.collect walk

        here @ below

    walk root

/// A `dotnet fable` INVOCATION: the words on a line that is not a comment. A comment may name it.
let private invokesFable (line: string) : bool =
    let t = line.TrimStart()

    not (t.StartsWith "#" || t.StartsWith "//" || t.StartsWith "<!--")
    && Regex.IsMatch(t, @"\bdotnet\s+fable\b")

/// The compile smoke, repo-relative: the one script that invokes the compiler.
let private smokeScript = "tools/fable-smoke.ps1"

/// Run the smoke script with `args`, with `env` set in its environment.
let private runSmoke (env: (string * string) list) (args: string list) : ChildProcess.Output =
    let command =
        ChildProcess.argv
            "pwsh"
            ([ "-NoProfile"; "-NonInteractive"; "-File"; Snapshots.repoFile smokeScript ]
             @ args)

    match
        env
        |> List.fold (fun c (name, value) -> ChildProcess.withEnv name value c) command
        |> ChildProcess.run
    with
    | Ok o -> o
    | Error why -> failtestf "the compile smoke did not launch: %s" why

/// Run the smoke script over a tree built for one test, with a stand-in for `dotnet` ahead of the real
/// one: it writes `written` under the output's `src/` and answers the compile with `exit`. The tree
/// holds a package to compile (`Shipped`), one that is not packable and one that is excluded.
let private runSmokeWithStandIn (exit: int) (written: string) : ChildProcess.Output =
    let root =
        Path.Combine(System.AppContext.BaseDirectory, "fable-smoke-fixture-" + System.Guid.NewGuid().ToString("N"))

    let src, bin = Path.Combine(root, "src"), Path.Combine(root, "stand-in")

    try
        writeProject src "Shipped" "    <Compile Include=\"Shipped.fs\" />\n"
        writeProject src "Unpublished" "    <IsPackable>false</IsPackable>\n"
        writeProject src "Excluded" ""
        File.WriteAllText(Path.Combine(root, "fable-exclusions.json"), """[ { "package": "Excluded" } ]""")
        Directory.CreateDirectory bin |> ignore

        File.WriteAllLines(
            Path.Combine(bin, "dotnet.ps1"),
            [ "if ($args[0] -ne 'fable') { exit 0 }"
              "$out = $args[[Array]::IndexOf($args, '-o') + 1]"
              sprintf "[void](New-Item -ItemType File -Force -Path (Join-Path $out 'src/%s'))" written
              sprintf "exit %d" exit ]
        )

        let path =
            bin
            + string Path.PathSeparator
            + System.Environment.GetEnvironmentVariable "PATH"

        runSmoke [ "PATH", path ] [ "-Root"; root ]
    finally
        if Directory.Exists root then
            Directory.Delete(root, true)

/// The lines of the workflow job `name`: from its key to the next job's.
let private jobLines (name: string) (workflow: string) : string list =
    workflow.Replace("\r\n", "\n").Split '\n'
    |> Array.toList
    |> List.skipWhile (fun l -> l <> "  " + name + ":")
    |> function
        | [] -> []
        | key :: rest ->
            key
            :: (rest |> List.takeWhile (fun l -> not (Regex.IsMatch(l, @"^ {0,2}[\w-]"))))

let private fableCoreRefRe =
    Regex(@"<PackageReference\s+Include=""Fable\.Core""", RegexOptions.Compiled)

/// The one sanctioned authored `Fable.Core` reference (DECISIONS.md D332).
let private sanctionedFableCoreRef =
    Path.Combine("src", "Fuaran.Core.Wire", "Fuaran.Core.Wire.fsproj")

/// A name bound to a `StringBuilder` in a source file: `let sb = System.Text.StringBuilder(..)`, or a
/// parameter annotated `(sb: System.Text.StringBuilder)`.
let private builderNameRe =
    Regex(
        @"\b([a-z_]\w*)\s*(?::\s*(?:System\.Text\.)?StringBuilder\b|=\s*(?:new\s+)?(?:System\.Text\.)?StringBuilder\s*\()",
        RegexOptions.Compiled
    )

/// The `<name>.ToString()` reads of a builder bound in `source`, as 1-based line numbers. Under a
/// consumer's `<Nullable>enable</Nullable>`, Fable 5.0.0 compiles that call to `StringBuilder__ToString`,
/// which fable-library-js 5.0.0 does not export, so the module fails to load; `string sb` compiles to
/// the library's `toString` on either setting, and to the same override on .NET.
let private builderToStringLines (source: string) : int list =
    let names =
        builderNameRe.Matches source
        |> Seq.map _.Groups[1].Value
        |> Seq.distinct
        |> Seq.toList

    source.Split '\n'
    |> Array.toList
    |> List.indexed
    |> List.filter (fun (_, line) ->
        not (line.TrimStart().StartsWith "//")
        && names
           |> List.exists (fun n -> Regex.IsMatch(line, @"\b" + Regex.Escape n + @"\.ToString\(\s*\)")))
    |> List.map (fst >> (+) 1)

/// The lines of `source` that name a `NumberStyles` or a `CultureInfo` inside a `FABLE_COMPILER` arm, as
/// 1-based line numbers. Fable 5.0.0 ignores both arguments of a number parse and flags each, an error
/// under `TreatWarningsAsErrors`; an arm Fable compiles passes neither, and holds the text to its grammar
/// before the parse instead.
let private fableArmStyleLines (source: string) : int list =
    // One entry per open `#if`: `Some true` while its arm is the one Fable compiles, `Some false` while it
    // is the other, `None` for a condition that does not name `FABLE_COMPILER`.
    let mutable arms: bool option list = []
    let mutable found = []

    source.Split '\n'
    |> Array.iteri (fun i raw ->
        let line = raw.Trim()

        if line.StartsWith "#if " then
            let cond = line.Substring(4).Trim()

            arms <-
                (match cond with
                 | "FABLE_COMPILER" -> Some true
                 | "!FABLE_COMPILER" -> Some false
                 | _ -> None)
                :: arms
        elif line.StartsWith "#else" then
            match arms with
            | top :: rest -> arms <- Option.map not top :: rest
            | [] -> ()
        elif line.StartsWith "#endif" then
            arms <-
                match arms with
                | _ :: rest -> rest
                | [] -> []
        elif
            List.contains (Some true) arms
            && not (line.StartsWith "//")
            && (line.Contains "NumberStyles" || line.Contains "CultureInfo")
        then
            found <- (i + 1) :: found)

    List.rev found

[<Tests>]
let tests =
    testList
        "FableSmokeCompleteness"
        [ test "every packable project ships the fable/ sources or is excluded with a reason" {
              let excluded = exclusions () |> List.map _.Package |> Set.ofList

              let uncovered =
                  packableProjects ()
                  |> List.filter (fun p -> not (p.ShipsFableSources || excluded.Contains p.Name))
                  |> List.map _.Name

              Expect.equal
                  uncovered
                  []
                  ("These packable projects neither ship the fable/ source distribution nor appear in "
                   + "fable-exclusions.json. A package that ships cannot make STABILITY.md's Fable-clean "
                   + "claim without one or the other: ship the sources (the Directory.Build.props default) "
                   + "or add an exclusions entry saying why not.")
          }

          test "the derivation sees this repository's projects and tells the two kinds of package apart" {
              // Two halves matter here. An empty packable set would make the check above pass over
              // nothing (a wrong `src` path reads exactly like a clean repository); and a
              // source-distribution reading that said "ships" of everything would make every exclusion
              // look stale, or of nothing, every package look excluded.
              //
              // What is NOT asserted of `src/` any more is that some project declares
              // `IsPackable=false`. Until Phase 230 that held only because one unpackable project sat
              // there, which made the filter's proof depend on that project staying unpackable and
              // staying; every project under `src/` is packable now, and the filter is proved on a
              // fixture in the two tests below.
              let packable = packableProjects ()

              Expect.isGreaterThan packable.Length 10 "the packable set should hold most of src/"

              Expect.isTrue (packable |> List.exists _.ShipsFableSources) "most packages ship the fable/ sources"

              Expect.isTrue
                  (packable
                   |> List.exists (fun p -> p.File.EndsWith ".fsproj" && not p.ShipsFableSources))
                  "the two IDL generation projects opt out of the source distribution, and the reading sees it"
          }

          test "the derivation filters — over a fixture tree holding one unpackable project" {
              // The fixture stands in for the project this guard used to lean on. The derivation must
              // drop `Unpublished`, keep the other two, and read the source distribution of each one
              // correctly: `Shipped` ships `fable/`, `OptedOut` removes it.
              withFixtureTree true (fun root ->
                  let derived = packableProjectsIn true root

                  Expect.equal
                      (derived |> List.map _.Name)
                      [ "OptedOut"; "Shipped" ]
                      "the unpackable project is filtered out and the rest are kept, sorted"

                  Expect.equal
                      (derived |> List.map (fun p -> p.Name, p.ShipsFableSources))
                      [ "OptedOut", false; "Shipped", true ]
                      "the source-distribution reading tells an opted-out project from a shipping one"

                  Expect.isTrue
                      (derivationFilters true root)
                      "fewer packable projects than project directories: the filter is seen working")
          }

          test "the vacuity guard can FAIL — over a tree with no unpackable project it reads false" {
              // The go-red. `derivationFilters` is the comparison the guard makes; if it could only
              // ever answer `true` the guard would be decoration. Over a tree where every project is
              // packable — which is what `src/` is now — it answers `false`, which is the signal the
              // guard exists to raise. That is why the real tree is not asked the question.
              withFixtureTree false (fun root ->
                  Expect.equal
                      (packableProjectsIn true root |> List.map _.Name)
                      [ "OptedOut"; "Shipped" ]
                      "with no unpackable project, every project is kept"

                  Expect.isFalse
                      (derivationFilters true root)
                      "no project is filtered, so the guard reads false — it is able to fail")
          }

          test "every exclusion is well formed" {
              let entries = exclusions ()

              Expect.isNonEmpty entries "fable-exclusions.json holds at least one entry"

              let malformed =
                  entries
                  |> List.filter (fun e ->
                      System.String.IsNullOrWhiteSpace e.Package
                      || System.String.IsNullOrWhiteSpace e.Reason
                      || System.String.IsNullOrWhiteSpace e.Phase)
                  |> List.map _.Package

              Expect.equal malformed [] "each entry carries a package, a reason and the phase that decided it"

              let duplicated =
                  entries |> List.countBy _.Package |> List.filter (snd >> (<) 1) |> List.map fst

              Expect.equal duplicated [] "no package is listed twice"
          }

          test "no exclusion has gone stale" {
              // The direction a one-way check misses. An entry survives its own reason three ways, and
              // all three are silent: the project was deleted, it stopped being packable (so it is no
              // longer a claim anyone can make), or it SHIPS the fable/ sources after all, so every
              // Fable consumer compiles a package whose entry says it makes no portability promise.
              let packable = packableProjects ()
              let byName = packable |> List.map (fun p -> p.Name, p) |> Map.ofList

              let onDisk =
                  Directory.GetDirectories srcDir |> Array.map Path.GetFileName |> Set.ofArray

              let stale =
                  exclusions ()
                  |> List.choose (fun e ->
                      if not (onDisk.Contains e.Package) then
                          Some(e.Package + " — no such project under src/")
                      else
                          match byName.TryFind e.Package with
                          | None -> Some(e.Package + " — not packable, so it needs no exclusion")
                          | Some p when p.ShipsFableSources ->
                              Some(e.Package + " — it ships the fable/ sources, which is the claim; drop the entry")
                          | Some _ -> None)

              Expect.equal stale [] "every fable-exclusions.json entry still describes the tree it sits in"
          }

          // ---- the surface is compiled here, all of it, by one script ---------------------

          test "the compile smoke compiles exactly the packages that make the Fable claim" {
              let o = runSmoke [] [ "-ListPackages" ]
              Expect.equal o.Exit 0 (sprintf "%s -ListPackages: %s%s" smokeScript o.Stdout o.Stderr)

              let compiled =
                  o.Stdout.Split '\n'
                  |> Array.toList
                  |> List.map _.Trim()
                  |> List.filter ((<>) "")

              let claimed =
                  packableProjects () |> List.filter _.ShipsFableSources |> List.map _.Name

              Expect.isNonEmpty claimed "the surface was read"

              Expect.equal
                  (List.sort compiled)
                  (List.sort claimed)
                  "every package that ships the fable/ sources is compiled under Fable on every push, and no other"
          }

          test "CI runs the compile smoke, and nothing lets its failure pass" {
              let job =
                  File.ReadAllText(Snapshots.repoFile ".github/workflows/ci.yml")
                  |> jobLines "fable-smoke"
                  |> List.map _.Trim()

              Expect.contains job ("run: ./" + smokeScript) "ci.yml's fable-smoke job runs the script, nullness off"

              Expect.contains
                  job
                  ("run: ./" + smokeScript + " -Nullness")
                  "and again as a consumer whose project turns nullness on compiles these sources"

              let excused =
                  job
                  |> List.filter (fun l -> l.StartsWith "if:" || l.StartsWith "continue-on-error:")

              Expect.equal excused [] "the job is unconditional, and its red is the run's red"
          }

          test "the job reading is not vacuous — it stops at the next job and finds no job that is absent" {
              let workflow =
                  "jobs:\n  a:\n    steps:\n      - run: x\n\n  # about b\n  b:\n    if: y\n"

              Expect.equal
                  (jobLines "a" workflow)
                  [ "  a:"; "    steps:"; "      - run: x"; ""; "  # about b" ]
                  "one job"

              Expect.equal (jobLines "c" workflow) [] "no such job"
          }

          test "the smoke's verdict is the compiler's exit code, whatever files it wrote" {
              // Fable 5.0.0 writes every `.js` file and exits 1 on a source it cannot compile.
              let failed = runSmokeWithStandIn 1 "Shipped/Shipped.js"
              Expect.equal failed.Exit 1 (sprintf "exit 1 over a full output is red: %s%s" failed.Stdout failed.Stderr)
              Expect.stringContains failed.Stdout "the Fable compile (exit 1)" "and it says which step failed"

              let passed = runSmokeWithStandIn 0 "Shipped/Shipped.js"
              Expect.equal passed.Exit 0 (sprintf "exit 0 is green: %s%s" passed.Stdout passed.Stderr)

              Expect.stringContains
                  passed.Stdout
                  "1 packages compiled"
                  "the unpackable and the excluded project are not compiled"

              let unseen = runSmokeWithStandIn 0 "Shipped/Other.js"
              Expect.equal unseen.Exit 1 "a source the compiler never saw is red, although it exited 0"
              Expect.stringContains unseen.Stdout "Shipped/Shipped.fs" "and it is named"
          }

          test "one script invokes the Fable compiler, and it is the compile smoke" {
              // A second invocation would be a second list of packages, and a second verdict to trust.
              let invocations =
                  repoFiles [ ".ps1"; ".sh"; ".yml"; ".yaml"; ".cmd" ]
                  |> List.collect (fun f ->
                      File.ReadAllLines f
                      |> Array.filter invokesFable
                      |> Array.toList
                      |> List.map (fun _ -> Path.GetRelativePath(root, f).Replace('\\', '/')))

              Expect.equal invocations [ smokeScript ] "the compiler is invoked once, by the smoke"
          }

          test "the tool manifest pins the Fable compiler the README names" {
              use doc =
                  JsonDocument.Parse(File.ReadAllText(Snapshots.repoFile ".config/dotnet-tools.json"))

              let pin =
                  doc.RootElement.GetProperty("tools").GetProperty("fable").GetProperty("version").GetString()

              Expect.isTrue
                  ((File.ReadAllText(Snapshots.repoFile "README.md")).Contains(sprintf "Fable compiler `%s`" pin))
                  (sprintf "README.md names the compiler the smoke runs, `%s`" pin)
          }

          test "the only authored Fable.Core reference is the sanctioned library one" {
              // A TRANSITIVE Fable.Core is a restore artefact and not a breach; the line is an
              // AUTHORED reference. Wire's is sanctioned by DECISIONS.md: it powers Wire's own
              // `#if FABLE_COMPILER` float-layout emit, which is the fix for `Json.render` throwing
              // under Fable, and a Fable consumer of Wire needs it to compile that arm at all.
              let authored =
                  repoFiles [ "proj"; ".props"; ".targets" ]
                  |> List.filter (fun f -> fableCoreRefRe.IsMatch(File.ReadAllText f))
                  |> List.map (fun f -> Path.GetRelativePath(root, f))

              Expect.equal
                  authored
                  [ sanctionedFableCoreRef ]
                  "Fable.Core is referenced by Fuaran.Core.Wire alone — no test, probe or gate project carries it"
          }

          test "the invocation reading is not vacuous — it sees an invocation and passes a comment" {
              Expect.isTrue (invokesFable "dotnet fable x.fsproj -o out") "a bare invocation is one"
              Expect.isTrue (invokesFable "    dotnet  fable watch app") "indented, with a verb, is one"
              Expect.isFalse (invokesFable "# `dotnet fable` does not run here") "a comment is not"
              Expect.isFalse (invokesFable "dotnet fantomas --check src") "another tool is not"
          }

          // ---- a StringBuilder is read with `string sb`, never `sb.ToString()` ----------------

          test "no Fable-shipped source reads a StringBuilder with .ToString()" {
              let offenders =
                  packableProjects ()
                  |> List.filter _.ShipsFableSources
                  |> List.collect (fun p ->
                      Directory.GetFiles(Path.GetDirectoryName p.File, "*.fs")
                      |> Array.toList
                      |> List.collect (fun f ->
                          builderToStringLines (File.ReadAllText f)
                          |> List.map (fun i -> sprintf "%s:%d" (Path.GetRelativePath(root, f)) i)))

              Expect.equal
                  offenders
                  []
                  ("Under a consumer's <Nullable>enable</Nullable>, Fable 5.0.0 compiles StringBuilder.ToString() to "
                   + "StringBuilder__ToString, which fable-library-js 5.0.0 does not export, and the module fails to "
                   + "load. Write `string sb`.")
          }

          test "the builder reading is not vacuous — it sees a bound builder's ToString and passes others" {
              let src =
                  "let f () =\n"
                  + "    let sb = System.Text.StringBuilder()\n"
                  + "    sb.ToString()\n"
                  + "let g (b: StringBuilder) = b.ToString()\n"
                  + "let h (n: int) = n.ToString()\n"
                  + "let k (b: System.Text.StringBuilder) = string b\n"
                  + "// sb.ToString() in a comment\n"

              Expect.equal (builderToStringLines src) [ 3; 4 ] "the two builder reads, and nothing else"
          }

          // ---- a number parse in a Fable arm passes no style and no culture ---------------------

          test "no Fable-shipped source passes a number style or a culture in a FABLE_COMPILER arm" {
              let offenders =
                  packableProjects ()
                  |> List.filter _.ShipsFableSources
                  |> List.collect (fun p ->
                      Directory.GetFiles(Path.GetDirectoryName p.File, "*.fs")
                      |> Array.toList
                      |> List.collect (fun f ->
                          fableArmStyleLines (File.ReadAllText f)
                          |> List.map (fun i -> sprintf "%s:%d" (Path.GetRelativePath(root, f)) i)))

              Expect.equal
                  offenders
                  []
                  ("Fable 5.0.0 ignores a number parse's NumberStyles and provider and flags each, an error under "
                   + "TreatWarningsAsErrors. In a FABLE_COMPILER arm, hold the text to its grammar first and pass neither.")
          }

          test "the Fable-arm reading is not vacuous — it sees a style in the Fable arm and passes the other arm" {
              let src =
                  "#if FABLE_COMPILER\n"
                  + "    System.Int32.TryParse(s, NumberStyles.AllowLeadingSign, inv)\n"
                  + "#else\n"
                  + "    System.Int32.TryParse(s, NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture)\n"
                  + "#endif\n"
                  + "#if !FABLE_COMPILER\n"
                  + "    CultureInfo.InvariantCulture\n"
                  + "#else\n"
                  + "    // CultureInfo in a comment\n"
                  + "    x.ToString(CultureInfo.InvariantCulture)\n"
                  + "#endif\n"
                  + "let f = CultureInfo.InvariantCulture\n"

              Expect.equal (fableArmStyleLines src) [ 2; 10 ] "the two Fable-arm lines, and nothing else"
          } ]
