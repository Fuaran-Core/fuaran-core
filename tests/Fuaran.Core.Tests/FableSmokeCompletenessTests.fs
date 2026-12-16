module Fuaran.Core.Tests.FableSmokeCompletenessTests

// ---------------------------------------------------------------------------
// Phase 185 — the Fable surface's MEMBERSHIP is derived, not remembered.
// Phase 217 — and the Fable COMPILER is not in this repository.
//
// STABILITY.md's claim is "Fable-clean on encode AND decode" for every public
// package. Which packages that claim covers was once a hand-maintained
// `<ProjectReference>` list in an in-repo Fable smoke beside a hand-written
// exclusion COMMENT, and the one thing such a list cannot notice is the package
// nobody added to it: measured by Phase 185, the column-operation package and
// `Fuaran.Core.Idl.Cli` were in neither.
//
// Phase 217 moved the compile and the value-parity run to the consumer that owns
// a Fable toolchain (STABILITY.md "Fable cleanliness" names it), because the
// compiler belongs in applications and in the language's .NET implementation,
// not in the substrate. What stays HERE is the half that needs no Fable: the
// DECLARATION of the surface. A packable project either ships the `fable/`
// source distribution (the `Directory.Build.props` convention — which is what a
// Fable consumer actually compiles, and so is the act of making the claim) or it
// carries an entry in `fable-exclusions.json` (package, reason, the phase that
// decided). A new packable project is a FAILING TEST NAMING IT at the moment it
// is added, rather than a silent hole in a published claim.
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
//  * "No Fable compiler here" is CHECKED, not asserted (217.F): no script or
//    workflow in the repository invokes `dotnet fable`, the tool manifest does not
//    carry it, and the only authored `Fable.Core` reference is the one library
//    reference sanctioned by DECISIONS.md — `Fuaran.Core.Wire`'s, which powers
//    its own `#if FABLE_COMPILER` float-layout arm and is the FIX for the recorded
//    `Json.render` defect, not tooling.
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

/// A `dotnet fable` INVOCATION: the words on a line that is not a comment. Comments explaining why
/// the compiler is not here are allowed to name it.
let private invokesFable (line: string) : bool =
    let t = line.TrimStart()

    not (t.StartsWith "#" || t.StartsWith "//" || t.StartsWith "<!--")
    && Regex.IsMatch(t, @"\bdotnet\s+fable\b")

let private fableCoreRefRe =
    Regex(@"<PackageReference\s+Include=""Fable\.Core""", RegexOptions.Compiled)

/// The one sanctioned authored `Fable.Core` reference (DECISIONS.md, Phase 217).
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

          // ---- 217.F — no Fable compiler in this repository, checked ----------------------

          test "no script or workflow in this repository invokes dotnet fable" {
              let offenders =
                  repoFiles [ ".ps1"; ".sh"; ".yml"; ".yaml"; ".cmd" ]
                  |> List.collect (fun f ->
                      File.ReadAllLines f
                      |> Array.toList
                      |> List.indexed
                      |> List.filter (snd >> invokesFable)
                      |> List.map (fun (i, _) -> sprintf "%s:%d" (Path.GetRelativePath(root, f)) (i + 1)))

              Expect.equal
                  offenders
                  []
                  "the Fable compiler runs in the consumer that owns the toolchain (STABILITY.md \"Fable cleanliness\"), never here"
          }

          test "the tool manifest does not carry the Fable compiler" {
              let manifest = Snapshots.repoFile (Path.Combine(".config", "dotnet-tools.json"))
              use doc = JsonDocument.Parse(File.ReadAllText manifest)

              let tools =
                  match doc.RootElement.TryGetProperty "tools" with
                  | true, t -> t.EnumerateObject() |> Seq.map _.Name |> Seq.toList
                  | _ -> []

              Expect.isNonEmpty tools "the manifest was read (it carries fantomas at least)"
              Expect.isFalse (tools |> List.contains "fable") "no `fable` local tool"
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
