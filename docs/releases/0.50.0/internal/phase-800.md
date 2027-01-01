- **CI compiles every package on the Fable surface on every push** (Phase 800, DECISIONS.md D332, which supersedes
  D55) — class **internal**: no package, baseline or vector moves. `tools/fable-smoke.ps1` compiles every packable
  project `fable-exclusions.json` does not list, in one project, under the Fable compiler `5.0.0` that
  `.config/dotnet-tools.json` now pins, and answers by the compiler's exit code. A construct Fable refuses, as
  `StringComparer.Ordinal` was at the `0.38.1` and `0.46.0` cuts, is now red on the commit that adds it.
  `FableSmokeCompletenessTests` holds the packages compiled to the packages that ship the `fable/` sources. The value
  leg stays in `fuaran-dotnet`, and every version cut still cites its run. With `-Nullness` the script compiles the
  surface as a consumer that turns nullness on does; that fails today on one declaration in `Fuaran.Core.Idl`, and CI
  runs without it. **Migration:** none.
