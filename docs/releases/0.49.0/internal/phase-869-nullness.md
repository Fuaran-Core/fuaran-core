- **A StringBuilder is read with `string sb`, so the Fable sources load under a consumer's nullness checking**
  (found by Phase 869; `Fuaran.Core.Text`, `Fuaran.Core.Wire`, `Fuaran.Core.OpStream`, `Fuaran.Core.Projection`,
  `Fuaran.Core.Idl`, `Fuaran.Core.Conformance`) — class **internal**: no `api/` row, wire byte or answer moves.
  A Fable-compiled consumer with `<Nullable>enable</Nullable>` compiled every `sb.ToString()` in the shipped
  sources, under Fable 5.0.0, to `StringBuilder__ToString`, which fable-library-js 5.0.0 does not export, so a
  module that held one (`JsonString` first, and everything above it) failed to load under node; with nullness off
  the same call compiled to the library's `toString`. The fifteen reads are now `string sb`, which compiles to
  `toString` on both settings and to the same override on .NET. `FableSmokeCompleteness` reds a
  `.ToString()` read of a bound builder in any package that ships its `fable/` sources.
