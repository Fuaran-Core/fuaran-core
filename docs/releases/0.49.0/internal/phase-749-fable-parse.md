- **The Fable arm of the number reader passes no style and no culture** (found by Phase 749; `Fuaran.Core.Wire`) —
  class **internal**: no `api/` row, wire byte or answer moves, and the .NET build compiles no changed line. Under
  `TreatWarningsAsErrors`, Fable 5.0.0 refused `Json.fs`'s two `FABLE_COMPILER` parses, `Double.TryParse` and
  `Int32.TryParse`, because it ignores their `NumberStyles` and provider. Each token is held to its grammar before
  the parse (the JSON number grammar; `[+-]?[0-9]+` and the digit count), so the JavaScript reading was never wrong.
  The arms now pass neither; the emitted JavaScript is the same call (the integer parse's style word moves from 4 to
  511, and fable-library-js reads only its hex bit, which neither sets). `FableSmokeCompleteness` reds a
  `NumberStyles` or `CultureInfo` in a `FABLE_COMPILER` arm of any package that ships its `fable/` sources. Fable 5.0.0
  still flags `Vector.Equals`'s type test (`Fuaran.Core.Column`), which cannot see a generic argument: under Fable
  a boxed `Vector<int>` equals a `Vector<float>` holding the same numbers, where .NET answers `false`.
