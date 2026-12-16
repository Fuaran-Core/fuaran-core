- **The generated TypeScript reader refuses only the literal `null` as null** (Phase 733's TypeScript twin;
  `Fuaran.Core.Idl.Codegen`, DECISIONS.md D315.3) — class **breaking**, the generated TypeScript text and a
  refusal's sentence; no `api/` row moves, no committed generated module changes, and the refusal's code and path do
  not move (`InvalidJson` at the root). The reader every generated TypeScript module carries answered "null is not
  representable in the Fuaran wire JVal model" for any value beginning with `n`. It now decides as the F# reader
  does since Phase 733: the four characters `null`, and text beginning with them (`nullx`, `nullable`), keep that
  sentence; any other text beginning with `n` (`not a document`, `nul`, `nulx`, `n`, `[nul]`, `{"a":nul}`) is
  refused with "expected 'null'", the sentence `true` and `false` already gave for a near miss. The TypeScript
  reader reports no position and no reader kind; its sentence is the F# reader's message for each of Phase 733's
  inputs. **Migration:** regenerate a TypeScript module; a consumer that pins the old sentence for malformed text
  moves its pin.
