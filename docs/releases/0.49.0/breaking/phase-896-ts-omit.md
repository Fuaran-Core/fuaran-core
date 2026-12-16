- **The generated TypeScript omit test reads a declared value as the decoder holds it** (found by Phase 896;
  `Fuaran.Core.Idl.Codegen`) — class **breaking**, the generated TypeScript text and the bytes its encoder writes
  for the shapes below; no `api/` row moves, and no committed generated module changes. The test that decides
  whether a member omitted at its default holds that default printed its declared value as a chain of reads, and
  three readings disagreed with the value the generated decoder produces. (1) An optional member the declared value
  carries was read further with no presence test, so a member whose declared value is `Box{o=Q{v=1}}` threw
  `TypeError` on a value whose `o` is absent; the test now asks `!== undefined` first, at every depth. (2) A member
  holding a presence-keyed union or an inline record was read at its own key, where the decoder lays its members
  on the holder, and a keyed case was tested by a `$type` it does not carry, so a declared value holding a keyed
  case threw, the plain default document `{"r":{}}` included. (3) Where the declared value leaves an optional
  keyed union absent, the test read a key no value carries, so every value counted as the default and a case it
  held was not written. The test now reads an inline member off its holder, as the encoder does, and picks a keyed
  case, or its absence, with the encoder's own `ePick`. On these shapes the generated TypeScript module now writes
  the interpreter's bytes, as the generated F# already did. **Migration:** regenerate a TypeScript module whose
  vocabulary declares such a value.
