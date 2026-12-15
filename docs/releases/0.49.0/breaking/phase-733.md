- **Only the literal `null` is refused as `NullNotRepresentable`** (Phase 733, `Fuaran.Core.Wire`, DECISIONS.md D315)
  — class **breaking**, a refusal's kind, sentence and wording; no managed surface moves. Text at a value position
  that begins with `n` but is not the four characters `null` (`not a document`, `nul`, `nulx`, `n`, `[nul]`,
  `{"a":nul}`) was refused as `NullNotRepresentable`, "null is not representable in the Fuaran wire JVal model". It
  is now `ExpectedToken` "expected 'null'" at the literal's first character, under both null policies: the answer
  `true` and `false` already gave for a near miss, and the one `Reader.readNull` and the lossless document reader
  already gave for `null`. The four characters decide: `null`, and text that begins with them (`nullx`,
  `nullable`), is refused as before, with the same two sentences. `JsonErrorKind.ExpectedToken`'s documentation names
  the `null` literal. The parser model (`proofs/JsonParse.fst`) moves with the reader and its extraction is
  regenerated, and the null-tolerance law "a truncated near-miss of the token is not absorbed" expects `ExpectedToken`
  under both policies: a host that runs the null-tolerance family needs the reader of the same version. An adopter of
  the proofs kit sees a changed `JsonParse` model at its next adoption. **Migration:** a consumer that pins the old refusal for malformed text moves its pin.
