- **A decode path is refused at its first bad step; a read may ask for an unpaired surrogate's escape as U+FFFD; CI
  compiles the Fable surface with nullness on as well** (Phase 793, DECISIONS.md D335). One class for each of the three.
  **The decode path: breaking** (a refusal's path moves, and a document that was read is refused; no signature does).
  `DecodeError.decoder` refuses a step that is neither a string nor an integer as `WrongKind` at `path` and the step's
  index, where it answered `WrongKind` at `path`. An index below zero, which it read, is `OutOfRange` at the step. The
  first bad step is the one reported, and `DecodeError.resolvesIn` holds of each. A `path` that is no array is refused as
  it was. `DecodePath.ofJson` answers `None` for a negative index; `DecodePath.toJson` still writes the path it is given,
  so a path built by hand with one is written and not read back. The readers of a refusal inside another (`QueryError`'s
  `unreadableArgs`) move with it. **Migration:** match a malformed path at `[Key "path"; Index i]`; code that
  looked for the bad step itself after a refusal at `[Key "path"]` can be deleted.
  **The read options: breaking** (`record-widening`). `ReadOptions` gains `Surrogates: SurrogatePolicy`. `Refuse` is what
  `ReadOptions.strict` and `ReadOptions.tolerantOfNull` say, and every read under them, `Json.parse`, `JDoc.read` and the
  op-stream reader answer as they did. `ReplaceEscapes`, named in `ReadOptions.replacingSurrogates`, reads a `\uXXXX`
  escape of an unpaired surrogate as U+FFFD in a value and in a member name. Each replacement counts as one code point
  against a length bound, two names that become equal are `DuplicateMember`, and a raw unpaired surrogate is still
  refused. Two documents can read to one value under it, so never read a document that is hashed, chained or compared
  that way. **Migration:** a `ReadOptions` built with every field no longer compiles (`FS0764`); write
  `{ ReadOptions.strict with Limits = … }`.
  **The nullness constraint: internal.** `Fuaran.Core.Idl` compiles under Fable for a consumer that turns nullness on,
  where it failed with `FS0340`; no public type gains a constraint and no baseline moves. CI runs
  `tools/fable-smoke.ps1` with and without `-Nullness`. **Migration:** none.
  The proof kit's release asset moves with this entry by one paragraph of `JsonParse.fst`'s header, which says the opt-in
  reading is outside that model; no definition and no theorem of the kit moves.
