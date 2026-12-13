- **The strict reading walks the flat envelope's values** (Phase 746, `Fuaran.Core.Idl`, DECISIONS.md D306) — class
  **breaking**: under `NodeEnvelopeShape.FlatKind`, `Decode.valueStrictDetailed` and `decodeStrictDetailed` walk each
  node envelope member's value after the kind's fields, as they already did for the nested envelope. An undeclared
  member inside an envelope member's object (`"style":{"name":"s","extra":1}`), admitted by the flat strict reading
  before, is now `UndeclaredMember` at its own path (`style/extra`). A value of the wrong kind in an envelope member
  was already refused by both readings and is unchanged; the lenient readings are unchanged. A presence-keyed union
  declares no type parameter (the declaration check has refused one since Phase 474), so its picked case is walked at
  closed types and nothing changes there; the codec-only F# module holds no node, so it has no envelope to walk. No
  refusal-corpus vector is added: no family under `conformance/refusals/` carries a vocabulary today, and the seam
  family's readers are codec-only modules, which hold no node. No public surface and no generated module moves.
  **Migration:** none for a document the vocabulary's own encoder wrote; a flat-envelope document carrying an
  undeclared member inside an envelope member is now refused by the strict reading, as its nested twin was.
