- **The argument law file says how a tree is read, and two vectors hold it** (Phase 714's argument law file,
  `conformance/laws/capability-argument-laws.json`, DECISIONS.md D298) — class **additive**: the file gains two
  vectors and its description changes; no `api/` or `api/wire/` row, no verdict and no byte Core renders moves. The
  description said a `decodeArgs` vector expects "a tree or a document as its cross-host canonical text". That is
  true of a document only. `CapabilityCodec.decodeArgs` hands a tree on as authored: the slot's object written with
  no white space under `Rendering.V2`, its members in authored order at every depth and a float zero keeping its
  sign, which is the text `Capability.invocationKey` keys a capture by and `Capability.invocationPreimage` binds a
  grant to. The one tree in the file was `{"kind":"para"}`, so a host that sorted a tree's members passed every
  vector and keyed apart from Core. The description now states the reading, and `arguments-tree-as-authored` and
  `arguments-tree-negative-zero` (twenty-two vectors where there were twenty) each give one object as a tree and as
  a document: a reader that sorts a tree's members fails the first, and one that writes its `-0.0` as `0` fails the
  second. Canonicalising a tree at the seam is declined (D298.4): it would move every capture key and grant over a
  tree not already in sorted order. The family is not a copy in the shared corpus, so the corpus pin does not move.
  **Migration:** none for a package consumer. A host that reads this family reads a tree as authored; one that
  implemented the earlier description sorts nothing in a tree and keeps a float zero's sign.
