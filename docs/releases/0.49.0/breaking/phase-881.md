- **A fold visits every value where its bytes start** (Phase 881, `Fuaran.Core.Idl.Codegen`, DECISIONS.md D314)
  — class **breaking**, the visit order and the generated text; no managed surface moves. (1) A generated fold visits
  the values a value holds in the order their bytes start in the canonical document, on both hosts: by the ordinal
  order of their keys under `KeyOrder.Sorted`, and in the encoder's order under `Declared`, where they followed the
  declaration. A value is still visited before the values it holds. (2) A presence-keyed union laid on a record is
  entered at the first key its case writes, so where the record writes another member's key between the union
  value's keys, what that member holds is visited between the value's members. (3) An inline record is walked by its
  holder and gets no fold function of its own. The visit set does not move. **Migration:** regenerate every module
  that requests `Derivation.Fold`, once. A fold changes order where a tagged case or a record declares the members
  holding its union out of key order, where a presence-keyed union is laid beside another member holding it, and,
  under `Declared`, where a presence-keyed case declares its members against its union's roster; a fold whose union
  reaches an inline record or a laid presence-keyed union moves its text. Check every caller that depends on the
  order of what a fold answers: the first of several values that takes effect, and lists of findings or carried
  values.
