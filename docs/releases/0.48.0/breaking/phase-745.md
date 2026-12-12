- **A presence-keyed case's synthesised member is read at its declared type and compared in value space** (Phase
  745, `Fuaran.Core.Idl`, `Fuaran.Core.Idl.Codegen`, DECISIONS.md D305) — class **breaking**: the interpreter, the
  generated F# module and the generated TypeScript codec read the member a picked case synthesises at the type the
  union declares it at, and compare the value read with the declared value by the cross-host canonical text of
  each, where they compared the member's own canonical bytes. A member written at its default, under an alias,
  holding a member its condition drops, holding an enum case's alias or holding an undeclared member now reads as
  the declared value; each was refused `OutOfRange` at the member. A member that does not decode at its type is
  refused where it fails, beneath the member: `3.0` at an int member, admitted before, is `WrongKind` there. The
  strict readings (`Decode.valueStrictDetailed`, `decodeStrictDetailed`, the codec-only `decode<Name>Strict`) enter
  the member, so an undeclared member inside it is `UndeclaredMember` at its own path. The F\* model reads the
  member at its slot and compares model values (DECISIONS.md D284.5 amended); a synthesised value holding a number
  is still refused by name. Every generated module reaching a presence-keyed union moves, and
  `laws/canonical-form-laws.json` gains the `synthesised` law (12 vectors). **Migration:** regenerate; a consumer's
  drift guard over such a module moves once. A document that held one of the admitted spellings now reads; one
  holding a member that does not decode at its type is refused at the fault.
