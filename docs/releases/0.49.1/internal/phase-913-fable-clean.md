- **The `Step` trampoline unions require qualified access, and `Decimal128` digit reversal avoids `System.Array.Reverse`**
  (found by the `0.49.1` receiving Fable gate; `Fuaran.Core.Idl`, `Fuaran.Core.Column.Arrow`) — class **internal**: no
  `api/` row, wire byte, refusal text or conformance vector moves. Under Fable, a consumer compiles the `fable/`
  sources in one project, so `Fuaran.Core.Idl`'s `internal` `Work` and `Step<'T>` unions (Phase 903) entered scope on
  `open Fuaran.Core.Idl` and shadowed `Fuaran.Core.Deferred.Pending`; both unions now carry
  `[<RequireQualifiedAccess>]`. In `Fuaran.Core.Column.Arrow` (Phase 913), `Decimal128Wire.decode16` reversed its base-10
  digit buffer with `System.Array.Reverse`, which Fable 5.0.0 does not transpile; it now writes the reversed buffer in
  a direct index loop.
