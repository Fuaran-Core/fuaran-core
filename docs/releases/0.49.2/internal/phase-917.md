- **`EffectiveN` answers over a decimal value past the float range** (Phase 917, DECISIONS.md D322;
  `Fuaran.Core.Column`) — class **internal**: no `api/` row, wire byte, refusal text or conformance vector moves.
  `Column.aggregateWeighted` converted every decimal value to a float for all four weighted aggregates, so
  `EffectiveN`, which reads only whether a value is present, refused a decimal past the float range as
  `AggregateOverflow`: over a decimal of 401 digits and a decimal of `1`, at weights of one, it now answers `2`.
  Decimal text that is not decimal and a value column of no numbers are refused as before, the weights are read as
  before, and `WeightedSum`, `WeightedMean` and `WeightedVariance` still refuse a decimal past the float range.
