- **The weighted aggregates and Kish's effective n are `AggFn` cases** (Phase 617, `Fuaran.Core.Column`, DECISIONS.md
  D297) — class **breaking**: `AggFn` gains `WeightedSum`, `WeightedMean`, `WeightedVariance` and `EffectiveN`
  (wire spellings `weightedSum`, `weightedMean`, `weightedVariance`, `effectiveN`), and `AggregateError` gains
  `WeightMissing`, `WeightUnread` and `InvalidWeight`, so an exhaustive match over either union stops compiling.
  `Column.aggregateWeighted fn values weights` evaluates the four over a value column and a weight column, each a
  sequential left-to-right fold over the present pairs (a null in either column skips the pair): `Σ w·x`,
  `Σ w·x / Σw`, the two-pass population variance `Σ w·((x − m)·(x − m)) / Σw`, and `(Σw · Σw) / Σ w·w`; each is a
  `Float` (`aggType`), `Null` where no pair is present or the weights sum to zero, and a negative or non-finite
  weight is refused by name. The one-column `Column.aggregate` refuses the four as `WeightMissing`, so every
  existing call answers what it answered; `Column.isWeighted` names them. **Migration:** an exhaustive match over
  `AggFn` adds the four cases (`Column.isWeighted` routes them to `aggregateWeighted`), and one over
  `AggregateError` adds the three refusals.
