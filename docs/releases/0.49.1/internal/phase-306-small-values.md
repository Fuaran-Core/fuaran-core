- **`StdDev` and `EffectiveN` answer small values, and `EffectiveN` large weights** (DECISIONS.md D320;
  `Fuaran.Core.Column`) — class **internal**: no `api/` row, wire byte, refusal text or conformance vector moves.
  `StdDev` squared each deviation as a float, so a deviation below about `1e-154` lost bits and one below about
  `1.6e-162` vanished: `StdDev [1e-200; 3e-200]` answered `0`, where the answer is `1e-200`. `EffectiveN` had the
  same floor, and refused a total weight above about `1.34e154`. Where the plain formula's mean squared deviation
  (for `EffectiveN`, its sum of squared weights) falls below the normal range, or its squared total overflows, the
  same formula now runs again over the values scaled by a power of two; everywhere else the answer keeps its bits,
  held over 400,000 drawn columns against a copy of the formula as it stood.
