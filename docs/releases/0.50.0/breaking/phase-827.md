- **A decimal holds at most 4,096 digits** (Phase 827, DECISIONS.md D328) — class **breaking**; no byte of a decimal
  inside the limit moves. `DecimalText.maxDigits` is the limit, counted over the canonical text: the sign, the point and
  every zero the canonical form does not write are free. A text past it is refused by `tryCanonical`, `isCanonical`,
  `compare`, `add` and `tryToFloat` as text that is not decimal is, and `DecimalText.isPastDigitLimit` tells the two
  apart; `add` is `None` where the exact sum is past it. So `ColumnCodec`'s readers and `Table.validate` answer
  `MalformedShape`, an aggregate over such a cell `CellOutsideType`, and a decimal `Sum` past the limit
  `AggregateOverflow`, each message naming the limit and not the digits. The total is judged once, as the answer, so the
  order of the rows never decides it. `laws/decimal-laws.json` gains vectors at the limit and past it, under the new
  reject class `pastDigitLimit`; every earlier vector keeps its bytes. **Migration:** a decimal of more than 4,096 digits
  is no longer read; round it before it is stored. Code that folds `DecimalText.add` must treat `None` as a refusal, not
  keep the total it had. A host that mirrors the family adds the limit when it takes these vectors.
