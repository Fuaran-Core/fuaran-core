/// Phase 893 — the 64-bit integer's rows of the cross-pipeline value table, and the column codec refusal's
/// class every codec row of the table prints.
///
/// A part of `ParityVectors`, divided from it at a module boundary when the table passed the source-length
/// ceiling, as `ParityQueryDeclarationRows` was: `ParityVectors.vectors` appends `int64Rows` after every earlier
/// row, so the table and its order are what they would be in one file. Internal: the public value stays
/// `ParityVectors.vectors`, and a consumer that compiles the kit with Fable compiles this file with it.
module internal Fuaran.Core.ParityInt64Rows

open Fuaran.Core

/// A codec refusal's class. Exhaustive, so a case added to `ColumnError` is a build error here rather
/// than a row that reads `<other>`.
let internal columnErrorClass (e: ColumnError) : string =
    match e with
    | NotJson _ -> "NotJson"
    | MissingField _ -> "MissingField"
    | MalformedShape _ -> "MalformedShape"
    | UnknownType _ -> "UnknownType"
    | TypeMismatch _ -> "TypeMismatch"
    | LengthMismatch _ -> "LengthMismatch"
    | NonFiniteFloat _ -> "NonFiniteFloat"
    | Malformed _ -> "Malformed"
    | RaggedColumns _ -> "RaggedColumns"

// ---- Phase 893 — the 64-bit integer. Under Fable an `int64` is a BigInt, so every surface that
// holds one (the cell text's reader, the codec's row, the typed vector, the exact sum, the order, the
// distinct count, the nearest-float read of the statistics) is a place the two pipelines can part.
// Each answer is ASCII: digits, a canonical float, a token, or a refusal's class.

/// `Int64Text.tryParse`'s answer, the value re-rendered, or `refused`.
let private int64Canon (s: string) : string =
    match Int64Text.tryParse s with
    | Some i -> string i
    | None -> "refused"

/// `ColumnCodec.decode` of a one-column int64 document whose `values` array is `values` (raw JSON),
/// re-encoded: `ok:<canonical bytes>`, or `refused:<class>`.
let private int64Decode (values: string) : string =
    let validity = values.Split ',' |> Array.map (fun _ -> "true") |> String.concat ","

    let doc =
        "{\"schema\":[{\"name\":\"c\",\"type\":\"int64\"}],\"columns\":{\"c\":{\"values\":["
        + values
        + "],\"validity\":["
        + validity
        + "]}}}"

    match ColumnCodec.decode doc with
    | Ok src -> "ok:" + ColumnCodec.encode src
    | Error e -> "refused:" + columnErrorClass e

/// `ColumnCodec.tryEncode` over a one-column source of type `ty`: `ok:<canonical bytes>`, or
/// `refused:<class>` (a cell the type cannot hold is refused by `Column.ofCells`).
let private typedEncode (ty: ColumnType) (cells: Cell list) : string =
    let encoded =
        Column.ofCells "c" ty cells
        |> Result.bind (fun col ->
            ColumnCodec.tryEncode (
                Embedded
                    { Schema = [ Field.create "c" ty ]
                      Columns = [ col ] }
            ))

    match encoded with
    | Ok text -> "ok:" + text
    | Error e -> "refused:" + columnErrorClass e

/// `Column.aggregate` over an int64 column, as the result cell's token or the refusal's class.
let private int64Aggregate (fn: AggFn) (cells: Cell list) : string =
    match Column.ofCells "l" Int64Type cells with
    | Error _ -> "<outside-type>"
    | Ok col ->
        match Column.aggregate fn col with
        | Ok cell -> Cell.token cell
        | Error(IncompatibleAggType _) -> "<incompatible>"
        | Error(AggregateOverflow d) -> "<overflow>" + d
        | Error(CellOutsideType _) -> "<outside-type>"
        | Error(WeightMissing _) -> "<weight-missing>"
        | Error(WeightUnread _) -> "<weight-unread>"
        | Error(InvalidWeight _) -> "<invalid-weight>"

/// The extremes and values past 2^53 an int64 column holds, with a null: each is a value a double
/// cannot hold exactly, so a pipeline that read one through a float would answer another number.
let private int64ColumnCells: Cell list =
    [ Int64 System.Int64.MaxValue
      Int64 9007199254740993L
      Null
      Int64 -9007199254740993L
      Int64 System.Int64.MinValue
      Int64 9007199254740993L
      Int 7 ]

/// Phase 893 — the rows of the 64-bit integer, appended after every earlier row.
let internal int64Rows: (string * string) list =
    [ "int64/canonical/max", int64Canon "9223372036854775807"
      "int64/canonical/min", int64Canon "-9223372036854775808"
      "int64/canonical/past-2-53", int64Canon "9007199254740993"
      "int64/canonical/zero", int64Canon "0"
      "int64/canonical/refused-past-max", int64Canon "9223372036854775808"
      "int64/canonical/refused-past-min", int64Canon "-9223372036854775809"
      "int64/canonical/refused-twenty-digits", int64Canon "10000000000000000000"
      "int64/canonical/refused-negative-zero", int64Canon "-0"
      "int64/canonical/refused-leading-zero", int64Canon "07"
      "int64/canonical/refused-plus", int64Canon "+5"
      "int64/canonical/refused-space", int64Canon " 5"
      "int64/canonical/refused-point", int64Canon "5.0"
      "int64/canonical/refused-exponent", int64Canon "1e3"
      "int64/canonical/refused-hex", int64Canon "0x1F"
      "int64/canonical/refused-underscore", int64Canon "1_000"
      "int64/canonical/refused-empty", int64Canon ""
      "int64/canonical/refused-null", int64Canon null
      "int64/canonical/refused-arabic-indic-digit", int64Canon "\u0661"
      "int64Codec/encode", typedEncode Int64Type int64ColumnCells
      "int64Codec/encode-into-decimal", typedEncode DecimalType [ Int64 System.Int64.MinValue; Int 3; Null ]
      "int64Codec/encode-refuses-float", typedEncode Int64Type [ Float 1.0 ]
      "int64Codec/encode-float-refuses-int64", typedEncode FloatType [ Int64 1L ]
      "int64Codec/decode", int64Decode "\"9223372036854775807\",\"-9223372036854775808\",\"9007199254740993\",\"0\""
      "int64Codec/decode-refuses-number", int64Decode "5"
      "int64Codec/decode-refuses-past-max", int64Decode "\"9223372036854775808\""
      "int64Codec/decode-refuses-non-canonical", int64Decode "\"007\""
      "int64Aggregate/sum", int64Aggregate Sum [ Int64 9007199254740993L; Int64 1L; Int64 -3L; Null ]
      "int64Aggregate/sum-at-max", int64Aggregate Sum [ Int64(System.Int64.MaxValue - 1L); Int64 1L ]
      "int64Aggregate/sum-past-max", int64Aggregate Sum [ Int64 System.Int64.MaxValue; Int64 1L ]
      "int64Aggregate/sum-past-min", int64Aggregate Sum [ Int64 System.Int64.MinValue; Int64 -2L ]
      "int64Aggregate/sum-returns-within", int64Aggregate Sum [ Int64 System.Int64.MaxValue; Int64 -1L; Int64 1L ]
      "int64Aggregate/min", int64Aggregate Min int64ColumnCells
      "int64Aggregate/max", int64Aggregate Max int64ColumnCells
      "int64Aggregate/count", int64Aggregate Count int64ColumnCells
      "int64Aggregate/count-distinct", int64Aggregate CountDistinct int64ColumnCells
      "int64Aggregate/mean", int64Aggregate Mean int64ColumnCells
      "int64Aggregate/median", int64Aggregate Median int64ColumnCells
      "int64Aggregate/stddev", int64Aggregate StdDev int64ColumnCells
      "int64Aggregate/first", int64Aggregate First int64ColumnCells
      "int64Aggregate/sum-empty", int64Aggregate Sum [ Null ]
      "int64Cell/token",
      [ Int64 -12L; Int -12; Int64 System.Int64.MinValue ]
      |> List.map Cell.token
      |> String.concat " "
      "int64Cell/order",
      [ Decimal "9223372036854775807.5"
        Int64 System.Int64.MaxValue
        Int 1
        Int64 9007199254740993L
        Int64 9007199254740992L ]
      |> List.sortWith (fun a b -> Cell.compare a b |> Option.defaultValue 0)
      |> List.map Cell.token
      |> String.concat " "
      "int64Cell/float-incomparable",
      (match Cell.compare (Int64 1L) (Float 1.0) with
       | Some c -> string c
       | None -> "none")
      "int64Widens/lattice",
      [ IntType, Int64Type
        Int64Type, DecimalType
        Int64Type, FloatType
        Int64Type, IntType
        DecimalType, Int64Type ]
      |> List.map (fun (a, b) -> if ColumnType.widens a b then "1" else "0")
      |> String.concat "" ]
