/// Phase 766 - the CBOR identity spike's evidence (CborIdentitySpike.fs; the report is
/// docs/identity-encoding-spike.md). Throwaway measurement, kept for its findings: the encoder against
/// RFC 8949 Appendix A and an independent .NET oracle, the property `identity v = identity (parse
/// (render v))` for every rendering in `Rendering.all` over the number edge cases and every value of the
/// committed conformance corpus, the member-order finding, and the vector table
/// (docs/identity-encoding-spike-vectors.json), written by this run and held equal to it.
module Fuaran.Core.Tests.CborIdentitySpikeTests

open System
open System.IO
open Expecto
open Fuaran.Core
open Fuaran.Core.Tests
open Fuaran.Core.Tests.CborIdentitySpike

let private bytesOf (hexText: string) : byte[] = Convert.FromHexString hexText

let private encoded (v: JVal) : string =
    match encode v with
    | Ok b -> hex b
    | Error f -> failtestf "refused %A: %s" v (RenderFault.describe f)

let private idHex (v: JVal) : string option =
    identity v |> Result.toOption |> Option.map hex

// ---- the renderings, by name ------------------------------------------------------------------

let private renderings =
    [ "V1", Rendering.V1
      "V2", Rendering.V2
      "CrossHost", Rendering.CrossHost
      "Declared", Rendering.Declared ]

/// One JSON hop of `v` under a rendering: the guarded writer, then `Json.parse`.
type private Hop =
    | Same
    | Changed of string
    | Refused of string

let private hopWith (write: JVal -> Result<string, string>) (v: JVal) : Hop =
    match write v with
    | Error why -> Refused why
    | Ok text ->
        match Json.parse text with
        | Error why -> Refused("the text does not parse: " + why)
        | Ok back when idHex back = idHex v -> Same
        | Ok back -> Changed(Json.render back)

let private hop (r: Rendering) (v: JVal) = hopWith (Canonical.tryWrite r) v

/// The same hop through the UNGUARDED writer - what a writer that skips the guard would put on a wire.
let private unguardedHop (r: Rendering) (v: JVal) = hopWith (Canonical.write r >> Ok) v

let private hopText (h: Hop) : string =
    match h with
    | Same -> "same"
    | Changed json -> "changed: reads back as " + json
    | Refused why -> "refused: " + why

// ---- the vectors ------------------------------------------------------------------------------

let private nested (depth: int) (leaf: JVal) : JVal =
    let mutable v = leaf

    for _ in 1..depth do
        v <- JArr [ v ]

    v

/// The number edge cases the phase names, and the shapes around them.
let private edgeCases: (string * JVal) list =
    [ "int-zero", JInt 0
      "float-zero", JFloat 0.0
      "float-negative-zero", JFloat -0.0
      "int-one", JInt 1
      "float-one", JFloat 1.0
      "float-minus-one", JFloat -1.0
      "int32-max", JInt Int32.MaxValue
      "int32-min", JInt Int32.MinValue
      "float-int32-max", JFloat 2147483647.0
      "float-2^31-outside-int32", JFloat 2147483648.0
      "float-minus-2^31-minus-1-outside-int32", JFloat -2147483649.0
      "float-2^53", JFloat 9007199254740992.0
      "float-2^53-plus-2", JFloat 9007199254740994.0
      "float-minus-2^53", JFloat -9007199254740992.0
      "float-2^63", JFloat 9223372036854775808.0
      "float-minus-2^63", JFloat -9223372036854775808.0
      "float-largest-below-2^64", JFloat 18446744073709549568.0
      "float-2^64-past-the-integer-range", JFloat 18446744073709551616.0
      "float-minus-2^64-last-negative-integer", JFloat -18446744073709551616.0
      "float-minus-2^64-minus-4096-past-the-range", JFloat -18446744073709555712.0
      "float-1e20", JFloat 1e20
      "float-largest-finite", JFloat Double.MaxValue
      "float-half", JFloat 0.5
      "float-one-and-a-half", JFloat 1.5
      "float-0.1", JFloat 0.1
      "float-minus-4.1", JFloat -4.1
      "float-65503.5-past-half-precision-so-single", JFloat 65503.5
      "float-single-largest-finite", JFloat 3.4028234663852886e38
      "float-half-smallest-normal", JFloat 6.103515625e-05
      "float-half-smallest-subnormal", JFloat 5.960464477539063e-08
      "float-single-smallest-normal", JFloat 1.1754943508222875e-38
      "float-single-smallest-subnormal", JFloat 1.401298464324817e-45
      "float-double-smallest-normal", JFloat 2.2250738585072014e-308
      "float-double-largest-subnormal", JFloat 2.225073858507201e-308
      "float-double-smallest-subnormal", JFloat 5e-324
      "float-minus-double-smallest-subnormal", JFloat -5e-324
      "float-nan", JFloat nan
      "float-infinity", JFloat infinity
      "float-minus-infinity", JFloat -infinity
      "string-empty", JStr ""
      "string-controls", JStr "a\n\t\u0000\"\\"
      "string-astral", JStr "\U0001F600"
      "bool-true", JBool true
      "array-mixed", JArr [ JInt 1; JFloat 1.0; JFloat -0.0; JStr "1" ]
      "object-keys-authored-b-aa", JObj [ "b", JInt 1; "aa", JInt 2 ]
      "object-keys-authored-aa-b", JObj [ "aa", JInt 2; "b", JInt 1 ]
      "object-float-inside", JObj [ "x", JFloat 2.0; "y", JFloat 2.5 ]
      "nested-at-the-parse-cap", nested Json.defaultMaxDepth (JInt 0)
      "nested-past-the-parse-cap", nested (Json.defaultMaxDepth + 1) (JInt 0) ]

/// RFC 8949 Appendix A examples inside the value model, with the bytes the RFC writes.
let private appendixA: (JVal * string) list =
    [ JInt 0, "00"
      JInt 1, "01"
      JInt 10, "0a"
      JInt 23, "17"
      JInt 24, "1818"
      JInt 25, "1819"
      JInt 100, "1864"
      JInt 1000, "1903e8"
      JInt 1000000, "1a000f4240"
      JFloat 1000000000000.0, "1b000000e8d4a51000"
      JInt -1, "20"
      JInt -10, "29"
      JInt -100, "3863"
      JInt -1000, "3903e7"
      JFloat 1.1, "fb3ff199999999999a"
      JFloat 1.5, "f93e00"
      JFloat 3.4028234663852886e38, "fa7f7fffff"
      JFloat 1.0e300, "fb7e37e43c8800759c"
      JFloat 5.960464477539063e-8, "f90001"
      JFloat 0.00006103515625, "f90400"
      JFloat -4.1, "fbc010666666666666"
      JFloat infinity, "f97c00"
      JFloat nan, "f97e00"
      JFloat -infinity, "f9fc00"
      JBool false, "f4"
      JBool true, "f5"
      JStr "", "60"
      JStr "a", "6161"
      JStr "IETF", "6449455446"
      JStr "\"\\", "62225c"
      JStr "ü", "62c3bc"
      JStr "水", "63e6b0b4"
      JStr "𐅑", "64f0908591"
      JArr [], "80"
      JArr [ JInt 1; JInt 2; JInt 3 ], "83010203"
      JArr [ JInt 1; JArr [ JInt 2; JInt 3 ]; JArr [ JInt 4; JInt 5 ] ], "8301820203820405"
      JArr [ for i in 1..25 -> JInt i ], "98190102030405060708090a0b0c0d0e0f101112131415161718181819"
      JObj [], "a0"
      JObj [ "a", JInt 1; "b", JArr [ JInt 2; JInt 3 ] ], "a26161016162820203"
      JArr [ JStr "a"; JObj [ "b", JStr "c" ] ], "826161a161626163"
      JObj [ for c in "abcde" -> string c, JStr((string c).ToUpperInvariant()) ],
      "a56161614161626142616361436164614461656145" ]

/// Appendix A examples whose preferred float the numeric rule replaces with the integer.
let private ruleDepartures: (JVal * string * string) list =
    [ JFloat 0.0, "f90000", "00"
      JFloat -0.0, "f98000", "00"
      JFloat 1.0, "f93c00", "01"
      JFloat 65504.0, "f97bff", "19ffe0"
      JFloat 100000.0, "fa47c35000", "1a000186a0"
      JFloat -4.0, "f9c400", "23" ]

// ---- an independent oracle for numbers: .NET's own Half, float32 and bit converters -----------

let private oracleHead (major: int) (arg: uint64) : byte[] =
    let mt = byte (major * 32)

    let be (n: int) =
        [| for i in n - 1 .. -1 .. 0 -> byte ((arg >>> (8 * i)) &&& 0xFFUL) |]

    if arg < 24UL then
        [| mt + byte arg |]
    elif arg < 256UL then
        Array.append [| mt + 24uy |] (be 1)
    elif arg < 65536UL then
        Array.append [| mt + 25uy |] (be 2)
    elif arg < 4294967296UL then
        Array.append [| mt + 26uy |] (be 4)
    else
        Array.append [| mt + 27uy |] (be 8)

let private oracleNumber (f: float) : byte[] =
    let two64 = 18446744073709551616.0

    if Double.IsNaN f then
        [| 0xf9uy; 0x7euy; 0x00uy |]
    elif Double.IsInfinity f then
        (if f > 0.0 then
             [| 0xf9uy; 0x7cuy; 0x00uy |]
         else
             [| 0xf9uy; 0xfcuy; 0x00uy |])
    elif Math.Floor f = f && f >= -two64 && f < two64 then
        if f >= 0.0 then oracleHead 0 (uint64 f)
        elif f = -two64 then oracleHead 1 UInt64.MaxValue
        else oracleHead 1 (uint64 -f - 1UL)
    else
        let h: Half = Half.op_Explicit f
        let s = float32 f

        if float h = f then
            let b = BitConverter.HalfToUInt16Bits h
            [| 0xf9uy; byte (b >>> 8); byte b |]
        elif float s = f then
            let b = BitConverter.SingleToUInt32Bits s
            [| 0xfauy; byte (b >>> 24); byte (b >>> 16); byte (b >>> 8); byte b |]
        else
            let b = uint64 (BitConverter.DoubleToInt64Bits f)
            Array.append [| 0xfbuy |] [| for i in 7..-1..0 -> byte (b >>> (8 * i)) |]

// ---- the committed conformance corpus ---------------------------------------------------------

/// `v` with every `kitVersion` member's string blanked, at any depth. The stamp names the kit slot a file
/// was last re-stamped at, so it moves at every `open-slot` while the file's values do not; the table
/// witnesses the values, so its identities are taken over the stamp-free form (the table then holds
/// across a slot opening, which is a re-stamp and nothing else).
let rec stampFree (v: JVal) : JVal =
    match v with
    | JArr xs -> JArr(List.map stampFree xs)
    | JObj fs ->
        fs
        |> List.map (fun (k, x) ->
            match k, x with
            | "kitVersion", JStr _ -> k, JStr ""
            | _ -> k, stampFree x)
        |> JObj
    | x -> x

/// Every `.json` under conformance/, repository-relative with `/`, in ordinal order.
let private corpusFiles: Lazy<(string * JVal) list> =
    lazy
        (let root = OwnedConformance.root ()

         Directory.GetFiles(root, "*.json", SearchOption.AllDirectories)
         |> Array.map (fun f -> "conformance/" + Path.GetRelativePath(root, f).Replace('\\', '/'), f)
         |> Array.sortWith (fun (a, _) (b, _) -> String.CompareOrdinal(a, b))
         |> Array.map (fun (rel, f) ->
             match Json.parse (File.ReadAllText f) with
             | Ok v -> rel, stampFree v
             | Error why -> failtestf "%s does not parse: %s" rel why)
         |> List.ofArray)

/// Every value inside `v`, itself first, each with its path (`$`, `[i]`, `["key"]`).
let private values (v: JVal) : (string * JVal) list =
    let acc = ResizeArray()

    let rec go path x =
        acc.Add((path, x))

        match x with
        | JArr xs -> xs |> List.iteri (fun i y -> go (sprintf "%s[%d]" path i) y)
        | JObj fs ->
            for k, y in fs do
                go (sprintf "%s[\"%s\"]" path (Json.escape k)) y
        | _ -> ()

    go "$" v
    List.ofSeq acc

/// `v` with every object's members in Ordinal order, recursively.
let rec private sortedDeep (v: JVal) : JVal =
    match v with
    | JArr xs -> JArr(List.map sortedDeep xs)
    | JObj fs ->
        fs
        |> List.map (fun (k, x) -> k, sortedDeep x)
        |> List.sortWith (fun (a, _) (b, _) -> String.CompareOrdinal(a, b))
        |> JObj
    | x -> x

type private CorpusRun =
    {
        /// Per file: how many values it holds, and its root's identity.
        Files: (string * int * string) list
        /// Every (file, path, rendering, hop) that did not come back as the same identity.
        Lost: (string * string * string * string) list
        /// Identity classes holding more than one authored (V2) text: each class's texts, with where
        /// each was first seen.
        Classes: (string * (string * string * string) list) list
        /// Pairs of values whose CrossHost texts are equal and whose identities differ, or the reverse.
        PartitionFaults: string list
    }

let private corpusRun: Lazy<CorpusRun> =
    lazy
        (let byId =
            Collections.Generic.Dictionary<string, Collections.Generic.Dictionary<string, string * string>>()

         let crossById = Collections.Generic.Dictionary<string, string>()
         let idByCross = Collections.Generic.Dictionary<string, string>()
         let lost = ResizeArray()
         let faults = ResizeArray()

         let files =
             [ for rel, root in corpusFiles.Value do
                   let all = values root

                   for path, v in all do
                       let id = (idHex v).Value
                       let authored = Json.render v
                       let cross = Canonical.write Rendering.CrossHost v

                       match byId.TryGetValue id with
                       | true, texts -> texts.TryAdd(authored, (rel, path)) |> ignore
                       | _ ->
                           let texts = Collections.Generic.Dictionary<string, string * string>()
                           texts.Add(authored, (rel, path))
                           byId.Add(id, texts)

                       match crossById.TryGetValue id with
                       | true, c when c <> cross ->
                           faults.Add(sprintf "%s %s: one identity, two cross-host texts" rel path)
                       | true, _ -> ()
                       | _ -> crossById.Add(id, cross)

                       match idByCross.TryGetValue cross with
                       | true, i when i <> id ->
                           faults.Add(sprintf "%s %s: one cross-host text, two identities" rel path)
                       | true, _ -> ()
                       | _ -> idByCross.Add(cross, id)

                       for name, r in renderings do
                           match hop r v with
                           | Same -> ()
                           | h -> lost.Add((rel, path, name, hopText h))

                   yield rel, all.Length, (idHex root).Value ]

         let classes =
             [ for KeyValue(id, texts) in byId do
                   if texts.Count > 1 then
                       yield
                           id,
                           [ for KeyValue(text, (rel, path)) in texts -> text, rel, path ]
                           |> List.sortWith (fun (a, _, _) (b, _, _) -> String.CompareOrdinal(a, b)) ]
             |> List.sortWith (fun (ia, a) (ib, b) ->
                 match
                     compare (List.head a |> fun (t, _, _) -> t.Length) (List.head b |> fun (t, _, _) -> t.Length)
                 with
                 | 0 -> String.CompareOrdinal(ia, ib)
                 | c -> c)

         { Files = files
           Lost = List.ofSeq lost
           Classes = classes
           PartitionFaults = List.ofSeq faults })

// ---- the vector table -------------------------------------------------------------------------

/// The committed table, repository-relative.
[<Literal>]
let VectorsPath = "docs/identity-encoding-spike-vectors.json"

/// A value in the table's own form, which any JSON reader can hold: a number keeps its constructor,
/// a float its round-trip digits (`NaN`, `Infinity`, `-Infinity` and `-0` included), an object its
/// authored member order, an ill-formed string its UTF-16 units, and a run of single-item arrays its
/// depth (so a value nested past a reader's cap is still one line a reader can take).
let rec private form (v: JVal) : JVal =
    let str (s: string) =
        if Json.isWellFormedUtf16 s then
            JObj [ "str", JStr s ]
        else
            JObj [ "utf16", JArr [ for c in s -> JStr((int c).ToString("x4")) ] ]

    let rec depthOf (n: int) (x: JVal) =
        match x with
        | JArr [ inner ] -> depthOf (n + 1) inner
        | _ -> n, x

    match v with
    | JStr s -> str s
    | JInt i -> JObj [ "int", JInt i ]
    | JFloat f -> JObj [ "float", JStr(FloatLayout.roundTrip f) ]
    | JBool b -> JObj [ "bool", JBool b ]
    | JArr [ JArr [ _ ] ] ->
        let depth, leaf = depthOf 0 v
        JObj [ "nested", JObj [ "depth", JInt depth; "leaf", form leaf ] ]
    | JArr xs -> JObj [ "arr", JArr(List.map form xs) ]
    | JObj fs -> JObj [ "obj", JArr [ for k, x in fs -> JArr [ str k; form x ] ] ]

let private vectorRow (name: string) (v: JVal) : JVal =
    let tail =
        match encode v with
        | Ok b ->
            [ "cbor", JStr(hex b)
              "sha256", JStr(hex (Hash.sha256Bytes b))
              "jsonHop", JObj [ for n, r in renderings -> n, JStr(hopText (hop r v)) ]
              "unguardedJsonHop", JObj [ for n, r in renderings -> n, JStr(hopText (unguardedHop r v)) ] ]
        // The class alone: the guard's sentence quotes the offending key, which may itself be ill-formed.
        | Error f -> [ "refused", JStr(sprintf "%A" f.Class) ]

    JObj([ "name", JStr name; "value", form v ] @ tail)

let private refusals: (string * JVal) list =
    // Built from chars: an F# literal spells a lone surrogate escape as U+FFFD.
    [ "refused-lone-high-surrogate", JStr("a" + string (char 0xD800))
      "refused-lone-low-surrogate-in-a-key", JObj [ string (char 0xDC00), JInt 1 ]
      "refused-repeated-member", JObj [ "a", JInt 1; "a", JInt 2 ] ]

/// One value per line inside a fixed envelope: deterministic, LF, and readable line by line.
let private vectorsText () : string =
    let line (v: JVal) =
        match Json.tryRender v with
        | Ok t -> t
        | Error why -> failtestf "a vector row has no rendering: %s" why

    let run = corpusRun.Value

    let rows =
        [ for name, v in edgeCases -> vectorRow name v ]
        @ [ for v, _ in appendixA -> vectorRow ("rfc8949-appendix-a " + (hex (Result.defaultValue [||] (encode v)))) v ]
        @ [ for name, v in refusals -> vectorRow name v ]

    let corpus =
        [ for rel, count, id in run.Files -> JObj [ "file", JStr rel; "values", JInt count; "rootSha256", JStr id ] ]

    let classes =
        [ for id, texts in run.Classes |> List.truncate 3 ->
              JObj
                  [ "sha256", JStr id
                    "authored",
                    JArr [ for t, rel, path in texts -> JObj [ "file", JStr rel; "path", JStr path; "json", JStr t ] ] ] ]

    let header =
        JObj
            [ "kind", JStr "cborIdentityVectors"
              "encoding",
              JStr
                  "RFC 8949 section 4.2.1 deterministic CBOR (preferred serialisation, definite lengths, map keys in the bytewise order of their encodings); a JInt, and a float whose value is an integer in [-2^64, 2^64-1], as that integer (every zero is 0); every NaN as f97e00; the infinities half-width; any other float in the shortest of half, single and double width that holds it; an object as a map"
              "identity", JStr "sha256 over the cbor bytes"
              "valueForm",
              JStr
                  "{str}, {utf16: units}, {int}, {float: round-trip digits or NaN/Infinity/-Infinity}, {bool}, {arr}, {obj: [[key, value]...] in authored order}, {nested: {depth, leaf}} for depth single-item arrays around leaf"
              "jsonHop",
              JStr
                  "per rendering: the guarded canonical writer, then the JSON parser; same = the identity of what is read back equals the identity of the value"
              "unguardedJsonHop", JStr "the same hop through the unguarded writer" ]

    let headerText = (line header).TrimEnd('}')

    String.concat
        ""
        [ headerText
          ",\"vectors\":[\n"
          rows |> List.map line |> String.concat ",\n"
          "\n],\"corpus\":[\n"
          corpus |> List.map line |> String.concat ",\n"
          "\n],\"memberOrderClasses\":"
          string run.Classes.Length
          ",\"memberOrderExamples\":[\n"
          classes |> List.map line |> String.concat ",\n"
          "\n]}\n" ]

// ---- the tests --------------------------------------------------------------------------------

[<Tests>]
let tests =
    testList
        "CBOR identity spike"
        [ testCase "the four renderings the vectors name are Rendering.all, in order" (fun _ ->
              Expect.equal (renderings |> List.map snd) Rendering.all "a new rendering is a new column of every hop")

          testCase "RFC 8949 Appendix A: every example inside the value model encodes as the RFC writes it" (fun _ ->
              for v, expected in appendixA do
                  Expect.equal (encoded v) expected (sprintf "%A" v))

          testCase "the numeric rule departs from Appendix A's preferred float exactly where it says" (fun _ ->
              for v, rfcFloat, rule in ruleDepartures do
                  Expect.notEqual rfcFloat rule "a departure"
                  Expect.equal (encoded v) rule (sprintf "%A is the integer, not %s" v rfcFloat))

          testCase "one integer value is one encoding, whichever constructor holds it" (fun _ ->
              Expect.equal (encoded (JFloat 1.0)) (encoded (JInt 1)) "1.0 and 1"
              Expect.equal (encoded (JFloat -0.0)) (encoded (JInt 0)) "-0.0 and 0"
              Expect.equal (encoded (JFloat 2147483647.0)) (encoded (JInt Int32.MaxValue)) "Int32.MaxValue"
              Expect.equal (encoded (JFloat -2147483648.0)) (encoded (JInt Int32.MinValue)) "Int32.MinValue"
              Expect.equal (encoded (JFloat -nan)) (encoded (JFloat nan)) "every NaN is one value")

          testCase "the integer range ends at the edges of CBOR's major types 0 and 1" (fun _ ->
              Expect.equal (encoded (JFloat 9223372036854775808.0)) "1b8000000000000000" "2^63"
              Expect.equal (encoded (JFloat -9223372036854775808.0)) "3b7fffffffffffffff" "-2^63"

              Expect.equal
                  (encoded (JFloat 18446744073709549568.0))
                  "1bfffffffffffff800"
                  "the largest double below 2^64"

              Expect.equal (encoded (JFloat -18446744073709551616.0)) "3bffffffffffffffff" "-2^64, the last negative"
              Expect.equal (encoded (JFloat 18446744073709551616.0)) "fa5f800000" "2^64 is a float"
              Expect.equal (encoded (JFloat Double.MaxValue)) "fb7fefffffffffffff" "an integer past 2^64 is a float")

          testCase "the encoder agrees with .NET's own Half, float32 and bit converters on 300,000 numbers" (fun _ ->
              let rng = Random 766

              let population =
                  [ for _ in 1..100000 -> BitConverter.Int64BitsToDouble(rng.NextInt64()) ]
                  @ [ for _ in 1..100000 ->
                          float (BitConverter.Int32BitsToSingle(rng.Next()))
                          * (if rng.Next 2 = 0 then 1.0 else -1.0) ]
                  @ [ for _ in 1..100000 -> float (BitConverter.UInt16BitsToHalf(uint16 (rng.Next 65536))) ]

              let wrong =
                  population
                  |> List.filter (fun f -> encoded (JFloat f) <> hex (oracleNumber f))
                  |> List.truncate 5

              Expect.isEmpty wrong "every number encodes as the oracle does"

              // The probe reaches every branch: each width, and the integers, many times over.
              let byHead =
                  population
                  |> List.countBy (fun f ->
                      match (oracleNumber f)[0] with
                      | 0xf9uy
                      | 0xfauy
                      | 0xfbuy as b -> int b
                      | _ -> 0)
                  |> Map.ofList

              for b in [ 0; 0xf9; 0xfa; 0xfb ] do
                  Expect.isGreaterThan (Map.tryFind b byHead |> Option.defaultValue 0) 1000 (sprintf "head %02x" b))

          testCase
              "map keys sort by their encodings (length first), and authored order never reaches the bytes"
              (fun _ ->
                  // "b" (61 62) before "aa" (62 61 61): the shorter encoding first, where Ordinal text order puts "aa" first.
                  Expect.equal (encoded (JObj [ "aa", JInt 2; "b", JInt 1 ])) "a261620162616102" "length first"

                  Expect.equal
                      (encoded (JObj [ "aa", JInt 2; "b", JInt 1 ]))
                      (encoded (JObj [ "b", JInt 1; "aa", JInt 2 ]))
                      "one map")

          testCase
              "the guard: an ill-formed string and a repeated member are refused; a non-finite float is not"
              (fun _ ->
                  let cls v =
                      match encode v with
                      | Error f -> Some f.Class
                      | Ok _ -> None

                  for name, v in refusals |> List.take 2 do
                      Expect.equal (cls v) (Some RenderFaultClass.IllFormedString) name

                  Expect.equal
                      (cls (JObj [ "a", JInt 1; "a", JInt 2 ]))
                      (Some RenderFaultClass.RepeatedMember)
                      "a repeated member"

                  Expect.equal (cls (JArr [ JFloat nan; JFloat infinity ])) None "non-finite floats have an encoding")

          testCase
              "the edge cases: an identity survives every guarded JSON hop except where JSON cannot hold the value"
              (fun _ ->
                  let lost =
                      [ for name, v in edgeCases do
                            for n, r in renderings do
                                match hop r v with
                                | Same -> ()
                                | h -> yield name, n, h ]

                  let expected =
                      [ for name in
                            [ "float-nan"
                              "float-infinity"
                              "float-minus-infinity"
                              "nested-past-the-parse-cap" ] do
                            for n, _ in renderings -> name, n ]

                  Expect.equal
                      (lost |> List.map (fun (a, b, _) -> a, b))
                      expected
                      "the cases that do not survive, and no other"

                  for name, n, h in lost do
                      match name, h with
                      | "nested-past-the-parse-cap", Refused why ->
                          Expect.stringContains
                              why
                              "the text does not parse"
                              (sprintf "%s under %s: the writer writes it, the parser's cap refuses it" name n)
                      | _, Refused why ->
                          Expect.stringContains
                              why
                              "non-finite float"
                              (sprintf "%s under %s: the guarded writer refuses it" name n)
                      | _ -> failtestf "%s under %s: %s" name n (hopText h))

          testCase
              "the unguarded hop: a non-finite float is a non-JSON token (V1, V2) or the string of its token (CrossHost, Declared)"
              (fun _ ->
                  for name, tok in
                      [ "float-nan", "NaN"
                        "float-infinity", "Infinity"
                        "float-minus-infinity", "-Infinity" ] do
                      let v = edgeCases |> List.find (fst >> (=) name) |> snd

                      for n, r in renderings do
                          match unguardedHop r v, n with
                          | Refused why, ("V1" | "V2") ->
                              Expect.stringContains why "does not parse" (sprintf "%s %s" name n)
                          | Changed json, ("CrossHost" | "Declared") ->
                              Expect.equal
                                  json
                                  ("\"" + tok + "\"")
                                  (sprintf "%s under %s reads back as a string" name n)
                          | h, _ -> failtestf "%s under %s: %s" name n (hopText h))

          testCase "the committed corpus: every value's identity survives every rendering's JSON hop" (fun _ ->
              let run = corpusRun.Value
              Expect.isGreaterThan run.Files.Length 30 "the corpus was read"

              Expect.isGreaterThan
                  (run.Files |> List.sumBy (fun (_, n, _) -> n))
                  10000
                  "every value in it, not only the roots"

              Expect.isEmpty run.Lost "no value of the corpus loses its identity across a JSON hop")

          testCase
              "the committed corpus: the identity partitions its values exactly as the cross-host text does"
              (fun _ ->
                  Expect.isEmpty corpusRun.Value.PartitionFaults "equal identity iff equal cross-host canonical text")

          testCase "member order: corpus values that differ only in member order share one identity" (fun _ ->
              let classes = corpusRun.Value.Classes
              Expect.isNonEmpty classes "at least one corpus value has a twin that differs only in member order"

              for id, texts in classes do
                  let sorted =
                      texts
                      |> List.map (fun (t, _, _) ->
                          match Json.parse t with
                          | Ok v -> sortedDeep v
                          | Error why -> failtestf "%s" why)
                      |> List.distinct

                  Expect.equal sorted.Length 1 (sprintf "class %s differs in member order and nothing else" id))

          testCase "the table does not move when a slot opening re-stamps kitVersion" (fun _ ->
              let doc stamp =
                  match
                      Json.parse (
                          sprintf
                              "{\"kitVersion\": \"%s\", \"laws\": [{\"kitVersion\": \"%s\", \"n\": 1}]}"
                              stamp
                              stamp
                      )
                  with
                  | Ok v -> v
                  | Error why -> failtestf "%s" why

              Expect.equal
                  (idHex (stampFree (doc "0.47.1")))
                  (idHex (stampFree (doc "0.47.2")))
                  "stamp-free identity ignores the stamp"

              Expect.notEqual
                  (idHex (doc "0.47.1"))
                  (idHex (doc "0.47.2"))
                  "the stamped identity does move: the probe sees the stamp"

              let moved =
                  match
                      Json.parse "{\"kitVersion\": \"0.47.1\", \"n\": 1}",
                      Json.parse "{\"kitVersion\": \"0.47.1\", \"n\": 2}"
                  with
                  | Ok a, Ok b -> idHex (stampFree a) <> idHex (stampFree b)
                  | _ -> failtest "parse"

              Expect.isTrue moved "a changed value still moves the identity")

          testCase "the vector table is what this run writes, byte for byte" (fun _ ->
              let text = vectorsText ()
              let path = Snapshots.repoFile VectorsPath

              Approval.write Approval.Regen Approval.Regenerated.IdentityEncodingSpikeVectors path text
              |> ignore

              Expect.isTrue
                  (File.Exists path)
                  (sprintf
                      "%s is missing: FUARAN_REGEN=%s writes it"
                      VectorsPath
                      Approval.Regenerated.IdentityEncodingSpikeVectors)

              Expect.equal
                  (File.ReadAllText path)
                  text
                  (sprintf
                      "%s is not what this run writes: FUARAN_REGEN=%s rewrites it"
                      VectorsPath
                      Approval.Regenerated.IdentityEncodingSpikeVectors)

              match Json.parse text with
              | Ok _ -> ()
              | Error why -> failtestf "the table is not JSON this repository's reader takes: %s" why) ]
