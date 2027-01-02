module Fuaran.Core.Tests.JsonReaderTests

// Phase 368 — `Reader`, the typed reading of a document, held to `Decoder.parse` (Phase 519: out
// of `Json`, its refusal a `DecodeError`, under the same `ReadOptions` as every reader).
//
// The reader runs the parser's own scanner (`Json.Scanner`), so it has no grammar of its own to be
// wrong about; what it adds is the typed collection and the shape checks. Its contract is stated
// against `Decoder.parse` and nothing else, so every test here computes the expected outcome by
// calling `Decoder.parse` and typing its tree, never by restating what the answer ought to be:
//
//   - a document `Decoder.parse` refuses is refused with exactly `Decoder.parse`'s refusal —
//     code, path AND sentence, the sentence carrying the position — whatever the reading asked for;
//   - a document it accepts is read to what typing its tree gives, or refused with `WrongKind` at
//     the value's path exactly when that typing fails.
//
// The differential runs every reading below over the parser corpus (the json vectors of the codec
// refusal corpus, Phase 299), the wire benchmark's five corpora (Phase 364), and a deterministic
// generated pool of documents with each one truncated, cut, and spliced with a grammar character.
// The comparison is shown able to fail: the same outcomes with every refusal position moved by one
// disagree on every refusal.

open Expecto
open Fuaran.Core
open Fuaran.Core.Tests.ProofOracle
open Fuaran.Core.Tests.ProofOracle.Bridges

let private inv = System.Globalization.CultureInfo.InvariantCulture

/// An outcome as comparable text: the typed value rendered, the document's refusal in full, or a
/// mismatch (the one `WrongKind` a reading answers: `Decoder.parse` never does).
let private readerOutcome (render: 'a -> string) (r: Result<'a, DecodeError>) : string =
    match r with
    | Ok a -> "ok " + render a
    | Error e when e.Code = DecodeCode.WrongKind -> "mismatch"
    | Error e -> DecodeError.render e

let private specOutcome (typing: JVal -> 'a option) (render: 'a -> string) (input: string) : string =
    match Decoder.parse ReadOptions.strict input with
    | Error e -> DecodeError.render e
    | Ok v ->
        match typing v with
        | Some a -> "ok " + render a
        | None -> "mismatch"

let private allSome (xs: 'b option list) : 'b list option =
    if List.forall Option.isSome xs then
        Some(List.map Option.get xs)
    else
        None

let private asStr =
    function
    | JStr s -> Some s
    | _ -> None

let private asNum =
    function
    | JInt i -> Some(float i)
    | JFloat f -> Some f
    | _ -> None

let private asInt =
    function
    | JInt i -> Some i
    | _ -> None

let private arrayOf (item: JVal -> 'b option) =
    function
    | JArr xs -> xs |> List.map item |> allSome |> Option.map Array.ofList
    | _ -> None

let private renderStrings (a: string[]) =
    Json.render (JArr [ for s in a -> JStr s ])

let private renderFloats (a: float[]) =
    a |> Array.map (fun f -> f.ToString("R", inv)) |> String.concat ","

let private renderInts (a: int[]) =
    a |> Array.map string |> String.concat ","

/// One reading: its name, and its outcome on an input by the reader and by the specification.
type private Reading =
    { Name: string
      Reader: string -> string
      Spec: string -> string }

let private reading (name: string) (r: Reader -> 'a) (typing: JVal -> 'a option) (render: 'a -> string) =
    { Name = name
      Reader = fun input -> readerOutcome render (Reader.read ReadOptions.strict r input)
      Spec = specOutcome typing render }

/// The `items` and `members` readings collect what their callbacks read.
let private itemsOfValues (r: Reader) : JVal list =
    let acc = ResizeArray<JVal>()
    Reader.items (fun r -> acc.Add(Reader.value r)) r
    List.ofSeq acc

let private membersOfValues (r: Reader) : (string * JVal) list =
    let acc = ResizeArray<string * JVal>()
    Reader.members (fun k r -> acc.Add((k, Reader.value r))) r
    List.ofSeq acc

/// The compute repository's incremental state, as its first consumer would read it: the `tokens`
/// member as a `string[]`, every other member as a value.
type private Member =
    | Tokens of string[]
    | Other of JVal

let private stateShaped (r: Reader) : (string * Member) list =
    let acc = ResizeArray<string * Member>()

    Reader.members
        (fun k r ->
            if k = "tokens" then
                acc.Add((k, Tokens(Reader.strings r)))
            else
                acc.Add((k, Other(Reader.value r))))
        r

    List.ofSeq acc

let private stateTyping (v: JVal) : (string * Member) list option =
    match v with
    | JObj fs ->
        fs
        |> List.map (fun (k, x) ->
            if k = "tokens" then
                arrayOf asStr x |> Option.map (fun a -> k, Tokens a)
            else
                Some(k, Other x))
        |> allSome
    | _ -> None

let private renderState (fs: (string * Member) list) =
    fs
    |> List.map (fun (k, m) ->
        k
        + "="
        + (match m with
           | Tokens a -> "tokens " + renderStrings a
           | Other v -> Json.render v))
    |> String.concat ";"

/// Phase 467 — the canonical reading over the TOKEN surface: every value is read back, by its
/// kind, into the `JVal` `Json.read` builds. Containers are walked through `items` / `members`,
/// scalars read through `value`, and a `null` token is left to `value` — which answers it by the
/// read's policy, so this reading admits exactly the strict grammar's language. The proved
/// statement is that it IS the parse (`proofs/JsonParse.fst`, `reader_rebuilds_the_parse`); the
/// differential below holds production to it over every pool.
let rec private rebuilt (r: Reader) : JVal =
    match Reader.peek r with
    | JsonToken.Array ->
        let acc = ResizeArray<JVal>()
        Reader.items (fun r -> acc.Add(rebuilt r)) r
        JArr(List.ofSeq acc)
    | JsonToken.Object ->
        let acc = ResizeArray<string * JVal>()
        Reader.members (fun k r -> acc.Add((k, rebuilt r))) r
        JObj(List.ofSeq acc)
    | JsonToken.Null
    | JsonToken.Bool
    | JsonToken.Number
    | JsonToken.String -> Reader.value r

let private readings: Reading list =
    [ reading "value" Reader.value Some Json.render
      reading "rebuilt" rebuilt Some Json.render
      reading "strings" Reader.strings (arrayOf asStr) renderStrings
      reading "floats" Reader.floats (arrayOf asNum) renderFloats
      reading "ints" Reader.ints (arrayOf asInt) renderInts
      reading
          "items"
          itemsOfValues
          (function
          | JArr xs -> Some xs
          | _ -> None)
          (fun xs -> Json.render (JArr xs))
      reading
          "members"
          membersOfValues
          (function
          | JObj fs -> Some fs
          | _ -> None)
          (fun fs -> Json.render (JObj fs))
      reading "state-shaped" stateShaped stateTyping renderState
      reading
          "items-of-strings"
          (fun r ->
              let acc = ResizeArray<string[]>()
              Reader.items (fun r -> acc.Add(Reader.strings r)) r
              List.ofSeq acc)
          (function
          | JArr xs -> xs |> List.map (arrayOf asStr) |> allSome
          | _ -> None)
          (fun xs -> xs |> List.map renderStrings |> String.concat ";") ]

// ---- the pool ----

/// A deterministic draw in [0, 65521), the wire benchmark's step.
let private next (x: int) = (x * 1103 + 12345) % 65521

/// String bodies that exercise the string routine's runs, escapes and surrogate refusals.
let private stringBodies =
    [| "a"
       "bcd"
       "\u00E9"
       string (char 0xD83D)
       string (char 0xDE00)
       "\\n"
       "\\\""
       "\\\\"
       "\\/"
       "\\u0041"
       "\\uD83D\\uDE00"
       "\\uD83D"
       "\\uDE00"
       "\\x"
       "\\u12"
       "\\u12G4"
       "r00007"
       "" |]

/// Number tokens: the Int32 edge, int53, past 2^53 (canonical and not), fractions, exponents, and
/// the JSON grammar's refusals.
let private numberTokens =
    [| "0"
       "-0"
       "7"
       "-12"
       "2147483647"
       "2147483648"
       "-2147483648"
       "-2147483649"
       "9007199254740992"
       "9007199254740993"
       "10000000000000000"
       "12345678901234567890"
       "1.5"
       "-0.25"
       "1e5"
       "1E+2"
       "2.5e-3"
       "1e400"
       "01"
       "1."
       "-"
       ".5"
       "1e"
       "0.0" |]

let private grammarChars = "[]{},:\"\\-0123456789.eEtfn x\n"

/// A string literal from up to three bodies (some ill-formed: the parser refuses those).
let private stringLit (x: int) =
    let a = stringBodies[x % stringBodies.Length]
    let b = stringBodies[(x / 7) % stringBodies.Length]

    let c =
        if x % 3 = 0 then
            stringBodies[(x / 11) % stringBodies.Length]
        else
            ""

    "\"" + a + b + c + "\""

/// A document of one of eight shapes, as text: homogeneous arrays (strings, numbers, Int32 integers),
/// mixed arrays, objects, nested arrays of strings, and the state shape.
let private document (seed: int) : string =
    let mutable x = seed % 65521

    let draw () =
        x <- next x
        x

    let many (f: unit -> string) =
        let k = draw () % 6
        "[" + String.concat "," [ for _ in 1..k -> f () ] + "]"

    let str () = stringLit (draw ())

    let num () =
        numberTokens[draw () % numberTokens.Length]

    let int () = string (draw () - 32000)

    let scalar () =
        match draw () % 4 with
        | 0 -> str ()
        | 1 -> num ()
        | 2 -> "true"
        | _ -> "false"

    let obj (value: unit -> string) =
        let k = draw () % 4

        "{"
        + String.concat "," [ for i in 1..k -> "\"k" + string (i % 3) + "\":" + value () ]
        + "}"

    match seed % 8 with
    | 0 -> many str
    | 1 -> many num
    | 2 -> many int
    | 3 -> many scalar
    | 4 -> obj scalar
    | 5 -> many (fun () -> many str)
    | 6 ->
        "{\"scheme\":"
        + str ()
        + ",\"tokens\":"
        + many str
        + ",\"rowGroups\":"
        + str ()
        + "}"
    | _ -> obj (fun () -> many scalar)

/// Each document as written, truncated, with a character removed, and with a grammar character
/// inserted and substituted.
let private variants (seed: int) (doc: string) : string list =
    let n = doc.Length
    let mutable x = (seed * 31 + 7) % 65521

    let draw () =
        x <- next x
        x

    let at () = if n = 0 then 0 else draw () % n

    let ch () =
        string grammarChars[draw () % grammarChars.Length]

    [ doc
      " " + doc + "\n"
      doc.Substring(0, at ())
      (let k = at () in if n = 0 then doc else doc.Remove(k, 1))
      (let k = at () in doc.Insert(k, ch ()))
      (let k = at () in if n = 0 then doc else doc.Remove(k, 1).Insert(k, ch ()))
      doc + ch () ]

let private corpusInputs: string list =
    RefusalCorpus.vectors
    |> List.filter (fun v -> v.Codec = "json")
    |> List.map _.Input

let private benchInputs: string list =
    Fuaran.Core.WireBench.Corpus.corpora
    |> List.map (fun (_, build) -> Json.render (build ()))

let private generatedInputs: string list =
    [ for seed in 1..4000 do
          yield! variants seed (document seed) ]

/// The reader's differential pool, read by the lossless document's differential too (Phase 640).
let pool: string list = corpusInputs @ benchInputs @ generatedInputs

/// Every disagreement between `reader` and `spec` over `inputs`, labelled, and the spec's tallies.
let private compare (name: string) (reader: string -> string) (spec: string -> string) (inputs: string list) =
    let mutable ok, mismatch, malformed = 0, 0, 0

    let diffs =
        [ for input in inputs do
              let s = spec input
              let r = reader input

              if s.StartsWith "ok " then ok <- ok + 1
              elif s = "mismatch" then mismatch <- mismatch + 1
              else malformed <- malformed + 1

              if r <> s then
                  let shown =
                      if input.Length > 120 then
                          input.Substring(0, 120) + "…"
                      else
                          input

                  yield sprintf "%s on %s\n  reader: %s\n  parse:  %s" name shown r s ]

    diffs, (ok, mismatch, malformed)

/// A reader outcome with its refusal position moved by one: the comparison must see it.
let private shifted (outcome: string) : string =
    let m =
        System.Text.RegularExpressions.Regex.Match(
            outcome,
            "^(InvalidJson at .* at position )(\\d+)$",
            System.Text.RegularExpressions.RegexOptions.Singleline
        )

    if m.Success then
        m.Groups[1].Value + string (int m.Groups[2].Value + 1)
    else
        outcome

let private mismatchAt (r: Result<'a, DecodeError>) =
    match r with
    | Error e when e.Code = DecodeCode.WrongKind -> Some(e.Path, e.Expected)
    | _ -> None

let private read (reading: Reader -> 'a) (input: string) =
    Reader.read ReadOptions.strict reading input

[<Tests>]
let tests =
    testList
        "JsonReader"
        [ test
              "every reading agrees with Decoder.parse, refusal for refusal, over the parser corpus and the generated pool" {
              Expect.isGreaterThan corpusInputs.Length 20 "the codec refusal corpus carries its json vectors"

              for r in readings do
                  let diffs, (ok, mismatch, malformed) = compare r.Name r.Reader r.Spec pool

                  Expect.isEmpty (List.truncate 5 diffs) (sprintf "%s: %d disagreements" r.Name diffs.Length)
                  // Each reading meets all three outcomes, so no leg of the agreement is vacuous.
                  Expect.isGreaterThan ok 50 (sprintf "%s: accepted documents in the pool" r.Name)
                  Expect.isGreaterThan malformed 1000 (sprintf "%s: refused documents in the pool" r.Name)

                  // `value` and the token rebuild read every value, so neither can mismatch.
                  if r.Name <> "value" && r.Name <> "rebuilt" then
                      Expect.isGreaterThan mismatch 50 (sprintf "%s: mismatched documents in the pool" r.Name)
          }

          test "the comparison can fail: refusal positions moved by one disagree on every refusal" {
              for r in readings |> List.filter (fun r -> r.Name = "value" || r.Name = "strings") do
                  let diffs, (_, _, malformed) = compare r.Name (r.Reader >> shifted) r.Spec pool
                  Expect.equal diffs.Length malformed (sprintf "%s: every refusal is seen moved" r.Name)
          }

          test
              "the extracted reader model rebuilds what the extracted parse reads, over the pool — the theorem, evaluated" {
              // `reader_rebuilds_the_parse` (proofs/JsonParse.fst) run on the EXTRACTED code: the
              // oracle's `read_rebuilt` beside its `parse_limited` under the strict policy, so the
              // extractor premise is sampled at the theorem rather than only at the twins.
              let cap = 512
              let b = JsonParseDiff.budget cap
              let lims = VectorOracle.JsonModel.modelLims (JsonLimits.depthOnly cap)
              let fr = JsonParseDiff.floatRead
              let mutable accepted = 0
              let mutable refused = 0

              for input in
                  corpusInputs
                  @ benchInputs
                  @ (generatedInputs |> List.chunkBySize 4 |> List.map List.head) do
                  let chs = JsonParseDiff.toChs input
                  let r = JsonParse.read_rebuilt fr (string cap) b lims true chs
                  let p = JsonParse.parse_limited fr (string cap) JsonParse.RejectNull b lims true chs
                  Expect.equal r p input

                  match p with
                  | JsonParse.ROk _ -> accepted <- accepted + 1
                  | _ -> refused <- refused + 1

              Expect.isGreaterThan accepted 50 "accepted documents"
              Expect.isGreaterThan refused 1000 "refused documents"

              // The comparison can lose: the reading is the STRICT parse, so the tolerant parse —
              // which erases a member null the reading hands to the strict policy — disagrees.
              let doc = JsonParseDiff.toChs "{\"a\":null,\"b\":1}"

              Expect.notEqual
                  (JsonParse.read_rebuilt fr (string cap) b lims true doc)
                  (JsonParse.parse_limited fr (string cap) JsonParse.EraseMemberNull b lims true doc)
                  "the tolerant parse erases what the strict reading refuses"
          }

          test "the typed readings of the benchmark corpora equal typing parse's tree" {
              let state = Json.render (Fuaran.Core.WireBench.Corpus.state ())
              let floats = Json.render (Fuaran.Core.WireBench.Corpus.floats ())

              let s = readings |> List.find (fun r -> r.Name = "state-shaped")
              let f = readings |> List.find (fun r -> r.Name = "floats")
              Expect.equal (s.Reader state) (s.Spec state) "state"
              Expect.stringStarts (s.Reader state) "ok " "the state corpus is read"
              Expect.equal (f.Reader floats) (f.Spec floats) "floats"
              Expect.stringStarts (f.Reader floats) "ok " "the float corpus is read"

              match read stateShaped state with
              | Ok fs ->
                  match List.find (fun (k, _) -> k = "tokens") fs with
                  | _, Tokens a -> Expect.equal a.Length Fuaran.Core.WireBench.Corpus.stateTokens "every token read"
                  | _ -> failtest "tokens read as a value"
              | Error e -> failtestf "%A" e
          }

          // Phase 519: a mismatch is `WrongKind` AT THE PATH of the value (it was a position and no
          // path); the sentence keeps the position.
          test "a mismatch names the value's path and the shape asked for" {
              let item = PathSegment.Index
              Expect.equal (mismatchAt (read Reader.strings "[\"a\",1]")) (Some([ item 1 ], "a string")) "item"

              match read Reader.strings "[\"a\",1]" with
              | Error e ->
                  Expect.equal
                      e.Message
                      (DecodeError.sentence DecodeCode.WrongKind "a string" "the value at position 5")
                      "the sentence, projected, keeps the position"
              | Ok v -> failtestf "read %A" v

              Expect.equal
                  (mismatchAt (read Reader.strings " [ \"a\" ,\n 1 ]"))
                  (Some([ item 1 ], "a string"))
                  "after whitespace"

              Expect.equal (mismatchAt (read Reader.strings "{\"a\":1}")) (Some([], "an array")) "root"

              Expect.equal
                  (mismatchAt (read Reader.ints "[1,2.5]"))
                  (Some([ item 1 ], "an Int32 integer"))
                  "a float is not an int"

              Expect.equal
                  (mismatchAt (read Reader.ints "[2147483648]"))
                  (Some([ item 0 ], "an Int32 integer"))
                  "past Int32 parse reads a JFloat"

              Expect.equal (mismatchAt (read Reader.floats "[1,\"2\"]")) (Some([ item 1 ], "a number")) "a string"

              Expect.equal
                  (mismatchAt (read (Reader.members (fun _ r -> Reader.ints r |> ignore)) "{\"a\":[1],\"b\":{}}"))
                  (Some([ PathSegment.Key "b" ], "an array"))
                  "inside a member"

              Expect.equal
                  (mismatchAt (read (Reader.items (Reader.strings >> ignore)) "[[\"a\"],[\"b\",2]]"))
                  (Some([ item 1; item 1 ], "a string"))
                  "nested"

              // The path resolves in the document, as every decode refusal's does.
              let doc = "{\"a\":[1],\"b\":{}}"

              match read (Reader.members (fun _ r -> Reader.ints r |> ignore)) doc, Json.parse doc with
              | Error e, Ok v -> Expect.isTrue (DecodeError.resolvesIn v e) "the mismatch's path resolves"
              | other -> failtestf "%A" other
          }

          test "a grammar refusal anywhere outranks a mismatch, and is parse's own" {
              for input in [ "[\"a\", 1, tru]"; "[1, \"x\"] ]"; "[\"a\", 2, \"\\uD83D\"]"; "{\"a\":1,}" ] do
                  let expected =
                      match Decoder.parse ReadOptions.strict input with
                      | Error e -> e
                      | Ok _ -> failtestf "%s parses" input

                  Expect.equal (read Reader.strings input) (Error expected) input
          }

          test "the depth cap is parse's: the Depth breach at the path of the container opened at it" {
              let deep = String.replicate 600 "[" + String.replicate 600 "]"
              let rec nestedItems (r: Reader) = Reader.items nestedItems r

              let expected =
                  match Decoder.parse ReadOptions.strict deep with
                  | Error e -> e
                  | Ok _ -> failtest "600 levels parse"

              Expect.equal expected.Code DecodeCode.LimitExceeded "parse's refusal is the cap"
              Expect.equal expected.Path (List.replicate 512 (PathSegment.Index 0)) "at the 513th array"
              Expect.equal (read nestedItems deep) (Error expected) "the reader's"

              let shallow = String.replicate 512 "[" + String.replicate 512 "]"
              Expect.equal (read nestedItems shallow) (Ok()) "512 levels read, as they parse"
          }

          // Phase 519: the reader takes `ReadOptions`, so it enforces every bound `Json.read` does,
          // with `Decoder.parse`'s refusal; it ran at the strict cap and nothing else before.
          test "the reader enforces a limits record and a null policy as Decoder.parse does" {
              let items2 =
                  { ReadOptions.strict with
                      Limits =
                          { JsonLimits.depthOnly 512 with
                              MaxArrayLength = 2 } }

              for input in [ "[1,2,3]"; "[1,2]"; "[1,2,3" ] do
                  Expect.equal
                      (Reader.read items2 Reader.ints input
                       |> Result.map (fun xs -> JArr [ for x in xs -> JInt x ]))
                      (Decoder.parse items2 input)
                      input

              let bytes4 =
                  { ReadOptions.strict with
                      Limits =
                          { JsonLimits.depthOnly 512 with
                              MaxDocumentBytes = 4 } }

              Expect.equal
                  (Reader.read bytes4 Reader.value "\"\u65E5\"")
                  (Decoder.parse bytes4 "\"\u65E5\"")
                  "the document-bytes bound, before a character is read"

              Expect.equal
                  (Reader.read ReadOptions.tolerantOfNull Reader.value "{\"a\":null,\"b\":1}")
                  (Ok(JObj [ "b", JInt 1 ]))
                  "the tolerant policy"
          }

          test "a reading that reads no value, or two where one is due, is a programming error" {
              Expect.throwsT<System.InvalidOperationException>
                  (fun () -> read (fun _ -> ()) "[]" |> ignore)
                  "nothing read"

              Expect.throwsT<System.InvalidOperationException>
                  (fun () -> read (fun r -> Reader.value r, Reader.value r) "[]" |> ignore)
                  "two values read"

              Expect.throwsT<System.InvalidOperationException>
                  (fun () -> read (Reader.members (fun _ _ -> ())) "{\"a\":1}" |> ignore)
                  "a member not read"

              Expect.throwsT<System.InvalidOperationException>
                  (fun () -> read (Reader.items (fun _ -> ())) "[1]" |> ignore)
                  "an item not read"

              Expect.equal (read (Reader.items (fun _ -> ())) "[]") (Ok()) "an empty array has nothing due"
          } ]

// Phase 465 — the LIMITED parse (`Json.read` under a limits record since Phase 519): held to the
// strict read where no bound but the cap can be reached, and to its record at every bound. The bounds are enforced on the way down, so each test below
// pins where a breach is raised (the path and the position) as well as that it is.

// ---- the token surface (Phase 467) ----

/// A host's own refusal, raised from inside a reading and caught around `Reader.read`: the shape a
/// wire host with position-dependent null rules gives a null it does not admit.
exception private HostRefusal of DecodeError

/// A host tree with a null of its own — what a wire host whose value type carries null builds.
type private Host =
    | HNull
    | HVal of JVal
    | HArr of Host list
    | HObj of (string * Host) list

let rec private renderHost (h: Host) : string =
    match h with
    | HNull -> "null"
    | HVal v -> Json.render v
    | HArr xs -> "[" + (xs |> List.map renderHost |> String.concat ",") + "]"
    | HObj fs ->
        "{"
        + (fs
           |> List.map (fun (k, v) -> Json.render (JStr k) + ":" + renderHost v)
           |> String.concat ",")
        + "}"

/// The host reading: `admit path` decides, at a null, whether it is read (`HNull`) or refused at
/// its own path — the one rule a position-free parse cannot carry, written in ten lines over the
/// token surface. Everything else is the reading `rebuilt` makes.
let rec private hostRead (admit: PathSegment list -> bool) (r: Reader) : Host =
    match Reader.peek r with
    | JsonToken.Null ->
        let path = Reader.path r

        if admit path then
            Reader.readNull r
            HNull
        else
            raise (
                HostRefusal(DecodeError.within path (DecodeError.make DecodeCode.WrongKind "a value, not null" "null"))
            )
    | JsonToken.Array ->
        let acc = ResizeArray<Host>()
        Reader.items (fun r -> acc.Add(hostRead admit r)) r
        HArr(List.ofSeq acc)
    | JsonToken.Object ->
        let acc = ResizeArray<string * Host>()
        Reader.members (fun k r -> acc.Add((k, hostRead admit r))) r
        HObj(List.ofSeq acc)
    | JsonToken.Bool
    | JsonToken.Number
    | JsonToken.String -> HVal(Reader.value r)

let private hostDecode
    (options: ReadOptions)
    (admit: PathSegment list -> bool)
    (input: string)
    : Result<Host, DecodeError> =
    try
        Reader.read options (hostRead admit) input
    with HostRefusal e ->
        Error e

let private admitAll (_: PathSegment list) = true
let private admitNone (_: PathSegment list) = false

let private codeOf (r: Result<'a, DecodeError>) =
    match r with
    | Ok _ -> "ok"
    | Error e -> sprintf "%A at %s: %s" e.Code (DecodePath.render e.Path) e.Message

/// The corpus's null fixtures (`reject/*null*`, `lenient/*null*`), or the reason the leg did not run.
let private nullFixtures (family: string) : (string * string) list =
    match SiblingCorpus.resolve family with
    | SiblingCorpus.Found root ->
        System.IO.Directory.GetFiles(System.IO.Path.Combine(root, family), "*null*.json")
        |> Array.filter (fun p -> not (p.EndsWith ".expected.json"))
        |> Array.sort
        |> Array.toList
        |> List.map (fun p -> System.IO.Path.GetFileNameWithoutExtension p, System.IO.File.ReadAllText p)
    | SiblingCorpus.NotAsked why -> skiptest why
    | SiblingCorpus.Absent why -> failtest why

[<Tests>]
let tokens =
    testList
        "JsonReader.tokens"
        [ test "peek names every kind of value without reading it, and the value is still due" {
              let kinds =
                  [ "null", JsonToken.Null
                    "true", JsonToken.Bool
                    "false", JsonToken.Bool
                    "-1.5e3", JsonToken.Number
                    "0", JsonToken.Number
                    "\"s\"", JsonToken.String
                    "[]", JsonToken.Array
                    "{}", JsonToken.Object ]

              for input, expected in kinds do
                  let seen = ResizeArray<JsonToken>()

                  let outcome =
                      read
                          (fun r ->
                              seen.Add(Reader.peek r)
                              seen.Add(Reader.peek r)

                              if expected = JsonToken.Null then
                                  Reader.readNull r
                                  None
                              else
                                  Some(Reader.value r))
                          (" " + input + " ")

                  Expect.equal (List.ofSeq seen) [ expected; expected ] input
                  Expect.isOk outcome input

                  if expected <> JsonToken.Null then
                      Expect.equal outcome (Decoder.parse ReadOptions.strict input |> Result.map Some) input
          }

          test "peek raises the grammar's refusal where no value can start, and a misuse where none is due" {
              Expect.equal
                  (read Reader.peek "@")
                  (Decoder.parse ReadOptions.strict "@" |> Result.map (fun _ -> JsonToken.Null))
                  "a character no value starts with is the parser's UnexpectedChar"

              Expect.equal
                  (read Reader.peek "   ")
                  (Decoder.parse ReadOptions.strict "   " |> Result.map (fun _ -> JsonToken.Null))
                  "the end of input is the parser's UnexpectedEndOfInput"

              Expect.throwsT<System.InvalidOperationException>
                  (fun () ->
                      read
                          (fun r ->
                              Reader.value r |> ignore
                              Reader.peek r)
                          "1"
                      |> ignore)
                  "a peek after the value is read is a programming error"
          }

          test
              "readNull reads the null token on the host's rule under either policy, and refuses a near miss as the literal's own" {
              for options in [ ReadOptions.strict; ReadOptions.tolerantOfNull ] do
                  Expect.equal (Reader.read options Reader.readNull "null") (Ok()) "a bare null is read"

                  Expect.equal
                      (Reader.read options (hostRead admitAll) "[null, 1, null]"
                       |> Result.map renderHost)
                      (Ok "[null,1,null]")
                      "array-item nulls are read"

              match read Reader.readNull "nul" with
              | Error e ->
                  Expect.equal e.Code DecodeCode.InvalidJson "a near miss is the grammar's refusal"
                  Expect.stringContains e.Message "expected 'null'" "named as the literal's"
              | Ok() -> failtest "nul read as null"

              match read Reader.readNull "1" with
              | Error e ->
                  Expect.equal e.Code DecodeCode.WrongKind "another value is a mismatch"
                  Expect.equal e.Expected "null" "expecting null"
              | Ok() -> failtest "1 read as null"
          }

          test "path is the null's own, root first, through members and items" {
              let paths = ResizeArray<PathSegment list>()

              let outcome =
                  read
                      (hostRead (fun p ->
                          paths.Add p
                          true))
                      "{\"a\":[0,{\"b\":null}],\"c\":null}"

              Expect.isOk outcome "read"

              Expect.equal
                  (List.ofSeq paths)
                  [ [ PathSegment.Key "a"; PathSegment.Index 1; PathSegment.Key "b" ]
                    [ PathSegment.Key "c" ] ]
                  "the two nulls, where they stand"
          }

          test "a host refuses a null at its own path and admits another by position — the rule no policy carries" {
              let input = "{\"a\":null,\"b\":null}"
              let admitA p = p = [ PathSegment.Key "a" ]

              match hostDecode ReadOptions.strict admitA input with
              | Error e ->
                  Expect.equal e.Code DecodeCode.WrongKind "refused as a wrong kind"
                  Expect.equal e.Path [ PathSegment.Key "b" ] "at the null's own path"
              | Ok h -> failtestf "admitted %s" (renderHost h)

              Expect.equal
                  (hostDecode ReadOptions.strict admitAll input |> Result.map renderHost)
                  (Ok "{\"a\":null,\"b\":null}")
                  "admitted everywhere, the nulls are the host's"

              // Neither policy can say this: strict refuses the document whole, at the root, and
              // tolerant erases both. Even the all-refusing host refuses at the null's own path.
              match Decoder.parse ReadOptions.strict input with
              | Error e ->
                  Expect.equal e.Code DecodeCode.InvalidJson "strict refuses the document"
                  Expect.equal e.Path [] "at the root"
              | Ok v -> failtestf "accepted %s" (Json.render v)

              match hostDecode ReadOptions.strict admitNone input with
              | Error e ->
                  Expect.equal e.Code DecodeCode.WrongKind "the all-refusing host refuses the value"
                  Expect.equal e.Path [ PathSegment.Key "a" ] "at the first null's own path"
              | Ok h -> failtestf "admitted %s" (renderHost h)

              Expect.equal
                  (Decoder.parse ReadOptions.tolerantOfNull input |> Result.map Json.render)
                  (Ok "{}")
                  "tolerant erases, so no refusal can name $.b"
          }

          test
              "under EraseMemberNull the members reading erases a member null before the host sees it; a root or item null is the host's" {
              let seen = ResizeArray<string>()

              let outcome =
                  Reader.read
                      ReadOptions.tolerantOfNull
                      (fun r ->
                          Reader.members
                              (fun k r ->
                                  seen.Add k
                                  Reader.value r |> ignore)
                              r)
                      "{\"a\":null,\"b\":1}"

              Expect.isOk outcome "read"
              Expect.equal (List.ofSeq seen) [ "b" ] "the erased member never reaches the host"

              Expect.equal
                  (hostDecode ReadOptions.tolerantOfNull admitAll "[null,{\"a\":null}]"
                   |> Result.map renderHost)
                  (Ok "[null,{}]")
                  "the item null is read by the host, the member null erased by the policy"
          }

          test
              "after a mismatch, a null the reading read is a value to the re-scan; one it never reached is the policy's" {
              // The document's own refusal outranks a mismatch (Phase 519) — less the nulls the host
              // read on its rule. A refusal of a null the host ADMITTED would be a refusal nobody asked for.
              let readThenMismatch (r: Reader) =
                  Reader.members
                      (fun k r ->
                          if k = "a" then
                              Reader.readNull r
                          else
                              Reader.strings r |> ignore)
                      r

              match read readThenMismatch "{\"a\":null,\"b\":1}" with
              | Error e ->
                  Expect.equal e.Code DecodeCode.WrongKind "the mismatch stands"
                  Expect.equal e.Path [ PathSegment.Key "b" ] "at the mismatch"
              | Ok() -> failtest "accepted"

              // A null past the mismatch was never reached: the read's policy answers it.
              match read (fun r -> Reader.strings r |> ignore) "[1, null]" with
              | Error e ->
                  Expect.equal e.Code DecodeCode.InvalidJson "the strict policy's refusal"
                  Expect.stringContains e.Message "null" "of the null"
              | Ok() -> failtest "accepted"

              // The grammar's refusal still outranks everything, past an admitted null too.
              match read readThenMismatch "{\"a\":null,\"b\":[1,}" with
              | Error e -> Expect.equal e.Code DecodeCode.InvalidJson "the grammar's refusal"
              | Ok() -> failtest "accepted"
          }

          test
              "the UI wire corpus's null fixtures: refused at the null's own path where the fixture refuses, read where it admits" {
              // The adoption probe (fuaran-core#467): the nine `reject/*null*` fixtures require a
              // refusal AT THE NULL'S PATH, which neither policy can give (strict refuses at the root,
              // tolerant erases and accepts); the two `lenient/*null*` fixtures must be accepted.
              let rejected = nullFixtures "reject"
              let lenient = nullFixtures "lenient"
              Expect.equal rejected.Length 9 "the nine reject fixtures"
              Expect.equal lenient.Length 2 "the two lenient fixtures"

              let refusedAt =
                  [ for name, input in rejected ->
                        match hostDecode ReadOptions.strict admitNone input with
                        | Error e when e.Code = DecodeCode.WrongKind -> name, DecodePath.render e.Path
                        | other -> failtestf "%s: %s" name (codeOf other) ]

              for name, path in refusedAt do
                  Expect.notEqual path (DecodePath.render []) (name + ": the path is the null's, never the root")

              let pathOf (name: string) =
                  List.tryFind (fun (n, _) -> n = name) refusedAt |> Option.map snd

              Expect.equal
                  (pathOf "reject-image-srcset-null")
                  (Some(DecodePath.render [ PathSegment.Key "kind"; PathSegment.Key "srcSet" ]))
                  "srcSet"

              Expect.equal
                  (pathOf "reject-null-action-notify-payload")
                  (Some(
                      DecodePath.render [ PathSegment.Key "kind"; PathSegment.Key "onClick"; PathSegment.Key "payload" ]
                  ))
                  "payload"

              for name, input in lenient do
                  Expect.isOk (hostDecode ReadOptions.strict admitAll input) (name + ": admitted by the host's rule")
                  Expect.isError (Decoder.parse ReadOptions.strict input) (name + ": refused by the strict policy")

              // What the tolerant policy gets wrong, measured: it admits the document the fixture refuses.
              let srcSet =
                  rejected |> List.find (fun (n, _) -> n = "reject-image-srcset-null") |> snd

              Expect.isOk (Decoder.parse ReadOptions.tolerantOfNull srcSet) "EraseMemberNull erases the refused null"
          } ]

let private wide: JsonLimits =
    { MaxDepth = 512
      MaxStringLength = 1 <<< 20
      MaxArrayLength = 100000
      MaxObjectMembers = 100000
      MaxDocumentBytes = 1 <<< 25 }

let private under (limits: JsonLimits) : ReadOptions =
    { ReadOptions.strict with
        Limits = limits }

let private breach (limits: JsonLimits) (input: string) : JsonLimitBreach =
    match Json.read (under limits) input with
    | Error(JsonRefusal.LimitExceeded b) -> b
    | other -> failtestf "%s: expected a breach, got %A" input other

let private accepted (limits: JsonLimits) (input: string) : JVal =
    match Json.read (under limits) input with
    | Ok v -> v
    | Error e -> failtestf "%s: expected acceptance, got %A" input e

[<Tests>]
let limits =
    testList
        "JsonLimits"
        [ test "a record whose bounds the pool never reaches reads as the strict read, over the corpus and the pool" {
              let mutable ok = 0
              let mutable refused = 0

              for input in pool do
                  let expected = Json.read ReadOptions.strict input
                  let actual = Json.read (under wide) input

                  Expect.equal actual expected input

                  match actual with
                  | Ok _ -> ok <- ok + 1
                  | Error _ -> refused <- refused + 1

              Expect.isGreaterThan ok 50 "accepted documents in the pool"
              Expect.isGreaterThan refused 1000 "refused documents in the pool"

              // The depth cap is the `Depth` breach at the bracket that passed it, with the path to
              // it — under the strict options as under any record (Phase 519).
              let deep = String.replicate 600 "[" + String.replicate 600 "]"

              Expect.equal
                  (breach ReadOptions.strict.Limits deep)
                  { Limit = JsonLimit.Depth
                    Declared = Json.defaultMaxDepth
                    Path = List.replicate Json.defaultMaxDepth (PathSegment.Index 0)
                    Position = Json.defaultMaxDepth }
                  "the strict read's cap is the Depth breach"
          }

          test
              "each bound admits a document exactly at it and refuses one past it, naming the limit, its value, the path and the position" {
              // Depth: the bound admits that many nested containers; the next is refused at its
              // bracket, with the path to it.
              accepted { wide with MaxDepth = 2 } "[[1]]" |> ignore

              Expect.equal
                  (breach { wide with MaxDepth = 2 } "[[[1]]]")
                  { Limit = JsonLimit.Depth
                    Declared = 2
                    Path = [ PathSegment.Index 0; PathSegment.Index 0 ]
                    Position = 2 }
                  "depth"

              // Strings, in CODE POINTS: a surrogate pair is one, whichever spelling it arrived
              // in, so an astral string of the bound's length is admitted where a UTF-16 count
              // would refuse it. The breach is just past the code point that passed the bound.
              accepted { wide with MaxStringLength = 3 } "\"abc\"" |> ignore

              Expect.equal
                  (breach { wide with MaxStringLength = 3 } "\"abcd\"")
                  { Limit = JsonLimit.StringLength
                    Declared = 3
                    Path = []
                    Position = 5 }
                  "string"

              let smile = "\U0001F600"

              accepted { wide with MaxStringLength = 3 } ("\"" + smile + smile + smile + "\"")
              |> ignore

              accepted { wide with MaxStringLength = 3 } "\"\\uD83D\\uDE00\\uD83D\\uDE00\\uD83D\\uDE00\""
              |> ignore

              Expect.equal
                  (breach { wide with MaxStringLength = 3 } ("\"" + smile + smile + smile + smile + "\"")).Position
                  8
                  "four astral code points: refused after the fourth pair's HIGH half, before its low half is read"

              Expect.equal
                  (breach { wide with MaxStringLength = 3 } "\"\\u0061\\u0062\\u0063\\u0064\"").Position
                  25
                  "four escaped code points: refused after the fourth escape"

              // A member KEY is a string: its breach is the object's.
              Expect.equal
                  (breach { wide with MaxStringLength = 3 } "{\"abcd\":1}")
                  { Limit = JsonLimit.StringLength
                    Declared = 3
                    Path = []
                    Position = 6 }
                  "key"

              // A nested string value names its own position.
              Expect.equal
                  (breach { wide with MaxStringLength = 3 } "{\"a\":[\"abcd\"]}").Path
                  [ PathSegment.Key "a"; PathSegment.Index 0 ]
                  "nested string"

              // Arrays: the `max + 1`-th item is refused where it would start, the array's path.
              accepted { wide with MaxArrayLength = 2 } "[1,2]" |> ignore
              accepted { wide with MaxArrayLength = 0 } "[]" |> ignore

              Expect.equal
                  (breach { wide with MaxArrayLength = 2 } "[1,2,3]")
                  { Limit = JsonLimit.ArrayLength
                    Declared = 2
                    Path = []
                    Position = 5 }
                  "items"

              Expect.equal
                  (breach { wide with MaxArrayLength = 2 } "{\"a\":[1,2,3]}").Path
                  [ PathSegment.Key "a" ]
                  "nested items"

              // Objects: the `max + 1`-th member is refused at its key's opening quote.
              accepted { wide with MaxObjectMembers = 2 } "{\"a\":1,\"b\":2}" |> ignore
              accepted { wide with MaxObjectMembers = 0 } "{}" |> ignore

              Expect.equal
                  (breach { wide with MaxObjectMembers = 2 } "{\"a\":1,\"b\":2,\"c\":3}")
                  { Limit = JsonLimit.ObjectMembers
                    Declared = 2
                    Path = []
                    Position = 13 }
                  "members"

              // An erased member null is not a member.
              Expect.equal
                  (Json.read
                      { ReadOptions.tolerantOfNull with
                          Limits = { wide with MaxObjectMembers = 1 } }
                      "{\"a\":null,\"b\":1}")
                  (Ok(JObj [ "b", JInt 1 ]))
                  "tolerant"

              // Document bytes, in UTF-8: `"日"` is three units and five bytes.
              accepted { wide with MaxDocumentBytes = 5 } "\"日\"" |> ignore

              Expect.equal
                  (breach { wide with MaxDocumentBytes = 4 } "\"日\"")
                  { Limit = JsonLimit.DocumentBytes
                    Declared = 4
                    Path = []
                    Position = 0 }
                  "bytes"

              Expect.equal
                  (breach { wide with MaxDocumentBytes = 0 } "{").Limit
                  JsonLimit.DocumentBytes
                  "bytes are checked before parsing: malformed text past the byte bound is the byte breach"
          }

          test "the first fault in document order wins, a breach and malformed text alike" {
              Expect.equal
                  (breach { wide with MaxArrayLength = 2 } "[1,2,3").Limit
                  JsonLimit.ArrayLength
                  "a breach before the malformed tail"

              match Json.read (under { wide with MaxArrayLength = 2 }) "[1,%,3,4]" with
              | Error(JsonRefusal.Malformed e) -> Expect.equal e.Kind UnexpectedChar "malformed text before the breach"
              | other -> failtestf "expected malformed, got %A" other
          }

          test
              "Decoder.parse maps a breach to LimitExceeded at its path, never echoing the input, and malformed text to InvalidJson" {
              match Decoder.parse (under { wide with MaxArrayLength = 2 }) "{\"a\":[1,2,3]}" with
              | Error e ->
                  Expect.equal e.Code DecodeCode.LimitExceeded "code"
                  Expect.equal e.Path [ PathSegment.Key "a" ] "path"
                  Expect.stringContains e.Message "arrayLength" "names the limit"
                  Expect.stringContains e.Message "2" "names the declared value"
                  Expect.isFalse (e.Message.Contains "[1,2,3]") "never echoes the input"
              | Ok v -> failtestf "accepted %A" v

              match Decoder.parse (under wide) "{" with
              | Error e -> Expect.equal e.Code DecodeCode.InvalidJson "malformed text is InvalidJson"
              | Ok v -> failtestf "accepted %A" v
          } ]

// ---- tokens read in place (Phase 616) ----

/// Every string of up to `len` characters over `alphabet`, the empty one excluded.
let private stringsOver (alphabet: string) (len: int) : string list =
    let rec go (k: int) : string list =
        if k = 0 then
            [ "" ]
        else
            [ for s in go (k - 1) do
                  yield s

                  if s.Length = k - 1 then
                      for c in alphabet do
                          yield s + string c ]
            |> List.distinct

    go len |> List.filter (fun s -> s <> "")

/// A parse outcome with its refusal position moved back by `by`: the outcome the same token gives
/// standing `by` characters later in a document.
let private outcomeAt (by: int) (r: Result<JVal, JsonRefusal>) : string =
    match r with
    | Ok v -> "ok " + Json.render v
    | Error(JsonRefusal.Malformed e) -> sprintf "malformed %A %d %s" e.Kind (e.Position - by) e.Message
    | Error other -> sprintf "%A" other

[<Tests>]
let inPlace =
    testList
        "Json.read reads a number or a literal where it stands (Phase 616)"
        [ test "a token answers the same alone and after any prefix" {
              // The .NET build reads a token as a range of its input, never as a copy, so the one
              // thing it could get wrong is the range: a token read at offset 0 and the same token
              // read after a prefix must answer the same value, refusal kind, sentence and position
              // (moved by the prefix). Every token of up to five characters over the number grammar's
              // alphabet and the literals' letters, each alone and inside an array after a member.
              let tokens =
                  stringsOver "-019.eE+" 5
                  @ [ "true"
                      "false"
                      "null"
                      "tru"
                      "fals"
                      "nul"
                      "nulx"
                      "truex"
                      "9007199254740993" ]
                  @ [ for t in numberTokens -> t ]

              for t in tokens do
                  let alone = Json.read ReadOptions.strict t |> outcomeAt 0

                  let inArray =
                      match Json.read ReadOptions.strict ("[12345," + t + "]") with
                      | Ok(JArr [ JInt 12345; v ]) -> "ok " + Json.render v
                      | Ok other -> "ok-other " + Json.render other
                      | r -> outcomeAt 7 r

                  // A token the array form reads past (its own `,` or `]` is not part of it) only
                  // differs where the alone form refused at its end: compare the readings that read.
                  if alone.StartsWith "ok" || inArray.StartsWith "ok" then
                      Expect.equal inArray alone (sprintf "token %s" t)
          }

          test "the member null look-ahead reads where it stands" {
              let tolerant = ReadOptions.tolerantOfNull

              Expect.equal
                  (Json.read tolerant "{\"a\":null,\"b\":1}")
                  (Ok(JObj [ "b", JInt 1 ]))
                  "a member null is erased"

              // A near miss is not erased: it is the literal's own refusal, at the literal (Phase 733).
              for input, why in
                  [ "{\"a\":nul}", "a near miss is not erased"
                    "{\"a\":nulL}", "the comparison is ordinal" ] do
                  match Json.read tolerant input with
                  | Error(JsonRefusal.Malformed e) ->
                      Expect.equal (e.Kind, e.Position, e.Message) (ExpectedToken, 5, "expected 'null'") why
                  | other -> failtestf "accepted or misread %A" other
          }

          test "only the literal null is NullNotRepresentable; other text beginning with n is the literal's own refusal" {
              // Phase 733: the four characters decide, as they do for `true` and `false`.
              let answer options input =
                  match Json.read options input with
                  | Error(JsonRefusal.Malformed e) -> sprintf "%A @%d %s" e.Kind e.Position e.Message
                  | other -> sprintf "%A" other

              let strictNull = "null is not representable in the Fuaran wire JVal model"

              let tolerantNull =
                  strictNull
                  + ", and this position has no absence to erase it to (only an object-member null is erased)"

              let malformed =
                  [ "not a document", 0
                    "nul", 0
                    "nulx", 0
                    "n", 0
                    "nul ", 0
                    "[nul]", 1
                    "{\"a\":nul}", 5 ]

              for options in [ ReadOptions.strict; ReadOptions.tolerantOfNull ] do
                  for input, at in malformed do
                      Expect.equal
                          (answer options input)
                          (sprintf "ExpectedToken @%d expected 'null'" at)
                          (sprintf "%s is malformed text under %A" input options.Null)

              // Text that starts with the four characters is the literal at that position.
              for input, at in [ "null", 0; "nullx", 0; "nullable", 0; "[null]", 1 ] do
                  Expect.equal
                      (answer ReadOptions.strict input)
                      (sprintf "NullNotRepresentable @%d %s" at strictNull)
                      (sprintf "%s, strict" input)

                  Expect.equal
                      (answer ReadOptions.tolerantOfNull input)
                      (sprintf "NullNotRepresentable @%d %s" at tolerantNull)
                      (sprintf "%s, tolerant" input)
          }

          test "a number past 2^53 is admitted only as its own float layout, in place" {
              for prefix in [ ""; "[0,"; "{\"k\":" ] do
                  let close =
                      match prefix with
                      | "" -> ""
                      | "[0," -> "]"
                      | _ -> "}"

                  Expect.isOk (Json.read ReadOptions.strict (prefix + "10000000000000000" + close)) "1e16's layout"

                  Expect.isError
                      (Json.read ReadOptions.strict (prefix + "10000000000000001" + close))
                      "not a float layout"

                  Expect.isOk (Json.read ReadOptions.strict (prefix + "-9007199254740992" + close)) "-2^53"

                  Expect.isError (Json.read ReadOptions.strict (prefix + "-9007199254740993" + close)) "-(2^53 + 1)"
          } ]

// Phase 663: the nesting cap holds on a small thread stack. A stack overflow ends the process on
// .NET, so a parse that recursed once per container died on a 256 KB thread short of the default
// cap (measured in `benchmarks/results/2026-11-19-ultra9-386h-phase-663.md`); before the change these
// tests ended the test process, and that was their red.

/// `f ()` on a thread with 256 KB of stack, its answer or its exception handed back.
let private onSmallStack (f: unit -> 'a) : 'a =
    let mutable answer = Unchecked.defaultof<'a>
    let mutable fault: exn = null

    let t =
        System.Threading.Thread(
            (fun () ->
                try
                    answer <- f ()
                with e ->
                    fault <- e),
            256 * 1024
        )

    t.Start()
    t.Join()

    if not (isNull fault) then
        raise (System.AggregateException(fault))

    answer

/// A document of `depth` nested arrays (`[[…]]`) or objects (`{"a":{"a":…{}}}`).
let private nested (objects: bool) (depth: int) : string =
    if objects then
        String.replicate (depth - 1) "{\"a\":" + "{}" + String.replicate (depth - 1) "}"
    else
        String.replicate depth "[" + String.replicate depth "]"

/// The nesting of a parsed `[[…]]` or `{"a":{"a":…}}`, counted without recursion.
let private nesting (v: JVal) : int =
    let mutable d = 0
    let mutable cur = ValueSome v

    while cur.IsSome do
        match cur.Value with
        | JArr [ x ]
        | JObj [ (_, x) ] ->
            d <- d + 1
            cur <- ValueSome x
        | JArr []
        | JObj [] ->
            d <- d + 1
            cur <- ValueNone
        | other -> failtestf "unexpected value %A" other

    d

[<Tests>]
let smallStack =
    testList
        "Json nesting on a small stack"
        [ test "on a 256 KB thread the default cap admits a document at it and refuses one past it by name" {
              let cap = Json.defaultMaxDepth

              for objects in [ false; true ] do
                  let shape = if objects then "objects" else "arrays"

                  let path =
                      List.replicate cap (if objects then PathSegment.Key "a" else PathSegment.Index 0)

                  // The bracket that passes the cap: each level is one character for arrays, five for objects.
                  let position = if objects then cap * 5 else cap

                  for policy in [ ReadOptions.strict; ReadOptions.tolerantOfNull ] do
                      let atCap, pastCap =
                          onSmallStack (fun () ->
                              Json.read policy (nested objects cap), Json.read policy (nested objects (cap + 1)))

                      match atCap with
                      | Ok v -> Expect.equal (nesting v) cap (shape + ": the document at the cap decodes")
                      | Error e -> failtestf "%s: the document at the cap was refused: %A" shape e

                      Expect.equal
                          pastCap
                          (Error(
                              JsonRefusal.LimitExceeded
                                  { Limit = JsonLimit.Depth
                                    Declared = cap
                                    Path = path
                                    Position = position }
                          ))
                          (shape
                           + ": the document past the cap is the Depth breach at the bracket that passed it")

                  // `parse`'s sentence, and the typed reader's JVal reading, on the same thread.
                  let parsed, viaReader =
                      onSmallStack (fun () ->
                          Json.parse (nested objects (cap + 1)),
                          Reader.read ReadOptions.strict Reader.value (nested objects (cap + 1)))

                  Expect.equal
                      parsed
                      (Error(sprintf "not valid JSON: max nesting depth %d exceeded at position %d" cap position))
                      (shape + ": parse names the cap")

                  Expect.equal
                      viaReader
                      (Decoder.parse ReadOptions.strict (nested objects (cap + 1)))
                      (shape + ": the reader's JVal reading is refused as the parse is")
          }

          test "on a 256 KB thread a document far past the cap is refused, and a lifted cap decodes far past it" {
              match onSmallStack (fun () -> Json.read ReadOptions.strict (nested false 100000)) with
              | Error(JsonRefusal.LimitExceeded b) ->
                  Expect.equal (b.Limit, b.Position) (JsonLimit.Depth, Json.defaultMaxDepth) "the cap's breach"
              | other -> failtestf "expected the Depth breach, got %A" other

              // The cap is the caller's to set: a depth no recursion reached on a default thread
              // decodes on this one when the cap admits it.
              let lifted =
                  { ReadOptions.strict with
                      Limits = JsonLimits.depthOnly 200000 }

              for objects in [ false; true ] do
                  match onSmallStack (fun () -> Json.read lifted (nested objects 100000)) with
                  | Ok v -> Expect.equal (nesting v) 100000 "100,000 levels decode"
                  | Error e -> failtestf "refused: %A" e
          }

          test "a refusal inside a deep document keeps its kind, sentence and position" {
              // Each fault sits inside 300 arrays, so every container step of the parse is on the path to
              // it; the expected answer is the one the same text gives at the root, moved by the prefix.
              let faults =
                  [ "{\"k\":1,}"
                    "{\"k\" 1}"
                    "{\"k\":1 \"j\":2}"
                    "{\"k\":1,\"k\":2}"
                    "{\"k\":{\"j\":null,\"j\":1}}"
                    "{\"k\":[1 2]}"
                    "{\"k\":[1,]}"
                    "{\"k\":[1,null]}"
                    "{\"k\":nul}"
                    "{\"k\":null}"
                    "{\"k\":nullish}"
                    "{\"k\":-}"
                    "{\"k\":\"\\q\"}"
                    "{\"k\":@}"
                    "{\"k\":[}"
                    "{1:2}"
                    "[1,2]"
                    "{\"k\":{},\"j\":[[],{}]}" ]

              let prefix = String.replicate 300 "["
              let suffix = String.replicate 300 "]"

              for fault in faults do
                  for policy in [ ReadOptions.strict; ReadOptions.tolerantOfNull ] do
                      let expected =
                          match Json.read policy fault with
                          | Error(JsonRefusal.Malformed e) ->
                              Error(
                                  JsonRefusal.Malformed
                                      { e with
                                          Position = e.Position + prefix.Length }
                              )
                          | Ok _ -> Ok()
                          | other -> failtestf "%s: unexpected root answer %A" fault other

                      let deep =
                          match onSmallStack (fun () -> Json.read policy (prefix + fault + suffix)) with
                          | Ok _ -> Ok()
                          | Error(JsonRefusal.Malformed e) -> Error(JsonRefusal.Malformed e)
                          | other -> failtestf "%s: unexpected deep answer %A" fault other

                      Expect.equal deep expected fault
          } ]

// Phase 779: the wire reading's totality. `JDoc.reading` was the library's one body-recursive reading
// (five frames a level through `Reader.items` / `Reader.members`), so a document within the default
// cap ended the process on a 256 KB thread, as `Json.read` did before Phase 663; a null input was a
// `NullReferenceException`; and the re-scan after a shape mismatch looked each admitted position up
// in an array of all of them.

/// The nesting of a read `[[…]]` or `{"a":{"a":…}}` document, counted without recursion.
let private docNesting (d: JDoc) : int =
    let mutable n = 0
    let mutable cur = ValueSome d

    while cur.IsSome do
        match cur.Value with
        | DArr [ x ]
        | DObj [ (_, x) ] ->
            n <- n + 1
            cur <- ValueSome x
        | DArr []
        | DObj [] ->
            n <- n + 1
            cur <- ValueNone
        | other -> failtestf "unexpected document %A" other

    n

/// The best of three timings of `f`, in milliseconds.
let private bestOf3 (f: unit -> unit) : float =
    [ for _ in 1..3 ->
          let clock = System.Diagnostics.Stopwatch.StartNew()
          f ()
          clock.Elapsed.TotalMilliseconds ]
    |> List.min

[<Tests>]
let totality =
    testList
        "Json reading totality (Phase 779)"
        [ test
              "on a 256 KB thread JDoc.read admits a document at the cap, refuses one past it, and a lifted cap reads far past it" {
              let cap = Json.defaultMaxDepth

              for objects in [ false; true ] do
                  let shape = if objects then "objects" else "arrays"

                  let path =
                      List.replicate cap (if objects then PathSegment.Key "a" else PathSegment.Index 0)

                  let atCap, pastCap =
                      onSmallStack (fun () ->
                          JDoc.read ReadOptions.strict.Limits (nested objects cap),
                          JDoc.read ReadOptions.strict.Limits (nested objects (cap + 1)))

                  match atCap with
                  | Ok d -> Expect.equal (docNesting d) cap (shape + ": the document at the cap reads")
                  | Error e -> failtestf "%s: the document at the cap was refused: %A" shape e

                  Expect.equal
                      pastCap
                      (Decoder.parse ReadOptions.strict (nested objects (cap + 1))
                       |> Result.map (fun _ -> DNull))
                      (shape + ": past the cap is the Depth breach the parse names, at its path")

                  match pastCap with
                  | Error e -> Expect.equal e.Path path (shape + ": at the container that passed the cap")
                  | Ok _ -> ()

                  match onSmallStack (fun () -> JDoc.read (JsonLimits.depthOnly 200000) (nested objects 100000)) with
                  | Ok d -> Expect.equal (docNesting d) 100000 (shape + ": 100,000 levels read")
                  | Error e -> failtestf "%s: refused under a lifted cap: %A" shape e
          }

          test "on a 256 KB thread JDoc.reading inside a host's reading counts the host's levels toward the cap" {
              let cap = Json.defaultMaxDepth

              let inside (input: string) =
                  onSmallStack (fun () ->
                      Reader.read
                          ReadOptions.strict
                          (fun r ->
                              let acc = ResizeArray<JDoc>()
                              Reader.items (fun r -> acc.Add(JDoc.reading r)) r
                              List.ofSeq acc)
                          input)

              match inside ("[" + nested false (cap - 1) + "]") with
              | Ok [ d ] -> Expect.equal (docNesting d) (cap - 1) "the cap's last level, under the host's array"
              | other -> failtestf "expected one document, got %A" (Result.map List.length other)

              Expect.equal
                  (inside ("[" + nested false cap + "]") |> Result.map (fun _ -> DNull))
                  (Decoder.parse ReadOptions.strict ("[" + nested false cap + "]")
                   |> Result.map (fun _ -> DNull))
                  "one level past it is the parse's Depth breach"
          }

          test "a null input is read as the empty text, by every entry point, and refused as it is" {
              let empty = Json.parse ""
              Expect.isError empty "the empty text is refused"
              Expect.equal (Json.parse null) empty "Json.parse"

              for policy in [ ReadOptions.strict; ReadOptions.tolerantOfNull ] do
                  Expect.equal (Json.read policy null) (Json.read policy "") "Json.read"
                  Expect.equal (Decoder.parse policy null) (Decoder.parse policy "") "Decoder.parse"

                  Expect.equal (Reader.read policy Reader.value null) (Reader.read policy Reader.value "") "Reader.read"

                  Expect.equal
                      (Reader.read policy Reader.strings null)
                      (Reader.read policy Reader.strings "")
                      "a typed reading"

              Expect.equal
                  (JDoc.read ReadOptions.strict.Limits null)
                  (JDoc.read ReadOptions.strict.Limits "")
                  "JDoc.read"

              let bounded =
                  { ReadOptions.strict with
                      Limits =
                          { ReadOptions.strict.Limits with
                              MaxDocumentBytes = 0 } }

              Expect.equal (Json.read bounded null) (Json.read bounded "") "under a document-bytes bound"
          }

          test "the re-scan after a shape mismatch is linear in the positions the reading admitted" {
              // A reading that takes every number as text and then meets a string: the mismatch's re-scan
              // admits each number the reading read. Eight times the numbers costs about eight times the
              // time; a look-up over all admitted positions per token made it sixty-four.
              let document (n: int) =
                  "[" + String.replicate n "1," + "\"x\"]"

              let readIt (input: string) () =
                  match
                      Reader.read
                          ReadOptions.strict
                          (fun r -> Reader.items (fun r -> Reader.numberText r |> ignore) r)
                          input
                  with
                  | Error e when e.Code = DecodeCode.WrongKind -> ()
                  | other -> failtestf "expected the mismatch at the string, got %A" other

              let small, large = document 10000, document 80000
              readIt small ()
              let tSmall = bestOf3 (readIt small)
              let tLarge = bestOf3 (readIt large)

              Expect.isLessThan
                  tLarge
                  (24.0 * tSmall + 50.0)
                  (sprintf "80,000 admitted tokens took %.1f ms; 10,000 took %.1f ms" tLarge tSmall)
          }

          test "an erased member null is not a member: MaxObjectMembers counts what the object holds (D159.2)" {
              // The tolerant read IS the strict read of the document with its member nulls deleted, under a
              // bound too; the erased members accumulate nothing, and the document-bytes bound bounds the work.
              let limits =
                  { ReadOptions.strict.Limits with
                      MaxObjectMembers = 1 }

              let tolerant =
                  { ReadOptions.tolerantOfNull with
                      Limits = limits }

              let strict =
                  { ReadOptions.strict with
                      Limits = limits }

              let nulls = String.concat "," [ for k in 1..1000 -> sprintf "\"n%d\":null" k ]
              let input = "{" + nulls + ",\"a\":1}"

              Expect.equal (Json.read tolerant input) (Json.read strict "{\"a\":1}") "the erased document's strict read"
              Expect.equal (Json.read tolerant input) (Ok(JObj [ "a", JInt 1 ])) "one member held"

              match Json.read tolerant ("{" + nulls + ",\"a\":1,\"b\":2}") with
              | Error(JsonRefusal.LimitExceeded b) ->
                  Expect.equal b.Limit JsonLimit.ObjectMembers "the second held member"
              | other -> failtestf "expected the members breach, got %A" other
          } ]

// ---------------------------------------------------------------------------
// Phase 793 (DECISIONS.md D335) — `SurrogatePolicy.ReplaceEscapes`: an ESCAPE of an unpaired surrogate
// read as U+FFFD, where the reader asks for it. Every case is read both ways, so the default's refusal
// is shown beside the reading that replaces it. An unpaired surrogate is BUILT from its number here: an
// F# literal that spells one compiles to U+FFFD.
// ---------------------------------------------------------------------------

/// A piece of a string body: its text in the document, and the units it holds, each with whether it was
/// escaped.
type private Piece =
    { Text: string
      Units: (char * bool) list }

let private pieces: Piece list =
    let raw (u: int) =
        { Text = string (char u)
          Units = [ char u, false ] }

    let escaped (u: int) =
        { Text = sprintf "\\u%04x" u
          Units = [ char u, true ] }

    [ raw 0xD83D
      escaped 0xD83D
      raw 0xDE00
      escaped 0xDE00
      raw (int 'a')
      escaped 0xFFFD
      { Text = "\\n"; Units = [ '\n', true ] } ]

/// Every sequence of at most `n` pieces.
let rec private sequences (n: int) : Piece list list =
    if n = 0 then
        [ [] ]
    else
        []
        :: [ for rest in sequences (n - 1) do
                 for p in pieces -> p :: rest ]

/// What the two policies read a body as, stated over its units: the reference the scanner is held to. A
/// high unit straight before a low one is a pair; any other surrogate is unpaired.
let private reference
    (units: (char * bool) list)
    : {| Strict: string option
         Replacing: string option |}
    =
    let rec go (units: (char * bool) list) (acc: char list) (unpaired: bool) (rawUnpaired: bool) =
        match units with
        | [] -> System.String(acc |> List.rev |> List.toArray), unpaired, rawUnpaired
        | (h, _) :: (l, _) :: rest when System.Char.IsHighSurrogate h && System.Char.IsLowSurrogate l ->
            go rest (l :: h :: acc) unpaired rawUnpaired
        | (c, escaped) :: rest when System.Char.IsSurrogate c ->
            go rest (char 0xFFFD :: acc) true (rawUnpaired || not escaped)
        | (c, _) :: rest -> go rest (c :: acc) unpaired rawUnpaired

    let text, unpaired, rawUnpaired = go units [] false false

    {| Strict = if unpaired then None else Some text
       Replacing = if rawUnpaired then None else Some text |}

let private quoted (body: string) : string = "\"" + body + "\""

/// A body's refusal under the strict reading, as every strict reader gives it.
let private strictReadings: (string * (string -> bool)) list =
    [ "Json.parse", (fun body -> (Json.parse (quoted body)).IsOk)
      "Json.read strict", (fun body -> (Json.read ReadOptions.strict (quoted body)).IsOk)
      "Json.read tolerantOfNull", (fun body -> (Json.read ReadOptions.tolerantOfNull (quoted body)).IsOk)
      "Decoder.parse strict", (fun body -> (Decoder.parse ReadOptions.strict (quoted body)).IsOk)
      "Reader.read strict", (fun body -> (Reader.read ReadOptions.strict Reader.strings ("[" + quoted body + "]")).IsOk)
      "JDoc.read", (fun body -> (JDoc.read wide (quoted body)).IsOk)
      "JsonSyntax.readString",
      (fun body -> (JsonSyntax.readString (quoted body) 0 System.Int32.MaxValue (System.Text.StringBuilder())).IsOk)
      "JsonSyntax.skipString", (fun body -> (JsonSyntax.skipString (quoted body) 0 System.Int32.MaxValue).IsOk)
      "OpStream.Jsonl.unquote", (fun body -> (Jsonl.unquote (quoted body)).IsOk)
      "OpStream.Jsonl.checkRaw", (fun body -> (Jsonl.checkRaw (quoted body)).IsOk)
      "OpStream.Jsonl.parseLine", (fun body -> (Jsonl.parseLine 1 ("{\"op\":{\"s\":" + quoted body + "}}")).IsOk) ]

[<Tests>]
let surrogates =
    let high = "\\uD83D"
    let low = "\\uDE00"
    let pair = System.String [| char 0xD83D; char 0xDE00 |]
    let fffd = string (char 0xFFFD)
    let replacing = ReadOptions.replacingSurrogates

    let bounded (max: int) =
        { replacing with
            Limits = { wide with MaxStringLength = max } }

    testList
        "Json reading an escape of an unpaired surrogate (Phase 793)"
        [ test
              "every strict reader refuses every body with an unpaired surrogate, and the opt-in reads the escaped ones" {
              let mutable replaced = 0
              let mutable refusedRaw = 0

              for body in sequences 4 do
                  let text = body |> List.map _.Text |> String.concat ""
                  let units = body |> List.collect _.Units
                  let expected = reference units

                  let label =
                      units
                      |> List.map (fun (c, escaped) -> (if escaped then "escaped " else "raw ") + (int c).ToString "X4")
                      |> String.concat ", "

                  for name, reads in strictReadings do
                      Expect.equal (reads text) expected.Strict.IsSome (name + " over " + label)

                  match Json.read ReadOptions.strict (quoted text), Json.read replacing (quoted text) with
                  | Ok a, b -> Expect.equal b (Ok a) "a body the strict reader reads is read the same"
                  | Error _, Ok(JStr s) ->
                      replaced <- replaced + 1
                      Expect.equal (Some s) expected.Replacing label
                      Expect.isNone (Hash.firstIllFormedUnit s) "what was read is well-formed UTF-16"
                  | Error a, Error b ->
                      refusedRaw <- refusedRaw + 1
                      Expect.isNone expected.Replacing (label + " was refused")

                      match a, b with
                      | JsonRefusal.Malformed a, JsonRefusal.Malformed b ->
                          Expect.equal (a.Kind, b.Kind) (BadEscape, BadEscape) "both as BadEscape"
                      | other -> failtestf "%s: %A" label other
                  | other -> failtestf "%s: %A" label other

                  Expect.equal
                      (Decoder.parse replacing (quoted text) |> Result.toOption)
                      (expected.Replacing |> Option.map JStr)
                      "the typed decode reads by the same option"

                  Expect.equal
                      (Reader.read replacing Reader.strings ("[" + quoted text + "]")
                       |> Result.toOption)
                      (expected.Replacing |> Option.map Array.singleton)
                      "and so does the reader"

              Expect.isGreaterThan replaced 500 "the replacement was reached"
              Expect.isGreaterThan refusedRaw 500 "and so was a raw unpaired surrogate"
          }

          test "the named cases: high then high, high then a character, low first, and a pair" {
              for body, value in
                  [ high, fffd
                    low, fffd
                    high + high, fffd + fffd
                    high + high + low, fffd + pair
                    high + "a", fffd + "a"
                    high + "\\n", fffd + "\n"
                    low + high, fffd + fffd
                    high + low, pair
                    "x" + high + low + low + "y", "x" + pair + fffd + "y" ] do
                  Expect.equal (Json.read replacing (quoted body)) (Ok(JStr value)) body
          }

          test "a raw unpaired surrogate is refused where the strict reader refuses it" {
              for body in
                  [ string (char 0xD83D)
                    string (char 0xDE00)
                    string (char 0xD83D) + high
                    "a" + string (char 0xD83D) + "b" ] do
                  Expect.equal
                      (Json.read replacing (quoted body))
                      (Json.read ReadOptions.strict (quoted body))
                      (sprintf "%A" body)

                  Expect.isError (Json.read replacing (quoted body)) (sprintf "%A" body)
          }

          test "a fault after a replaced escape is that fault, where it stands" {
              for body, kind, position in
                  [ high + "\\q", BadEscape, 9
                    high + "\\u12", TruncatedUnicodeEscape, 9
                    high + "\\uZZZZ", BadHexDigit, 9 ] do
                  match Json.read replacing (quoted body) with
                  | Error(JsonRefusal.Malformed e) -> Expect.equal (e.Kind, e.Position) (kind, position) body
                  | other -> failtestf "%s: %A" body other

              match Json.read replacing ("\"" + high) with
              | Error(JsonRefusal.Malformed e) -> Expect.equal e.Kind UnterminatedString "no closing quote"
              | other -> failtestf "%A" other
          }

          test "a member name is read the same way, and two names that become equal are a duplicate" {
              let members (a: string) (b: string) =
                  "{" + quoted a + ":1," + quoted b + ":2}"

              Expect.equal
                  (Json.read replacing (members high "b"))
                  (Ok(JObj [ fffd, JInt 1; "b", JInt 2 ]))
                  "the name is replaced"

              for a, b in [ high, low; high, "\\uFFFD"; fffd, high; "k" + low, "k" + high ] do
                  let input = members a b

                  match Json.read replacing input with
                  | Error(JsonRefusal.Malformed e) ->
                      Expect.equal
                          (e.Kind, e.Position)
                          (DuplicateMember, input.LastIndexOf(",\"") + 1)
                          "at the second name's opening quote"
                  | other -> failtestf "%s: expected the duplicate refusal, got %A" input other
          }

          test "a length bound counts a replacement as one code point" {
              for body, points in
                  [ high, 1
                    high + high, 2
                    low + "a", 2
                    high + low, 1
                    "a" + high + low + high, 3 ] do
                  Expect.isOk (Json.read (bounded points) (quoted body)) (body + " at the bound")

                  match Json.read (bounded (points - 1)) (quoted body) with
                  | Error(JsonRefusal.LimitExceeded b) -> Expect.equal b.Limit JsonLimit.StringLength body
                  | other -> failtestf "%s past the bound: %A" body other
          }

          test "a string holding an unpaired surrogate is still written by no guarded writer" {
              let lone = JStr(string (char 0xD83D))
              Expect.isError (Json.tryRender lone) "tryRender"

              for rendering in [ Rendering.V1; Rendering.V2; Rendering.CrossHost; Rendering.Declared ] do
                  Expect.isError (Canonical.tryWrite rendering lone) (sprintf "%A" rendering)

              match Json.read replacing (quoted high) with
              | Ok read ->
                  Expect.equal (Canonical.tryWrite Rendering.V2 read) (Ok(quoted fffd)) "a replaced read is written"
              | Error e -> failtestf "%A" e
          }

          test "a shape mismatch's re-scan reads by the same option" {
              // The reading asks for strings and meets a number: the document itself must not then be refused
              // for the escape the option admits.
              match Reader.read replacing Reader.strings ("[" + quoted high + ",1]") with
              | Error e -> Expect.equal (e.Code, e.Path) (DecodeCode.WrongKind, [ PathSegment.Index 1 ]) "the mismatch"
              | Ok v -> failtestf "read %A" v
          } ]
