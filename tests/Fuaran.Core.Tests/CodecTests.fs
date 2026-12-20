module Fuaran.Core.Tests.CodecTests

// Phase 379 — `Canonical` and `Codec<'T>`.
//
// `Canonical` is the canonical writer and reader over a NAMED encoding profile, and `Codec<'T>` is one
// declaration yielding an encoder, a collecting decoder (its first defect the strict reader's) and a
// schema. Held here: the committed bytes a declaration writes under each profile (the vectors), the
// positive control that re-rendering under the other profile moves a byte, the collecting order and
// the paths, the refusals a declaration makes when it is BUILT, the schema's agreement with the
// decoder (through an independent validator), and the stored-codec family a content-addressed
// consumer runs over its own corpus — green on a store that holds, red, naming the text, on one
// that does not.

open System
open System.Text.Json
open Expecto
open Fuaran.Core

type Level =
    | Low
    | High

type Shape =
    | Circle of radius: float
    | Rect of w: int * h: int

type Note =
    { Id: string
      Text: string
      Tags: string list
      Priority: int option
      Shape: Shape
      Level: Level }

/// A fixture declaration, built: these are well-formed, so a refusal is a defect of the suite.
let private declared (r: Result<Codec<'T>, CodecDeclarationFault list>) : Codec<'T> =
    match r with
    | Ok c -> c
    | Error faults -> failwithf "the fixture declaration was refused: %A" faults

let private level: Codec<Level> =
    Codec.enum [ "low", Low; "high", High ] |> declared

let private shape: Codec<Shape> =
    Codec.union
        "kind"
        [ Codec.case
              "circle"
              (fun s ->
                  match s with
                  | Circle r -> Some r
                  | _ -> None)
              Circle
              (Codec.record id |> Codec.field "radius" id Codec.float)
          Codec.case
              "rect"
              (fun s ->
                  match s with
                  | Rect(w, h) -> Some(w, h)
                  | _ -> None)
              Rect
              (Codec.record (fun w h -> w, h)
               |> Codec.field "w" fst Codec.int
               |> Codec.field "h" snd Codec.int) ]
    |> declared

let private note: Codec<Note> =
    Codec.record (fun i t tags p s l ->
        { Id = i
          Text = t
          Tags = tags
          Priority = p
          Shape = s
          Level = l })
    |> Codec.field "id" _.Id Codec.string
    |> Codec.field "text" _.Text Codec.string
    |> Codec.field "tags" _.Tags (Codec.list Codec.string)
    |> Codec.optField "priority" _.Priority Codec.int
    |> Codec.field "shape" _.Shape shape
    |> Codec.field "level" _.Level level
    |> Codec.build
    |> declared

let private multiLine =
    { Id = "n1"
      Text = "line one\nline two\ttab"
      Tags = [ "a"; "b" ]
      Priority = Some 2
      Shape = Circle 1.5
      Level = High }

let private plain =
    { Id = "n2"
      Text = "plain"
      Tags = []
      Priority = None
      Shape = Rect(3, 4)
      Level = Low }

/// The committed vectors: each value with the bytes each profile writes it as. Written by hand from
/// the declaration (member order is declaration order; `priority` is absent when `None`), not
/// captured from the code under test.
let private vectors: (string * Note * string * string) list =
    [ "a multi-line note",
      multiLine,
      """{"id":"n1","text":"line one\nline two\ttab","tags":["a","b"],"priority":2,"shape":{"kind":"circle","radius":1.5},"level":"high"}""",
      """{"id":"n1","text":"line one\u000aline two\u0009tab","tags":["a","b"],"priority":2,"shape":{"kind":"circle","radius":1.5},"level":"high"}"""
      "a plain note",
      plain,
      """{"id":"n2","text":"plain","tags":[],"shape":{"kind":"rect","w":3,"h":4},"level":"low"}""",
      """{"id":"n2","text":"plain","tags":[],"shape":{"kind":"rect","w":3,"h":4},"level":"low"}""" ]

let private errorsOf (r: Result<'T, DecodeError list>) : DecodeError list =
    match r with
    | Ok v -> failtestf "expected defects, read %A" v
    | Error es -> es

let private schemaAccepts (c: Codec<'T>) (wire: string) : bool =
    let schema =
        global.Json.Schema.JsonSchema.FromText(
            Json.render c.Schema,
            global.Json.Schema.BuildOptions(SchemaRegistry = global.Json.Schema.SchemaRegistry())
        )

    use doc = JsonDocument.Parse wire

    let options =
        global.Json.Schema.EvaluationOptions(OutputFormat = global.Json.Schema.OutputFormat.Flag)

    (schema.Evaluate(doc.RootElement, options)).IsValid

let private parsed (text: string) : JVal =
    match Json.parse text with
    | Ok j -> j
    | Error e -> failtestf "not JSON: %s" e

let private passed (laws: LawResult list) : bool = laws |> List.forall _.Passed

let private failing (laws: LawResult list) : string list =
    laws |> List.filter (fun l -> not l.Passed) |> List.map _.Law

[<Tests>]
let tests =
    testList
        "Phase 379 — Canonical and Codec<'T>"
        [ testList
              "Canonical"
              [ testCase "write is renderWith under every profile, and tryWrite agrees over a guarded value"
                <| fun () ->
                    let v = JObj [ "t", JStr "a\nb"; "n", JArr [ JInt 1; JFloat 0.5 ] ]

                    for p in EncodingProfile.all do
                        Expect.equal
                            (Canonical.write (Rendering.ofProfile p) v)
                            (Json.renderWith p v)
                            (EncodingProfile.name p)

                        Expect.equal
                            (Canonical.tryWrite (Rendering.ofProfile p) v)
                            (Ok(Json.renderWith p v))
                            (EncodingProfile.name p)

                testCase "tryWrite refuses a non-finite float and an ill-formed string, naming the path"
                <| fun () ->
                    for p in EncodingProfile.all do
                        match Canonical.tryWrite (Rendering.ofProfile p) (JObj [ "x", JArr [ JFloat nan ] ]) with
                        | Error e -> Expect.stringContains e "$[\"x\"][0]" "the path"
                        | Ok t -> failtestf "a NaN rendered as %s" t

                        match Canonical.tryWrite (Rendering.ofProfile p) (JArr [ JStr(string (char 0xD800)) ]) with
                        | Error e -> Expect.stringContains e "ill-formed" "the class"
                        | Ok t -> failtestf "a lone surrogate rendered as %s" t

                // Phase 495 — the third class. `tryWrite` refused two of the three the other guarded
                // renderers refuse, so `ContentAddress.ofValue` minted a digest of text `parse` refuses
                // and `isCanonical` answered false for `tryWrite`'s own output.
                testCase "a repeated member is refused by all three guarded renderers and by ofValue, at its path"
                <| fun () ->
                    let repeated = JObj [ "a", JInt 1; "a", JInt 2 ]
                    let nested = JArr [ JObj [ "k", JObj [ "a", JInt 1; "a", JInt 2 ] ] ]

                    let refused (what: string) (r: Result<'T, string>) (path: string) =
                        match r with
                        | Error e ->
                            Expect.stringContains e "repeated" (what + ": the class")
                            Expect.stringContains e "\"a\"" (what + ": the member, by name")
                            Expect.stringContains e path (what + ": the path")
                        | Ok t -> failtestf "%s accepted a repeated member: %A" what t

                    for v, path in [ repeated, "$"; nested, "$[0][\"k\"]" ] do
                        refused "Json.tryRender" (Json.tryRender v) path
                        refused "Canonical.tryWrite Rendering.CrossHost" (Canonical.tryWrite Rendering.CrossHost v) path

                        for p in EncodingProfile.all do
                            let name = EncodingProfile.name p
                            refused ("Canonical.tryWrite " + name) (Canonical.tryWrite (Rendering.ofProfile p) v) path
                            refused ("ContentAddress.ofValue " + name) (ContentAddress.ofValue p v) path
                            // the unguarded writer still renders it, and that text is not canonical
                            Expect.isError
                                (Json.parse (Canonical.write (Rendering.ofProfile p) v))
                                (name + ": parse refuses the text")

                            Expect.isFalse
                                (Canonical.isCanonical
                                    (Rendering.ofProfile p)
                                    (Canonical.write (Rendering.ofProfile p) v))
                                (name + ": not canonical")

                    // the positive control: the same value with distinct names is written, digested and
                    // read back as canonical under every profile
                    let distinct = JObj [ "a", JInt 1; "b", JInt 2 ]

                    for p in EncodingProfile.all do
                        match
                            Canonical.tryWrite (Rendering.ofProfile p) distinct, ContentAddress.ofValue p distinct
                        with
                        | Ok t, Ok _ ->
                            Expect.isTrue (Canonical.isCanonical (Rendering.ofProfile p) t) (EncodingProfile.name p)
                        | w, d -> failtestf "a distinct-named object was refused: %A / %A" w d

                testCase "read accepts both escaping spellings as one value"
                <| fun () ->
                    Expect.equal (Canonical.read "\"a\\nb\"") (Canonical.read "\"a\\u000ab\"") "one value"
                    Expect.equal (Canonical.read "\"a\\nb\"") (Ok(JStr "a\nb")) "the value"

                testCase "isCanonical holds exactly for the profile's own bytes"
                <| fun () ->
                    let v1 = "{\"t\":\"a\\nb\"}"
                    let v2 = "{\"t\":\"a\\u000ab\"}"
                    Expect.isTrue (Canonical.isCanonical Rendering.V1 v1) "V1 text under V1"
                    Expect.isTrue (Canonical.isCanonical Rendering.V2 v2) "V2 text under V2"
                    Expect.isFalse (Canonical.isCanonical Rendering.V2 v1) "V1 text under V2"
                    Expect.isFalse (Canonical.isCanonical Rendering.V1 v2) "V2 text under V1"

                    for p in EncodingProfile.all do
                        Expect.isFalse (Canonical.isCanonical (Rendering.ofProfile p) "{ \"a\":1}") "whitespace"
                        Expect.isFalse (Canonical.isCanonical (Rendering.ofProfile p) "-0") "negative zero reads as 0"
                        Expect.isFalse (Canonical.isCanonical (Rendering.ofProfile p) "{\"a\":1") "not JSON"

                        Expect.isTrue
                            (Canonical.isCanonical (Rendering.ofProfile p) "{\"b\":1,\"a\":2}")
                            "built order is kept, never sorted" ]

          testList
              "Codec — the committed vectors"
              [ for name, value, v1, v2 in vectors do
                    testCase name
                    <| fun () ->
                        Expect.equal (Codec.write EncodingProfile.V1 note value) (Ok v1) "V1 bytes"
                        Expect.equal (Codec.write EncodingProfile.V2 note value) (Ok v2) "V2 bytes"

                        for p, text in [ EncodingProfile.V1, v1; EncodingProfile.V2, v2 ] do
                            Expect.equal (Codec.read note text) (Ok value) "reads back"

                            Expect.isTrue
                                (Canonical.isCanonical (Rendering.ofProfile p) text)
                                "the committed text is canonical"

                            Expect.equal (Codec.decoder note (parsed text)) (Ok value) "strict"

                        // both columns read as one value whichever spelling they carry
                        Expect.equal (Codec.read note v1) (Codec.read note v2) "one value"

                testCase
                    "positive control: re-rendering under the other profile moves a byte exactly where a control character is"
                <| fun () ->
                    let moved =
                        vectors
                        |> List.filter (fun (_, value, _, _) ->
                            Codec.write EncodingProfile.V1 note value
                            <> Codec.write EncodingProfile.V2 note value)
                        |> List.map (fun (name, _, _, _) -> name)

                    Expect.equal moved [ "a multi-line note" ] "only the note carrying LF and TAB moves" ]
          testList
              "Codec — defects"
              [ testCase "ReadAll answers every defect, undeclared members first, then declaration order, depth-first"
                <| fun () ->
                    let doc =
                        parsed """{"zzz":1,"text":5,"tags":["a",7],"shape":{"kind":"hex"},"level":"mid"}"""

                    let errors = note.ReadAll doc |> errorsOf |> List.map (fun e -> e.Code, e.Path)

                    Expect.equal
                        errors
                        [ DecodeCode.UndeclaredMember, [ PathSegment.Key "zzz" ]
                          DecodeCode.MissingField, [ PathSegment.Key "id" ]
                          DecodeCode.WrongKind, [ PathSegment.Key "text" ]
                          DecodeCode.WrongKind, [ PathSegment.Key "tags"; PathSegment.Index 1 ]
                          DecodeCode.UnknownTag, [ PathSegment.Key "shape"; PathSegment.Key "kind" ]
                          DecodeCode.UnknownTag, [ PathSegment.Key "level" ] ]
                        "every defect, in order"

                    // the strict reader reports the first
                    Expect.equal
                        (Codec.decoder note doc)
                        (Error(List.head (errorsOf (note.ReadAll doc))))
                        "first defect"

                testCase "the strict reader's refusal of a leaf is the Decoder layer's, sentence and all"
                <| fun () ->
                    Expect.equal (Codec.decoder Codec.string (JInt 1)) (Decoder.str (JInt 1)) "string"
                    Expect.equal (Codec.decoder Codec.int (JStr "1")) (Decoder.int (JStr "1")) "int"

                    Expect.equal
                        (Codec.decoder level (JStr "mid"))
                        (Decoder.oneOf [ "low", Low; "high", High ] (JStr "mid"))
                        "enum"

                testCase "a union refuses an absent discriminator, a non-object and a member its case does not declare"
                <| fun () ->
                    let codes (text: string) =
                        shape.ReadAll(parsed text) |> errorsOf |> List.map (fun e -> e.Code, e.Path)

                    Expect.equal
                        (codes """{"radius":1}""")
                        [ DecodeCode.MissingField, [ PathSegment.Key "kind" ] ]
                        "no tag"

                    Expect.equal (codes "[1]") [ DecodeCode.WrongKind, [] ] "not an object"

                    Expect.equal
                        (codes """{"kind":"circle","radius":1,"w":2}""")
                        [ DecodeCode.UndeclaredMember, [ PathSegment.Key "w" ] ]
                        "another case's member"

                    Expect.equal
                        (shape.ReadAll(parsed """{"kind":"circle","radius":1}"""))
                        (Ok(Circle 1.0))
                        "a clean case"

                testCase "a refinement refuses as OutOfRange, and the refinement's value round-trips"
                <| fun () ->
                    let positive =
                        Codec.refine
                            "a positive int"
                            (fun i -> if i > 0 then Ok i else Error "not positive")
                            id
                            Codec.int

                    Expect.equal
                        (positive.ReadAll(JInt 0) |> errorsOf |> List.map (fun e -> e.Code, e.Expected))
                        [ DecodeCode.OutOfRange, "a positive int" ]
                        "refused"

                    Expect.equal (positive.Write 3 |> Result.map positive.ReadAll) (Ok(Ok 3)) "admitted"

                testCase "Codec.map carries an isomorphism: the bytes, the refusals and the schema are the base codec's"
                <| fun () ->
                    let tagged =
                        Codec.map (fun (s: string) -> "#" + s) (fun (s: string) -> s.Substring 1) Codec.string

                    Expect.equal (tagged.Write "#x") (Ok(JStr "x")) "written as the base"
                    Expect.equal (tagged.ReadAll(JStr "x")) (Ok "#x") "read through there"

                    Expect.equal
                        (Codec.decoder tagged (JInt 1))
                        (Decoder.str (JInt 1) |> Result.map id)
                        "the base refusal"

                    Expect.equal tagged.Schema Codec.string.Schema "the base schema"

                testCase "a parse refusal is the one defect, at the root"
                <| fun () ->
                    let errors = Codec.read note "{" |> errorsOf

                    Expect.equal
                        (errors |> List.map (fun e -> e.Code, e.Path))
                        [ DecodeCode.InvalidJson, [] ]
                        "one defect" ]

          testList
              "Codec — declarations refused when built, values refused when written (Phase 384)"
              [ testCase "a member declared twice is a typed refusal, one per repeated name"
                <| fun () ->
                    let built =
                        Codec.record (fun (a: int) (b: int) (c: int) -> a + b + c)
                        |> Codec.field "a" id Codec.int
                        |> Codec.field "a" id Codec.int
                        |> Codec.field "a" id Codec.int
                        |> Codec.build

                    match built with
                    | Error faults ->
                        Expect.equal faults [ CodecDeclarationFault.RepeatedMember("a", None) ] "named once"
                    | Ok _ -> failtest "a repeated member was built"

                testCase "an enum spelling twice, a union tag twice, a case member twice, a discriminator as a member"
                <| fun () ->
                    Expect.equal
                        (Codec.enum [ "a", 1; "a", 2; "b", 3; "b", 4 ] |> Result.map ignore)
                        (Error
                            [ CodecDeclarationFault.RepeatedSpelling "a"
                              CodecDeclarationFault.RepeatedSpelling "b" ])
                        "enum: every repeated spelling"

                    let circle =
                        Codec.case "c" (fun (x: float) -> Some x) id (Codec.record id |> Codec.field "r" id Codec.float)

                    Expect.equal
                        (Codec.union "kind" [ circle; circle ] |> Result.map ignore)
                        (Error [ CodecDeclarationFault.RepeatedTag "c" ])
                        "tag"

                    let clash =
                        Codec.case
                            "c"
                            (fun (x: float) -> Some x)
                            id
                            (Codec.record id |> Codec.field "kind" id Codec.float)

                    Expect.equal
                        (Codec.union "kind" [ clash ] |> Result.map ignore)
                        (Error [ CodecDeclarationFault.DiscriminatorAsMember("c", "kind") ])
                        "discriminator"

                    // `case` is total; the member it repeats is the closing `union`'s refusal,
                    // reported beside every other fault, in declaration order.
                    let twice =
                        Codec.case
                            "d"
                            (fun (x: float) -> Some(x, x))
                            fst
                            (Codec.record (fun a b -> a, b)
                             |> Codec.field "r" fst Codec.float
                             |> Codec.field "r" snd Codec.float)

                    Expect.equal
                        (Codec.union "kind" [ twice; clash; clash ] |> Result.map ignore)
                        (Error
                            [ CodecDeclarationFault.RepeatedMember("r", Some "d")
                              CodecDeclarationFault.RepeatedTag "c"
                              CodecDeclarationFault.DiscriminatorAsMember("c", "kind")
                              CodecDeclarationFault.DiscriminatorAsMember("c", "kind") ])
                        "every fault"

                testCase
                    "a value outside the declaration is refused by Write, at its path — the one writer, which never raises"
                <| fun () ->
                    let partial = Codec.enum [ "a", 1 ] |> declared
                    Expect.equal (partial.Write 1) (Ok(JStr "a")) "a declared value writes"
                    Expect.equal (partial.Write 2) (Error(CodecDeclarationFault.Unrecognised [])) "enum"

                    let onlyCircles =
                        Codec.union
                            "kind"
                            [ Codec.case
                                  "circle"
                                  (fun s ->
                                      match s with
                                      | Circle r -> Some r
                                      | _ -> None)
                                  Circle
                                  (Codec.record id |> Codec.field "radius" id Codec.float) ]
                        |> declared

                    let holder =
                        Codec.record id
                        |> Codec.field "shapes" id (Codec.list onlyCircles)
                        |> Codec.build
                        |> declared

                    Expect.equal
                        (holder.Write [ Circle 1.0; Rect(1, 2) ])
                        (Error(CodecDeclarationFault.Unrecognised [ PathSegment.Key "shapes"; PathSegment.Index 1 ]))
                        "a union nested in a record's list, named at the value"

                    Expect.equal
                        (CodecDeclarationFault.describe (
                            CodecDeclarationFault.Unrecognised [ PathSegment.Key "shapes"; PathSegment.Index 1 ]
                        ))
                        "no case of the declaration recognises the value at $[\"shapes\"][1]"
                        "the sentence names the path"

                    // `Codec.write`, the text form, answers the same refusal rather than raising.
                    Expect.equal
                        (Codec.write EncodingProfile.V2 partial 2)
                        (Error(CodecDeclarationFault.Unrecognised []))
                        "Codec.write refuses where Write does"

                    // The corpus bridge's encoder is total over text: a refused value is encoded as
                    // the refusal's sentence, which no decode admits, so the round-trip law goes red.
                    match Corpus.roundTrip (Codec.corpus EncodingProfile.V2 partial) 2 with
                    | Error m -> Expect.stringContains m "refused to write" "the law names the refusal"
                    | Ok() -> failtest "a value the codec refuses round-tripped"

                    // `CodecDeclarationFault.under` prefixes a write refusal's path, and leaves a
                    // build-time fault, which has no path, as it is.
                    Expect.equal
                        (CodecDeclarationFault.under
                            (PathSegment.Key "k")
                            (CodecDeclarationFault.Unrecognised [ PathSegment.Index 0 ]))
                        (CodecDeclarationFault.Unrecognised [ PathSegment.Key "k"; PathSegment.Index 0 ])
                        "a path gains its step at the head"

                    Expect.equal
                        (CodecDeclarationFault.under (PathSegment.Key "k") (CodecDeclarationFault.RepeatedTag "t"))
                        (CodecDeclarationFault.RepeatedTag "t")
                        "a build-time fault is unchanged"

                    Expect.equal
                        (note.Write plain |> Result.map (Canonical.write Rendering.V2))
                        (Codec.write EncodingProfile.V2 note plain)
                        "over a covered value, Codec.write is Canonical.write of Write" ]

          testList
              "Codec — the schema agrees with the decoder (an independent validator)"
              [ testCase "every committed vector satisfies the schema"
                <| fun () ->
                    for name, _, v1, v2 in vectors do
                        Expect.isTrue (schemaAccepts note v1) (name + " V1")
                        Expect.isTrue (schemaAccepts note v2) (name + " V2")

                testCase "what the decoder refuses, the schema refuses"
                <| fun () ->
                    for text in
                        [ """{"id":"n2","text":"plain","tags":[],"shape":{"kind":"rect","w":3,"h":4},"level":"low","zzz":1}"""
                          """{"text":"plain","tags":[],"shape":{"kind":"rect","w":3,"h":4},"level":"low"}"""
                          """{"id":"n2","text":"plain","tags":[],"shape":{"kind":"hex","w":3,"h":4},"level":"low"}"""
                          """{"id":"n2","text":"plain","tags":[1],"shape":{"kind":"rect","w":3,"h":4},"level":"low"}"""
                          """{"id":"n2","text":"plain","tags":[],"shape":{"kind":"rect","w":3,"h":4},"level":"mid"}""" ] do
                        Expect.isError (Codec.read note text) ("decoder refuses " + text)
                        Expect.isFalse (schemaAccepts note text) ("schema refuses " + text) ]

          testList
              "Codec — the corpus bridge and the stored-codec family"
              [ testCase "a declaration runs the corpus round-trip law under each profile"
                <| fun () ->
                    for p in EncodingProfile.all do
                        for _, value, _, _ in vectors do
                            Expect.equal (Corpus.roundTrip (Codec.corpus p note) value) (Ok()) (EncodingProfile.name p)

                testCase "a store written under its declared profile is green, under either profile"
                <| fun () ->
                    let v1s = vectors |> List.map (fun (_, _, v1, _) -> v1)
                    let v2s = vectors |> List.map (fun (_, _, _, v2) -> v2)
                    Expect.isTrue (passed (EncodingProfileVectors.storedCodecLawsAt "v1" note v1s)) "v1"
                    Expect.isTrue (passed (EncodingProfileVectors.storedCodecLawsAt "v2" note v2s)) "v2"
                    // Phase 390 — an empty store certifies nothing, so it is red by name, never green over nothing.
                    Expect.equal
                        (EncodingProfileVectors.storedCodecLawsAt "v2" note [] |> failing)
                        [ "stored codec: the store holds at least one text" ]
                        "an empty store"

                    Expect.isTrue
                        (passed (
                            EncodingProfileVectors.storedCodecLawsAt "v2" Codec.json [ "{\"a\":[1,\"x\\u000a\"]}" ]
                        ))
                        "the identity codec over canonical text"

                testCase "a store read under the wrong profile reds exactly the recompute law, naming the text"
                <| fun () ->
                    let v1s = vectors |> List.map (fun (_, _, v1, _) -> v1)
                    let laws = EncodingProfileVectors.storedCodecLawsAt "v2" note v1s

                    Expect.equal
                        (failing laws)
                        [ "stored codec: every stored text is the codec's canonical text of its value under the declared profile, byte for byte" ]
                        "only the recompute law"

                    let detail = laws |> List.pick _.Counterexample
                    Expect.stringContains detail "stored text 0" "names the text"

                testCase "an unknown declaration, a defect and a non-canonical spelling each red their law"
                <| fun () ->
                    Expect.equal
                        (EncodingProfileVectors.storedCodecLawsAt "v3" note [ "{}" ]
                         |> failing
                         |> List.length)
                        4
                        "an unknown profile evaluates nothing"

                    Expect.equal
                        (EncodingProfileVectors.storedCodecLawsAt "v2" note [ "{\"id\":1}" ]
                         |> failing
                         |> List.head)
                        "stored codec: every stored text reads through the codec with no defect"
                        "a defect"

                    let spaced =
                        """{"id":"n2", "text":"plain","tags":[],"shape":{"kind":"rect","w":3,"h":4},"level":"low"}"""

                    Expect.equal
                        (EncodingProfileVectors.storedCodecLawsAt "v2" note [ spaced ] |> failing)
                        [ "stored codec: every stored text is the codec's canonical text of its value under the declared profile, byte for byte" ]
                        "whitespace" ] ]

// Phase 382 — `Digest` on the spine, on route B (`DECISIONS.md` D122 as amended): the type in
// `Fuaran.Core.Tree`, the profile-pinned constructor in `Fuaran.Core.ContentAddress`. Held here: the
// committed vectors under BOTH profiles with the positive control that a control character moves a
// byte between them, the refusals, and the stored digests the repository already holds — the apply
// corpus' result hashes, the wire baselines' document hashes, the Phase 104 known answers and the
// Phase 314 digest maps — each reproduced byte-identically through `Digest`.

/// Every `sha256:<hex>` token in a text, in order.
let private sha256Tokens (text: string) : string list =
    Text.RegularExpressions.Regex.Matches(text, "sha256:[0-9a-fA-F]+")
    |> Seq.map _.Value
    |> List.ofSeq

let private memberOf (key: string) (v: JVal) : JVal =
    match v with
    | JObj ms ->
        match ms |> List.tryFind (fun (k, _) -> k = key) with
        | Some(_, x) -> x
        | None -> failtestf "no member %s" key
    | _ -> failtestf "not an object at %s" key

let private str (v: JVal) : string =
    match v with
    | JStr s -> s
    | other -> failtestf "not a string: %A" other

let private digestOk (r: Result<Digest, 'e>) : Digest =
    match r with
    | Ok d -> d
    | Error e -> failtestf "expected a digest, got %A" e

/// The value the committed vectors pin: a member carrying a line feed, which `V1` writes as the short
/// escape and `V2` as the `\u` form, so the two profiles' texts — and digests — differ.
let private pinned: JVal =
    JObj [ "id", JStr "n1"; "text", JStr "line one\nline two"; "n", JInt 3 ]

/// The Phase 314 digests of a reference tree whose shell encoder is `Canonical.write (Rendering.ofProfile profile)`.
let private profiledDigests (profile: EncodingProfile) =
    let encode (n: Reference.RNode) =
        Canonical.write (Rendering.ofProfile profile) (JObj [ "kind", JStr n.Kind; "value", JStr n.Value ])

    let tree =
        Reference.RNode.node
            "root"
            "doc"
            [ Reference.RNode.node "s1" "section" [ Reference.RNode.leaf "p1" "para" "a\tb" ]
              Reference.RNode.leaf "p2" "para" "c\nd" ]

    encode, Tree.preorder Reference.nodew tree, Tree.digests Reference.nodew Reference.idw encode tree

[<Tests>]
let digestOnTheSpine =
    testList
        "Phase 382 — Digest and ContentAddress"
        [ testCase "ofValue is SHA-256 over Canonical.write under the named profile, pinned for both profiles"
          <| fun () ->
              let v1 = digestOk (ContentAddress.ofValue EncodingProfile.V1 pinned)
              let v2 = digestOk (ContentAddress.ofValue EncodingProfile.V2 pinned)

              for p, d in [ EncodingProfile.V1, v1; EncodingProfile.V2, v2 ] do
                  Expect.equal
                      d.Hex
                      (Hash.sha256Hex (Canonical.write (Rendering.ofProfile p) pinned))
                      (EncodingProfile.name p)

              Expect.equal
                  (Digest.print v1)
                  "sha256:ef70e8e111aac8f29b329ae6c439e6d15589f1977ba7737b858c6dbcb8834e6c"
                  "v1, committed"

              Expect.equal
                  (Digest.print v2)
                  "sha256:a4442654373f147e49d546dc7e81aa2c2efe6b344d3f8c535a2b0b32ab604f39"
                  "v2, committed"
              // the positive control: the other profile moves a byte, so it moves the digest
              Expect.notEqual v1 v2 "a control character renders differently under V1 and V2"

          testCase "ofCanonicalText admits exactly the canonical text, and agrees with ofValue"
          <| fun () ->
              for p in EncodingProfile.all do
                  Expect.equal
                      (ContentAddress.ofCanonicalText p (Canonical.write (Rendering.ofProfile p) pinned))
                      (ContentAddress.ofValue p pinned)
                      (EncodingProfile.name p)

              let v1Text = Canonical.write Rendering.V1 pinned
              Expect.isError (ContentAddress.ofCanonicalText EncodingProfile.V2 v1Text) "V1's short escape is not V2's"
              Expect.isError (ContentAddress.ofCanonicalText EncodingProfile.V2 "{\"id\": 1}") "whitespace"
              Expect.isError (ContentAddress.ofCanonicalText EncodingProfile.V2 "{") "not JSON"
              Expect.isError (ContentAddress.ofCanonicalText EncodingProfile.V2 null) "null"

          testCase "ofValue refuses where Canonical.tryWrite refuses"
          <| fun () ->
              Expect.isError (ContentAddress.ofValue EncodingProfile.V2 (JFloat nan)) "a non-finite float"

              Expect.isError
                  (ContentAddress.ofValue EncodingProfile.V2 (JStr(String([| char 0xDC00 |]))))
                  "an ill-formed string"

          testCase "the apply corpus' stored result hashes reproduce through Digest under both profiles"
          <| fun () ->
              let corpus =
                  IO.File.ReadAllText(Snapshots.repoFile "conformance/apply/skeleton-apply.json")
                  |> Canonical.read
                  |> Result.defaultWith (fun e -> failtestf "the corpus did not read: %A" e)

              let hashed =
                  match memberOf "vectors" corpus with
                  | JArr vs ->
                      vs
                      |> List.choose (fun v ->
                          match memberOf "expected" v with
                          | JObj ms as e when ms |> List.exists (fun (k, _) -> k = "hash") ->
                              Some(str (memberOf "tree" e), str (memberOf "hash" e))
                          | _ -> None)
                  | _ -> failtest "vectors is not an array"

              Expect.equal (List.length hashed) 10 "the corpus holds ten stored result hashes"

              for tree, stored in hashed do
                  Expect.equal (Digest.print (digestOk (Digest.tryParse stored))) stored "read and written back"

                  for p in EncodingProfile.all do
                      Expect.equal
                          (Digest.print (digestOk (ContentAddress.ofCanonicalText p tree)))
                          stored
                          (sprintf
                              "%s: the stored hash is the content address of the stored tree"
                              (EncodingProfile.name p))

          testCase "every stored sha256 token in the wire baselines reads and writes back byte for byte"
          <| fun () ->
              let dir =
                  IO.Path.GetDirectoryName(Snapshots.repoFile "api/wire/Fuaran.Core.Wire.txt")

              let tokens =
                  IO.Directory.GetFiles(dir, "*.txt")
                  |> Array.sort
                  |> Seq.collect (IO.File.ReadAllText >> sha256Tokens)
                  |> List.ofSeq

              Expect.isGreaterThan (List.length tokens) 50 "the baselines hold their document hashes"

              for t in tokens do
                  Expect.equal (Digest.print (digestOk (Digest.tryParse t))) t t

          testCase "the Phase 104 known answers read as bare hex and write back byte for byte"
          <| fun () ->
              for input, stored in
                  [ "", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                    "abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" ] do
                  let d = digestOk (Digest.tryOfHex DigestAlgorithm.Sha256 (Hash.sha256Hex input))
                  Expect.equal d.Hex stored input
                  Expect.equal (Digest.print d) ("sha256:" + stored) input

          testCase "the Phase 314 digest maps are tryOfFields of their own fields, under both profiles, pinned"
          <| fun () ->
              let roots =
                  [ for p in EncodingProfile.all do
                        let encode, nodes, d = profiledDigests p

                        for n in nodes do
                            let key = n.Id
                            let own = [ key; n.Kind; encode { n with Children = [] } ]

                            let frame = own @ (string (List.length n.Children) :: (n.Children |> List.map _.Id))

                            let subtree =
                                (Map.find key d.Own).Hex
                                :: (n.Children |> List.map (fun c -> (Map.find c.Id d.Subtree).Hex))

                            for name, fields, map in
                                [ "own", own, d.Own; "frame", frame, d.Frame; "subtree", subtree, d.Subtree ] do
                                let stored = Map.find key map
                                let typed = digestOk (Digest.tryOfFields fields)
                                let msg = sprintf "%s %s %s" (EncodingProfile.name p) name key
                                Expect.equal typed stored msg
                                Expect.equal (digestOk (Digest.tryOfHex DigestAlgorithm.Sha256 stored.Hex)) typed msg

                        yield EncodingProfile.name p, (Map.find "root" d.Subtree).Hex ]

              Expect.equal
                  roots
                  [ "v1", "90079951485355e67c4ac939ba836a7b020395dca933644f192503444c899596"
                    "v2", "3f07c27d58f766d15a1b8e5995230519d65300b44ccda4f3de9a8af7dc2b7599" ]
                  "the root Merkle digests, committed"

              Expect.notEqual (snd roots[0]) (snd roots[1]) "the positive control: the profile moves the tree's digest"

          testCase "streaming ColumnCodec.encode output satisfies Canonical.isCanonical Rendering.CrossHost"
          <| fun () ->
              let mustCol name ty cells =
                  match Column.ofCells name ty cells with
                  | Ok c -> c
                  | Error e -> failtestf "ofCells %s: %s" name (ColumnCodec.errorString e)

              let sources =
                  [ Ref "orders\n\"2026\""
                    Embedded
                        { Schema =
                            [ Field.create "z" IntType
                              Field.create "a" FloatType
                              Field.create "b" BoolType
                              Field.create "c" StringType
                              Field.create "d" DateType
                              Field.create "e" (TimestampType TimeUnit.Milliseconds)
                              Field.create "f" DecimalType
                              Field.create "g" Int64Type ]
                          Columns =
                            [ mustCol "z" IntType [ Int -42; Null; Int 0 ]
                              mustCol "a" FloatType [ Float -0.0; Null; Float 1.25 ]
                              mustCol "b" BoolType [ Bool true; Null; Bool false ]
                              mustCol "c" StringType [ Str "a\tb"; Null; Str "" ]
                              mustCol "d" DateType [ Date "2026-12-19"; Null; Date "1970-01-01" ]
                              mustCol
                                  "e"
                                  (TimestampType TimeUnit.Milliseconds)
                                  [ Timestamp "2026-12-19T12:34:56.7Z"; Null; Timestamp "1970-01-01T00:00:00Z" ]
                              mustCol "f" DecimalType [ Decimal "-3.5"; Null; Decimal "0" ]
                              mustCol "g" Int64Type [ Int64 9007199254740993L; Null; Int64 System.Int64.MinValue ] ] } ]

              for src in sources do
                  let text = ColumnCodec.encode src
                  Expect.isTrue (Canonical.isCanonical Rendering.CrossHost text) text ]
