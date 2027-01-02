module Fuaran.Core.Tests.DecodeErrorTests

// Phase 793 (DECISIONS.md D335) — where `DecodeError.decoder` refuses a decode path.
//
// A refusal's path names "the value at fault", and until this phase a malformed step was refused at the
// `path` member that holds it, while a negative index, which `DecodePath.resolve` finds in no document,
// was read. Each vector is a path as a document spells it and what the reader answers. They are pinned
// here and not in `conformance/decode/`: that family's shape grammar has no shape for an item that is
// EITHER a string or an integer, so it cannot state a decode path, and three hosts pin it as it stands.

open Expecto
open Fuaran.Core

let private key (k: string) = PathSegment.Key k
let private index (i: int) = PathSegment.Index i

/// A decode refusal's document, its `path` member spelled as given.
let private document (path: string) : string =
    "{\"code\":\"WrongKind\",\"expected\":\"e\",\"message\":\"m\",\"path\":"
    + path
    + "}"

let private parsed (text: string) : JVal =
    match Json.parse text with
    | Ok v -> v
    | Error e -> failtestf "%s: %s" text e

/// A `path` value, and the path it reads as or the refusal's code and path inside the whole document.
let private vectors: (string * Result<PathSegment list, DecodeCode * PathSegment list>) list =
    let at (code: DecodeCode) (i: int) = Error(code, [ key "path"; index i ])

    [ "[]", Ok []
      "[\"a\",0,\"\",2147483647]", Ok [ key "a"; index 0; key ""; index 2147483647 ]
      // A step that is neither a member name nor an index.
      "[true]", at DecodeCode.WrongKind 0
      "[\"a\",[],\"b\"]", at DecodeCode.WrongKind 1
      "[\"a\",0,{}]", at DecodeCode.WrongKind 2
      "[1.5]", at DecodeCode.WrongKind 0
      // Past an Int32 the reader holds a float, which is no index.
      "[2147483648]", at DecodeCode.WrongKind 0
      // An integer, and no index: outside the set the position admits.
      "[-1]", at DecodeCode.OutOfRange 0
      "[\"a\",0,-2147483648]", at DecodeCode.OutOfRange 2
      // The first bad step is the one reported, whichever fault it is.
      "[\"a\",-1,true]", at DecodeCode.OutOfRange 1
      "[\"a\",true,-1]", at DecodeCode.WrongKind 1
      // A value that is no array has no step to name.
      "{}", Error(DecodeCode.WrongKind, [ key "path" ])
      "\"a\"", Error(DecodeCode.WrongKind, [ key "path" ]) ]

[<Tests>]
let tests =
    testList
        "a decode refusal's path, read back"
        [ test "a malformed step is refused at the step, and a negative index with it" {
              for path, expected in vectors do
                  let doc = parsed (document path)

                  match DecodeError.decoder doc, expected with
                  | Ok e, Ok p -> Expect.equal e.Path p path
                  | Error e, Error refusal ->
                      Expect.equal (e.Code, e.Path) refusal path

                      Expect.isTrue
                          (DecodeError.resolvesIn doc e)
                          (path + ": the refusal names a value the document holds")
                  | actual, _ -> failtestf "%s: expected %A, got %A" path expected actual
          }

          test "the sentence names the step found and what the position admits" {
              let sentence (path: string) =
                  match DecodeError.decoder (parsed (document path)) with
                  | Error e -> DecodeError.render e
                  | Ok _ -> failtestf "%s was read" path

              Expect.equal
                  (sentence "[\"a\",-3]")
                  "OutOfRange at $[\"path\"][1]: out of range: -3; expected an index of zero or more"
                  "a negative index"

              Expect.equal
                  (sentence "[true]")
                  "WrongKind at $[\"path\"][0]: expected a member name or an item index, got bool"
                  "a step of another kind"
          }

          test "`DecodePath.ofJson` and the decoder read the same paths" {
              for path, expected in vectors do
                  Expect.equal (DecodePath.ofJson (parsed path)) (Result.toOption expected) path
          }

          test "inside a query refusal the step is named from that document's root" {
              let doc =
                  parsed ("{\"$type\":\"unreadableArgs\",\"error\":" + document "[\"year\",-1]" + "}")

              match QuerySeamCodec.decodeQueryError doc with
              | Error e ->
                  Expect.equal
                      (e.Code, e.Path)
                      (DecodeCode.OutOfRange, [ key "error"; key "path"; index 1 ])
                      "at the step"

                  Expect.isTrue (DecodeError.resolvesIn doc e) "and it resolves"
              | Ok v -> failtestf "read %A" v
          }

          test "`DecodePath.toJson` writes a negative index, and its own reader refuses what it wrote" {
              // The one path Core can hold, write and not read back. No decoder raises one: an index is an
              // item's position. `toJson` stays total, so a caller who built one is refused where it is read.
              let written = DecodePath.toJson [ key "a"; index -1 ]
              Expect.equal written (JArr [ JStr "a"; JInt -1 ]) "written as it stands"
              Expect.equal (DecodePath.ofJson written) None "and not read back"
              Expect.equal (DecodePath.resolve [ index -1 ] (JArr [ JInt 1 ])) None "it names nothing in a document"
          } ]
