module Fuaran.Core.Tests.IdlValueDepthTests

// ---------------------------------------------------------------------------
// Phase 903 (DECISIONS.md D319) — a value of any depth is written, checked and printed, and a document
// within the reader's cap is read, without exhausting the stack: the IDL's interpreters run on an
// explicit stack, as the renderers have since D84.
//
// This file holds: each path at the depths the phase names, on a thread of the stated stack size, in
// a child `dotnet fsi` running the suite's own build (a stage that exhausts the stack ends the child
// before its line, which a test host cannot survive); and the equality the omit-at-default test reads,
// against F#'s own over drawn values. A deep value is built in a loop and compared by its text, never
// by F#'s equality, which descends a frame per level.
// ---------------------------------------------------------------------------

open System
open Expecto
open Fuaran.Core
open Fuaran.Core.Idl

/// The script a child `dotnet fsi` runs: the suite's own build of the packages, the vocabulary every
/// stage reads, and each stage on a thread of the stack it names, printing a line once it has answered.
let private childScript (body: string) : string =
    let reference (name: string) =
        "#r @\"" + IO.Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

    reference "Fuaran.Core.Text.dll"
    + reference "Fuaran.Core.Wire.dll"
    + reference "Fuaran.Core.Tree.dll"
    + reference "Fuaran.Core.Function.dll"
    + reference "Fuaran.Core.Idl.dll"
    + reference "Fuaran.Core.Idl.Codegen.dll"
    + """
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen
let f name t opt : IdlField = { Name = name; Type = t; Opt = opt; Aliases = []; Keyed = false; Presence = None; Annotations = Annotations.Empty }
let case tag fields : IdlUnionCase = { Hosted = None; Tag = tag; Fields = fields; Annotations = Annotations.Empty }
let union name cases : IdlUnion = { Name = name; Params = []; Cases = cases; Annotations = Annotations.Empty; TagRule = UnionTagRule.CaseName; Discrimination = UnionDiscrimination.Tagged }
let cellT = TUnion("Cell", [])
let cell = union "Cell" [ case "Nil" []; case "Cons" [ f "h" TInt Required; f "t" cellT Required ] ]
// A value reached through each wire form: a record through an option, a map, a tuple, a list, a keyed
// map's value, a node in a kind's member and in the envelope, and a presence-keyed case.
let chain : IdlRecord = { Name = "Chain"; Params = []; Fields = [ f "next" (TRecord("Chain", [])) Optional ]; Annotations = Annotations.Empty; Inline = false }
let wide = union "Wide" [ case "End" []; case "InMap" [ f "m" (TMap(TUnion("Wide", []))) Required ]; case "InTuple" [ f "p" (TTuple [ TInt; TUnion("Wide", []) ]) Required ]; case "InList" [ f "xs" (TList(TUnion("Wide", []))) Required ]; case "InKeyed" [ f "k" (TKeyedMap(TInt, TUnion("Wide", []))) Required ] ]
let keyed : IdlUnion = { union "Pick" [ case "A" [ f "a" TInt Required; f "pw" (TUnion("Wide", [])) Required ]; case "B" [ f "b" TInt Required ] ] with Discrimination = UnionDiscrimination.ByPresence [ { Case = "A"; Key = "a"; Synthesised = [] }; { Case = "B"; Key = "b"; Synthesised = [] } ] }
let vocab (d: IdlValue) : Idl =
    { Kinds = [ { Tag = "K"; Category = "test"; Fields = [ f "c" cellT (OmitDefault d); f "r" (TRecord("Chain", [])) Optional; f "w" (TUnion("Wide", [])) Optional; f "kid" TNode Optional; f "pick" (TUnion("Pick", [])) Optional ]; Annotations = Annotations.Empty } ]
      Unions = [ cell; wide; keyed ]; Enums = []; Records = [ chain ]; Defaults = []; NodeFields = [ f "env" TNode Optional ]; Ops = []; Wire = WireShape.Default; Harden = HardenPolicy.Undeclared; Contracts = [] }
let nil = VUnion("Nil", [])
let cells n = Seq.fold (fun acc i -> VUnion("Cons", [ "h", VInt i; "t", acc ])) nil (seq { 1..n })
let plain = vocab nil
let checkedPlain () = match Declare.check plain with Ok c -> c | Error e -> failwithf "the vocabulary is refused: %A" e
let node fields = VNode("n", "K", fields)
let chains n = Seq.fold (fun acc _ -> VRecord [ "next", acc ]) (VRecord []) (seq { 1..n })
let wides n =
    Seq.fold
        (fun acc i ->
            match i % 4 with
            | 0 -> VUnion("InMap", [ "m", VMap [ "k", acc ] ])
            | 1 -> VUnion("InTuple", [ "p", VList [ VInt i; acc ] ])
            | 2 -> VUnion("InList", [ "xs", VList [ acc ] ])
            | _ -> VUnion("InKeyed", [ "k", VList [ VList [ VInt i; acc ] ] ]))
        (VUnion("End", []))
        (seq { 1..n })
let kids n = Seq.fold (fun acc _ -> node [ "kid", acc ]) (node []) (seq { 1..n })
let envs n = Seq.fold (fun acc _ -> VNodeEnv("n", [ "env", acc ], "K", [])) (node []) (seq { 1..n })
let picks n = Seq.fold (fun acc _ -> node [ "pick", VUnion("A", [ "a", VInt 1; "pw", VUnion("InList", [ "xs", VList [] ]) ]); "kid", acc ]) (node []) (seq { 1..n })
let sha (text: string) = System.Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(System.Text.Encoding.UTF8.GetBytes text)).[0..15]
// Written, read from its text and written again: the same text.
let readBack (v: IdlValue) =
    match Encode.encode plain v with
    | Error e -> "refused: " + e
    | Ok text ->
        match Decode.decodeDetailed plain text |> Result.mapError DecodeError.describe |> Result.bind (Encode.encode plain) with
        | Ok again when again = text -> sprintf "written and read, %d bytes, %s" text.Length (sha text)
        | Ok _ -> "read back to another text"
        | Error e -> "read refused: " + e
let written (v: IdlValue) =
    match Encode.encode plain v with
    | Ok text -> sprintf "%d bytes, %s" text.Length (sha text)
    | Error e -> "refused: " + e
// A document `depth` levels deep at `Cell`: depth-1 cells around `inner`.
let document depth (inner: string) =
    String.replicate (depth - 1) "{\"$type\":\"Cons\",\"h\":1,\"t\":" + inner + String.replicate (depth - 1) "}"
let read strict (text: string) =
    match Decoder.parse ReadOptions.strict text with
    | Error e -> "unread: " + DecodeError.describe e
    | Ok j ->
        let reading = if strict then Decode.valueStrictDetailed else Decode.valueDetailed
        match reading plain cellT j with
        | Ok _ -> "read"
        | Error e -> sprintf "%A at %d steps: %s, rendered as %s" e.Code (List.length e.Path) (DecodeError.describe e) (sha (DecodeError.render e))
let stage (kb: int) (name: string) (work: unit -> string) =
    let mutable said = ""
    let t = System.Threading.Thread((fun () -> said <- (try work () with e -> "raised " + e.GetType().Name)), kb * 1024)
    t.Start()
    t.Join()
    printfn "answered\t%s\t%s" name said
"""
    + body

/// The `answered` lines of the child running `body`; a failed test naming the stage it ended after.
let private stagesAnswered (body: string) : Map<string, string> =
    match IdlDeriveTests.Projected.runFsi (childScript body) with
    | None -> skiptest "dotnet not on PATH - the child's stages are skipped"
    | Some(code, out, err) ->
        let lines =
            out.Replace("\r\n", "\n").Split('\n')
            |> Array.filter (fun l -> l.StartsWith "answered\t")
            |> Array.map (fun l ->
                match l.Split('\t') with
                | [| _; name; said |] -> name, said
                | _ -> failtestf "an unreadable line: %s" l)
            |> List.ofArray

        if code <> 0 then
            failtestf
                "the child ended with %d after %s: %s"
                code
                (lines |> List.tryLast |> Option.map fst |> Option.defaultValue "no stage")
                (err.Substring(0, min 2000 err.Length))

        Map.ofList lines

/// The structural equality the omit-at-default test reads (internal to `Fuaran.Core.Idl`, which grants
/// this suite no access; read by name).
let private sameMethod =
    lazy
        (typeof<IdlValue>.Assembly
            .GetType("Fuaran.Core.Idl.ValueEquality", true)
            .GetMethod(
                "same",
                Reflection.BindingFlags.Static
                ||| Reflection.BindingFlags.Public
                ||| Reflection.BindingFlags.NonPublic
            ))

let private sameValue (a: IdlValue) (b: IdlValue) : bool =
    sameMethod.Force().Invoke(null, [| box a; box b |]) :?> bool

/// Values drawn small and alike, so many pairs are equal, nearly equal, or NaN.
let private drawn (seed: int) : IdlValue list =
    let rng = Random(seed)

    let rec value depth : IdlValue =
        let named () =
            [ for i in 0 .. rng.Next 3 -> (if rng.Next 4 = 0 then "b" else "a" + string i), value (depth - 1) ]

        match (if depth <= 0 then rng.Next 7 else rng.Next 16) with
        | 0 -> VStr(if rng.Next 2 = 0 then "x" else "y")
        | 1 -> VInt(rng.Next 2)
        | 2 -> VBool(rng.Next 2 = 0)
        | 3 ->
            VFloat(
                match rng.Next 3 with
                | 0 -> nan
                | 1 -> 0.0
                | _ -> -0.0
            )
        | 4 -> VEnum "e"
        | 5 -> [ VAbsent; VClosure; VOpaque ].[rng.Next 3]
        | 6 ->
            VJson(
                match rng.Next 4 with
                | 0 -> JFloat nan
                | 1 -> JArr [ JInt 1 ]
                | 2 -> JObj [ "k", JStr "v" ]
                | _ -> JBool false
            )
        | 7
        | 8 -> VUnion((if rng.Next 2 = 0 then "A" else "B"), named ())
        | 9
        | 10 -> VList [ for _ in 0 .. rng.Next 3 -> value (depth - 1) ]
        | 11 -> VNode("n", "K", named ())
        | 12 -> VNodeEnv("n", named (), "K", named ())
        | 13 -> VRecord(named ())
        | 14 -> VMap(named ())
        | _ -> VJson(JArr [ JFloat(if rng.Next 2 = 0 then nan else 1.0); JObj [ "k", JBool true ] ])

    [ for _ in 1..60 -> value 3 ]

[<Tests>]
let tests =
    testList
        "Phase 903 — deep values are read, written and checked without exhausting the stack"
        [ testCase
              "a value 10,000 levels deep is written, checked as a declared default and printed on a one-megabyte thread"
          <| fun () ->
              let answered =
                  stagesAnswered
                      """
let deep = cells 10000
let printed (r: Result<string, CodegenError>) = match r with Ok s -> sprintf "%d chars, %s" s.Length (sha s) | Error e -> CodegenError.describe e
stage 1024 "encode" (fun () -> written (node [ "c", deep ]))
stage 1024 "omitted at its default" (fun () -> match Encode.encode (vocab deep) (node [ "c", cells 10000 ]) with Ok s -> s | Error e -> e)
stage 1024 "checked as a declared default" (fun () -> match Declare.check (vocab deep) with Ok _ -> "taken" | Error e -> sprintf "refused %d" e.Length)
stage 1024 "F# value" (fun () -> printed (Gen.fsharpValue (checkedPlain ()) cellT deep))
stage 1024 "TypeScript value" (fun () -> printed (Gen.typescriptValue (checkedPlain ()) cellT deep))
stage 1024 "F# record through an option" (fun () -> printed (Gen.fsharpValue (checkedPlain ()) (TRecord("Chain", [])) (chains 3000)))
stage 1024 "TypeScript record through an option" (fun () -> printed (Gen.typescriptValue (checkedPlain ()) (TRecord("Chain", [])) (chains 3000)))
stage 1024 "TypeScript map, tuple, list and keyed map" (fun () -> printed (Gen.typescriptValue (checkedPlain ()) (TUnion("Wide", [])) (wides 3000)))
"""

              // Each text is the one the recursive walks wrote on a stack deep enough for them.
              Expect.equal
                  answered
                  (Map.ofList
                      [ "encode", "298945 bytes, 372BF23DF8F065DE"
                        "omitted at its default", """{"id":"n","kind":{"$type":"K"}}"""
                        "checked as a declared default", "taken"
                        "F# value", "168945 chars, F35B5124DD2D85F6"
                        "TypeScript value", "308910 chars, 4D26E64AC52E7E87"
                        "F# record through an option", "51058 chars, CDF0AC85D1DD6A75"
                        "TypeScript record through an option", "30004 chars, 7CFD191160F37E45"
                        "TypeScript map, tuple, list and keyed map", "94711 chars, 25905B6CFA82376E" ])
                  "every stage answers, with the text it had at a depth the stack held"

          testCase
              "a value through every wire form is written 10,000 levels deep on a one-megabyte thread, and read back to its own text within the reader's cap on 256 kilobytes"
          <| fun () ->
              let answered =
                  stagesAnswered
                      """
stage 1024 "a record through an option" (fun () -> written (node [ "r", chains 10000 ]))
stage 1024 "a map, a tuple, a list and a keyed map's value" (fun () -> written (node [ "w", wides 10000 ]))
stage 1024 "a node in a kind's member" (fun () -> written (kids 10000))
stage 1024 "a node in the envelope" (fun () -> written (envs 10000))
stage 1024 "a presence-keyed case on each level" (fun () -> written (picks 10000))
stage 256 "a record through an option, read" (fun () -> readBack (node [ "r", chains 500 ]))
stage 256 "a map, a tuple, a list and a keyed map's value, read" (fun () -> readBack (node [ "w", wides 160 ]))
stage 256 "a node in a kind's member, read" (fun () -> readBack (kids 250))
stage 256 "a node in the envelope, read" (fun () -> readBack (envs 500))
stage 256 "a presence-keyed case on each level, read" (fun () -> readBack (picks 250))
"""

              Expect.equal
                  answered
                  (Map.ofList
                      [ "a record through an option", "90038 bytes, 95F69D6DFF9A2A9B"
                        "a map, a tuple, a list and a keyed map's value", "294496 bytes, E0B971136707A2B1"
                        "a node in a kind's member", "380031 bytes, F5631DA9377F2C4D"
                        "a node in the envelope", "380031 bytes, FAA62CED32A01006"
                        "a presence-keyed case on each level", "760031 bytes, 32E229854E0AB603"
                        "a record through an option, read", "written and read, 4538 bytes, 36076707BA1E9BF4"
                        "a map, a tuple, a list and a keyed map's value, read",
                        "written and read, 4636 bytes, B09FF39E3055B95D"
                        "a node in a kind's member, read", "written and read, 9531 bytes, B32A6947E9187299"
                        "a node in the envelope, read", "written and read, 19031 bytes, 0E4F9B8E1C1B29BB"
                        "a presence-keyed case on each level, read", "written and read, 19031 bytes, 4578917FA6710988" ])
                  "every stage answers, with the text it had at a depth the stack held"

          testCase
              "a document 512 levels deep is read, ordinarily and strictly, on a 256-kilobyte thread, and one level more is refused as it was"
          <| fun () ->
              let answered =
                  stagesAnswered
                      """
let nilText = "{\"$type\":\"Nil\"}"
stage 256 "read" (fun () -> read false (document 512 nilText))
stage 256 "read strictly" (fun () -> read true (document 512 nilText))
stage 256 "refused at its deepest value" (fun () -> read false (document 512 "{\"$type\":\"Bogus\"}"))
stage 256 "refused strictly at its deepest member" (fun () -> read true (document 512 "{\"$type\":\"Nil\",\"x\":1}"))
stage 256 "one level more" (fun () -> read false (document 513 nilText))
stage 256 "one level more, strictly" (fun () -> read true (document 513 nilText))
"""

              let capped =
                  "unread: limit exceeded: the depth bound; expected within the depth bound of 512"

              Expect.equal
                  answered
                  (Map.ofList
                      [ "read", "read"
                        "read strictly", "read"
                        "refused at its deepest value",
                        "UnknownTag at 512 steps: unknown $type 'Bogus'; expected one of 'Nil', 'Cons', rendered as E47796B48EE526F5"
                        "refused strictly at its deepest member",
                        "UndeclaredMember at 512 steps: undeclared member: 'x'; expected one of the members '$type', rendered as 699355889ED1E204"
                        "one level more", capped
                        "one level more, strictly", capped ])
                  "each reading answers with the value or the refusal it gave on a stack deep enough for it"

          testCase
              "a list of 100,000 scalars is written, read, read strictly and checked as a declared default on a 256-kilobyte thread"
          <| fun () ->
              let answered =
                  stagesAnswered
                      """
let many = VList [ for i in 1..100000 -> VInt i ]
let listed (d: IdlValue) = { plain with Kinds = plain.Kinds @ [ { Tag = "L"; Category = "test"; Fields = [ f "xs" (TList TInt) (OmitDefault d) ]; Annotations = Annotations.Empty } ] }
let text = match Encode.encode (listed (VList [])) (VNode("n", "L", [ "xs", many ])) with Ok s -> s | Error e -> e
let again reading = match reading (listed (VList [])) text |> Result.mapError DecodeError.describe |> Result.bind (Encode.encode (listed (VList []))) with Ok s when s = text -> "the same text" | Ok _ -> "another text" | Error e -> e
stage 256 "written" (fun () -> match Encode.encode (listed (VList [])) (VNode("n", "L", [ "xs", many ])) with Ok s -> sprintf "%d bytes, %s" s.Length (sha s) | Error e -> e)
stage 256 "read" (fun () -> again Decode.decodeDetailed)
stage 256 "read strictly" (fun () -> again Decode.decodeStrictDetailed)
stage 256 "checked as a declared default" (fun () -> match Declare.check (listed many) with Ok _ -> "taken" | Error e -> sprintf "refused %d" e.Length)
"""

              Expect.equal
                  answered
                  (Map.ofList
                      [ "written", "588933 bytes, 66A895BEA36EDC1D"
                        "read", "the same text"
                        "read strictly", "the same text"
                        "checked as a declared default", "taken" ])
                  "a long list is taken in a loop, not a frame per item"

          testCase "the omit-at-default test's equality answers as F#'s does, NaN included"
          <| fun () ->
              for seed in 1..40 do
                  let values = drawn seed

                  for a in values do
                      for b in values do
                          Expect.equal (sameValue a b) (a = b) (sprintf "seed %d: %A and %A" seed a b)

          testCase "the omit-at-default test's equality compares two values 100,000 levels deep"
          <| fun () ->
              let deep (last: int) =
                  Seq.fold (fun acc i -> VList [ VInt i; acc ]) (VInt last) (seq { 1..100000 })

              Expect.isTrue (sameValue (deep 0) (deep 0)) "equal"
              Expect.isFalse (sameValue (deep 0) (deep 1)) "different at the deepest level" ]
