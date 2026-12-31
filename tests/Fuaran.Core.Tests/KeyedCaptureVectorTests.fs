module Fuaran.Core.Tests.KeyedCaptureVectorTests

open System.IO
open Expecto
open Fuaran.Core

// ---------------------------------------------------------------------------
//  Phase 825 — the keyed capture journal's binding family (`laws/keyed-capture-laws.json`, DECISIONS.md
//  D325) read back the way a port reads it: every vector is answered twice, by production and by a
//  reading of the file's own description that calls no journal function, so a description that no longer
//  says how a replay is judged fails here. That the committed bytes are the emitter's is the laws row of
//  `ExportersTests`.
// ---------------------------------------------------------------------------

let private field (name: string) (el: JVal) : JVal option =
    match el with
    | JObj ms -> ms |> List.tryPick (fun (k, v) -> if k = name then Some v else None)
    | _ -> None

let private text (name: string) (el: JVal) : string =
    match field name el with
    | Some(JStr s) -> s
    | other -> failwithf "`%s` is not a string: %A" name other

let private number (name: string) (el: JVal) : int =
    match field name el with
    | Some(JInt n) -> n
    | other -> failwithf "`%s` is not an integer: %A" name other

let private items (name: string) (el: JVal) : JVal list =
    match field name el with
    | Some(JArr xs) -> xs
    | other -> failwithf "`%s` is not an array: %A" name other

/// The SHA-256 of a well-formed string's UTF-8 bytes, by the platform rather than by the kernel.
let private digest (s: string) : string =
    System.Security.Cryptography.SHA256.HashData(System.Text.UTF8Encoding(false, true).GetBytes s)
    |> System.Convert.ToHexString
    |> _.ToLowerInvariant()

let private byProduction (input: JVal) : (string * JVal) list =
    let journal =
        items "journal" input
        |> List.map (function
            | JStr l -> l
            | other -> failwithf "a journal line is not a string: %A" other)
        |> String.concat "\n"
        |> KeyedCapture.ofJsonl
        |> function
            | Ok j -> j
            | Error e -> failwithf "a journal does not read: %A" e

    let key = text "key" input

    match
        KeyedCapture.replayEffectKeyed
            Ok
            (text "label" input)
            key
            (text "invocation" input)
            (fun () -> None)
            (Map.ofList [ key, number "occurrence" input ])
            journal
        |> Result.map fst
    with
    | Ok(Some(Ok v)) -> [ "answer", JStr "completed"; "value", JStr v ]
    | Ok(Some(Error r)) -> [ "answer", JStr "refused"; "reason", JStr r ]
    | Ok None -> [ "answer", JStr "pending" ]
    | Error(KeyedCaptureFault.NoCapture _) -> [ "fault", JStr "noCapture" ]
    | Error(KeyedCaptureFault.Exhausted(_, n)) -> [ "fault", JStr "exhausted"; "recorded", JInt n ]
    | Error(KeyedCaptureFault.LabelMismatch(_, a, b)) ->
        [ "fault", JStr "labelMismatch"; "requested", JStr a; "recorded", JStr b ]
    | Error(KeyedCaptureFault.IdentityMismatch(_, a, b)) ->
        [ "fault", JStr "identityMismatch"; "requested", JStr a; "recorded", JStr b ]
    | Error(KeyedCaptureFault.Undecodable _) -> [ "fault", JStr "undecodable" ]
    | Error other -> failwithf "a replay raised %A" other

/// The replay as the description states it, over the lines' own members.
let private byDescription (input: JVal) : (string * JVal) list =
    let mine =
        items "journal" input
        |> List.map (function
            | JStr l ->
                // `null` is no `JVal`: the policy that erases it reads an unbound attempt as one with no value.
                match Json.read ReadOptions.tolerantOfNull l with
                | Ok j -> j
                | Error e -> failwithf "a journal line does not parse: %A" e
            | other -> failwithf "a journal line is not a string: %A" other)
        |> List.filter (fun l -> text "key" l = text "key" input)

    let attempts = mine |> List.filter (fun l -> text "phase" l = "attempted")
    let at = number "occurrence" input

    match mine, attempts |> List.tryFind (fun l -> number "occ" l = at) with
    | [], _ -> [ "fault", JStr "noCapture" ]
    | _, None -> [ "fault", JStr "exhausted"; "recorded", JInt attempts.Length ]
    | _, Some a when text "det" a <> text "label" input ->
        [ "fault", JStr "labelMismatch"
          "requested", JStr(text "label" input)
          "recorded", JStr(text "det" a) ]
    | _, Some a ->
        let requested = digest (text "invocation" input)

        match field "value" a with
        | Some(JStr recorded) when recorded <> requested ->
            [ "fault", JStr "identityMismatch"
              "requested", JStr requested
              "recorded", JStr recorded ]
        | Some(JStr _)
        | None ->
            match
                mine
                |> List.tryFind (fun l -> number "occ" l = at && text "phase" l <> "attempted")
            with
            | None -> [ "answer", JStr "pending" ]
            | Some s when text "phase" s = "refused" -> [ "answer", JStr "refused"; "reason", JStr(text "value" s) ]
            | Some s ->
                [ "answer", JStr "completed"
                  "value", JStr(Canonical.write Rendering.CrossHost (field "value" s).Value) ]
        | _ -> [ "fault", JStr "undecodable" ]

/// Every vector's disagreements with production and with the description.
let private check (file: JVal) : (string * string) list =
    [ for v in items "vectors" file do
          let input = (field "input" v).Value

          let want =
              match field "expected" v with
              | Some(JObj ms) -> ms
              | other -> failwithf "`expected` is not an object: %A" other

          let answers =
              match text "case" v with
              | "attemptIdentity" ->
                  let invocation = text "invocation" input

                  let _, attempted =
                      KeyedCapture.beginEffectKeyed
                          StreamConfig.canonical
                          OpStream.defaultHash
                          "network"
                          "k"
                          invocation
                          []

                  [ "production", [ "value", JStr attempted.Head.Value ]
                    "the description", [ "value", JStr("\"" + digest invocation + "\"") ] ]
              | "replay" -> [ "production", byProduction input; "the description", byDescription input ]
              | other -> failwithf "unknown case %s" other

          for by, got in answers do
              if got <> want then
                  yield text "id" v, sprintf "%s answers %A, the file says %A" by got want ]

let private committed () : JVal =
    let path =
        Path.Combine(OwnedConformance.root (), "laws", LawVectorExport.KeyedCaptures.fileName)

    match Json.parse (File.ReadAllText path) with
    | Ok j -> j
    | Error e -> failwithf "%s does not parse: %A" path e

[<Tests>]
let tests =
    testList
        "Phase 825 - the keyed capture family"
        [ testCase "the reference reads its own family back and answers every vector as the file says"
          <| fun _ -> Expect.isEmpty (check (committed ())) "every vector agrees, by production and by the description"

          testCase "the family reaches every answer and every fault a replay can give, and both sides of one collision"
          <| fun _ ->
              let vectors = items "vectors" (committed ())

              let kinds =
                  vectors
                  |> List.choose (fun v ->
                      let e = (field "expected" v).Value
                      field "answer" e |> Option.orElse (field "fault" e))
                  |> Set.ofList

              Expect.equal
                  kinds
                  (set (
                      [ "completed"
                        "refused"
                        "pending"
                        "noCapture"
                        "exhausted"
                        "labelMismatch"
                        "identityMismatch"
                        "undecodable" ]
                      |> List.map JStr
                  ))
                  "every kind"

              let inputOf (id: string) =
                  vectors |> List.find (fun v -> text "id" v = id) |> field "input" |> Option.get

              let own, twin =
                  inputOf "keyed-replay-own", inputOf "keyed-replay-a-colliding-invocation"

              Expect.equal (text "key" twin) (text "key" own) "one key"
              Expect.notEqual (text "invocation" twin) (text "invocation" own) "two invocations"

          testCase "the checker names a perturbed vector: the read-back can go red"
          <| fun _ ->
              let bent =
                  match committed () with
                  | JObj ms ->
                      ms
                      |> List.map (function
                          | "vectors", JArr(JObj v :: rest) ->
                              let v' =
                                  v
                                  |> List.map (fun (k, x) ->
                                      if k = "expected" then
                                          k, JObj [ "value", JStr "null" ]
                                      else
                                          k, x)

                              "vectors", JArr(JObj v' :: rest)
                          | m -> m)
                      |> JObj
                  | other -> other

              let found = check bent

              Expect.equal
                  (found |> List.map fst |> List.distinct)
                  [ "keyed-identity-a-capability-invocation" ]
                  "the bent vector is named"

              Expect.equal found.Length 2 "by production and by the description" ]
