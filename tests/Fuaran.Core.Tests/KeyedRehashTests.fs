module Fuaran.Core.Tests.KeyedRehashTests

open Expecto
open Fuaran.Core

// Phase 761 (DECISIONS.md D330): the keyed capture journal crosses from one encoding to another.
// `KeyedCapture.rehash` moves the chain and nothing else, so what a replay answers is what it answered
// before, and an invocation that is no longer spelled as it was recorded is refused rather than run.

let private h = OpStream.defaultHash
let private v1 = StreamConfig.ofProfile EncodingProfile.V1
let private v2 = StreamConfig.ofProfile EncodingProfile.V2
let private enc (s: string) = JsonString.quote s

let private dec (s: string) =
    match Json.parse s with
    | Ok(JStr v) -> Ok v
    | _ -> Error "not a string"

let private okOf (r: Result<'a, 'b>) : 'a =
    match r with
    | Ok v -> v
    | Error e -> failwithf "refused: %A" e

/// One key whose text holds a line feed, called three times (a completion, a refusal, an attempt that never
/// settled), and a plain key called once between them.
let private calls: (string * string * Result<string, string> option) list =
    [ "a\nb", "first", Some(Ok "one")
      "plain", "other", Some(Ok "p")
      "a\nb", "second", Some(Error "down\tnow")
      "a\nb", "third", None ]

let private journalUnder (cfg: StreamConfig) : KeyedCapture list =
    ([], calls)
    ||> List.fold (fun j (key, invocation, outcome) ->
        (KeyedCapture.captureEffectKeyed cfg h enc "network" key invocation (fun () -> outcome) j).Journal)

/// Every call replayed in order, failing if the live effect is consulted.
let private replayed (journal: KeyedCapture list) =
    ((Map.empty, []), calls)
    ||> List.fold (fun (cursor, acc) (key, invocation, _) ->
        match
            KeyedCapture.replayEffectKeyed
                dec
                "network"
                key
                invocation
                (fun () -> failtest "the live effect ran")
                cursor
                journal
        with
        | Ok(answer, cursor') -> cursor', acc @ [ Ok answer ]
        | Error f -> cursor, acc @ [ Error f ])
    |> snd

let private unlinked (j: KeyedCapture list) =
    j |> List.map (fun c -> { c with PrevHash = ""; Hash = "" })

/// The journal's records re-linked by hand under the canonical config, from their JSONL lines: a journal whose
/// chain is intact whatever its records say.
let private relinked (records: KeyedCapture list) : KeyedCapture list =
    (("", 0, []), records)
    ||> List.fold (fun (prev, i, acc) c ->
        let bare = { c with Seq = i; PrevHash = prev }
        let line = KeyedCapture.toJsonl [ bare ]

        let payload =
            line.Substring(0, line.LastIndexOf(",\"prevHash\":", System.StringComparison.Ordinal))
            + "}"

        let c' = { bare with Hash = h prev payload }
        c'.Hash, i + 1, c' :: acc)
    |> fun (_, _, acc) -> List.rev acc

let private netEffect =
    { Host = ReadsHost
      Determinism = Effect.network }

/// A network capability over one slot tree, the one argument whose spelling depends on an encoding.
let private treeCapability: Capability =
    Capability.create
        "render"
        { Name = "render"
          Holes =
            [ { Addr = "t"
                Name = "t"
                Kind = SlotHole(Some "para")
                Required = true } ]
          Effect = netEffect }
        Server
        (Returns.Value AnyString)

let private treeReg =
    CapabilityRegistry.register treeCapability CapabilityRegistry.empty |> okOf

/// The capability's argument as a model wrote it, read under an encoding.
let private treeArgs (p: EncodingProfile) =
    CapabilityCodec.decodeArgsIn p treeCapability """{"t":{"kind":"para","text":"a\nb"}}"""
    |> okOf

let private keyUnder (p: EncodingProfile) =
    Capability.invocationKey treeCapability (treeArgs p)

/// The tree invocation recorded once in a v1 journal with its arguments read under v1, a replay of it with its
/// arguments read under an encoding, and how many times the body has run.
let private recordedTree () =
    let mutable runs = 0

    let body _ () =
        runs <- runs + 1
        Ready "rendered"

    let journal =
        (CapabilityRegistry.dispatchCapturedIn v1 h enc treeReg () None "render" (treeArgs EncodingProfile.V1) body [])
            .Journal

    {| Journal = journal
       Replay =
        fun p (j: KeyedCapture list) ->
            (CapabilityRegistry.dispatchReplayed dec treeReg () None "render" (treeArgs p) body Map.empty j).Outcome
       Runs = fun () -> runs |}

let private rowsQuery: Query =
    { Id = "ro\nws"
      Params =
        [ { Name = "p"
            Type = StringType
            Required = true } ]
      ResultSchema = [ Field.create "a" IntType ]
      Effect = netEffect
      Source = Ref "rows"
      TimeoutMs = None
      PageSize = None
      Where = []
      OrderBy = [] }

let private rowsReg = QueryRegistry.register rowsQuery QueryRegistry.empty |> okOf

let private rows: QueryResult =
    { Rows =
        { Schema = [ Field.create "a" IntType ]
          Columns = [ Column.ofInts "a" (Vector.ofList [ 7 ]) AllValid ] }
      PageNum = 0
      TotalRowCount = None
      NextPageToken = None }

[<Tests>]
let tests =
    testList
        "KeyedRehash (Phase 761)"
        [ testCase
              "a journal written under v1 verifies under v1, fails under v2, and verifies under v2 after the rehash"
          <| fun _ ->
              let source = journalUnder v1
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v1 h source) "v1 as written"
              Expect.isFalse (KeyedCapture.verifyKeyedCaptures v2 h source) "v2 before the rehash"

              let moved = KeyedCapture.rehash v1 v2 h source |> okOf
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v2 h moved) "v2 after the rehash"
              Expect.equal moved (journalUnder v2) "the journal the same session writes under v2"
              Expect.equal (unlinked moved) (unlinked source) "only the two hashes of a record move"
              Expect.equal (KeyedCapture.rehash v2 v1 h moved) (Ok source) "and back"

          testCase "the rehash starts from the target config's genesis"
          <| fun _ ->
              let host = { v2 with Genesis = "g761" }
              let moved = KeyedCapture.rehash v1 host h (journalUnder v1) |> okOf
              Expect.equal moved.Head.PrevHash "g761" "the first link"
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures host h moved) "verifies"
              Expect.equal (KeyedCapture.rehash v1 host h []) (Ok []) "an empty journal"

          testCase "a source whose chain does not verify is Unverified, naming its first break"
          <| fun _ ->
              let source = journalUnder v1

              let refusedAs label from journal =
                  let first = KeyedCapture.firstKeyedCaptureBreak from h journal

                  Expect.isSome first label

                  Expect.equal
                      (KeyedCapture.rehash from v2 h journal)
                      (Error(KeyedRehashFault.Unverified first.Value))
                      label

              refusedAs "a v1 journal named as v2" v2 source

              refusedAs
                  "an edited answer"
                  v1
                  (source
                   |> List.map (fun c -> if c.Seq = 1 then { c with Value = "\"two\"" } else c))

              refusedAs "a dropped record" v1 (List.tail source)

          testCase "a source whose chain is intact and whose pairing is broken is Unpaired, naming the record"
          <| fun _ ->
              let source = journalUnder v2
              Expect.equal (relinked source) source "the hand linking is the journal's own"
              let settlement = source |> List.find (fun c -> c.Phase = CapturePhase.Completed)

              let refusedAs label (seq, key, occurrence) records =
                  let journal = relinked records
                  Expect.isNone (KeyedCapture.firstKeyedCaptureBreak v2 h journal) (label + ": the chain is intact")
                  Expect.isFalse (KeyedCapture.verifyKeyedCaptures v2 h journal) (label + ": and it does not verify")

                  Expect.equal
                      (KeyedCapture.rehash v2 v1 h journal)
                      (Error(KeyedRehashFault.Unpaired(seq, key, occurrence)))
                      label

              refusedAs "a settlement with no attempt" (0, "a\nb", 0) (List.tail source)
              refusedAs "a second settlement" (source.Length, "a\nb", 0) (source @ [ settlement ])

              refusedAs
                  "an attempt out of order"
                  (0, "a\nb", 1)
                  (source |> List.map (fun c -> { c with Occurrence = c.Occurrence + 1 }))

              refusedAs
                  "a settlement under another label"
                  (1, "a\nb", 0)
                  (source
                   |> List.map (fun c -> if c.Seq = 1 then { c with Determinism = "clock" } else c))

              refusedAs
                  "a deterministic attempt"
                  (0, "a\nb", 0)
                  (source |> List.map (fun c -> { c with Determinism = "deterministic" }))

          testCase "every call answers after the rehash as before: a repeated key, a refusal and an open attempt"
          <| fun _ ->
              let source = journalUnder v1
              let answers = calls |> List.map (fun (_, _, outcome) -> Ok outcome)
              Expect.equal (replayed source) answers "before"
              let moved = KeyedCapture.rehash v1 v2 h source |> okOf
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v2 h moved) "it moved"
              Expect.equal (replayed moved) answers "after"

              let settled =
                  KeyedCapture.settleEffectKeyed v2 h enc "a\nb" 2 (Ok "late") moved |> okOf

              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v2 h settled) "the open attempt settles under v2"

          testCase "an attempt that carries no identity crosses as it is, and is given none"
          <| fun _ ->
              let unbound =
                  journalUnder v2
                  |> List.map (fun c ->
                      if c.Phase = CapturePhase.Attempted then
                          { c with Value = "null" }
                      else
                          c)
                  |> relinked

              let moved = KeyedCapture.rehash v2 v1 h unbound |> okOf
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v1 h moved) "verifies under v1"
              Expect.equal (unlinked moved) (unlinked unbound) "null stays null"
              Expect.equal (replayed moved) (replayed unbound) "answered by key, as before"

          testCase
              "a capability journal moved to v2 answers its invocation as recorded, and the body does not run again"
          <| fun _ ->
              let run = recordedTree ()
              let moved = KeyedCapture.rehash v1 v2 h run.Journal |> okOf
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v2 h moved) "verifies under v2"
              Expect.equal (run.Replay EncodingProfile.V1 moved) (Ok(Ready "rendered")) "the recorded answer"
              Expect.equal (run.Runs()) 1 "the body ran once, when it was recorded"

          testCase
              "arguments read under another encoding are refused by name, before the rehash as after it, and the body does not run"
          <| fun _ ->
              let run = recordedTree ()
              let asked = keyUnder EncodingProfile.V2
              Expect.notEqual asked (keyUnder EncodingProfile.V1) "the tree's line feed is spelled apart"
              let moved = KeyedCapture.rehash v1 v2 h run.Journal |> okOf
              let refused = Error(ReplayFailure.Unanswered(KeyedCaptureFault.NoCapture asked))
              Expect.equal (run.Replay EncodingProfile.V2 run.Journal) refused "the v1 journal"
              Expect.equal (run.Replay EncodingProfile.V2 moved) refused "the moved journal"
              Expect.equal (run.Runs()) 1 "the body ran once, when it was recorded"

          testCase "a journal given the other encoding's keys answers neither spelling: why the rehash takes no key map"
          <| fun _ ->
              let run = recordedTree ()
              let recorded, asked = keyUnder EncodingProfile.V1, keyUnder EncodingProfile.V2

              let rekeyed = run.Journal |> List.map (fun c -> { c with Key = asked }) |> relinked

              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v2 h rekeyed) "it verifies"

              let identity p =
                  Hash.sha256Hex (Capability.invocationPreimage treeCapability (treeArgs p))

              Expect.equal
                  (run.Replay EncodingProfile.V2 rekeyed)
                  (Error(
                      ReplayFailure.Unanswered(
                          KeyedCaptureFault.IdentityMismatch(
                              asked,
                              identity EncodingProfile.V2,
                              identity EncodingProfile.V1
                          )
                      )
                  ))
                  "the identity is the recorded spelling's, and no key map can recompute it"

              Expect.equal
                  (run.Replay EncodingProfile.V1 rekeyed)
                  (Error(ReplayFailure.Unanswered(KeyedCaptureFault.NoCapture recorded)))
                  "and the spelling that answered has lost its key"

          testCase "a query journal moved to v2 answers its read, whose key names no encoding"
          <| fun _ ->
              let mutable runs = 0
              let args = [ "p", Str "x\ny" ]

              let captured =
                  QueryRegistry.dispatchCapturedIn
                      v1
                      h
                      QueryCodec.encodeResult
                      rowsReg
                      ()
                      None
                      rowsQuery.Id
                      args
                      (fun _ ->
                          runs <- runs + 1
                          Ready rows)
                      []

              let moved = KeyedCapture.rehash v1 v2 h captured.Journal |> okOf
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures v2 h moved) "verifies under v2"

              let replay =
                  QueryRegistry.dispatchReplayed
                      QueryCodec.decodeResult
                      rowsReg
                      ()
                      None
                      rowsQuery.Id
                      args
                      None
                      (fun _ _ ->
                          runs <- runs + 1
                          Ready rows)
                      Map.empty
                      moved

              Expect.equal replay.Outcome (Ok(Ready rows)) "the recorded rows"
              Expect.equal runs 1 "the resolver ran once, when it was recorded"

          testCase
              "stored identity: a keyed journal is green declared as it was written, and red declared otherwise or unpaired"
          <| fun _ ->
              let red declared journal =
                  StoredIdentity.keyedCaptureLaws declared h journal
                  |> List.filter (fun r -> not r.Passed)
                  |> List.map _.Law

              let recompute =
                  "every stored keyed capture hash recomputes under the declared profile"

              let roundTrip =
                  "the rehash to the current profile and back reproduces every stored keyed capture hash"

              Expect.equal (red "v1" (journalUnder v1)) [] "v1 as v1"
              Expect.equal (red "v2" (journalUnder v2)) [] "v2 as v2"
              Expect.equal (red "v2" (journalUnder v1)) [ recompute; roundTrip ] "v1 as v2"
              Expect.equal (red "v2" (relinked (List.tail (journalUnder v2)))) [ roundTrip ] "a settlement alone" ]
