module Fuaran.Core.Tests.PolicyGateTests

// Phase 318 — the policy gate on the invocable registries, the write gate over an op footprint,
// the guarded AI surface, and the keyed capture journal: the four law families, and the fixtures
// that pin what each promise means on cases a reader can check by eye.

open Expecto
open Fuaran.Core
open Fuaran.Core.Tests.Reference
open Fuaran.Core.Tests.AiSurfaceTests

let private allPass (label: string) (results: LawResult list) =
    for r in results do
        Expect.isTrue r.Passed (sprintf "%s: %s — %A" label r.Law r.Counterexample)

// ---- fixtures ----------------------------------------------------------------------------------

let private noteCap (id: string) (host: HostEffect) : Capability =
    Capability.create
        id
        { Name = id
          Holes =
            [ { Addr = "id"
                Name = "id"
                Kind = ValueHole AnyString
                Required = true } ]
          Effect =
            { Effect.pureDeterministic with
                Host = host } }
        Server
        (Returns.Value AnyString)

/// The capability registry the note surface's ops invoke: storing and deleting a note both write
/// to the host; `count-notes` only reads.
let noteRegistry: CapabilityRegistry<unit> =
    [ noteCap "store-note" WritesHost
      noteCap "delete-note" WritesHost
      noteCap "count-notes" ReadsHost ]
    |> List.fold (fun r c -> CapabilityRegistry.register c r |> Result.defaultValue r) CapabilityRegistry.empty

/// The ops' effects: an add stores, a remove deletes.
let private effectsOf (op: NoteOp) : (string * (string * string) list) list =
    match op with
    | AddNote(id, _) -> [ "store-note", [ "id", id ] ]
    | RemoveNote id -> [ "delete-note", [ "id", id ] ]

/// A domain policy that keeps the no-unapproved-write law: only `admin` may write without an
/// approval.
let private writePolicy (actor: string) (_: NoteOp) : PolicyDecision =
    if actor = "admin" then
        PolicyDecision.Allow
    else
        PolicyDecision.NeedsApproval

/// The guarded note surface: the note witness under `writePolicy`, its reducer as the dry run.
let guarded: GuardedSurfaceWitness<NoteState, NoteOp, NoteRej> =
    { Surface = { witness with Decide = writePolicy }
      DryRun = witness.Apply
      EffectsOf = effectsOf }

let actors = [ Human "admin"; Agent("model", "1", "agent"); Human "intern" ]

let privileged (actor: Actor) = Actor.id actor = "admin"

[<Tests>]
let tests =
    testList
        "Policy gate (Phase 318)"
        [ testCase "the four law families are green at the kit's fixtures and the reference domain"
          <| fun _ ->
              allPass "policyLaws" (Conformance.policyLaws 4242 200)
              allPass "keyedCaptureLaws" (Conformance.keyedCaptureLaws 4242 200)
              allPass "writeGateLaws" (Conformance.writeGateLaws nodew idw ConformanceTests.opGen 4242 300)

              allPass
                  "policyLawsAt"
                  (Conformance.policyLawsAt guarded noteRegistry state0 genNoteOp actors privileged 4242 300)

          testCase "a policy that allows an unprivileged write fails the no-unapproved-write law, by name"
          <| fun _ ->
              let permissive =
                  { guarded with
                      Surface =
                          { guarded.Surface with
                              Decide = fun _ _ -> PolicyDecision.Allow } }

              let results =
                  Conformance.policyLawsAt permissive noteRegistry state0 genNoteOp actors privileged 4242 300

              let failed = results |> List.filter (fun r -> not r.Passed) |> List.map _.Law

              Expect.equal failed.Length 1 "exactly one law reddens"
              Expect.stringContains failed.Head "host-writing capability" "the no-unapproved-write law"

          testCase "the join is the most restrictive decision, and the first denial's guidance is the one kept"
          <| fun _ ->
              let first = PolicyDecision.deny "first"
              let second = PolicyDecision.denyWith "second" [ "x" ]
              Expect.equal (PolicyDecision.join first second) first "a tie keeps the left denial"
              Expect.equal (PolicyDecision.join PolicyDecision.NeedsApproval second) second "Deny absorbs"

              Expect.equal
                  (PolicyDecision.all [ PolicyDecision.Allow; PolicyDecision.NeedsApproval; first; second ])
                  first
                  "all: the first denial"

              Expect.equal
                  (PolicyDecision.any [ first; PolicyDecision.NeedsApproval; PolicyDecision.Allow ])
                  PolicyDecision.Allow
                  "any: one permitting policy suffices"

              Expect.equal (PolicyDecision.rank (PolicyDecision.any [])) 2 "the empty disjunction denies"

          testCase "a denied dispatch runs no body, names its gate, and reaches the observer once"
          <| fun _ ->
              let seen = ResizeArray<PolicyDenial<unit, (string * string) list>>()
              let mutable ran = false

              let reg =
                  noteRegistry
                  |> CapabilityRegistry.withGate
                      { Policy = "read-only-session"
                        Decide =
                          fun _ c _ ->
                              if c.Signature.Effect.Host = WritesHost then
                                  PolicyDecision.denyWith "this session may only read" [ "count-notes" ]
                              else
                                  PolicyDecision.Allow }
                  |> CapabilityRegistry.onDenied seen.Add

              let out =
                  CapabilityRegistry.dispatch reg () None "store-note" [ "id", "n9" ] (fun _ () ->
                      ran <- true
                      Ready())

              Expect.equal
                  out
                  (Error(PolicyRefused("read-only-session", "this session may only read", [ "count-notes" ])))
                  "PolicyRefused naming the gate and what it allows"

              Expect.isFalse ran "no body ran"
              Expect.equal seen.Count 1 "the observer was told once"
              Expect.equal seen[0].Id "store-note" "of the invocation it refused"

              Expect.equal
                  (InvokeError.describe (
                      match out with
                      | Error e -> e
                      | Ok _ -> BodyFailed "unreachable"
                  ))
                  "Refused: the policy 'read-only-session' does not allow this: this session may only read. What it allows instead: 'count-notes'."
                  "the sentence a model reads"

              Expect.equal
                  (CapabilityRegistry.dispatch reg () None "count-notes" [ "id", "n1" ] (fun _ () -> Ready 1))
                  (Ok(Ready 1))
                  "a read passes the same gate"

          testCase "a gated registry still equals itself after register then unregister"
          <| fun _ ->
              let reg =
                  noteRegistry
                  |> CapabilityRegistry.withGate
                      { Policy = "p"
                        Decide = fun _ _ _ -> PolicyDecision.Allow }

              Expect.equal
                  (CapabilityRegistry.register (noteCap "extra" Pure) reg
                   |> Result.bind (CapabilityRegistry.unregister "extra"))
                  (Ok reg)
                  "the policy is carried through"

              Expect.notEqual reg noteRegistry "a gate is part of the registry's identity"

          testCase "submitGuarded dry-runs the whole sequence before the first Apply"
          <| fun _ ->
              let applied = ResizeArray<NoteOp>()

              let counting =
                  { guarded with
                      Surface =
                          { guarded.Surface with
                              Apply =
                                  fun op s ->
                                      applied.Add op
                                      witness.Apply op s } }

              match
                  Proposals.submitGuarded
                      counting
                      noteRegistry
                      ()
                      "admin"
                      "t0"
                      None
                      [ AddNote("n2", "b"); RemoveNote "missing" ]
                      Proposals.Queue.empty
                      state0
              with
              | Proposals.SubmitOpRejected(NoSuchNote("missing", _)) ->
                  Expect.isEmpty applied "no Apply ran for a sequence a later op refuses"
              | other -> failtestf "expected the dry run to refuse, got %A" other

              // the plain submit, by contrast, folds Apply op by op
              match
                  Proposals.submit
                      counting.Surface
                      "admin"
                      "t0"
                      None
                      [ AddNote("n2", "b"); RemoveNote "missing" ]
                      Proposals.Queue.empty
                      state0
              with
              | Proposals.SubmitOpRejected _ ->
                  Expect.equal applied.Count 2 "submit reached the refusing op by applying"
              | other -> failtestf "expected a rejection, got %A" other

          testCase "submitGuarded refuses an op invoking an unregistered capability, naming the registered ones"
          <| fun _ ->
              let stray =
                  { guarded with
                      EffectsOf = fun _ -> [ "publish-note", [ "id", "n1" ] ] }

              match
                  Proposals.submitGuarded
                      stray
                      noteRegistry
                      ()
                      "admin"
                      "t0"
                      None
                      [ AddNote("n2", "b") ]
                      Proposals.Queue.empty
                      state0
              with
              | Proposals.SubmitDenied g ->
                  Expect.stringContains g.Message "publish-note" "names the stray capability"
                  Expect.equal g.Alternatives [ "count-notes"; "delete-note"; "store-note" ] "and the registered ones"
              | other -> failtestf "expected a denial, got %A" other

          testCase "an unprivileged author's write parks; approveGuarded applies it for a permitted approver"
          <| fun _ ->
              match
                  Proposals.submitGuarded
                      guarded
                      noteRegistry
                      ()
                      "agent"
                      "t0"
                      None
                      [ AddNote("n2", "b") ]
                      Proposals.Queue.empty
                      state0
              with
              | Proposals.SubmitProposed(q, id) ->
                  let readOnly =
                      noteRegistry
                      |> CapabilityRegistry.withGate
                          { Policy = "read-only"
                            Decide = fun _ _ _ -> PolicyDecision.deny "read only" }

                  match Proposals.approveGuarded guarded readOnly () "admin" "t1" id q state0 with
                  | Error(Proposals.ApprovalDenied(_, g)) -> Expect.equal g.Message "read only" "the approver's gate"
                  | other -> failtestf "expected the approver's registry to deny, got %A" other

                  match Proposals.approveGuarded guarded noteRegistry () "admin" "t1" id q state0 with
                  | Ok(_, s) -> Expect.equal s.Notes [ "n1", "hello"; "n2", "b" ] "applied"
                  | Error e -> failtestf "expected approval, got %A" e
              | other -> failtestf "expected a parked proposal, got %A" other

          testCase "the write gate decides from the footprint, with subtree locking"
          <| fun _ ->
              // doc
              //  ├─ boiler (para)
              //  └─ body (section)
              //      └─ p1 (para)
              let tree =
                  RNode.node
                      "doc"
                      "doc"
                      [ RNode.leaf "boiler" "para" "v"
                        RNode.node "body" "section" [ RNode.leaf "p1" "para" "v" ] ]

              let decide gate op =
                  WriteGate.decide gate (OpScope.plain nodew idw) op tree

              let edit id = UpdateNode(RNode.leaf id "para" "w")

              // deny-list: the locked block, and everything under a locked section
              Expect.equal
                  (decide (WriteGate.lockOnly [ "boiler" ]) (edit "boiler"))
                  (Error(WriteDenial.Locked("boiler", "boiler")))
                  "a locked block"

              Expect.equal
                  (decide (WriteGate.lockOnly [ "body" ]) (edit "p1"))
                  (Error(WriteDenial.Locked("p1", "body")))
                  "a block inside a locked section"

              Expect.equal (decide (WriteGate.lockOnly [ "boiler" ]) (edit "p1")) (Ok()) "an unlocked block"

              // allow-list: a section's body is open, and so is a block inserted into it
              let open' = WriteGate.allowOnly [ "body" ]
              Expect.equal (decide open' (edit "p1")) (Ok()) "inside the allowed section"

              Expect.equal
                  (decide open' (InsertChild("body", RNode.leaf "p2" "para" "v")))
                  (Ok())
                  "a block inserted into the allowed section"

              Expect.equal
                  (decide open' (edit "boiler"))
                  (Error(WriteDenial.NotWritable("boiler", [ "body" ])))
                  "outside it, naming the allow-list"

              Expect.equal
                  (decide open' (MoveNode("p1", "doc")))
                  (Error(WriteDenial.NotWritable("doc", [ "body" ])))
                  "a move out of it writes the destination"

              // a removal destroys the subtree: removing the section of a locked block is refused
              Expect.equal
                  (decide (WriteGate.lockOnly [ "p1" ]) (RemoveNode "body"))
                  (Error(WriteDenial.Locked("p1", "p1")))
                  "a lock protects a block from its ancestor's removal"

              Expect.equal
                  (WriteGate.applyGated
                      (WriteGate.lockOnly [ "boiler" ])
                      Policy.none
                      (OpScope.plain nodew idw)
                      (edit "boiler")
                      tree)
                  (Error(GatedApplyFailure.Denied(WriteDenial.Locked("boiler", "boiler"))))
                  "applyGated refuses before the reducer"

              Expect.equal
                  (WriteGate.targetsOf (OpScope.plain nodew idw) (RemoveNode "body") tree)
                  (Set.ofList [ "body"; "p1" ])
                  "a removal's targets are its destroyed subtree"

          testCase "where no keyed position is declared, the targets are the footprint's writes and a removal's subtree"
          <| fun _ ->
              // Phase 1015 adds the keyed subtrees a rewrite replaces; with none declared nothing is added.
              // The expected set is stated here from the public footprint, over random ops.
              let none: KeyedWitness<RNode, string> =
                  { Surface = "no keyed position"
                    KeyedChildren = fun _ -> []
                    ReplaceKeyedChildren = fun n _ -> n
                    PlaceKeyedChild = fun _ _ -> None
                    IdsUnique = fun t -> Tree.isWellFormed nodew idw t }

              let scopes =
                  [ "plain", OpScope.plain nodew idw
                    "contained", OpScope.contained (fun n -> n.Kind <> "para") nodew idw
                    "keyed, declaring none", OpScope.keyed none (fun _ -> true) nodew idw ]

              let rec expected scope (tree: RNode) op =
                  match op with
                  | Batch inner ->
                      let step (acc, state) o =
                          match state with
                          | None -> acc, None
                          | Some t ->
                              Set.union acc (expected scope t o), Ops.apply Policy.none scope o t |> Result.toOption

                      inner |> List.fold step (Set.empty, Some tree) |> fst
                  | _ ->
                      let fp = Ops.footprint Policy.none scope [ op ]

                      let destroyed =
                          match op with
                          | RemoveNode x ->
                              Tree.tryFind nodew idw x tree
                              |> Option.map (Tree.ids nodew >> Set.ofList)
                              |> Option.defaultValue Set.empty
                          | _ -> Set.empty

                      Set.unionMany [ fp.StructureWrites; fp.ContentWrites; fp.UnknownParentWrites; destroyed ]

              let mutable rng = ConfRng.ofSeed 1015
              let mutable rewrites = 0

              for _ in 1..400 do
                  let tree, r1 = ConformanceTests.opGen.Tree rng
                  let op, r2 = LawKit.genOp nodew idw ConformanceTests.opGen tree r1
                  rng <- r2

                  match op with
                  | UpdateNode _ -> rewrites <- rewrites + 1
                  | _ -> ()

                  for name, scope in scopes do
                      Expect.equal
                          (WriteGate.targetsOf scope op tree)
                          (expected scope tree op)
                          (sprintf "%s: %A" name op)

              Expect.isGreaterThan rewrites 20 "the sample holds rewrites"

          testCase "a paged network query captures each page under its own key and replays it exactly"
          <| fun _ ->
              let q: Query =
                  { Id = "feed"
                    Params = []
                    ResultSchema = [ Field.create "n" IntType ]
                    Effect =
                      { Effect.pureDeterministic with
                          Determinism = Effect.network }
                    Source = Ref "feed"
                    TimeoutMs = None
                    PageSize = PositiveInt.tryCreate 1
                    Where = []
                    OrderBy = [] }

              let reg =
                  QueryRegistry.register q QueryRegistry.empty
                  |> Result.defaultValue QueryRegistry.empty

              let page (n: int) : QueryResult =
                  { Rows = { Schema = []; Columns = [] }
                    PageNum = n
                    TotalRowCount = None
                    NextPageToken = Some(string (n + 1)) }

              let hashFn = OpStream.defaultHash
              let enc = QueryCodec.encodeResult

              let c1 =
                  QueryRegistry.dispatchPageCaptured hashFn enc reg () None "feed" [] None (fun _ _ -> Ready(page 1)) []

              let c2 =
                  QueryRegistry.dispatchPageCaptured
                      hashFn
                      enc
                      reg
                      ()
                      None
                      "feed"
                      []
                      (Some "2")
                      (fun _ _ -> Ready(page 2))
                      c1.Journal

              let j2 = c2.Journal

              Expect.equal (c1.Outcome, c2.Outcome) (Ok(Ready(page 1)), Ok(Ready(page 2))) "live pages"
              Expect.isTrue (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn j2) "the journal verifies"

              // replay page two FIRST: keyed, not positional
              let live _ _ = Ready(page 99)

              let second =
                  QueryRegistry.dispatchReplayed
                      QueryCodec.decodeResult
                      reg
                      ()
                      None
                      "feed"
                      []
                      (Some "2")
                      live
                      Map.empty
                      j2

              Expect.equal second.Outcome (Ok(Ready(page 2))) "page two replays from its own capture"

              let first =
                  QueryRegistry.dispatchReplayed
                      QueryCodec.decodeResult
                      reg
                      ()
                      None
                      "feed"
                      []
                      None
                      live
                      second.Cursor
                      j2

              Expect.equal first.Outcome (Ok(Ready(page 1))) "and page one from its own"

              let never =
                  QueryRegistry.dispatchReplayed
                      QueryCodec.decodeResult
                      reg
                      ()
                      None
                      "feed"
                      []
                      (Some "3")
                      live
                      Map.empty
                      j2

              Expect.equal
                  never.Outcome
                  (Error(
                      ReplayFailure.Unanswered(
                          KeyedCaptureFault.NoCapture(Query.invocationKeyPage (QuerySeamLaws.admitted q) [] (Some "3"))
                      )
                  ))
                  "a page never captured refuses rather than fetching"

              Expect.equal never.Cursor Map.empty "and consumes nothing"

          testCase "a pending invocation leaves its attempt open, and settles later"
          <| fun _ ->
              let hashFn = OpStream.defaultHash
              let enc (v: int) = string v

              let captured =
                  KeyedCapture.captureEffectKeyed
                      StreamConfig.canonical
                      hashFn
                      enc
                      "network"
                      "k"
                      "k()"
                      (fun () -> None)
                      []

              let occ, j = captured.Occurrence, captured.Journal

              Expect.equal (captured.Answer, occ, List.length j) (None, 0, 1) "only the attempt is journalled"

              Expect.isTrue
                  (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn j)
                  "an open attempt verifies"

              match KeyedCapture.settleEffectKeyed StreamConfig.canonical hashFn enc "k" occ (Error "timed out") j with
              | Ok settled ->
                  Expect.isTrue
                      (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn settled)
                      "the settled journal verifies"

                  Expect.equal
                      (KeyedCapture.replayEffectKeyed
                          (fun s -> Ok(int s))
                          "network"
                          "k"
                          "k()"
                          (fun () -> Some(Ok 0))
                          Map.empty
                          settled)
                      (Ok(Some(Error "timed out"), Map.ofList [ "k", 1 ]))
                      "the failure replays as the same failure"
              | Error f -> failtestf "settle refused: %A" f

          // Phase 496 — this input reached a `failwithf "unreachable"` in `captureEffectKeyedWith`:
          // a settlement at the occurrence the next attempt takes, with no attempt before it.
          testCase "capturing over a journal whose pairing already fails is total, and still fails verification"
          <| fun _ ->
              let hashFn = OpStream.defaultHash
              let enc (v: int) = string v

              let settledOnce =
                  (KeyedCapture.captureEffectKeyed
                      StreamConfig.canonical
                      hashFn
                      enc
                      "network"
                      "k"
                      "k()"
                      (fun () -> Some(Ok 1))
                      [])
                      .Journal

              // drop the attempt: the settlement at occurrence 0 is now an orphan
              let orphaned =
                  settledOnce |> List.filter (fun c -> c.Phase <> CapturePhase.Attempted)

              Expect.isFalse
                  (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn orphaned)
                  "the input is malformed"

              let captured =
                  KeyedCapture.captureEffectKeyed
                      StreamConfig.canonical
                      hashFn
                      enc
                      "network"
                      "k"
                      "k()"
                      (fun () -> Some(Ok 2))
                      orphaned

              Expect.equal (captured.Answer, captured.Occurrence) (Some(Ok 2), 0) "the live answer, at occurrence 0"

              Expect.equal
                  (captured.Journal |> List.skip (List.length orphaned) |> List.map _.Phase)
                  [ CapturePhase.Attempted; CapturePhase.Completed ]
                  "the attempt and its settlement are journalled"

              Expect.isFalse
                  (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn captured.Journal)
                  "and the malformation is still reported"

              let occ, attempted =
                  KeyedCapture.beginEffectKeyed StreamConfig.canonical hashFn "network" "k" "k()" orphaned

              Expect.equal
                  (KeyedCapture.settleEffectKeyed StreamConfig.canonical hashFn enc "k" occ (Ok 2) attempted)
                  (Error(KeyedCaptureFault.AlreadySettled("k", 0)))
                  "the two-step form refuses the same input on its typed channel" ]

// ---- Phase 825 (D325): the keyed journal binds the invocation, not its key ----------------------
//
// An invocation key ends in a 32-bit hash, so a second invocation with the first one's key is found in
// under a second. The pairs below were found that way, by a meet in the middle over the key's
// pre-image, and each is asserted to share its key before anything is read from it.

let private okOr825 (r: Result<'T, 'E>) : 'T =
    match r with
    | Ok v -> v
    | Error e -> failwithf "%A" e

let private lookupReg825: CapabilityRegistry<unit> =
    let c = noteCap "lookup" ReadsHost

    CapabilityRegistry.register
        { c with
            Signature =
                { c.Signature with
                    Holes =
                        [ { Addr = "q"
                            Name = "q"
                            Kind = ValueHole AnyString
                            Required = true } ]
                    Effect =
                        { Effect.pureDeterministic with
                            Determinism = Effect.network } } }
        CapabilityRegistry.empty
    |> okOr825

let private keyOf825 (q: string) =
    Capability.invocationKey (CapabilityRegistry.tryFind "lookup" lookupReg825 |> Option.get) [ "q", q ]

let private asJson825 (s: string) = JsonString.quote s

let private ofJson825 (s: string) : Result<string, string> =
    Jsonl.unquote s |> Result.mapError (sprintf "%A")

let private capture825 (q: string) (answer: Deferred<string>) (journal: KeyedCapture list) =
    CapabilityRegistry.dispatchCaptured
        OpStream.defaultHash
        asJson825
        lookupReg825
        ()
        None
        "lookup"
        [ "q", q ]
        (fun _ () -> answer)
        journal

let private replay825 (q: string) (cursor: Map<string, int>) (journal: KeyedCapture list) =
    CapabilityRegistry.dispatchReplayed
        ofJson825
        lookupReg825
        ()
        None
        "lookup"
        [ "q", q ]
        (fun _ () -> Ready "live")
        cursor
        journal

/// Every unit an unpaired low surrogate, so both strings encode to the same replacement bytes. Built from
/// the units: a literal holding one is not kept by the compiler.
let private illFormed825 (units: int list) : string =
    System.String(units |> List.map char |> List.toArray)

let private feedReg825: QueryRegistry<unit> =
    let q: Query =
        { Id = "feed"
          Params = []
          ResultSchema = [ Field.create "n" IntType ]
          Effect =
            { Effect.pureDeterministic with
                Determinism = Effect.network }
          Source = Ref "feed"
          TimeoutMs = None
          PageSize = PositiveInt.tryCreate 1
          Where = []
          OrderBy = [] }

    let look =
        { q with
            Id = "lookup"
            Params =
                [ { Name = "q"
                    Type = StringType
                    Required = true } ]
            PageSize = None }

    QueryRegistry.register q QueryRegistry.empty
    |> Result.bind (QueryRegistry.register look)
    |> okOr825

let private rows825 (n: int) : QueryResult =
    { Rows = { Schema = []; Columns = [] }
      PageNum = n
      TotalRowCount = None
      NextPageToken = None }

let private pageCapture825 (id: string) args token answer journal =
    QueryRegistry.dispatchPageCaptured
        OpStream.defaultHash
        QueryCodec.encodeResult
        feedReg825
        ()
        None
        id
        args
        token
        (fun _ _ -> answer)
        journal

let private pageReplay825 (id: string) args token journal =
    QueryRegistry.dispatchReplayed
        QueryCodec.decodeResult
        feedReg825
        ()
        None
        id
        args
        token
        (fun _ _ -> Ready(rows825 99))
        Map.empty
        journal

let private isUnanswered825 (r: Result<Deferred<'v>, ReplayFailure<'e>>) =
    match r with
    | Error(ReplayFailure.Unanswered(KeyedCaptureFault.IdentityMismatch _)) -> true
    | _ -> false

/// Two captured dispatches of `lookup` at `account-alice`, as version 0.49.2 wrote them.
let private journalBefore825 =
    [ "{\"capture\":\"keyed\",\"seq\":0,\"key\":\"lookup#4359b30a\",\"occ\":0,\"det\":\"network\",\"phase\":\"attempted\",\"value\":null,\"prevHash\":\"\",\"hash\":\"797ffb2c\"}"
      "{\"capture\":\"keyed\",\"seq\":1,\"key\":\"lookup#4359b30a\",\"occ\":0,\"det\":\"network\",\"phase\":\"completed\",\"value\":\"alice-balance-1000\",\"prevHash\":\"797ffb2c\",\"hash\":\"0519cd4c\"}"
      "{\"capture\":\"keyed\",\"seq\":2,\"key\":\"lookup#4359b30a\",\"occ\":1,\"det\":\"network\",\"phase\":\"attempted\",\"value\":null,\"prevHash\":\"0519cd4c\",\"hash\":\"4c314558\"}"
      "{\"capture\":\"keyed\",\"seq\":3,\"key\":\"lookup#4359b30a\",\"occ\":1,\"det\":\"network\",\"phase\":\"completed\",\"value\":\"alice-balance-900\",\"prevHash\":\"4c314558\",\"hash\":\"c5113648\"}" ]
    |> String.concat "\n"

[<Tests>]
let bindingTests825 =
    testList
        "Phase 825 - the keyed journal binds the invocation"
        [ testCase "a capability invocation is not answered with a colliding invocation's capture"
          <| fun _ ->
              Expect.equal (keyOf825 "acct-h7UbhB") (keyOf825 "account-alice") "one key"
              let j = (capture825 "account-alice" (Ready "alice-balance-1000") []).Journal

              Expect.equal
                  (replay825 "account-alice" Map.empty j).Outcome
                  (Ok(Ready "alice-balance-1000"))
                  "the captured invocation replays"

              let other = (replay825 "acct-h7UbhB" Map.empty j).Outcome
              Expect.isTrue (isUnanswered825 other) (sprintf "the colliding one is refused, got %A" other)

          testCase "a journal written before an attempt carried an identity verifies, replays and extends as it did"
          <| fun _ ->
              let old = KeyedCapture.ofJsonl journalBefore825 |> okOr825
              Expect.equal (KeyedCapture.toJsonl old) journalBefore825 "it writes back byte for byte"

              let verifies j =
                  KeyedCapture.verifyKeyedCaptures StreamConfig.canonical OpStream.defaultHash j

              Expect.isTrue (verifies old) "it verifies"
              let first = replay825 "account-alice" Map.empty old
              Expect.equal first.Outcome (Ok(Ready "alice-balance-1000")) "the first call"
              let second = replay825 "account-alice" first.Cursor old
              Expect.equal second.Outcome (Ok(Ready "alice-balance-900")) "the second call"

              // Nothing in the record says whose it is, so a colliding invocation is answered as before.
              Expect.equal
                  (replay825 "acct-h7UbhB" Map.empty old).Outcome
                  (Ok(Ready "alice-balance-1000"))
                  "a record with no identity is not checked"

              // A session that goes on in the same journal binds what it records from here.
              let extended = (capture825 "account-alice" (Ready "alice-balance-800") old).Journal
              Expect.isTrue (verifies extended) "the extended journal verifies"
              let third = replay825 "account-alice" second.Cursor extended
              Expect.equal third.Outcome (Ok(Ready "alice-balance-800")) "the third call"

              Expect.isTrue
                  (isUnanswered825 (replay825 "acct-h7UbhB" second.Cursor extended).Outcome)
                  "and the new record is checked"

          testCase "two invocations sharing a key replay in the order recorded, and a refusal moves no cursor"
          <| fun _ ->
              let j =
                  (capture825 "acct-h7UbhB" (Ready "b") (capture825 "account-alice" (Ready "a") []).Journal).Journal

              let a = replay825 "account-alice" Map.empty j
              let b = replay825 "acct-h7UbhB" a.Cursor j
              Expect.equal (a.Outcome, b.Outcome) (Ok(Ready "a"), Ok(Ready "b")) "in order"
              let early = replay825 "acct-h7UbhB" Map.empty j
              Expect.isTrue (isUnanswered825 early.Outcome) "out of order"
              Expect.equal early.Cursor Map.empty "the cursor stands"

          testCase "the label is judged before the identity, and an identity that is no JSON string is undecodable"
          <| fun _ ->
              let j = (capture825 "account-alice" (Ready "a") []).Journal

              let replay det invocation j =
                  KeyedCapture.replayEffectKeyed
                      ofJson825
                      det
                      (keyOf825 "account-alice")
                      invocation
                      (fun () -> None)
                      Map.empty
                      j

              Expect.equal
                  (replay "clock" "another" j)
                  (Error(KeyedCaptureFault.LabelMismatch(keyOf825 "account-alice", "clock", "network")))
                  "the label first"

              let bent = j |> List.map (fun c -> if c.Seq = 0 then { c with Value = "7" } else c)

              match replay "network" "another" bent with
              | Error(KeyedCaptureFault.Undecodable _) -> ()
              | other -> failtestf "an attempt whose value is 7 answered %A" other

          testCase "the journal holds the invocation's digest and none of its arguments"
          <| fun _ ->
              let c = CapabilityRegistry.tryFind "lookup" lookupReg825 |> Option.get
              let j = (capture825 "account-alice" Pending []).Journal

              Expect.equal
                  (j |> List.map _.Value)
                  [ asJson825 (Hash.sha256Hex (Capability.invocationPreimage c [ "q", "account-alice" ])) ]
                  "the SHA-256 of the pre-image"

              Expect.isFalse ((KeyedCapture.toJsonl j).Contains "account-alice") "the argument is not in the journal"

          testCase "two ill-formed arguments with one key and one UTF-8 replacement are still two invocations"
          <| fun _ ->
              let a = illFormed825 [ 0xDC00; 0xDC00; 0xDC00; 0xDC00 ]
              let b = illFormed825 [ 0xDFBA; 0xDCE1; 0xDC00; 0xDD5B ]
              Expect.equal (keyOf825 b) (keyOf825 a) "one key"
              Expect.equal (Hash.sha256Hex b) (Hash.sha256Hex a) "one digest of the replacement bytes"
              let j = (capture825 a (Ready "a") []).Journal
              Expect.equal (replay825 a Map.empty j).Outcome (Ok(Ready "a")) "the captured invocation replays"
              let other = (replay825 b Map.empty j).Outcome
              Expect.isTrue (isUnanswered825 other) (sprintf "the colliding one is refused, got %A" other)

          testCase "a query and a page of one are not answered with a colliding invocation's capture"
          <| fun _ ->
              let feed = QueryRegistry.tryFind "feed" feedReg825 |> Option.get
              let look = QueryRegistry.tryFind "lookup" feedReg825 |> Option.get
              let alice, other = [ "q", Str "account-alice" ], [ "q", Str "acct-009mAe" ]

              Expect.equal (Query.invocationKey look other) (Query.invocationKey look alice) "one query key"

              Expect.equal
                  (Query.invocationKeyPage feed [] (Some "page-BIZhUJ"))
                  (Query.invocationKeyPage feed [] (Some "page-2"))
                  "one page key"

              let q = (pageCapture825 "lookup" alice None (Ready(rows825 1)) []).Journal
              Expect.equal (pageReplay825 "lookup" alice None q).Outcome (Ok(Ready(rows825 1))) "the query replays"
              let r = (pageReplay825 "lookup" other None q).Outcome
              Expect.isTrue (isUnanswered825 r) (sprintf "the colliding read is refused, got %A" r)

              let p = (pageCapture825 "feed" [] (Some "page-2") (Ready(rows825 2)) []).Journal

              Expect.equal (pageReplay825 "feed" [] (Some "page-2") p).Outcome (Ok(Ready(rows825 2))) "the page replays"

              let r = (pageReplay825 "feed" [] (Some "page-BIZhUJ") p).Outcome
              Expect.isTrue (isUnanswered825 r) (sprintf "the colliding page is refused, got %A" r)

          testCase "a pending query capture is not settled with a colliding invocation's answer"
          <| fun _ ->
              let feed = QueryRegistry.tryFind "feed" feedReg825 |> Option.get
              let pending = pageCapture825 "feed" [] (Some "page-2") Pending []

              let settle token =
                  QueryRegistry.settleCaptured
                      OpStream.defaultHash
                      QueryCodec.encodeResult
                      feed
                      []
                      token
                      pending.Ticket.Value
                      (Ok(rows825 2))
                      pending.Journal

              Expect.isOk (settle (Some "page-2")) "the page the ticket was issued for settles"
              Expect.isError (settle (Some "page-BIZhUJ")) "the colliding page does not" ]
