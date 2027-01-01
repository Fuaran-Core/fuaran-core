namespace Fuaran.Core

/// The Phase 318 gates: the policy gate, the write gate and the keyed capture journal — `SeamLaws`
/// until the Phase 388 split along its banners.
module internal PolicySeamLaws =
    // ---- the state-aware guarded witness (Phase 643) ----

    /// The reference domain's operations: a note list keyed by string id, whose operations apply in
    /// every state and invoke different capabilities in different states. `Put` writes a note,
    /// replacing one of the same id, and is refused for an empty text; `Drop` removes a note and does
    /// nothing for an id the list does not hold.
    type private NoteStep =
        | Put of id: string * text: string
        | Drop of id: string

    /// The guarded-surface laws of Phase 643, over the kit's own note-list reference domain: the
    /// state-aware form decides as the present form wherever effects do not depend on the state, a
    /// sequence is applied, parked or refused whole, nothing is applied when an invocation is denied,
    /// an approval by the author is refused, a sequence whose effects changed between submission and
    /// approval is refused as stale, and an approval answers a grant for exactly each invocation it
    /// covered, which the gate then runs.
    let private stateAwareLaws (runner: LawKit.Runner) (iterations: int) : LawResult list =
        let lifted =
            LawKit.LawCell
                "over StateAwareGuardedWitness.ofGuarded the state-aware form decides every op as the present form does, in every state, and every sequence whose dry run passes as submitGuarded does; where it does not, both refuse"

        let whole =
            LawKit.LawCell
                "submitGuardedIn applies a sequence whole, parks it whole with each op's invocations at the state the dry run reaches it in, or refuses it whole with nothing applied"

        let noneOnDeny =
            LawKit.LawCell
                "a sequence one of whose invocations, at the state its op would be applied to, is denied is refused SubmitDenied and nothing is applied"

        let byAuthor =
            LawKit.LawCell "approveGuardedIn by the proposal's author is refused SelfApproval and nothing is applied"

        let stale =
            LawKit.LawCell
                "approveGuardedIn refuses a proposal as StaleEffects exactly when an op's invocations at the approval's state differ from the ones it was submitted with, naming the first such op"

        let granted =
            LawKit.LawCell
                "an approval through approveGuardedIn answers the grant for exactly each invocation it covered, in order, and each dispatches through the gate with its grant"

        let holds (id: string) (s: (string * string) list) = s |> List.exists (fun (k, _) -> k = id)

        let apply (op: NoteStep) (s: (string * string) list) : Result<(string * string) list, string> =
            match op with
            | Put(id, "") -> Error("an empty note for " + id)
            | Put(id, text) when holds id s -> Ok(s |> List.map (fun (k, v) -> if k = id then k, text else k, v))
            | Put(id, text) -> Ok(s @ [ id, text ])
            | Drop id -> Ok(s |> List.filter (fun (k, _) -> k <> id))

        let effectsAt (op: NoteStep) (s: (string * string) list) =
            match op with
            | Put(id, _) when holds id s -> [ "overwrite-note", [ "id", id ] ]
            | Put(id, _) -> [ "store-note", [ "id", id ] ]
            | Drop id when holds id s -> [ "delete-note", [ "id", id ] ]
            | Drop _ -> []

        let noteCap (id: string) : Capability =
            Capability.create
                id
                { Name = id
                  Holes =
                    [ { Addr = "id"
                        Name = "id"
                        Kind = ValueHole AnyString
                        Required = true } ]
                  Effect = Effect.pureDeterministic }
                BuildTime
                (Returns.Value AnyString)

        // Storing is allowed, overwriting and deleting wait on an approval, and the note `z` is never
        // deleted: the three decisions, each reached by a state-dependent invocation.
        let registry: CapabilityRegistry<unit> =
            [ noteCap "store-note"; noteCap "overwrite-note"; noteCap "delete-note" ]
            |> List.fold (fun r c -> CapabilityRegistry.register c r |> Result.defaultValue r) CapabilityRegistry.empty
            |> CapabilityRegistry.withGate
                { Policy = "notes"
                  Decide =
                    fun () c args ->
                        match c.Id with
                        | "store-note" -> PolicyDecision.Allow
                        | "delete-note" when List.contains ("id", "z") args -> PolicyDecision.deny "z is kept"
                        | _ -> PolicyDecision.NeedsApproval }

        let mutable applied = 0

        let surface: AiSurfaceWitness<(string * string) list, NoteStep, string> =
            { ReadTools = []
              OpKinds = []
              KindOfOp =
                function
                | Put _ -> "put"
                | Drop _ -> "drop"
              Patterns = []
              Decide = fun _ _ -> PolicyDecision.Allow
              Apply =
                fun op s ->
                    applied <- applied + 1
                    apply op s
              Explain = fun m -> { Message = m; Alternatives = [] } }

        let stateAware: StateAwareGuardedWitness<(string * string) list, NoteStep, string> =
            { Surface = surface
              DryRun = apply
              EffectsOf = effectsAt }

        // The present witness can only answer from the op: it reports what the op invokes in the
        // state where it invokes the most, so its lift is a domain whose effects ignore the state.
        let present: GuardedSurfaceWitness<(string * string) list, NoteStep, string> =
            { Surface = surface
              DryRun = apply
              EffectsOf =
                function
                | Put(id, _) -> [ "store-note", [ "id", id ] ]
                | Drop id -> [ "delete-note", [ "id", id ] ] }

        let liftedW = StateAwareGuardedWitness.ofGuarded present

        let ids = [ "a"; "b"; "z" ]

        let states =
            [ []
              [ "a", "1" ]
              [ "a", "1"; "b", "2" ]
              [ "z", "9" ]
              [ "b", "2"; "z", "9" ] ]

        let genOp (rng: LawKit.Draws) : NoteStep =
            let id = rng.Choose ids

            match rng.IntBelow 5 with
            | 0 -> Put(id, "")
            | 1
            | 2 -> Put(id, "x" + string (rng.IntBelow 3))
            | _ -> Drop id

        /// Each op beside the state the dry run reaches it in, up to and including the first refused.
        let walk (ops: NoteStep list) (s0: (string * string) list) =
            let rec go acc s rest =
                match rest with
                | [] -> List.rev acc, true
                | op :: tail ->
                    match apply op s with
                    | Ok next -> go ((op, s) :: acc) next tail
                    | Error _ -> List.rev ((op, s) :: acc), false

            go [] s0 ops

        let submitIn w ops s =
            Proposals.submitGuardedIn w registry () "agent" "t0" None ops Proposals.Queue.empty s

        let outcomeClass (o: Proposals.SubmitOutcome<_, _, _>) =
            match o with
            | Proposals.SubmitApplied _ -> 0
            | Proposals.SubmitProposed _ -> 1
            | Proposals.SubmitDenied _
            | Proposals.SubmitOpRejected _ -> 2

        LawKit.run (runner.Fork 643) iterations (fun rng _ at ->
            let ops = List.init (1 + rng.IntBelow 3) (fun _ -> genOp rng)
            let s0 = rng.Choose states
            let walked, passes = walk ops s0

            // ---- the lift ----
            let perOp =
                ops
                |> List.forall (fun op ->
                    states
                    |> List.forall (fun s ->
                        Proposals.decideGuardedIn liftedW registry () "agent" op s = Proposals.decideGuarded
                            present
                            registry
                            ()
                            "agent"
                            op))

            let viaLift = submitIn liftedW ops s0

            let viaPresent =
                Proposals.submitGuarded present registry () "agent" "t0" None ops Proposals.Queue.empty s0

            let sameOutcome =
                match viaLift, viaPresent with
                | Proposals.SubmitApplied a, Proposals.SubmitApplied b -> a = b
                | Proposals.SubmitProposed(q, i), Proposals.SubmitProposed(q0, i0) ->
                    i = i0
                    && (q.Proposals |> List.collect (fun p -> p.Ops |> List.map _.Op)) = (q0.Proposals
                                                                                          |> List.collect _.Ops)
                | Proposals.SubmitDenied g, Proposals.SubmitDenied g0 -> g = g0
                | Proposals.SubmitOpRejected r, Proposals.SubmitOpRejected r0 -> r = r0
                | _ -> false

            lifted.Check(
                perOp
                && (if passes then
                        sameOutcome
                    else
                        outcomeClass viaLift = 2 && outcomeClass viaPresent = 2),
                fun () -> at (sprintf "%A at %A: the lift gave %A, the present form %A" ops s0 viaLift viaPresent)
            )

            // ---- whole, and nothing applied on a denial ----
            applied <- 0
            let outcome = submitIn stateAware ops s0
            let appliedNow = applied

            let denied =
                walked
                |> List.exists (fun (op, s) ->
                    match Proposals.decideGuardedIn stateAware registry () "agent" op s with
                    | PolicyDecision.Deny _ -> true
                    | _ -> false)

            let expectedFinal =
                ops |> List.fold (fun acc op -> acc |> Result.bind (apply op)) (Ok s0)

            let wholeHolds =
                match outcome with
                | Proposals.SubmitApplied next -> passes && Ok next = expectedFinal && appliedNow = ops.Length
                | Proposals.SubmitProposed(q, i) ->
                    passes
                    && appliedNow = 0
                    && (q.Proposals
                        |> List.map (fun p -> p.Id, p.Ops |> List.map (fun st -> st.Op, st.Invocations))) = [ i,
                                                                                                              walked
                                                                                                              |> List.map
                                                                                                                  (fun
                                                                                                                      (op,
                                                                                                                       s) ->
                                                                                                                      op,
                                                                                                                      effectsAt
                                                                                                                          op
                                                                                                                          s) ]
                | Proposals.SubmitDenied _
                | Proposals.SubmitOpRejected _ -> appliedNow = 0

            whole.Check(wholeHolds, fun () -> at (sprintf "%A at %A: %A after %d applies" ops s0 outcome appliedNow))

            if denied then
                noneOnDeny.Check(
                    (match outcome with
                     | Proposals.SubmitDenied _ -> true
                     | _ -> false)
                    && appliedNow = 0,
                    fun () -> at (sprintf "%A at %A holds a denied invocation and gave %A" ops s0 outcome)
                )

            // ---- approval: built so every arm is reached every iteration ----
            // Parked at a state without `a` and with `b`: the put stores `a`, the drop deletes `b`.
            // Approved at a drawn state: stale exactly where the walk's invocations differ.
            let s1 = [ "b", "2" ]
            let built = [ Put("a", "x"); Drop "b" ]

            match submitIn stateAware built s1 with
            | Proposals.SubmitProposed(q, pid) ->
                applied <- 0

                let bySelf = Proposals.approveGuardedIn stateAware registry () "agent" "t1" pid q s1

                byAuthor.Check(
                    (match bySelf with
                     | Error(Proposals.StagedApprovalFailure.Refused(Proposals.SelfApproval(i, "agent"))) -> i = pid
                     | _ -> false)
                    && applied = 0,
                    fun () -> at (sprintf "the author's own approval gave %A" bySelf)
                )

                let sa = rng.Choose(s1 :: states)
                let staged = (q.Proposals |> List.find (fun p -> p.Id = pid)).Ops
                let walkedAt, _ = walk built sa

                let firstChanged =
                    List.zip (List.truncate walkedAt.Length staged) walkedAt
                    |> List.indexed
                    |> List.tryPick (fun (i, (st, (op, s))) ->
                        if effectsAt op s = st.Invocations then
                            None
                        else
                            Some(i, st.Invocations, effectsAt op s))

                applied <- 0

                let approval =
                    Proposals.approveGuardedIn stateAware registry () "approver" "t1" pid q sa

                stale.Check(
                    (match approval, firstChanged with
                     | Error(Proposals.StagedApprovalFailure.StaleEffects(i, k, submitted, now)), Some(k0, s0', n0) ->
                         i = pid && k = k0 && submitted = s0' && now = n0 && applied = 0
                     | Error(Proposals.StagedApprovalFailure.StaleEffects _), None -> false
                     | _, Some _ -> false
                     | _, None -> true),
                    fun () -> at (sprintf "approval at %A gave %A (first changed op: %A)" sa approval firstChanged)
                )

                match approval with
                | Ok approved ->
                    let grants = approved.Grants
                    let covered = staged |> List.collect _.Invocations

                    let dispatched =
                        List.zip covered grants
                        |> List.forall (fun ((cid, args), g) ->
                            CapabilityRegistry.dispatch registry () (Some g) cid args (fun _ () -> Ready()) = Ok(
                                Ready()
                            ))

                    granted.Check(
                        grants.Length = covered.Length
                        && grants = (covered |> List.map (fun (cid, args) -> Capability.grant (noteCap cid) args))
                        && dispatched,
                        fun () -> at (sprintf "approval at %A answered %A for %A" sa grants covered)
                    )
                | Error _ -> ()
            | other -> byAuthor.Check(false, fun () -> at (sprintf "the built sequence was not parked: %A" other)))

        LawKit.results [ lifted; whole; noneOnDeny; byAuthor; stale; granted ]

    // ---- the policy gate (Phase 318) ----

    /// The policy-gate laws (Phase 318). Self-contained: it builds its own capabilities, queries and
    /// gates from the seed, and over a seed-replayable sample certifies:
    ///
    ///  - **the join is a lattice on the decisions' rank** — `join` is the maximum of `Allow <
    ///    NeedsApproval < Deny`, commutative up to which denial is kept, associative, idempotent,
    ///    with `Allow` its identity and `Deny` absorbing, and MONOTONE: raising either argument never
    ///    lowers the result; `all` is the join's fold and `any` the meet's, the empty `any` a denial;
    ///  - **the gate runs after validation and before the body** — on all three registries, an
    ///    invocation a gate denies is `PolicyRefused` naming that gate (`QueryPolicyRefused` on the
    ///    query seam), one it parks is `ApprovalRequired`, and in neither case does the body run; an
    ///    invocation whose arguments do not validate is refused by validation before any gate;
    ///  - **every policy refusal reaches every observer, once** — and nothing else does;
    ///  - **a gate only tightens** — `decide` after `withGate` is never less restrictive than before,
    ///    a union refuses whatever either side's policy refused, and `restrict` keeps the policy;
    ///  - **`decide` agrees with `dispatch`** — the body runs exactly when `decide` answers `Allow`;
    ///  - **one registry decides per context** (Phase 638) — a gate that reads the decision context
    ///    answers `Allow` under one context and its own verdict under another, through one registry;
    ///    `CapabilityRegistry.under` fixes a context and decides as the registry does under it; and a
    ///    gate lifted by `PolicyGate.ignoringContext` decides the same under every context;
    ///  - **a grant lifts exactly its own approval** (Phase 638) — a `NeedsApproval` dispatches with
    ///    the grant for exactly its invocation, and with none, a grant for other arguments or a
    ///    grant for another capability it does not; a `Deny` is lifted by no grant; an `Allow` is
    ///    unchanged by any; an unregistered id is refused whatever is presented; and the decision
    ///    is the same on every asking.
    ///  - **the named decision is the refusal dispatch makes** (Phase 650) — on the capability and
    ///    query registries, over two gates, under both contexts and every grant, and for a registered,
    ///    an unregistered and an invalid call: where `decideNamed` answers the seam's refusal dispatch
    ///    answers it, a `Deny` is `PolicyRefused` naming the deciding gate, a `NeedsApproval`
    ///    `ApprovalRequired` naming it, and an `Allow` reaches the performer exactly once; its
    ///    decision is `decide`'s; and the read tells no observer.
    ///  - **the state-aware guarded witness** (Phase 643) — over the kit's note-list reference
    ///    domain, whose operations invoke different capabilities in different states: the six laws
    ///    of `stateAwareLaws`.
    let policyLaws (runner: LawKit.Runner) (iterations: int) : LawResult list =
        let lattice =
            LawKit.LawCell
                "join is the rank maximum, commutative up to the kept denial, associative, idempotent, with Allow its identity, Deny absorbing, and monotone; all and any fold join and meet"

        let beforeBody =
            LawKit.LawCell
                "on all three registries a denied invocation is PolicyRefused naming its gate and a parked one ApprovalRequired, after validation and before the body, which never runs"

        let observed =
            LawKit.LawCell "every policy refusal reaches every observer exactly once, and no other outcome reaches any"

        let tightens =
            LawKit.LawCell
                "withGate never lowers decide's rank, a union refuses what either side refused, and restrict, register and unregister carry the policy through equality"

        let agrees = LawKit.LawCell "the body runs exactly when decide answers Allow"

        let namedDecision =
            LawKit.LawCell
                "the named decision is the refusal dispatch makes: on the capability and query registries, under each context and grant, decideNamed's Deny is PolicyRefused naming its gate, its NeedsApproval ApprovalRequired naming its gate, its refusal dispatch's own, and an Allow reaches the performer once; the read tells no observer"

        let contexts =
            LawKit.LawCell
                "one registry decides per context: a context-reading gate allows under one context and gives its verdict under another, under fixes a context, and ignoringContext decides alike under every context"

        let grants =
            LawKit.LawCell
                "a grant lifts exactly its own approval: NeedsApproval dispatches only with the grant for its invocation, Deny is lifted by none, Allow is unchanged by any, an unregistered id is refused whatever is presented, and the decision is a function of its inputs"

        let pipelineAdmits =
            LawKit.LawCell
                "a pipeline evaluated over either registry's lookup admits each Invoke through the registry's policy: a denied one is PipelineEvalError.EvalPolicyRefused naming its gate, a parked one PipelineEvalError.EvalPolicyRefused with ApprovalRequired, observers told, and its body never runs"

        let decisions =
            [ PolicyDecision.Allow
              PolicyDecision.NeedsApproval
              PolicyDecision.deny "first"
              PolicyDecision.denyWith "second" [ "x" ] ]

        let rank = PolicyDecision.rank

        let capOf (id: string) : Capability =
            Capability.create
                id
                { Name = id
                  Holes =
                    [ { Addr = "n"
                        Name = "n"
                        Kind = ValueHole(IntRange(0, 9))
                        Required = true } ]
                  Effect = Effect.pureDeterministic }
                BuildTime
                (Returns.Value(IntRange(0, 9)))

        let queryOf (id: string) : Query =
            { Id = id
              Params =
                [ { Name = "n"
                    Type = IntType
                    Required = true } ]
              ResultSchema = [ Field.create "n" IntType ]
              Effect = Effect.pureDeterministic
              Source = Ref id
              TimeoutMs = None
              PageSize = None
              Where = []
              OrderBy = [] }

        let ids = [ "a"; "b"; "c" ]

        let build (add: 'x -> 'r -> Result<'r, 'e>) (empty: 'r) (xs: 'x list) : 'r =
            xs |> List.fold (fun r x -> add x r |> Result.defaultValue r) empty

        let emptyResult: QueryResult =
            { Rows = { Schema = []; Columns = [] }
              PageNum = 0
              TotalRowCount = None
              NextPageToken = None }

        LawKit.run (runner.Fork 318) iterations (fun rng _ at ->
            // ---- the lattice, over a drawn triple ----
            let a = rng.Choose decisions
            let b = rng.Choose decisions
            let c = rng.Choose decisions
            let j = PolicyDecision.join

            // monotone: a <= a' (by rank) implies join a c <= join a' c, both arguments
            let a' = rng.Choose decisions

            let monotoneHolds =
                rank a > rank a'
                || (rank (j a c) <= rank (j a' c) && rank (j c a) <= rank (j c a'))

            lattice.Check(
                rank (j a b) = max (rank a) (rank b)
                && rank (j a b) = rank (j b a)
                && j (j a b) c = j a (j b c)
                && j a a = a
                && j PolicyDecision.Allow a = a
                && j a PolicyDecision.Allow = a
                && rank (j a (PolicyDecision.deny "z")) = 2
                && monotoneHolds
                && PolicyDecision.all [ a; b; c ] = j (j a b) c
                && rank (PolicyDecision.any [ a; b; c ]) = min (rank a) (min (rank b) (rank c))
                && rank (PolicyDecision.any []) = 2
                && PolicyDecision.all [] = PolicyDecision.Allow,
                fun () -> at (sprintf "the lattice failed over %A %A %A %A" a a' b c)
            )

            // ---- the gate over the three registries ----
            for verdict in decisions do
                let target = rng.Choose ids
                let gateName = "g" + string (rng.IntBelow 5)

                let decideFor (id: string) =
                    if id = target then verdict else PolicyDecision.Allow

                let told = ResizeArray<PolicyDenial<unit, (string * string) list>>()
                let qTold = ResizeArray<PolicyDenial<unit, (string * Cell) list>>()

                let capReg =
                    build CapabilityRegistry.register CapabilityRegistry.empty (ids |> List.map capOf)
                    |> CapabilityRegistry.withGate
                        { Policy = gateName
                          Decide = fun _ c _ -> decideFor c.Id }
                    |> CapabilityRegistry.onDenied told.Add

                let fnReg =
                    build
                        FunctionRegistry.register
                        FunctionRegistry.empty
                        (ids |> List.map (fun id -> FunctionRegistry.entry (capOf id)))
                    |> FunctionRegistry.withGate
                        { Policy = gateName
                          Decide = fun _ c _ -> decideFor c.Id }

                let qReg =
                    build QueryRegistry.register QueryRegistry.empty (ids |> List.map queryOf)
                    |> QueryRegistry.withGate
                        { Policy = gateName
                          Decide = fun _ q _ -> decideFor q.Id }
                    |> QueryRegistry.onDenied qTold.Add

                let id = target
                let n = rng.IntBelow 10
                let ran = ResizeArray<string>()

                // ---- Phase 638: one registry under two contexts, and the grant ----
                // The context is one fact, `trusted`: the gate allows under it and gives `verdict`
                // for the target otherwise. Nothing but the context differs between the two askings.
                let ctxReg =
                    build CapabilityRegistry.register CapabilityRegistry.empty (ids |> List.map capOf)
                    |> CapabilityRegistry.withGate
                        { Policy = gateName
                          Decide =
                            fun (trusted: bool) c _ ->
                                if trusted || c.Id <> target then
                                    PolicyDecision.Allow
                                else
                                    verdict }

                let fnCtxReg =
                    build
                        FunctionRegistry.register
                        FunctionRegistry.empty
                        (ids |> List.map (fun id -> FunctionRegistry.entry (capOf id)))
                    |> FunctionRegistry.withGate
                        { Policy = gateName
                          Decide =
                            fun (trusted: bool) c _ ->
                                if trusted || c.Id <> target then
                                    PolicyDecision.Allow
                                else
                                    verdict }

                let liftedReg =
                    build CapabilityRegistry.register CapabilityRegistry.empty (ids |> List.map capOf)
                    |> CapabilityRegistry.withGate (PolicyGate.ignoringContext gateName (fun c _ -> decideFor c.Id))

                // Phase 651: the query registry under the same two contexts and the same gate.
                let qCtxReg =
                    build QueryRegistry.register QueryRegistry.empty (ids |> List.map queryOf)
                    |> QueryRegistry.withGate
                        { Policy = gateName
                          Decide =
                            fun (trusted: bool) q _ ->
                                if trusted || q.Id <> target then
                                    PolicyDecision.Allow
                                else
                                    verdict }

                let qLiftedReg =
                    build QueryRegistry.register QueryRegistry.empty (ids |> List.map queryOf)
                    |> QueryRegistry.withGate (PolicyGate.ignoringContext gateName (fun q _ -> decideFor q.Id))

                let qargs = [ "n", Int n ]
                let qOtherArgs = [ "n", Int((n + 1) % 10) ]
                let resolved = ResizeArray<int>()

                let resolveQ (_: Query) =
                    resolved.Add n
                    Ready emptyResult

                let qDecideAt (trusted: bool) (grant: Grant option) =
                    QueryRegistry.decide qCtxReg trusted grant target qargs

                let qDispatchAt (trusted: bool) (grant: Grant option) =
                    QueryRegistry.dispatch qCtxReg trusted grant target qargs resolveQ

                let cargs = [ "n", string n ]
                let otherArgs = [ "n", string ((n + 1) % 10) ]
                let otherId = ids |> List.find (fun i -> i <> target)
                let performed = ResizeArray<int>()

                let perform (_: Capability) () =
                    performed.Add n
                    Ready n

                let decideAt (trusted: bool) (grant: Grant option) =
                    CapabilityRegistry.decide ctxReg trusted grant target cargs

                let dispatchAt (trusted: bool) (grant: Grant option) =
                    CapabilityRegistry.dispatch ctxReg trusted grant target cargs perform

                contexts.Check(
                    decideAt true None = PolicyDecision.Allow
                    && decideAt false None = verdict
                    && dispatchAt true None = Ok(Ready n)
                    && ((dispatchAt false None = Ok(Ready n)) = (verdict = PolicyDecision.Allow))
                    && CapabilityRegistry.decide (CapabilityRegistry.under false ctxReg) () None target cargs = verdict
                    && CapabilityRegistry.decide (CapabilityRegistry.under true ctxReg) () None target cargs = PolicyDecision.Allow
                    && CapabilityRegistry.decide liftedReg true None target cargs = verdict
                    && FunctionRegistry.decide (FunctionRegistry.under false fnCtxReg) () None target cargs = FunctionRegistry.decide
                        fnCtxReg
                        false
                        None
                        target
                        cargs
                    && FunctionRegistry.decide fnCtxReg false None target cargs = verdict
                    && FunctionRegistry.decide fnCtxReg true None target cargs = PolicyDecision.Allow
                    && CapabilityRegistry.decide liftedReg false None target cargs = verdict
                    && CapabilityRegistry.decide liftedReg false None target cargs = CapabilityRegistry.decide
                        capReg
                        ()
                        None
                        target
                        cargs
                    // the query registry: one registry, two contexts, two decisions; `under` fixes one
                    && qDecideAt true None = PolicyDecision.Allow
                    && qDecideAt false None = verdict
                    && qDispatchAt true None = Ok(Ready emptyResult)
                    && ((qDispatchAt false None = Ok(Ready emptyResult)) = (verdict = PolicyDecision.Allow))
                    && QueryRegistry.decide (QueryRegistry.under false qCtxReg) () None target qargs = verdict
                    && QueryRegistry.decide (QueryRegistry.under true qCtxReg) () None target qargs = PolicyDecision.Allow
                    && QueryRegistry.decide qLiftedReg true None target qargs = verdict
                    && QueryRegistry.decide qLiftedReg false None target qargs = QueryRegistry.decide
                        qReg
                        ()
                        None
                        target
                        qargs,
                    fun () -> at (sprintf "the contexts law failed for %s under %A" target verdict)
                )

                let own = Capability.grant (capOf target) cargs
                let forOtherArgs = Capability.grant (capOf target) otherArgs
                let forOtherCap = Capability.grant (capOf otherId) cargs
                let needsApproval = verdict = PolicyDecision.NeedsApproval
                let before = performed.Count
                let withOwn = dispatchAt false (Some own)
                let ranWithOwn = performed.Count - before
                let withOtherArgs = dispatchAt false (Some forOtherArgs)
                let withOtherCap = dispatchAt false (Some forOtherCap)
                let ranWithOthers = performed.Count - before - ranWithOwn

                // the same on the query registry: a needs-approval read runs with the grant for exactly
                // its invocation, a denied one reaches no resolver whatever is presented
                let qOwn = Query.grant (QuerySeamLaws.admitted (queryOf target)) qargs
                let qForOtherArgs = Query.grant (QuerySeamLaws.admitted (queryOf target)) qOtherArgs
                let qForOtherQuery = Query.grant (QuerySeamLaws.admitted (queryOf otherId)) qargs
                let qBefore = resolved.Count
                let qWithOwn = qDispatchAt false (Some qOwn)
                let qRanWithOwn = resolved.Count - qBefore
                let qWithOtherArgs = qDispatchAt false (Some qForOtherArgs)
                let qWithOtherQuery = qDispatchAt false (Some qForOtherQuery)

                let qWithKey =
                    qDispatchAt
                        false
                        (Some(Grant.ofInvocation (Query.invocationKey (QuerySeamLaws.admitted (queryOf target)) qargs)))

                let qRanWithOthers = resolved.Count - qBefore - qRanWithOwn

                let queryGrants =
                    qDecideAt false (Some qOwn) = PolicyDecision.lifted true verdict
                    && qDecideAt false (Some qForOtherArgs) = verdict
                    && qDecideAt false (Some qForOtherQuery) = verdict
                    && qDecideAt true (Some qOwn) = PolicyDecision.Allow
                    && (qWithOwn = Ok(Ready emptyResult)) = (rank verdict < 2)
                    && qRanWithOwn = (if rank verdict < 2 then 1 else 0)
                    && (qWithOtherArgs = Ok(Ready emptyResult)) = (verdict = PolicyDecision.Allow)
                    && qWithOtherArgs = qDispatchAt false None
                    && qWithOtherQuery = qWithOtherArgs
                    && qWithKey = qWithOtherArgs
                    && qRanWithOthers = (if verdict = PolicyDecision.Allow then 3 else 0)
                    && (not needsApproval || qWithOtherArgs = Error(QueryApprovalRequired gateName))
                    && QueryRegistry.dispatch qCtxReg false (Some qOwn) "missing" qargs resolveQ = Error(
                        NoSuchQuery("missing", ids)
                    )
                    && Query.grant (QuerySeamLaws.admitted (queryOf target)) qargs = qOwn

                grants.Check(
                    // the decision: lifted by its own grant only, and only from NeedsApproval
                    decideAt false (Some own) = PolicyDecision.lifted true verdict
                    && (decideAt false (Some own) = verdict) = (not needsApproval)
                    && decideAt false (Some forOtherArgs) = verdict
                    && decideAt false (Some forOtherCap) = verdict
                    && decideAt true (Some own) = PolicyDecision.Allow
                    // the dispatch: the body runs with its own grant unless denied, and with another's only when allowed
                    && (withOwn = Ok(Ready n)) = (rank verdict < 2)
                    && ranWithOwn = (if rank verdict < 2 then 1 else 0)
                    && (withOtherArgs = Ok(Ready n)) = (verdict = PolicyDecision.Allow)
                    && withOtherArgs = dispatchAt false None
                    && withOtherCap = withOtherArgs
                    && ranWithOthers = (if verdict = PolicyDecision.Allow then 2 else 0)
                    && (not needsApproval || withOtherArgs = Error(ApprovalRequired gateName))
                    // an unregistered id is refused whatever is presented
                    && CapabilityRegistry.dispatch ctxReg false (Some own) "missing" cargs perform = Error(
                        NoSuchCapability("missing", ids)
                    )
                    && rank (CapabilityRegistry.decide ctxReg true (Some own) "missing" cargs) = 2
                    // a function of its inputs: the same asking, the same answer
                    && decideAt false (Some own) = decideAt false (Some own)
                    && Capability.grant (capOf target) cargs = own
                    && queryGrants,
                    fun () -> at (sprintf "the grant law failed for %s under %A" target verdict)
                )

                // ---- Phase 650: the named decision is the refusal dispatch makes ----
                // Two gates, so the name is the deciding gate's and not the only one: the drawn gate
                // decides the target under the untrusted context, and `second` parks another id there.
                let namedReg =
                    ctxReg
                    |> CapabilityRegistry.withGate
                        { Policy = "second"
                          Decide =
                            fun (trusted: bool) c _ ->
                                if c.Id = otherId && not trusted then
                                    PolicyDecision.NeedsApproval
                                else
                                    PolicyDecision.Allow }

                let namedQueries =
                    qCtxReg
                    |> QueryRegistry.withGate
                        { Policy = "second"
                          Decide =
                            fun (trusted: bool) q _ ->
                                if q.Id = otherId && not trusted then
                                    PolicyDecision.NeedsApproval
                                else
                                    PolicyDecision.Allow }

                let calls =
                    [ target, cargs
                      otherId, cargs
                      target, otherArgs
                      "missing", cargs
                      target, [ "n", "99" ] ]

                // What dispatch must answer for a named decision, and whether the performer runs.
                let refusalOf
                    (named: Result<string * PolicyDecision, 'e>)
                    (refused: string -> RejectionGuidance -> 'e)
                    (approval: string -> 'e)
                    =
                    match named with
                    | Error e -> Some(Error e)
                    | Ok(_, PolicyDecision.Allow) -> None
                    | Ok(name, PolicyDecision.Deny g) -> Some(Error(refused name g))
                    | Ok(name, PolicyDecision.NeedsApproval) -> Some(Error(approval name))

                let capAgrees =
                    [ for trusted in [ true; false ] do
                          for grant in [ None; Some own; Some forOtherArgs ] do
                              for cid, a in calls do
                                  let named = CapabilityRegistry.decideNamed namedReg trusted grant cid a
                                  let runs = ref 0

                                  let out =
                                      CapabilityRegistry.dispatch namedReg trusted grant cid a (fun _ () ->
                                          runs.Value <- runs.Value + 1
                                          Ready n)

                                  let decided = CapabilityRegistry.decide namedReg trusted grant cid a

                                  let agrees =
                                      match
                                          refusalOf
                                              named
                                              (fun name g -> PolicyRefused(name, g.Message, g.Alternatives))
                                              ApprovalRequired
                                      with
                                      | Some refusal -> out = refusal && runs.Value = 0
                                      | None -> out = Ok(Ready n) && runs.Value = 1

                                  let sameDecision =
                                      match named with
                                      | Ok(_, d) -> d = decided
                                      | Error _ -> rank decided = 2

                                  let namesItsGate =
                                      match named with
                                      | Ok(name, PolicyDecision.Allow) ->
                                          name = "" || name = gateName || name = "second"
                                      | Ok(name, _) -> name = gateName || name = "second"
                                      | Error _ -> true

                                  yield (agrees && sameDecision && namesItsGate), (trusted, grant, cid, a, named, out) ]

                let qAgrees =
                    [ for trusted in [ true; false ] do
                          for grant in [ None; Some qOwn; Some qForOtherArgs ] do
                              for qid, qa in
                                  [ target, qargs
                                    otherId, qargs
                                    target, qOtherArgs
                                    "missing", qargs
                                    target, [ "n", Str "x" ] ] do
                                  let named = QueryRegistry.decideNamed namedQueries trusted grant qid qa
                                  let runs = ref 0

                                  let out =
                                      QueryRegistry.dispatch namedQueries trusted grant qid qa (fun _ ->
                                          runs.Value <- runs.Value + 1
                                          Ready emptyResult)

                                  let decided = QueryRegistry.decide namedQueries trusted grant qid qa

                                  let agrees =
                                      match
                                          refusalOf
                                              named
                                              (fun name g -> QueryPolicyRefused(name, g.Message, g.Alternatives))
                                              QueryApprovalRequired
                                      with
                                      | Some refusal -> out = refusal && runs.Value = 0
                                      | None -> out = Ok(Ready emptyResult) && runs.Value = 1

                                  let sameDecision =
                                      match named with
                                      | Ok(_, d) -> d = decided
                                      | Error _ -> rank decided = 2

                                  yield (agrees && sameDecision), (trusted, grant, qid, qa, named, out) ]

                // the read tells no observer, on either registry, whatever it decides
                let toldBeforeRead, qToldBeforeRead = told.Count, qTold.Count
                CapabilityRegistry.decideNamed capReg () None target cargs |> ignore
                QueryRegistry.decideNamed qReg () None target [ "n", Int n ] |> ignore

                namedDecision.Check(
                    (capAgrees |> List.forall fst)
                    && (qAgrees |> List.forall fst)
                    && told.Count = toldBeforeRead
                    && qTold.Count = qToldBeforeRead
                    && CapabilityRegistry.decideNamed namedReg false None target cargs
                       |> Result.map snd = Ok verdict
                    && QueryRegistry.decideNamed namedQueries false None target qargs |> Result.map snd = Ok verdict,
                    fun () ->
                        at (
                            sprintf
                                "the named decision and dispatch disagree for %s under %A: %A / %A"
                                target
                                verdict
                                (capAgrees |> List.filter (fst >> not) |> List.map snd)
                                (qAgrees |> List.filter (fst >> not) |> List.map snd)
                        )
                )

                let capOut =
                    CapabilityRegistry.dispatch capReg () None id [ "n", string n ] (fun _ () ->
                        ran.Add "capability"
                        Ready n)

                let fnOut =
                    FunctionRegistry.dispatch fnReg () None id [ "n", string n ] (fun _ () ->
                        ran.Add "function"
                        Ready n)

                let qOut =
                    QueryRegistry.dispatch qReg () None id [ "n", Int n ] (fun _ ->
                        ran.Add "query"
                        Ready emptyResult)

                let expected = decideFor id

                let capRight, fnRight, qRight =
                    match expected with
                    | PolicyDecision.Allow -> capOut = Ok(Ready n), fnOut = Ok(Ready n), qOut = Ok(Ready emptyResult)
                    | PolicyDecision.NeedsApproval ->
                        capOut = Error(ApprovalRequired gateName),
                        fnOut = Error(ApprovalRequired gateName),
                        qOut = Error(QueryApprovalRequired gateName)
                    | PolicyDecision.Deny g ->
                        capOut = Error(PolicyRefused(gateName, g.Message, g.Alternatives)),
                        fnOut = Error(PolicyRefused(gateName, g.Message, g.Alternatives)),
                        qOut = Error(QueryPolicyRefused(gateName, g.Message, g.Alternatives))

                let bodyRuns = if expected = PolicyDecision.Allow then 3 else 0

                // an invalid argument is refused by validation, before any gate is consulted
                let consulted = ResizeArray<string>()

                let watching =
                    CapabilityRegistry.withGate
                        { Policy = "watch"
                          Decide =
                            fun _ c _ ->
                                consulted.Add c.Id
                                PolicyDecision.Allow }
                        capReg

                let bad =
                    CapabilityRegistry.dispatch watching () None target [ "n", "99" ] (fun _ () ->
                        ran.Add "bad"
                        Ready 0)

                beforeBody.Check(
                    capRight
                    && fnRight
                    && qRight
                    && ran.Count = bodyRuns
                    && consulted.Count = 0
                    && (match bad with
                        | Error(ArgOutOfSpace _) -> true
                        | _ -> false),
                    fun () ->
                        at (
                            sprintf
                                "gate %s on %s deciding %A: %A / %A / %A (bodies run %A)"
                                gateName
                                id
                                expected
                                capOut
                                fnOut
                                qOut
                                (List.ofSeq ran)
                        )
                )

                let capTold = told.Count
                let refusedHere = expected <> PolicyDecision.Allow

                observed.Check(
                    (if refusedHere then
                         capTold = 1
                         && told[0] = { Policy = gateName
                                        Context = ()
                                        Id = id
                                        Args = [ "n", string n ]
                                        Decision = expected }
                         && qTold.Count = 1
                     else
                         capTold = 0 && qTold.Count = 0),
                    fun () -> at (sprintf "observers saw %A / %A for %A" (List.ofSeq told) (List.ofSeq qTold) expected)
                )

                // ---- the pipeline evaluator admits through the gate (Phase 383) ----
                let pipeline: CapabilityPipeline =
                    { Nodes =
                        [ Source("s", "ref", IntRange(0, 9))
                          Invoke("i", id, IntRange(0, 9), [ "n", FromNode "s" ]) ] }

                let invoked = ResizeArray<string>()

                let pipelineBody (node: PipelineNode) (_: (string * PipelineArg<int>) list) : Result<int, string> =
                    match node with
                    | Source _ -> Ok n
                    | Invoke(nid, _, _, _) ->
                        invoked.Add nid
                        Ok n

                let toldBefore = told.Count

                let viaCap =
                    CapabilityPipeline.eval (CapabilityLookup.ofRegistry capReg) () [] string pipelineBody pipeline

                let toldByEval = told.Count - toldBefore

                let viaFn =
                    CapabilityPipeline.eval
                        (CapabilityLookup.ofFunctionRegistry fnReg)
                        ()
                        []
                        string
                        pipelineBody
                        pipeline

                let viaFrom =
                    CapabilityPipeline.evalFrom
                        (CapabilityLookup.ofRegistry capReg)
                        ()
                        []
                        string
                        pipelineBody
                        Map.empty
                        (Set.ofList [ "s" ])
                        pipeline

                let wanted: Result<Map<string, int>, PipelineEvalError> =
                    match expected with
                    | PolicyDecision.Allow -> Ok(Map.ofList [ "s", n; "i", n ])
                    | PolicyDecision.NeedsApproval ->
                        Error(PipelineEvalError.EvalPolicyRefused("i", ApprovalRequired gateName))
                    | PolicyDecision.Deny g ->
                        Error(
                            PipelineEvalError.EvalPolicyRefused(
                                "i",
                                PolicyRefused(gateName, g.Message, g.Alternatives)
                            )
                        )

                pipelineAdmits.Check(
                    viaCap = wanted
                    && viaFn = wanted
                    && viaFrom = wanted
                    && invoked.Count = (if refusedHere then 0 else 3)
                    && toldByEval = (if refusedHere then 1 else 0),
                    fun () ->
                        at (
                            sprintf
                                "gate %s on %s deciding %A: the pipeline gave %A / %A / %A (bodies run %A, observers told %d)"
                                gateName
                                id
                                expected
                                viaCap
                                viaFn
                                viaFrom
                                (List.ofSeq invoked)
                                toldByEval
                        )
                )

                // ---- a gate only tightens ----
                let args = [ "n", string n ]

                let baseReg =
                    build CapabilityRegistry.register CapabilityRegistry.empty (ids |> List.map capOf)

                let secondVerdict = rng.Choose decisions

                let second: PolicyGate<unit, Capability, (string * string) list> =
                    { Policy = "second"
                      Decide = fun _ _ _ -> secondVerdict }

                let gated = CapabilityRegistry.withGate second capReg

                let other =
                    build CapabilityRegistry.register CapabilityRegistry.empty [ capOf "z" ]
                    |> CapabilityRegistry.withGate second

                let unionTightens =
                    match CapabilityRegistry.union capReg other with
                    | Ok u ->
                        rank (CapabilityRegistry.decide u () None id args)
                        >= rank (CapabilityRegistry.decide capReg () None id args)
                        && rank (CapabilityRegistry.decide u () None id args) >= rank secondVerdict
                    | Error _ -> false

                let restricted = CapabilityRegistry.restrict (Set.ofList ids) capReg

                tightens.Check(
                    rank (CapabilityRegistry.decide gated () None id args)
                    >= rank (CapabilityRegistry.decide capReg () None id args)
                    && rank (CapabilityRegistry.decide capReg () None id args)
                       >= rank (CapabilityRegistry.decide baseReg () None id args)
                    && unionTightens
                    && CapabilityRegistry.decide restricted () None id args = CapabilityRegistry.decide
                        capReg
                        ()
                        None
                        id
                        args
                    && restricted = capReg
                    && hash restricted = hash capReg
                    && (CapabilityRegistry.register (capOf "w") capReg
                        |> Result.bind (CapabilityRegistry.unregister "w")) = Ok capReg,
                    fun () -> at (sprintf "a gate loosened the registry for %s" id)
                )

                agrees.Check(
                    (CapabilityRegistry.decide capReg () None id args = PolicyDecision.Allow) = (capOut = Ok(Ready n))
                    && (FunctionRegistry.decide fnReg () None id args = PolicyDecision.Allow) = (fnOut = Ok(Ready n))
                    && (QueryRegistry.decide qReg () None id [ "n", Int n ] = PolicyDecision.Allow) = (qOut = Ok(
                        Ready emptyResult
                    ))
                    && rank (CapabilityRegistry.decide capReg () None "missing" []) = 2,
                    fun () -> at (sprintf "decide and dispatch disagree on %s" id)
                ))

        LawKit.results
            [ lattice
              beforeBody
              observed
              tightens
              agrees
              pipelineAdmits
              contexts
              grants
              namedDecision ]
        @ stateAwareLaws runner iterations

    /// The arm a domain declares unreachable for one capability whose answer the state records (Phase 798):
    /// the state its dry run predicts for an op that invokes it.
    let predictedStateOf (id: string) : string = "predicted state of " + id

    /// The arm the state half of the dry-run law stands on once a capability is declared (Phase 798).
    [<Literal>]
    let heldStateArm = "accepted op held to its predicted state"

    /// The no-unapproved-write law and the dry run's agreement with `Apply`, at a DOMAIN's guarded
    /// AI surface (Phase 318). Runs the domain's OWN `Decide` (never a kit policy), joined with the
    /// registry's decision for every capability its `EffectsOf` names (`Proposals.decideGuarded`),
    /// and certifies over drawn ops and actors:
    ///
    ///  - **no unapproved write** — for every actor `privileged` refuses, no op that invokes a
    ///    registered capability whose effect writes to the host (`WritesHost`) is `Allow`ed;
    ///  - **the dry run agrees with `Apply`** — `DryRun op s` and `Apply op s` accept the same ops,
    ///    and agree on the state (compared with `Unchecked.equals`);
    ///  - **an inapplicable sequence never applies** — `submitGuarded` of a sequence whose dry run
    ///    refuses is a refusal (`SubmitDenied` or `SubmitOpRejected`), never applied or parked.
    ///
    /// **An effect whose answer the state records** (Phase 798). `Apply` performs it and writes the answer
    /// down; a dry run performs nothing, so it cannot predict the state that results. The domain declares it
    /// in `unreachable`, one capability at a time as `predictedStateOf <id>`, with its reason. An op that
    /// invokes a declared capability is then held to which ops apply and not to the state; every other op is
    /// held to both. The declaration is refused when the registry holds no such capability, and when the run
    /// predicted the state of every accepted op that invokes it.
    ///
    /// Excusing ops can leave nothing the state half was asserted on, so a run that is handed a declaration
    /// also demands `heldStateArm`, an accepted op that was held to the state. A domain in which every op
    /// invokes a declared capability declares that arm too.
    let policyLawsWith
        (gw: GuardedSurfaceWitness<'State, 'Op, 'Rej>)
        (registry: CapabilityRegistry<unit>)
        (state0: 'State)
        (genOp: ConfRng.T -> 'Op * ConfRng.T)
        (actors: Actor list)
        (privileged: Actor -> bool)
        (unreachable: (string * string) list)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let noWrite =
            LawKit.LawCell "no op that invokes a host-writing capability is Allowed for an unprivileged actor"

        let dryRun =
            LawKit.LawCell(
                "DryRun and Apply accept the same ops and agree on the state they produce"
                + (if List.isEmpty unreachable then
                       ""
                   else
                       ", but for the state after a capability declared unpredictable")
            )

        let inapplicable =
            LawKit.LawCell "a sequence whose dry run refuses is never applied or parked by submitGuarded"

        let mutable writes = 0
        let mutable unprivileged = 0
        let mutable refusedRuns = 0

        let mutable heldStates = 0
        // per capability an accepted op invoked: how often its state was predicted, and how often not
        let mutable predicted: Map<string, int> = Map.empty
        let mutable mispredicted: Map<string, int> = Map.empty

        let countOf (id: string) (m: Map<string, int>) =
            Map.tryFind id m |> Option.defaultValue 0

        let bump (m: Map<string, int>) (id: string) = Map.add id (countOf id m + 1) m

        let declares (id: string) =
            unreachable |> List.exists (fst >> (=) (predictedStateOf id))

        let writesHost (op: 'Op) =
            gw.EffectsOf op
            |> List.exists (fun (id, _) ->
                match CapabilityRegistry.tryFind id registry with
                | Some c -> c.Signature.Effect.Host = WritesHost
                | None -> false)

        LawKit.run (runner.Fork 3180) iterations (fun rng _ at ->
            let op = rng.Draw genOp
            let op2 = rng.Draw genOp
            let actor = rng.Choose actors
            // The surface's policy and its proposals speak the actor's attribution id.
            let actorId = Actor.id actor

            if not (privileged actor) then
                unprivileged <- unprivileged + 1

                if writesHost op then
                    writes <- writes + 1

                    noWrite.Check(
                        Proposals.decideGuarded gw registry () actorId op <> PolicyDecision.Allow,
                        fun () ->
                            at (sprintf "%A was allowed for unprivileged %s although it writes to the host" op actorId)
                    )

            let agree =
                match gw.DryRun op state0, gw.Surface.Apply op state0 with
                | Ok a, Ok b ->
                    let same = Unchecked.equals a b
                    let invoked = gw.EffectsOf op |> List.map fst |> List.distinct

                    if same then
                        predicted <- List.fold bump predicted invoked
                    else
                        mispredicted <- List.fold bump mispredicted invoked

                    if List.exists declares invoked then
                        true
                    else
                        heldStates <- heldStates + 1
                        same
                | Error _, Error _ -> true
                | _ -> false

            dryRun.Check(agree, fun () -> at (sprintf "DryRun and Apply disagree on %A" op))

            let seqOps = [ op; op2 ]

            let dry =
                seqOps |> List.fold (fun acc o -> acc |> Result.bind (gw.DryRun o)) (Ok state0)

            match dry with
            | Ok _ -> ()
            | Error _ ->
                refusedRuns <- refusedRuns + 1

                match Proposals.submitGuarded gw registry () actorId "t" None seqOps Proposals.Queue.empty state0 with
                | Proposals.SubmitDenied _
                | Proposals.SubmitOpRejected _ -> inapplicable.Saw()
                | other -> inapplicable.Check(false, fun () -> at (sprintf "an inapplicable sequence was %A" other)))

        let declared, lines =
            SampleAdequacy.settleUnreachable
                runner.Family.Label
                runner.Seed
                ((heldStateArm, heldStates)
                 :: [ for c in CapabilityRegistry.enumerate registry ->
                          // one unpredicted state is what the declaration says there is, so it stands
                          predictedStateOf c.Id,
                          (if countOf c.Id mispredicted > 0 then
                               0
                           else
                               countOf c.Id predicted) ])
                unreachable

        let beside, demanded =
            [ "unprivileged actor", unprivileged
              "host-writing op", writes
              "refused dry run", refusedRuns
              if not (List.isEmpty unreachable) then
                  heldStateArm, heldStates ]
            |> List.partition (fun (arm, _) -> Set.contains arm declared)

        LawKit.results [ noWrite; dryRun; inapplicable ]
        @ [ LawKit.guardBeside runner "op and actor" demanded beside ]
        @ lines

    // ---- the write gate (Phase 318) ----

    /// The write-gate laws (Phase 318), at a domain's tree witnesses and op generator:
    ///
    ///  - **targets cover the writes** — every id an applied op creates, destroys or whose child list
    ///    it changes is in `WriteGate.targetsOf`, or is the source parent of a target (a removal's or
    ///    a move's), whose lock reaches that target because the target is in its subtree;
    ///  - **the gate runs before the reducer** — `applyGated` is `Denied` exactly when `decide`
    ///    refuses, and is `Ops.apply` otherwise;
    ///  - **a lock covers its subtree** — locking a node refuses every non-batch op one of whose
    ///    targets lies in that node's subtree, and `allowAll` refuses nothing;
    ///  - **locking more never admits more** — a gate whose `Locked` is a superset refuses every op
    ///    the smaller one refused.
    let writeGateLaws
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let cover =
            LawKit.LawCell
                "every id an applied op creates, destroys or whose child list it changes is a target, or the source parent of one"

        let first =
            LawKit.LawCell "applyGated is Denied exactly when decide refuses, and Ops.apply otherwise"

        let subtree =
            LawKit.LawCell
                "a lock refuses every non-batch op with a target in the locked node's subtree, and allowAll refuses nothing"

        let monotone =
            LawKit.LawCell "a gate locking a superset refuses every op the smaller gate refused"

        let mutable applied = 0
        let mutable denied = 0

        let key = idw.ToString

        let childLists (t: 'Node) : Map<string, string list> =
            Tree.preorder nodew t
            |> List.map (fun n -> key (nodew.Id n), nodew.Children n |> List.map (nodew.Id >> key))
            |> Map.ofList

        let parentOf (t: 'Node) : Map<string, string> =
            Tree.preorder nodew t
            |> List.collect (fun n -> nodew.Children n |> List.map (fun c -> key (nodew.Id c), key (nodew.Id n)))
            |> Map.ofList

        LawKit.run (runner.Fork 3181) iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            let op = rng.Draw(LawKit.genOp nodew idw gen tree)
            let targets = WriteGate.targetsOf (OpScope.plain nodew idw) op tree

            match Ops.apply Policy.none (OpScope.plain nodew idw) op tree with
            | Ok post ->
                applied <- applied + 1
                let before = childLists tree
                let after = childLists post

                let written =
                    Set.union (Set.ofSeq before.Keys) (Set.ofSeq after.Keys)
                    |> Set.filter (fun id -> Map.tryFind id before <> Map.tryFind id after)

                let parents = parentOf tree

                let uncovered =
                    written
                    |> Set.filter (fun id ->
                        not (targets.Contains id)
                        && not (targets |> Set.exists (fun t -> Map.tryFind t parents = Some id)))

                cover.Check(
                    uncovered.IsEmpty,
                    fun () ->
                        at (sprintf "%A wrote %A beyond its targets %A" op (Set.toList uncovered) (Set.toList targets))
                )
            | Error _ -> ()

            let ids = Tree.preorder nodew tree |> List.map (nodew.Id >> key)
            let lockedNode = rng.Choose ids
            let gate = WriteGate.lockOnly [ lockedNode ]
            let verdict = WriteGate.decide gate (OpScope.plain nodew idw) op tree

            if Result.isError verdict then
                denied <- denied + 1

            first.Check(
                (match verdict, WriteGate.applyGated gate Policy.none (OpScope.plain nodew idw) op tree with
                 | Error d, Error(GatedApplyFailure.Denied d') -> d = d'
                 | Ok(), Ok t ->
                     Unchecked.equals
                         (Ops.apply Policy.none (OpScope.plain nodew idw) op tree)
                         (Ok t: Result<'Node, Rejection<'Id>>)
                 | Ok(), Error(GatedApplyFailure.Rejected r) ->
                     Unchecked.equals
                         (Ops.apply Policy.none (OpScope.plain nodew idw) op tree)
                         (Error r: Result<'Node, Rejection<'Id>>)
                 | _ -> false),
                fun () -> at (sprintf "applyGated disagrees with decide on %A" op)
            )

            // a non-batch op with an existing target under the lock is refused
            let underLock (t: string) =
                match Tree.path nodew idw (idw.OfString t) tree with
                | Some path -> path |> List.map key |> List.contains lockedNode
                | None -> false

            let directHit =
                match op with
                | Batch _ -> false
                | _ -> targets |> Set.exists underLock

            subtree.Check(
                (not directHit || Result.isError verdict)
                && WriteGate.decide WriteGate.allowAll (OpScope.plain nodew idw) op tree = Ok(),
                fun () -> at (sprintf "locking %s did not refuse %A" lockedNode op)
            )

            let wider = WriteGate.lockOnly [ lockedNode; rng.Choose ids ]

            monotone.Check(
                not (Result.isError verdict)
                || Result.isError (WriteGate.decide wider (OpScope.plain nodew idw) op tree),
                fun () -> at (sprintf "a wider lock admitted %A" op)
            ))

        LawKit.results [ cover; first; subtree; monotone ]
        @ [ LawKit.guard runner "gated op" [ "applied op", applied; "denied op", denied ] ]

    // ---- the keyed capture journal (Phase 318) ----

    /// The seams' half of the binding law (Phase 825), over invocations whose keys REALLY collide: a key
    /// ends in a 32-bit hash, and each second member below was found from the first by a meet in the
    /// middle over the key's pre-image. Each pair is held to share its key first, so a key that moved
    /// fails here instead of leaving nothing to refuse. Nothing is drawn.
    let private collidingInvocationsRefused () : bool =
        let hashFn = OpStream.defaultHash

        let network =
            { Effect.pureDeterministic with
                Determinism = Effect.network }

        let enc (s: string) = JsonString.quote s

        let dec (s: string) =
            Jsonl.unquote s |> Result.mapError (sprintf "%A")

        let mismatched (outcome: Result<Deferred<'v>, ReplayFailure<'e>>) =
            match outcome with
            | Error(ReplayFailure.Unanswered(KeyedCaptureFault.IdentityMismatch _)) -> true
            | _ -> false

        let lookup =
            Capability.create
                "lookup"
                { Name = "lookup"
                  Holes =
                    [ { Addr = "q"
                        Name = "q"
                        Kind = ValueHole AnyString
                        Required = true } ]
                  Effect = network }
                Server
                (Returns.Value AnyString)

        let capability =
            match CapabilityRegistry.register lookup CapabilityRegistry.empty with
            | Error _ -> false
            | Ok reg ->
                let mine, other = [ "q", "account-alice" ], [ "q", "acct-h7UbhB" ]

                let journal =
                    (CapabilityRegistry.dispatchCaptured
                        hashFn
                        enc
                        reg
                        ()
                        None
                        "lookup"
                        mine
                        (fun _ () -> Ready "mine")
                        [])
                        .Journal

                let replay args =
                    (CapabilityRegistry.dispatchReplayed
                        dec
                        reg
                        ()
                        None
                        "lookup"
                        args
                        (fun _ () -> Ready "live")
                        Map.empty
                        journal)
                        .Outcome

                Capability.invocationKey lookup mine = Capability.invocationKey lookup other
                && replay mine = Ok(Ready "mine")
                && mismatched (replay other)

        let query (id: string) (ps: QueryParam list) : Query =
            { Id = id
              Params = ps
              ResultSchema = [ Field.create "n" IntType ]
              Effect = network
              Source = Ref id
              TimeoutMs = None
              PageSize = PositiveInt.tryCreate 1
              Where = []
              OrderBy = [] }

        let rows (n: int) : QueryResult =
            { Rows = { Schema = []; Columns = [] }
              PageNum = n
              TotalRowCount = None
              NextPageToken = None }

        let read =
            query
                "lookup"
                [ { Name = "q"
                    Type = StringType
                    Required = true } ]

        let queries
            (q: Query)
            (mine: (string * Cell) list * string option)
            (other: (string * Cell) list * string option)
            =
            match QueryRegistry.register q QueryRegistry.empty with
            | Error _ -> false
            | Ok reg ->
                match QueryRegistry.tryFind q.Id reg with
                | None -> false
                | Some admitted ->
                    let capture answer =
                        QueryRegistry.dispatchPageCaptured
                            hashFn
                            QueryCodec.encodeResult
                            reg
                            ()
                            None
                            q.Id
                            (fst mine)
                            (snd mine)
                            (fun _ _ -> answer)
                            []

                    let settled = capture (Ready(rows 1))
                    let pending = capture Pending

                    let replay (args, token) =
                        (QueryRegistry.dispatchReplayed
                            QueryCodec.decodeResult
                            reg
                            ()
                            None
                            q.Id
                            args
                            token
                            (fun _ _ -> Ready(rows 2))
                            Map.empty
                            settled.Journal)
                            .Outcome

                    let settle (args, token) =
                        match pending.Ticket with
                        | None -> None
                        | Some ticket ->
                            Some(
                                QueryRegistry.settleCaptured
                                    hashFn
                                    QueryCodec.encodeResult
                                    admitted
                                    args
                                    token
                                    ticket
                                    (Ok(rows 1))
                                    pending.Journal
                            )

                    let key (args, token) =
                        Query.invocationKeyPage admitted args token

                    key mine = key other
                    && replay mine = Ok(Ready(rows 1))
                    && mismatched (replay other)
                    && (match settle mine with
                        | Some(Ok _) -> true
                        | _ -> false)
                    && (match settle other with
                        | Some(Error _) -> true
                        | _ -> false)

        capability
        && queries read ([ "q", Str "account-alice" ], None) ([ "q", Str "acct-009mAe" ], None)
        && queries (query "feed" []) ([], Some "page-2") ([], Some "page-BIZhUJ")

    /// The keyed-capture laws (Phase 318). Self-contained: it records sessions of invocations under
    /// drawn keys and outcomes — some settled, some failed, some left pending — and certifies:
    ///
    ///  - **a recorded journal verifies** — chain and pairing (`verifyKeyedCaptures`);
    ///  - **replay is by key** — the invocations replayed in a SHUFFLED order across keys (each key's
    ///    own calls kept in order) answer exactly what each settled to: a value, the same failure, or
    ///    `None` for one left pending; the live effect is never consulted;
    ///  - **a capture answers the invocation it was taken for** (Phase 825) — another invocation under
    ///    the same key is `IdentityMismatch`, naming both identities, to `replayEffectKeyed` and to
    ///    `checkInvocation`; an attempt whose identity was edited or removed fails verification; an
    ///    attempt recorded without one replays by its key; and through the capability seam, the query
    ///    seam and a page of it, a second invocation whose key IS the first one's (a real collision of
    ///    the 32-bit key hash) is refused on replay, and refused a settlement with the other's ticket;
    ///  - **a miss refuses** — a key with no record is `NoCapture`, a call past the recorded ones is
    ///    `Exhausted`, an invocation settles once (`AlreadySettled`) and only after its attempt
    ///    (`NotAttempted`);
    ///  - **tampering is detected** — a changed value, or a record dropped from before the tip, fails
    ///    verification (a journal cut at its tip verifies on its own, as `verifyCaptures`' does);
    ///  - **capture is total over a malformed journal** (Phase 496) — capturing under a key whose
    ///    settlement has lost its attempt answers the live outcome, journals the new attempt and its
    ///    settlement, and the result still fails verification (built, every iteration);
    ///  - **the seam replays exactly** — a `network` capability dispatched through
    ///    `CapabilityRegistry.dispatchCaptured` replays through `dispatchReplayed` with the recorded
    ///    answer even when the live body would now answer otherwise, and an invocation the policy
    ///    refused journals nothing.
    let keyedCaptureLaws (runner: LawKit.Runner) (iterations: int) : LawResult list =
        let verifies =
            LawKit.LawCell "a recorded keyed journal verifies: chain intact and phases paired"

        let byKey =
            LawKit.LawCell "replay in any order across keys answers each invocation exactly what it settled to"

        let binds =
            LawKit.LawCell
                "an attempt answers only the invocation it was taken for: another under its key is IdentityMismatch, and one that carries no identity is answered by key"

        let refuses =
            LawKit.LawCell
                "a missing key is NoCapture, a call past the recorded is Exhausted, and settling is once, after an attempt"

        let tamper =
            LawKit.LawCell "a changed value or a record dropped from before the tip fails verification"

        let total =
            LawKit.LawCell
                "capturing over a journal whose pairing already fails is total, and the result still fails verification"

        let seam =
            LawKit.LawCell
                "a network capability replays exactly through dispatchReplayed, and a policy refusal journals nothing"

        let hashFn = OpStream.defaultHash
        let enc (v: int) = string v

        let dec (s: string) =
            match System.Int32.TryParse s with
            | true, v -> Ok v
            | _ -> Error("not an int: " + s)

        let netCap =
            Capability.create
                "fetch"
                { Name = "fetch"
                  Holes =
                    [ { Addr = "n"
                        Name = "n"
                        Kind = ValueHole(IntRange(0, 9))
                        Required = true } ]
                  Effect =
                    { Effect.pureDeterministic with
                        Determinism = Effect.network } }
                Server
                (Returns.Value AnyString)

        let collisionsRefused = lazy (collidingInvocationsRefused ())

        LawKit.run (runner.Fork 3182) iterations (fun rng _ at ->
            let n = 1 + rng.IntBelow 6

            let calls =
                [ for i in 0 .. n - 1 ->
                      let key = "k" + string (rng.IntBelow 3)

                      let outcome =
                          match rng.IntBelow 4 with
                          | 0 -> Some(Error("failed " + string i))
                          | 1 -> None
                          | _ -> Some(Ok(rng.IntBelow 100))

                      // the invocation the call is, which its key does not say
                      key, key + "/" + string i, outcome ]

            let journal, tickets =
                calls
                |> List.fold
                    (fun (j, ts) (key, invocation, outcome) ->
                        let captured =
                            KeyedCapture.captureEffectKeyed
                                StreamConfig.canonical
                                hashFn
                                enc
                                "network"
                                key
                                invocation
                                (fun () -> outcome)
                                j

                        captured.Journal, ts @ [ key, invocation, captured.Occurrence, outcome ])
                    ([], [])

            verifies.Check(
                KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn journal,
                fun () -> at (sprintf "a recorded journal of %d calls does not verify" n)
            )

            // shuffle across keys, keeping each key's own order
            let order =
                tickets
                |> List.groupBy (fun (k, _, _, _) -> k)
                |> rng.Shuffle
                |> List.collect snd

            let replayedRight =
                order
                |> List.fold
                    (fun (cursor, ok) (key, invocation, _, outcome) ->
                        match
                            KeyedCapture.replayEffectKeyed
                                dec
                                "network"
                                key
                                invocation
                                (fun () -> Some(Ok -1))
                                cursor
                                journal
                        with
                        | Ok(answer, cursor') -> cursor', ok && answer = outcome
                        | Error _ -> cursor, false)
                    (Map.empty, true)
                |> snd

            byKey.Check(replayedRight, fun () -> at (sprintf "keyed replay of %A disagreed with the record" calls))

            let firstKey, firstInvocation, _, firstOutcome = List.head tickets

            // another invocation under the first call's key, and the journal as it was recorded before an
            // attempt carried an identity
            let other = firstKey + "/another"

            let revalued (value: KeyedCapture -> string) =
                journal
                |> List.map (fun c ->
                    if c.Phase = CapturePhase.Attempted then
                        { c with Value = value c }
                    else
                        c)

            let unbound = revalued (fun _ -> "null")

            let replayFirst invocation captures =
                KeyedCapture.replayEffectKeyed
                    dec
                    "network"
                    firstKey
                    invocation
                    (fun () -> Some(Ok -1))
                    Map.empty
                    captures

            let answered = Ok(firstOutcome, Map.ofList [ firstKey, 1 ])

            let mismatch =
                KeyedCaptureFault.IdentityMismatch(firstKey, Hash.sha256Hex other, Hash.sha256Hex firstInvocation)

            let intact = KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn

            binds.Check(
                replayFirst firstInvocation journal = answered
                && replayFirst other journal = Error mismatch
                && KeyedCapture.checkInvocation firstKey 0 firstInvocation journal = Ok()
                && KeyedCapture.checkInvocation firstKey 0 other journal = Error mismatch
                && not (intact (revalued (fun _ -> "\"" + Hash.sha256Hex other + "\"")))
                && not (intact unbound)
                && replayFirst firstInvocation unbound = answered
                && replayFirst other unbound = answered
                && KeyedCapture.checkInvocation firstKey 0 other unbound = Ok()
                && (match replayFirst firstInvocation (revalued (fun _ -> "7")) with
                    | Error(KeyedCaptureFault.Undecodable _) -> true
                    | _ -> false)
                && collisionsRefused.Value,
                fun () -> at (sprintf "a capture answered an invocation it was not taken for, over %A" calls)
            )

            // misses
            let missing =
                KeyedCapture.replayEffectKeyed dec "network" "absent" other (fun () -> None) Map.empty journal

            let recorded =
                tickets |> List.filter (fun (k, _, _, _) -> k = firstKey) |> List.length

            let past =
                KeyedCapture.replayEffectKeyed
                    dec
                    "network"
                    firstKey
                    firstInvocation
                    (fun () -> None)
                    (Map.ofList [ firstKey, recorded ])
                    journal

            let twice =
                match tickets |> List.tryFind (fun (_, _, _, o) -> Option.isSome o) with
                | Some(k, _, occ, _) ->
                    KeyedCapture.settleEffectKeyed StreamConfig.canonical hashFn enc k occ (Ok 1) journal = Error(
                        KeyedCaptureFault.AlreadySettled(k, occ)
                    )
                | None -> true

            refuses.Check(
                missing = Error(KeyedCaptureFault.NoCapture "absent")
                && past = Error(KeyedCaptureFault.Exhausted(firstKey, recorded))
                && twice
                && KeyedCapture.settleEffectKeyed StreamConfig.canonical hashFn enc "absent" 0 (Ok 1) journal = Error(
                    KeyedCaptureFault.NotAttempted("absent", 0)
                ),
                fun () -> at (sprintf "a miss was not refused over %A" calls)
            )

            // tamper: change every completed value, or drop the first record
            let changed =
                journal
                |> List.map (fun c ->
                    if c.Phase = CapturePhase.Completed then
                        { c with Value = c.Value + "0" }
                    else
                        c)

            let anyCompleted =
                journal |> List.exists (fun c -> c.Phase = CapturePhase.Completed)

            tamper.Check(
                (not anyCompleted
                 || not (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn changed))
                && (List.length journal < 2
                    || not (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn (List.tail journal))),
                fun () -> at "a tampered keyed journal verified"
            )

            // totality over a malformed journal (Phase 496): settle an invocation under a fresh key,
            // drop its attempt so the settlement is an orphan, and capture under that key again —
            // the input that reached a `failwithf "unreachable"` before 0.39.0
            let orphanKey = "orphan"

            let orphaned =
                (KeyedCapture.captureEffectKeyed
                    StreamConfig.canonical
                    hashFn
                    enc
                    "network"
                    orphanKey
                    orphanKey
                    (fun () -> Some(Ok 1))
                    journal)
                    .Journal
                |> List.filter (fun c -> not (c.Key = orphanKey && c.Phase = CapturePhase.Attempted))

            let again =
                KeyedCapture.captureEffectKeyed
                    StreamConfig.canonical
                    hashFn
                    enc
                    "network"
                    orphanKey
                    orphanKey
                    (fun () -> Some(Ok 2))
                    orphaned

            total.Check(
                again.Answer = Some(Ok 2)
                && List.length again.Journal = List.length orphaned + 2
                && not (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical hashFn again.Journal),
                fun () -> at (sprintf "capture over an orphaned settlement answered %A" again.Answer)
            )

            // the seam
            let recordedN = rng.IntBelow 10
            let arg = rng.IntBelow 10

            let reg =
                CapabilityRegistry.register netCap CapabilityRegistry.empty
                |> Result.defaultValue CapabilityRegistry.empty

            let live =
                CapabilityRegistry.dispatchCaptured
                    hashFn
                    enc
                    reg
                    ()
                    None
                    "fetch"
                    [ "n", string arg ]
                    (fun _ () -> Ready recordedN)
                    []

            let replay =
                CapabilityRegistry.dispatchReplayed
                    dec
                    reg
                    ()
                    None
                    "fetch"
                    [ "n", string arg ]
                    (fun _ () -> Ready(recordedN + 1))
                    Map.empty
                    live.Journal

            let denying =
                CapabilityRegistry.withGate
                    { Policy = "no"
                      Decide = fun _ _ _ -> PolicyDecision.deny "never" }
                    reg

            let refused =
                CapabilityRegistry.dispatchCaptured
                    hashFn
                    enc
                    denying
                    ()
                    None
                    "fetch"
                    [ "n", string arg ]
                    (fun _ () -> Ready 0)
                    []

            seam.Check(
                live.Outcome = Ok(Ready recordedN)
                && replay.Outcome = Ok(Ready recordedN)
                && List.isEmpty refused.Journal,
                fun () -> at (sprintf "the seam did not replay exactly: %A" replay)
            ))

        LawKit.results [ verifies; byKey; binds; refuses; tamper; total; seam ]
