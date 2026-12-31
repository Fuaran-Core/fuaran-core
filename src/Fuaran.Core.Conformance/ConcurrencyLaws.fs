namespace Fuaran.Core

/// The concurrency families (Phase 297 split): footprints, merge conflicts, reconciliation, interleavings and arbitration.
module internal ConcurrencyLaws =

    /// The names of `configurations`, in its order: a counterexample and the guard's demand use one spelling.
    let private configurationNames =
        [ "the plain engine"; "a grammar"; "references"; "a keyed scope" ]

    /// The four configurations the base-aware footprint keeps its promise under (Phase 676, D327), built
    /// from the domain's own witnesses over one drawn tree, so the law needs no witness a domain has not
    /// given: the plain engine; a grammar that lets each kind hold the kinds the tree shows under it;
    /// references whose names are ids of OTHER nodes (each node declares the id of the next; a drawn
    /// node refers to one name, and every node a script brings in refers to another), so a name is not
    /// its declarer's own address; and a keyed scope holding a drawn set of non-root nodes in keyed
    /// positions, ahead of their structural siblings.
    let private configurations
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (canHold: 'Node -> bool)
        (tree: 'Node)
        (rng: LawKit.Draws)
        : (string * Policy<'Node, 'Id> * OpScope<'Node, 'Id>) list =
        let nodes = Tree.preorder nodew tree
        let ids = nodes |> List.map nodew.Id
        let key (n: 'Node) = idw.ToString(nodew.Id n)
        let plain = OpScope.contained canHold nodew idw

        let shown =
            nodes
            |> List.collect (fun p -> nodew.Children p |> List.map (fun c -> nodew.KindTag p, nodew.KindTag c))
            |> List.groupBy fst
            |> List.map (fun (parent, pairs) -> parent, pairs |> List.map snd |> List.distinct)
            |> Map.ofList

        let declared =
            List.zip (nodes |> List.map key) (List.tail ids @ [ List.head ids ])
            |> Map.ofList

        let referrer = idw.ToString(rng.Choose ids)
        let referred = rng.Choose ids
        let incoming = rng.Choose ids

        let refw: RefWitness<'Node, 'Id> =
            { RefsOf =
                fun n ->
                    if key n = referrer then [ referred ]
                    elif declared.ContainsKey(key n) then []
                    else [ incoming ]
              DeclsOf = fun n -> declared |> Map.tryFind (key n) |> Option.toList }

        let held =
            List.tail ids
            |> List.filter (fun _ -> rng.IntBelow 2 = 0)
            |> List.map idw.ToString
            |> Set.ofList

        let inKeyed (n: 'Node) = held.Contains(key n)
        let keyedOf (n: 'Node) = nodew.Children n |> List.filter inKeyed

        let structuralOf (n: 'Node) =
            nodew.Children n |> List.filter (inKeyed >> not)

        let keyw: KeyedWitness<'Node, 'Id> =
            { Surface = "a drawn set of keyed positions"
              KeyedChildren = keyedOf
              ReplaceKeyedChildren = fun n ks -> nodew.ReplaceChildren n (ks @ structuralOf n)
              PlaceKeyedChild = fun _ _ -> None
              IdsUnique = Tree.isWellFormed nodew idw }

        let structural =
            { nodew with
                Children = structuralOf
                ReplaceChildren = fun n cs -> nodew.ReplaceChildren n (keyedOf n @ cs) }

        [ Policy.none, plain
          Policy.grammar (fun k -> Map.tryFind k shown), plain
          Policy.referenced refw, plain
          Policy.none, OpScope.keyed keyw canHold structural idw ]
        |> List.map2 (fun name (policy, scope) -> name, policy, scope) configurationNames

    /// The op-script footprint / independence laws (Phase 78) — the teeth on `Ops.footprint` /
    /// `Ops.independent` and the "the edge is computed from the script" claim. Over a seed-replayable
    /// sample it builds two applyable scripts `a`, `b` on a shared tree (each threaded from random
    /// accepted ops) and certifies the conservativity contract:
    ///
    ///  - **soundness** — for every pair `footprint` declares **independent**, the two scripts commute
    ///    under `apply`: `applyAll a` then `applyAll b` equals `applyAll b` then `applyAll a`, compared by
    ///    the Phase-06 content hash (`Tree.encodeHash`), and neither ordering fails. `independent = true`
    ///    is a promise — a single non-commuting independent pair is a soundness break (the over-approx
    ///    leaked to under-approx);
    ///  - **monotonicity** — a sub-script's footprint ⊆ its script's, across all four address sets
    ///    (footprint is a union-fold, so a peephole or reorder that broke it would surface here);
    ///  - **determinism** — `footprint` is a pure function of the script (recomputing it agrees), the
    ///    precondition for seed-replay and for a host to cache a computed lease;
    ///  - **base-aware soundness under every configuration** (Phase 676, D327) — under the plain engine, a
    ///    grammar, references and a keyed scope (`configurations`, built from the drawn tree), two
    ///    scripts that each apply to the tree and that `footprintIn` calls independent at it both apply
    ///    in either order and reach one tree. A drawn rewrite keeps its node's own content and, under
    ///    the keyed scope, empties its keyed positions; a domain whose rewrites change a kind or a
    ///    declaration certifies those through `footprintInLawsAt`, over its own ops and its own policy.
    ///
    /// `'Node` needs equality (it compares result trees). `encode` is the per-node canonical content
    /// encoder for the content-hash equality (the same one a domain feeds `Tree.encodeHash` /
    /// `Function.applyMemo`). Opt-in like `normalizeLaws` — a domain that computes leases runs it.
    let footprintLaws
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (encode: 'Node -> string)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let hashOf = Tree.encodeHash nodew encode

        let soundness =
            LawKit.LawCell(
                "footprint soundness (an independent pair commutes under apply — content-hash equal)",
                Some "script-pair independence and op kind"
            )

        let monotonicity =
            LawKit.LawCell "footprint monotonicity (a sub-script's footprint ⊆ its script's)"

        let determinism =
            LawKit.LawCell "footprint determinism (a pure function of the script)"

        let everyConfiguration =
            LawKit.LawCell(
                "base-aware footprint soundness under every configuration (a pair footprintIn calls independent under a grammar, references or a keyed scope commutes from the base)",
                Some "script-pair independence and op kind"
            )

        // Phase 676 — the independent pairs met per configuration, demanded by name below.
        let mutable configured: Map<string, int> = Map.empty

        // Phase 121 — the soundness law only runs on an INDEPENDENT pair, so a generator that never
        // produced one would certify it green having never applied it once.
        let mutable independentPairs = 0
        // Phase 297 — the kind of every DRAWN op, folded into the guard below.
        let kinds = LawKit.OpKindTally()
        // Phase 302 — does `encode` tell drawn nodes apart at all? See `LawKit.EncodeSpread`.
        let spread = LawKit.EncodeSpread(nodew, encode)

        let subsetFp (s: Footprint) (f: Footprint) =
            Set.isSubset s.Reads f.Reads
            && Set.isSubset s.StructureWrites f.StructureWrites
            && Set.isSubset s.ContentWrites f.ContentWrites
            && Set.isSubset s.UnknownParentWrites f.UnknownParentWrites
            && Set.isSubset s.SlotReads f.SlotReads
            && Set.isSubset s.SlotWrites f.SlotWrites

        LawKit.run runner iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            let a = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)
            let b = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)

            let fa = Ops.footprint Policy.none (OpScope.plain nodew idw) a
            let fb = Ops.footprint Policy.none (OpScope.plain nodew idw) b

            // determinism: footprint is a pure function of the script.
            determinism.Check(
                Ops.footprint Policy.none (OpScope.plain nodew idw) a = fa,
                fun () -> at "footprint is not a pure function of the script"
            )

            // monotonicity: a prefix's footprint ⊆ the full script's.
            let k = rng.IntBelow(List.length a + 1)
            let prefix = List.truncate k a

            monotonicity.Check(
                subsetFp (Ops.footprint Policy.none (OpScope.plain nodew idw) prefix) fa,
                fun () -> at (sprintf "a %d-op prefix footprint ⊄ the full footprint" k)
            )

            spread.NoteTree tree

            // soundness: an independent pair must commute under apply (content-hash equality).
            // Phase 302 — over two NON-EMPTY scripts: an empty script's footprint is independent of
            // every footprint, so a run of empty scripts met the guard while commuting nothing. Where
            // the drawn pair interferes, a short independent pair is drawn instead (bounded).
            let pair =
                if not (List.isEmpty a) && not (List.isEmpty b) && Ops.independent fa fb then
                    Some(a, b)
                else
                    LawKit.drawIndependentPair
                        nodew
                        idw
                        gen
                        (Ops.footprint Policy.none (OpScope.plain nodew idw))
                        tree
                        rng

            match pair with
            | None -> ()
            | Some(a, b) ->
                independentPairs <- independentPairs + 1

                let applyAll ops t =
                    Ops.applyAll Policy.none (OpScope.plain nodew idw) ops t

                let ab =
                    applyAll a tree |> Result.bind (fun ta -> applyAll b ta |> Result.map hashOf)

                let ba =
                    applyAll b tree |> Result.bind (fun tb -> applyAll a tb |> Result.map hashOf)

                soundness.Check(
                    (match ab, ba with
                     | Ok ha, Ok hb when ha = hb -> true
                     | _ -> false),
                    fun () ->
                        at (
                            sprintf "an INDEPENDENT pair did not commute under apply (a=%A b=%A ab=%A ba=%A)" a b ab ba
                        )
                ))

        // Phase 676 — a stream of its own, so every draw above replays unchanged.
        LawKit.run (runner.Fork 676) iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree

            for name, policy, scope in configurations nodew idw (LawKit.canHoldOf gen) tree rng do
                let step (t, ops) _ =
                    // a rewrite's payload is the drawn node's shell: its structural children are not
                    // read, and under the keyed scope it leaves the keyed subtrees behind
                    let op =
                        match rng.Draw(LawKit.genOp (OpScope.locate scope) idw gen t) with
                        | UpdateNode n -> UpdateNode(Ops.shellOf nodew n)
                        | drawn -> drawn

                    match Ops.apply policy scope op t with
                    | Ok next -> next, op :: ops
                    | Error _ -> t, ops

                let script () =
                    let reached, ops = List.fold step (tree, []) [ 1..2 ]
                    reached, List.rev ops

                for _ in 1..8 do
                    let ta, a = script ()
                    let tb, b = script ()

                    if
                        not (List.isEmpty a)
                        && not (List.isEmpty b)
                        && Ops.independent (Ops.footprintIn policy scope tree a) (Ops.footprintIn policy scope tree b)
                    then
                        configured <- configured |> Map.change name (fun n -> Some(1 + Option.defaultValue 0 n))
                        let ab = Ops.applyAll policy scope b ta |> Result.map hashOf
                        let ba = Ops.applyAll policy scope a tb |> Result.map hashOf

                        everyConfiguration.Check(
                            (match ab, ba with
                             | Ok ha, Ok hb -> ha = hb
                             | _ -> false),
                            fun () ->
                                at (
                                    sprintf
                                        "under %s a pair footprintIn calls INDEPENDENT did not commute (a=%A b=%A ab=%A ba=%A)"
                                        name
                                        a
                                        b
                                        ab
                                        ba
                                )
                        ))

        let configurationDemands =
            configurationNames
            |> List.map (fun name ->
                "independent pair under " + name, configured |> Map.tryFind name |> Option.defaultValue 0)

        LawKit.results [ soundness; monotonicity; determinism; everyConfiguration ]
        @ [ LawKit.guard
                runner
                "script-pair independence and op kind"
                ([ "independent pair", independentPairs; spread.Demand ]
                 @ configurationDemands
                 @ kinds.Demands) ]

    /// The child-list overlap of one op pair (Phase 625): the nodes one footprint accesses through a
    /// slot that the other structure-writes, either way round — the pairs Phase 625 compares at the
    /// child-list slot where Phase 340 compared them at the node.
    let private childListOverlap (fa: Footprint) (fb: Footprint) : Set<string> =
        let accessed (f: Footprint) =
            Footprint.slotNodes (Set.union f.SlotWrites f.SlotReads)

        Set.union (Set.intersect (accessed fa) fb.StructureWrites) (Set.intersect fa.StructureWrites (accessed fb))

    /// The child-list slots one op pair clashes on (Phase 625), as `Ops.interference` names them.
    let private childListClash (fa: Footprint) (fb: Footprint) : Set<string * string> =
        Footprint.slotClash fa fb
        |> Set.filter (fun (_, slot) -> slot = Footprint.childListSlot)

    /// The child-list law's two readers agree (Phase 625): the child-list slots `Ops.interference`
    /// names between two ops are exactly the ones `Dag.conflicts` reports as `SlotClash` at the parent.
    let private childListReported (fa: Footprint) (fb: Footprint) (clash: Set<string * string>) : bool =
        let reported =
            Dag.conflicts id [ fa ] [ fb ]
            |> List.choose (fun c ->
                match c.Shape with
                | MergeConflictShape.SlotClash slot when slot = Footprint.childListSlot -> Some(c.Address, slot)
                | _ -> None)
            |> Set.ofList

        reported = clash

    /// The child-list demands (Phase 625), bound only where the sample met a slot access beside a
    /// structure write of its node at all: then a freed pair must have been drawn (so the commuting
    /// arm ran), and the clash pairs are demanded only where the sample declared a child-list slot
    /// access beside a structure write somewhere.
    let private childListDemands (overlaps: int) (freed: int) (clashes: int) : (string * int) list =
        if overlaps = 0 then
            []
        else
            [ "child-list-freed pair", freed ]
            @ (if clashes = 0 then
                   []
               else
                   [ "child-list clash pair", clashes ])

    /// The law text the two footprint families share (Phase 625).
    let private childListLaw =
        "a structure write is compared at its parent's child-list slot (a pair it frees beside a slot access of the parent commutes under the domain's Apply; a child-list slot access beside it is named SlotClash at (parent, #children) by Ops.interference and Dag.conflicts alike)"

    /// The footprint soundness law at a DOMAIN'S OWN ops (Phase 249) — Phase 78's soundness law
    /// (`footprintLaws`) lifted off `SkeletonOp`. `footprintLaws`, `mergeConflictLaws`,
    /// `reconcileLaws` and `concurrencyLawsWith` are all typed over the skeleton op algebra, so a
    /// domain whose ops are its own, each with a hand-written footprint, had no law that certified
    /// that footprint at all: `FoldConfluence.laneFoldLaws` takes the projection but certifies
    /// arrival-order invariance, and a footprint that misses an id is SYMMETRIC — the same rejection
    /// under every order passes it.
    ///
    /// Over a seed-replayable sample it reaches a state by threading drawn ops from `gen.State0`,
    /// draws two scripts `a`, `b` from that state (each threaded through the domain's own `Apply`,
    /// so each applies on its own), and certifies:
    ///
    ///  - **soundness** — for every pair `footprintOf` declares independent, the independence
    ///    `Dag.conflicts` and `Dag.reconcile` read (no op of `a` interferes with any op of `b` under
    ///    `Ops.independent`), the two scripts commute under the domain's `Apply`: `a` then `b` and
    ///    `b` then `a` both apply and reach states `hashState` cannot tell apart. A single
    ///    independent pair that fails to apply in either order, or lands apart, is a soundness break:
    ///    the fold would have composed two deltas the domain does not commute;
    ///  - **determinism** — `footprintOf` is a pure function of the op (recomputing it agrees), the
    ///    precondition for seed replay and for a host to cache a computed lease.
    ///
    /// Monotonicity, the third law of `footprintLaws`, has no counterpart here: the projection is
    /// per op, and a script's footprint is the per-op relation `Dag.conflicts` reads, so there is no
    /// union fold to break.
    ///
    /// **Starved two ways, both named.** The soundness law only runs on an INDEPENDENT pair, so a
    /// generator that never draws one certifies nothing; and a generator that never draws an
    /// INTERFERING pair never put two ops on one address, so it cannot tell a sound footprint from
    /// one that declares everything independent. The guard demands both, and counts beside them the
    /// drawn ops the domain refused while threading.
    ///
    /// The domain-witness form (`…At`, the kit's naming rule): `sw` and `gen` are the domain's own
    /// stream witness and generator, `hashState` the state identity the commuting comparison reads
    /// (as `FoldConfluence.laneFoldLaws` takes it). Opt-in — a domain that folds lanes or computes
    /// leases over its own ops runs it.
    let footprintLawsAt
        (sw: StreamWitness<'Op, 'State, 'Rej>)
        (footprintOf: 'Op -> Footprint)
        (hashState: 'State -> string)
        (gen: StreamGen<'Op, 'State>)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let soundness =
            LawKit.LawCell(
                "footprint soundness at the domain's ops (an independent script pair commutes under the domain's Apply)",
                Some "script-pair independence"
            )

        let determinism =
            LawKit.LawCell "footprint determinism at the domain's ops (a pure function of the op)"

        // Phase 340 — where the domain declares slot accesses, a pair that collides on ONE slot is
        // named at that slot by the fold and by arbitration alike, and the guard counts the pairs
        // only the slot granularity frees.
        let slotNamed =
            LawKit.LawCell(
                "a slot clash is named at the slot (Dag.conflicts reports SlotClash where Ops.interference reports it, node and slot agreeing)",
                Some "script-pair independence"
            )

        // Phase 625 — a structure write is compared at its parent's child-list slot: a slot access
        // beside a structure write of its node is free unless it touches the child-list slot, and a
        // free pair must commute; a child-list access is named at the slot by both readers.
        let childList = LawKit.LawCell(childListLaw, Some "script-pair independence")

        let mutable independentPairs = 0
        let mutable interferingPairs = 0
        let mutable refusedDraws = 0
        // Phase 625 — op pairs a structure write meets a slot access of its node in; script pairs
        // freed with one in them; op pairs that clash on the child-list slot.
        let mutable childListOverlaps = 0
        let mutable childListFreedPairs = 0
        let mutable childListClashPairs = 0
        // Phase 340 — the slot dimension: ops whose footprint declares a slot access at all; pairs
        // independent ONLY because slots are compared at the slot (lifting every slot to its node
        // would make them interfere); pairs that collide on a slot.
        let mutable declaredSlots = 0
        let mutable slotIndependentPairs = 0
        let mutable slotClashPairs = 0

        let declaresSlots (f: Footprint) =
            not (Set.isEmpty f.SlotReads) || not (Set.isEmpty f.SlotWrites)

        // Every slot access read as an access of its node — the four-set footprint the domain would
        // have declared before Phase 340.
        let liftSlots (f: Footprint) : Footprint =
            { f with
                Reads = Set.union f.Reads (Footprint.slotNodes f.SlotReads)
                ContentWrites = Set.union f.ContentWrites (Footprint.slotNodes f.SlotWrites)
                SlotReads = Set.empty
                SlotWrites = Set.empty }

        // `n` drawn ops threaded from `s` through the domain's own `Apply`: the ops it accepted, in
        // order, and where they land. A refused draw does not extend the script.
        let thread (rng: LawKit.Draws) (n: int) (s: 'State) =
            let mutable cur = s
            let mutable ops = []

            for _ in 1..n do
                let op = rng.Draw gen.Op

                match sw.Apply op cur with
                | Ok s' ->
                    cur <- s'
                    ops <- op :: ops
                | Error _ -> refusedDraws <- refusedDraws + 1

            List.rev ops, cur

        let applyAll (ops: 'Op list) (s: 'State) =
            ops |> List.fold (fun acc op -> acc |> Result.bind (sw.Apply op)) (Ok s)

        let render (ops: 'Op list) =
            "[" + (ops |> List.map sw.Encode |> String.concat "; ") + "]"

        LawKit.run runner iterations (fun rng _ at ->
            let _, state = thread rng (rng.IntBelow 5) gen.State0
            let a, _ = thread rng (rng.IntBelow 3 + 1) state
            let b, _ = thread rng (rng.IntBelow 3 + 1) state

            for op in a @ b do
                determinism.Check(
                    footprintOf op = footprintOf op,
                    fun () -> at ("footprintOf is not a pure function of the op " + sw.Encode op)
                )

                if declaresSlots (footprintOf op) then
                    declaredSlots <- declaredSlots + 1

            // Phase 340 — every op pair that collides on a slot is named at that slot by both
            // readers: `Ops.interference` carries the pairs as `SlotClash`, and `Dag.conflicts`
            // reports one `SlotClash slot` at the node for each.
            let mutable freedByChildList = false

            for oa in a do
                for ob in b do
                    let fa = footprintOf oa
                    let fb = footprintOf ob

                    // Phase 625 — the child-list comparison, per op pair.
                    if not (Set.isEmpty (childListOverlap fa fb)) then
                        childListOverlaps <- childListOverlaps + 1
                        let clash = childListClash fa fb

                        if Set.isEmpty clash then
                            freedByChildList <- true
                        else
                            childListClashPairs <- childListClashPairs + 1

                            childList.Check(
                                childListReported fa fb clash,
                                fun () ->
                                    at (
                                        sprintf
                                            "Ops.interference names the child-list clash %A between %s and %s but Dag.conflicts does not report it as one"
                                            clash
                                            (sw.Encode oa)
                                            (sw.Encode ob)
                                    )
                            )

                    let clashed =
                        Ops.interference fa fb
                        |> List.tryPick (function
                            | Interference.SlotClash slots -> Some slots
                            | _ -> None)

                    match clashed with
                    | None -> ()
                    | Some slots ->
                        slotClashPairs <- slotClashPairs + 1

                        let reported =
                            Dag.conflicts footprintOf [ oa ] [ ob ]
                            |> List.choose (fun c ->
                                match c.Shape with
                                | MergeConflictShape.SlotClash slot -> Some(c.Address, slot)
                                | _ -> None)
                            |> Set.ofList

                        slotNamed.Check(
                            (reported = slots),
                            fun () ->
                                at (
                                    sprintf
                                        "Ops.interference names the slot clash %A between %s and %s but Dag.conflicts reports %A"
                                        slots
                                        (sw.Encode oa)
                                        (sw.Encode ob)
                                        reported
                                )
                        )

            if not (List.isEmpty a) && not (List.isEmpty b) then
                if List.isEmpty (Dag.conflicts footprintOf a b) then
                    independentPairs <- independentPairs + 1

                    if not (List.isEmpty (Dag.conflicts (footprintOf >> liftSlots) a b)) then
                        slotIndependentPairs <- slotIndependentPairs + 1

                    let ab = applyAll a state |> Result.bind (applyAll b) |> Result.map hashState

                    let ba = applyAll b state |> Result.bind (applyAll a) |> Result.map hashState

                    let commuted =
                        match ab, ba with
                        | Ok ha, Ok hb -> ha = hb
                        | _ -> false

                    // Phase 625 — a pair the child-list comparison frees is this law's to commute.
                    if freedByChildList then
                        childListFreedPairs <- childListFreedPairs + 1

                        childList.Check(
                            commuted,
                            fun () ->
                                at (
                                    "a pair freed at the child-list slot (a slot access beside a structure write of its node) did not commute under the domain's Apply: a="
                                    + render a
                                    + " b="
                                    + render b
                                )
                        )

                    soundness.Check(
                        commuted,
                        fun () ->
                            at (
                                "an INDEPENDENT pair did not commute under the domain's Apply: a="
                                + render a
                                + " b="
                                + render b
                                + (match ab with
                                   | Ok h -> " a;b → " + h
                                   | Error rej -> sprintf " a;b rejected %A" rej)
                                + (match ba with
                                   | Ok h -> " b;a → " + h
                                   | Error rej -> sprintf " b;a rejected %A" rej)
                            )
                    )
                else
                    interferingPairs <- interferingPairs + 1)

        // Phase 340 — the slot demands bind only a domain whose footprint declares a slot access; a
        // domain that declares none has no slot pair to draw, and the guard says so rather than
        // demanding one.
        let noSlots = declaredSlots = 0

        let slotDemands =
            if noSlots then
                []
            else
                [ "slot-independent pair", slotIndependentPairs
                  "slot-clash pair", slotClashPairs ]
                @ childListDemands childListOverlaps childListFreedPairs childListClashPairs

        let dimension =
            if noSlots then
                "script-pair independence"
            else
                "script-pair independence and slot granularity"

        // Phase 515 — a footprint with no slot access declares the slot arms vacuous as a `Declared`
        // result, not as prose on the guard's dimension.
        let declaredSlots =
            if noSlots then
                [ LawKit.declared
                      runner
                      "slot access"
                      "the footprint declares NO slot access, so the slot arms are vacuous BY DECLARATION" ]
            else
                []

        LawKit.results [ soundness; determinism; slotNamed; childList ]
        @ declaredSlots
        @ [ LawKit.guardBeside
                runner
                dimension
                ([ "independent pair", independentPairs; "interfering pair", interferingPairs ]
                 @ slotDemands)
                [ "refused draw", refusedDraws ] ]

    /// The base-aware footprint laws at a domain's own ops (Phase 500) — `footprintLawsAt` for the
    /// projection a domain actually folds with when it holds the tree: `footprintIn` takes the STATE
    /// an op applies to (`Ops.footprintIn` over the domain's tree), and `footprintOf` is the pure
    /// projection it refines. Over the same seed-replayable sample as `footprintLawsAt` (a state
    /// reached by threading drawn ops, two scripts drawn from it, each threaded through `Apply`) it
    /// certifies:
    ///
    ///  - **soundness** — for every pair `Dag.conflictsIn footprintIn Apply state` reports clean, the
    ///    independence `Dag.reconcileIn` reads, the two scripts commute under the domain's `Apply`
    ///    from `state`: both orders apply and land where `hashState` cannot tell them apart;
    ///  - **refinement** — every pair the pure projection calls independent (`Dag.conflicts
    ///    footprintOf` clean) the base-aware one calls independent too, so a consumer that moves from
    ///    `reconcileMany` to `reconcileManyIn` loses no fold;
    ///  - **determinism** — `footprintIn` is a pure function of the state and the op.
    ///
    /// **Starved three ways, all named.** The soundness law runs only on a pair the base-aware
    /// footprint frees; the refinement law only on a pair the pure one frees; and a sample in which
    /// no pair is freed by the base-aware footprint ALONE — refused by `footprintOf`, admitted by
    /// `footprintIn` — has certified nothing about the precision this projection exists for, which is
    /// the acceptance of Phase 500 (two in-place edits of different nodes under different parents).
    /// The guard demands all three beside the interfering pairs and the refused draws.
    let footprintInLawsAt
        (sw: StreamWitness<'Op, 'State, 'Rej>)
        (footprintOf: 'Op -> Footprint)
        (footprintIn: 'State -> 'Op -> Footprint)
        (hashState: 'State -> string)
        (gen: StreamGen<'Op, 'State>)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let soundness =
            LawKit.LawCell(
                "base-aware footprint soundness at the domain's ops (a pair Dag.conflictsIn reports clean commutes under the domain's Apply from the state it was read at)",
                Some "script-pair independence and base-aware precision"
            )

        let refinement =
            LawKit.LawCell(
                "base-aware footprint refinement (a pair the pure projection calls independent, the base-aware one calls independent)",
                Some "script-pair independence and base-aware precision"
            )

        let determinism =
            LawKit.LawCell
                "base-aware footprint determinism at the domain's ops (a pure function of the state and the op)"

        // Phase 625 — the child-list comparison at the base-aware footprint: each op read at the
        // state the ops before it in its own script reach, as `Dag.conflictsIn` reads it.
        let childList =
            LawKit.LawCell(childListLaw, Some "script-pair independence and base-aware precision")

        let mutable independentPairs = 0
        let mutable pureIndependentPairs = 0
        let mutable freedPairs = 0
        let mutable interferingPairs = 0
        let mutable refusedDraws = 0
        let mutable childListOverlaps = 0
        let mutable childListFreedPairs = 0
        let mutable childListClashPairs = 0

        let thread (rng: LawKit.Draws) (n: int) (s: 'State) =
            let mutable cur = s
            let mutable ops = []

            for _ in 1..n do
                let op = rng.Draw gen.Op

                match sw.Apply op cur with
                | Ok s' ->
                    cur <- s'
                    ops <- op :: ops
                | Error _ -> refusedDraws <- refusedDraws + 1

            List.rev ops, cur

        let applyAll (ops: 'Op list) (s: 'State) =
            ops |> List.fold (fun acc op -> acc |> Result.bind (sw.Apply op)) (Ok s)

        let render (ops: 'Op list) =
            "[" + (ops |> List.map sw.Encode |> String.concat "; ") + "]"

        // Each op of a script with the base-aware footprint at the state the ops before it reach
        // (every drawn script applies, so the threading never stops short).
        let threaded (s: 'State) (ops: 'Op list) =
            ops
            |> List.fold
                (fun (cur, acc) op ->
                    let f = footprintIn cur op

                    match sw.Apply op cur with
                    | Ok next -> next, (op, f) :: acc
                    | Error _ -> cur, (op, f) :: acc)
                (s, [])
            |> snd
            |> List.rev

        LawKit.run runner iterations (fun rng _ at ->
            let _, state = thread rng (rng.IntBelow 5) gen.State0
            let a, _ = thread rng (rng.IntBelow 3 + 1) state
            let b, _ = thread rng (rng.IntBelow 3 + 1) state

            for op in a @ b do
                determinism.Check(
                    footprintIn state op = footprintIn state op,
                    fun () -> at ("footprintIn is not a pure function of the state and the op " + sw.Encode op)
                )

            // Phase 625 — the child-list comparison, per op pair, at the threaded footprints.
            let mutable freedByChildList = false

            for oa, fa in threaded state a do
                for ob, fb in threaded state b do
                    if not (Set.isEmpty (childListOverlap fa fb)) then
                        childListOverlaps <- childListOverlaps + 1
                        let clash = childListClash fa fb

                        if Set.isEmpty clash then
                            freedByChildList <- true
                        else
                            childListClashPairs <- childListClashPairs + 1

                            childList.Check(
                                childListReported fa fb clash,
                                fun () ->
                                    at (
                                        sprintf
                                            "Ops.interference names the child-list clash %A between %s and %s but Dag.conflicts does not report it as one"
                                            clash
                                            (sw.Encode oa)
                                            (sw.Encode ob)
                                    )
                            )

            if not (List.isEmpty a) && not (List.isEmpty b) then
                let pureClean = List.isEmpty (Dag.conflicts footprintOf a b)
                let baseClean = List.isEmpty (Dag.conflictsIn footprintIn sw.Apply state a b)

                if pureClean then
                    pureIndependentPairs <- pureIndependentPairs + 1

                    refinement.Check(
                        baseClean,
                        fun () ->
                            at (
                                "a pair the pure footprint calls independent is REFUSED by the base-aware one: a="
                                + render a
                                + " b="
                                + render b
                            )
                    )

                if baseClean then
                    independentPairs <- independentPairs + 1

                    if not pureClean then
                        freedPairs <- freedPairs + 1

                    let ab = applyAll a state |> Result.bind (applyAll b) |> Result.map hashState

                    let ba = applyAll b state |> Result.bind (applyAll a) |> Result.map hashState

                    let commuted =
                        match ab, ba with
                        | Ok ha, Ok hb -> ha = hb
                        | _ -> false

                    // Phase 625 — a pair the child-list comparison frees is this law's to commute.
                    if freedByChildList then
                        childListFreedPairs <- childListFreedPairs + 1

                        childList.Check(
                            commuted,
                            fun () ->
                                at (
                                    "a pair freed at the child-list slot (a slot access beside a structure write of its node) did not commute under the domain's Apply: a="
                                    + render a
                                    + " b="
                                    + render b
                                )
                        )

                    soundness.Check(
                        commuted,
                        fun () ->
                            at (
                                "a pair the base-aware footprint calls INDEPENDENT did not commute under the domain's Apply: a="
                                + render a
                                + " b="
                                + render b
                                + (match ab with
                                   | Ok h -> " a;b → " + h
                                   | Error rej -> sprintf " a;b rejected %A" rej)
                                + (match ba with
                                   | Ok h -> " b;a → " + h
                                   | Error rej -> sprintf " b;a rejected %A" rej)
                            )
                    )
                else
                    interferingPairs <- interferingPairs + 1)

        LawKit.results [ soundness; refinement; determinism; childList ]
        @ [ LawKit.guardBeside
                runner
                "script-pair independence and base-aware precision"
                ([ "independent pair", independentPairs
                   "pure-independent pair", pureIndependentPairs
                   "freed pair (refused by the pure footprint, admitted by the base-aware one)", freedPairs
                   "interfering pair", interferingPairs ]
                 @ childListDemands childListOverlaps childListFreedPairs childListClashPairs)
                [ "refused draw", refusedDraws ] ]

    /// The merge-conflict enumeration laws (Phase 64) — the teeth on `Dag.conflicts` and the
    /// "detection is the negation of #78 independence, decomposed by shape" claim. Over a
    /// seed-replayable sample it builds two applyable scripts `a`, `b` on a shared tree (each threaded
    /// through `apply`, exactly as `footprintLaws` does — so an op is a single-op footprint) and
    /// certifies:
    ///
    ///  - **symmetry** — `conflicts a b` and `conflicts b a` report the same collisions up to swapping
    ///    each pair's `Left`/`Right`: a merge conflict is not directional;
    ///  - **determinism** — `conflicts` is a pure function of its inputs (recomputing agrees), the
    ///    precondition for seed-replay;
    ///  - **agreement with #78 (completeness)** — a pair `(aᵢ, bⱼ)` is reported **iff** its footprints
    ///    are not `Ops.independent`. Grounded in #78's certified soundness this is exactly "two ops that
    ///    would interfere are reported; two that provably commute are not": an independent pair commutes
    ///    (`footprintLaws`) and is never reported, and a reported pair is genuinely dependent.
    ///
    /// Mirrors `footprintLaws`' signature (no `encode` — `conflicts` compares addresses, not trees).
    /// `'Node` needs equality (it compares reported op pairs). A domain that merges branches runs it.
    let mergeConflictLaws
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let fp (op: SkeletonOp<'Node, 'Id>) =
            Ops.footprint Policy.none (OpScope.plain nodew idw) [ op ]

        let symmetry =
            LawKit.LawCell "conflicts is symmetric (conflicts a b ≡ conflicts b a up to Left/Right swap)"

        let determinism =
            LawKit.LawCell "conflicts is deterministic (a pure function of its inputs)"

        let agreement =
            LawKit.LawCell "conflicts agrees with #78 (a pair is reported iff its footprints are not independent)"
        // Phase 121 — the agreement law is an `iff` over generated op pairs, so it is satisfied
        // trivially by a sample in which no pair is ever reported (or in which every pair is).
        let mutable reportedPairs = 0
        let mutable unreportedPairs = 0
        // Phase 297 — the kind of every DRAWN op, folded into the guard below.
        let kinds = LawKit.OpKindTally()

        LawKit.run runner iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            let a = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)
            let b = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)

            let ab = Dag.conflicts fp a b

            // determinism: a pure function of the inputs.
            determinism.Check(Dag.conflicts fp a b = ab, fun () -> at "conflicts is not a pure function of its inputs")

            // symmetry: conflicts a b ≡ conflicts b a up to each pair's Left/Right swap.
            let ba = Dag.conflicts fp b a

            let norm (swap: bool) (c: MergeConflict<SkeletonOp<'Node, 'Id>>) =
                if swap then
                    (c.Shape, c.Address, c.Right, c.Left)
                else
                    (c.Shape, c.Address, c.Left, c.Right)

            let fwd = ab |> List.map (norm false)
            let bwd = ba |> List.map (norm true)

            // Multiset equality by counting (only equality on `'Node` is demanded, not comparison).
            let sameMultiset (xs: _ list) (ys: _ list) =
                List.length xs = List.length ys
                && xs
                   |> List.forall (fun x ->
                       (xs |> List.filter ((=) x) |> List.length) = (ys |> List.filter ((=) x) |> List.length))

            symmetry.Check(sameMultiset fwd bwd, fun () -> at "conflicts a b ≠ conflicts b a (up to pair swap)")

            // agreement with #78: a pair is reported iff its footprints are not independent.
            for oa in a do
                for ob in b do
                    let reported = Dag.conflicts fp [ oa ] [ ob ] |> List.isEmpty |> not
                    let dependent = not (Ops.independent (fp oa) (fp ob))

                    if reported then
                        reportedPairs <- reportedPairs + 1
                    else
                        unreportedPairs <- unreportedPairs + 1

                    agreement.Check(
                        (reported = dependent),
                        fun () ->
                            at (sprintf "reported=%b but not-independent=%b for (%A, %A)" reported dependent oa ob)
                    ))

        LawKit.results [ symmetry; determinism; agreement ]
        @ [ LawKit.guard
                runner
                "op-pair interference and op kind"
                ([ "reported pair", reportedPairs; "unreported pair", unreportedPairs ]
                 @ kinds.Demands) ]

    /// The branch-reconciliation laws (Phase 83; the shapes Phase 300) — the teeth on `Dag.reconcile`
    /// and its "fold what commutes, hand conflicts back untouched" contract (GP6). Over a
    /// seed-replayable sample it builds a DAG in one of FOUR shapes, each lane under its OWN actor so a
    /// shared node is shared on purpose and never by an accidental content-id coincidence:
    ///
    ///  - **disjoint** — a common base and two independent branch deltas of accepted ops forked off it;
    ///  - **fast-forward** — branch B chained onto branch A's head, so `headB` descends from `headA`;
    ///  - **duplicate head** — branch A's head named twice;
    ///  - **criss-cross** — two merges of the same two (commuting) branches under two actors, then a
    ///    lane off each, reconciled over `Dag.mergeBase` of the two heads: one of two maximal common
    ///    ancestors, chosen on the tie-break, with the other branch's history shared by both heads.
    ///
    /// and certifies:
    ///
    ///  - **clean-merge replay** — on the disjoint shape, when `reconcile = Ok script`, the script
    ///    applied to the base replays to the SAME tree (Phase-06 content hash) as delta A then delta B
    ///    AND as delta B then delta A: a conflict-free merge folds order-independently;
    ///  - **shared history once** — on the three shared-history shapes, the clean script applied to
    ///    `Dag.tryReplayTo` of the base replays to the same tree as `Dag.tryReplayTo` of a merge node over the
    ///    two heads: history both heads hold is applied exactly once;
    ///  - **footprint cross-validation (#78)** — footprint-independent EXCLUSIVE deltas are always
    ///    conflict-free (`independent ⇒ reconcile = Ok`); the converse is not claimed;
    ///  - **conflicted path is inert** — when the exclusive deltas conflict, `reconcile = Error`
    ///    carrying exactly `Dag.conflicts`' report over them, and nothing is applied (GP6);
    ///  - **determinism / order pinning** — `reconcile` is a pure function of `(base, headA, headB)`,
    ///    and the clean script is the shared region once, then A's exclusive delta, then B's.
    ///
    /// `'Node` needs equality. `encode` is the per-node content encoder (as `footprintLaws`). Mirrors
    /// `footprintLaws` — a domain that reconciles branches runs it.
    ///
    /// `hashFn` is the chain hash the reconciled DAGs are built under — the domain's posture since
    /// Phase 297 (`reconcileLawsWith`); `reconcileLaws` pins `OpStream.defaultHash`, which is what
    /// every run used before.
    let reconcileLawsWith
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (encode: 'Node -> string)
        (hashFn: HashFn)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let canHold = gen.CanHold |> Option.defaultValue (fun _ -> true)
        let hashOf = Tree.encodeHash nodew encode

        let fp (op: SkeletonOp<'Node, 'Id>) =
            Ops.footprint Policy.none (OpScope.plain nodew idw) [ op ]

        // A minimal StreamWitness so the branch deltas live in a REAL DAG (append needs Encode for the
        // content id; the shared-history law replays through Apply). Encode is a structural
        // fingerprint of the op — enough for distinct nodes to get distinct content ids.
        let rec encOp (op: SkeletonOp<'Node, 'Id>) : string =
            match op with
            | InsertChild(p, node) ->
                "I|"
                + idw.ToString p
                + "|"
                + (Tree.preorder nodew node |> List.map encode |> String.concat ",")
            | RemoveNode t -> "R|" + idw.ToString t
            | MoveNode(t, np) -> "M|" + idw.ToString t + "|" + idw.ToString np
            | ReorderChildren(p, order) ->
                "O|"
                + idw.ToString p
                + "|"
                + (order |> List.map idw.ToString |> String.concat ",")
            | Batch inner -> "B|" + (inner |> List.map encOp |> String.concat ";")
            | UpdateNode node -> "U|" + encode node

        let sw: StreamWitness<SkeletonOp<'Node, 'Id>, 'Node, Rejection<'Id>> =
            { Apply = fun op st -> Ops.apply Policy.none (OpScope.contained canHold nodew idw) op st
              Encode = encOp
              Decode = fun _ -> Error "reconcileLaws: decode unused" }

        let applyAll (ops: SkeletonOp<'Node, 'Id> list) (t: 'Node) =
            ops
            |> List.fold
                (fun acc op ->
                    acc
                    |> Result.bind (fun s -> Ops.apply Policy.none (OpScope.contained canHold nodew idw) op s))
                (Ok t)

        let clean =
            LawKit.LawCell(
                "reconcile clean fold replays order-independently (content-hash equal)",
                Some "reconcile outcome"
            )

        let sharedOnce =
            LawKit.LawCell(
                "reconcile applies shared history once (a clean fast-forward, duplicate-head or criss-cross script replays to Dag.tryReplayTo of the merge node)",
                Some "reconcile shape"
            )

        let cross =
            LawKit.LawCell(
                "reconcile is conflict-free when the deltas are footprint-independent (#78 cross-validation)",
                Some "delta-pair independence and op kind"
            )

        let conflicted =
            LawKit.LawCell(
                "reconcile hands back Dag.conflicts' report on conflict (nothing applied)",
                Some "reconcile outcome"
            )

        let determinism =
            LawKit.LawCell "reconcile is deterministic + order-pinned (pure fn of (base, headA, headB))"
        // Phase 121 — three of the four laws below only run on a sample that reached their branch:
        // the clean-fold law needs an `Ok`, the conflicted-path law needs an `Error`, and the
        // cross-validation law needs a footprint-independent delta pair. A run that reached only
        // one of them certifies the other two green having never applied them.
        let mutable cleanFolds = 0
        let mutable conflictedFolds = 0
        let mutable independentDeltas = 0
        // Phase 300 — the shape every trial was built in.
        let mutable disjoint = 0
        let mutable fastForward = 0
        let mutable duplicateHead = 0
        let mutable crissCross = 0
        // Phase 297 — the kind of every DRAWN op, folded into the second guard below.
        let kinds = LawKit.OpKindTally()
        // Phase 302 — does `encode` tell drawn nodes apart at all? See `LawKit.EncodeSpread`.
        let spread = LawKit.EncodeSpread(nodew, encode)
        // The no-op the base node and the merge nodes carry, so `Dag.tryReplayTo` of either is the
        // history above it and nothing else.
        let noOp: SkeletonOp<'Node, 'Id> = Batch []

        // Chain a script onto `parent` under `actor`, returning the new head (parent itself when the
        // script is empty).
        let chain
            (actor: string)
            (ops: SkeletonOp<'Node, 'Id> list)
            (parent: string)
            (d0: Dag.T<SkeletonOp<'Node, 'Id>>)
            =
            let mutable head = parent
            let mutable d = d0

            for op in ops do
                let id, d' =
                    Dag.append (OpStream.canonical hashFn sw) (Human actor) op head d
                    |> LawKit.dagBuilt

                head <- id
                d <- d'

            head, d

        LawKit.run runner iterations (fun rng i at ->
            let tree = rng.Draw gen.Tree
            let a0 = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)
            let b0 = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)

            // Phase 302 — every other disjoint trial, and every criss-cross trial, starts from a
            // short INDEPENDENT pair where one can be drawn (bounded): the four-op scripts above
            // nearly always interfere, so the clean disjoint fold, the independent-delta
            // cross-validation and the criss-cross shape were reached by luck or not at all.
            let a, b =
                if i % 8 = 4 || i % 4 = 3 then
                    match
                        LawKit.drawIndependentPair
                            nodew
                            idw
                            gen
                            (Ops.footprint Policy.none (OpScope.plain nodew idw))
                            tree
                            rng
                    with
                    | Some p -> p
                    | None -> a0, b0
                else
                    a0, b0

            // a genesis base node carrying the no-op (it is in the base closure, which the
            // partition excludes), then branch A forked off it under its own actor.
            let genesis, d1 =
                Dag.append (OpStream.canonical hashFn sw) (Human "base") noOp "" Dag.empty
                |> LawKit.dagBuilt

            let headA0, d2 = chain "lane-a" a genesis d1

            // The shape, cycled by iteration. A criss-cross is built only over two NON-EMPTY
            // branches that commute, and only when the merged tree admits a lane off each: a merge of
            // two conflicting branches is a history whose own replay order is a tie-break, which no
            // reconcile can make unambiguous (DECISIONS: the subtraction rule). Its second branch is
            // therefore redrawn, a bounded number of times, until it commutes with the first; failing
            // that the trial falls back to the disjoint shape, on the same draw.
            let commutesWithA (s: SkeletonOp<'Node, 'Id> list) =
                not (List.isEmpty s)
                && Ops.independent
                    (Ops.footprint Policy.none (OpScope.plain nodew idw) a)
                    (Ops.footprint Policy.none (OpScope.plain nodew idw) s)

            let crissB =
                if i % 4 = 3 && not (List.isEmpty a) then
                    let rec redraw k =
                        if k = 0 then
                            None
                        else
                            let s = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 2 tree)
                            if commutesWithA s then Some s else redraw (k - 1)

                    if commutesWithA b then Some b else redraw 16
                else
                    None

            let crissTree =
                match crissB with
                | Some cb ->
                    match applyAll (a @ cb) tree with
                    | Ok t -> Some(cb, t)
                    | Error _ -> None
                | None -> None

            // (shape, base, headA, headB, dag, expected exclusive deltas, expected shared region)
            let shapeName, baseId, headA, headB, dag, exclA, exclB, shared =
                match i % 4, crissTree with
                | 1, _ ->
                    let headB, dag = chain "lane-b" b headA0 d2
                    "fast-forward", genesis, headA0, headB, dag, [], b, a
                | 2, _ -> "duplicate-head", genesis, headA0, headA0, d2, a, [], []
                | 3, Some(b, merged) ->
                    let headB0, d3 = chain "lane-b" b genesis d2

                    let m1, d4 =
                        Dag.merge (OpStream.canonical hashFn sw) (Human "merge-1") noOp headA0 headB0 d3
                        |> LawKit.dagBuilt

                    let m2, d5 =
                        Dag.merge (OpStream.canonical hashFn sw) (Human "merge-2") noOp headA0 headB0 d4
                        |> LawKit.dagBuilt

                    // Phase 302 — the lanes above the two merges are an independent pair where one
                    // can be drawn, so the criss-cross trial can fold clean and its shared-history
                    // law is asserted; drawn as before otherwise.
                    let c, d =
                        match
                            LawKit.drawIndependentPair
                                nodew
                                idw
                                gen
                                (Ops.footprint Policy.none (OpScope.plain nodew idw))
                                merged
                                rng
                        with
                        | Some p -> p
                        | None ->
                            let c = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 3 merged)
                            let d = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 3 merged)
                            c, d

                    let h1, d6 = chain "lane-a" c m1 d5
                    let h2, dag = chain "lane-b" d m2 d6
                    // `mergeBase` picks one of the two maximal common ancestors; the other branch is
                    // history both heads hold above it.
                    let mb = Dag.mergeBase dag h1 h2 |> Option.defaultValue genesis
                    let other = if mb = headA0 then b else a
                    "criss-cross", mb, h1, h2, dag, noOp :: c, noOp :: d, other
                | _ ->
                    let headB, dag = chain "lane-b" b genesis d2
                    "disjoint", genesis, headA0, headB, dag, a, b, []

            spread.NoteTree tree

            let result = Dag.reconcile fp dag baseId headA headB

            // determinism + order pinning: a pure function of (base, headA, headB); clean script pinned.
            determinism.Check(
                Dag.reconcile fp dag baseId headA headB = result,
                fun () -> at "reconcile is not a pure function of its inputs"
            )

            match result with
            | Ok script ->
                // Phase 302 — a shape is counted where its law is ASSERTED: on a clean fold. Counted
                // as built, a run whose every non-disjoint trial conflicted read the shared-history
                // law as reached.
                match shapeName with
                | "fast-forward" -> fastForward <- fastForward + 1
                | "duplicate-head" -> duplicateHead <- duplicateHead + 1
                | "criss-cross" -> crissCross <- crissCross + 1
                | _ -> disjoint <- disjoint + 1

                determinism.Check(
                    (script = shared @ exclA @ exclB),
                    fun () ->
                        at (
                            "clean script ≠ shared region ++ exclusive A ++ exclusive B (order pin, "
                            + shapeName
                            + ")"
                        )
                )

                if shapeName = "disjoint" then
                    // Phase 302 — the clean-fold count is the disjoint arm's, where `clean` is asserted;
                    // a clean fast-forward is the shared-history law's evidence, not this one's.
                    cleanFolds <- cleanFolds + 1
                    // clean-merge replay: script ≡ A-then-B ≡ B-then-A on the base tree (content hash).
                    let viaScript = applyAll script tree |> Result.map hashOf
                    let ab = applyAll a tree |> Result.bind (applyAll b) |> Result.map hashOf
                    let ba = applyAll b tree |> Result.bind (applyAll a) |> Result.map hashOf

                    clean.Check(
                        (match viaScript, ab, ba with
                         | Ok hs, Ok hab, Ok hba when hs = hab && hab = hba -> true
                         | _ -> false),
                        fun () ->
                            at (
                                sprintf
                                    "a conflict-free merge did not fold order-independently (script=%A ab=%A ba=%A)"
                                    viaScript
                                    ab
                                    ba
                            )
                    )
                else
                    // shared history once: the script from tryReplayTo(base) ≡ tryReplayTo(merge of the heads).
                    let m, dm =
                        Dag.merge (OpStream.canonical hashFn sw) (Human "merge") noOp headA headB dag
                        |> LawKit.dagBuilt

                    // Both heads are nodes the kit just built, so the only fault left is the domain's.
                    let replayRej (h: string) =
                        match Dag.tryReplayTo sw tree dm h with
                        | Ok st -> Ok st
                        | Error(Dag.ReplayFault.Rejected(_, rej)) -> Error rej
                        | Error f -> invalidOp (sprintf "the kit's own DAG did not replay: %A" f)

                    let viaScript =
                        replayRej baseId |> Result.bind (applyAll script) |> Result.map hashOf

                    let viaMerge = replayRej m |> Result.map hashOf

                    sharedOnce.Check(
                        (viaScript = viaMerge),
                        fun () ->
                            at (
                                sprintf
                                    "a clean %s script did not replay to the merge node (script=%A merge=%A)"
                                    shapeName
                                    viaScript
                                    viaMerge
                            )
                    )
            | Error cs ->
                conflictedFolds <- conflictedFolds + 1

                // the conflicted path returns exactly Dag.conflicts' report, nothing applied.
                conflicted.Check(
                    (cs = Dag.conflicts fp exclA exclB),
                    fun () -> at "Error payload ≠ Dag.conflicts report"
                )

            // footprint cross-validation: footprint-independent exclusive deltas ⇒ conflict-free (Ok).
            // Phase 302 — over two NON-EMPTY deltas: an empty delta is independent of anything, so a
            // fast-forward or a duplicate head met the guard every cycle while testing nothing.
            if
                not (List.isEmpty exclA)
                && not (List.isEmpty exclB)
                && Ops.independent
                    (Ops.footprint Policy.none (OpScope.plain nodew idw) exclA)
                    (Ops.footprint Policy.none (OpScope.plain nodew idw) exclB)
            then
                independentDeltas <- independentDeltas + 1

                cross.Check(
                    (match result with
                     | Ok _ -> true
                     | Error _ -> false),
                    fun () -> at "footprint-independent deltas were NOT reconciled clean"
                ))

        LawKit.results [ clean; sharedOnce; cross; conflicted; determinism ]
        @ [ LawKit.guard
                runner
                "reconcile outcome"
                [ "clean disjoint fold", cleanFolds; "conflicted fold", conflictedFolds ]
            LawKit.guard
                runner
                "reconcile shape"
                [ "disjoint", disjoint
                  "fast-forward", fastForward
                  "duplicate head", duplicateHead
                  "criss-cross", crissCross ]
            LawKit.guard
                runner
                "delta-pair independence and op kind"
                ([ "independent delta pair", independentDeltas; spread.Demand ] @ kinds.Demands) ]


    /// `reconcileLawsWith` pinned to `OpStream.defaultHash` — the laws and the guard are its.
    let reconcileLaws
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (encode: 'Node -> string)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        reconcileLawsWith nodew idw gen encode OpStream.defaultHash runner iterations

    // ---- confluence / interleaving law (Phase 80) ----
    // The coordination claim the agent-fleet substrate rests on: op-scripts `Ops.independent`
    // declares disjoint replay to the same tree under EVERY interleaving of their individual ops —
    // confluence. `footprintLaws` (Phase 78) proves the two whole-script sequential orders commute;
    // concurrent appenders produce arbitrary op-level interleavings, which is what this law samples.
    // Interleavings grow as C(m+n, m), so the law checks a bounded, deterministic, seed-replayable
    // sample (the two sequential extremes + uniform riffles) rather than enumerating.

    /// A uniform random interleaving of two lists, preserving each list's internal order: at every
    /// step the next element is drawn from either remainder with probability proportional to its
    /// length (the classic riffle — uniform over all C(m+n, m) interleavings). Deterministic in the
    /// rng, like `ConfRng.shuffle`.
    let private riffle (xs: 'a list) (ys: 'a list) (r0: ConfRng.T) : 'a list * ConfRng.T =
        let mutable a = xs
        let mutable b = ys
        let mutable acc = []
        let mutable r = r0

        while not (List.isEmpty a) || not (List.isEmpty b) do
            let na = List.length a
            let pick, r' = ConfRng.intBelow (na + List.length b) r
            r <- r'

            if pick < na then
                acc <- List.head a :: acc
                a <- List.tail a
            else
                acc <- List.head b :: acc
                b <- List.tail b

        List.rev acc, r

    /// The confluence / interleaving laws (Phase 80) with an **injectable footprint** — the teeth
    /// seam: a test injects a defective `footprintOf` (one that falsely declares dependent pairs
    /// independent) and watches the law bite. Domains call `concurrencyLaws`, which pins this to
    /// the real `Ops.footprint`.
    ///
    /// Over a seed-replayable sample it builds two applyable scripts `a`, `b` on a shared tree (the
    /// `footprintLaws` construction) and, for every pair `footprintOf` + `Ops.independent` declares
    /// **independent**, checks each sampled interleaving (the two sequential extremes `a @ b` /
    /// `b @ a` plus 8 uniform riffles — the documented bound):
    ///
    ///  - **interleaving totality** — every sampled interleaving applies cleanly (no rejection):
    ///    independence must survive any op-level schedule, not just whole-script sequencing;
    ///  - **confluence** — every sampled interleaving replays to the content-hash-equal tree
    ///    (the Phase-06 encoder hash) of the sequential `a @ b` reference order;
    ///  - **coverage** — the sample exercised at least one non-empty independent pair, and every
    ///    op kind (a vacuity guard, in `SampleAdequacy`'s words since Phase 297: a run whose
    ///    generator never yields an independent pair certifies nothing, and says so instead of
    ///    reporting a hollow green).
    ///
    /// **Honesty boundary (the Phase 52 discipline): sufficiency, not necessity.** Independence is
    /// *sufficient* for confluence, never *necessary* — a pair NOT declared independent is
    /// **skipped, not asserted** (a dependent pair may or may not commute; the law makes no claim
    /// about it). See STABILITY.md "Confluence / interleaving law".
    ///
    /// The injected `footprintOf` sits last before `seed`, under the kit's `…With` rule (Phase 330;
    /// it was first until then, and no forward keeps that order).
    let concurrencyLawsWith
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (encode: 'Node -> string)
        (footprintOf: SkeletonOp<'Node, 'Id> list -> Footprint)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let hashOf = Tree.encodeHash nodew encode
        // The documented bound: 8 sampled riffles + the two sequential extremes per pair.
        let riffleSamples = 8

        let totality =
            LawKit.LawCell(
                "interleaving totality (every sampled interleaving of an independent pair applies cleanly)",
                Some "independent pair (coverage) and op kind"
            )

        let confluence =
            LawKit.LawCell(
                "confluence (every sampled interleaving of an independent pair replays content-hash-equal)",
                Some "independent pair (coverage) and op kind"
            )

        let mutable independentPairs = 0
        // Phase 297 — the kind of every DRAWN op, folded into the coverage guard below.
        let kinds = LawKit.OpKindTally()
        // Phase 302 — does `encode` tell drawn nodes apart at all? See `LawKit.EncodeSpread`.
        let spread = LawKit.EncodeSpread(nodew, encode)

        LawKit.run runner iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            let a = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)
            let b = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 4 tree)
            spread.NoteTree tree

            // Phase 302 — where the drawn pair interferes, a short independent pair is drawn instead
            // (bounded): measured at the reference witness, independent pairs of four-op scripts
            // arose about once in three hundred draws.
            let pair =
                if
                    not (List.isEmpty a)
                    && not (List.isEmpty b)
                    && Ops.independent (footprintOf a) (footprintOf b)
                then
                    Some(a, b)
                else
                    LawKit.drawIndependentPair nodew idw gen footprintOf tree rng

            match pair with
            | None -> ()
            | Some(a, b) ->
                independentPairs <- independentPairs + 1

                let mutable interleavings = [ a @ b; b @ a ]

                for _ in 1..riffleSamples do
                    let ops, r' = riffle a b rng.State
                    rng.State <- r'
                    interleavings <- ops :: interleavings

                match
                    Ops.applyAll Policy.none (OpScope.plain nodew idw) (a @ b) tree
                    |> Result.map hashOf
                with
                | Error rej ->
                    totality.Check(
                        false,
                        fun () ->
                            at (
                                sprintf
                                    "the sequential a@b order of an INDEPENDENT pair failed to apply (%A; a=%A b=%A)"
                                    rej
                                    a
                                    b
                            )
                    )
                | Ok refHash ->
                    for ops in interleavings do
                        match Ops.applyAll Policy.none (OpScope.plain nodew idw) ops tree with
                        | Error rej ->
                            totality.Check(
                                false,
                                fun () ->
                                    at (
                                        sprintf
                                            "an interleaving of an INDEPENDENT pair failed to apply (%A; a=%A b=%A ops=%A)"
                                            rej
                                            a
                                            b
                                            ops
                                    )
                            )
                        | Ok t ->
                            totality.Saw()

                            confluence.Check(
                                hashOf t = refHash,
                                fun () ->
                                    at (
                                        sprintf
                                            "an interleaving of an INDEPENDENT pair replayed to a different tree (a=%A b=%A ops=%A)"
                                            a
                                            b
                                            ops
                                    )
                            ))

        LawKit.results [ totality; confluence ]
        @ [ LawKit.guard
                runner
                "independent pair (coverage) and op kind"
                ([ "independent pair", independentPairs; spread.Demand ] @ kinds.Demands) ]

    /// The confluence / interleaving laws (Phase 80) pinned to the real `Ops.footprint` — the shape
    /// a domain runs. See `concurrencyLawsWith` for the law text, the sampling bound, and the
    /// sufficiency-not-necessity honesty boundary.
    let concurrencyLaws
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (encode: 'Node -> string)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        concurrencyLawsWith nodew idw gen encode (Ops.footprint Policy.none (OpScope.plain nodew idw)) runner iterations

    // ---- proposal arbitration (Phase 85) ----
    // The teeth on `Arbitration.arbitrate`: a deterministic, total partition of N op-script
    // proposals against one base tree — permutation-invariant, a pairwise-independent accepted
    // set, every rejection typed + actionable (GP5), and the accepted scripts confluent in
    // any order.

    /// The proposal-arbitration laws (Phase 85) — over `Arbitration.arbitrate` (which lived at
    /// `AiSurface.arbitrate` until Phase 192; this family's name and signature did not move).
    /// Certifies:
    /// **determinism + permutation invariance** (arbitrating the same proposals shuffled yields
    /// the identical `Arbitration` — the pinned ascending-id order decides, never input order);
    /// **total partition** (every input proposal lands in exactly one of accepted / rejected —
    /// nothing dropped, nothing duplicated); **pairwise independence** (every accepted pair's
    /// footprints are `Ops.independent`); **rejection actionability** (an `Inapplicable`
    /// carries exactly the `Ops.canApplyAll` envelope against the base; a `Conflicts` cites a
    /// non-empty subset of ACCEPTED ids each of which genuinely interferes); and **any-order
    /// confluence** (the accepted scripts apply green in the pinned order, its reverse, and a
    /// random shuffle — all to the same content-hashed tree, and `MergedScript` reproduces it);
    /// and **id uniqueness is the invariance hypothesis** (Phase 157 — `Arbitration.duplicateIds`
    /// names exactly the ids carried more than once, it is empty on every set the permutation
    /// law above is certified over, and a proposal set carrying one id twice makes arrival order
    /// OBSERVABLE: the same proposals in two orders arbitrate differently. `proofs/Arbitrate.fst`
    /// proves the invariance under that hypothesis and that it cannot be dropped).
    /// The confluence law asserts the whole-script any-order claim directly; `concurrencyLaws`
    /// (Phase 80) is the stronger op-level-interleaving form of the same claim for independent
    /// pairs — a domain that arbitrates runs both. Seed-replayable; `'Node` needs equality.
    /// `encode` is the per-node canonical encoder for the content-hash comparison (as
    /// `footprintLaws`). Opt-in like `footprintLaws` — a domain that arbitrates proposals
    /// runs it.
    let arbitrationLaws
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (encode: 'Node -> string)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let hashOf = Tree.encodeHash nodew encode

        let permutation =
            LawKit.LawCell "arbitrate determinism + input-permutation invariance (the pinned order decides)"

        let partition =
            LawKit.LawCell "arbitrate is a total partition (every proposal lands in exactly one bucket)"

        let independence =
            LawKit.LawCell "the accepted set is pairwise independent (Ops.independent)"

        let actionability =
            LawKit.LawCell
                "every rejection is actionable (Inapplicable = the canApplyAll envelope; Conflicts cites interfering accepted ids)"

        let confluence =
            LawKit.LawCell "the accepted scripts apply confluently in any order (the whole-script any-order claim)"
        // Phase 157 — the id-uniqueness hypothesis. `twinsSeen` is its own vacuity guard: the
        // observability half only runs on a set holding an applicable, self-interfering proposal.
        let uniqueness =
            LawKit.LawCell
                "id uniqueness is the invariance hypothesis (duplicateIds is exact and empty on the certified sets; a repeated id makes arrival order observable)"

        let mutable twinsSeen = 0
        // Phase 121 — pairwise independence and any-order confluence are trivially true of an EMPTY
        // accepted set, and the actionability law quantifies over rejections. A sample that never
        // accepted, or never rejected, certifies those green having never applied them.
        let mutable acceptedSeen = 0
        let mutable rejectedSeen = 0
        // Phase 302 — the actionability law has two halves, and a run whose only rejections were
        // the built inapplicable proposals never checked a `Conflicts` citation.
        let mutable conflictsSeen = 0
        // Phase 297 — the kind of every DRAWN op, folded into the guard below.
        let kinds = LawKit.OpKindTally()
        // Phase 302 — does `encode` tell drawn nodes apart at all? See `LawKit.EncodeSpread`.
        let spread = LawKit.EncodeSpread(nodew, encode)

        let mkProposal id ops : OpScriptProposal<'Node, 'Id> =
            { Id = id
              Holder = sprintf "agent-%d" id
              Ops = ops }

        LawKit.run runner iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            spread.NoteTree tree
            let extra = rng.IntBelow 4
            let count = extra + 2 // 2..5 proposals

            // Proposals off one base: applyable scripts (which frequently share parents, so
            // conflicts arise naturally) + ~1-in-4 corrupted into a provably-inapplicable
            // script (an op addressing an id the base tree does not carry).
            let mutable proposals = []

            for k in 1..count do
                let script = rng.Draw(LawKit.collectScript (Some kinds) nodew idw gen 3 tree)
                let corrupt = rng.IntBelow 4

                let ops =
                    if corrupt = 0 then
                        let baseIds = Tree.ids nodew tree |> List.map idw.ToString |> Set.ofList
                        let ghost = rng.Draw(gen.FreshNode baseIds)
                        script @ [ RemoveNode(nodew.Id ghost) ]
                    else
                        script

                proposals <- proposals @ [ mkProposal k ops ]

            let result =
                Arbitration.arbitrate Policy.none (OpScope.plain nodew idw) tree proposals

            // determinism + permutation invariance: shuffled input ⇒ identical Arbitration.
            let shuffled = rng.Shuffle proposals

            permutation.Check(
                Arbitration.arbitrate Policy.none (OpScope.plain nodew idw) tree shuffled = result
                && Arbitration.arbitrate Policy.none (OpScope.plain nodew idw) tree proposals = result,
                fun () -> at "arbitrate is not deterministic / permutation-invariant"
            )

            // Phase 157 — id uniqueness IS the permutation law's hypothesis. The check is held to
            // an independent recount; it is empty on the set the law above just ran over; and a
            // twin — the same id and script under another holder — makes arrival order observable.
            let recount (ps: OpScriptProposal<'Node, 'Id> list) =
                let ids = ps |> List.map _.Id

                ids
                |> List.filter (fun x -> (ids |> List.filter (fun y -> y = x) |> List.length) > 1)
                |> List.distinct
                |> List.sort

            uniqueness.Check(
                Arbitration.duplicateIds proposals = [],
                fun () -> at "duplicateIds is non-empty on an id-unique proposal set"
            )

            let selfInterfering (p: OpScriptProposal<'Node, 'Id>) =
                match Ops.canApplyAll Policy.none (OpScope.plain nodew idw) p.Ops tree with
                | Error _ -> false
                | Ok() ->
                    let fp = Ops.footprint Policy.none (OpScope.plain nodew idw) p.Ops
                    not (Ops.independent fp fp)

            match proposals |> List.tryFind selfInterfering with
            | None -> ()
            | Some p ->
                twinsSeen <- twinsSeen + 1
                let twin = { p with Holder = p.Holder + "-twin" }
                let twinLast = proposals @ [ twin ]
                let twinFirst = twin :: proposals

                uniqueness.Check(
                    Arbitration.duplicateIds twinLast = [ p.Id ]
                    && Arbitration.duplicateIds twinLast = recount twinLast
                    && Arbitration.duplicateIds twinFirst = recount twinFirst,
                    fun () -> at (sprintf "duplicateIds did not name exactly the repeated id %d" p.Id)
                )

                uniqueness.Check(
                    Arbitration.arbitrate Policy.none (OpScope.plain nodew idw) tree twinLast
                    <> Arbitration.arbitrate Policy.none (OpScope.plain nodew idw) tree twinFirst,
                    fun () ->
                        at (
                            sprintf
                                "a repeated id (%d) left arrival order unobservable — the hypothesis would be decoration"
                                p.Id
                        )
                )

            // total partition: accepted + rejected = input, each exactly once.
            let acceptedIds = result.Accepted |> List.map _.Id
            let rejectedIds = result.Rejected |> List.map (fun (p, _) -> p.Id)
            acceptedSeen <- acceptedSeen + List.length acceptedIds
            rejectedSeen <- rejectedSeen + List.length rejectedIds
            let inputIds = proposals |> List.map _.Id |> List.sort

            partition.Check(
                List.sort (acceptedIds @ rejectedIds) = inputIds,
                fun () -> at "accepted+rejected ≠ input (dropped or duplicated)"
            )

            // pairwise independence of the accepted set.
            let acceptedFps =
                result.Accepted
                |> List.map (fun p -> p.Id, Ops.footprint Policy.none (OpScope.plain nodew idw) p.Ops)

            let pairwise =
                acceptedFps
                |> List.forall (fun (ida, fa) ->
                    acceptedFps |> List.forall (fun (idb, fb) -> ida = idb || Ops.independent fa fb))

            independence.Check(pairwise, fun () -> at "the accepted set is not pairwise independent")

            // rejection actionability (GP5).
            for p, reason in result.Rejected do
                match reason with
                | Inapplicable(ix, rej) ->
                    actionability.Check(
                        Ops.canApplyAll Policy.none (OpScope.plain nodew idw) p.Ops tree = Error(ix, rej),
                        fun () -> at (sprintf "Inapplicable ≠ the canApplyAll envelope (proposal %d)" p.Id)
                    )
                | Conflicts(ids, _) ->
                    conflictsSeen <- conflictsSeen + 1
                    let fp = Ops.footprint Policy.none (OpScope.plain nodew idw) p.Ops

                    let citesInterferingAccepted =
                        not (List.isEmpty ids)
                        && ids
                           |> List.forall (fun cid ->
                               match acceptedFps |> List.tryFind (fun (aid, _) -> aid = cid) with
                               | Some(_, afp) -> not (Ops.independent fp afp)
                               | None -> false)

                    actionability.Check(
                        citesInterferingAccepted,
                        fun () ->
                            at (sprintf "Conflicts cites a non-accepted or non-interfering id (proposal %d)" p.Id)
                    )

            // any-order confluence: pinned, reversed, and shuffled application orders all
            // succeed and agree (content hash) — and MergedScript reproduces the same tree.
            let scripts = result.Accepted |> List.map _.Ops

            let applyIn (order: SkeletonOp<'Node, 'Id> list list) =
                order
                |> List.fold
                    (fun acc s -> acc |> Result.bind (Ops.applyAll Policy.none (OpScope.plain nodew idw) s))
                    (Ok tree)
                |> Result.map hashOf

            let shuffledScripts = rng.Shuffle scripts

            let viaMerged =
                Ops.applyAll Policy.none (OpScope.plain nodew idw) result.MergedScript tree
                |> Result.map hashOf

            confluence.Check(
                (match applyIn scripts, applyIn (List.rev scripts), applyIn shuffledScripts, viaMerged with
                 | Ok a, Ok b, Ok c, Ok d when a = b && b = c && c = d -> true
                 | _ -> false),
                fun () -> at "the accepted scripts did not apply confluently"
            ))

        // Phase 157 — the observability half is the law's own vacuity guard: a sample that never
        // produced a twin certifies the hypothesis by decoration, and says so. An in-loop
        // counterexample, being first, takes precedence.
        if twinsSeen = 0 then
            uniqueness.Fail(
                sprintf
                    "seed=%d: %d iterations produced no applicable self-interfering proposal to twin — the observability half never ran"
                    runner.Seed
                    iterations
            )

        LawKit.results [ permutation; partition; independence; actionability; confluence; uniqueness ]
        @ [ LawKit.guard
                runner
                "arbitration bucket and op kind"
                ([ "accepted proposal", acceptedSeen
                   "rejected proposal", rejectedSeen
                   "conflicts rejection", conflictsSeen
                   spread.Demand ]
                 @ kinds.Demands) ]
