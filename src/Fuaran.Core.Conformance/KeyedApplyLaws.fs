namespace Fuaran.Core

// The keyed-apply family (Phase 286): the engine's own refusal over a domain's keyed positions,
// held to the domain's own check. Its own topic file because it is a NEW family; the keyed-id
// family it builds on (Phase 189's `keyedChildrenLaws`) stays in `AlgebraTreeLaws.fs`, which owns it.

module internal KeyedApplyLaws =

    /// The arm a domain may declare unreachable (Phase 798): the one that asks whether rebuilding a keyed
    /// holder's structural children leaves its keyed positions alone.
    [<Literal>]
    let keyedContainerArm = "keyed holder that can hold children"

    /// **The keyed witness reaches the apply path, certified** (Phase 286).
    ///
    /// Phase 189 let a domain DECLARE its keyed positions and certified the domain's own id check
    /// against that declaration (`keyedChildrenLaws`). Phase 286 hands the same declaration to the
    /// engine: the engine under `OpScope.keyed` locates through `Tree.traversal` and refuses a
    /// `DuplicateId` over the keyed walk. This family certifies the three things that makes true of
    /// a domain, and none of them is a law the domain could pass by declaring nothing it holds:
    ///
    /// - **The witness laws `Tree.traversal` rebuilds through.** `ReplaceKeyedChildren` puts a
    ///   node's own keyed children back unchanged; it places a same-length list position for
    ///   position and leaves `Children` alone; and `ReplaceChildren` leaves the keyed positions
    ///   alone. A witness that breaks one of these makes every walk below a keyed position rebuild
    ///   a different tree from the one it read.
    /// - **The engine's refusal and the domain's own full walk AGREE.** An insert is refused as
    ///   `DuplicateId` by the keyed engine exactly when `KeyedWitness.IdsUnique` refuses the
    ///   tree the unkeyed engine builds from it. The collisions are BUILT through
    ///   `PlaceKeyedChild`, never drawn (a generator's contract is a fresh id, so a drawn sample
    ///   cannot carry one): an id held keyed in the tree against a structural graft, an id held
    ///   structurally against a graft that carries it keyed, and an id held keyed on both sides —
    ///   the three shapes the unkeyed engine is blind to. A clean insert is the arm that keeps the
    ///   law from passing for an engine that refuses everything.
    /// - **Declaring nothing changes nothing.** With `KeyedChildren = fun _ -> []`,
    ///   `Ops.apply` / `Ops.canApply` under the keyed scope answer exactly what they answer under the
    ///   contained one, over every op kind the kit draws.
    /// - **A lock on a holder covers its keyed subtree** (Phase 517). Under the keyed scope the write
    ///   gate reads a target's ancestors along the keyed walk, so locking a node that holds keyed
    ///   positions refuses every non-batch op drawn across the keyed walk with a target at or below
    ///   it — a write the keyed engine would otherwise apply inside the locked holder.
    /// - **A script the gate admits leaves every locked subtree as it was** (Phase 1015, D329). The law
    ///   above reads the gate's targets; this one reads the tree. A script of drawn ops and built
    ///   rewrites, each rewrite replacing one keyed subtree of a holder, is applied through the gate
    ///   under a lock on a node it replaces or on any other: where it lands, each locked id finds
    ///   the same subtree before and after, or is absent from both.
    /// - **The keyed engine is one engine, and it keeps the keyed walk well formed.** Over ops
    ///   drawn across the keyed walk — parents, targets and updates that sit in or below a keyed
    ///   position — the keyed dry run agrees with the keyed apply (accept/reject and
    ///   the envelope), and an op it accepts into a tree whose keyed walk repeats no id leaves one
    ///   that repeats none. The second is the sampled form of `keyed_apply_preserves_wf` over every
    ///   op kind, the `UpdateNode` payload check included, which the model does not reach.
    ///
    /// **A witness that declares NO keyed position passes the keyed arms VACUOUSLY and the report
    /// says so**, in `keyedChildrenLaws`' words — while the identity law, which needs no
    /// declaration, is asserted all the same.
    ///
    /// **A domain whose keyed holders hold no structural children** never reaches `keyedContainerArm`, whatever
    /// its generator draws (Phase 798). It says so in `unreachable`, with its reason, and the guard stops
    /// demanding that one arm. The run looks for a node that refutes it: among every node drawn, and among the
    /// nodes the domain's own `PlaceKeyedChild` builds. An arm nobody declared is demanded as before.
    let keyedApplyLawsWith
        (keyw: KeyedWitness<'Node, 'Id>)
        (nodew: NodeWitness<'Node, 'Id>)
        (idw: IdWitness<'Id>)
        (gen: OpGen<'Node, 'Id>)
        (unreachable: (string * string) list)
        (runner: LawKit.Runner)
        (iterations: int)
        : LawResult list =
        let canHold = LawKit.canHoldOf gen
        let t = Tree.traversal nodew keyw

        let unkeyed =
            { keyw with
                KeyedChildren = fun _ -> []
                ReplaceKeyedChildren = fun n _ -> n }

        let restores = LawKit.LawCell "ReplaceKeyedChildren n (KeyedChildren n) = n"

        let placesInOrder =
            LawKit.LawCell(
                "ReplaceKeyedChildren places a same-length list position for position and leaves Children where they were",
                Some "built arm and op kind"
            )

        let structuralLeavesKeyed =
            LawKit.LawCell("ReplaceChildren leaves the keyed positions where they were", Some "built arm and op kind")

        let agreement =
            LawKit.LawCell(
                "the keyed apply refuses an insert as DuplicateId exactly when the domain's id check refuses the tree the unkeyed engine builds",
                Some "built arm and op kind"
            )

        let identity =
            LawKit.LawCell
                "with no keyed position declared, the keyed apply and the keyed canApply answer exactly what the contained apply and the contained canApply answer"

        let mutable keyedHolders = 0
        let mutable keyedContainers = 0
        let mutable containersMet = 0
        let mutable cleanInserts = 0
        let mutable keyedInTree = 0
        let mutable keyedInGraft = 0
        let mutable keyedBoth = 0
        let mutable acceptedKeyed = 0

        let dryRun =
            LawKit.LawCell
                "the keyed canApply ≡ the keyed apply (accept/reject + envelope) over ops drawn across the keyed walk"

        let keyedPreservation =
            LawKit.LawCell(
                "an op the keyed apply accepts keeps a tree well formed over its keyed walk",
                Some "built arm and op kind"
            )

        let keyedLock =
            LawKit.LawCell(
                "under the keyed scope, a lock on a node refuses every non-batch op with a target in its subtree along the keyed walk",
                Some "built arm and op kind"
            )

        let mutable lockedWrites = 0

        let lockedSubtree =
            LawKit.LawCell(
                "under the keyed scope, a script the write gate admits leaves every locked subtree as it was",
                Some "built arm and op kind"
            )

        let mutable admittedScripts = 0
        let mutable replacedLocks = 0

        let mutable declaredKeyed = 0
        let mutable placementsTaken = 0
        let kinds = LawKit.OpKindTally()

        let keyOf (n: 'Node) = idw.ToString(nodew.Id n)

        let keyedKeysOf (n: 'Node) =
            Tree.keyedIds nodew keyw n |> List.map idw.ToString

        let structuralKeysOf (n: 'Node) = nodew.Children n |> List.map keyOf

        /// A keyed holder that holds structural children, or may: what the declaration says there is none of.
        let meetContainer (n: 'Node) =
            if
                not (List.isEmpty (keyw.KeyedChildren n))
                && (canHold n || not (List.isEmpty (nodew.Children n)))
            then
                containersMet <- containersMet + 1

        /// Place `id` in a keyed position of `n` through the domain's own `PlaceKeyedChild`.
        ///
        /// Deliberately NOT filtered to placements the declaration then reports (the filter
        /// `keyedChildrenLaws` applies): a position the domain can place into and `KeyedChildren`
        /// does not report is exactly the defect the agreement law exists to find — the domain's
        /// walk sees the collision, the engine does not. A placement that placed nothing is
        /// harmless here: it builds no collision, so both sides accept and the arm is not counted.
        let place (n: 'Node) (id: 'Id) : 'Node option =
            match keyw.PlaceKeyedChild n id with
            | Some rebuilt ->
                placementsTaken <- placementsTaken + 1
                meetContainer rebuilt
                Some rebuilt
            | None -> None

        /// Splice a rebuilt node back over the structural surface, only where the rebuild kept the
        /// node's identity and kind (a placement that moved either is a declaration defect).
        let spliceIn (original: 'Node) (rebuilt: 'Node) (tree: 'Node) : 'Node option =
            if
                idw.Equals (nodew.Id rebuilt) (nodew.Id original)
                && nodew.KindTag rebuilt = nodew.KindTag original
            then
                Tree.updateNode nodew idw (nodew.Id original) (fun _ -> rebuilt) tree
            else
                None

        LawKit.run runner iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            let keyedNodes = Tree.preorder t tree
            let surfaceNodes = Tree.preorder nodew tree
            List.iter meetContainer keyedNodes

            declaredKeyed <-
                declaredKeyed
                + (keyedNodes |> List.sumBy (fun n -> List.length (keyedKeysOf n)))

            // ---- the witness laws the traversal rebuilds through ----
            let n = rng.Choose keyedNodes
            let ks = keyw.KeyedChildren n

            restores.Check(
                keyw.ReplaceKeyedChildren n ks = n,
                fun () -> at (sprintf "rebuilding %s over its own keyed children changed it" (keyOf n))
            )

            if not (List.isEmpty ks) then
                keyedHolders <- keyedHolders + 1
                let reversed = List.rev ks
                let placed = keyw.ReplaceKeyedChildren n reversed

                placesInOrder.Check(
                    keyedKeysOf placed = List.map keyOf reversed
                    && structuralKeysOf placed = structuralKeysOf n,
                    fun () ->
                        at (
                            sprintf
                                "placing %A in the keyed positions of %s gave keyed %A and children %A (children were %A)"
                                (List.map keyOf reversed)
                                (keyOf n)
                                (keyedKeysOf placed)
                                (structuralKeysOf placed)
                                (structuralKeysOf n)
                        )
                )

                if canHold n then
                    // Phase 302 — counted apart from `keyedHolders`: this arm is gated again, on the
                    // holder also holding structural children, and a witness whose keyed holders are
                    // all leaves never asserted it.
                    keyedContainers <- keyedContainers + 1
                    let rebuilt = nodew.ReplaceChildren n (List.rev (nodew.Children n))

                    structuralLeavesKeyed.Check(
                        keyedKeysOf rebuilt = keyedKeysOf n,
                        fun () ->
                            at (
                                sprintf
                                    "rebuilding the children of %s moved its keyed positions from %A to %A"
                                    (keyOf n)
                                    (keyedKeysOf n)
                                    (keyedKeysOf rebuilt)
                            )
                    )

            // ---- the engine's refusal against the domain's own check (built) ----
            let taken = Tree.idsKeyed nodew keyw tree |> List.map idw.ToString |> Set.ofList
            let fresh = rng.Draw(gen.FreshNode taken)
            let freshId = nodew.Id fresh
            List.iter meetContainer (Tree.preorder t fresh)
            let other = rng.Draw(gen.FreshNode(Set.add (idw.ToString freshId) taken))
            let holder = rng.Choose surfaceNodes
            let victim = rng.Choose surfaceNodes

            // An arm is COUNTED only where it exhibited what it is for: a collision the domain's
            // own walk refuses, or, for the clean insert, a tree it accepts.
            let agree (arm: string) (collision: bool) (count: unit -> unit) (pre: 'Node) (graft: 'Node) =
                match pre |> Tree.preorder nodew |> List.filter canHold with
                | [] -> ()
                | parents ->
                    let parent = rng.Choose parents
                    let op = InsertChild(nodew.Id parent, graft)

                    match Ops.apply Policy.none (OpScope.contained canHold nodew idw) op pre with
                    | Error _ -> ()
                    | Ok built ->
                        let domainRefuses = not (keyw.IdsUnique built)

                        if domainRefuses = collision then
                            count ()

                        let keyed = Ops.apply Policy.none (OpScope.keyed keyw canHold nodew idw) op pre

                        let engineRefuses =
                            match keyed with
                            | Error(DuplicateId _) -> true
                            | _ -> false

                        agreement.Check(
                            (domainRefuses = engineRefuses),
                            fun () ->
                                at (
                                    sprintf
                                        "%s: inserting %s under %s — %s %s the tree the unkeyed engine builds, and the keyed apply answered %A; the engine's refusal and the domain's own walk disagree, so either the declaration misses a position %s walks or the engine walks one it does not"
                                        arm
                                        (keyOf graft)
                                        (keyOf parent)
                                        keyw.Surface
                                        (if domainRefuses then "REFUSES" else "accepts")
                                        keyed
                                        keyw.Surface
                                )
                        )

            // the clean insert: nothing collides, so neither refuses
            agree "clean insert" false (fun () -> cleanInserts <- cleanInserts + 1) tree fresh

            // an id held KEYED in the tree, grafted STRUCTURALLY
            match place holder freshId |> Option.bind (fun rb -> spliceIn holder rb tree) with
            | Some withKeyed ->
                agree
                    "keyed in the tree, structural in the graft"
                    true
                    (fun () -> keyedInTree <- keyedInTree + 1)
                    withKeyed
                    fresh

                // and the same id grafted KEYED as well: keyed on both sides
                match place other freshId with
                | Some carrier ->
                    agree
                        "keyed in the tree and in the graft"
                        true
                        (fun () -> keyedBoth <- keyedBoth + 1)
                        withKeyed
                        carrier
                | None -> ()
            | None -> ()

            // an id held STRUCTURALLY in the tree, grafted KEYED
            match place fresh (nodew.Id victim) with
            | Some carrier ->
                agree
                    "structural in the tree, keyed in the graft"
                    true
                    (fun () -> keyedInGraft <- keyedInGraft + 1)
                    tree
                    carrier
            | None -> ()

            // ---- declaring nothing changes nothing (drawn, every op kind) ----
            let op = rng.Draw(LawKit.genOp nodew idw gen tree)
            kinds.Note op
            let plain = Ops.apply Policy.none (OpScope.contained canHold nodew idw) op tree

            let viaKeyed =
                Ops.apply Policy.none (OpScope.keyed unkeyed canHold nodew idw) op tree

            let plainDry =
                Ops.canApply Policy.none (OpScope.contained canHold nodew idw) op tree

            let keyedDry =
                Ops.canApply Policy.none (OpScope.keyed unkeyed canHold nodew idw) op tree

            identity.Check(
                (plain = viaKeyed && plainDry = keyedDry),
                fun () ->
                    at (
                        sprintf
                            "%A: the contained apply gave %A and the keyed apply %A; the contained canApply gave %A and the keyed canApply %A"
                            op
                            plain
                            viaKeyed
                            plainDry
                            keyedDry
                    )
            )

            // ---- the keyed engine over ops that address the keyed walk (drawn) ----
            let kop = rng.Draw(LawKit.genOp t idw gen tree)
            let applied = Ops.apply Policy.none (OpScope.keyed keyw canHold nodew idw) kop tree
            let dry = Ops.canApply Policy.none (OpScope.keyed keyw canHold nodew idw) kop tree

            dryRun.Check(
                (Result.map ignore applied = dry),
                fun () -> at (sprintf "%A: the keyed apply gave %A, the keyed dry run %A" kop applied dry)
            )

            // ---- the keyed write gate (Phase 517): a lock on a holder covers its keyed subtree ----
            let scope = OpScope.keyed keyw canHold nodew idw

            match kop, keyedNodes |> List.filter (fun n -> not (List.isEmpty (keyw.KeyedChildren n))) with
            | Batch _, _
            | _, [] -> ()
            | _, holders ->
                let locked = keyOf (rng.Choose holders)
                let targets = WriteGate.targetsOf scope kop tree

                let underLock (target: string) =
                    match Tree.path t idw (idw.OfString target) tree with
                    | Some path -> path |> List.exists (fun i -> idw.ToString i = locked)
                    | None -> false

                if targets |> Set.exists underLock then
                    lockedWrites <- lockedWrites + 1

                    keyedLock.Check(
                        Result.isError (WriteGate.decide (WriteGate.lockOnly [ locked ]) scope kop tree),
                        fun () ->
                            at (
                                sprintf
                                    "locking %s did not refuse %A, whose targets %A lie below it"
                                    locked
                                    kop
                                    targets
                            )
                    )

            match applied with
            | Ok after when Tree.wellFormedKeyed nodew keyw idw tree = Tree.Structural ->
                acceptedKeyed <- acceptedKeyed + 1

                match Tree.wellFormedKeyed nodew keyw idw after with
                // The match IS the assertion: a structural result is the evidence (`Saw`), and every other
                // arm below records its counterexample.
                | Tree.Structural -> keyedPreservation.Saw()
                | Tree.RepeatedId d ->
                    keyedPreservation.Check(
                        false,
                        fun () ->
                            at (
                                sprintf
                                    "an ACCEPTED %A left a tree whose keyed walk carries %s twice"
                                    kop
                                    (idw.ToString d)
                            )
                    )
            | _ -> ())

        // ---- the write gate read off the tree (Phase 1015) ----
        // A stream of its own, so every draw above replays unchanged.
        LawKit.run (runner.Fork 1015) iterations (fun rng _ at ->
            let tree = rng.Draw gen.Tree
            let scope = OpScope.keyed keyw canHold nodew idw
            let keysOf (n: 'Node) = Tree.ids t n |> List.map idw.ToString

            /// A rewrite of a drawn holder with a fresh node in one of its keyed positions, and the
            /// ids of the subtree that stood there.
            let rewrite (cur: 'Node) =
                match
                    Tree.preorder t cur
                    |> List.filter (fun n -> not (List.isEmpty (keyw.KeyedChildren n)))
                with
                | [] -> None
                | holders ->
                    let holder = rng.Choose holders
                    let held = keyw.KeyedChildren holder
                    let slot = rng.IntBelow(List.length held)
                    let fresh = rng.Draw(gen.FreshNode(Set.ofList (keysOf cur)))
                    let placed = held |> List.mapi (fun i k -> if i = slot then fresh else k)
                    Some(UpdateNode(keyw.ReplaceKeyedChildren holder placed), keysOf held[slot])

            // each step is drawn against the tree the steps before it left, and kept where it applies
            let step (cur: 'Node, ops, replaced) _ =
                let op, gone =
                    match (if rng.IntBelow 2 = 0 then rewrite cur else None) with
                    | Some built -> built
                    | None -> rng.Draw(LawKit.genOp t idw gen cur), []

                match Ops.apply Policy.none scope op cur with
                | Ok next -> next, op :: ops, gone @ replaced
                | Error _ -> cur, ops, replaced

            let _, ops, replaced = List.fold step (tree, [], []) [ 1..3 ]
            let script = Batch(List.rev ops)

            let locked =
                match replaced with
                | _ :: _ when rng.IntBelow 2 = 0 -> rng.Choose replaced
                | _ -> rng.Choose(keysOf tree)

            if List.contains locked replaced then
                replacedLocks <- replacedLocks + 1

            match WriteGate.applyGated (WriteGate.lockOnly [ locked ]) Policy.none scope script tree with
            | Ok after ->
                if not (List.isEmpty ops) then
                    admittedScripts <- admittedScripts + 1

                let found = Tree.tryFind t idw (idw.OfString locked)

                lockedSubtree.Check(
                    (found tree = found after),
                    fun () ->
                        at (
                            sprintf
                                "with %s locked the gate admitted %A, which took the locked subtree from %A to %A"
                                locked
                                script
                                (found tree)
                                (found after)
                        )
                )
            | Error _ -> ())

        let cells =
            [ restores
              placesInOrder
              structuralLeavesKeyed
              agreement
              identity
              dryRun
              keyedPreservation
              keyedLock
              lockedSubtree ]

        let declared, lines =
            SampleAdequacy.settleUnreachable
                runner.Family.Label
                runner.Seed
                [ keyedContainerArm, containersMet ]
                unreachable

        if declaredKeyed = 0 && placementsTaken = 0 then
            // Vacuous BY DECLARATION for the keyed arms — the `keyedChildrenLaws` verdict, in its
            // words, as a `Declared` result beside the op-kind guard (Phase 515; it was prose on the
            // guard's dimension). The identity law needs no declaration and was asserted on every
            // iteration, so the op-kind guard still reads it.
            LawKit.results cells
            @ [ LawKit.declared
                    runner
                    "keyed position"
                    "the witness declares NO keyed position, so the keyed laws are vacuous BY DECLARATION"
                LawKit.guard runner "op kind" kinds.Demands ]
            @ lines
        else
            let beside, demanded =
                [ "node holding a keyed position", keyedHolders
                  keyedContainerArm, keyedContainers
                  "clean insert", cleanInserts
                  "keyed in the tree, structural in the graft", keyedInTree
                  "structural in the tree, keyed in the graft", keyedInGraft
                  "keyed in the tree and in the graft", keyedBoth
                  "accepted op over the keyed walk", acceptedKeyed
                  "op writing under a locked keyed holder", lockedWrites
                  "script admitted beside a lock", admittedScripts
                  "script replacing a locked keyed node", replacedLocks ]
                |> List.partition (fun (arm, _) -> Set.contains arm declared)

            LawKit.results cells
            @ [ LawKit.guardBeside runner "built arm and op kind" (demanded @ kinds.Demands) beside ]
            @ lines
