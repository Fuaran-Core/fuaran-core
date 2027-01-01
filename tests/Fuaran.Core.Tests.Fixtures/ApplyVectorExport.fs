namespace Fuaran.Core.Tests

// ============================================================================
//  The `apply/` conformance family — Phase 139.
//
//  WHAT WAS MISSING. `nodes/`, `ops/`, `reject/` and `lenient/` in the shared
//  corpus are DECODE fixtures: every one of them says "these bytes decode to
//  that value", and every `reject/*` is a decode refusal. Nothing anywhere said
//  "this op applied to this tree is ACCEPTED with this result" or "is REFUSED
//  with this class" — so each host certified its own apply semantics against its
//  own tests, and agreement between them was a claim nothing could falsify.
//
//  WHAT THIS FAMILY IS. One vector per validator clause per skeleton op, plus
//  `Batch` atomicity and the Phase 137 collision cases: an authored `(tree, op)`
//  pair, and the outcome computed by CALLING `Ops.apply` — never by restating
//  what it ought to answer. An accept carries the result's canonical bytes and
//  their SHA-256; a reject carries the rejection CLASS and, per host, the code
//  that host raises for the same clause.
//
//  ── three decisions worth reading before changing anything here ────────────
//
//  1. THE ENVELOPE IS THE WITNESS SURFACE, and nothing else. A vector's tree is
//     `{"children":[…],"id":…,"kind":…}` — exactly what `NodeWitness` exposes
//     (`Id`, `KindTag`, `Children`), because the skeleton ops are STRUCTURAL
//     ops and structure is all they read — `UpdateNode` (Phase 250) included,
//     whose vectors rewrite a node's `kind`, the one piece of content the
//     witness surface shows. No domain payload appears, so a host
//     with an entirely different node vocabulary can run the family by mapping
//     three members. That is what makes an apply family expressible at all in a
//     core that owns no node type.
//
//  2. THE FAMILY IS SELF-ENUMERATED — its own `apply/manifest.json`, deliberately
//     NOT indexed by the corpus root `manifest.json`. That is the shape `laws/`,
//     `dag/`, `merge-conformance/`, `devtools-relay/`, `decode-policy/` and
//     `sanitization/` already use, and the root manifest indexes the canonical
//     wire-format CODEC families only. It is also the only shape that does not
//     break a host on arrival: the root manifest's fixture list is read as a
//     whole by at least one host's certification kit, which reads every listed
//     `inputFile` and asserts that its per-kind leg tallies account for exactly
//     the manifest's fixture count. A new kind there is a red build in a
//     repository that has adopted nothing.
//
//  3. NO `kitVersion` STAMP, and that is a correction rather than an omission.
//     `laws/transform-laws.json` stamps the producing kit's version and is then
//     byte-compared whole, so ANY `<Version>` move reddens its freshness leg
//     until the corpus is re-emitted — including a draft-slot cut, which is made
//     once and ridden by several phases landing days apart. This file is not a
//     sample of one kit's answers; it is a specification of apply semantics, and
//     its answers are RECOMPUTED by the F# leg on every run, which is a stronger
//     guarantee than a stamp. A version-independent artefact cannot go stale for
//     a reason that has nothing to do with its content.
// ============================================================================

/// The Core spines' adoption of the families this repository emits (Phase 463, DECISIONS.md D225;
/// Phase 564, D231; Phase 485, D234; Phase 571, D236). A spine — `fuaran-core-rs`, `fuaran-core-go`,
/// `fuaran-core-py` — is Core's own twin
/// in another language, not a wire host: it answers a rejection in Core's vocabulary, so it is an ADOPTION
/// host only and never joins a roster that maps Core's classes to a host's codes
/// (`ApplyVectorExport.hostRoster`). Its measurements were made in its own repository, so each names the
/// Core version its legs certified against and the spine commit that landed them; a family a spine does not
/// run reads `proposed`. The counts are the cases its legs asserted, never this repository's vector counts:
/// a family that grows after a measurement keeps the measured count until the spine measures again, and
/// one that loses vectors keeps the measured cases it still holds (Phase 711, D333). Every
/// manifest takes every spine's entry from this one table, the law families' index
/// (`conformance/laws/manifest.json`) among them, in the order the spines are listed here.
module SpineAdoption =

    open Fuaran.Core

    /// One spine: the host key every manifest carries its entry under, and the families it runs, by
    /// family id, with the cases its legs asserted and the measurement that asserted them.
    type internal Spine =
        { Host: string
          Measured: (string * int * AdoptionSource) list }

    /// Phase 463's measurement of the Rust spine: Core 0.41.0, landed at this spine commit.
    let private rs463 =
        AdoptionSource.Host("0.41.0", "432509b7bbdf0f1a227914466d12c48abc35291f")

    /// Phase 564's measurement of the Rust spine: Core 0.41.0, landed at this spine commit.
    let private rs564 =
        AdoptionSource.Host("0.41.0", "0aa91dbcdd92834166add12c72d3606f483c6711")

    /// The Rust spine's measurement at Core 0.43.0 (a draft): its legs followed the registry change
    /// (its D11, landed by Phase 645) and asserted these counts again, unchanged, at this spine commit,
    /// the head of its `main` (its CHANGELOG 0.0.3-alpha.1; recorded here by Phase 651, D261.10).
    let private rs651 =
        AdoptionSource.Host("0.43.0", "55c145f2852088c53760eb53bbae9afaac95d026")

    /// The Rust spine's measurement at Core 0.44.0 (a draft): its Phase 693 (its D19.9) answered the admitted
    /// query declaration with all 107 vectors of `queryDeclarationLaws` (46 declarationRefused, 34
    /// admissionFault, 4 register, 14 validateParams, 9 dispatch) on both toolchains it gates, its seams leg
    /// asserted the 143 cases of `seamRefusals`, and it read the families below at their counts, unchanged,
    /// against Core commit `66ff009e`, at this spine commit, the head of its `main` (recorded here by
    /// Phase 694; it follows its Phase 690 measurement at `a2f970d`, recorded by Phase 691). The spine does
    /// not yet follow Phase 692. `identity` stays proposed, as at its Phase 665; the families above keep the
    /// measurements that stand.
    let private rs693 =
        AdoptionSource.Host("0.44.0", "f70a2a2765e83615b766a5fbc1467fc354364675")

    /// The Rust spine (`Fuaran-Core/fuaran-core-rs`). A family whose vectors and whose answers did not
    /// change keeps the measurement that stands, over a pin move or a change in how a leg reports (D273).
    let internal rust =
        { Host = "fuaran-core-rs"
          Measured =
            [ "skeletonApply", 25, rs463
              "decodeRejects", 47, rs463
              "skeletonChain", 16, rs463
              "skeletonDag", 12, rs651
              "codecRefusals", 101, rs564
              // Phase 711 — it asserted 143; fourteen of them left the family with the placement union.
              "seamRefusals", 129, rs693
              "skeletonMerge", 13, rs693
              "skeletonDiff", 14, rs693
              "capabilityLaws", 144, rs693
              "capabilityDocumentLaws", 18, rs693
              "queryGrantLaws", 19, rs693
              "queryDeclarationLaws", 107, rs693
              "capabilityGateLaws", 41, rs693
              "decimal", 75, rs693
              "fieldLaws", 43, rs693
              "propagationLaws", 73, rs693
              "canonicalFormLaws", 20, rs693
              "premiseStringModel", 29, rs564
              "premiseFloatDigits", 163, rs564
              "premiseInt53", 29, rs564
              "premiseSha256", 17, rs564
              "premiseRecursionDepth", 13, rs564
              // Phase 568 — its first certification ran every line of the escape table (Phase 463).
              "stringEscape", 38, rs463 ] }

    /// Phase 485's measurement of the Go spine: Core 0.41.0, landed at this spine commit.
    let private go485 =
        AdoptionSource.Host("0.41.0", "d0da7f1c22a6b9febee25fd03b3000e8e43ea60e")

    /// The Go spine (`Fuaran-Core/fuaran-core-go`): its first certification runs the json codec
    /// refusals, the decode rejects, the canonical, compare, add and toFloat decimal laws, the apply,
    /// chain and DAG skeleton families and every premise probe (its DECISIONS.md D4).
    let internal go =
        { Host = "fuaran-core-go"
          Measured =
            [ "codecRefusals", 56, go485
              "decodeRejects", 47, go485
              "decimal", 53, go485
              "skeletonApply", 25, go485
              "skeletonChain", 16, go485
              "skeletonDag", 11, go485
              "premiseStringModel", 29, go485
              "premiseFloatDigits", 163, go485
              "premiseInt53", 29, go485
              "premiseSha256", 17, go485
              "premiseRecursionDepth", 13, go485
              // Phase 568 — its first certification ran every line of the escape table (Phase 485).
              "stringEscape", 38, go485 ] }

    /// Phase 571's measurement of the Python spine: Core 0.41.0, landed at this spine commit.
    let private py571 =
        AdoptionSource.Host("0.41.0", "0f396138c8f746a668fda1b25aad088c538ec404")

    /// The Python spine (`Fuaran-Core/fuaran-core-py`): its first certification runs the same families
    /// the Go spine's does — the json codec refusals, the decode rejects, the canonical, compare, add and
    /// toFloat decimal laws, the apply, chain and DAG skeleton families and every premise probe (its
    /// DECISIONS.md D4).
    let internal python =
        { Host = "fuaran-core-py"
          Measured =
            [ "codecRefusals", 56, py571
              "decodeRejects", 47, py571
              "decimal", 53, py571
              "skeletonApply", 25, py571
              "skeletonChain", 16, py571
              "skeletonDag", 11, py571
              "premiseStringModel", 29, py571
              "premiseFloatDigits", 163, py571
              "premiseInt53", 29, py571
              "premiseSha256", 17, py571
              "premiseRecursionDepth", 13, py571
              // Phase 568 — its first certification ran every line of the escape table (Phase 571).
              "stringEscape", 38, py571 ] }

    /// The spines, in the order every manifest lists their entries.
    let internal spines = [ rust; go; python ]

    /// The families a spine has decided not to run (Phase 568): its host key, the family id, and the
    /// reason its own record gives, which the family's manifest row states beside the entry, because a
    /// `declined` entry carries nothing but its status (D222.1). Every spine declines the `encoding/`
    /// table: it pins the v1 profile of the stores the reference minted from `0.30.0` to `0.32.0`, and
    /// a writer that keeps authored member order, and no spine has read or minted such a store
    /// (fuaran-core-rs D8, fuaran-core-go D4, fuaran-core-py D4).
    let internal declined: (string * string * string) list =
        let encodingWhy =
            "it pins the v1 profile of the stores the reference minted from 0.30.0 to 0.32.0 and a writer that keeps authored member order, which only a host that reads or mints such a store needs"

        [ "fuaran-core-rs", "encodingProfile", encodingWhy
          "fuaran-core-go", "encodingProfile", encodingWhy
          "fuaran-core-py", "encodingProfile", encodingWhy ]

    /// One spine's entry for one family. A family both measured and declined is a contradiction in
    /// this table, refused rather than resolved either way.
    let private entry (spine: Spine) (familyId: string) : string * HostAdoption =
        let isDeclined =
            declined |> List.exists (fun (h, id, _) -> h = spine.Host && id = familyId)

        match spine.Measured |> List.tryFind (fun (id, _, _) -> id = familyId), isDeclined with
        | Some _, true -> failwithf "%s both measures and declines `%s`" spine.Host familyId
        | Some(_, cases, source), false -> spine.Host, HostAdoption.Measured(cases, source)
        | None, true -> spine.Host, HostAdoption.Declined
        | None, false -> spine.Host, HostAdoption.Proposed

    /// The sentences a family's manifest row states for the spines that decline it: one per reason,
    /// naming the spines that give it in roster order.
    let internal declineNotes (familyId: string) : string list =
        [ for spine in spines do
              for h, id, why in declined do
                  if h = spine.Host && id = familyId then
                      yield h, why ]
        |> List.groupBy snd
        |> List.map (fun (why, hosts) ->
            let named = hosts |> List.map (fun (h, _) -> "`" + h + "`")

            let subject =
                match List.rev named with
                | [ one ] -> one + " declines"
                | last :: rest -> String.concat ", " (List.rev rest) + " and " + last + " decline"
                | [] -> failwith "a group has a member"

            sprintf "%s this family: %s." subject why)

    /// Every spine's entry for one family, in roster order.
    let internal adoptions (familyId: string) : (string * HostAdoption) list =
        spines |> List.map (fun spine -> entry spine familyId)

module ApplyVectorExport =

    open System.IO
    open System.Text
    open Fuaran.Core
    open Fuaran.Core.Tests.Reference

    /// The family directory inside the shared corpus and the two artefacts in it. The directory
    /// name is the interface — a host resolves `apply/` — so it is named once here.
    let familyDirName = "apply"
    let vectorsFileName = "skeleton-apply.json"
    let manifestFileName = "manifest.json"

    /// The family id a host reports by name while it is `proposed`.
    let familyId = "skeletonApply"

    /// The hosts the mapping below is stated for, in the corpus's own roster order.
    let hostRoster = [ "fuaran-ts"; "fuaran-py"; "fuaran-go"; "fuaran-rs" ]

    // -----------------------------------------------------------------------
    //  the host-neutral skeleton envelope
    // -----------------------------------------------------------------------

    /// A tree, as the witness surface sees it. `Canonical.write Rendering.CrossHost` sorts object keys ordinally, so the
    /// member order is `children`, `id`, `kind` and is not a choice this module makes.
    let rec encodeTreeJ (n: RNode) : JVal =
        JObj
            [ "id", JStr n.Id
              "kind", JStr n.Kind
              "children", JArr(n.Children |> List.map encodeTreeJ) ]

    let encodeTree (n: RNode) : string =
        Canonical.write Rendering.CrossHost (encodeTreeJ n)

    /// The skeleton ops, `$type`-discriminated on the corpus's own convention (`$type` sorts before
    /// every lower-case member, so it is always first).
    let rec encodeOpJ (op: SkeletonOp<RNode, string>) : JVal =
        match op with
        | InsertChild(parent, node) -> Canonical.typed "insertChild" [ "parent", JStr parent; "node", encodeTreeJ node ]
        | RemoveNode target -> Canonical.typed "removeNode" [ "target", JStr target ]
        | MoveNode(target, newParent) ->
            Canonical.typed "moveNode" [ "target", JStr target; "newParent", JStr newParent ]
        | ReorderChildren(parent, order) ->
            Canonical.typed "reorderChildren" [ "parent", JStr parent; "order", JArr(order |> List.map JStr) ]
        | Batch ops -> Canonical.typed "batch" [ "ops", JArr(ops |> List.map encodeOpJ) ]
        | UpdateNode node -> Canonical.typed "updateNode" [ "node", encodeTreeJ node ]

    let encodeOp (op: SkeletonOp<RNode, string>) : string =
        Canonical.write Rendering.CrossHost (encodeOpJ op)

    // ---- the decoders, so a vector is read back the way a host reads it ----

    let private field (name: string) (v: JVal) : JVal option =
        match v with
        | JObj ms -> ms |> List.tryPick (fun (k, x) -> if k = name then Some x else None)
        | _ -> None

    let private str (name: string) (v: JVal) : string option =
        match field name v with
        | Some(JStr s) -> Some s
        | _ -> None

    let rec private decodeTreeJ (v: JVal) : Result<RNode, string> =
        match str "id" v, str "kind" v, field "children" v with
        | Some id, Some kind, Some(JArr cs) ->
            let decoded = cs |> List.map decodeTreeJ

            match
                decoded
                |> List.tryPick (function
                    | Error m -> Some m
                    | Ok _ -> None)
            with
            | Some m -> Error m
            | None ->
                Ok(
                    RNode.node
                        id
                        kind
                        [ for d in decoded do
                              match d with
                              | Ok n -> yield n
                              | Error _ -> () ]
                )
        | _ -> Error "a tree node needs string `id` and `kind` members and a `children` array"

    let decodeTree (json: string) : Result<RNode, string> =
        Json.parse json |> Result.bind decodeTreeJ

    let rec private decodeOpJ (v: JVal) : Result<SkeletonOp<RNode, string>, string> =
        match str "$type" v with
        | Some "insertChild" ->
            match str "parent" v, field "node" v with
            | Some p, Some n -> decodeTreeJ n |> Result.map (fun node -> InsertChild(p, node))
            | _ -> Error "insertChild needs `parent` and `node`"
        | Some "removeNode" ->
            match str "target" v with
            | Some t -> Ok(RemoveNode t)
            | None -> Error "removeNode needs `target`"
        | Some "moveNode" ->
            match str "target" v, str "newParent" v with
            | Some t, Some np -> Ok(MoveNode(t, np))
            | _ -> Error "moveNode needs `target` and `newParent`"
        | Some "reorderChildren" ->
            match str "parent" v, field "order" v with
            | Some p, Some(JArr xs) ->
                let ids =
                    xs
                    |> List.choose (function
                        | JStr s -> Some s
                        | _ -> None)

                if List.length ids = List.length xs then
                    Ok(ReorderChildren(p, ids))
                else
                    Error "reorderChildren's `order` must be an array of strings"
            | _ -> Error "reorderChildren needs `parent` and an `order` array"
        | Some "batch" ->
            match field "ops" v with
            | Some(JArr xs) ->
                let decoded = xs |> List.map decodeOpJ

                match
                    decoded
                    |> List.tryPick (function
                        | Error m -> Some m
                        | Ok _ -> None)
                with
                | Some m -> Error m
                | None ->
                    Ok(
                        Batch
                            [ for d in decoded do
                                  match d with
                                  | Ok o -> yield o
                                  | Error _ -> () ]
                    )
            | _ -> Error "batch needs an `ops` array"
        | Some "updateNode" ->
            match field "node" v with
            | Some n -> decodeTreeJ n |> Result.map UpdateNode
            | None -> Error "updateNode needs `node`"
        | Some other -> Error("unknown op `" + other + "`")
        | None -> Error "an op needs a string `$type` member"

    let decodeOp (json: string) : Result<SkeletonOp<RNode, string>, string> =
        Json.parse json |> Result.bind decodeOpJ

    // -----------------------------------------------------------------------
    //  the rejection projection
    // -----------------------------------------------------------------------

    /// A rejection as the family pins it: the CLASS, and the one address the class is about.
    ///
    /// Two members of the envelope are deliberately NOT carried. `UnknownNode.addressable`
    /// enumerates every id in the tree — it is orchestrator guidance rather than a classification,
    /// and no other host carries it at all. `ReorderMismatch`'s two orders are likewise the
    /// evidence for the class, not the class. Pinning either would ask a host to agree about
    /// something the contract has never claimed, which is the failure mode the transform-parity
    /// family's deliberately-unnamed refusal already records.
    let rejectionJ (r: Rejection<string>) : JVal =
        match r with
        | DuplicateId d -> Canonical.typed "duplicateId" [ "id", JStr d ]
        | UnknownNode(target, _) -> Canonical.typed "unknownNode" [ "target", JStr target ]
        | CannotRemoveRoot -> Canonical.typed "cannotRemoveRoot" []
        // Phase 315's `relation` is evidence for the class, like `ReorderMismatch`'s orders: not pinned.
        | WouldNestUnderSelf(t, _) -> Canonical.typed "wouldNestUnderSelf" [ "target", JStr t ]
        | NotAContainer(target, kindTag) ->
            Canonical.typed "notAContainer" [ "target", JStr target; "kindTag", JStr kindTag ]
        | ReorderMismatch(parent, _, _) -> Canonical.typed "reorderMismatch" [ "parent", JStr parent ]
        | Rejected(code, _) -> Canonical.typed "rejected" [ "code", JStr code ]
        // Phase 286 — raised only under a keyed scope, which no apply vector runs, so no pinned
        // vector carries it; the projection names it so the match stays total.
        | KeyedPosition(target, holder, _) ->
            Canonical.typed "keyedPosition" [ "target", JStr target; "holder", JStr holder ]
        // Phase 313 — raised only by the grammar and reference engines, which no apply vector runs.
        | IllegalChild(child, _, parent, parentKind, _) ->
            Canonical.typed "illegalChild" [ "child", JStr child; "parent", JStr parent; "parentKind", JStr parentKind ]
        | StillReferenced(target, _) -> Canonical.typed "stillReferenced" [ "target", JStr target ]
        // Phase 518 — raised only by `Diff`, which no apply vector runs.
        | RootIdMismatch(before, after) ->
            Canonical.typed "rootIdMismatch" [ "before", JStr before; "after", JStr after ]

    // -----------------------------------------------------------------------
    //  the authored cases
    // -----------------------------------------------------------------------

    /// `root(doc)[ a(section)[a1,a2], b(section)[b1] ]` — every node built through `RNode.node`, so
    /// the envelope carries the whole of it and a decoded vector is the tree the emitter encoded.
    let private baseTree () : RNode =
        RNode.node
            "root"
            "doc"
            [ RNode.node "a" "section" [ RNode.node "a1" "para" []; RNode.node "a2" "para" [] ]
              RNode.node "b" "section" [ RNode.node "b1" "para" [] ] ]

    /// The per-host code for a reject vector's clause, or `None` where no host raises one.
    ///
    /// **These are read off each host's source, never inferred from the shape of Core's own
    /// envelope.** All four non-reference hosts carry the same twelve-code `ApplyErrorCode`
    /// vocabulary, so the mapping is uniform; the two places it is NOT a translation are stated on
    /// the vectors that need them.
    type private Hosts =
        /// Every host in the roster raises this code for this clause.
        | All of string
        /// No host raises anything — Core refuses where they accept, or wraps differently.
        | NoneWith of note: string

    /// One authored case, before its expectation is computed.
    type private Case =
        { Id: string
          Op: SkeletonOp<RNode, string>
          Tree: RNode
          Hosts: Hosts
          Description: string }

    let private nodeOf id kind children = RNode.node id kind children

    let private cases () : Case list =
        let t = baseTree ()

        let case id op hosts description =
            { Id = id
              Op = op
              Tree = t
              Hosts = hosts
              Description = description }

        [
          // ---- InsertChild ----
          case
              "insert-accept-leaf"
              (InsertChild("b", nodeOf "n1" "para" []))
              (NoneWith "accept")
              "InsertChild APPENDS a fresh leaf to the named parent's child list."
          case
              "insert-accept-subtree"
              (InsertChild("root", nodeOf "s1" "section" [ nodeOf "s1a" "para" [] ]))
              (NoneWith "accept")
              "A whole subtree grafts in one op; every id in it is fresh."
          case
              "insert-reject-duplicate-own-id"
              (InsertChild("b", nodeOf "a1" "para" []))
              (All "DuplicateNodeId")
              "The graft's OWN id is already in the tree."
          case
              "insert-reject-duplicate-descendant-id"
              (InsertChild("b", nodeOf "n2" "section" [ nodeOf "a1" "para" [] ]))
              (All "DuplicateNodeId")
              "A DESCENDANT of the graft carries an id the tree already holds (Phase 137)."
          case
              "insert-reject-duplicate-within-graft"
              (InsertChild("b", nodeOf "n3" "section" [ nodeOf "t" "para" []; nodeOf "t" "para" [] ]))
              (NoneWith
                  "NO HOST MAPPING, and this is a real divergence rather than a gap in the table. fuaran-ts, fuaran-py, fuaran-go and fuaran-rs all seed the duplicate scan from the ROOT's ids alone, so a graft that repeats an id WITHIN ITSELF — with nothing in common with the tree — is ACCEPTED on all four, leaving the tree holding one id twice. Core refuses it. A host adopting this vector adds the check; it does not translate a code it has.")
              "The graft repeats an id within ITSELF; nothing in it is in the tree (Phase 137)."
          case
              "insert-reject-unknown-parent"
              (InsertChild("nope", nodeOf "n4" "para" []))
              (All "ParentNotFound")
              "The named parent is not in the tree."

          // ---- RemoveNode ----
          case "remove-accept" (RemoveNode "a1") (NoneWith "accept") "The target leaves its parent's child list."
          case
              "remove-reject-root"
              (RemoveNode "root")
              (All "KindMismatch")
              "The root cannot be removed — there would be no tree left to address."
          case "remove-reject-unknown" (RemoveNode "nope") (All "NodeNotFound") "The target is not in the tree."

          // ---- MoveNode ----
          case
              "move-accept"
              (MoveNode("a1", "b"))
              (NoneWith "accept")
              "The subtree is detached and APPENDED under the new parent; order is a separate op."
          case
              "move-reject-root"
              (MoveNode("root", "a"))
              (All "KindMismatch")
              "The root cannot be moved, for the reason it cannot be removed."
          case
              "move-reject-unknown-target"
              (MoveNode("nope", "a"))
              (All "NodeNotFound")
              "The subtree to move is not in the tree."
          case
              "move-reject-unknown-new-parent"
              (MoveNode("a1", "nope"))
              (All "ParentNotFound")
              "The destination parent is not in the tree."
          case "move-reject-under-self" (MoveNode("a", "a")) (All "KindMismatch") "A node cannot become its own parent."
          case
              "move-reject-under-descendant"
              (MoveNode("a", "a1"))
              (All "KindMismatch")
              "A node cannot move under one of its own descendants — that is a cycle, not a tree."

          // ---- ReorderChildren ----
          case
              "reorder-accept"
              (ReorderChildren("a", [ "a2"; "a1" ]))
              (NoneWith "accept")
              "Order is stated by naming ids, so it is checkable where an index would not be."
          case
              "reorder-reject-unknown-parent"
              (ReorderChildren("nope", [ "a1" ]))
              (All "ParentNotFound")
              "The named parent is not in the tree."
          case
              "reorder-reject-not-a-permutation"
              (ReorderChildren("a", [ "a1" ]))
              (All "OrderingMismatch")
              "The proposed order is not a permutation of the parent's current children."

          // ---- Batch ----
          case
              "batch-accept-insert-then-order"
              (Batch
                  [ InsertChild("b", nodeOf "n5" "para" [])
                    ReorderChildren("b", [ "n5"; "b1" ]) ])
              (NoneWith "accept")
              "Membership and order are separate concerns: placing a node anywhere but last is InsertChild then ReorderChildren."
          case
              "batch-first-op-alone-accept"
              (InsertChild("b", nodeOf "n6" "para" []))
              (NoneWith "accept")
              "The first op of the atomicity pair below, ON ITS OWN. It succeeds — which is what makes the pair evidence of atomicity rather than of a single refusal."
          case
              "batch-reject-all-or-nothing"
              (Batch [ InsertChild("b", nodeOf "n6" "para" []); RemoveNode "nope" ])
              (NoneWith
                  "NO DIRECT MAPPING: fuaran-ts, fuaran-py, fuaran-go and fuaran-rs WRAP an inner failure as `BatchAborted` carrying the inner op's index, discarding the inner class; Core returns the inner rejection itself. A host asserts the wrapper and the index — `BatchAborted` at index 1 here — and the tree unchanged; the inner class is not comparable across the two shapes.")
              "All-or-nothing: the first op would succeed alone (see the vector above), the second refuses, and the tree is the one the batch started from."

          // ---- UpdateNode (Phase 250) ----
          case
              "update-accept-leaf"
              (UpdateNode(nodeOf "a1" "heading" []))
              (NoneWith "accept")
              "The node whose id the payload carries takes the payload's content in place: same id, same position among its siblings."
          case
              "update-accept-keeps-children"
              (UpdateNode(nodeOf "a" "aside" []))
              (NoneWith "accept")
              "Content, not structure: the node keeps the children it has, and the payload's own (empty) child list is not read."
          case
              "update-accept-root"
              (UpdateNode(nodeOf "root" "article" []))
              (NoneWith "accept")
              "The root can be rewritten in place — it keeps its id and its children, so nothing is left unaddressable."
          case
              "update-reject-unknown"
              (UpdateNode(nodeOf "nope" "para" []))
              (NoneWith
                  "NO HOST MAPPING yet: none of fuaran-ts, fuaran-py, fuaran-go or fuaran-rs carries an in-place update op, so there is no code to translate. A host adopting `updateNode` raises its node-not-found code here.")
              "The payload's id names no node in the tree." ]

    // -----------------------------------------------------------------------
    //  the rendered artefact
    // -----------------------------------------------------------------------
    //  Written by the one writer every conformance file goes through, `CorpusFile.render` (Phase 508):
    //  `Canonical.write Rendering.CrossHost` escapes every string, and the layout is a header member and an item per line
    //  with LF endings whatever the platform. The two helpers build cells and write nothing.

    let private jstr (s: string) : CorpusCell = CorpusFile.str s

    let private jobj (members: (string * CorpusCell) list) : CorpusCell = CorpusCell.Row members

    /// The digest convention already used everywhere else: `sha256:` + lowercase hex,
    /// over the canonical result bytes exactly as they appear in `expected.tree`.
    let hashOf (canonicalTree: string) : string =
        "sha256:" + Hash.sha256Hex canonicalTree

    /// The model's rejection as the family pins it — the same class and address `rejectionJ` writes
    /// for production's (Phase 478). The model carries neither `WouldNestUnderSelf`'s relation nor
    /// `UnknownNode`'s enumeration, and the pinned projection reads neither, so nothing is invented.
    let modelRejectionJ (r: TreeOps.rejection) : JVal =
        match r with
        | TreeOps.DuplicateId d -> Canonical.typed "duplicateId" [ "id", JStr d ]
        | TreeOps.UnknownNode(target, _) -> Canonical.typed "unknownNode" [ "target", JStr target ]
        | TreeOps.CannotRemoveRoot -> Canonical.typed "cannotRemoveRoot" []
        | TreeOps.WouldNestUnderSelf t -> Canonical.typed "wouldNestUnderSelf" [ "target", JStr t ]
        | TreeOps.NotAContainer(target, kindTag) ->
            Canonical.typed "notAContainer" [ "target", JStr target; "kindTag", JStr kindTag ]
        | TreeOps.ReorderMismatch(parent, _, _) -> Canonical.typed "reorderMismatch" [ "parent", JStr parent ]
        | TreeOps.Rejected(code, _) -> Canonical.typed "rejected" [ "code", JStr code ]

    /// An answer in the terms a host compares against — the applied tree's bytes and hash, or the
    /// pinned rejection and the static host mapping. One renderer for both answers, so the reference's
    /// and the model's can only differ where the ANSWERS do.
    let private answerOf (c: Case) (answer: Result<RNode, JVal>) : CorpusCell =
        match answer with
        | Ok result ->
            let bytes = encodeTree result

            jobj [ "verdict", jstr "accept"; "tree", jstr bytes; "hash", jstr (hashOf bytes) ]
        | Error rejection ->
            let hosts =
                match c.Hosts with
                | All code -> hostRoster |> List.map (fun h -> h, jstr code)
                | NoneWith _ -> []

            jobj (
                [ "verdict", jstr "reject"
                  "rejection", jstr (Canonical.write Rendering.CrossHost rejection) ]
                @ [ "hosts", jobj hosts ]
                @ (match c.Hosts with
                   | NoneWith note -> [ "hostsNote", jstr note ]
                   | All _ -> [])
            )

    /// What the reference answered. Computed by CALLING `Ops.apply`; nothing here restates what it
    /// ought to say.
    let private expectedOf (c: Case) : CorpusCell =
        Ops.apply Policy.none (OpScope.plain nodew idw) c.Op c.Tree
        |> Result.mapError rejectionJ
        |> answerOf c

    /// What the extracted tree model answers to the same op on the same tree (Phase 478).
    let private modelOf (c: Case) : VectorOracle.Answer =
        { Model = VectorOracle.TreeModel.Model
          LadderRow = VectorOracle.TreeModel.LadderRow
          Cell =
            VectorOracle.TreeModel.apply c.Op c.Tree
            |> Result.mapError modelRejectionJ
            |> answerOf c }

    /// The op tag, for a reader scanning the file by op rather than by vector id.
    let private caseTag (op: SkeletonOp<RNode, string>) : string =
        match op with
        | InsertChild _ -> "InsertChild"
        | RemoveNode _ -> "RemoveNode"
        | MoveNode _ -> "MoveNode"
        | ReorderChildren _ -> "ReorderChildren"
        | Batch _ -> "Batch"
        | UpdateNode _ -> "UpdateNode"

    let private renderVector (c: Case) : CorpusCell =
        jobj
            [ "id", jstr c.Id
              "case", jstr (caseTag c.Op)
              "description", jstr c.Description
              "input", jobj [ "tree", jstr (encodeTree c.Tree); "op", jstr (encodeOp c.Op) ]
              "expected", expectedOf c
              VectorOracle.stamp c.Id (expectedOf c) (Some(modelOf c)) ]

    let private description =
        "Apply-engine conformance for the six skeleton tree ops (InsertChild, RemoveNode, "
        + "MoveNode, ReorderChildren, Batch, and since Phase 250 UpdateNode): one vector per "
        + "validator clause per op, Batch's "
        + "all-or-nothing atomicity, and the three id-collision shapes. Each vector carries an "
        + "`input.tree` and an `input.op` as canonical JSON STRINGS. The tree envelope is the "
        + "WITNESS SURFACE and nothing else — `{\"children\":[…],\"id\":…,\"kind\":…}` — because the "
        + "ops read structure and, for UpdateNode, the `kind` it rewrites in place and nothing "
        + "else; a host runs the family by "
        + "mapping those three members onto its own node type, not by decoding its own wire format. "
        + "An `accept` vector requires the host's applied tree to encode byte-for-byte to "
        + "`expected.tree`, whose `expected.hash` is `sha256:` plus lowercase hex over exactly those "
        + "bytes. A `reject` vector requires the host to refuse, with `expected.hosts` naming the "
        + "code each host raises for that clause — every non-reference host carries the same "
        + "twelve-code ApplyErrorCode vocabulary, so the mapping is a correspondence and never a "
        + "rename: Core says DuplicateId where they say DuplicateNodeId. Two vectors carry an "
        + "`expected.hostsNote` and NO mapping, because there is nothing to map: one is a refusal "
        + "the other hosts do not make at all, the other is a wrapper shape they do not share. "
        + "WHAT THIS FAMILY DOES NOT PIN, deliberately: the ORDER clauses are checked in (Core "
        + "checks the root and existence before the cycle guard; at least one host checks the cycle "
        + "guard first, so a vector that breaks two clauses at once would compare implementations "
        + "rather than the contract, and none does); `UnknownNode`'s enumeration of addressable ids "
        + "and `ReorderMismatch`'s two orders, which are evidence for a class rather than the class; "
        + "and the container-capability refusal (NotAContainer / ChildlessKind), which is a domain "
        + "predicate handed to the engine rather than a property of a wire document. There is no "
        + "kitVersion stamp: these are the apply SEMANTICS, not one kit's sampled answers, and the "
        + "reference recomputes every expectation on each run."

    let renderVectors () : string =
        CorpusFile.render
            { Head = [ "family", jstr familyId; "description", jstr description ]
              Items = "vectors"
              Rows = cases () |> List.map renderVector }

    /// The family index. EMITTED rather than hand-kept, unlike the `laws/` one — that index spans
    /// families its writer does not know about, so a wholesale renderer there would drop whatever it
    /// had not been told. This one renders THIS family's row: in the repository's own
    /// `conformance/apply/` it is the whole manifest, and in a corpus copy `write` merges the row
    /// beside any sibling producer's rows (`mergeManifest`), so emitting it is what stops the vector
    /// count drifting from the file it counts without touching what another producer indexed.
    /// The family index as the one manifest schema (`CorpusManifest`).
    let internal manifest () : CorpusManifest =
        { Version = 1
          Description =
            "Fuaran apply-engine conformance corpus. SELF-ENUMERATED: this family is deliberately "
            + "not indexed by the corpus root manifest.json, which indexes the canonical "
            + "wire-format codec families only — the laws/, dag/, merge-conformance/ and "
            + "devtools-relay/ precedent. `adoption` is per host and is DATA: a host whose entry "
            + "reads `proposed` reports the family BY NAME rather than skipping it silently, and "
            + "flips its own entry to `adopted` in the change-set that lands its leg. This "
            + "manifest is authoritative for the vector count; do not restate one in prose."
          Families =
            [ { Id = familyId
                Kind = "apply-vectors"
                File = vectorsFileName
                Vectors = List.length (cases ())
                // The F# leg is this repository's own suite (`ApplyVectorTests`), which runs every
                // case: measured here, so the record names no version and no sha (Phase 477).
                Adoption =
                  ("fuaran", HostAdoption.Measured(List.length (cases ()), AdoptionSource.Here))
                  :: (hostRoster |> List.map (fun h -> h, HostAdoption.Proposed))
                  @ SpineAdoption.adoptions familyId
                Description =
                  "The skeleton-op apply contract over the witness surface: accept with the "
                  + "result's canonical bytes and hash, or reject with the class, per validator "
                  + "clause per op, plus Batch atomicity and the id-collision shapes." } ] }

    let renderManifest () : string =
        CorpusFile.render (CorpusFile.manifest (manifest ()))

    // -----------------------------------------------------------------------
    //  writing
    // -----------------------------------------------------------------------

    let familyDir (corpusDir: string) : string = Path.Combine(corpusDir, familyDirName)

    let vectorsPath (corpusDir: string) : string =
        Path.Combine(familyDir corpusDir, vectorsFileName)

    let manifestPath (corpusDir: string) : string =
        Path.Combine(familyDir corpusDir, manifestFileName)

    let private rowPrefix = "    { \"id\": "

    /// This family's row in a manifest's text, its trailing comma dropped; `None` when the manifest
    /// carries none. The corpus manifest is a SHARED index (D211): this row is the part of it this
    /// repository owns, and the part the corpus-freshness leg holds to the committed manifest's.
    let rowOf (manifest: string) : string option =
        manifest.Replace("\r\n", "\n").Split('\n')
        |> Array.tryFind (fun l -> l.StartsWith(rowPrefix + Canonical.write Rendering.CrossHost (JStr familyId)))
        |> Option.map (fun l -> l.TrimEnd().TrimEnd(','))

    /// The manifest beside a corpus copy is SHARED: a sibling producer's family (the wire specification's
    /// `limitsApply`, since 2026-10-07) sits beside this one, so the copy's manifest is never
    /// overwritten wholesale. Every family is one line of the shape `    { "id": "<id>", ... }` —
    /// the shape this renderer emits and the sibling writers copy — so this family's row is
    /// replaced (placed first, as it renders here) and every other row is kept byte for byte, its
    /// trailing comma re-derived from its position. A manifest in any other shape is not
    /// understood, and `write` refuses rather than clobbers it.
    let mergeManifest (existing: string) : Result<string, string> =
        let lines = existing.Replace("\r\n", "\n").Split('\n')

        if not (lines |> Array.exists (fun l -> l.Trim() = "\"families\": [")) then
            Error "the existing manifest has no \"families\": [ array in the one-row-per-line shape"
        else
            let foreign =
                lines
                |> Array.filter (fun l ->
                    l.StartsWith rowPrefix
                    && not (l.StartsWith(rowPrefix + Canonical.write Rendering.CrossHost (JStr familyId))))
                |> Array.map (fun l -> l.TrimEnd().TrimEnd(','))
                |> Array.toList

            let own = renderManifest().Split('\n')
            let headerEnd = own |> Array.findIndex (fun l -> l.Trim() = "\"families\": [")
            let rows = Option.get (rowOf (renderManifest ())) :: foreign
            let last = rows.Length - 1
            let body = rows |> List.mapi (fun i r -> if i = last then r else r + ",")
            Ok(String.concat "\n" (Array.toList own[..headerEnd] @ body @ [ "  ]"; "}"; "" ]))

    /// Write both artefacts with LF endings, whatever the host platform — the corpus is
    /// byte-compared by several hosts on three operating systems.
    let write (corpusDir: string) : unit =
        Directory.CreateDirectory(familyDir corpusDir) |> ignore
        File.WriteAllText(vectorsPath corpusDir, renderVectors ())
        let path = manifestPath corpusDir

        let manifest =
            if File.Exists path then
                match mergeManifest (File.ReadAllText path) with
                | Ok merged -> merged
                | Error why ->
                    invalidOp (
                        "the manifest at '"
                        + path
                        + "' cannot be merged into ("
                        + why
                        + "); it may carry rows other producers own, so it is not overwritten — hand-merge this family's row"
                    )
            else
                renderManifest ()

        File.WriteAllText(path, manifest)

    // -----------------------------------------------------------------------
    //  reading a committed file back
    // -----------------------------------------------------------------------

    /// One parsed vector, reduced to what a check reads. The `(tree, op)` pair is handed back
    /// DECODED, so a consumer runs it rather than re-parsing it.
    type ParsedVector =
        { Id: string
          Case: string
          Tree: RNode
          Op: SkeletonOp<RNode, string>
          Verdict: string
          ExpectedTree: string option
          ExpectedHash: string option
          Rejection: string option }

    let parseVectors (json: string) : Result<ParsedVector list, string> =
        match Json.parse json with
        | Error m -> Error("the vector file did not parse: " + m)
        | Ok doc ->
            match field "vectors" doc with
            | Some(JArr items) ->
                let parsed =
                    items
                    |> List.map (fun v ->
                        match str "id" v, field "input" v, field "expected" v with
                        | Some id, Some input, Some expected ->
                            match str "tree" input, str "op" input, str "verdict" expected with
                            | Some treeJson, Some opJson, Some verdict ->
                                match decodeTree treeJson, decodeOp opJson with
                                | Ok tree, Ok op ->
                                    Ok
                                        { Id = id
                                          Case = defaultArg (str "case" v) ""
                                          Tree = tree
                                          Op = op
                                          Verdict = verdict
                                          ExpectedTree = str "tree" expected
                                          ExpectedHash = str "hash" expected
                                          Rejection = str "rejection" expected }
                                | Error m, _ -> Error("vector " + id + ": input.tree did not decode (" + m + ")")
                                | _, Error m -> Error("vector " + id + ": input.op did not decode (" + m + ")")
                            | _ -> Error("vector " + id + ": input.tree / input.op / expected.verdict missing")
                        | _ -> Error "a vector is missing id / input / expected")

                match
                    parsed
                    |> List.tryPick (function
                        | Error m -> Some m
                        | Ok _ -> None)
                with
                | Some m -> Error m
                | None ->
                    Ok
                        [ for p in parsed do
                              match p with
                              | Ok v -> yield v
                              | Error _ -> () ]
            | _ -> Error "the vector file carries no `vectors` array"

    /// Run one parsed vector the way a host would — apply, then compare — and report what
    /// disagreed with the recorded answer.
    let checkVector (v: ParsedVector) : string option =
        match Ops.apply Policy.none (OpScope.plain nodew idw) v.Op v.Tree, v.Verdict with
        | Ok result, "accept" ->
            let bytes = encodeTree result

            match v.ExpectedTree, v.ExpectedHash with
            | Some expected, Some expectedHash ->
                if bytes <> expected then
                    Some(sprintf "%s: the reference produced\n  %s\nbut the vector records\n  %s" v.Id bytes expected)
                elif hashOf bytes <> expectedHash then
                    Some(
                        sprintf
                            "%s: the recorded hash is %s but the recorded bytes digest to %s"
                            v.Id
                            expectedHash
                            (hashOf bytes)
                    )
                else
                    None
            | _ -> Some(sprintf "%s: an `accept` vector carries no expected.tree / expected.hash" v.Id)
        | Ok _, verdict -> Some(sprintf "%s: the reference ACCEPTED the op, but the vector says `%s`" v.Id verdict)
        | Error r, "reject" ->
            let actual = Canonical.write Rendering.CrossHost (rejectionJ r)

            match v.Rejection with
            | Some expected when expected = actual -> None
            | Some expected ->
                Some(sprintf "%s: the reference refused with\n  %s\nbut the vector records\n  %s" v.Id actual expected)
            | None -> Some(sprintf "%s: a `reject` vector carries no expected.rejection" v.Id)
        | Error r, verdict -> Some(sprintf "%s: the reference REFUSED (%A), but the vector says `%s`" v.Id r verdict)
