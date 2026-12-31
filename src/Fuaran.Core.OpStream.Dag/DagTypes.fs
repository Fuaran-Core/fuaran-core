namespace Fuaran.Core

// The op-DAG's namespace-level types (Phase 781): the node, the break and its reason, the merge
// conflict, the append and reconcile faults. `Dag` (DagOpStream.fs) is written over them and holds
// its own public types nested, so it stays one file (DECISIONS.md D125).

/// One node of the op-DAG. `Id` is the content hash; `Parents` is `[]` at genesis,
/// `[parent]` for a linear/fork step, and two or more heads for a merge (`merge` writes
/// `[left; right]`; `appendOn` / `mergeAll` write any number, Phase 311).
type DagNode<'Op> =
    {
        /// The content id: `Dag.nodeId` of this node's parents, actor and op. `firstBreak` recomputes it,
        /// so a node whose fields were edited is caught as `ContentIdMismatch`.
        Id: string
        /// Parent ids in the order the author gave them — the id is hashed over them sorted, so the order
        /// changes no id. A repeated parent is kept as given.
        Parents: string list
        /// Who wrote the node; part of the content id, so re-attribution changes `Id`.
        Actor: Actor
        /// The domain op the node records. The DAG never applies it on write; replay does.
        Op: 'Op
    }

/// WHICH integrity check a `DagBreak` failed (Phase 147) — the closed set of reasons the DAG
/// walker can report, typed where the reason is MINTED rather than re-derived downstream by
/// string-matching this library's spellings. The sibling of `ChainBreakReason`, and deliberately
/// NOT a merge with it: the chain and the DAG fail differently, so a shared type would have to
/// carry cases each walker never mints.
///
/// **Three named cases for three spellings**, unlike the chain's three-for-four — the DAG walker makes
/// exactly three checks, so there is no collapse to justify here.
///
/// **`Unrecognised` is the honest arm, not a hedge**, on the same argument the chain's carries: a
/// `DagBreak` also reaches a reader from outside this walker — a host's own verifier, a reason
/// carried across a wire or a process boundary, a record a consumer constructs itself — and the
/// alternative to naming that case is a reader that claims to know which check failed when it does
/// not. `DagBreakReason.ofString` is total and lands there; `firstBreak` never does
/// (`Conformance.dagBreakReasonLaws`).
[<RequireQualifiedAccess>]
type DagBreakReason =
    /// The node's stored id is not the content hash of its (parents, actor, op) — a tampered node.
    | ContentIdMismatch
    /// The node names a parent the DAG does not contain.
    | MissingParent
    /// The node never drains: it lies on a cycle of parents, or below one (Phase 824). The check reads no
    /// hash, so it holds under a `HashFn` whose ids a cycle can be made to recompute under — the 32-bit
    /// default is one.
    | Cyclic
    /// A reason that did not come from this module's walker. Reported AS unknown: the DAG is
    /// genuinely broken, and nothing here will claim to know which check failed.
    | Unrecognised of reason: string

/// Render / parse a `DagBreakReason` as the wire-and-log string the walker emitted before the type
/// existed, so a consumer that logged those bytes keeps logging them — including the one that
/// matches `fromJsonlVerified`'s error text, which this pair is what keeps byte-identical.
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module DagBreakReason =

    /// The canonical string for a reason — for the first two, the exact spelling `firstBreak` minted
    /// before this type.
    let toString (r: DagBreakReason) : string =
        match r with
        | DagBreakReason.ContentIdMismatch -> "content-id mismatch (tampered node)"
        | DagBreakReason.MissingParent -> "missing parent"
        | DagBreakReason.Cyclic -> "cyclic history"
        | DagBreakReason.Unrecognised s -> s

    /// Total: every string the walker emits classifies, and anything else is `Unrecognised`
    /// verbatim rather than swept into the nearer-looking case. `toString >> ofString` is the
    /// identity on the named cases.
    let ofString (s: string) : DagBreakReason =
        match s with
        | "content-id mismatch (tampered node)" -> DagBreakReason.ContentIdMismatch
        | "missing parent" -> DagBreakReason.MissingParent
        | "cyclic history" -> DagBreakReason.Cyclic
        | other -> DagBreakReason.Unrecognised other

/// The first integrity fault found in a DAG (Phase 21) — the node it occurs at, why, and the
/// expected vs got value. `verifyDag` is `firstBreak … |> Option.isNone`; this names *where*.
/// `Reason` is the closed `DagBreakReason` as of `0.24.0` — it was a bare `string`, which the
/// measured consumer (this repo's own proof differential) had to compare by spelling.
type DagBreak =
    {
        /// The id the faulty node is stored under — the earliest faulty node in topological order; for
        /// `Cyclic`, whose nodes have no such order, the ordinally smallest node that never drains.
        NodeId: string
        /// Which check failed; a node's content id is checked before its parents, and `Cyclic` is
        /// reported only where no node of the DAG fails either.
        Reason: DagBreakReason
        /// For `ContentIdMismatch`, the recomputed content id; for `MissingParent` and `Cyclic`, `""`.
        Expected: string
        /// For `ContentIdMismatch`, the stored id; for `MissingParent`, the first parent id the DAG does
        /// not hold; for `Cyclic`, the node's first parent that never drains either.
        Got: string
    }

/// The *shape* of a merge interference (Phase 64) — the closed enumeration (GP5) of how two ops,
/// one from each of two branch deltas, target the same address and would collide under `apply`.
/// The shapes partition the negation of the Phase-78 independence predicate over the
/// `Ops.Footprint` address kinds (four of nodes; two of slots since Phase 340), so a pair is tagged
/// iff `Ops.independent` would reject it:
///
///   - `ConcurrentUpdate` — both branches touch the *same node's content*: a content-write on one
///     side overlapping the other's content-write or read (two inserts of one id, an insert + a
///     remove of one id, a remove of a node the other reads as its anchor).
///   - `InsertPositionClash` — both branches write the *same named parent's* child-list (two
///     positional inserts, an insert + a reorder, …): they shift the same siblings.
///   - `MoveVsRemove` — one branch removes/moves a node whose *source parent* is a tree fact the
///     pure script cannot name (`Footprint.UnknownParentWrites`) while the other makes any structural
///     write: conservatively a collision, keyed by the removed/moved id. THE pinned over-approximation
///     inherited from `Ops.independent` — see STABILITY.md "Op-script footprint + independence".
///   - `SlotClash of slot` (Phase 340) — both branches access the *same slot* of the node at `Address`
///     and at least one writes it: `Footprint.slotClash`, the set `Ops.interference` reports as
///     `Interference.SlotClash`, so the fold and arbitration name the slot in one vocabulary. The
///     shape carries the slot name because `Address` is the node. A branch that touches the node
///     WHOLE while the other writes one of its slots is a `ConcurrentUpdate` at the node — a
///     whole-node write is a write of every slot — and two writes to DIFFERENT slots of one node are
///     no conflict at all.
[<RequireQualifiedAccess>]
type MergeConflictShape =
    /// Both ops touch the same node's content, at least one writing it. Takes priority: an address
    /// tagged here is not also tagged `InsertPositionClash` or `MoveVsRemove`.
    | ConcurrentUpdate
    /// Both ops write the child list of the same named parent; `Address` is that parent.
    | InsertPositionClash
    /// One op removes or moves a node from a parent the script cannot name while the other writes any
    /// structure; `Address` is the removed or moved id. Conservative — it may fire on ops that commute.
    | MoveVsRemove
    /// Both ops access `slot` of the node at `Address`, at least one writing it. Reported beside the
    /// node-keyed shapes, never deduplicated against them.
    | SlotClash of slot: string

/// One enumerated merge interference (Phase 64): the two ops (`Left` from delta A, `Right` from
/// delta B) that both target `Address`, and the `Shape` of their collision. Detection only —
/// `Dag.conflicts` decides nothing, applies nothing, and picks no winner (GP6); the domain's own
/// reconciliation consumes this report. Generic over the opaque `'Op` — no `comparison` and no
/// witness field are demanded (GP2).
type MergeConflict<'Op> =
    {
        /// The op from the first delta passed to `conflicts`.
        Left: 'Op
        /// The op from the second delta passed to `conflicts`.
        Right: 'Op
        /// The footprint address the two collide on — a node id, or a parent id for
        /// `InsertPositionClash`. An op pair yields one conflict per address it collides on, plus one per
        /// clashing slot.
        Address: string
        /// How the two collide at `Address`.
        Shape: MergeConflictShape
    }

/// Why `Dag.append` / `Dag.merge` refused to build a node (Phase 300, Phase 296) — the typed refusals
/// that make the DAG's structural premises properties of everything this module BUILDS rather than
/// premises about its callers. `nodeHashAs` joins the sorted parent ids with `,`, so a parent id carrying
/// a comma splices: an `append` whose parent id is the string `"x,y"` minted the id of `merge(x, y)`
/// with no hash weakness at all, and replaced that node silently. And `""` is `append`'s genesis
/// marker, never a node id, so `merge("", x)` built a node with a phantom parent.
/// `parent_splice_unambiguous` (proofs/Chain.fst) proves the comma-join injective exactly for
/// non-empty, comma-free ids; those two refusals are that premise, stated where the ids enter. Phase
/// 296 adds the two the DAG's own content decides: a parent it does not hold, and an id it already
/// holds for a different node. Phase 779 adds the pre-image's other separator: the canonical `HashFn`s
/// hash `prev + "|" + payload`, so a parent id carrying a `|` moves the cut between the parents and
/// the actor, and two node descriptions name one pre-image (DECISIONS.md D301).
[<RequireQualifiedAccess>]
type DagAppendFault =
    /// A merge was handed `""` for a parent — `append`'s genesis marker, not a node id.
    | EmptyParentId
    /// A parent id carries a `,` — the separator the content-hash pre-image joins parent ids with.
    | CommaInParentId of parentId: string
    /// A parent id the DAG does not hold (Phase 296).
    | UnknownParent of parentId: string
    /// The DAG already holds this content id for a node whose parents (modulo order), actor or op
    /// differ (Phase 296) — a hash collision, which under the 32-bit FNV-1a default is a real event,
    /// or a node loaded from a file that was not built by this module. The node held first stays.
    | ContentIdCollision of nodeId: string
    /// A parent id carries a `|` — the separator the canonical `HashFn`s join the parents to the
    /// actor and the op with (Phase 779). Judged after the comma, before the parent is looked up.
    | PipeInParentId of parentId: string

/// Render a `DagAppendFault` for a log line or an exception message (Phase 300).
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module DagAppendFault =

    /// One English sentence naming the fault and, where it has one, the offending id in double quotes.
    /// For a log or an exception message; there is no parser back.
    let toString (f: DagAppendFault) : string =
        match f with
        | DagAppendFault.EmptyParentId -> "a merge parent is \"\", the genesis marker, not a node id"
        | DagAppendFault.CommaInParentId p ->
            "the parent id \""
            + p
            + "\" carries a comma, the separator of the content-hash pre-image"
        | DagAppendFault.PipeInParentId p ->
            "the parent id \""
            + p
            + "\" carries a bar, the separator after the parents in the content-hash pre-image"
        | DagAppendFault.UnknownParent p -> "the parent id \"" + p + "\" names no node of the DAG"
        | DagAppendFault.ContentIdCollision id ->
            "the DAG already holds node \""
            + id
            + "\" with different content (a content-id collision)"

/// Why `Dag.appendChecked` / `Dag.mergeChecked` refused (Phase 296) — the shape of
/// `AppendRejection<'Rej>` on the linear stream: a structural `Fault` the DAG decided, or the domain's
/// own rejection of the op at the state the caller named.
[<RequireQualifiedAccess>]
type DagAppendRejection<'Rej> =
    /// A graph refusal, judged before the op is applied; the DAG is unchanged.
    | Fault of DagAppendFault
    /// The graph accepted the node but `Apply` refused the op at the caller's state; the node is not
    /// added.
    | Domain of 'Rej

/// One lane an N-lane reconcile refused because the lane's own delta does not apply (Phase 300): the
/// lane's head, its delta (the exclusive region `Dag.reconcileMany` would have folded), and the first
/// node of that delta the domain rejected, with the rejection. A property of the lane alone — it is
/// replayed on its own, never after another lane — so the set of these is arrival-order-invariant.
type LaneRejection<'Op, 'Rej> =
    {
        /// The lane's head id, as named to `reconcileMany`; rejections are sorted ordinally by it.
        Head: string
        /// Every op of the lane's exclusive delta, in replay order — not only those before the rejection.
        Delta: 'Op list
        /// The first node of the delta whose op the domain rejected, replayed from the shared state.
        NodeId: string
        /// The domain's rejection of that node's op.
        Reject: 'Rej
    }

/// Why `Dag.reconcileMany` refused to fold a lane set (Phase 300). Every case is a property of the
/// lane SET, never of the order the heads were named in: the interference report is Phase 64's,
/// symmetric up to a `Left`/`Right` swap; the rejections are sorted by head id.
[<RequireQualifiedAccess>]
type ReconcileFault<'Op, 'Rej> =
    /// Two lanes' exclusive deltas interfere — `Dag.conflicts`' report over every unordered lane pair,
    /// nothing applied (GP6).
    | LanesInterfere of conflicts: MergeConflict<'Op> list
    /// The SHARED region — history two or more heads both hold above the base — does not replay from
    /// the base state: the node that rejected and the rejection. No lane is to blame, so none is named.
    | SharedHistoryRejected of nodeId: string * reject: 'Rej
    /// One or more lanes do not apply from the state the shared region reaches; every such lane, sorted
    /// by head id. Tested BEFORE anything is folded, one lane at a time, so it cannot depend on arrival.
    | LanesRejected of lanes: LaneRejection<'Op, 'Rej> list
