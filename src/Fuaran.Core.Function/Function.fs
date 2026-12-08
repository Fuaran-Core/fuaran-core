namespace Fuaran.Core

// ============================================================================
//  Fuaran.Core.Function — the artifact-function protocol (fuaran#181).
//
//  A saved typed tree behaves as a *function* of declared holes: declare typed
//  holes (abstraction) -> bind a parameter set (application) -> re-derive
//  (the domain's evaluator). The core owns the abstraction + signature +
//  application protocol as generic functions over a domain-witness record; the
//  evaluator (reduction) stays domain-side.
//
//  Three decide-now laws are baked into the contract:
//    1. Totality   — bounded iteration only (a RepeatHole's count space is
//                    bounded; unbounded repeats are rejected, never run).
//    2. Hygiene    — holes are bound by their absolute lexical address
//                    (id-path), never a bare name, so composition cannot capture.
//    3. Effect sig — a mandatory two-axis effect/determinism class, joined
//                    componentwise through composition.
// ============================================================================

/// The hole flavours. The first three are the *data* axis — a typed value, a tree-typed
/// slot (higher-order), and a bounded repeat (the only iteration the total language permits)
/// — bound by `apply` / `curry` / `compose` with an `Arg<'Node>`. `ActionHole` is the
/// *behaviour* axis (fuaran#318): a dispatch/handler slot bound, separately, by `bindHandlers`
/// with a host-supplied handler. The artifact stays a pure tree — an action hole carries no
/// handler and no `'Msg`; it declares only the *effect ceiling* of the handler that will fill
/// it. The handler (the closure) lives host-side and never travels on the wire (closures erase
/// to `<closure>`); when a host binds one, its declared effect must be `covered` by this
/// ceiling. So typed dispatch becomes "bind holes, type-checked against the signature" —
/// uniform across every host — rather than a `Node<'Msg>` type parameter.
type HoleKind =
    /// A scalar value, bound by a `ValueArg` whose string lies in the space.
    | ValueHole of ValueSpace
    /// A tree-typed slot, bound by a `SlotArg` whose kind tag equals the constraint when one is given.
    | SlotHole of kindConstraint: string option
    /// A repeat whose count is a `ValueArg` in `countSpace`; a space that is no count space
    /// (`Space.isCount`) makes the artifact non-total, so every application of it is refused `NonTotal`.
    | RepeatHole of countSpace: ValueSpace
    /// A dispatch slot bound by `bindHandlers`, never by `apply`; `effect` is the widest effect a
    /// handler bound here may declare.
    | ActionHole of effect: EffectClass

/// The hole kinds' wire tags (Phase 295) — the ONE place a kind is spelled. `SigEntry.Kind` is the
/// `HoleKind` itself (Phase 409); the capability codec writes it by `tag` and refuses a tag outside
/// `tags`.
module HoleKind =

    /// The tag a hole kind is written as: `value`, `slot`, `repeat`, `action`.
    let tag (k: HoleKind) : string =
        match k with
        | ValueHole _ -> "value"
        | SlotHole _ -> "slot"
        | RepeatHole _ -> "repeat"
        | ActionHole _ -> "action"

    /// Every tag, in declaration order — the closed set a decoder admits.
    let tags: string list = [ "value"; "slot"; "repeat"; "action" ]

/// A declared hole. `Addr` is the absolute lexical address (id-path) — the hygiene
/// surface of the artifact: `apply`, `curry`, `compose` and `bindHandlers` bind by `Addr`, never
/// by `Name`, so two same-named holes at different addresses cannot capture one another. The
/// capability seam binds by the hole's QUALIFIED name instead (Phase 712, DECISIONS.md D281):
/// `Slots` then `Name`, joined by `.` (`SigEntry.ofHoleDecl`).
type HoleDecl =
    {
        /// The absolute id-path the artifact's bindings key on.
        Addr: string
        /// The hole's own name, one segment: one or more ASCII letters, digits, `_` or `-`.
        Name: string
        /// What the hole accepts, and on which axis (data or behaviour) it is bound.
        Kind: HoleKind
        /// The names of the slots the hole was composed through, outermost first; `[]` for a hole
        /// declared directly in the artifact (Phase 712, D281). A witness's `Bind` of a slot argument
        /// records the slot's name on the subtree it wires in, and its `Holes` reads the recorded
        /// names of a hole's ancestors; a domain that never composes fills `[]`.
        Slots: string list
    }

/// A signature entry — the introspectable projection of a hole (the AiTools surface). `Kind` is the
/// hole kind itself (Phase 409): a value or repeat hole's space, a slot's kind constraint and an action
/// hole's declared effect ceiling are read from it, so the schema projection can type a slot
/// faithfully and a host's hole-binding can be effect-checked (fuaran#318). There is one copy of each,
/// so no entry can carry a space or an effect its kind disagrees with.
///
/// `Required` means the hole must be BOUND. At the capability seam (`Capability.validateArgs`) a
/// bound value is a string that lies in the hole's `Space`, and no `ValueSpace` has an absent
/// marker — there is no `Null` here, unlike a `Query` cell — so a bound required hole always
/// carries a value in its space, and "bound" and "bound to a value" coincide (Phase 226, which
/// made `Required` mean non-`Null` on the query seam, where they did not).
type SigEntry =
    {
        /// The hole's absolute address — the artifact's key (`Function.apply` binds by it), never
        /// the capability seam's.
        Addr: string
        /// The hole's QUALIFIED name (Phase 712, D281): the slots it was composed through, then its
        /// own name, joined by `.`. The key an invocation's argument is bound by; `Signature.validate`
        /// holds it to the segment grammar and to uniqueness.
        Name: string
        /// What the hole accepts, and on which axis it is bound; written as `HoleKind.tag`.
        Kind: HoleKind
        /// `true` for value and slot holes and a bounded repeat; `false` for an action hole, which is
        /// bound on the behaviour axis, and for an unbounded repeat, which no application accepts.
        Required: bool
    }

    /// The space an argument must lie in, read from `Kind`: a value or repeat hole's space, the
    /// `SlotTree` of a slot's constraint, `None` for an action hole.
    member e.Space: ValueSpace option =
        match e.Kind with
        | ValueHole s
        | RepeatHole s -> Some s
        | SlotHole c -> Some(SlotTree c)
        | ActionHole _ -> None

/// The one reading of a declared hole as a signature entry (Phase 487).
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module SigEntry =

    /// The signature entry of one declared hole — the mapping `Function.signature` maps over a
    /// witness's holes, public so a consumer that needs ONE hole's entry reads Core's instead of
    /// writing its own. Five rules:
    ///
    ///  - `Addr` is the hole's address, as declared, and `Name` its qualified name: `Slots` then
    ///    `Name`, joined by `.` (Phase 712, D281), so a hole declared directly keeps its bare name;
    ///  - `Kind` is the hole's kind, so `Space` (derived from it) is a value or repeat hole's space,
    ///    the `SlotTree` of a slot's constraint, and `None` for an action hole;
    ///  - `Required` is `true` for a value hole and a slot hole, which strict `apply` demands bound;
    ///  - `Required` for a repeat hole is `Space.isCount` of its count space — a TOTAL repeat is
    ///    demanded by strict `apply` (Phase 295), and one over any other space is non-total, refused
    ///    `NonTotal` whatever is bound (Phase 307) — and `false` for an action hole, which is bound on
    ///    the behaviour axis by `bindHandlers`, never by a data argument.
    let ofHoleDecl (h: HoleDecl) : SigEntry =
        let required =
            match h.Kind with
            | ValueHole _
            | SlotHole _ -> true
            | RepeatHole s -> Space.isCount s
            | ActionHole _ -> false

        { Addr = h.Addr
          Name = String.concat "." (h.Slots @ [ h.Name ])
          Kind = h.Kind
          Required = required }

/// The artifact's derived signature: which holes, what spaces, and its effect class.
type Signature =
    {
        /// The caller-chosen artifact name; `toSchema` writes it as `name`, `toJsonSchema` as `title`.
        Name: string
        /// One entry per declared hole, in the witness's declaration order.
        Holes: SigEntry list
        /// The artifact's declared (root) effect, not the observed one — `Function.auditEffect`
        /// checks the two agree.
        Effect: EffectClass
    }

/// Why a declaration is refused at the seams' admission gate (Phase 307). `Signature.validate`
/// answers the hole faults over a signature's entries (`EmptySpace`, `NonFiniteBound`,
/// `DuplicateHoleAddr`, and since Phase 712 `IllFormedHoleName` and `DuplicateHoleName`);
/// `Function.validate` adds `HoleUnderSlot`, which only the witness can see; `EmptyResult` and
/// `NonFiniteResult` are a capability's declared result (Phase 642), which the registries' admission
/// gate checks beside its signature. The registries, the capability decoder and `Function.compose`
/// all run the same check, so there is one gate and one vocabulary for what it refuses.
type DeclarationFault =
    /// The hole's space admits no value (`Space.wellFormed` answered `SpaceFault.Empty`); `name` is
    /// the hole's qualified name (Phase 712).
    | EmptySpace of name: string * space: ValueSpace
    /// The hole's space has a NaN or infinite bound (`SpaceFault.NonFinite`), which no JSON number
    /// spells — so the fault carries the hole's qualified name alone: the space it names could not
    /// travel in it.
    | NonFiniteBound of name: string
    /// Two holes share this address, so a binding keyed by address cannot say which one it fills;
    /// the second occurrence in declaration order is the one named.
    | DuplicateHoleAddr of addr: string
    /// A hole lies beneath a slot hole: binding the slot replaces the subtree the hole sits in, so
    /// no application can fill both. `node` is the id (`IdW.ToString`) of the node that declares
    /// the slot — the check walks subtrees, whose holes the witness addresses relative to the
    /// subtree it is handed, so a node id is the one name that means the same thing in every frame.
    | HoleUnderSlot of node: string
    /// The capability's declared result ranges over a space that admits no value (Phase 642): the
    /// result is held to the well-formedness its holes are, at the same gate. Declared after the
    /// hole faults, so each keeps its tag.
    | EmptyResult of space: ValueSpace
    /// The capability's declared result has a NaN or infinite bound (Phase 642), which no JSON number
    /// spells, so the fault carries nothing: the space could not travel in it.
    | NonFiniteResult
    /// The hole's qualified name has an empty segment, or a character outside the segment grammar
    /// (one or more ASCII letters, digits, `_` or `-`; `.` only between segments) — Phase 712, D281.
    /// Declared after the result faults, so every earlier case keeps its tag.
    | IllFormedHoleName of name: string
    /// Two holes share this qualified name, so an invocation keyed by name cannot say which one it
    /// fills; the second occurrence in declaration order is the one named (Phase 712, D281).
    | DuplicateHoleName of name: string

/// The admission refusal in words (Phase 307).
module DeclarationFault =

    /// One sentence naming the fault and, for a space, what the space says.
    let describe (f: DeclarationFault) : string =
        match f with
        | EmptySpace(name, space) -> "hole '" + name + "' ranges over an empty space: " + Space.describe space
        | NonFiniteBound name -> "hole '" + name + "' has a bound that is not a finite number"
        | DuplicateHoleAddr addr -> "two holes share the address '" + addr + "'"
        | HoleUnderSlot node -> "the slot declared at node '" + node + "' has a hole beneath it"
        | EmptyResult space -> "the declared result ranges over an empty space: " + Space.describe space
        | NonFiniteResult -> "the declared result has a bound that is not a finite number"
        | IllFormedHoleName name ->
            "hole name '"
            + name
            + "' is ill-formed: each of its '.'-separated parts must be one or more ASCII letters, digits, '_' or '-'"
        | DuplicateHoleName name -> "two holes share the name '" + name + "'"

/// An argument bound into a hole: a leaf value, or a tree (for slots / composition).
type Arg<'Node> =
    /// A scalar for a value or repeat hole, checked against the hole's space before binding.
    | ValueArg of string
    /// A tree for a slot hole; any other hole kind refuses it `NotASlot`.
    | SlotArg of 'Node

/// Application failure — total, and (per the envelope discipline) it names what was
/// expected.
type ApplyError =
    /// An argument (or a compose target) addresses no declared hole; `declared` lists the addresses
    /// that were open to it — action holes excluded on the data axis.
    | UnknownHoleAddr of addr: string * declared: string list
    /// A value or repeat argument `got` lies outside its hole's `space`.
    | ValueOutOfSpace of addr: string * space: ValueSpace * got: string
    /// A full application left these holes unbound, in declaration order.
    | RequiredHolesUnbound of addrs: string list
    /// The argument's shape does not fit the hole: a tree into a value or repeat hole, a scalar into
    /// a slot, or a compose target that is not a slot.
    | NotASlot of addr: string
    /// A slot's kind constraint `expected` refused a tree whose kind tag is `got`.
    | SlotKindMismatch of addr: string * expected: string * got: string
    /// A repeat hole ranges over a space that is no count space (`Space.isCount`): unbounded,
    /// empty, uncapped, or not an integer range. Checked before any argument is read.
    | NonTotal of addr: string
    /// The witness's `Bind` refused the binding; `reason` is its message, verbatim.
    | BindFailed of addr: string * reason: string
    /// A strict application was handed a slot argument that still has open data holes (Phase 307):
    /// `holes` are their addresses, as the witness enumerates them over the argument. A full
    /// application yields a closed tree, so it refuses an open one rather than returning a result
    /// with holes nobody bound. Partial application (`curry`) still accepts one.
    | SlotArgOpen of addr: string * holes: string list
    /// `compose` built a tree that is not a well-formed declaration (Phase 307) — an inner hole
    /// landing on an address the outer already uses is the case it exists for.
    | IllFormedResult of fault: DeclarationFault

// ---- the behaviour axis: typed handler-table binding (fuaran#318) ----

/// A host-supplied handler bound to an action hole. The core treats the handler as opaque
/// (`'Handler` — in F# typically `unit -> 'Msg` or `'Event -> 'Msg`; in a generated C#/VB
/// host the typed delegate the binding surface declares): it is the *behavioural sidecar*
/// that never travels on the wire (closures erase). `Effect` is the handler's declared effect,
/// checked against its action hole's declared ceiling so a bound handler can never do more
/// than the artifact declared.
type HandlerBinding<'Handler> =
    {
        /// The host's handler value; opaque to the core and never serialised.
        Handler: 'Handler
        /// What the handler declares it does; it must be covered by its action hole's ceiling.
        Effect: EffectClass
    }

/// The validated behavioural sidecar — a typed handler table bound to an artifact's action
/// holes by absolute address (hygiene). The artifact tree itself is unchanged (it stays pure,
/// `Node<unit>`-equivalent); this is the host-side companion that supplies dispatch. Producing
/// it is the whole "typed dispatch = bind holes, type-checked against the signature" move.
type HandlerTable<'Handler> =
    {
        /// Keyed by action-hole address: exactly the artifact's action holes, each within its ceiling.
        Handlers: Map<string, HandlerBinding<'Handler>>
    }

/// Why a handler-table binding was refused — total, and (per the envelope discipline) it names
/// the failure and, where a closed set is expected, enumerates the alternatives (GP5).
/// Default-deny by shape: only a declared action hole accepts a handler, and only a handler
/// within the declared effect ceiling binds.
type BindHandlerError =
    /// A handler key addresses no hole at all; `declaredActions` lists the action-hole addresses.
    | UnknownActionAddr of addr: string * declaredActions: string list
    /// A handler key addresses a declared data hole (value, slot or repeat), which takes no handler.
    | NotAnActionHole of addr: string
    /// These action holes received no handler, in declaration order.
    | RequiredActionsUnbound of addrs: string list
    /// The handler's declared effect is not covered by the hole's ceiling on one axis or both.
    | HandlerEffectExceedsCeiling of addr: string * ceiling: EffectClass * handler: EffectClass

/// The domain-witness record the generic functions take. The witness never exposes a
/// concrete `NodeKind`; it exposes accessors. `Bind` is the apply-op emitter — it
/// lowers a hole binding to the domain's own op (SetInput / SetParameter / SetVariable
/// / fragment expansion), returning the re-derived tree.
type ArtifactWitness<'Node, 'Id> =
    {
        /// The domain's tree accessors; the protocol reads a slot argument's kind tag and walks
        /// subtrees through it.
        Tree: NodeWitness<'Node, 'Id>
        /// The domain's id witness. `Function.validate` reads it to name the node a `HoleUnderSlot`
        /// fault is at (Phase 307); nothing else in `Function` does.
        IdW: IdWitness<'Id>
        /// Enumerate the declared holes of a tree, each with its absolute lexical address.
        Holes: 'Node -> HoleDecl list
        /// The artifact's declared effect class.
        Effect: 'Node -> EffectClass
        /// Bind hole@addr := arg, lowering to the domain's apply-op. Total.
        Bind: string -> Arg<'Node> -> 'Node -> Result<'Node, string>
    }

/// A caller-supplied application memo (Phase 49) — the witness pattern applied to caching (GP2: no
/// module-level mutable / global state; the host owns its lifetime and threads it through
/// `Function.applyMemo`). Keys a re-derived result tree by `(function content-hash, canonicalised
/// param-set)`. The counters make the "only the affected subtree re-derives" property observable: a
/// `Hit` means an unchanged sub-function was served from the cache rather than re-applied; a `Miss`
/// computed + stored a fresh result; a `Bypass` means a non-memoisable (effecting / non-deterministic)
/// function was computed directly and never cached (the soundness guard — Fork 3).
///
/// **A cache is PER WITNESS (Phase 307).** The key is the content pre-image of the function and its
/// arguments under the caller's `encode`, and it carries no tag for the witness that applied them:
/// two witnesses over one node type whose `Bind` lowers the same binding differently would read
/// each other's entries. Thread one cache through one witness's applications, as every caller in
/// this package does.
type MemoCache<'Node> =
    {
        /// The result trees, keyed by the full `(function, param-set)` pre-image, not a digest of it.
        Entries: Map<string, 'Node>
        /// Applications served from `Entries` without re-deriving.
        Hits: int
        /// Memoisable applications computed and stored; a refused application counts nowhere.
        Misses: int
        /// Applications computed directly because the observed effect was not pure and deterministic.
        Bypasses: int
    }

/// One inner function of a memoised composition (Phase 391; a positional triple before `0.37.0`):
/// what `Function.applyMemoComposed` applies through the memo and composes into the outer.
type MemoStep<'Node> =
    {
        /// The slot address in the outer the inner's result is composed into.
        Slot: string
        /// The inner function.
        Inner: 'Node
        /// The inner's own hole bindings.
        Args: Map<string, Arg<'Node>>
    }

/// Companion helpers for `MemoCache` — the empty memo, its size, and the memoisability predicate.
module Memo =

    /// The empty memo.
    let empty: MemoCache<'Node> =
        { Entries = Map.empty
          Hits = 0
          Misses = 0
          Bypasses = 0 }

    /// The number of distinct cached result trees.
    let count (c: MemoCache<'Node>) : int = Map.count c.Entries

    /// The soundness predicate (Phase 49 — Fork 3 + host purity): a function may be served from / stored
    /// in the memo only when its effect is fully pure & deterministic. A non-`Deterministic` source
    /// (clock / random / network) would make a cached result stale (replay must re-read the live source,
    /// not a snapshot), and a host effect (reads / writes) would be silently skipped on a hit — so
    /// neither is ever memoised. Equivalent to `e = Effect.pureDeterministic`, written as the explicit
    /// two-axis check. As of Phase 53 `applyMemo` feeds this the **observed** effect
    /// (`Function.observedEffect` — the widest effect over the whole subtree), not the declared root, so
    /// the cache stays sound even when a root *under-declares* an impure descendant; combined with the
    /// artifact contract's Fork-1 totality, a memoisable function's result is reproducible from
    /// `(function-hash, param-set)` alone.
    let isMemoisable (e: EffectClass) : bool =
        e.Host = Pure && Set.isEmpty e.Determinism

    /// A lookup that counts a `Hit` when the key is held; an absent key counts nowhere.
    let internal hit (key: string) (c: MemoCache<'Node>) : ('Node * MemoCache<'Node>) option =
        Map.tryFind key c.Entries
        |> Option.map (fun t -> t, { c with Hits = c.Hits + 1 })

    /// Store a computed result under its key, counting a `Miss`.
    let internal store (key: string) (r: 'Node) (c: MemoCache<'Node>) : MemoCache<'Node> =
        { c with
            Entries = Map.add key r c.Entries
            Misses = c.Misses + 1 }

    /// Count a `Bypass`.
    let internal bypass (c: MemoCache<'Node>) : MemoCache<'Node> = { c with Bypasses = c.Bypasses + 1 }

/// A BOUNDED application memo (Phase 490): a `MemoCache` that retains at most `Capacity` entries and
/// evicts the least-recently-used one when a store would exceed the bound. The eviction state lives
/// in this record beside the cache, so a host memoising in a long-lived process keeps no recency
/// stamps of its own, and threads it by value exactly as it threads a `MemoCache` (GP2).
///
/// **Recency.** An entry is USED when it is stored (`BoundedMemo.add`, an application's miss) and
/// when it is served (`BoundedMemo.tryFind`, an application's hit). A bypassed or refused application
/// uses nothing. When a store makes the cache hold more than `Capacity` entries, the entry used
/// longest ago is evicted, until the bound holds again; storing a key the cache already holds
/// replaces its result, uses it, and evicts nothing.
///
/// **Eviction changes cost, never a result.** `Function.applyMemoBounded` answers exactly what
/// `Function.applyMemo` answers over an unbounded cache — a served entry is the stored result of the
/// same `(function, param-set)` pre-image — and the only difference is that an evicted application
/// is computed again (a `Miss`) where the unbounded cache would have served it (a `Hit`).
/// `Conformance.memoLawsAt` certifies both halves: the answers, and the retained set as the stated
/// LRU set.
///
/// **Cost.** A touch and an eviction are each `O(log n)` in the retained count — the order of the
/// `Map` lookup that finds the entry, so the bound adds no asymptotic cost to a hit or a miss.
///
/// The representation is private: build one with `BoundedMemo.empty` or `BoundedMemo.ofCache`, and
/// read the portable `MemoCache` (to persist, or to ship to another process) from `Cache`.
type BoundedMemoCache<'Node> =
    private
        {
            Memo: MemoCache<'Node>
            Bound: int
            /// The number of entries `Memo` holds (`Map.count` walks the map).
            Size: int
            /// The last use tick issued; ticks strictly increase, so two uses never tie.
            Clock: int64
            /// Each retained key's last-use tick.
            Ticks: Map<string, int64>
            /// The inverse of `Ticks`: its least key is the least-recently-used entry.
            Order: Map<int64, string>
        }

    /// The retained entries and the counters, as the portable `MemoCache` record — what a host
    /// persists. The recency is not part of it; `BoundedMemo.ofCache` re-seeds one.
    member b.Cache: MemoCache<'Node> = b.Memo

    /// The bound: the most entries the cache retains (zero retains nothing).
    member b.Capacity: int = b.Bound

/// The operations of a `BoundedMemoCache` (Phase 490). `tryFind`, `add` and `noteBypass` are what
/// `Function.applyMemoBounded` threads; a host keyed on its own content addresses calls them
/// directly, with the same counting `applyMemo` uses.
module BoundedMemo =

    let private touch (key: string) (b: BoundedMemoCache<'Node>) : BoundedMemoCache<'Node> =
        let tick = b.Clock + 1L

        let order =
            match Map.tryFind key b.Ticks with
            | Some old -> Map.remove old b.Order
            | None -> b.Order

        { b with
            Clock = tick
            Ticks = Map.add key tick b.Ticks
            Order = Map.add tick key order }

    let rec private evict (b: BoundedMemoCache<'Node>) : BoundedMemoCache<'Node> =
        if b.Size <= b.Bound then
            b
        else
            let tick, key = Map.minKeyValue b.Order

            evict
                { b with
                    Memo =
                        { b.Memo with
                            Entries = Map.remove key b.Memo.Entries }
                    Size = b.Size - 1
                    Ticks = Map.remove key b.Ticks
                    Order = Map.remove tick b.Order }

    /// The empty bounded memo retaining at most `capacity` entries. A negative capacity is read as
    /// zero: a cache that retains nothing, so every memoisable application computes (a `Miss`).
    let empty (capacity: int) : BoundedMemoCache<'Node> =
        { Memo = Memo.empty
          Bound = max 0 capacity
          Size = 0
          Clock = 0L
          Ticks = Map.empty
          Order = Map.empty }

    /// A bounded memo seeded from a portable `MemoCache` (a persisted snapshot, or another process's
    /// cache), counters carried. The carried entries have no recency, so each is read as used before
    /// anything this cache does, in key order; when they exceed `capacity`, the least keys go first.
    let ofCache (capacity: int) (cache: MemoCache<'Node>) : BoundedMemoCache<'Node> =
        let seeded =
            (empty capacity, cache.Entries)
            ||> Map.fold (fun b key _ -> touch key { b with Size = b.Size + 1 })

        evict { seeded with Memo = cache }

    /// The number of retained entries.
    let count (b: BoundedMemoCache<'Node>) : int = b.Size

    /// The retained keys, least-recently-used first — the order eviction takes them in.
    let byRecency (b: BoundedMemoCache<'Node>) : string list = b.Order |> Map.toList |> List.map snd

    /// Serve the entry held at `key`, counting a `Hit` and making it the most-recently-used; `None`
    /// when the key is not retained (nothing counted, nothing used).
    let tryFind (key: string) (b: BoundedMemoCache<'Node>) : ('Node * BoundedMemoCache<'Node>) option =
        Memo.hit key b.Memo
        |> Option.map (fun (t, m) -> t, touch key { b with Memo = m })

    /// Store a computed result at `key`, counting a `Miss` and making it the most-recently-used; a
    /// new key that takes the cache past its bound evicts the least-recently-used entry.
    let add (key: string) (result: 'Node) (b: BoundedMemoCache<'Node>) : BoundedMemoCache<'Node> =
        let size = if Map.containsKey key b.Ticks then b.Size else b.Size + 1

        touch
            key
            { b with
                Memo = Memo.store key result b.Memo
                Size = size }
        |> evict

    /// Count a `Bypass`: an application computed directly because it is not memoisable.
    let noteBypass (b: BoundedMemoCache<'Node>) : BoundedMemoCache<'Node> = { b with Memo = Memo.bypass b.Memo }

/// The admission check over a signature's entries (Phase 307).
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module Signature =

    /// One segment of a qualified name: one or more ASCII letters, digits, `_` or `-` (D281).
    let internal wellFormedSegment (s: string) : bool =
        s.Length > 0
        && s
           |> Seq.forall (fun c ->
               (c >= 'a' && c <= 'z')
               || (c >= 'A' && c <= 'Z')
               || (c >= '0' && c <= '9')
               || c = '_'
               || c = '-')

    /// Is the qualified name well-formed (Phase 712, D281): every `.`-separated segment satisfies
    /// the segment grammar, so no segment is empty and none holds a character outside it.
    let internal wellFormedName (name: string) : bool =
        name.Split '.' |> Array.forall wellFormedSegment

    /// The first reason the signature is not a well-formed declaration, in declaration order, or
    /// `Ok ()`. Each entry is checked in one fixed order (Phase 712, D281): its qualified name
    /// against the segment grammar (`IllFormedHoleName`), then against the names of the entries
    /// before it (`DuplicateHoleName`), then its address against theirs (`DuplicateHoleAddr`), then
    /// its space, which `Space.wellFormed` may refuse (`EmptySpace`, `NonFiniteBound`, each naming
    /// the qualified name). Totality is the registries' other admission check (`Function.isTotal`,
    /// refused `NonTotalCapability`); the two together are the gate `CapabilityRegistry.register`,
    /// `FunctionRegistry.register` and `CapabilityCodec`'s readers run, so a declaration a seam
    /// admits has distinct, well-formed qualified names, distinct addresses, and spaces a value can
    /// lie in and JSON can spell — and `Function.toJsonSchema` over it has distinct property keys
    /// and finite bounds.
    let validate (sg: Signature) : Result<unit, DeclarationFault> =
        let rec go (names: Set<string>) (addrs: Set<string>) =
            function
            | [] -> Ok()
            | (e: SigEntry) :: rest ->
                if not (wellFormedName e.Name) then
                    Error(IllFormedHoleName e.Name)
                elif names.Contains e.Name then
                    Error(DuplicateHoleName e.Name)
                elif addrs.Contains e.Addr then
                    Error(DuplicateHoleAddr e.Addr)
                else
                    match e.Space |> Option.map (fun sp -> sp, Space.wellFormed sp) with
                    | Some(sp, Error SpaceFault.Empty) -> Error(EmptySpace(e.Name, sp))
                    | Some(_, Error SpaceFault.NonFinite) -> Error(NonFiniteBound e.Name)
                    | _ -> go (names.Add e.Name) (addrs.Add e.Addr) rest

        go Set.empty Set.empty sg.Holes

/// The generic artifact-function operations — `signature` / `apply` / `curry` /
/// `compose` — over the witness, under the three laws. UI's parameterised fragment and
/// Calc's parameterised model both express their `apply` through these.
module Function =

    /// Derive the introspectable signature from a tree: one `SigEntry.ofHoleDecl` per declared hole,
    /// in the witness's order, so a whole signature and a single hole's entry are one mapping.
    let signature (w: ArtifactWitness<'Node, 'Id>) (name: string) (node: 'Node) : Signature =
        { Name = name
          Holes = w.Holes node |> List.map SigEntry.ofHoleDecl
          Effect = w.Effect node }

    /// Drop the given (already-bound) hole addresses from a signature (Phase 24) — for projecting a
    /// curried artifact whose domain `Bind` does not itself clear bound holes from `w.Holes`. A
    /// witness whose `Bind` clears the hole already gets a narrowed `signature` for free (re-deriving
    /// `signature` over the curried tree omits the bound addresses); this is the explicit path for
    /// witnesses that don't, so `toSchema` / `toJsonSchema` over the result advertise only the
    /// still-open holes (both `properties` and `required`). Hygiene: addresses, never bare names.
    let signatureExcluding (boundAddrs: Set<string>) (sg: Signature) : Signature =
        { sg with
            Holes = sg.Holes |> List.filter (fun e -> not (boundAddrs.Contains e.Addr)) }

    /// One entry's half of the totality law: a repeat hole ranges over a count space. What `isTotal`
    /// asks of every entry and `Capability`'s admission gate asks of each, to name the ones that fail.
    let internal isTotalEntry (e: SigEntry) : bool =
        match e.Kind with
        | RepeatHole s -> Space.isCount s
        | ValueHole _
        | SlotHole _
        | ActionHole _ -> true

    /// Totality law: every repeat hole ranges over a count space (`Space.isCount` — a capped,
    /// non-empty, non-negative `IntRange`, Phase 307).
    let isTotal (sg: Signature) : bool = sg.Holes |> List.forall isTotalEntry

    /// The data holes of a tree — every declared hole but the action holes, which `bindHandlers`
    /// fills on the behaviour axis.
    let private dataHoles (w: ArtifactWitness<'Node, 'Id>) (node: 'Node) : HoleDecl list =
        w.Holes node
        |> List.filter (fun h ->
            match h.Kind with
            | ActionHole _ -> false
            | _ -> true)

    /// Is the tree CLOSED (Phase 307) — does it declare no data hole? An action hole does not open a
    /// tree: it is bound on the behaviour axis, after application. Strict `apply` answers a closed
    /// tree when every slot argument it was handed is closed (`SlotArgOpen` otherwise).
    let isClosed (w: ArtifactWitness<'Node, 'Id>) (node: 'Node) : bool = List.isEmpty (dataHoles w node)

    /// The number of slot holes among `hs`.
    let private slotCount (hs: HoleDecl list) : int =
        hs
        |> List.filter (fun h ->
            match h.Kind with
            | SlotHole _ -> true
            | _ -> false)
        |> List.length

    /// The first node, in preorder, that declares a slot hole and has a hole beneath it. The witness
    /// enumerates the holes of any subtree it is handed, addressed relative to that subtree, so the
    /// check COUNTS and never compares addresses or names (a name is inert by the hygiene law): a
    /// node declares a slot of its own when its subtree holds more slots than its children's
    /// subtrees do, and has a hole beneath it when its children's subtrees hold any hole at all.
    let private holeUnderSlot (w: ArtifactWitness<'Node, 'Id>) (node: 'Node) : DeclarationFault option =
        Tree.preorder w.Tree node
        |> List.tryPick (fun n ->
            let below = w.Tree.Children n |> List.map w.Holes

            if
                List.exists (List.isEmpty >> not) below
                && slotCount (w.Holes n) > List.sumBy slotCount below
            then
                Some(HoleUnderSlot(w.IdW.ToString(w.Tree.Id n)))
            else
                None)

    /// The admission check over an ARTIFACT (Phase 307): `Signature.validate` over its derived
    /// signature, then the check only the witness can make — no hole lies beneath a slot hole
    /// (`HoleUnderSlot`). `Ok ()` is a declaration whose holes have distinct, well-formed qualified
    /// names (Phase 712), distinct addresses, spaces a
    /// value can lie in, and no binding that another binding erases. `compose` runs it over the
    /// tree it builds; a host runs it over an artifact before deriving the capability it registers.
    ///
    /// The witness also sees the SEGMENTS a qualified name is joined from (Phase 712, D281): a hole
    /// whose own name, or the name of a slot it was composed through, holds a `.` or breaks the
    /// segment grammar is `IllFormedHoleName`, at that hole's place in declaration order, even where
    /// the joined name reads as well-formed (`a.b` written as one name is not the slot `a`'s `b`).
    let validate (w: ArtifactWitness<'Node, 'Id>) (node: 'Node) : Result<unit, DeclarationFault> =
        let holes = w.Holes node

        let sg =
            { Name = ""
              Holes = holes |> List.map SigEntry.ofHoleDecl
              Effect = w.Effect node }

        match
            holes
            |> List.tryFindIndex (fun h -> not (List.forall Signature.wellFormedSegment (h.Slots @ [ h.Name ])))
        with
        | Some i ->
            Signature.validate { sg with Holes = List.take i sg.Holes }
            |> Result.bind (fun () -> Error(IllFormedHoleName sg.Holes[i].Name))
        | None -> Signature.validate sg
        |> Result.bind (fun () ->
            match holeUnderSlot w node with
            | Some fault -> Error fault
            | None -> Ok())

    /// First totality violation among a hole set, if any.
    let private guardTotal (holes: HoleDecl list) : ApplyError option =
        holes
        |> List.tryPick (fun h ->
            match h.Kind with
            | RepeatHole s when not (Space.isCount s) -> Some(NonTotal h.Addr)
            | _ -> None)

    /// Validate an argument against a hole kind before lowering it.
    let private validateArg
        (w: ArtifactWitness<'Node, 'Id>)
        (addr: string)
        (kind: HoleKind)
        (arg: Arg<'Node>)
        : Result<unit, ApplyError> =
        match kind, arg with
        | ValueHole space, ValueArg s ->
            if Space.validate space s then
                Ok()
            else
                Error(ValueOutOfSpace(addr, space, s))
        | RepeatHole space, ValueArg s ->
            if not (Space.isCount space) then Error(NonTotal addr)
            elif Space.validate space s then Ok()
            else Error(ValueOutOfSpace(addr, space, s))
        | SlotHole constraintOpt, SlotArg node ->
            match constraintOpt with
            | Some k when w.Tree.KindTag node <> k -> Error(SlotKindMismatch(addr, k, w.Tree.KindTag node))
            | _ -> Ok()
        | (ValueHole _ | RepeatHole _), SlotArg _ -> Error(NotASlot addr)
        | SlotHole _, ValueArg _ -> Error(NotASlot addr)
        // Defensive: action holes live on the behaviour axis and are filtered out before `bindArgs`
        // reaches `validateArg`, so no data arg ever targets one — refuse if one slips through.
        | ActionHole _, _ -> Error(NotASlot addr)

    /// Bind the provided args into the tree, by absolute address (hygiene). `strict`
    /// requires every declared hole to be bound (full application); non-strict leaves
    /// unbound holes in place (partial application). Shared by `apply` and `curry`.
    let private bindArgs
        (strict: bool)
        (w: ArtifactWitness<'Node, 'Id>)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        : Result<'Node, ApplyError> =
        // Action holes live on the *behaviour* axis (bound by `bindHandlers`), not the data axis —
        // exclude them here so the artifact stays apply-able and a strict apply does not demand a
        // value/slot arg for a dispatch slot. The tree itself remains pure regardless.
        let holes = dataHoles w node

        match guardTotal holes with
        | Some e -> Error e
        | None ->
            let declared = holes |> List.map _.Addr

            // Reject args that don't address a declared hole.
            match
                args
                |> Map.toList
                |> List.map fst
                |> List.tryFind (fun a -> not (List.contains a declared))
            with
            | Some unknown -> Error(UnknownHoleAddr(unknown, declared))
            | None ->
                // Fold over holes in declaration order, threading the (re-derived) tree.
                let rec go (cur: 'Node) (unbound: string list) =
                    function
                    | [] ->
                        if strict && not (List.isEmpty unbound) then
                            Error(RequiredHolesUnbound(List.rev unbound))
                        else
                            Ok cur
                    | (h: HoleDecl) :: rest ->
                        match Map.tryFind h.Addr args with
                        | None -> go cur (h.Addr :: unbound) rest
                        | Some arg ->
                            match validateArg w h.Addr h.Kind arg with
                            | Error e -> Error e
                            | Ok() ->
                                match w.Bind h.Addr arg cur with
                                | Ok cur' -> go cur' unbound rest
                                | Error m -> Error(BindFailed(h.Addr, m))

                // Phase 307: a full application binds closed trees only — the first slot argument,
                // in address order, that still has open data holes is refused before any binding.
                let openSlot =
                    if not strict then
                        None
                    else
                        args
                        |> Map.toList
                        |> List.tryPick (fun (a, arg) ->
                            match arg with
                            | SlotArg sub ->
                                match dataHoles w sub with
                                | [] -> None
                                | hs -> Some(SlotArgOpen(a, hs |> List.map _.Addr))
                            | ValueArg _ -> None)

                match openSlot with
                | Some e -> Error e
                | None -> go node [] holes

    /// Apply the artifact-function to a full argument set — every declared hole must be
    /// bound, and every slot argument must be closed (`isClosed`; `SlotArgOpen` otherwise, Phase
    /// 307), so an `Ok` result has no open data hole the arguments put there. Hygiene: args are
    /// keyed by absolute address.
    let apply
        (w: ArtifactWitness<'Node, 'Id>)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        : Result<'Node, ApplyError> =
        bindArgs true w args node

    /// Partial application — bind a subset of holes, returning a narrower artifact
    /// (the content-pack formalism). The remaining holes stay open.
    let curry
        (w: ArtifactWitness<'Node, 'Id>)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        : Result<'Node, ApplyError> =
        bindArgs false w args node

    /// The effect class of composing `inner` into `outer` — the join law, enforced and
    /// never optional.
    let composedEffect (w: ArtifactWitness<'Node, 'Id>) (inner: 'Node) (outer: 'Node) : EffectClass =
        Effect.join (w.Effect outer) (w.Effect inner)

    /// Compose: wire `inner`'s tree into `outer`'s tree-typed slot at `slotAddr`. The
    /// slot's kind constraint (if any) is checked; the result's effect is the join. Totality is
    /// checked first, on both parts, exactly as `composeAcross` checks it (Phase 295): a part
    /// carrying a repeat over no count space makes the composed function non-total, so the
    /// composition is refused `NonTotal`, never built. And the RESULT is checked (Phase 307): a
    /// composed tree `validate` refuses — an inner hole on an address the outer already uses, which
    /// would let one argument fill both — is refused `IllFormedResult`, never returned.
    let compose
        (w: ArtifactWitness<'Node, 'Id>)
        (slotAddr: string)
        (inner: 'Node)
        (outer: 'Node)
        : Result<'Node, ApplyError> =
        let holes = w.Holes outer

        match guardTotal holes |> Option.orElse (guardTotal (w.Holes inner)) with
        | Some e -> Error e
        | None ->
            match holes |> List.tryFind (fun h -> h.Addr = slotAddr) with
            | None -> Error(UnknownHoleAddr(slotAddr, holes |> List.map _.Addr))
            | Some h ->
                match h.Kind with
                | SlotHole constraintOpt ->
                    match constraintOpt with
                    | Some k when w.Tree.KindTag inner <> k ->
                        Error(SlotKindMismatch(slotAddr, k, w.Tree.KindTag inner))
                    | _ ->
                        match w.Bind slotAddr (SlotArg inner) outer with
                        | Ok n ->
                            match validate w n with
                            | Ok() -> Ok n
                            | Error fault -> Error(IllFormedResult fault)
                        | Error m -> Error(BindFailed(slotAddr, m))
                | _ -> Error(NotASlot slotAddr)

    /// The effect class of composing a `'B`-witness `inner` ACROSS the boundary into a
    /// `'A`-witness `outer` (Phase 47) — the join law carried across heterogeneous witnesses:
    /// the composed function's effect = the componentwise join of its two parts' (Fork 3). The
    /// cross-witness analogue of `composedEffect`; surfaced as a function (not a witness field)
    /// so the join is recomputable on demand without `'A` having to declare it.
    let composedEffectAcross
        (wa: ArtifactWitness<'A, 'IdA>)
        (wb: ArtifactWitness<'B, 'IdB>)
        (inner: 'B)
        (outer: 'A)
        : EffectClass =
        Effect.join (wa.Effect outer) (wb.Effect inner)

    /// Compose ACROSS witnesses (Phase 47) — the higher-order, heterogeneous step: wire a
    /// `'B`-witness artifact-function's output into the typed slot of an `'A`-witness
    /// artifact-function, yielding ONE composed `'A` artifact-function of the combined signature.
    /// `compose` wires within a single witness; this is the "trees into holes ACROSS
    /// domains" move — an app-function whose slot binds a UI-function whose slot binds a
    /// data-function, as one typed, replayable, verifiable artifact.
    ///
    /// The two witnesses + the cross-witness slot binding ride as PER-CALL PARAMETERS (GP2),
    /// never a new witness field: `wb` is the inner witness, and `embed : 'B -> 'A` lifts the
    /// inner's output into a node the outer's slot can hold — the one genuinely cross-domain step
    /// (how a data subtree becomes a UI node), supplied by the host, not assumed by Core (D5: the
    /// core mints nothing and assumes no embedding; the domain owns it).
    ///
    /// The three Forks carry across the boundary:
    ///   • Fork 1 (totality)  — rejected, never run, if EITHER part carries an unbounded repeat
    ///                          hole, since the combined function's holes are the union of the
    ///                          two parts' and a single unbounded repeat makes that union non-total.
    ///   • Fork 2 (hygiene)   — the slot is bound by its absolute lexical address, never a name;
    ///                          the embedded inner's holes re-root UNDER that address, so two
    ///                          cross-witness compositions into distinct slots cannot capture.
    ///   • Fork 3 (effect)    — surfaced via `composedEffectAcross` (the componentwise join).
    ///
    /// The composed result is checked exactly as `compose` checks its own (Phases 307, 383): a tree
    /// `validate` refuses under `wa` — an embedded hole on an address the outer already uses — is
    /// refused `IllFormedResult`, never returned.
    let composeAcross
        (wa: ArtifactWitness<'A, 'IdA>)
        (wb: ArtifactWitness<'B, 'IdB>)
        (embed: 'B -> 'A)
        (slotAddr: string)
        (inner: 'B)
        (outer: 'A)
        : Result<'A, ApplyError> =
        // Fork 1 — totality across the boundary: a part carrying an unbounded repeat would make
        // the combined function non-total, so reject it (never run) rather than compose.
        match guardTotal (wa.Holes outer) with
        | Some e -> Error e
        | None ->
            match guardTotal (wb.Holes inner) with
            | Some e -> Error e
            | None ->
                let holes = wa.Holes outer

                match holes |> List.tryFind (fun h -> h.Addr = slotAddr) with
                | None -> Error(UnknownHoleAddr(slotAddr, holes |> List.map _.Addr))
                | Some h ->
                    match h.Kind with
                    | SlotHole constraintOpt ->
                        // the cross-witness slot binding: lift the inner B-output into an A-node.
                        let embedded = embed inner

                        match constraintOpt with
                        | Some k when wa.Tree.KindTag embedded <> k ->
                            Error(SlotKindMismatch(slotAddr, k, wa.Tree.KindTag embedded))
                        | _ ->
                            // Fork 2 — bind by absolute address; the inner's holes re-root under it.
                            // And the RESULT is checked, as `compose` checks it (Phase 383): a
                            // composed tree `validate` refuses is `IllFormedResult`, never returned.
                            match wa.Bind slotAddr (SlotArg embedded) outer with
                            | Ok n ->
                                match validate wa n with
                                | Ok() -> Ok n
                                | Error fault -> Error(IllFormedResult fault)
                            | Error m -> Error(BindFailed(slotAddr, m))
                    | _ -> Error(NotASlot slotAddr)

    /// Bind a typed handler table to the artifact's declared action holes, validated against the
    /// signature (fuaran#318) — the behaviour-axis analogue of `apply`. The artifact tree is never
    /// touched: it stays a pure `Node<unit>`-equivalent; `bindHandlers` returns the validated
    /// host-side sidecar. Three checks, default-deny by shape:
    ///   1. every handler key addresses a *declared action hole* (a non-action hole is `NotAnActionHole`;
    ///      an unknown address is `UnknownActionAddr`, enumerating the declared actions);
    ///   2. each bound handler's declared effect is `covered` by its hole's declared ceiling
    ///      (`HandlerEffectExceedsCeiling` names both) — a handler can never out-effect the artifact;
    ///   3. every action hole is bound (an unbound dispatch slot is a dead control — `RequiredActionsUnbound`).
    /// The *message typing* (`'Msg`) is NOT checked here — it lives in the host language: in F# the
    /// `'Handler` map is statically typed at the binding site; a generated C#/VB host emits a typed
    /// hole-binding surface (one typed parameter per action hole) from this same signature. So there is
    /// no per-language typed-dispatch special case — the signature is the single source.
    let bindHandlers
        (w: ArtifactWitness<'Node, 'Id>)
        (handlers: Map<string, HandlerBinding<'Handler>>)
        (node: 'Node)
        : Result<HandlerTable<'Handler>, BindHandlerError> =
        let allAddrs = w.Holes node |> List.map _.Addr

        let actionHoles =
            w.Holes node
            |> List.choose (fun h ->
                match h.Kind with
                | ActionHole eff -> Some(h.Addr, eff)
                | _ -> None)

        let actionAddrs = actionHoles |> List.map fst

        // 1. every handler key addresses a declared action hole.
        let rec checkKeys =
            function
            | [] -> Ok()
            | (addr, _) :: rest ->
                if List.contains addr actionAddrs then
                    checkKeys rest
                elif List.contains addr allAddrs then
                    Error(NotAnActionHole addr)
                else
                    Error(UnknownActionAddr(addr, actionAddrs))

        checkKeys (Map.toList handlers)
        |> Result.bind (fun () ->
            // 2. each bound handler's effect is covered by its hole's declared ceiling.
            let rec checkEffects =
                function
                | [] -> Ok()
                | (addr, ceiling) :: rest ->
                    match Map.tryFind addr handlers with
                    | Some hb when not (Effect.covers ceiling hb.Effect) ->
                        Error(HandlerEffectExceedsCeiling(addr, ceiling, hb.Effect))
                    | _ -> checkEffects rest

            checkEffects actionHoles)
        |> Result.bind (fun () ->
            // 3. every action hole is bound (default-deny by shape).
            let unbound = actionAddrs |> List.filter (fun a -> not (Map.containsKey a handlers))

            if List.isEmpty unbound then
                Ok { Handlers = handlers }
            else
                Error(RequiredActionsUnbound unbound))

    /// The widest effect ACTUALLY present in the artifact subtree — the componentwise join of every
    /// node's declared `EffectClass` over a preorder walk (`Effect.pureDeterministic` is the join
    /// identity). This is the *observed* effect: it sees past a root that under-declares, because it
    /// walks every descendant. `auditEffect` compares the declared root against it, and `applyMemo`
    /// (Phase 53) gates memoisation on it — keying on what the function *actually does*, never on a
    /// root declaration that may lie.
    let observedEffect (w: ArtifactWitness<'Node, 'Id>) (node: 'Node) : EffectClass =
        Tree.preorder w.Tree node
        |> List.map w.Effect
        |> List.fold Effect.join Effect.pureDeterministic

    /// Effect-soundness audit (fuaran#248) — the teeth on the mandatory effect signature.
    /// Walk the artifact subtree (`observedEffect`), join every node's declared `EffectClass`
    /// componentwise into the *actual* effect, and verify the artifact's top-level declared class
    /// `covers` it. `Ok` when the declaration is at least as wide as the truth on both
    /// axes; `Error (declared, actual)` names both when a descendant leaks an effect the
    /// top under-declares (exactly how impurity slips in past a `Pure`-declared artifact).
    let auditEffect (w: ArtifactWitness<'Node, 'Id>) (node: 'Node) : Result<unit, EffectClass * EffectClass> =
        let declared = w.Effect node
        let actual = observedEffect w node

        if Effect.covers declared actual then
            Ok()
        else
            Error(declared, actual)

    // ---- THE TAG CONVENTION (Phase 251) ----
    // Three JSON spellings leave this package and its `Query` sibling, one per kind of artefact,
    // and the choice is by artefact, never by taste:
    //
    //   * A WIRE DOCUMENT — something a codec encodes and decodes back (`CapabilityCodec`,
    //     `QueryCodec`, `CapabilityPipeline.encode`: declarations, invocations, the `Deferred`
    //     envelope, the typed refusals) — is discriminated by `"$type"` (`Canonical.typed`), the
    //     DU-position convention: `"$type"` sorts first under `Canonical.write Rendering.CrossHost`, and a reader dispatches
    //     on it.
    //   * A DESCRIPTOR in the substrate's own vocabulary that is read and never decoded back —
    //     `toSchema` below — is tagged by `"kind"` (`Json.kindObj`), the convention of every
    //     domain node and op on the tree wire, which is what such a descriptor is read beside.
    //   * A STANDARD JSON SCHEMA for a model — `Function.toJsonSchema`, `Query.toJsonSchema` — carries
    //     no tag at all: it is JSON Schema, so it says `"type": "object"`, and everything the
    //     standard has no keyword for (the effect class, action holes, a query's result row) rides
    //     under an `x-` key OUTSIDE `properties`, so it never reads as an argument to fill.

    // ---- signature → JSON tool-schema projection (fuaran#247) ----
    // The value space is written in its frozen descriptor spelling (`SpaceCodec.descriptorJson`)
    // and the effect by `EffectCodec` (Phase 295): one writer each, shared with the codecs.

    /// The members an entry's kind writes after the four fixed ones (Phase 409; one table for the
    /// descriptor and the capability codec): a value or repeat hole's `space`, a constrained slot's
    /// `slotKind`, an action hole's `actionEffect`. A slot's space is DERIVED from its constraint
    /// (Phase 229), so it is never written. `spaceJson` is the caller's spelling of a space.
    let internal kindMembers (spaceJson: ValueSpace -> JVal) (k: HoleKind) : (string * JVal) list =
        match k with
        | ValueHole s
        | RepeatHole s -> [ "space", spaceJson s ]
        | SlotHole(Some c) -> [ "slotKind", JStr c ]
        | SlotHole None -> []
        | ActionHole eff -> [ "actionEffect", EffectCodec.toJson eff ]

    let private entryJson (e: SigEntry) : JVal =
        // base fields always present; the constraint fields appear only when they apply
        // (the wire JVal model has no null — absence is omission, not a null field).
        [ "addr", JStr e.Addr
          "name", JStr e.Name
          "kind", JStr(HoleKind.tag e.Kind)
          "required", JBool e.Required ]
        @ kindMembers SpaceCodec.descriptorJson e.Kind
        |> JObj

    /// Project a derived signature into a canonical `"kind":"signature"` JSON object
    /// (fuaran#247) — the generic artifact-function-as-tool schema. Each hole becomes a
    /// typed property (value-space → min/max/enum/length constraints, slot → its
    /// kind-constraint), the two-axis effect class travels alongside, and the required
    /// holes are listed by qualified name (Phase 712, D281 — the key an invocation binds by; each
    /// hole still carries its `addr`) — so the orchestrator-facing tool descriptor is produced once
    /// in the core, not re-derived per domain. `Json.render` of the result is canonical +
    /// stable for a fixed signature.
    let toSchema (sg: Signature) : JVal =
        Json.kindObj
            "signature"
            [ "name", JStr sg.Name
              "effect", EffectCodec.toJson sg.Effect
              "holes", JArr(sg.Holes |> List.map entryJson)
              "required", JArr(sg.Holes |> List.filter _.Required |> List.map (fun h -> JStr h.Name)) ]

    // ---- the argument object a model writes (Phase 714, DECISIONS.md D282) ----

    /// How a value of a space is written in a model's argument object: the JSON-Schema keywords
    /// that state it, the JSON kind they name (a phrase for a `WrongKind` refusal; `None` where any
    /// JSON value is admitted), and the reading of one JSON value of that kind into the seam's
    /// spelling under a named encoding (`None` for a value of another kind; Phase 762, D300: only a
    /// tree's and a document's spelling read the encoding). ONE entry per space, read by both
    /// `toJsonSchema` (the keywords) and `CapabilityCodec.decodeArgs` (the kind and the spelling,
    /// then the seam's own membership, `Space.canonical`), so the schema a model is given and the
    /// reader of its answer cannot drift apart.
    type internal ArgumentForm =
        { Keywords: (string * JVal) list
          Kind: string option
          Spell: EncodingProfile -> JVal -> string option }

    /// An integer's spelling: a JSON integer, or a number with no fractional part (JSON Schema's
    /// `integer`). One past the 32-bit range is spelled as the number it is, which the integer
    /// reader then refuses as out of range.
    let private integerSpelling (v: JVal) : string option =
        match v with
        | JInt n -> Some(string n)
        | JFloat f when
            not (System.Double.IsNaN f || System.Double.IsInfinity f)
            && System.Math.Floor f = f
            ->
            if f >= float System.Int32.MinValue && f <= float System.Int32.MaxValue then
                Some(string (int f))
            else
                Some(FloatLayout.canonical f)
        | _ -> None

    /// The argument form of a value space (see `ArgumentForm`).
    let internal argumentForm (s: ValueSpace) : ArgumentForm =
        let text (v: JVal) =
            match v with
            | JStr t -> Some t
            | _ -> None

        let str = Some "a string"

        match s with
        | IntRange(lo, hi) ->
            { Keywords = [ "type", JStr "integer"; "minimum", JInt lo; "maximum", JInt hi ]
              Kind = Some "an integer"
              Spell = fun _ -> integerSpelling }
        | FloatRange(lo, hi) ->
            { Keywords = [ "type", JStr "number"; "minimum", JFloat lo; "maximum", JFloat hi ]
              Kind = Some "a number"
              Spell =
                fun _ ->
                    function
                    | JInt n -> Some(string n)
                    | JFloat f -> Some(FloatLayout.canonical f)
                    | _ -> None }
        | StringLen(lo, hi) ->
            { Keywords = [ "type", JStr "string"; "minLength", JInt lo; "maxLength", JInt hi ]
              Kind = str
              Spell = fun _ -> text }
        | Enum xs ->
            { Keywords = [ "enum", JArr(xs |> List.map JStr) ]
              Kind = str
              Spell = fun _ -> text }
        | AnyString ->
            { Keywords = [ "type", JStr "string" ]
              Kind = str
              Spell = fun _ -> text }
        // A tree is an object whose string `kind` is the slot's constraint where it has one: what
        // `Space.slotKindOf` reads, stated so the schema refuses what the seam refuses (D282).
        //
        // Its spelling is the object AS AUTHORED, and not a canonical form (DECISIONS.md D298):
        // `Json.renderWith` under either profile keeps the members in authored order at every depth and
        // a float zero's sign, and `Space.canonical` hands that text on unchanged. The profile spells the
        // strings' control characters (Phase 762, D300); `V2` is `Json.render`, D298's bytes. Only the
        // `Document` arm below ends in `Rendering.CrossHost` text. This text is what
        // `Capability.invocationKey` and `invocationPreimage` read, so sorting it here would move
        // every capture key and grant over a tree whose members are not already in sorted order.
        | SlotTree c ->
            let kind, described =
                match c with
                | Some k -> JObj [ "enum", JArr [ JStr k ] ], [ "description", JStr("slot of kind: " + k) ]
                | None -> JObj [ "type", JStr "string" ], []

            { Keywords =
                [ "type", JStr "object" ]
                @ described
                @ [ "properties", JObj [ "kind", kind ]; "required", JArr [ JStr "kind" ] ]
              Kind = Some "an object"
              Spell =
                fun profile ->
                    function
                    | JObj _ as o -> Some(Json.renderWith profile o)
                    | _ -> None }
        // A document is any JSON value, so it projects NO `type` keyword: a schema that said
        // `object` would refuse a list, and the type's own schema is its owner's to emit. Its text is
        // parsed and written again under `Rendering.CrossHost` by `Space.canonical`, so the profile it
        // is spelled under reaches no byte of the argument.
        | Document c ->
            { Keywords =
                match c with
                | Some t -> [ "description", JStr("document of type: " + t) ]
                | None -> []
              Kind = None
              Spell = fun profile v -> Some(Json.renderWith profile v) }

    /// One JSON value read as an argument in `s`: its kind first (`WrongKind`, expecting the kind
    /// the schema names), then the seam's membership (`OutOfRange`, expecting the space in words),
    /// answering the space's canonical spelling, a tree's under `profile` (Phase 762, D300). The
    /// refusal is at the value; the caller puts it under the member.
    let internal readArgument (profile: EncodingProfile) (s: ValueSpace) (v: JVal) : Result<string, DecodeError> =
        let form = argumentForm s

        match form.Spell profile v with
        | None -> Error(Decoder.wrongKind (defaultArg form.Kind "a JSON value") v)
        | Some spelled ->
            match Space.canonical s spelled with
            | Some canonical -> Ok canonical
            | None -> Error(DecodeError.make DecodeCode.OutOfRange (Space.describe s) spelled)

    // ---- signature → standard JSON Schema projection ----

    /// The `x-actions` entry for one action hole — addr, name, and the declared effect ceiling.
    let private actionEntryJson (e: SigEntry) : JVal =
        [ "addr", JStr e.Addr; "name", JStr e.Name ]
        @ (match e.Kind with
           | ActionHole eff -> [ "effect", EffectCodec.toJson eff ]
           | ValueHole _
           | SlotHole _
           | RepeatHole _ -> [])
        |> JObj

    /// Project a derived signature into a STANDARD JSON Schema `object` — the shape
    /// LLM tool-use APIs consume, so a saved artifact-function is a directly-registerable tool
    /// without per-orchestrator translation of `toSchema`'s bespoke shape. Each *data* hole
    /// (value / slot / repeat) becomes a property keyed by its QUALIFIED name (Phase 712, D281: the
    /// slots it was composed through, then its own name — unique in a signature `Signature.validate`
    /// admits, so two same-named holes composed through two slots are two keys), so a model's
    /// argument object is the invocation's argument list with no translation; the required ones
    /// (value + slot + bounded repeat — Phase 295) are listed by the same name; the two-axis effect class travels alongside as `x-effect`, OUTSIDE the parameter
    /// schema so it never pollutes the argument properties. Action holes (fuaran#318) are NOT
    /// arguments the LLM fills — they are the *host's* hole-binding surface (a human binds a
    /// handler) — so they travel under `x-actions`, also OUTSIDE `properties`/`required`. This is
    /// the trust split made wire-visible: the parameter schema is the inert structure the AI
    /// emits; `x-actions` is the behaviour a human binds. `x-actions` is omitted entirely when
    /// the artifact declares no action holes, so a data-only signature is byte-identical to
    /// before. `Json.render` of the result is canonical + stable for a fixed signature.
    ///
    /// Since Phase 714 (DECISIONS.md D282) each property's keywords are its space's `argumentForm`,
    /// the description `CapabilityCodec.decodeArgs` reads by, and the schema states what the seam
    /// refuses: `additionalProperties` is `false` (an argument naming no data hole is refused), and a
    /// slot's object requires a string `kind`, its constraint where it has one. `minLength` /
    /// `maxLength` carry a `StringLen`'s bounds, which the seam counts in UTF-16 code units (D282.5).
    let toJsonSchema (sg: Signature) : JVal =
        let dataHoles, actionHoles = sg.Holes |> List.partition _.Space.IsSome

        JObj(
            [ "type", JStr "object"
              "title", JStr sg.Name
              "x-effect", EffectCodec.toJson sg.Effect
              "properties",
              JObj(
                  dataHoles
                  |> List.choose (fun e -> e.Space |> Option.map (fun s -> e.Name, JObj (argumentForm s).Keywords))
              )
              "required", JArr(dataHoles |> List.filter _.Required |> List.map (fun h -> JStr h.Name))
              "additionalProperties", JBool false ]
            @ (match actionHoles with
               | [] -> []
               | _ -> [ "x-actions", JArr(actionHoles |> List.map actionEntryJson) ])
        )

    // ---- memoised application (Phase 49) ----
    // A pure, total artifact-function over typed value-spaces has a well-defined content-addressed key
    // `(function-identity, param-set) -> result-tree`. Memoise application against it so unchanged
    // subtrees are not re-derived (fast regeneration at scale), and so op-stream replay collapses into a
    // special case of re-application (replay = apply the recorded ops, served from the same cache —
    // exposed via `OpStream.replay` folding a memo-carrying state, which needs NO change to `OpStream`:
    // the replay seam is already generic over `(apply, encode, decode)`, and `OpStream` deliberately
    // takes no `Function` dependency). Additive over the frozen witness (GP1/GP7); the cache is
    // caller-supplied (GP2 — no global state).

    /// Canonicalise a bound argument for the cache key as TWO fields: a tag saying which case it
    /// is, then the payload — a leaf value verbatim; a slot subtree as its content PRE-IMAGE
    /// (`Tree.encodePreimage`, the unhashed string `Tree.encodeHash` digests), so two
    /// structurally-identical slot args key identically and two different ones do not, with no
    /// 32-bit digest between them. The encoder is the caller's canonical node-encoder (GP2 — the
    /// same one `Tree.encodeHash` takes), so the core needs no equality / codec seam.
    let private argFields (w: ArtifactWitness<'Node, 'Id>) (encode: 'Node -> string) (arg: Arg<'Node>) : string list =
        match arg with
        | ValueArg s -> [ "v"; s ]
        | SlotArg n -> [ "s"; Tree.encodePreimage w.Tree encode n ]

    /// The content-addressed application key (Phase 49; injective since Phase 290): the function's
    /// content PRE-IMAGE (`Tree.encodePreimage` — not the shape-only `Tree.contentHash`, so two
    /// functions that differ only in fixed literal content key distinctly — soundness) and the
    /// canonicalised, address-sorted param-set, each binding three fields (address, case tag,
    /// payload), the whole through `Hash.canonicalFields`. Hygiene: args are keyed by absolute
    /// address. Deterministic — identical `(function, param-set)` always yields the identical key
    /// (a hit), and any function- or param-change yields a different one (a miss).
    ///
    /// **The key is the pre-image, not a hash of it.** Until Phase 290 it was two 32-bit FNV-1a
    /// halves joined on a bare separator, and `applyMemo` served the cached tree on a key hit alone
    /// — so a value spelling `U+0001` (`{a = "X\u0001b=vY"}` keyed as `{a = "X"; b = "Y"}`), two
    /// argument sets colliding under FNV-1a, or two functions one `MoveNode` apart (the preorder
    /// alias `Tree.encodePreimage` closes) each served the WRONG tree. A `Map` keyed on the full
    /// pre-image compares it on every lookup, so a hit IS an equality of `(function, param-set)`
    /// under the caller's `encode`: no collision bound to record, and nothing to compare after the
    /// hit. The cost is the key's length — a function's whole encoding rather than eight hex
    /// characters — paid once per entry beside the result tree the entry already holds.
    let internal memoKey
        (w: ArtifactWitness<'Node, 'Id>)
        (encode: 'Node -> string)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        : string =
        let argCanon =
            args
            |> Map.toList
            |> List.sortBy fst
            |> List.collect (fun (a, arg) -> a :: argFields w encode arg)
            |> Hash.canonicalFields

        Hash.canonicalFields [ Tree.encodePreimage w.Tree encode node; argCanon ]

    /// The one memoised-application body (Phase 490), over the cache's three operations: serve a
    /// held key (counting the hit), store a computed result (counting the miss), count a bypass.
    /// `applyMemo` runs it over a `MemoCache`, `applyMemoBounded` over a `BoundedMemoCache`, so the
    /// gate, the key and what is computed cannot differ between them.
    let internal applyMemoVia
        (hit: string -> 'Cache -> ('Node * 'Cache) option)
        (store: string -> 'Node -> 'Cache -> 'Cache)
        (bypass: 'Cache -> 'Cache)
        (w: ArtifactWitness<'Node, 'Id>)
        (encode: 'Node -> string)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        (cache: 'Cache)
        : Result<'Node * 'Cache, ApplyError> =
        // Phase 307: the gate is the join over the function AND every tree argument — a slot
        // argument is part of the result, so an effect it carries is the result's effect, exactly as
        // it is once `applyMemoComposed` has composed it in.
        let gate =
            (observedEffect w node, args)
            ||> Map.fold (fun acc _ arg ->
                match arg with
                | SlotArg sub -> Effect.join acc (observedEffect w sub)
                | ValueArg _ -> acc)

        if not (Memo.isMemoisable gate) then
            apply w args node |> Result.map (fun r -> r, bypass cache)
        else
            let key = memoKey w encode args node

            match hit key cache with
            | Some served -> Ok served
            | None -> apply w args node |> Result.map (fun r -> r, store key r cache)

    /// Apply the artifact-function with a caller-supplied content-addressed memo (Phase 49 / 53). The
    /// memoisability gate keys on the **observed** effect (`observedEffect` — the widest effect actually
    /// present over the whole subtree, joined since Phase 307 with the observed effect of every
    /// `SlotArg`, which the result contains), NOT the declared root: a function whose root declares
    /// `Pure`/`Deterministic` while a descendant leaks `Clock`/`Random`/`ReadsHost` is treated as
    /// effecting and bypassed, so the cache can never serve a stale result for an actually-impure
    /// function even when the root under-declares (Phase 53 soundness gate — the same walk `auditEffect`
    /// uses). For a memoisable function (observed effect fully pure & deterministic), a key HIT returns
    /// the cached result tree without re-deriving it (the loop-speed-at-scale unlock) and a MISS computes
    /// via `apply` + stores; for a non-memoisable function the cache is BYPASSED — it computes directly
    /// via `apply`, never serving or storing (the soundness guard, Fork 3: a non-deterministic result
    /// must never be served stale, a host effect must never be silently skipped on a hit). Total —
    /// returns the same `ApplyError` set as `apply`; the cache is threaded by value (no global state,
    /// GP2). The result tree is byte-for-byte what `apply` would produce, so `applyMemo` is
    /// observationally equal to `apply` modulo the (caller-owned) cache.
    ///
    /// **Precondition (Phase 56):** `encode` must be *injective* over a node's own content — the key
    /// is built on `Tree.encodePreimage w.Tree encode node` (Phase 290: the full pre-image, so the
    /// key is injective in the function AND the arguments given that), and a lossy `encode` (two
    /// distinct nodes → one string) would let the cache serve the WRONG tree. Certify a domain's
    /// encoder with `Conformance.encoderInjectivityLaws` before trusting the memo; `memoLaws`
    /// carries the separator-in-value case that must miss.
    let applyMemo
        (w: ArtifactWitness<'Node, 'Id>)
        (encode: 'Node -> string)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        (cache: MemoCache<'Node>)
        : Result<'Node * MemoCache<'Node>, ApplyError> =
        applyMemoVia Memo.hit Memo.store Memo.bypass w encode args node cache

    /// The one memoised-composition body (Phase 490), over a memoised application `step`:
    /// `applyMemoComposed` runs it over `applyMemo`, `applyMemoComposedBounded` over
    /// `applyMemoBounded`.
    let internal applyMemoComposedVia
        (step: Map<string, Arg<'Node>> -> 'Node -> 'Cache -> Result<'Node * 'Cache, ApplyError>)
        (w: ArtifactWitness<'Node, 'Id>)
        (inners: MemoStep<'Node> list)
        (outerArgs: Map<string, Arg<'Node>>)
        (outer: 'Node)
        (cache: 'Cache)
        : Result<'Node * 'Cache, ApplyError> =
        let rec go (acc: 'Node) (c: 'Cache) =
            function
            | [] -> Ok(acc, c)
            | inner :: rest ->
                step inner.Args inner.Inner c
                |> Result.bind (fun (innerResult, c') ->
                    compose w inner.Slot innerResult acc
                    |> Result.bind (fun composed -> go composed c' rest))

        go outer cache inners
        |> Result.bind (fun (composedOuter, c') -> step outerArgs composedOuter c')

    /// Apply a COMPOSED function with subtree-level memo (Phase 49) — the "single-hole edit re-derives
    /// only the affected path" property. Each `MemoStep` (its `Slot`, `Inner` and `Args`) is applied through
    /// `applyMemo` (so an unchanged inner sub-function is served from the cache, not re-derived) and
    /// `compose`d into the outer; then the outer's own holes are bound, also through `applyMemo`. An edit
    /// to an outer hole leaves every inner's key unchanged — the inner subtrees come straight from the
    /// cache (hits) and only the outer re-derives; an edit to one inner misses only that inner's key (and
    /// the outer, whose composed content then changed). Single-witness `compose` only: there is no
    /// memoised `composeAcross`, though the memo itself is witness-agnostic — keyed on content hashes,
    /// not on which witness produced the node.
    let applyMemoComposed
        (w: ArtifactWitness<'Node, 'Id>)
        (encode: 'Node -> string)
        (inners: MemoStep<'Node> list)
        (outerArgs: Map<string, Arg<'Node>>)
        (outer: 'Node)
        (cache: MemoCache<'Node>)
        : Result<'Node * MemoCache<'Node>, ApplyError> =
        applyMemoComposedVia (applyMemo w encode) w inners outerArgs outer cache

    /// `applyMemo` over a BOUNDED memo (Phase 490): the same gate, the same key and the same answer
    /// — the one body both run — with the cache's retention left to `BoundedMemoCache`'s LRU bound. A
    /// hit uses its entry; a miss stores the result and, past the bound, evicts the
    /// least-recently-used entry; a bypass and a refusal use nothing. Eviction changes cost, never a
    /// result: an evicted application is computed again, a `Miss` where the unbounded memo would have
    /// served a `Hit` (`Conformance.memoLawsAt` certifies it). The same per-witness and
    /// injective-`encode` preconditions as `applyMemo` hold.
    let applyMemoBounded
        (w: ArtifactWitness<'Node, 'Id>)
        (encode: 'Node -> string)
        (args: Map<string, Arg<'Node>>)
        (node: 'Node)
        (cache: BoundedMemoCache<'Node>)
        : Result<'Node * BoundedMemoCache<'Node>, ApplyError> =
        applyMemoVia BoundedMemo.tryFind BoundedMemo.add BoundedMemo.noteBypass w encode args node cache

    /// `applyMemoComposed` over a BOUNDED memo (Phase 490): each inner and the outer are applied
    /// through `applyMemoBounded`, in the order `applyMemoComposed` applies them.
    let applyMemoComposedBounded
        (w: ArtifactWitness<'Node, 'Id>)
        (encode: 'Node -> string)
        (inners: MemoStep<'Node> list)
        (outerArgs: Map<string, Arg<'Node>>)
        (outer: 'Node)
        (cache: BoundedMemoCache<'Node>)
        : Result<'Node * BoundedMemoCache<'Node>, ApplyError> =
        applyMemoComposedVia (applyMemoBounded w encode) w inners outerArgs outer cache
