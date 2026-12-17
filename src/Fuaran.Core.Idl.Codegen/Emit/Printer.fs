namespace Fuaran.Core.Idl.Emit

open Fuaran.Core.Idl
open Fuaran.Core.Idl.Emit.Core

// ---------------------------------------------------------------------------
// Phase 524 (B §8 S10) — ONE TRAVERSAL, A PRINTER PER BACKEND. The F# and TypeScript codecs each
// carried their own walk for the same questions — which encoder or decoder a slot takes, how a
// member is read under its presence, how a union's cases and a transparent case are laid out —
// agreeing on the partition, the recursion, the order and the refusals, and differing only in the
// text each arm prints. The decisions are stated once here (the traversals); what each backend
// prints is a record of strings and string builders (the printers), one value per backend, kept
// beside that backend's emitter. A further backend costs a printer, not a walk.
// ---------------------------------------------------------------------------

/// How a backend reads or writes a HOSTED slot: verbatim through a named host expression, through
/// the slot's declared wire type (the result wrapped by the backend), or not at all.
[<RequireQualifiedAccess>]
type internal HostedSlot =
    /// The backend's own expression for the slot, verbatim.
    | Verbatim of string
    /// THROUGH the declared wire type (Phase 252), so the bytes are that type's; the wire type's
    /// own encoder or decoder is handed to `wrap`.
    | Through of wire: IdlType * wrap: (string -> string)
    /// The backend cannot handle it; the refusal names why.
    | Refused of CodegenError

/// What one backend prints for a slot's point-free ENCODER or DECODER — the function a container
/// or a generic argument is handed. One record type serves both directions: an encoder printer and
/// a decoder printer are two values of it.
type internal SlotPrinter =
    {
        /// The backend's name in an op-vocabulary refusal.
        Backend: string
        Str: string
        Int: string
        Bool: string
        Float: string
        /// An enum's codec, by the enum's name.
        Enum: string -> string
        /// A type variable's codec, by the variable's name.
        Var: string -> string
        /// A declared name's codec — a union or a record applied to no argument.
        Named: string -> string
        Node: string
        /// A generic declaration's codec — a union or (Phase 732) a record applied to arguments — by
        /// name, over its argument codecs, each beside the argument's type (Phase 635: the collecting
        /// printer prints a per-instantiation witness from it).
        Generic: string -> (IdlType * string) list -> string
        /// A list's codec over its element codec.
        List: string -> string
        /// A string-keyed map's codec over its value codec.
        Map: string -> string
        /// A closure slot's codec.
        Closure: string
        /// A `TFn` slot's codec, from its declared signature.
        Fn: ClosureSig -> string
        /// An opaque slot's codec.
        Opaque: string
        /// A verbatim-JSON slot's codec.
        Json: string
        Hosted: HostedCodec -> HostedSlot
        /// Phase 639 (DECISIONS.md D251) — the codec for a type of the wider data universe (`TInt64`,
        /// `TDecimal`, `TBytes`, `TTimeOfDay`, `TDuration`, `TTuple`, `TSet`, `TKeyedMap`), given the
        /// traversal that prints a component type's codec.
        Wider: IdlType -> (IdlType -> Result<string, CodegenError>) -> Result<string, CodegenError>
    }

/// What a backend prints for an encoder APPLIED to a value, beside its point-free forms.
type internal AppliedPrinter =
    {
        Slot: SlotPrinter
        /// An encoder applied to a value.
        Apply: string -> string -> string
        /// A list's element encoder applied over a list value.
        ListApplied: string -> string -> string
        /// A node value encoded.
        NodeApplied: string -> string
        /// A generic declaration's encoder, by name over its argument encoders, applied to a value.
        GenericApplied: string -> string list -> string -> string
        /// A closure slot's sentinel for a value.
        ClosureApplied: string -> string
        /// An opaque slot's sentinel for a value.
        OpaqueApplied: string -> string
    }

/// The one traversal over a slot's type, printed by a backend's [[SlotPrinter]].
module internal SlotTraversal =

    /// The point-free codec for a slot of type `t`.
    let rec slotFn (p: SlotPrinter) (t: IdlType) : Result<string, CodegenError> =
        match t with
        | TStr -> Ok p.Str
        | TInt -> Ok p.Int
        | TBool -> Ok p.Bool
        | TFloat -> Ok p.Float
        | TEnum n -> Ok(p.Enum n)
        | TVar v -> Ok(p.Var v)
        | TRecord(n, [])
        | TUnion(n, []) -> Ok(p.Named n)
        | TRecord(n, args)
        | TUnion(n, args) ->
            args
            |> List.map (fun a -> slotFn p a |> Result.map (fun s -> a, s))
            |> sequenceR
            |> Result.map (p.Generic n)
        | TNode -> Ok p.Node
        // Phase 195 — the op vocabulary is REFUSED AS DATA rather than thrown at. See
        // [[opVocabularySlot]] for why the arm exists and what it says.
        | TKind
        | TOp -> Error(opVocabularySlot p.Backend t)
        | TList inner -> slotFn p inner |> Result.map p.List
        | TClosure -> Ok p.Closure
        | TFn s -> Ok(p.Fn s)
        | TOpaque -> Ok p.Opaque
        // fuaran#676 — verbatim passthrough.
        | TJson -> Ok p.Json
        | THosted h ->
            match p.Hosted h with
            | HostedSlot.Verbatim s -> Ok s
            | HostedSlot.Through(wire, wrap) -> slotFn p wire |> Result.map wrap
            | HostedSlot.Refused e -> Error e
        | TMap vt -> slotFn p vt |> Result.map p.Map
        | TInt64
        | TDecimal
        | TBytes
        | TTimeOfDay
        | TDuration
        | TTuple _
        | TSet _
        | TKeyedMap _ -> p.Wider t (slotFn p)

    /// The encoder applied to the value `var` of type `t`.
    let encApplied (p: AppliedPrinter) (var: string) (t: IdlType) : Result<string, CodegenError> =
        match t with
        | TList inner -> slotFn p.Slot inner |> Result.map (fun e -> p.ListApplied e var)
        | TNode -> Ok(p.NodeApplied var)
        | TRecord(n, (_ :: _ as args))
        | TUnion(n, (_ :: _ as args)) ->
            args
            |> List.map (slotFn p.Slot)
            |> sequenceR
            |> Result.map (fun a -> p.GenericApplied n a var)
        | TClosure
        | TFn _ -> Ok(p.ClosureApplied var)
        | TOpaque -> Ok(p.OpaqueApplied var)
        | _ -> slotFn p.Slot t |> Result.map (fun e -> p.Apply e var)

    /// Whether a type has independent positions a COLLECTING decoder walks (an object, a list, a
    /// map, a type parameter's codec); every other type is a leaf, which reports at most one defect.
    let collectsOver (t: IdlType) : bool =
        match t with
        | TList _
        | TMap _
        | TRecord _
        | TUnion _
        | TNode
        | TVar _ -> true
        | _ -> false

    /// Phase 377 / 524 — the COLLECTING decoder printer, derived from the short-circuiting one
    /// (`dec`): a leaf is `dec`'s decoder lifted by `leaf`, so a leaf's collecting form cannot drift
    /// from its decoder; only the positions [[collectsOver]] names take the printer `positions`'
    /// own text. One traversal ([[slotFn]]) walks both.
    let collecting (dec: SlotPrinter) (leaf: string -> string) (positions: SlotPrinter) : SlotPrinter =
        { positions with
            Backend = dec.Backend
            Str = leaf dec.Str
            Int = leaf dec.Int
            Bool = leaf dec.Bool
            Float = leaf dec.Float
            Enum = fun n -> leaf (dec.Enum n)
            Closure = leaf dec.Closure
            Fn = fun s -> leaf (dec.Fn s)
            Opaque = leaf dec.Opaque
            Json = leaf dec.Json
            Wider = fun t _ -> slotFn dec t |> Result.map leaf
            Hosted =
                fun h ->
                    match slotFn dec (THosted h) with
                    | Ok d -> HostedSlot.Verbatim(leaf d)
                    | Error e -> HostedSlot.Refused e }

/// What a backend prints for reading one MEMBER back out under its presence.
type internal MemberDecPrinter =
    {
        /// The point-free decoders.
        Slot: SlotPrinter
        /// The key a member of `fields` is read under: its wire key as a literal, or (Phase 723) for a
        /// member declaring an alias or a presence condition the spelling its object carries, which is
        /// where a refusal inside it is located.
        Key: IdlField list -> IdlField -> string
        /// The object a member of `fields` is read from (Phase 539: a member declaring an alias or a
        /// presence condition is read from its view of the object).
        Object: IdlField list -> IdlField -> string
        /// A required member read with a decoder, from its key, its object and its decoder.
        Req: string -> string -> string -> string
        /// An optional member read with a decoder.
        Opt: string -> string -> string -> string
        /// An omit-at-default member read with a decoder, restored to a literal when absent.
        Def: string -> string -> string -> string -> string
        /// The value a SENTINEL slot (closure, `TFn`, opaque) decodes to.
        Placeholder: IdlType -> string
        /// A host-only sentinel slot, from its placeholder.
        HostOnlySentinel: string -> string
        /// A host-only member of any other type.
        HostOnly: IdlField -> Result<string, CodegenError>
        /// The declared default `d` at `t`, as the literal the decoder restores.
        DefaultLit: IdlType -> IdlValue -> Result<string, CodegenError>
        /// Phase 474 — a field holding an INLINE declaration ([[InlineSlot]]), read from the object
        /// `o` its members sit on, or `None` for any other field. Phase 732 — a `Result`: an inline
        /// record applied to arguments is read with one codec per argument, which can be refused.
        Inline: string -> IdlField -> Result<string, CodegenError> option
    }

/// The one traversal over a member's presence when it is READ, printed by a [[MemberDecPrinter]].
module internal MemberTraversal =

    /// Reading the member `f` back out, honouring the presence rule it was written under.
    ///
    /// A SENTINEL slot's value carries nothing, so what decodes is its placeholder; but the slot IS
    /// read (Phase 347), as the interpreter reads it: a required one absent is `MissingField`, a
    /// present one must be its sentinel, and an optional one's PRESENCE is real wire information.
    /// Phase 124 — an omit-at-default member's restore and the encoder's omit test are rendered from
    /// ONE literal, so they cannot disagree.
    let decMember (p: MemberDecPrinter) (fields: IdlField list) (f: IdlField) : Result<string, CodegenError> =
        let key = p.Key fields f
        let o = p.Object fields f

        match p.Inline o f with
        | Some e when f.Opt <> HostOnly -> e
        | _ ->

            match f.Type with
            | TClosure
            | TFn _
            | TOpaque ->
                let placeholder = p.Placeholder f.Type

                SlotTraversal.slotFn p.Slot f.Type
                |> Result.map (fun d ->
                    match f.Opt with
                    | Required -> p.Req key o d
                    | Optional -> p.Opt key o d
                    | OmitDefault _ -> p.Def key o d placeholder
                    // Never on the wire — nothing to read, so take the placeholder.
                    | HostOnly -> p.HostOnlySentinel placeholder)
            | _ ->
                match f.Opt with
                | Required -> SlotTraversal.slotFn p.Slot f.Type |> Result.map (p.Req key o)
                | Optional -> SlotTraversal.slotFn p.Slot f.Type |> Result.map (p.Opt key o)
                | HostOnly -> p.HostOnly f
                | OmitDefault d ->
                    p.DefaultLit f.Type d
                    |> Result.bind (fun lit ->
                        SlotTraversal.slotFn p.Slot f.Type
                        |> Result.map (fun dfn -> p.Def key o dfn lit))

    /// Every member of an object read, in declaration order, each paired with its field.
    let decMembers (p: MemberDecPrinter) (fields: IdlField list) : Result<(IdlField * string) list, CodegenError> =
        fields
        |> List.map (fun f -> decMember p fields f |> Result.map (fun e -> f, e))
        |> sequenceR

    /// Reading the member `f` COLLECTING (Phase 377): a leaf member, and a host-only one, which
    /// reads nothing, is the short-circuiting reader's expression (`dec`) lifted by `lift`, so its
    /// presence rules are that reader's by construction; a member with positions beneath it is
    /// read by `col`, whose slot printer is the collecting one.
    let colMember
        (dec: MemberDecPrinter)
        (col: MemberDecPrinter)
        (lift: string -> string)
        (fields: IdlField list)
        (f: IdlField)
        : Result<string, CodegenError> =
        match f.Opt with
        | HostOnly -> decMember dec fields f |> Result.map lift
        | _ when not (SlotTraversal.collectsOver f.Type) -> decMember dec fields f |> Result.map lift
        | _ -> decMember col fields f

    /// Every member of an object read collecting, in declaration order.
    let colMembers
        (dec: MemberDecPrinter)
        (col: MemberDecPrinter)
        (lift: string -> string)
        (fields: IdlField list)
        : Result<(IdlField * string) list, CodegenError> =
        fields
        |> List.map (fun f -> colMember dec col lift fields f |> Result.map (fun e -> f, e))
        |> sequenceR

/// What a backend prints for a union DECODER, around the members [[MemberTraversal]] reads.
type internal UnionDecPrinter =
    {
        /// The members of a case, read in declaration order.
        Read: IdlField list -> Result<(IdlField * string) list, CodegenError>
        /// The point-free decoders the bare transparent case is read with.
        Slot: SlotPrinter
        /// One tagged case's arm, from its members as read.
        Arm: IdlUnion -> IdlUnionCase -> (IdlField * string) list -> string
        /// The fallthrough reading the declared transparent case BARE, from its one field's decoder.
        Bare: IdlUnion -> IdlUnionCase -> IdlField -> string -> string
        /// The fallthrough of a union with no transparent case.
        NoBare: IdlUnion -> string
        /// The whole decoder, from its arms and its fallthrough.
        Union: IdlUnion -> string list -> string -> string
    }

/// The one traversal over a union's cases when it is DECODED.
module internal UnionTraversal =

    /// The fallthrough a union's decoder takes for a value that is not a tagged object: the
    /// declared transparent case read BARE, through `bare` (its field's decoder), or none. A
    /// declared transparent tag that names no case, or a case without exactly one field, is
    /// refused: the bare form is the field, so without one the declaration cannot be read.
    let fallthrough
        (decl: Decl)
        (u: IdlUnion)
        (bare: IdlUnionCase -> IdlField -> Result<string, CodegenError>)
        (none: string)
        : Result<string, CodegenError> =
        match Decl.transparentTag decl u with
        | None -> Ok none
        | Some ttag ->
            match u.Cases |> List.tryFind (fun c -> c.Tag = ttag) with
            | None -> Error(transparentArity u.Name ttag)
            | Some c ->
                match Decl.caseLayout decl u c with
                | CaseLayout.Bare(Ok f) -> bare c f
                | CaseLayout.Bare(Error e) -> Error e
                | CaseLayout.Tagged -> Ok none

    /// A union's decoder — short-circuiting or collecting, by the reader the printer carries: each
    /// case's members read in declaration order, then the transparent fallthrough.
    let decoder (p: UnionDecPrinter) (decl: Decl) (u: IdlUnion) : Result<string, CodegenError> =
        u.Cases
        |> List.map (fun c -> p.Read c.Fields |> Result.map (p.Arm u c))
        |> sequenceR
        |> Result.bind (fun arms ->
            fallthrough
                decl
                u
                (fun c f -> SlotTraversal.slotFn p.Slot f.Type |> Result.map (p.Bare u c f))
                (p.NoBare u)
            |> Result.map (p.Union u arms))

/// One member's piece of an encoded object: ALWAYS on the wire (its key and its encoder applied),
/// or a backend expression that decides at run time whether it is.
[<RequireQualifiedAccess>]
type internal MemberPiece =
    | Always of key: string * enc: string
    | Conditional of string

/// What a backend prints for writing one MEMBER under its presence.
type internal MemberEncPrinter =
    {
        /// The encoders, point-free and applied.
        Applied: AppliedPrinter
        /// The member's wire key as a literal.
        Key: string -> string
        /// A member read off a bound object variable.
        Access: string -> IdlField -> string
        /// An always-present member in a piece list, from its key and its encoder applied.
        Present: string -> string -> string
        /// The variable an optional member's PRESENT value is bound to, from the member's source.
        OptionalVar: string -> string
        /// An optional member, from its source, its key and its encoder applied to [[OptionalVar]].
        Optional: string -> string -> string -> string
        /// A member that is never on the wire.
        Absent: string
        /// The omission at the declared default `d` of the member read from `src` at type `t`: a
        /// wrapper around the member's present piece.
        OmitAt: string -> IdlType -> IdlValue -> Result<string -> string, CodegenError>
        /// Phase 539 — a member's presence condition over its siblings in `fields` (each read from
        /// the expression the name maps to): a wrapper around the member's piece that omits it
        /// whenever the condition fails. Phase 660 — the guarded member is passed too, for the
        /// condition that reads the member itself ([[WhenNonEmpty]]).
        When:
            IdlField list
                -> (string -> string)
                -> IdlField
                -> PresenceCondition
                -> Result<string -> string, CodegenError>
        /// Phase 474 — a field holding an INLINE declaration ([[InlineSlot]]), its value read from
        /// `src`: the piece that lays its members onto the object, or `None` for any other field.
        /// Phase 732 — a `Result`, as the reader's is.
        Inline: string -> IdlField -> Result<string, CodegenError> option
    }

/// The one traversal over a member's presence when it is WRITTEN, printed by a [[MemberEncPrinter]]
/// (Phase 511's presence rule: Required → always; Optional → omitted when absent; HostOnly → never
/// on the wire, in any state (fuaran#691); OmitDefault → omitted at its default).
module internal MemberEncTraversal =

    /// A piece as it reads in a list where some members may be absent.
    let print (p: MemberEncPrinter) (piece: MemberPiece) : string =
        match piece with
        | MemberPiece.Always(key, e) -> p.Present key e
        | MemberPiece.Conditional s -> s

    /// The member `f` of `fields`, each member's value read from `at` (its binding or its access).
    /// A member declaring a presence condition (Phase 539) is omitted whenever the condition fails.
    let encMember
        (p: MemberEncPrinter)
        (fields: IdlField list)
        (at: IdlField -> string)
        (f: IdlField)
        : Result<MemberPiece, CodegenError> =
        let key = p.Key f.Name
        let src = at f

        let sibling (name: string) =
            match fields |> List.tryFind (fun g -> g.Name = name) with
            | Some g -> at g
            | None -> name

        let piece =
            match f.Opt, p.Inline src f with
            | HostOnly, _ -> Ok(MemberPiece.Conditional p.Absent)
            | _, Some laid -> laid |> Result.map MemberPiece.Conditional
            | _ ->

                match f.Opt with
                | HostOnly -> Ok(MemberPiece.Conditional p.Absent)
                | Required ->
                    SlotTraversal.encApplied p.Applied src f.Type
                    |> Result.map (fun e -> MemberPiece.Always(key, e))
                | Optional ->
                    SlotTraversal.encApplied p.Applied (p.OptionalVar src) f.Type
                    |> Result.map (fun e -> MemberPiece.Conditional(p.Optional src key e))
                | OmitDefault d ->
                    SlotTraversal.encApplied p.Applied src f.Type
                    |> Result.bind (fun e ->
                        p.OmitAt src f.Type d
                        |> Result.map (fun omit -> MemberPiece.Conditional(omit (p.Present key e))))

        piece
        |> Result.bind (fun piece ->
            match f.Presence with
            | None -> Ok piece
            | Some c ->
                p.When fields sibling f c
                |> Result.map (fun guard -> MemberPiece.Conditional(guard (print p piece))))

    /// Every member of an object read off the bound variable `recv`, in declaration order.
    let encMembers
        (p: MemberEncPrinter)
        (recv: string)
        (fields: IdlField list)
        : Result<MemberPiece list, CodegenError> =
        fields |> List.map (encMember p fields (p.Access recv)) |> sequenceR

/// What a backend prints for a union ENCODER, around the members [[MemberEncTraversal]] writes.
type internal UnionEncPrinter =
    {
        Member: MemberEncPrinter
        /// The binding a case's member is read from.
        CaseVar: IdlField -> string
        /// The declared transparent case's arm, from its one field's encoder applied.
        Bare: IdlUnion -> IdlUnionCase -> string -> string
        /// A tagged case's arm, from its members' pieces.
        Tagged: IdlUnion -> IdlUnionCase -> MemberPiece list -> string
        /// The whole encoder, from its arms.
        Union: IdlUnion -> string list -> string
    }

/// The one traversal over a union's cases when it is ENCODED.
module internal UnionEncTraversal =

    /// A union's encoder: the declared transparent case BARE (its single field's value, no
    /// discriminator), every other case tagged with its members under their presence.
    let encoder (p: UnionEncPrinter) (decl: Decl) (u: IdlUnion) : Result<string, CodegenError> =
        u.Cases
        |> List.map (fun c ->
            match Decl.caseLayout decl u c with
            | CaseLayout.Bare(Ok f) ->
                SlotTraversal.encApplied p.Member.Applied (p.CaseVar f) f.Type
                |> Result.map (p.Bare u c)
            | CaseLayout.Bare(Error e) -> Error e
            | CaseLayout.Tagged ->
                c.Fields
                |> List.map (MemberEncTraversal.encMember p.Member c.Fields p.CaseVar)
                |> sequenceR
                |> Result.map (p.Tagged u c))
        |> sequenceR
        |> Result.map (p.Union u)

/// What a backend prints for the COLLECTING decoder group (Phase 377's `SpecDecoders`).
type internal CollectingPrinter =
    {
        /// The short-circuiting member reader, whose expressions a leaf member lifts.
        Dec: MemberDecPrinter
        /// The collecting member reader.
        Col: MemberDecPrinter
        /// A short-circuiting reader's expression lifted to a collecting one.
        Lift: string -> string
        /// The collecting decoder of a union, from a reader of its members.
        Union:
            (IdlField list -> Result<(IdlField * string) list, CodegenError>)
                -> IdlUnion
                -> Result<string, CodegenError>
        /// The node's kind dispatch.
        NodeKind: string
        /// The node, from its envelope members as read.
        Node: (IdlField * string) list -> string
        /// A record, from its members as read.
        Record: IdlRecord -> (IdlField * string) list -> string
        /// Whether a kind's spec is read member by member here (a projected kind is not).
        ReadsSpec: IdlKind -> bool
        /// A kind's spec, from its members as read, or `None` where [[ReadsSpec]] says it is not.
        Spec: IdlKind -> (IdlField * string) list option -> string
    }

/// The one traversal over the collecting decoder group: the node's kind, the node, the unions, the
/// records and the kind specs, in that order, every member read by [[MemberTraversal.colMember]].
module internal CollectingTraversal =

    let group (p: CollectingPrinter) (decl: Decl) : Result<string, CodegenError> =
        let read = MemberTraversal.colMembers p.Dec p.Col p.Lift

        (Ok p.NodeKind
         :: (read decl.Envelope.Members |> Result.map p.Node)
         :: (decl.Unions |> List.map (p.Union read))
         @ (decl.Records |> List.map (fun r -> read r.Fields |> Result.map (p.Record r)))
         @ (decl.Kinds
            |> List.map (fun k ->
                if p.ReadsSpec k then
                    read k.Fields |> Result.map (Some >> p.Spec k)
                else
                    Ok(p.Spec k None))))
        |> concatR "\n\n"

/// What a backend prints for an ADMITTED declared literal ([[Decl.literal]]) — a value in source,
/// or a test that a value read from `src` is that literal. Every field takes `src`, the expression
/// the literal is compared against; a printer that writes a value ignores it.
type internal LiteralPrinter =
    {
        Str: string -> string -> string
        Int: string -> int -> string
        Float: string -> float -> string
        Bool: string -> bool -> string
        /// An enum literal, from the enum's name, the host case and the wire spelling.
        Enum: string -> string -> string -> string -> string
        EmptyList: string -> string
        /// The empty map (Phase 539).
        EmptyMap: string -> string
        /// A JSON value at a `TJson` slot (Phase 539).
        Json: string -> Fuaran.Core.JVal -> string
        /// A record literal from its declared members, printed in declaration order.
        Record: string -> IdlRecord -> (IdlField * string) list -> string
        /// A union case literal from its declared members, printed in declaration order.
        Union: string -> IdlUnion -> IdlUnionCase -> (IdlField * string) list -> string
        /// Phase 656 — a 64-bit integer.
        Int64: string -> int64 -> string
        /// Phase 656 — bytes, from their canonical base64 text and the bytes it spells.
        Bytes: string -> string -> byte[] -> string
        /// Phase 656 — a tuple from its items, each printed at its component.
        Tuple: string -> string list -> string
        /// Phase 656 — the empty set.
        EmptySet: string -> string
        /// Phase 656 — the empty keyed map.
        EmptyKeyedMap: string -> string
        /// An optional member carrying a value, from the value printed.
        Some: string -> string -> string
        /// An optional member carrying none, from the member.
        Absent: string -> IdlField -> string
        /// Where a member's value is read from, under the object read from `src`.
        Path: string -> IdlField -> string
        /// Phase 656 — where a tuple's item is read from, by its position, under the tuple read from
        /// `src`.
        Item: string -> int -> string
    }

/// What a printer answers for a pair it reads (Phase 903): its text, or the values it needs printed
/// first (each at its type, or the refusal standing in its place) and how its text is made from
/// theirs. [[ValueTraversal]] prints what is needed without recursion, every need in order, and answers
/// the first refusal among them; so a printer never calls back into the walk, and a value of any
/// depth is printed without exhausting the stack.
///
/// `'N` is what a need is: a value at its type for [[ValueTraversal]], and for [[LiteralTraversal]]
/// also where it is read from and whether it is nested.
type internal Pending<'N, 'T> =
    | Now of Result<'T, CodegenError>
    | After of needs: Result<'N, CodegenError> list * make: (string list -> Result<'T, CodegenError>)

/// A value printer's answer: its needs are values at their types.
type internal Printed<'T> = Pending<IdlType * IdlValue, 'T>

/// The combinators over [[Pending]].
module internal Printed =

    /// What `p` needs printed: nothing for an answer, the refusal itself for a refused one.
    let private needsOf (p: Pending<'N, 'T>) : Result<'N, CodegenError> list =
        match p with
        | Now(Ok _) -> []
        | Now(Error e) -> [ Error e ]
        | After(needs, _) -> needs

    let private finish (p: Pending<'N, 'T>) (texts: string list) : Result<'T, CodegenError> =
        match p with
        | Now r -> r
        | After(_, make) -> make texts

    /// The text made from the one value printed at `t`.
    let one (t: IdlType) (v: IdlValue) (make: string -> 'T) : Printed<'T> =
        After([ Ok(t, v) ], (fun texts -> Ok(make (List.exactlyOne texts))))

    /// The text made from each value printed at its type, in order.
    let each (typed: (IdlType * IdlValue) list) (make: string list -> 'T) : Printed<'T> =
        After(typed |> List.map Ok, (fun texts -> Ok(make texts)))

    let map (f: 'T -> 'U) (p: Pending<'N, 'T>) : Pending<'N, 'U> =
        match p with
        | Now r -> Now(Result.map f r)
        | After(needs, make) -> After(needs, make >> Result.map f)

    /// Every answer, in order: what each needs, in order, and each made from its own.
    let all (ps: Pending<'N, 'T> list) : Pending<'N, 'T list> =
        After(
            List.collect needsOf ps,
            fun texts ->
                ((texts, []), ps)
                ||> List.fold (fun (rest, made) p ->
                    let mine, others = List.splitAt (List.length (needsOf p)) rest
                    others, finish p mine :: made)
                |> snd
                |> List.rev
                |> sequenceR
        )

    /// Both answers, the first's needs before the second's.
    let both (a: Pending<'N, 'A>) (b: Pending<'N, 'B>) : Pending<'N, 'A * 'B> =
        After(
            needsOf a @ needsOf b,
            fun texts ->
                let mine, others = List.splitAt (List.length (needsOf a)) texts

                match finish a mine, finish b others with
                | Error e, _
                | _, Error e -> Error e
                | Ok x, Ok y -> Ok(x, y)
        )

/// The walk both traversals print with (Phase 903): what a level needs is printed from a stack in
/// the heap, so a value or a literal of any depth is printed without exhausting the stack.
module internal PrintWalk =

    /// A text as it is composed (Phase 903): a printer's text in which each of `Parts` stands as a mark,
    /// U+0000, its index, U+0000, or a text to write as it is (`Parts` empty and `Whole`). A value's
    /// text is copied once, when it is written out, never again at each level that holds it, so a deep
    /// value costs text in proportion to its own. No printer writes U+0000 of its own: a name it prints
    /// is an identifier and a literal escapes it; a text a printer made that holds one not as a mark is
    /// made again from its parts' whole texts.
    type private Composed =
        { Text: string
          Parts: Composed[]
          Whole: bool }

    let private mark (i: int) : string = "\u0000" + string i + "\u0000"

    /// Whether every U+0000 in `text` opens a mark naming one of `count` parts.
    let private marked (text: string) (count: int) : bool =
        let mutable at = text.IndexOf '\u0000'
        let mutable ok = true

        while ok && at >= 0 do
            let close = text.IndexOf('\u0000', at + 1)

            let digits =
                if close > at + 1 then
                    text.Substring(at + 1, close - at - 1)
                else
                    ""

            ok <-
                digits <> ""
                && digits.Length <= 9
                && String.forall System.Char.IsDigit digits
                && int digits < count

            at <- if ok then text.IndexOf('\u0000', close + 1) else -1

        ok

    /// The text `c` stands for, written out once, without recursion.
    let private written (c: Composed) : string =
        let sb = System.Text.StringBuilder()
        // Each text being written and the position reached in it.
        let pending = System.Collections.Generic.Stack<Composed * int>()
        pending.Push((c, 0))

        while pending.Count > 0 do
            let c, from = pending.Pop()

            if c.Whole then
                sb.Append(c.Text) |> ignore
            else
                let at = c.Text.IndexOf('\u0000', from)

                if at < 0 then
                    sb.Append(c.Text, from, c.Text.Length - from) |> ignore
                else
                    let close = c.Text.IndexOf('\u0000', at + 1)
                    sb.Append(c.Text, from, at - from) |> ignore
                    pending.Push((c, close + 1))
                    pending.Push((c.Parts[int (c.Text.Substring(at + 1, close - at - 1))], 0))

        string sb

    /// The most text a value's parts are copied into it whole: past it, they are composed.
    let private wholeUpTo = 1024

    /// A value's text made by `make` from its parts': from their whole texts while they are short,
    /// otherwise composed over marks, or made from their whole texts where the made text holds a
    /// U+0000 that is not a mark.
    let private compose (make: string list -> Result<string, CodegenError>) (parts: Composed list) =
        let whole (texts: string list) =
            make texts
            |> Result.map (fun text ->
                { Text = text
                  Parts = [||]
                  Whole = true })

        if parts |> List.forall _.Whole && (parts |> List.sumBy _.Text.Length) <= wholeUpTo then
            whole (parts |> List.map _.Text)
        else
            let parts = Array.ofList parts

            make (List.init parts.Length mark)
            |> Result.bind (fun text ->
                if marked text parts.Length then
                    Ok
                        { Text = text
                          Parts = parts
                          Whole = false }
                else
                    whole (parts |> Array.map written |> List.ofArray))

    /// A value still being printed: what it still needs, what it had printed (latest first), and how
    /// its text is made.
    type private Open<'N> =
        { mutable Needs: Result<'N, CodegenError> list
          mutable Printed: Result<Composed, CodegenError> list
          Make: string list -> Result<string, CodegenError> }

    /// The walk from `first`, with its open values on a stack in the heap (Phase 903): `level` answers
    /// each need, each need is printed in order, every one of them whatever the ones before it
    /// answered, and a value is made once all its needs are printed; the first refusal among them is
    /// its answer.
    let run (level: 'N -> Pending<'N, string>) (first: 'N) : Result<string, CodegenError> =
        let opened = System.Collections.Generic.Stack<Open<'N>>()
        let mutable answered: Result<Composed, CodegenError> option = None
        let mutable finished: Result<Composed, CodegenError> option = None

        let start (need: 'N) =
            match level need with
            | Now r ->
                answered <-
                    Some(
                        r
                        |> Result.map (fun text ->
                            { Text = text
                              Parts = [||]
                              Whole = true })
                    )
            | After(needs, make) ->
                opened.Push
                    { Needs = needs
                      Printed = []
                      Make = make }

        start first

        while finished.IsNone do
            match answered with
            | Some r when opened.Count = 0 -> finished <- Some r
            | Some r ->
                let top = opened.Peek()
                top.Printed <- r :: top.Printed
                answered <- None
            | None ->
                let top = opened.Peek()

                match top.Needs with
                | need :: rest ->
                    top.Needs <- rest

                    match need with
                    | Error e -> answered <- Some(Error e)
                    | Ok need -> start need
                | [] ->
                    opened.Pop() |> ignore

                    answered <- Some(top.Printed |> List.rev |> sequenceR |> Result.bind (compose top.Make))

        finished.Value |> Result.map written

/// Phase 524 (511.t4) — the one traversal over a declared literal: [[Decl.literal]] decides what is
/// admitted (the admissibility every backend shares, Phase 525), [[Decl.memberValue]] at the
/// LITERAL site decides each member's value (a host-only member is refused rather than filled
/// with its placeholder, a required one with no value is refused), and a backend's
/// [[LiteralPrinter]] only prints. The F# literal, the TypeScript omit test and the F* constructor
/// are its printers, so no backend can admit a default another refuses.
///
/// Phase 539 — the empty map and a JSON value are admitted where the member's OWN type is the map
/// or the JSON slot, and refused as a member of a record or union-case literal: neither has a
/// PATTERN spelling, and the union encoder's omit test matches a default as a pattern. Refused
/// here, once, so the F# literal and the TypeScript test agree on it by construction.
///
/// Phase 656 — the empty set and the empty keyed map are admitted on the same terms, for the same
/// reason. A tuple's items are printed as a literal's members are (nested), so a tuple holding a
/// collection or a JSON value is refused at any depth: a tuple literal stands in pattern position
/// in the F# omit test, as a union literal does. A decimal, a time of day and a duration are bound
/// to their canonical text in every host that prints a literal (D251.4, D251.6), so they print as a
/// string does.
///
/// Phase 903 — a literal is printed by [[PrintWalk]], without recursion.
module internal LiteralTraversal =

    /// What a literal needs printed: where it is read from, whether it is nested, and the value at
    /// its type.
    type private Need = bool * string * IdlType * IdlValue

    let rec private level (p: LiteralPrinter) (idl: Idl) ((nested, src, t, v): Need) : Pending<Need, string> =
        match Decl.literal idl t v with
        | Error e -> Now(Error e)
        | Ok l ->
            match l with
            | Literal.EmptyMap
            | Literal.EmptySet
            | Literal.EmptyKeyedMap
            | Literal.Json _ when nested -> Now(Error(CodegenError.UnsupportedDefault(t, v)))
            | Literal.EmptySet -> Now(Ok(p.EmptySet src))
            | Literal.EmptyKeyedMap -> Now(Ok(p.EmptyKeyedMap src))
            | Literal.Int64 i -> Now(Ok(p.Int64 src i))
            | Literal.Text(_, s) -> Now(Ok(p.Str src s))
            | Literal.Bytes(text, bytes) -> Now(Ok(p.Bytes src text bytes))
            | Literal.Tuple(components, items) ->
                After(
                    List.mapi2 (fun i c x -> Ok(true, p.Item src i, c, x)) components items,
                    fun texts -> Ok(p.Tuple src texts)
                )
            | Literal.EmptyMap -> Now(Ok(p.EmptyMap src))
            | Literal.Json j -> Now(Ok(p.Json src j))
            | Literal.Str s -> Now(Ok(p.Str src s))
            | Literal.Int i -> Now(Ok(p.Int src i))
            | Literal.Bool b -> Now(Ok(p.Bool src b))
            // A whole-valued float authored as an integer reads as a float here — the canonical
            // artifact writes one that way (the same asymmetry `dFloat` carries on decode).
            | Literal.Float f -> Now(Ok(p.Float src f))
            | Literal.Enum(n, case) ->
                let wire =
                    match v with
                    | VEnum spelling -> spelling
                    | _ -> case

                Now(Ok(p.Enum src n case wire))
            | Literal.EmptyList -> Now(Ok(p.EmptyList src))
            | Literal.Record(r, args, authored) ->
                let subst = TypeParams.bindRecord r args |> Option.defaultValue Map.empty
                members p src subst r.Fields authored |> Printed.map (p.Record src r)
            | Literal.Union(u, args, c, authored) ->
                // The DECLARED fields decide the arity, never the authored ones: `Slot.Fixed` is a
                // one-argument constructor whatever an `IdlValue` happens to carry (Phase 124).
                let subst = TypeParams.bind u args |> Option.defaultValue Map.empty
                members p src subst c.Fields authored |> Printed.map (p.Union src u c)

    and private members
        (p: LiteralPrinter)
        (src: string)
        (subst: Map<string, IdlType>)
        (fields: IdlField list)
        (authored: (string * IdlValue) list)
        : Pending<Need, (IdlField * string) list> =
        fields
        |> List.map (fun f ->
            let ft = TypeParams.substitute subst f.Type
            let at = p.Path src f

            let refuse v =
                Now(Error(CodegenError.UnsupportedDefault(ft, v)))

            let printed (wrap: string -> string) (v: IdlValue) =
                After([ Ok(true, at, ft, v) ], (fun texts -> Ok(f, wrap (List.exactlyOne texts))))

            authored
            |> List.tryFind (fun (n, _) -> n = f.Name)
            |> Option.map snd
            |> Decl.memberValue ValueSite.Literal f.Opt
            |> function
                | MemberValue.Carries v
                | MemberValue.IdentityDefault v -> printed id v
                | MemberValue.Optional v -> printed (p.Some at) v
                | MemberValue.Absent -> Now(Ok(f, p.Absent at f))
                | MemberValue.Refused v -> refuse v
                // Neither is answered at the literal site; a member with no value is refused.
                | MemberValue.Placeholder
                | MemberValue.Parameter -> refuse VAbsent)
        |> Printed.all

    /// A declared literal at its member's own type.
    let print (p: LiteralPrinter) (idl: Idl) (src: string) (t: IdlType) (v: IdlValue) : Result<string, CodegenError> =
        PrintWalk.run (level p idl) (false, src, t, v)

/// What a backend prints for an AUTHORED value in source (the scaffold leg, Phase 252 and fuaran#317): a value
/// of the generated types, built under every presence rule its declaration states.
type internal ValuePrinter =
    {
        /// A value that does not fit its declaration, named by `what`.
        Mismatch: string -> CodegenError
        /// The backend's arm for a leaf pair (a scalar, a map, JSON, a hosted or sentinel slot), or
        /// `None` when it has none for the pair; a nested value it reads is one it needs ([[Printed]]).
        Leaf: IdlType -> IdlValue -> Printed<string> option
        /// An admitted enum value, from its declaration and its wire spelling.
        Enum: IdlType -> IdlValue -> Result<string, CodegenError>
        List: string list -> string
        /// A member's value under the one presence rule at the SCAFFOLD site, or `None` where the
        /// backend writes nothing for it; a value it writes is one it needs at the member's type.
        Member: IdlField -> MemberValue -> Printed<string option>
        Record: IdlRecord -> (IdlField * string) list -> string
        Union: IdlUnion -> IdlUnionCase -> (IdlField * string) list -> string
        /// A node, from its id, its kind, the kind's members and the envelope's members.
        Node: string -> IdlKind -> (IdlField * string) list -> (IdlField * string) list -> string
        /// What remains, refused by the backend's own construct.
        Unmatched: IdlType -> IdlValue -> CodegenError
    }

/// The one traversal over an authored value against its declaration: the lookups and their
/// refusals, the union case and its arity, the members under [[Decl.memberValue]] at the SCAFFOLD
/// site (a host-only member has no wire projection, so a wire value at its name is not its value),
/// a node and its envelope; a backend's [[ValuePrinter]] prints.
module internal ValueTraversal =

    /// One level of the walk: the pair's text, or what it needs printed first.
    let private level (p: ValuePrinter) (idl: Idl) (t: IdlType) (v: IdlValue) : Printed<string> =
        let mismatch what = Now(Error(p.Mismatch what))

        // The members of an object under their declared presence, in declaration order, each with the
        // value the backend writes for it (a member it writes nothing for is left out).
        let members (where: string) (subst: Map<string, IdlType>) declared authored =
            declared
            |> List.map (fun (f: IdlField) ->
                let f =
                    { f with
                        Type = TypeParams.substitute subst f.Type }

                let offered = authored |> List.tryFind (fun (n, _) -> n = f.Name) |> Option.map snd

                match Decl.memberValue ValueSite.Scaffold f.Opt offered with
                | MemberValue.Refused _
                | MemberValue.Parameter ->
                    Now(Error(p.Mismatch(sprintf "%s without its required field '%s'" where f.Name)))
                | mv -> p.Member f mv |> Printed.map (Option.map (fun e -> f, e)))
            |> Printed.all
            |> Printed.map (List.choose id)

        let node (id: string) envelope (kindTag: string) fields =
            match CodegenLookup.tryKind idl kindTag with
            | None -> Now(Error(p.Mismatch(sprintf "a node of the undeclared kind '%s'" kindTag)))
            | Some k ->
                Printed.both
                    (members ("kind '" + kindTag + "'") Map.empty k.Fields fields)
                    (members "node envelope" Map.empty idl.NodeFields envelope)
                |> Printed.map (fun (kindMembers, envMembers) -> p.Node id k kindMembers envMembers)

        match p.Leaf t v with
        | Some printed -> printed
        | None ->
            match t, v with
            | TEnum name, VEnum wire ->
                match CodegenLookup.tryEnum idl name with
                | None -> mismatch (sprintf "a value of the undeclared enum '%s'" name)
                | Some e when (e.CaseOf wire).IsNone ->
                    mismatch (sprintf "the wire string %A, which enum '%s' does not admit" wire name)
                | Some _ -> Now(p.Enum t v)
            | TList inner, VList xs -> Printed.each (xs |> List.map (fun x -> inner, x)) p.List
            | TUnion(name, args), VUnion(tag, fields) ->
                match CodegenLookup.tryUnion idl name with
                | None -> mismatch (sprintf "a value of the undeclared union '%s'" name)
                | Some u when List.length u.Params <> List.length args ->
                    mismatch (sprintf "union '%s' applied to %d type arguments" name (List.length args))
                | Some u ->
                    match u.CaseByWireTag tag with
                    | None -> mismatch (sprintf "the case '%s', which union '%s' does not declare" tag name)
                    // Phase 550 — a case-level host codec's case holds a HOST payload, which no
                    // backend can spell from the case's wire members.
                    | Some c when c.Hosted.IsSome -> Now(Error(p.Unmatched t v))
                    | Some c ->
                        let subst = TypeParams.bind u args |> Option.defaultValue Map.empty

                        members (sprintf "union case '%s.%s'" name tag) subst c.Fields fields
                        |> Printed.map (p.Union u c)
            | TRecord(name, args), VRecord fields ->
                match CodegenLookup.tryRecord idl name with
                | None -> mismatch (sprintf "a value of the undeclared record '%s'" name)
                | Some r ->
                    match TypeParams.bindRecord r args with
                    | None -> mismatch (sprintf "record '%s' applied to %d type arguments" name (List.length args))
                    | Some subst ->
                        members ("record '" + name + "'") subst r.Fields fields
                        |> Printed.map (p.Record r)
            // fuaran#698 — the enveloped form. The envelope's members and the kind's go through the
            // SAME presence rule, so the two halves of a node cannot drift.
            | TNode, VNode(id, kindTag, fields) -> node id [] kindTag fields
            | TNode, VNodeEnv(id, envelope, kindTag, fields) -> node id envelope kindTag fields
            | _, VAbsent -> mismatch "an absent value (VAbsent) in a value position"
            | _ -> Now(Error(p.Unmatched t v))

    /// The walk, after the value is read as the encoder reads it, without recursion (Phase 750,
    /// `Nesting.literalPastLimit`): a value read through a declaration growing its own argument is
    /// read at a deeper type at each level, so one read past the nesting bound, or handed at a type
    /// past it, is refused in the bound's words before the walk builds anything deeper. Not inlined: it
    /// reaches `Fuaran.Core.Idl`'s internals (D129).
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let value (p: ValuePrinter) (idl: Idl) (t: IdlType) (v: IdlValue) : Result<string, CodegenError> =
        match Nesting.literalPastLimit idl (fun _ -> 1) t v with
        | Some _ ->
            Error(
                CodegenError.UnsupportedConstruct(
                    TypeDepth.literalRefusal "an authored value" "a part of it" None,
                    "a type expression nests at most 64 levels, and a literal is held to the bound where it is read (D316.1)",
                    "author a shallower value, or a declaration that does not grow its own argument"
                )
            )
        | None -> PrintWalk.run (fun (t, v) -> level p idl t v) (t, v)
