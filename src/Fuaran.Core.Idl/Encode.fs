namespace Fuaran.Core.Idl

open Fuaran.Core

/// The schema-driven encoder: an authored `IdlValue`, validated against the IDL,
/// becomes a canonical `JVal`; `Canonical.write Rendering.CrossHost` then gives the wire bytes.
module Encode =

    /// [[Canonical.typed]] under the DECLARED discriminator key (Phase 108) — the
    /// default key reproduces `Canonical.typed` byte-for-byte.
    let private typedWith (key: string) (tag: string) (fields: (string * JVal) list) : JVal =
        JObj((key, JStr tag) :: fields)

    let private provided (name: string) (fields: (string * IdlValue) list) =
        fields |> List.tryFind (fun (n, _) -> n = name) |> Option.map snd

    /// Phase 292 — a verbatim JSON value (a `json` slot, or a hosted slot carried as one)
    /// holding a NON-FINITE float has no canonical rendering of its own: `Canonical.write Rendering.CrossHost`
    /// spells it as the quoted token, the bytes of the STRING `"NaN"`, and nothing at a
    /// verbatim slot can tell a reader it was a number. A `float` slot is different — its
    /// type says how to read the token back (WIRE_FORMAT §7) — so the refusal is made here,
    /// at the slots where the token aliases, and never at a typed float.
    let private verbatim (j: JVal) : Result<JVal, string> =
        match Json.firstNonFinite j with
        | Some(path, tok) ->
            Error(
                "non-finite float has no canonical rendering of its own inside a verbatim json value: "
                + tok
                + " at "
                + path
            )
        | None -> Ok j

    /// The named rendering the vocabulary's declared key order selects (Phase 520):
    /// `Rendering.CrossHost` (Ordinal-sorted) by default, `Rendering.Declared` under
    /// `KeyOrder.Declared` — where the encoder's own construction order (discriminator, id,
    /// declared fields) is normative.
    let private rendering (idl: Idl) : Rendering =
        match idl.Wire.KeyOrder with
        | KeyOrder.Sorted -> Rendering.CrossHost
        | KeyOrder.Declared -> Rendering.Declared

    /// Whether two encoded values are one canonical value under the vocabulary's declared
    /// key order — the omit-at-default test's notion of equality (Phase 292).
    let private sameCanonical (idl: Idl) (a: JVal) (b: JVal) : bool =
        Canonical.write (rendering idl) a = Canonical.write (rendering idl) b

    /// Phase 639 (D251) — items in CANONICAL ORDER: ascending by their keys' canonical texts compared
    /// by code point ([[ScalarText.compare]]), a key written twice refused by name. Each item is its
    /// key (an element, or a map entry's key) with what is written for it.
    let private inCanonicalOrder (what: string) (items: (JVal * JVal) list) : Result<JVal list, string> =
        let keyed =
            items
            |> List.map (fun (k, item) -> Canonical.write Rendering.CrossHost k, item)
            |> List.sortWith (fun (a, _) (b, _) -> ScalarText.compare a b)

        match keyed |> List.pairwise |> List.tryFind (fun ((a, _), (b, _)) -> a = b) with
        | Some((a, _), _) -> Error(sprintf "duplicate %s %s" what a)
        | None -> Ok(keyed |> List.map snd)

    /// The refusal of a reference that applies a union or a record to another number of type
    /// arguments than it declares parameters: one sentence for both (Phase 732).
    let private arity (what: string) (name: string) (args: IdlType list) (pars: string list) : Result<'T, string> =
        Error(sprintf "%s '%s' given %d type args, expects %d" what name (List.length args) (List.length pars))

    /// The refusal of a type variable the encoder meets unbound: the one sentence, so a caller
    /// that binds a parameter to a type cut short (Phase 732, the declaration check's classes) can
    /// tell the encoder reaching the cut from the value not fitting what lies above it.
    let internal unsubstituted (variable: string) : string =
        sprintf "unsubstituted type variable '%s'" variable

    /// The declaration whose members one encoding writes: the object their keys sit on.
    type internal Owner =
        | OfKind of kind: string
        | OfOp of op: string
        | OfRecord of record: string
        | OfCase of union: string * case: string
        | OfEnvelope

    /// Phase 896 (DECISIONS.md D318) — a value the vocabulary declares that an encoding can be asked to
    /// write on a declaration's behalf: a member's omit-at-default value, which the omit test encodes to
    /// compare a member's value with ([[testedAt]]), and a member a presence-keyed case synthesises
    /// ([[encodeKeyed]]).
    type internal Declared =
        | Default of owner: Owner * field: string
        | Synthesised of union: string * case: string * name: string

    /// The site as the declaration check names it.
    let internal declaredAt (d: Declared) : string =
        match d with
        | Default(owner, field) ->
            let o =
                match owner with
                | OfKind k -> sprintf "kind '%s'" k
                | OfOp o -> sprintf "op '%s'" o
                | OfRecord r -> sprintf "record '%s'" r
                | OfCase(u, c) -> sprintf "union '%s' case '%s'" u c
                | OfEnvelope -> "the node envelope"

            sprintf "%s, field '%s'" o field
        | Synthesised(u, c, n) -> sprintf "union '%s', case '%s', synthesised member '%s'" u c n

    /// Which harm a cycle of declared values does ([[harmfulCycles]]).
    type internal Harm =
        /// Writing one of its values needs that value again: through omit tests, each encoding a
        /// member's default, and synthesised constants, each written with its case.
        | EncodingNeverEnds
        /// One of its values stands for a value that holds itself: through members left absent, each
        /// standing for its default.
        | ValueNeverEnds

    /// The refusal of a cycle of declared values that does `harm`, `cycle` read from its first value back
    /// to it: one sentence for the encoder and the declaration check.
    let internal harmText (harm: Harm) (cycle: Declared list) : string =
        let first = List.head cycle
        let around = cycle @ [ first ] |> List.map declaredAt |> String.concat " -> "

        match harm with
        | EncodingNeverEnds ->
            sprintf
                "%s: the value declared there depends on itself through %s, each holding a value whose encoding needs the next one's, so its encoding never ends; defaults and synthesised values must not depend on one another in such a cycle"
                (declaredAt first)
                around
        | ValueNeverEnds ->
            sprintf
                "%s: the value declared there holds itself through %s, each holding a value that leaves the next member out, which then stands for its default, so its value never ends; defaults must not hold one another in such a cycle"
                (declaredAt first)
                around

    /// The declared values one encoding is inside, innermost first, each held by its identity in memory
    /// and the site it is declared for. A vocabulary declares finitely many, so an encoding that would
    /// never end enters one it is already inside, and [[enter]] refuses it there. `Cycle` keeps that
    /// refusal, so the omit test, which reads any other failure to encode a default as "not at it",
    /// passes this one to every encoding it is inside.
    type private Writing =
        { Within: (IdlValue * Declared) list
          Cycle: Declared list option ref }

    let private writing () : Writing = { Within = []; Cycle = ref None }

    /// Enter `value`, declared for `site`, or the refusal of the cycle when the encoding is inside it.
    let private enter (w: Writing) (value: IdlValue) (site: Declared) : Result<Writing, string> =
        match
            w.Within
            |> List.tryFindIndex (fun (x, s) -> LanguagePrimitives.PhysicalEquality x value && s = site)
        with
        | Some i ->
            let cycle = w.Within |> List.take (i + 1) |> List.rev |> List.map snd
            w.Cycle.Value <- Some cycle
            Error(harmText EncodingNeverEnds cycle)
        | None ->
            Ok
                { w with
                    Within = (value, site) :: w.Within }

    // Phase 903 (DECISIONS.md D319) — the walk runs on [[Step]]: each call below answers a description
    // of its work and [[Step.run]] performs it, so a value of any depth is written without exhausting
    // the stack. The arms, their order and every sentence are the recursive walk's.
    let rec private encodeValue (w: Writing) (idl: Idl) (t: IdlType) (v: IdlValue) : Step<Result<JVal, string>> =
        step {
            // Phase 513 — the type's wire form is decided once, by [[WireForm.ofType]]; this arm list
            // only writes it.
            match WireForm.ofType idl t, v with
            | WireForm.Str, VStr s -> return Ok(JStr s)
            | WireForm.Int, VInt i -> return Ok(JInt i)
            | WireForm.Bool, VBool b -> return Ok(JBool b)
            | WireForm.Float, VFloat f -> return Ok(JFloat f)
            | WireForm.Float, VInt i -> return Ok(JFloat(float i))
            // `VEnum` carries the WIRE string, exactly as `VUnion` carries the wire `$type` tag — so an
            // enum that declares a case↔wire mapping is checked against its wire strings here, and only
            // the F# emitter maps back. A union whose tag-naming rule derives its tags (Phase 550) is
            // the same: its value names the case by the derived tag, and only the F# emitter maps back.
            | WireForm.Enum e, VEnum case when List.contains case e.WireCases -> return Ok(JStr case)
            | WireForm.Enum e, VEnum case -> return Error(sprintf "enum '%s' has no case '%s'" e.Name case)
            | WireForm.Undeclared(Undeclared.Enum name), VEnum _ -> return Error(sprintf "unknown enum '%s'" name)
            | WireForm.Union u, VUnion(tag, fields) ->
                match u.Binding, u.Decl.CaseByWireTag tag with
                | None, _ -> return arity "union" u.Name u.Args u.Decl.Params
                | Some _, None -> return Error(sprintf "union '%s' has no case '%s'" u.Name tag)
                | Some binding, Some c ->
                    let caseFields = WireForm.caseFields binding c

                    match u.Transparent with
                    | Some ttag when ttag = c.Tag ->
                        // Transparent case (the declared one): emit the single field's value bare.
                        match caseFields with
                        | [ single ] ->
                            match provided single.Name fields with
                            | Some v -> return! encodeValue w idl single.Type v
                            | (None | Some VAbsent) ->
                                return
                                    Error(
                                        sprintf
                                            "transparent union '%s' case '%s' missing field '%s'"
                                            u.Name
                                            tag
                                            single.Name
                                    )
                        | _ -> return Error(sprintf "transparent union case '%s' must have exactly one field" tag)
                    | _ ->
                        match u.Decl.KeyedCase c.Tag with
                        | Some keyed -> return! encodeKeyed w idl u.Decl keyed caseFields fields
                        | None ->
                            let! r = encodeFields w idl (OfCase(u.Name, c.Tag)) caseFields fields
                            return r |> Result.map (typedWith idl.Wire.Discriminator tag)
            | WireForm.Undeclared(Undeclared.Union(name, _)), VUnion _ ->
                return Error(sprintf "unknown union '%s'" name)
            | WireForm.Unbound v, _ -> return Error(unsubstituted v)
            | WireForm.Sentinel(value, wire), v when v = value -> return Ok(JStr wire)
            // fuaran#676 — verbatim passthrough. Emitting the `JVal` unchanged is what keeps the bytes
            // canonical: `Canonical.write Rendering.CrossHost` already sorts keys Ordinal, escapes per
            // rule 6 and lays floats out per rule 5, so a passthrough inherits all three instead of
            // re-implementing them. A hosted slot's content is the host codec's business, carried the
            // same way (see [[HostedCodec]]); a declared wire form (Phase 252) is checked on DECODE, the
            // direction a document arrives from.
            | (WireForm.Verbatim | WireForm.Hosted _), VJson j -> return verbatim j
            // Phase 732 — a record's fields are read at the reference's instantiation, as a case's are.
            | WireForm.Record r, VRecord fields ->
                match r.Binding with
                | None -> return arity "record" r.Name r.Args r.Decl.Params
                | Some binding ->
                    let! fs = encodeFields w idl (OfRecord r.Name) (WireForm.recordFields binding r.Decl) fields
                    return fs |> Result.map JObj
            | WireForm.Undeclared(Undeclared.Record(name, _)), VRecord _ ->
                return Error(sprintf "unknown record '%s'" name)
            | WireForm.Map vt, VMap entries ->
                let rec go acc rest =
                    step {
                        match rest with
                        | [] -> return Ok(JObj(List.rev acc))
                        | (k, v) :: rest ->
                            match! encodeValue w idl vt v with
                            | Ok j -> return! go ((k, j) :: acc) rest
                            | Error m -> return Error m
                    }

                // Phase 111 — a map has no DECLARED order, so its entries are
                // Ordinal-sorted at encode: a no-op under `Sorted` rendering, and
                // what keeps `Declared`-order canonical form deterministic. A key
                // the entries carry twice is refused by [[render]] (Phase 495).
                return!
                    go
                        []
                        (entries
                         |> List.sortWith (fun (a, _) (b, _) -> System.String.CompareOrdinal(a, b)))
            | WireForm.Node, VNode(id, kindTag, fields) -> return! nodeIn w idl id kindTag fields
            // fuaran#698 — the enveloped form, at ANY depth: a nested child carries its
            // envelope through exactly this arm, so the sweep is not root-only.
            | WireForm.Node, VNodeEnv(id, envelope, kindTag, fields) ->
                return! encodeNodeEnv w idl id envelope kindTag fields
            // A bare kind and an op are both `$type`-tagged objects with named fields —
            // structurally what a union case is — so `VUnion` carries them, and the wire
            // difference is only which vocabulary the tag resolves against.
            | WireForm.Kind, VUnion(tag, fields) ->
                match IdlLookup.tryKind idl tag with
                | None -> return Error(sprintf "unknown kind '%s'" tag)
                | Some k ->
                    let! fs = encodeFields w idl (OfKind tag) k.Fields fields
                    return fs |> Result.map (typedWith idl.Wire.Discriminator tag)
            | WireForm.Op, VUnion(tag, fields) ->
                match idl.Ops |> List.tryFind (fun o -> o.Tag = tag) with
                | None -> return Error(sprintf "unknown op '%s'" tag)
                | Some o ->
                    let! fs = encodeFields w idl (OfOp tag) o.Fields fields
                    return fs |> Result.map (typedWith idl.Wire.Discriminator tag)
            | WireForm.List inner, VList xs ->
                let! js = encodeAll w idl (xs |> List.map (fun x -> inner, x))
                return js |> Result.map JArr
            // Phase 639 (D251) — the wider data universe. A string-borne scalar is authored as its one
            // canonical spelling, so the encoder checks it and never normalises: a value has one text.
            | WireForm.Text scalar, VStr s when ScalarText.admits scalar s -> return Ok(JStr s)
            | WireForm.Text scalar, VStr s ->
                return Error(sprintf "'%s' is not the canonical spelling of a %s" s (ScalarText.name scalar))
            | WireForm.Tuple components, VList xs when List.length xs = List.length components ->
                let! js = encodeAll w idl (List.zip components xs)
                return js |> Result.map JArr
            | WireForm.Tuple components, VList xs ->
                return
                    Error(sprintf "a tuple of %d components given %d items" (List.length components) (List.length xs))
            // A set and a keyed map are authored in any order; the encoder writes them in canonical order
            // and refuses a repeated element or key, so two equal values give one byte string.
            | WireForm.Set element, VList xs ->
                let! js = encodeAll w idl (xs |> List.map (fun x -> element, x))

                return
                    js
                    |> Result.bind (fun js -> inCanonicalOrder "set element" (js |> List.map (fun j -> j, j)))
                    |> Result.map JArr
            | WireForm.KeyedMap(key, value), VList pairs ->
                let rec go acc rest =
                    step {
                        match rest with
                        | [] -> return Ok(List.rev acc)
                        | VList [ k; v ] :: rest ->
                            // Both are encoded, the key's refusal first, as the recursive walk did.
                            let! kr = encodeValue w idl key k
                            let! vr = encodeValue w idl value v

                            match kr, vr with
                            | Ok kj, Ok vj -> return! go ((kj, JArr [ kj; vj ]) :: acc) rest
                            | Error m, _
                            | _, Error m -> return Error m
                        | _ -> return Error "a keyed map entry is a two-item list, its key then its value"
                    }

                let! entries = go [] pairs
                return entries |> Result.bind (inCanonicalOrder "keyed map key") |> Result.map JArr
            | _, VAbsent -> return Error "absent value reached the encoder (should be omitted at the field level)"
            // Phase 732 — the type is printed in full up to [[Instantiations.spelledLimit]] nodes and
            // abbreviated past them: a type an instantiation's argument grew can hold far more nodes
            // than its text could, and the refusal still names it.
            | _ when Instantiations.holdsAtMost Instantiations.spelledLimit t ->
                return Error(sprintf "authored value does not match IDL type %A" t)
            | _ -> return Error(sprintf "authored value does not match IDL type %s" (Instantiations.spellAbbreviated t))
        }

    /// Each value at its type, in order, up to the first refusal (Phase 639).
    and private encodeAll (w: Writing) (idl: Idl) (typed: (IdlType * IdlValue) list) : Step<Result<JVal list, string>> =
        let rec go acc rest =
            step {
                match rest with
                | [] -> return Ok(List.rev acc)
                | (t, v) :: rest ->
                    match! encodeValue w idl t v with
                    | Ok j -> return! go (j :: acc) rest
                    | Error m -> return Error m
            }

        go [] typed

    /// Phase 474 — a presence-keyed case's members as an object: its own members and the members it
    /// synthesises, in the union's roster order ([[WireForm.keyedRoster]]). The object is never on
    /// the wire as such — [[encodeFields]] lays its members onto the object holding the union. Every
    /// synthesised member is written, and the first refusal among them answers.
    and private encodeKeyed
        (w: Writing)
        (idl: Idl)
        (u: IdlUnion)
        (keyed: KeyedCase)
        (caseFields: IdlField list)
        (authored: (string * IdlValue) list)
        : Step<Result<JVal, string>> =
        step {
            match! encodeFields w idl (OfCase(u.Name, keyed.Case)) caseFields authored with
            | Error m -> return Error m
            | Ok own ->
                let! synthesised =
                    keyed.Synthesised
                    |> List.map (fun (name, v) ->
                        match
                            u.Cases
                            |> List.tryPick (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = name))
                        with
                        | Some f ->
                            match enter w v (Synthesised(u.Name, keyed.Case, name)) with
                            | Error m -> Step.ret (Error m)
                            | Ok inner -> encodeValue inner idl f.Type v |> Step.map (Result.map (fun j -> name, j))
                        | None ->
                            Step.ret (Error(sprintf "union '%s' synthesises '%s', which no case declares" u.Name name)))
                    |> Step.all

                match
                    synthesised
                    |> List.tryPick (fun r ->
                        match r with
                        | Error m -> Some m
                        | Ok _ -> None)
                with
                | Some m -> return Error m
                | None ->
                    let all = own @ (synthesised |> List.choose Result.toOption)

                    return
                        WireForm.keyedRoster u
                        |> List.choose (fun n -> all |> List.tryFind (fun (k, _) -> k = n))
                        |> JObj
                        |> Ok
        }

    and private encodeFields
        (w: Writing)
        (idl: Idl)
        (owner: Owner)
        (fields: IdlField list)
        (authored: (string * IdlValue) list)
        : Step<Result<(string * JVal) list, string>> =
        let known = fields |> List.map _.Name |> Set.ofList

        let extra =
            authored |> List.filter (fun (n, v) -> v <> VAbsent && not (known.Contains n))

        if not (List.isEmpty extra) then
            Step.ret (Error(sprintf "authored fields not in IDL: %s" (extra |> List.map fst |> String.concat ", ")))
        else
            let rec go acc rest =
                step {
                    match rest with
                    | [] -> return Ok(List.rev acc)
                    | (f: IdlField) :: rest ->
                        match provided f.Name authored, f.Opt with
                        | _, HostOnly -> return! go acc rest
                        // Phase 474 — an inline record or a presence-keyed union: its members are this
                        // object's, laid out where the field is declared.
                        | Some v, _ when WireForm.isInline idl f.Type && v <> VAbsent ->
                            match! encodeValue w idl f.Type v with
                            | Ok(JObj members) -> return! go (List.rev members @ acc) rest
                            | Ok _ -> return Error(sprintf "inline field '%s' did not encode to members" f.Name)
                            | Error m -> return Error m
                        // Phase 539 — a member whose presence condition fails carries no meaning, so the
                        // canonical form omits it whatever it holds ([[WireForm.holdsAuthored]]).
                        | _, _ when
                            f.Presence
                            |> Option.exists (fun c -> not (WireForm.holdsAuthored fields f.Name c authored))
                            ->
                            return! go acc rest
                        | (None | Some VAbsent), (Optional | OmitDefault _) -> return! go acc rest
                        | (None | Some VAbsent), Required ->
                            return Error(sprintf "required field '%s' is absent" f.Name)
                        // omit-at-default: a present value equal to the field's identity default
                        // emits nothing ([[atDefault]]); comparing the terms gave one value two
                        // encodings, present under one spelling and omitted under the other.
                        | Some v, OmitDefault d ->
                            match! encodeValue w idl f.Type v with
                            | Error m -> return Error m
                            | Ok j ->
                                match! testedAt w idl (Default(owner, f.Name)) f.Type d v j with
                                | Error m -> return Error m
                                | Ok true -> return! go acc rest
                                | Ok false -> return! go ((f.Name, j) :: acc) rest
                        | Some v, _ ->
                            match! encodeValue w idl f.Type v with
                            | Ok j -> return! go ((f.Name, j) :: acc) rest
                            | Error m -> return Error m
                }

            go [] fields

    /// The omit-at-default test: whether `v`, encoded as `j`, is the default `d`, declared for `site`, of
    /// a slot of type `t`. Equal IN THE SLOT'S VALUE SPACE (Phase 292), not as authored terms: `VInt 2`
    /// and `VFloat 2.0` at a float slot are one value with one encoding. A default that does not encode is
    /// not one `v` is at, except where its encoding needs itself (Phase 896): that is refused. The
    /// default is encoded inside the declared value's scope ([[enter]]), which ends with that encoding.
    and private testedAt
        (w: Writing)
        (idl: Idl)
        (site: Declared)
        (t: IdlType)
        (d: IdlValue)
        (v: IdlValue)
        (j: JVal)
        : Step<Result<bool, string>> =
        step {
            if ValueEquality.same v d then
                return Ok true
            else
                let! encoded =
                    match enter w d site with
                    | Error m -> Step.ret (Error m)
                    | Ok inner -> encodeValue inner idl t d

                match encoded with
                | Ok jd -> return Ok(sameCanonical idl j jd)
                | Error m when w.Cycle.Value.IsSome -> return Error m
                | Error _ -> return Ok false
        }

    /// [[encodeNode]] inside an encoding.
    and private nodeIn
        (w: Writing)
        (idl: Idl)
        (id: string)
        (kindTag: string)
        (fields: (string * IdlValue) list)
        : Step<Result<JVal, string>> =
        step {
            match IdlLookup.tryKind idl kindTag with
            | None -> return Error(sprintf "unknown kind '%s'" kindTag)
            | Some k ->
                let! fs = encodeFields w idl (OfKind kindTag) k.Fields fields

                return
                    fs
                    |> Result.map (fun fs ->
                        // Phase 109 — the declared node envelope shape. Nested is the
                        // default and byte-identical to the pre-declarable emission; flat
                        // puts the tag, the id and the kind fields in ONE object (key
                        // order is irrelevant — `Canonical.write Rendering.CrossHost` sorts Ordinal).
                        match idl.Wire.NodeEnvelope with
                        | NodeEnvelopeShape.NestedKind ->
                            JObj [ "id", JStr id; "kind", typedWith idl.Wire.Discriminator kindTag fs ]
                        | NodeEnvelopeShape.FlatKind ->
                            JObj((idl.Wire.Discriminator, JStr kindTag) :: ("id", JStr id) :: fs))
        }

    /// The enveloped partner of [[encodeNode]] (fuaran#698) — `id` + `kind` + the
    /// declared node envelope. The envelope rides the SAME [[encodeFields]] the kind
    /// fields ride, so `Optional`-absent, `OmitDefault`-at-default and `HostOnly`
    /// behave identically on a node field and on a kind field; that shared path is
    /// the whole reason the generated hosts and the interpreter can be expected to
    /// agree. Key order is irrelevant — `Canonical.write Rendering.CrossHost` sorts Ordinal.
    and private encodeNodeEnv
        (w: Writing)
        (idl: Idl)
        (id: string)
        (envelope: (string * IdlValue) list)
        (kindTag: string)
        (fields: (string * IdlValue) list)
        : Step<Result<JVal, string>> =
        step {
            match IdlLookup.tryKind idl kindTag with
            | None -> return Error(sprintf "unknown kind '%s'" kindTag)
            | Some k ->
                match! encodeFields w idl (OfKind kindTag) k.Fields fields with
                | Error m -> return Error m
                | Ok kindFs ->
                    match! encodeFields w idl OfEnvelope idl.NodeFields envelope with
                    | Error m -> return Error(sprintf "node envelope: %s" m)
                    | Ok envFs ->
                        match idl.Wire.NodeEnvelope with
                        | NodeEnvelopeShape.NestedKind ->
                            return
                                Ok(
                                    JObj(
                                        ("id", JStr id)
                                        :: ("kind", typedWith idl.Wire.Discriminator kindTag kindFs)
                                        :: envFs
                                    )
                                )
                        // Flat: envelope and kind fields share the node object — the
                        // collision [[Declare.wireShapeErrors]] refuses at declaration.
                        // Discriminator first, then id, kind fields, envelope: the
                        // Phase 111 declared order (irrelevant under Sorted rendering).
                        | NodeEnvelopeShape.FlatKind ->
                            return
                                Ok(JObj((idl.Wire.Discriminator, JStr kindTag) :: ("id", JStr id) :: (kindFs @ envFs)))
        }

    /// A value of `t` as its canonical `JVal` — what the sampler draws a hosted slot's
    /// declared wire form through (Phase 252), so the drawn JSON is exactly what the
    /// interpreter would write for that type.
    let internal valueJson (idl: Idl) (t: IdlType) (v: IdlValue) : Result<JVal, string> =
        Step.run (encodeValue (writing ()) idl t v)

    /// A node with no envelope as its `JVal`, laid out by the declared [[NodeEnvelopeShape]] —
    /// the tree, not the bytes: [[encode]] adds the declared key order and the refusal of an
    /// ill-formed string. An unknown kind tag, a field the kind does not declare, or an absent
    /// `Required` field is an `Error` naming it.
    let encodeNode (idl: Idl) (id: string) (kindTag: string) (fields: (string * IdlValue) list) : Result<JVal, string> =
        Step.run (nodeIn (writing ()) idl id kindTag fields)

    /// The omit-at-default test ([[testedAt]]) as the declaration check asks it (Phase 723), of a value
    /// it has encoded: a default that cannot be encoded is not one `v` is at.
    let internal atDefault (idl: Idl) (t: IdlType) (d: IdlValue) (v: IdlValue) (j: JVal) : bool =
        ValueEquality.same v d
        || (match valueJson idl t d with
            | Ok jd -> sameCanonical idl j jd
            | Error _ -> false)

    /// Phase 723 — a declared value (a default, or a value a presence-keyed case synthesises) is
    /// canonical only where no object in it holds a member whose presence condition fails over that
    /// object (D190.2): this encoder drops such a member, so the value its bytes read back to is
    /// another. A member at its absence (left out, or an `OmitDefault` member at its own default by
    /// [[atDefault]]) is dropped by nothing. Answers the first such member, what holds it and its
    /// condition, outermost first: an object's own members, then each value it holds, in order. Phase
    /// 903 (D319) — read with a work list of its own, so a value of any depth is read without exhausting
    /// the stack.
    let internal dropped (idl: Idl) (t: IdlType) (v: IdlValue) : (IdlField * string * PresenceCondition) option =
        // Pending work, the next on top: a value at its type, or an object's members under its holder.
        let work =
            System.Collections.Generic.Stack<
                Choice<IdlType * IdlValue, string * IdlField list * (string * IdlValue) list>
             >()

        let mutable found = None

        let held (authored: (string * IdlValue) list) (f: IdlField) =
            authored
            |> List.tryPick (fun (n, x) -> if n = f.Name && x <> VAbsent then Some x else None)

        let atAbsence (f: IdlField) (x: IdlValue) =
            match f.Opt, valueJson idl f.Type x with
            | OmitDefault d, Ok j -> atDefault idl f.Type d x j
            | _ -> false

        let within (holder: string) (fields: IdlField list) (authored: (string * IdlValue) list) =
            work.Push(Choice2Of2(holder, fields, authored))

        let values (items: (IdlType * IdlValue) list) =
            for item in List.rev items do
                work.Push(Choice1Of2 item)

        let kindNamed (tag: string) (authored: (string * IdlValue) list) =
            IdlLookup.tryKind idl tag
            |> Option.iter (fun k -> within (sprintf "kind '%s'" k.Tag) k.Fields authored)

        work.Push(Choice1Of2(t, v))

        while found.IsNone && work.Count > 0 do
            match work.Pop() with
            | Choice2Of2(holder, fields, authored) ->
                found <-
                    fields
                    |> List.tryPick (fun f ->
                        match held authored f, f.Presence with
                        | Some x, Some c when
                            f.Opt <> HostOnly
                            && not (WireForm.holdsAuthored fields f.Name c authored)
                            && not (atAbsence f x)
                            ->
                            Some(f, holder, c)
                        | _ -> None)

                if found.IsNone then
                    values (
                        fields
                        |> List.choose (fun f -> held authored f |> Option.map (fun x -> f.Type, x))
                    )
            | Choice1Of2(t, v) ->
                match WireForm.ofType idl t, v with
                | WireForm.Record r, VRecord authored ->
                    r.Binding
                    |> Option.iter (fun b ->
                        within (sprintf "record '%s'" r.Name) (WireForm.recordFields b r.Decl) authored)
                | WireForm.Union u, VUnion(tag, authored) ->
                    match u.Binding, u.Decl.CaseByWireTag tag with
                    | Some b, Some c ->
                        within (sprintf "union '%s' case '%s'" u.Name c.Tag) (WireForm.caseFields b c) authored
                    | _ -> ()
                | WireForm.Kind, VUnion(tag, authored)
                | WireForm.Node, VNode(_, tag, authored) -> kindNamed tag authored
                | WireForm.Node, VNodeEnv(_, envelope, tag, authored) ->
                    // The envelope is read first, all of it.
                    kindNamed tag authored
                    within "the node envelope" idl.NodeFields envelope
                | WireForm.Op, VUnion(tag, authored) ->
                    idl.Ops
                    |> List.tryFind (fun o -> o.Tag = tag)
                    |> Option.iter (fun o -> within (sprintf "op '%s'" o.Tag) o.Fields authored)
                | (WireForm.List item | WireForm.Set item), VList xs -> values (xs |> List.map (fun x -> item, x))
                | WireForm.Map value, VMap entries -> values (entries |> List.map (fun (_, x) -> value, x))
                | WireForm.Tuple components, VList xs when List.length xs = List.length components ->
                    values (List.zip components xs)
                | WireForm.KeyedMap(k, value), VList pairs ->
                    values (
                        pairs
                        |> List.collect (function
                            | VList [ a; b ] -> [ k, a; value, b ]
                            | _ -> [])
                    )
                | _ -> ()

        found

    /// The declared canonical renderer (Phase 111) — [[rendering]], GUARDED (Phase 292; THE guard
    /// since Phase 520, `Json.firstRenderFault`, in its one sentence): an ill-formed string (a
    /// lone surrogate has no UTF-8 encoding, so its bytes would be some other string's, and the
    /// parser refuses them on read) and a repeated member name (Phase 495: a `map` value is an
    /// entry list, so it can carry one key twice, and a verbatim `json` value can too; written as
    /// it stands, either is text `Decode.decode` refuses, the decode-rejects corpus's
    /// `repeated-member` row) are refused, named and at their path, so `decode (encode v)` is
    /// defined on every value `encode` accepts. Non-finite floats are NOT refused here: at a
    /// `float` slot the quoted token is WIRE_FORMAT §7's spelling, which the slot's type reads
    /// back, and inside a verbatim value [[verbatim]] has already refused it with its path.
    let private render (idl: Idl) (j: JVal) : Result<string, string> =
        match Json.firstRenderFault true j with
        | Some f -> Error(RenderFault.describe f)
        | None -> Ok(Canonical.write (rendering idl) j)

    /// A value of `t` through the GUARDED renderer (Phase 520) — what `Declare.errors` checks a
    /// declared default against, so a default this encoder would refuse to write (a map carrying
    /// one key twice, an ill-formed string) is refused at its declaration, not at the first
    /// `encode` that meets it.
    let internal renderValue (idl: Idl) (t: IdlType) (v: IdlValue) : Result<string, string> =
        valueJson idl t v |> Result.bind (render idl)


    /// Encode an authored node to canonical wire JSON — byte-identical to the UI host.
    let encode (idl: Idl) (v: IdlValue) : Result<string, string> =
        match v with
        | VNode(id, kindTag, fields) -> encodeNode idl id kindTag fields |> Result.bind (render idl)
        | VNodeEnv(id, envelope, kindTag, fields) ->
            Step.run (encodeNodeEnv (writing ()) idl id envelope kindTag fields)
            |> Result.bind (render idl)
        | _ -> Error "top-level authored value must be a node"

    /// Encode an authored TREE OP to canonical wire JSON (fuaran#703) — the wire's
    /// second root. Separate from [[encode]] rather than folded into it: the two
    /// roots are distinguishable on the wire (a node carries `id` + `kind`, an op a
    /// top-level `$type`), but which one a caller MEANT is not the codec's guess to
    /// make. The schema states the same thing as `oneOf`.
    let encodeOp (idl: Idl) (v: IdlValue) : Result<string, string> =
        valueJson idl TOp v |> Result.bind (render idl)

    // -----------------------------------------------------------------------
    // Phase 896 (DECISIONS.md D318) — which declared values depend on which.
    // -----------------------------------------------------------------------

    /// How one declared value reaches another: a value it holds carries a member omitted at its default
    /// (`Present`: the omit test encodes the default), leaves one out (`Absent`: the value stands for
    /// the default), or is of a presence-keyed case (`Constant`: every encoding of it writes each
    /// constant the case synthesises). A value a host holds of that case does not hold the constant.
    type internal Link =
        | Present
        | Absent
        | Constant

    /// Every declared value: its site, its path in the vocabulary document, the declaration whose type
    /// parameters its type can name (its instantiation key and parameters), its type and the value.
    let private declaredValues
        (idl: Idl)
        : (Declared * PathSegment list * (string * string list) option * IdlType * IdlValue) list =
        let key = PathSegment.Key
        let item = PathSegment.Index

        let generic (declaration: string) (pars: string list) =
            if List.isEmpty pars then None else Some(declaration, pars)

        let fields owner (fieldAt: int -> PathSegment list) declaring (members: IdlField list) =
            [ for j, f in List.indexed members do
                  match f.Opt with
                  | OmitDefault d ->
                      yield
                          Default(owner, f.Name), fieldAt j @ [ key "optionality"; key "default" ], declaring, f.Type, d
                  | _ -> () ]

        [ for i, k in List.indexed idl.Kinds do
              yield! fields (OfKind k.Tag) (fun j -> [ key "kinds"; item i; key "fields"; item j ]) None k.Fields
          for i, o in List.indexed idl.Ops do
              yield! fields (OfOp o.Tag) (fun j -> [ key "ops"; item i; key "fields"; item j ]) None o.Fields
          yield! fields OfEnvelope (fun j -> [ key "nodeFields"; item j ]) None idl.NodeFields
          for i, r in List.indexed idl.Records do
              let declaring = generic (Instantiations.recordKey r.Name) r.Params

              yield!
                  fields (OfRecord r.Name) (fun j -> [ key "records"; item i; key "fields"; item j ]) declaring r.Fields
          for i, u in List.indexed idl.Unions do
              let declaring = generic (Instantiations.unionKey u.Name) u.Params

              for c, case in List.indexed u.Cases do
                  yield!
                      fields
                          (OfCase(u.Name, case.Tag))
                          (fun j -> [ key "unions"; item i; key "cases"; item c; key "fields"; item j ])
                          declaring
                          case.Fields

              match u.Discrimination with
              | UnionDiscrimination.ByPresence keyed ->
                  for r, kc in List.indexed keyed do
                      for name, v in kc.Synthesised do
                          match
                              u.Cases
                              |> List.tryPick (fun o -> o.Fields |> List.tryFind (fun f -> f.Name = name))
                          with
                          | Some f ->
                              yield
                                  Synthesised(u.Name, kc.Case, name),
                                  [ key "unions"; item i; key "byPresence"; item r; key "synthesised"; key name ],
                                  declaring,
                                  f.Type,
                                  v
                          | None -> ()
              | _ -> () ]

    /// The links of the value `v` read at `t` ([[Link]]), and whether it holds a value at a type
    /// parameter's position, whose declaration only an instantiation names. Iterative, with a work list
    /// of its own, so a value of any depth is read without exhausting the stack.
    let private linksOf (idl: Idl) (t: IdlType) (v: IdlValue) : (Link * Declared) list * bool =
        let found = ResizeArray<Link * Declared>()
        let mutable atParameter = false
        let work = System.Collections.Generic.Stack<IdlType * IdlValue>()

        let members (owner: Owner) (fields: IdlField list) (authored: (string * IdlValue) list) =
            for f in fields do
                let held =
                    authored
                    |> List.tryPick (fun (n, x) -> if n = f.Name && x <> VAbsent then Some x else None)

                match f.Opt, held with
                | OmitDefault _, Some _ -> found.Add(Present, Default(owner, f.Name))
                | OmitDefault _, None -> found.Add(Absent, Default(owner, f.Name))
                | _ -> ()

                held |> Option.iter (fun x -> work.Push(f.Type, x))

        let kind (tag: string) (authored: (string * IdlValue) list) =
            IdlLookup.tryKind idl tag
            |> Option.iter (fun k -> members (OfKind k.Tag) k.Fields authored)

        work.Push(t, v)

        while work.Count > 0 do
            match work.Pop() with
            | _, (VRecord _ | VUnion _ | VNode _ | VNodeEnv _ | VList(_ :: _) | VMap(_ :: _) as v) as (t, _) ->
                match WireForm.ofType idl t, v with
                | WireForm.Record r, VRecord authored ->
                    r.Binding
                    |> Option.iter (fun b -> members (OfRecord r.Name) (WireForm.recordFields b r.Decl) authored)
                | WireForm.Union u, VUnion(tag, authored) ->
                    match u.Binding, u.Decl.CaseByWireTag tag with
                    | Some b, Some c ->
                        members (OfCase(u.Name, c.Tag)) (WireForm.caseFields b c) authored

                        for name, _ in u.Decl.KeyedCase c.Tag |> Option.map _.Synthesised |> Option.defaultValue [] do
                            found.Add(Constant, Synthesised(u.Name, c.Tag, name))
                    | _ -> ()
                | WireForm.Kind, VUnion(tag, authored)
                | WireForm.Node, VNode(_, tag, authored) -> kind tag authored
                | WireForm.Node, VNodeEnv(_, envelope, tag, authored) ->
                    members OfEnvelope idl.NodeFields envelope
                    kind tag authored
                | WireForm.Op, VUnion(tag, authored) ->
                    idl.Ops
                    |> List.tryFind (fun o -> o.Tag = tag)
                    |> Option.iter (fun o -> members (OfOp o.Tag) o.Fields authored)
                | (WireForm.List item | WireForm.Set item), VList xs -> xs |> List.iter (fun x -> work.Push(item, x))
                | WireForm.Map value, VMap entries -> entries |> List.iter (fun (_, x) -> work.Push(value, x))
                | WireForm.Tuple components, VList xs when List.length xs = List.length components ->
                    List.iter2 (fun c x -> work.Push(c, x)) components xs
                | WireForm.KeyedMap(k, value), VList pairs ->
                    for p in pairs do
                        match p with
                        | VList [ a; b ] ->
                            work.Push(k, a)
                            work.Push(value, b)
                        | _ -> ()
                | WireForm.Unbound _, _ -> atParameter <- true
                | _ -> ()
            | _ -> ()

        List.ofSeq found, atParameter

    /// Phase 896 (DECISIONS.md D318, operator rulings 2026-12-14 and 2026-12-16) — the refusal of each
    /// declared value on a cycle that does harm, at its path, naming one such cycle from it and the harm:
    /// a cycle of `Present` and `Constant` links, whose encoding never ends, and a cycle of `Absent`
    /// links, whose value never ends. A cycle mixing the two kinds does neither and is accepted. Each
    /// value is read once at its declared type ([[linksOf]]), and a value holding something at a type
    /// parameter's position again at each instantiation of its declaration that `instantiations` names
    /// (the instantiations a document can hold a value of). Each search is iterative
    /// ([[Instantiations.components]]), as is the walk back along a cycle.
    let internal harmfulCycles
        (idl: Idl)
        (instantiations: unit -> (string * IdlType list) list)
        : VocabularyFault list =
        let values = declaredValues idl
        let reached = lazy (instantiations ())

        let links =
            System.Collections.Generic.Dictionary<Declared, (Link * Declared) list>(HashIdentity.Structural)

        for site, _, declaring, t, v in values do
            let own, atParameter = linksOf idl t v

            let atInstantiations =
                match declaring with
                | Some(declaration, pars) when atParameter ->
                    [ for d, args in reached.Force() do
                          if d = declaration && List.length args = List.length pars then
                              let binding = Map.ofList (List.zip pars args)
                              yield! fst (linksOf idl (TypeParams.substitute binding t) v) ]
                | _ -> []

            let earlier =
                match links.TryGetValue site with
                | true, l -> l
                | _ -> []

            links[site] <- earlier @ own @ atInstantiations

        let sites = values |> List.map (fun (s, _, _, _, _) -> s) |> List.distinct

        // A vocabulary whose declared values link to none (scalar defaults, or none at all) has no cycle.
        let linked =
            links.Values |> Seq.exists (List.exists (fun (_, d) -> links.ContainsKey d))

        let faults (harm: Harm) (follows: Link -> bool) =
            let next (s: Declared) =
                match links.TryGetValue s with
                | true, l ->
                    l
                    |> List.filter (fst >> follows)
                    |> List.map snd
                    |> List.filter links.ContainsKey
                    |> List.distinct
                | _ -> []

            let componentOf = Instantiations.components next id sites

            let size = componentOf.Values |> Seq.countBy id |> dict

            // The shortest walk from `s` back to it inside its component, breadth first: `s` and each
            // value after it, in order.
            let around (s: Declared) : Declared list =
                let parent =
                    System.Collections.Generic.Dictionary<Declared, Declared>(HashIdentity.Structural)

                let queue = System.Collections.Generic.Queue<Declared>([ s ])
                let mutable last = None

                while last.IsNone && queue.Count > 0 do
                    let n = queue.Dequeue()

                    for m in next n do
                        if last.IsNone && componentOf[m] = componentOf[s] then
                            if m = s then
                                last <- Some n
                            elif not (parent.ContainsKey m) then
                                parent[m] <- n
                                queue.Enqueue m

                let mutable walk = []
                let mutable at = last.Value

                while at <> s do
                    walk <- at :: walk
                    at <- parent[at]

                s :: walk

            [ for site, at, _, _, _ in values do
                  if size[componentOf[site]] > 1 || List.contains site (next site) then
                      yield
                          { At = at
                            Detail = harmText harm (around site) } ]

        if linked then
            faults EncodingNeverEnds (fun l -> l <> Absent)
            @ faults ValueNeverEnds (fun l -> l = Absent)
        else
            []
