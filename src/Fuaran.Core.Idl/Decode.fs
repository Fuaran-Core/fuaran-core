namespace Fuaran.Core.Idl

open Fuaran.Core

/// The symmetric decode leg — the IDL also drives JSON → `IdlValue`, so the codec
/// round-trips (`encode (decode wire) = wire`). Parsing is the shared portable
/// `Fuaran.Core.Json.parse`; the IDL drives the walk. Decoders are key-order and
/// extra-key tolerant by contract (only declared fields are read), so this is the
/// floor the fuaran#319 unknown-kind tolerance builds on.
module Decode =

    // Phase 310 — the walk reports a `DecodeError`: a code, the path through the document the
    // vocabulary drove it down, and what the position expected. Since Phase 520 every refusal is
    // `Decoder`'s own or built by `DecodeError.make`, so its sentence is the projection of its code
    // (`DecodeError.sentence`) and nothing here re-spells one: a discriminator is read by
    // `Decoder.tagDispatch`, a member by `Decoder.field`. The string forms at the foot (`value`,
    // `decode`, `decodeOp`) answer that sentence; the `…Detailed` forms answer the whole refusal.

    let private err (code: DecodeCode) (expected: string) (detail: string) : Result<'T, DecodeError> =
        Error(DecodeError.make code expected detail)

    let private under (step: PathSegment) (r: Result<'T, DecodeError>) : Result<'T, DecodeError> =
        r |> Result.mapError (DecodeError.under step)

    /// [[under]] over a step of the walk.
    let private beneath (step: PathSegment) (m: Step<Result<'T, DecodeError>>) : Step<Result<'T, DecodeError>> =
        m |> Step.map (under step)

    /// The refusal of a reference that applies a union or a record to another number of type
    /// arguments than it declares parameters: one sentence for both (Phase 732).
    let private arityOf (what: string) (name: string) (args: IdlType list) (pars: string list) =
        err
            DecodeCode.SchemaFault
            (sprintf "%d type args for %s '%s'" (List.length pars) what name)
            (sprintf "%d type args for %s '%s'" (List.length args) what name)

    /// The arity refusal both union arms share (Phase 292 — the bare arm used to zip the
    /// two lists unchecked and throw where the object arm refused).
    let private arity (u: UnionForm) =
        arityOf "union" u.Name u.Args u.Decl.Params

    /// Phase 474 — the member a required presence-keyed union is refused `MissingField` at when no
    /// case's key is present: its first case's key.
    let private keyedFirst (keyed: KeyedCase list) : string =
        match keyed with
        | k :: _ -> k.Key
        | [] -> ""

    /// Phase 474 — what a presence-keyed union's both-present refusal says its position admits.
    let private keyedExpected (keyed: KeyedCase list) : string =
        "at most one of "
        + (keyed |> List.map (fun k -> "'" + k.Key + "'") |> String.concat ", ")

    /// Phase 639 (D251) — decoded set elements or map keys, each with its path, must be STRICTLY
    /// ascending in canonical order: each one's canonical text ([[Encode.valueJson]] rendered) above
    /// the one before it. An equal text is the duplicate refusal and a lower one the order refusal,
    /// both `OutOfRange` at the later item, so a document has one spelling and a reader no choice.
    let private canonicalOrder
        (idl: Idl)
        (items: (PathSegment list * IdlType * IdlValue) list)
        : Result<unit, DecodeError> =
        let texts =
            items
            |> List.map (fun (path, t, v) ->
                path,
                Encode.valueJson idl t v
                |> Result.map (Canonical.write Rendering.CrossHost)
                |> Result.defaultValue "")

        let at (path: PathSegment list) (r: Result<unit, DecodeError>) = List.foldBack under path r

        let rec go =
            function
            | (_, a) :: ((path, b) :: _ as rest) ->
                let c = ScalarText.compare a b

                if c = 0 then
                    err DecodeCode.OutOfRange "a distinct element" ("a repeat of " + b) |> at path
                elif c > 0 then
                    err DecodeCode.OutOfRange ("an element ordered after " + a) b |> at path
                else
                    go rest
            | _ -> Ok()

        go texts

    // Phase 903 (DECISIONS.md D319) — the walk runs on [[Step]], so a document the reader admits is
    // read at any depth it admits without exhausting the stack. The arms, their order and every
    // refusal are the recursive walk's.
    let rec private decodeValue (idl: Idl) (t: IdlType) (j: JVal) : Step<Result<IdlValue, DecodeError>> =
        step {
            // Phase 513 — the type's wire form is decided once, by [[WireForm.ofType]]; this arm list
            // only reads it.
            match WireForm.ofType idl t, j with
            | WireForm.Str, JStr s -> return Ok(VStr s)
            | WireForm.Int, JInt i -> return Ok(VInt i)
            | WireForm.Bool, JBool b -> return Ok(VBool b)
            | WireForm.Float, JFloat f -> return Ok(VFloat f)
            | WireForm.Float, JInt i -> return Ok(VFloat(float i))
            // Phase 303 — WIRE_FORMAT §7: at a FLOAT slot the quoted tokens `"NaN"`, `"Infinity"` and
            // `"-Infinity"` are the spelling of a non-finite value, and the encoder writes exactly them
            // (`Canon` renders a non-finite `JFloat` as the quoted token). The generated F# `dFloat`, the
            // generated TypeScript decoder and the emitted JSON schema already read them back; the
            // reference interpreter was the one host refusing its own output. Only these three strings,
            // and only at a float slot — §7 stops there, so an `int` slot and a verbatim `json` slot are
            // untouched (the encoder refuses a non-finite float inside a verbatim value, Phase 292).
            | WireForm.Float, JStr(FloatToken.NonFinite f) -> return Ok(VFloat f)
            | WireForm.Enum e, JStr s when List.contains s e.WireCases -> return Ok(VEnum s)
            // Phase 539 — a declared alias decodes to its case's canonical spelling.
            | WireForm.Enum e, JStr s when (e.CaseAccepting s).IsSome ->
                return Ok(VEnum(e.WireOf(Option.get (e.CaseAccepting s))))
            | WireForm.Enum e, JStr s ->
                return
                    err
                        DecodeCode.UnknownTag
                        ("one of "
                         + (e.WireCases |> List.map (fun c -> "'" + c + "'") |> String.concat ", "))
                        (sprintf "case '%s' of enum '%s'" s e.Name)
            | WireForm.Undeclared(Undeclared.Enum name), JStr _ ->
                return err DecodeCode.SchemaFault ("a declared enum '" + name + "'") (sprintf "enum '%s'" name)
            | WireForm.Undeclared(Undeclared.Union(name, _)), _ ->
                return err DecodeCode.SchemaFault ("a declared union '" + name + "'") (sprintf "union '%s'" name)
            | WireForm.Union { Decl = { Discrimination = UnionDiscrimination.ByPresence keyed } as u }, JObj fs ->
                // Phase 474 — read on its own, a presence-keyed union's members are this object's.
                let! read = decodeKeyed idl u keyed fs

                return
                    read
                    |> Result.bind (function
                        | Some v -> Ok v
                        | None -> Error(Decoder.missing (keyedFirst keyed)))
            | WireForm.Union u, JObj _ ->
                match u.Binding with
                | None -> return arity u
                | Some binding ->
                    return!
                        tagged
                            idl
                            (u.Decl.Cases
                             |> List.map (fun c -> u.Decl.WireTagOf c.Tag, WireForm.caseFields binding c))
                            j
            // A transparent union decoded from a BARE (non-object) wire value — the
            // Fuaran-UI 0.2.0 bare-string `TextSource.Literal` (`"x"` → `Literal{text="x"}`).
            | WireForm.Union u, j ->
                match u.Transparent with
                | None -> return Error(Decoder.wrongKind "object" j)
                | Some ttag ->
                    match u.Binding, u.Decl.Cases |> List.tryFind (fun c -> c.Tag = ttag) with
                    | None, _ -> return arity u
                    | Some _, None ->
                        return
                            err
                                DecodeCode.SchemaFault
                                ("a declared transparent case '" + ttag + "'")
                                (sprintf "union '%s' with no case '%s'" u.Name ttag)
                    | Some binding, Some c ->
                        match WireForm.caseFields binding c with
                        | [ single ] ->
                            let! v = decodeValue idl single.Type j
                            return v |> Result.map (fun v -> VUnion(u.Decl.WireTagOf ttag, [ single.Name, v ]))
                        | fields ->
                            return
                                err
                                    DecodeCode.SchemaFault
                                    "a transparent case of exactly one field"
                                    (sprintf "transparent case '%s' of %d fields" ttag (List.length fields))
            | WireForm.Unbound v, _ ->
                return err DecodeCode.SchemaFault "a substituted type" (sprintf "unsubstituted type variable '%s'" v)
            | WireForm.Sentinel(value, wire), JStr s when s = wire -> return Ok value
            // fuaran#676 — accept any JSON at this position, verbatim and unvalidated.
            // A shape check here would be wrong by definition: the field's whole
            // contract is that its content is not the schema's business. A hosted slot that declares
            // no wire form decodes the same way — only the generated F# runs the real host codec (see
            // [[HostedCodec]]).
            | WireForm.Verbatim, j
            | WireForm.Hosted(None, _), j -> return Ok(VJson j)
            // Since Phase 252 a hosted slot that declares its wire form is checked against it first,
            // so the interpreter refuses what the host codec and the TypeScript host refuse.
            | WireForm.Hosted(Some w, format), j ->
                let! read = decodeValue idl w j

                return
                    read
                    |> Result.bind (fun _ ->
                        match format, j with
                        | None, _ -> Ok(VJson j)
                        | Some fmt, JStr s when HostedFormat.admits fmt s -> Ok(VJson j)
                        | Some fmt, _ ->
                            err
                                DecodeCode.OutOfRange
                                ("a '" + HostedFormat.name fmt + "' string")
                                (Canonical.write Rendering.CrossHost j))
            | WireForm.Record r, JObj fs ->
                let! fields = decodeRecord idl r fs
                return fields |> Result.map VRecord
            | WireForm.Undeclared(Undeclared.Record(name, _)), JObj _ ->
                return err DecodeCode.SchemaFault ("a declared record '" + name + "'") (sprintf "record '%s'" name)
            | WireForm.Map vt, JObj fs ->
                let rec go acc rest =
                    step {
                        match rest with
                        | [] -> return Ok(VMap(List.rev acc))
                        | (k, jv) :: rest ->
                            match! decodeValue idl vt jv |> beneath (PathSegment.Key k) with
                            | Ok v -> return! go ((k, v) :: acc) rest
                            | Error e -> return Error e
                    }

                return! go [] fs
            | WireForm.Node, JObj _ -> return! decodeNode idl j
            | WireForm.Kind, JObj _ -> return! tagged idl (idl.Kinds |> List.map (fun k -> k.Tag, k.Fields)) j
            | WireForm.Op, JObj _ -> return! tagged idl (idl.Ops |> List.map (fun o -> o.Tag, o.Fields)) j
            | WireForm.List inner, JArr xs ->
                let! items = decodeItems idl (xs |> List.map (fun x -> inner, x))
                return items |> Result.map VList
            // Phase 639 (D251) — the wider data universe. A reader admits only the one canonical spelling.
            | WireForm.Text scalar, JStr s when ScalarText.admits scalar s -> return Ok(VStr s)
            | WireForm.Text scalar, JStr s ->
                return err DecodeCode.OutOfRange ("a canonical '" + ScalarText.name scalar + "' string") ("'" + s + "'")
            | WireForm.Tuple components, JArr xs when List.length xs = List.length components ->
                let! items = decodeItems idl (List.zip components xs)
                return items |> Result.map VList
            | WireForm.Tuple components, JArr xs ->
                return
                    err
                        DecodeCode.OutOfRange
                        (sprintf "an array of %d items" (List.length components))
                        (sprintf "an array of %d items" (List.length xs))
            | WireForm.Set element, JArr xs ->
                let! items = decodeItems idl (xs |> List.map (fun x -> element, x))

                return
                    items
                    |> Result.bind (fun vs ->
                        canonicalOrder idl (vs |> List.mapi (fun i v -> [ PathSegment.Index i ], element, v))
                        |> Result.map (fun () -> VList vs))
            | WireForm.KeyedMap(key, value), JArr xs ->
                let rec go i acc rest =
                    step {
                        match rest with
                        | [] -> return Ok(List.rev acc)
                        | JArr [ kj; vj ] :: rest ->
                            match!
                                decodeValue idl key kj
                                |> beneath (PathSegment.Index 0)
                                |> beneath (PathSegment.Index i)
                            with
                            | Error e -> return Error e
                            | Ok k ->
                                match!
                                    decodeValue idl value vj
                                    |> beneath (PathSegment.Index 1)
                                    |> beneath (PathSegment.Index i)
                                with
                                | Error e -> return Error e
                                | Ok v -> return! go (i + 1) ((k, v) :: acc) rest
                        | JArr entry :: _ ->
                            return
                                err
                                    DecodeCode.OutOfRange
                                    "a [key, value] array of 2 items"
                                    (sprintf "an array of %d items" (List.length entry))
                                |> under (PathSegment.Index i)
                        | other :: _ -> return Error(Decoder.wrongKind "array" other) |> under (PathSegment.Index i)
                    }

                let! entries = go 0 [] xs

                return
                    entries
                    |> Result.bind (fun entries ->
                        canonicalOrder
                            idl
                            (entries
                             |> List.mapi (fun i (k, _) -> [ PathSegment.Index i; PathSegment.Index 0 ], key, k))
                        |> Result.map (fun () -> VList(entries |> List.map (fun (k, v) -> VList [ k; v ]))))
            | form, _ ->
                // A sentinel position given a string that is not its sentinel holds the right KIND and
                // the wrong value; every other fall-through is a kind the type does not take.
                match form, j with
                | WireForm.Sentinel _, JStr s ->
                    return err DecodeCode.OutOfRange (WireForm.jsonKind form) ("'" + s + "'")
                | _ -> return Error(Decoder.wrongKind (WireForm.jsonKind form) j)
        }

    /// Each JSON item at its type, refusals under the item's index (Phase 639).
    and private decodeItems (idl: Idl) (typed: (IdlType * JVal) list) : Step<Result<IdlValue list, DecodeError>> =
        let rec go i acc rest =
            step {
                match rest with
                | [] -> return Ok(List.rev acc)
                | (t, j) :: rest ->
                    match! decodeValue idl t j |> beneath (PathSegment.Index i) with
                    | Ok v -> return! go (i + 1) (v :: acc) rest
                    | Error e -> return Error e
            }

        go 0 [] typed

    /// A tagged object read by its discriminator (Phase 520: `Decoder.tagDispatch` under the DECLARED
    /// key, Phase 108): each case reads the SAME object's declared fields, and its value is the tag
    /// with them. An absent discriminator is `MissingField` there, a non-string one `WrongKind`, and
    /// an unknown tag `UnknownTag` at it, naming the known cases. The dispatch picks the case, and the
    /// walk reads it.
    and private tagged
        (idl: Idl)
        (cases: (string * IdlField list) list)
        (j: JVal)
        : Step<Result<IdlValue, DecodeError>> =
        match Decoder.tagDispatch idl.Wire.Discriminator (cases |> List.map (fun c -> fst c, (fun _ -> Ok c))) j with
        | Error e -> Step.ret (Error e)
        | Ok(tag, fields) ->
            match j with
            | JObj fs ->
                decodeFields idl fields fs
                |> Step.map (Result.map (fun flds -> VUnion(tag, flds)))
            | other -> Step.ret (Error(Decoder.wrongKind "object" other))

    /// Phase 474 — a presence-keyed union read from an object's members ([[WireForm.pickKeyed]]):
    /// `None` when no case's key is present; the both-present refusal `OutOfRange` at the second
    /// key left; otherwise the picked case's members, then each member it synthesises, which must be
    /// present (`MissingField`), decode at its declared type (the walk's own refusal, under it) and
    /// equal its declared value (`OutOfRange` at it).
    ///
    /// Phase 745 — equal in VALUE SPACE: the decoded member and the declared value are compared by
    /// their canonical encodings, the equality [[canonicalOrder]] reads, so a member at its default,
    /// under an alias, under a failed presence condition or in another key order is the declared value,
    /// and a member that does not decode at its type is refused however its bytes read.
    and private decodeKeyed
        (idl: Idl)
        (u: IdlUnion)
        (keyed: KeyedCase list)
        (fs: (string * JVal) list)
        : Step<Result<IdlValue option, DecodeError>> =
        step {
            match WireForm.pickKeyed u keyed fs with
            | KeyedPick.NoCase -> return Ok None
            | KeyedPick.BothPresent(first, second) ->
                return
                    err DecodeCode.OutOfRange (keyedExpected keyed) (sprintf "'%s' beside '%s'" second first)
                    |> under (PathSegment.Key second)
            | KeyedPick.Picked(c, k) ->
                match! decodeFields idl c.Fields fs with
                | Error e -> return Error e
                | Ok members ->
                    let rec check rest =
                        step {
                            match rest with
                            | [] -> return Ok(Some(VUnion(c.Tag, members)))
                            | (name: string, v: IdlValue) :: rest ->
                                let field = WireForm.synthesisedField u name

                                let canonical (x: IdlValue) =
                                    field
                                    |> Option.map (fun f ->
                                        Encode.valueJson idl f.Type x
                                        |> Result.map (Canonical.write Rendering.CrossHost))

                                match fs |> List.tryFind (fun (n, _) -> n = name), field, canonical v with
                                | None, _, _ -> return Error(Decoder.missing name)
                                | Some(_, j), Some f, Some(Ok expected) ->
                                    match! decodeValue idl f.Type j |> beneath (PathSegment.Key name) with
                                    | Error e -> return Error e
                                    | Ok read when canonical read = Some(Ok expected) -> return! check rest
                                    | Ok _ ->
                                        return
                                            err DecodeCode.OutOfRange expected (Canonical.write Rendering.CrossHost j)
                                            |> under (PathSegment.Key name)
                                | Some _, _, _ ->
                                    return
                                        err
                                            DecodeCode.SchemaFault
                                            "a synthesised member a case declares"
                                            (sprintf "member '%s'" name)
                        }

                    return! check k.Synthesised
        }

    /// Phase 732 — a record's members, its fields read at the reference's instantiation as a union
    /// case's are. An inline record's are read from the object holding it, through this same body.
    and private decodeRecord
        (idl: Idl)
        (r: RecordForm)
        (jfields: (string * JVal) list)
        : Step<Result<(string * IdlValue) list, DecodeError>> =
        match r.Binding with
        | None -> Step.ret (arityOf "record" r.Name r.Args r.Decl.Params)
        | Some binding -> decodeFields idl (WireForm.recordFields binding r.Decl) jfields

    and private decodeFields
        (idl: Idl)
        (fields: IdlField list)
        (jfields: (string * JVal) list)
        : Step<Result<(string * IdlValue) list, DecodeError>> =
        let rec go acc rest =
            step {
                match rest with
                | [] -> return Ok(List.rev acc)
                // Phase 474 — an inline record's members and a presence-keyed union's are this object's
                // own, read from it where the field is declared; a refusal inside one is at its member.
                | (f: IdlField) :: rest when f.Opt <> HostOnly && WireForm.isInline idl f.Type ->
                    let! read =
                        match WireForm.inlineRecord idl f.Type, WireForm.keyedUnion idl f.Type with
                        | Some r, _ -> decodeRecord idl r jfields |> Step.map (Result.map (VRecord >> Some))
                        | _, Some(u, keyed) -> decodeKeyed idl u keyed jfields
                        | None, None -> Step.ret (Ok None)

                    match read, f.Opt with
                    | Error e, _ -> return Error e
                    | Ok(Some v), _ -> return! go ((f.Name, v) :: acc) rest
                    | Ok None, Required ->
                        match WireForm.keyedUnion idl f.Type with
                        | Some(_, keyed) -> return Error(Decoder.missing (keyedFirst keyed))
                        | None -> return Error(Decoder.missing f.Name)
                    | Ok None, _ -> return! go acc rest
                | (f: IdlField) :: rest ->
                    // Phase 539 — the member is read under its spellings and dropped when its presence
                    // condition fails ([[WireForm.readMember]]), so it reaches the optionality rules below
                    // as the canonical form has it. Phase 723 (D288) — a refusal inside it is at the
                    // spelling it was read under, as written, the generated decoders' path too; an absent
                    // one is missing at its canonical spelling.
                    match WireForm.readMember idl fields f jfields, f.Opt with
                    | _, HostOnly -> return! go acc rest
                    | None, Optional -> return! go acc rest
                    // omit-at-default: an absent field restores its identity default
                    | None, OmitDefault d -> return! go ((f.Name, d) :: acc) rest
                    | None, Required -> return Error(Decoder.missing f.Name)
                    | Some(spelt, j), _ ->
                        match! decodeValue idl f.Type j |> beneath (PathSegment.Key spelt) with
                        | Ok v -> return! go ((f.Name, v) :: acc) rest
                        | Error e -> return Error e
            }

        go [] fields

    /// A node: its `id`, then its kind, then the declared node envelope. Every refusal is `Decoder`'s
    /// (Phase 520): an absent `id` or kind member is `MissingField` at it and one of the wrong kind
    /// `WrongKind` there, in that order; an unknown kind is `UnknownTag` at the discriminator.
    and private decodeNode (idl: Idl) (j: JVal) : Step<Result<IdlValue, DecodeError>> =
        // fuaran#698 — the envelope decodes through the same `decodeFields` the kind fields do, so it
        // is the encoder's inverse by construction. An empty result (nothing on the wire, and no
        // `OmitDefault` to restore) yields the bare `VNode` this returned before the envelope
        // existed, which is why every pre-existing decode round-trip is byte-unchanged.
        let withEnvelope (id: string) (fs: (string * JVal) list) (kind: Result<IdlValue, DecodeError>) =
            match kind with
            | Ok(VUnion(kindTag, fields)) ->
                decodeFields idl idl.NodeFields fs
                |> Step.map (
                    Result.map (function
                        | [] -> VNode(id, kindTag, fields)
                        | envelope -> VNodeEnv(id, envelope, kindTag, fields))
                )
            | other -> Step.ret other

        let kinds = idl.Kinds |> List.map (fun k -> k.Tag, k.Fields)

        match j, idl.Wire.NodeEnvelope with
        | JObj fs, NodeEnvelopeShape.NestedKind ->
            match
                Decoder.field "id" Decoder.str j
                |> Result.bind (fun id -> Decoder.field "kind" Decoder.obj j |> Result.map (fun _ -> id))
            with
            | Error e -> Step.ret (Error e)
            | Ok id ->
                // `Decoder.field` reads the member and places a refusal inside it under its key.
                match Decoder.field "kind" (fun kj -> Ok kj) j with
                | Error e -> Step.ret (Error e)
                | Ok kj ->
                    tagged idl kinds kj
                    |> Step.map (Result.mapError (DecodeError.under (PathSegment.Key "kind")))
                    |> Step.bind (withEnvelope id fs)
        // Phase 109 — the FLAT envelope: the tag, the id, the kind's fields (and
        // any declared node envelope) share this one object. `decodeFields` reads
        // only declared names, so the discriminator and the id are tolerated as
        // the extra keys they are.
        | JObj fs, NodeEnvelopeShape.FlatKind ->
            match Decoder.field "id" Decoder.str j with
            | Error e -> Step.ret (Error e)
            | Ok id -> tagged idl kinds j |> Step.bind (withEnvelope id fs)
        | _, _ -> Step.ret (Error(Decoder.wrongKind "object" j))

    let private parsed (json: string) : Result<JVal, DecodeError> = Decoder.parse ReadOptions.strict json

    // -----------------------------------------------------------------------
    // Phase 550 (DECISIONS.md D198) — the STRICT-MEMBERS reading. A members check over the document
    // BEFORE the ordinary walk, as the seams' strict readers run theirs: every object the vocabulary
    // declares may carry only the members [[WireForm.roster]] derives for it. It walks the value's
    // declared shape and checks each object's members first, then its fields in declared order — so
    // the first undeclared member it meets is the refusal, `UndeclaredMember` at that member. A shape
    // fault is left to the walk that follows: the check only ever ADDS the undeclared-member refusal,
    // so a document both readings accept decodes to one value. A verbatim, hosted or unbound slot is
    // its reader's to police, and is not entered.
    // -----------------------------------------------------------------------

    /// Each check in order, up to the first refusal: what folding `Result.bind` over them answers.
    let rec private inOrder (checks: (unit -> Step<Result<unit, DecodeError>>) list) : Step<Result<unit, DecodeError>> =
        step {
            match checks with
            | [] -> return Ok()
            | check :: rest ->
                match! check () with
                | Ok() -> return! inOrder rest
                | Error e -> return Error e
        }

    // Phase 903 (DECISIONS.md D319) — on [[Step]], as [[decodeValue]] is.
    let rec private strictValue (idl: Idl) (t: IdlType) (j: JVal) : Step<Result<unit, DecodeError>> =
        step {
            let disc = idl.Wire.Discriminator

            match WireForm.ofType idl t, j with
            | WireForm.Record r, JObj fs ->
                match r.Binding with
                | Some binding -> return! strictObject idl [] (WireForm.recordFields binding r.Decl) j fs
                | None -> return Ok()
            | WireForm.Union { Decl = { Discrimination = UnionDiscrimination.ByPresence keyed } as u }, JObj fs ->
                match Decoder.members (WireForm.keyedRoster u) j with
                | Error e -> return Error e
                | Ok() -> return! strictKeyed idl u keyed fs
            | WireForm.Union u, JObj fs ->
                match u.Binding, Decoder.tryMember disc j with
                | Some binding, Some(JStr tag) ->
                    match u.Decl.CaseByWireTag tag with
                    | Some c -> return! strictObject idl [ disc ] (WireForm.caseFields binding c) j fs
                    | None -> return Ok()
                | _ -> return Ok()
            | WireForm.Union u, bare ->
                match
                    u.Binding,
                    u.Transparent
                    |> Option.bind (fun t -> u.Decl.Cases |> List.tryFind (fun c -> c.Tag = t))
                with
                | Some binding, Some c ->
                    match WireForm.caseFields binding c with
                    | [ single ] -> return! strictValue idl single.Type bare
                    | _ -> return Ok()
                | _ -> return Ok()
            | WireForm.Kind, JObj fs ->
                return! strictTagged idl (idl.Kinds |> List.map (fun k -> k.Tag, k.Fields)) [] j fs
            | WireForm.Op, JObj fs -> return! strictTagged idl (idl.Ops |> List.map (fun o -> o.Tag, o.Fields)) [] j fs
            | WireForm.Node, JObj fs ->
                let kinds = idl.Kinds |> List.map (fun k -> k.Tag, k.Fields)

                match idl.Wire.NodeEnvelope with
                | NodeEnvelopeShape.NestedKind ->
                    match! strictObject idl [ "id"; "kind" ] idl.NodeFields j fs with
                    | Error e -> return Error e
                    | Ok() ->
                        match Decoder.tryMember "kind" j with
                        | Some(JObj kfs as kj) ->
                            return! strictTagged idl kinds [] kj kfs |> beneath (PathSegment.Key "kind")
                        | _ -> return Ok()
                // The flat object holds the tag, the id, the kind's fields and the envelope's at once.
                // Phase 746 — the envelope's values are walked after the kind's, in the order
                // [[decodeNode]] reads them, as the nested arm's `strictObject` walks them.
                | NodeEnvelopeShape.FlatKind ->
                    match! strictTagged idl kinds ("id" :: WireForm.roster idl [] idl.NodeFields) j fs with
                    | Error e -> return Error e
                    | Ok() -> return! strictFields idl idl.NodeFields fs
            | WireForm.List inner, JArr xs ->
                return!
                    xs
                    |> List.mapi (fun i x () -> strictValue idl inner x |> beneath (PathSegment.Index i))
                    |> inOrder
            | WireForm.Map vt, JObj fs ->
                return!
                    fs
                    |> List.map (fun (k, v) () -> strictValue idl vt v |> beneath (PathSegment.Key k))
                    |> inOrder
            // Phase 639 — a tuple's components and a keyed map's values may be objects; a set's elements
            // and a keyed map's keys are orderable, so never one.
            | WireForm.Tuple components, JArr xs when List.length xs = List.length components ->
                return!
                    List.zip components xs
                    |> List.mapi (fun i (c, x) () -> strictValue idl c x |> beneath (PathSegment.Index i))
                    |> inOrder
            | WireForm.KeyedMap(_, vt), JArr xs ->
                return!
                    xs
                    |> List.indexed
                    |> List.choose (fun (i, x) ->
                        match x with
                        | JArr [ _; v ] ->
                            Some(fun () ->
                                strictValue idl vt v
                                |> beneath (PathSegment.Index 1)
                                |> beneath (PathSegment.Index i))
                        | _ -> None)
                    |> inOrder
            | _ -> return Ok()
        }

    /// A tagged object's members, against the case its discriminator names; an unknown tag is the
    /// walk's to refuse.
    and private strictTagged
        (idl: Idl)
        (cases: (string * IdlField list) list)
        (extra: string list)
        (j: JVal)
        (fs: (string * JVal) list)
        : Step<Result<unit, DecodeError>> =
        match Decoder.tryMember idl.Wire.Discriminator j with
        | Some(JStr tag) ->
            match cases |> List.tryFind (fun (t, _) -> t = tag) with
            | Some(_, fields) -> strictObject idl (idl.Wire.Discriminator :: extra) fields j fs
            | None -> Step.ret (Ok())
        | _ -> Step.ret (Ok())

    /// One object: its members against the roster, then each meaningful field's value, in declared
    /// order.
    and private strictObject
        (idl: Idl)
        (extra: string list)
        (fields: IdlField list)
        (j: JVal)
        (fs: (string * JVal) list)
        : Step<Result<unit, DecodeError>> =
        match Decoder.members (WireForm.roster idl extra fields) j with
        | Error e -> Step.ret (Error e)
        | Ok() -> strictFields idl fields fs

    /// Each meaningful field's value, in declared order — an inline declaration's members read from
    /// the same object (Phase 474), a presence-keyed union's from the case its reading picks.
    and private strictFields
        (idl: Idl)
        (fields: IdlField list)
        (fs: (string * JVal) list)
        : Step<Result<unit, DecodeError>> =
        fields
        |> List.filter (fun f -> f.Opt <> HostOnly)
        |> List.map (fun f () ->
            match WireForm.inlineRecord idl f.Type, WireForm.keyedUnion idl f.Type with
            | Some r, _ -> strictFields idl (WireForm.instantiatedFields r) fs
            | _, Some(u, keyed) -> strictKeyed idl u keyed fs
            | None, None ->
                // At the spelling it was read under, as every refusal inside a member is
                // (Phase 723, D288).
                match WireForm.readMember idl fields f fs with
                | Some(spelt, v) -> strictValue idl f.Type v |> beneath (PathSegment.Key spelt)
                | None -> Step.ret (Ok()))
        |> inOrder

    /// A presence-keyed union's members on its holder's object: the case the reading picks, its own
    /// fields, then each member it synthesises at that member's declared type. Phase 745 — a synthesised
    /// member is read in value space ([[decodeKeyed]]), so an undeclared member inside it is this walk's
    /// to refuse, as it is inside any declared object.
    and private strictKeyed
        (idl: Idl)
        (u: IdlUnion)
        (keyed: KeyedCase list)
        (fs: (string * JVal) list)
        : Step<Result<unit, DecodeError>> =
        match WireForm.pickKeyed u keyed fs with
        | KeyedPick.Picked(c, k) ->
            (fun () -> strictFields idl c.Fields fs)
            :: (k.Synthesised
                |> List.map (fun (name, _) () ->
                    match fs |> List.tryFind (fun (n, _) -> n = name), WireForm.synthesisedField u name with
                    | Some(_, j), Some f -> strictValue idl f.Type j |> beneath (PathSegment.Key name)
                    | _ -> Step.ret (Ok())))
            |> inOrder
        | _ -> Step.ret (Ok())

    /// [[valueDetailed]] under the STRICT-MEMBERS reading (Phase 550): an object the vocabulary
    /// declares that carries a member its declaration does not name is refused `UndeclaredMember` at
    /// that member, before anything else is read; a document without one decodes exactly as
    /// [[valueDetailed]] decodes it.
    let valueStrictDetailed (idl: Idl) (t: IdlType) (j: JVal) : Result<IdlValue, DecodeError> =
        Step.run (strictValue idl t j)
        |> Result.bind (fun () -> Step.run (decodeValue idl t j))

    /// [[decodeDetailed]] under the STRICT-MEMBERS reading (Phase 550) — see [[valueStrictDetailed]].
    let decodeStrictDetailed (idl: Idl) (json: string) : Result<IdlValue, DecodeError> =
        parsed json |> Result.bind (valueStrictDetailed idl TNode)


    /// Decode one parsed JSON value at a declared type, answering a typed refusal (Phase 310): its
    /// code, its path from `j`, what the position expected, and [[value]]'s sentence.
    let valueDetailed (idl: Idl) (t: IdlType) (j: JVal) : Result<IdlValue, DecodeError> = Step.run (decodeValue idl t j)

    /// [[decode]] answering a typed refusal (Phase 310) — the path runs through the vocabulary
    /// from the node's root.
    let decodeDetailed (idl: Idl) (json: string) : Result<IdlValue, DecodeError> =
        parsed json |> Result.bind (decodeNode idl >> Step.run)

    /// [[decodeOp]] answering a typed refusal (Phase 310).
    let decodeOpDetailed (idl: Idl) (json: string) : Result<IdlValue, DecodeError> =
        parsed json |> Result.bind (decodeValue idl TOp >> Step.run)

    /// Decode one parsed JSON value at a declared type (Phase 252) — the per-slot face of
    /// [[decode]], for a caller holding a value rather than a node: a hosted slot's JSON
    /// read through its declared wire form, for instance. The sentence of [[valueDetailed]]'s
    /// refusal.
    let value (idl: Idl) (t: IdlType) (j: JVal) : Result<IdlValue, string> =
        valueDetailed idl t j |> Result.mapError DecodeError.describe

    /// Decode canonical wire JSON to an authored `IdlValue`, driven by the IDL. The sentence of
    /// [[decodeDetailed]]'s refusal.
    let decode (idl: Idl) (json: string) : Result<IdlValue, string> =
        decodeDetailed idl json |> Result.mapError DecodeError.describe

    /// Decode canonical wire JSON as a TREE OP (fuaran#703) — the symmetric partner
    /// of [[Encode.encodeOp]], and the wire's second root. The sentence of
    /// [[decodeOpDetailed]]'s refusal.
    let decodeOp (idl: Idl) (json: string) : Result<IdlValue, string> =
        decodeOpDetailed idl json |> Result.mapError DecodeError.describe
