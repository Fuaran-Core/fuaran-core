namespace Fuaran.Core

/// A recorded non-deterministic effect value at a session boundary (Phase 27). The op-stream's
/// hash chain proves the *shape* of a stream was not altered, but replay of an impure effect
/// re-reads the live source — so a clock read / RNG draw / network or tool response evaluated
/// during a session is not reproducible from the file. An `EffectCapture` closes that gap: it
/// records the realized value at the boundary so replay feeds it back instead of re-evaluating,
/// hash-chained exactly like an `OpRecord` so a tampered capture fails `verifyCaptures`.
///
/// `Seq` is the capture's index in its own append-only chain; `Eff` is a stable effect-identity
/// key (which boundary — so the seed-injection helper can find a capture); `Determinism` is the
/// `Fuaran.Core.Function` determinism tag *label* (`"clock"`, `"clock+random"`, … — the member
/// factors in canonical order joined by `+`) — this layer sits below `Function` and stays
/// FSharp.Core-only, so it keys on the label, not the set (a consumer threads
/// `Effect.determinismTag` in). `Value` is the realized value through the domain `Codec` (raw wire
/// JSON, embedded verbatim like an op payload), so the journal round-trips byte-for-byte. A
/// `Deterministic` effect emits no capture, so the determinism label is always a non-deterministic
/// label: one or more factors.
type EffectCapture =
    {
        /// Zero-based position in the capture chain, independent of any op stream's `Seq`.
        Seq: int
        /// The effect's identity. Replay consumes captures in order and refuses one whose `Eff` is not
        /// the effect requested, so it tells apart exactly what this text does. For an invocation of a seam
        /// it is the pre-image (`Capability.invocationPreimage`, `Query.invocationPreimage`,
        /// `Query.invocationPreimagePage`), never the invocation KEY: a key ends in a 32-bit hash, and a
        /// second invocation with one key would be answered with the first one's value (Phase 825).
        Eff: string
        /// The determinism label the value was captured under — never `deterministic`, which captures
        /// nothing. Strict replay compares it exactly with the label requested.
        Determinism: string
        /// The realized value as the domain codec encoded it: raw JSON, embedded and hashed verbatim.
        Value: string
        /// The previous capture's `Hash`, or the config's `Genesis` on the first capture.
        PrevHash: string
        /// `hashFn PrevHash` over the `{capture, seq, eff, det, value}` payload; a capture whose fields
        /// were edited no longer recomputes to it (`verifyCaptures`).
        Hash: string
    }

/// A signed checkpoint over a chain head (fuaran#320). `Head` is the hash being attested — a chain
/// `Hash` at a commit / publish boundary. The hash-chain already attests the *whole prefix* (each
/// `Hash` folds in its `PrevHash`), so signing the head is O(commits), not O(ops): one signature
/// covers every op up to that point. `KeyId` names the signing key; `Signature` is the host's
/// opaque attestation token (hex / base64). Verification re-checks the signature against the head —
/// Core owns the *seam*, the host owns the crypto.
type Attestation =
    {
        /// The chain head that was signed — `OpStream.head` of the stream at the time — which covers
        /// every record up to it.
        Head: string
        /// The signing key's name. Opaque to Core: only the `IAttestationSink` interprets it.
        KeyId: string
        /// The host's signature token. Core never inspects it; only the sink's `Verify` does.
        Signature: string
    }

/// An attestation with the two names its subject was computed under (Phase 765; DECISIONS.md D326): the
/// encoding's, as `EncodingProfile.name` writes it, and the chain hash's, as `ChainHash.name` does. Every
/// attestation Core mints is one of these. A host persists the two names beside the attestation's own members,
/// so a reader that did not write the chain can tell which rule and which hash to recompute the subject by.
///
/// The names are not inside the signature. Nothing is trusted on their word: a named verification recomputes the
/// signed chain's tip under them, so a record whose names were changed or removed is refused.
type NamedAttestation =
    {
        /// What the sink signed.
        Attestation: Attestation
        /// The encoding's name. `None`, in a record made before `0.50.0`, reads as `v2` for good.
        Encoding: string option
        /// The chain hash's name. `None`, in a record made before `0.50.0`, reads as `fnv1a-32`, the default
        /// hash then.
        ChainHash: string option
    }

/// Why an attestation or a descriptor was not minted (Phase 765).
[<RequireQualifiedAccess>]
type AttestRefusal =
    /// The chain hash named is `fnv1a-32`, under which a signed head or a seal binds nothing: a chain that lands
    /// on it is found in under a second (DECISIONS.md D302.1).
    | LegacyChainHash of chainHash: string
    /// What was to be signed does not recompute under the names given. The chain was written under another
    /// encoding or another hash; a host's own `HashFn` has no name, so an attestation over it is refused here.
    | NotUnderNames of encoding: string * chainHash: string

/// The cryptographic-attestation seam (fuaran#320), following the default-no-op portability-interface
/// pattern (mirrors `IFuaranTelemetrySink` et al.). Core stays FSharp.Core-only + Fable-clean: the
/// interface compiles under Fable, while the real KMS / HSM signing lives host-side behind it.
/// `Sign` attests a chain head at a commit / publish boundary; `Verify` re-checks an attestation
/// against a head. Signing is **opt-in, never mandatory** — the default `Attestation.noAttestation`
/// signs nothing, so the un-attested path behaves exactly as before.
type IAttestationSink =
    /// Attest a chain head. Returns `Some` signed `Attestation`, or `None` for the no-op sink.
    abstract member Sign: head: string -> Attestation option
    /// Re-verify an attestation against the head it claims to cover. `false` if the signature does
    /// not check out (or for the no-op sink, which never issued one).
    abstract member Verify: attestation: Attestation -> head: string -> bool

/// What a signed claim over a segment of a chain is ABOUT (Phase 491) — the claim an
/// `AttestationDescriptor` seals at the segment's anchor. Every field is op-agnostic: the stream the
/// segment belongs to, where it ends, who vouches for it, under which algorithm and key, when, and
/// the evidence verdicts it carries. Where it STARTS is the descriptor's `Anchor`, so the segment a
/// claim covers is the records at sequences `Anchor.Seq .. Head.Seq - 1`.
type AttestationClaim =
    {
        /// The stream the segment belongs to. A chain's pre-image does not name its stream, so the
        /// claim does: an attested segment cannot be relabelled into another stream.
        StreamId: string
        /// The segment's tip (`ChainShape.tip`): `Seq` one past its last record and `PrevHash` that
        /// record's hash — the head the claim attests. At the anchor itself for an empty segment.
        Head: Anchor
        /// The party vouching for the segment — Phase 311's subject, bound into the seal.
        Party: Actor
        /// The registered id of the signature algorithm the attestation is made under. Opaque to
        /// Core: a verifier dispatches on it.
        Algorithm: string
        /// When the party signed, in whole seconds since the Unix epoch, as the signer asserts it.
        /// Core reads no clock: the signer supplies it.
        SignedAt: int64
        /// The signing key's name — where a verifier finds the verifying key. An attestation of the
        /// descriptor is accepted only under this key (`Attestation.verifyDescriptor`).
        KeyId: string
        /// The evidence the claim carries: each a claim id and its verdict, in the signer's order.
        /// Opaque to Core, and bound into the seal as it stands.
        Evidence: (string * string) list
    }

/// An attestation descriptor (Phase 491; DECISIONS.md D187.7): the claim sealed at the anchor of the
/// segment it covers, by the one seal rule a snapshot and a DAG checkpoint are sealed by. A domain
/// builds the claim, seals it (`AttestationDescriptor.seal`), and has the seal signed
/// (`Attestation.ofDescriptor`); a verifier recomputes the seal, walks the segment from the anchor,
/// and checks the head and the range (`AttestationDescriptor.firstFault`) before the signature
/// (`Attestation.verifyDescriptor`). It is always sealed `Strict`: the seal covers the whole claim.
type AttestationDescriptor = Sealed<AttestationClaim>

/// Why a descriptor does not describe the segment it is offered (Phase 491), in the order the checks
/// run: the mode, the seal, the segment's chain, its range, its head.
[<RequireQualifiedAccess>]
type DescriptorFault =
    /// The descriptor is not sealed `Strict`, so its seal would not cover its claim.
    | NotStrict
    /// The seal does not recompute over the claim (`SnapshotBreak.SnapshotHash`, the segment not
    /// walked), or the segment does not walk from the descriptor's anchor (`SnapshotBreak.Tail`,
    /// indexed by position in the segment).
    | Broken of SnapshotBreak
    /// The segment ends at another sequence than the claim's head: `claimed` is `Head.Seq`, `actual`
    /// the segment's tip.
    | RangeMismatch of claimed: int * actual: int
    /// The segment's last hash is not the head the claim attests.
    | HeadMismatch of claimed: string * actual: string

/// Why an attestation of a descriptor was refused (Phase 491, `Attestation.verifyDescriptor`), in the
/// order the checks run: the descriptor, what was signed, the key, the signature.
[<RequireQualifiedAccess>]
type AttestationFault =
    /// The descriptor does not describe the segment.
    | Descriptor of DescriptorFault
    /// The attestation signs another value than the descriptor's seal.
    | NotThisSeal of signed: string * seal: string
    /// The attestation was made under another key than the claim names.
    | KeyMismatch of claimed: string * signedBy: string
    /// The sink does not accept the signature over the seal.
    | SignatureRefused

/// Why a named attestation was refused (Phase 765), in the order the checks run: the names, the chain, what was
/// signed, the signature.
[<RequireQualifiedAccess>]
type NamedAttestationFault =
    /// The record names an encoding this version does not know.
    | UnknownEncoding of name: string
    /// The record names a chain hash this version does not know.
    | UnknownChainHash of name: string
    /// The record names `fnv1a-32`, or names no chain hash and so reads as it. Only a verb whose name ends in
    /// `AcceptingLegacyHash` reads such a record (DECISIONS.md D302.1).
    | LegacyChainHash of name: string
    /// The chain's last record, or the DAG's node, does not recompute under the names: it was written under
    /// another encoding or another hash.
    | NotUnderNames of encoding: string * chainHash: string
    /// The attestation signs another subject than this party's over this head.
    | NotThisSubject of signed: string * subject: string
    /// The descriptor's own refusal, as `Attestation.verifyDescriptor` names it.
    | Descriptor of AttestationFault
    /// The sink does not accept the signature over the subject.
    | SignatureRefused

/// Why STRICT replay refused a request (Phase 301, `EffectCapture.replayEffectStrict`). The lenient
/// `replayEffect` falls back to the live source when the journal is exhausted, so a journal whose
/// tail was cut off still replays — with live values leaking in and no signal. The strict form names
/// every way the journal can fail to answer, and evaluates the live source only for the
/// `deterministic` label, which never journals.
[<RequireQualifiedAccess>]
type CaptureReplayFault =
    /// The journal holds nothing more and a non-deterministic effect asked: replay ran past the end of
    /// what was recorded — a truncated journal, or a session doing more than the recorded one did.
    | Exhausted of eff: string
    /// The next capture is for another effect identity (the Phase 40 guard, typed): the effect
    /// requested, and the one the capture records.
    | IdentityMismatch of requested: string * recorded: string
    /// The next capture was journalled under another determinism label: the label requested, and the
    /// one recorded. Compared exactly, case included.
    | LabelMismatch of requested: string * recorded: string
    /// The requested label is not a canonical determinism label — `deterministic`, or one or more of
    /// `clock`, `random`, `network` in that order joined by `+` — compared exactly, case included, so
    /// `Deterministic` or `Clock` is refused rather than read as some other label.
    | LabelNotCanonical of label: string
    /// The captured value did not decode: the domain codec's reason.
    | Undecodable of reason: string

/// Where a keyed capture stands in its two phases (Phase 318). An invocation is ATTEMPTED before its
/// body runs, and SETTLED — `Completed` with the value or `Refused` with the reason — when the body
/// answers, which for an asynchronous body is later than the attempt and may be never.
[<RequireQualifiedAccess>]
type CapturePhase =
    /// The invocation was about to run its body. The capture's value is the invocation's identity.
    | Attempted
    /// The body answered a value; the capture's value is the domain codec's encoding of it.
    | Completed
    /// The body answered a failure; the capture's value is the reason, as a JSON string.
    | Refused

/// One record of the KEYED capture journal (Phase 318) — the journal a seam writes when it captures
/// an invocation under its invocation key rather than at its position. `Key` is the invocation key
/// (`Capability.invocationKey`, `Query.invocationKey`, `Query.invocationKeyPage`); `Occurrence` is
/// which invocation under that key this is, counting from 0 in the order the attempts were journalled,
/// so a session that makes the same call twice has two attempts and replays both. The key FINDS an
/// attempt and does not decide whose it is: the attempt's `Value` carries the invocation's identity
/// (Phase 825, DECISIONS.md D325), and replay compares it. Chained exactly as `EffectCapture` is: `Hash`
/// is the hash of `PrevHash` and the record's pre-image.
type KeyedCapture =
    {
        /// Zero-based position in this journal's chain.
        Seq: int
        /// The invocation key the record is about. Replay finds an invocation by it, never by position.
        Key: string
        /// Which invocation under `Key`: 0 for the first attempt journalled under it, 1 for the second.
        Occurrence: int
        /// The determinism label the invocation was journalled under — never `deterministic`.
        Determinism: string
        /// The phase this record moves the invocation into.
        Phase: CapturePhase
        /// Raw JSON: for an attempt, the invocation's identity as a JSON string (the SHA-256 of its
        /// pre-image, 64 lowercase hex digits), or `null` in a record written before `0.50.0`, which
        /// carries none; the encoded value for a completion; the reason as a JSON string for a refusal.
        Value: string
        /// The previous record's `Hash`, or the genesis on the first record.
        PrevHash: string
        /// `hashFn PrevHash` over the `{capture:"keyed", seq, key, occ, det, phase, value}` pre-image.
        Hash: string
    }

/// What capturing one invocation answered (Phase 391; a positional triple before `0.37.0`):
/// `KeyedCapture.captureEffectKeyed`'s result.
type CapturedEffect<'v> =
    {
        /// What the effect answered: `None` while it has not settled — the attempt then stays open.
        Answer: Result<'v, string> option
        /// The invocation's occurrence under its key — what `settleEffectKeyed` settles an open
        /// attempt with later. `0`, and nothing journalled, for a `deterministic` label.
        Occurrence: int
        /// The journal with the attempt, and its settlement when the effect answered.
        Journal: KeyedCapture list
    }

/// Why the keyed capture journal refused a request (Phase 318). Each verb names the cases it can
/// raise: `settleEffectKeyed` the last two, `replayEffectKeyed` the first six, `checkInvocation`
/// `IdentityMismatch`, `Undecodable` and `NotAttempted`.
[<RequireQualifiedAccess>]
type KeyedCaptureFault =
    /// Replay asked for a key the journal holds no record of at all — the invocation was never
    /// captured, so there is nothing to answer it with and the live source is not consulted.
    | NoCapture of key: string
    /// Replay asked for more invocations under `key` than were attempted: `recorded` attempts were
    /// journalled under it and every one has been replayed.
    | Exhausted of key: string * recorded: int
    /// The attempt was journalled under another determinism label: the label requested, and the one
    /// recorded. Compared exactly.
    | LabelMismatch of key: string * requested: string * recorded: string
    /// The attempt is another invocation's, whose key is this one's (Phase 825): the identity
    /// requested, and the one recorded, each the SHA-256 of an invocation's pre-image.
    | IdentityMismatch of key: string * requested: string * recorded: string
    /// The requested label is not a canonical determinism label (`EffectCapture.isDeterminismLabel`).
    | LabelNotCanonical of label: string
    /// The completed value did not decode: the domain codec's reason. Or a recorded refusal's reason, or
    /// an attempt's identity, is not a JSON string.
    | Undecodable of reason: string
    /// Settling named an invocation the journal holds no attempt for.
    | NotAttempted of key: string * occurrence: int
    /// Settling named an invocation that was already settled; an invocation settles once.
    | AlreadySettled of key: string * occurrence: int

/// Why `KeyedCapture.rehash` refused to carry a journal to another encoding (Phase 761), in the order the
/// checks run: the chain, then the pairing. Nothing is re-minted on either.
[<RequireQualifiedAccess>]
type KeyedRehashFault =
    /// The source's chain does not verify under the config it was said to be written under: its first break.
    | Unverified of ChainBreak
    /// The source's chain is intact and its attempts and settlements do not pair: the first record, by its
    /// `Seq`, that is an attempt out of its key's order or under the `deterministic` label, or a settlement
    /// with no attempt before it, with another label than its attempt's, or of an invocation already settled.
    | Unpaired of seq: int * key: string * occurrence: int

/// The positional determinism-capture journal (Phase 27; the public module itself since Phase 516):
/// journal an effect's value at its POSITION, replay it back in record order, and verify, write and read
/// the journal. Each verb that hashes takes the config and hash the journal is chained under — the
/// config's genesis seeds it and its `Quote` spells the tags.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module EffectCapture =

    /// The determinism label below which an effect needs no capture — the `Deterministic` tag.
    /// `Fuaran.Core.Function`'s `Effect.determinismTag` projects `Deterministic` to exactly this
    /// string; the capture seam keys on the label rather than referencing the DU (this layer sits
    /// below `Function` and stays FSharp.Core-only). A non-deterministic label names one or more of
    /// `clock`, `random`, `network`, in that order, joined by `+` (`"clock"`, `"clock+random"`).
    [<Literal>]
    let deterministicTag = "deterministic"

    /// The hash payload binding a capture to its chain — `{capture, seq, eff, det, value}`. The
    /// `value` is embedded as raw JSON (the domain `Codec` output), so it joins the chain hash
    /// byte-for-byte exactly as an op payload does.
    let private capturePayload
        (quote: string -> string)
        (seq: int)
        (eff: string)
        (det: string)
        (value: string)
        : string =
        "{\"capture\":true,\"seq\":"
        + string seq
        + ",\"eff\":"
        + quote eff
        + ",\"det\":"
        + quote det
        + ",\"value\":"
        + value
        + "}"

    /// The positional capture's shape under `cfg`'s spelling (Phase 530; the spelling the config's since
    /// Phase 516): the chain verbs' instance for the journal.
    let private captureShape (cfg: StreamConfig) : ChainShape<EffectCapture> =
        { SeqOf = fun c -> c.Seq
          PrevOf = fun c -> c.PrevHash
          HashOf = fun c -> c.Hash
          PayloadOf = fun c -> capturePayload cfg.Quote c.Seq c.Eff c.Determinism c.Value
          Link = fun c prev hash -> { c with PrevHash = prev; Hash = hash } }

    /// The record seam (Phase 27). Evaluate `effect` once; for a non-`Deterministic` tag, journal
    /// the realized value (encoded via the domain `Codec`) into the hash-chained capture log and
    /// return `(value, extended-log)`; for `deterministicTag` it is pass-through — the value is
    /// returned and nothing is captured (a deterministic effect is reproducible from its inputs).
    /// `encode` is a per-call parameter (GP2 — no new witness field), so one log can hold captures
    /// of heterogeneous value types side by side. `Eff` identifies the boundary for the
    /// seed-injection helper. A host capturing a seam's invocation threads its PRE-IMAGE as `eff`, not
    /// its key (`EffectCapture.Eff` says why), and so has the binding the keyed journal has. The
    /// pre-image spells the arguments, so they are in the journal; a journal recorded with the key as
    /// `eff` replays with the key.
    let captureEffect
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'v -> string)
        (det: string)
        (eff: string)
        (effect: unit -> 'v)
        (captures: EffectCapture list)
        : 'v * EffectCapture list =
        let v = effect ()

        if det = deterministicTag then
            v, captures
        else
            let value = encode v

            v,
            ChainShape.append
                (captureShape cfg)
                hashFn
                (Anchor.genesis cfg)
                (fun seq ->
                    { Seq = seq
                      Eff = eff
                      Determinism = det
                      Value = value
                      PrevHash = ""
                      Hash = "" })
                captures

    /// The replay seam (Phase 27). For a non-`Deterministic` tag, return the next recorded value
    /// (decoded via the domain `Codec`) instead of re-evaluating the live source, and advance the
    /// remaining capture log — so `replay(record(session)) == session` for clock / random /
    /// network effects. Absent a capture (legacy / exhausted journal), fall back to live
    /// evaluation. A `deterministicTag` effect re-evaluates and consumes nothing (it is already
    /// reproducible). A driver folds this over its effect sequence, threading the remaining log.
    let replayEffect
        (decode: string -> Result<'v, string>)
        (eff: string)
        (det: string)
        (effect: unit -> 'v)
        (captures: EffectCapture list)
        : Result<'v * EffectCapture list, string> =
        if det = deterministicTag then
            Ok(effect (), captures)
        else
            match captures with
            // Guard the head capture's identity (Phase 40). Replay consumes the journal positionally
            // in record order; previously the requesting effect identity was ignored, so a replay in a
            // *different* identity order silently received another effect's captured value. A head
            // whose `Eff` ≠ the requesting `eff` is now a named error, not a wrong value.
            | c :: _ when c.Eff <> eff ->
                Error(
                    "replayEffect: effect-identity mismatch — the next capture is for '"
                    + c.Eff
                    + "' but '"
                    + eff
                    + "' was requested (replay must consume captures in record order)"
                )
            | c :: rest -> decode c.Value |> Result.map (fun v -> v, rest)
            | [] -> Ok(effect (), [])

    /// The factors of a non-deterministic label, in canonical order. A DELIBERATE COPY of the
    /// vocabulary `Fuaran.Core.Function`'s `Effect.determinismTag` renders (this package sits below
    /// `Function` and cannot reference it); `OpStreamTests` holds the two equal over a label corpus.
    let private labelFactors = [ "clock"; "random"; "network" ]

    /// Is `det` a canonical determinism label (Phase 301)? `deterministicTag`, or one or more of
    /// `clock`, `random`, `network` in that order joined by `+` — compared exactly, case included —
    /// the vocabulary `Fuaran.Core.Function`'s `Effect.determinismTag` renders.
    let isDeterminismLabel (det: string) : bool =
        if det = deterministicTag then
            true
        else
            let parts = det.Split('+') |> Array.toList

            let rec ordered (from: int) =
                function
                | [] -> true
                | (p: string) :: rest ->
                    match List.tryFindIndex (fun f -> f = p) labelFactors with
                    | Some i when i >= from -> ordered (i + 1) rest
                    | _ -> false

            ordered 0 parts

    /// STRICT replay (Phase 301): `replayEffect` with every silent fallback a typed refusal. A label
    /// that is not canonical is `LabelNotCanonical`; the `deterministicTag` label re-evaluates `effect`
    /// and consumes nothing, as `replayEffect` does; any other label is answered from the journal ONLY
    /// — an exhausted journal is `Exhausted` (never the live source), the next capture for another
    /// effect `IdentityMismatch`, one journalled under another label `LabelMismatch`, a value the codec
    /// refuses `Undecodable`. Over a complete journal it answers exactly what `replayEffect` answers.
    /// A journal cut short where the session stops early is not reached by replay at all: anchor its
    /// head (`captureHead`, recorded in the op stream or signed by an `IAttestationSink`) and check it
    /// with `verifyCapturesAt`.
    let replayEffectStrict
        (decode: string -> Result<'v, string>)
        (eff: string)
        (det: string)
        (effect: unit -> 'v)
        (captures: EffectCapture list)
        : Result<'v * EffectCapture list, CaptureReplayFault> =
        if not (isDeterminismLabel det) then
            Error(CaptureReplayFault.LabelNotCanonical det)
        elif det = deterministicTag then
            Ok(effect (), captures)
        else
            match captures with
            | [] -> Error(CaptureReplayFault.Exhausted eff)
            | c :: _ when c.Eff <> eff -> Error(CaptureReplayFault.IdentityMismatch(eff, c.Eff))
            | c :: _ when c.Determinism <> det -> Error(CaptureReplayFault.LabelMismatch(det, c.Determinism))
            | c :: rest ->
                match decode c.Value with
                | Ok v -> Ok(v, rest)
                | Error reason -> Error(CaptureReplayFault.Undecodable reason)

    /// The head of a capture journal under `cfg` (Phase 301) — the last capture's `Hash`, or
    /// `cfg.Genesis` for an empty journal. The chain binds every capture's sequence, so the head
    /// fixes the journal's LENGTH: a journal with its tail cut off has a different head.
    let captureHead (cfg: StreamConfig) (captures: EffectCapture list) : string =
        match List.tryLast captures with
        | Some c -> c.Hash
        | None -> cfg.Genesis

    /// The seed-injection helper (Phase 27) — surface the recorded value of the first capture for
    /// an effect identity. An effect that reads non-determinism *internally* (a seeded RNG whose
    /// individual draws are not captured) records its seed as the capture value; a well-behaved
    /// consumer reseeds from this so the internal trajectory replays automatically rather than by
    /// discipline. `None` when the journal holds no capture for `eff`.
    let capturedSeed (eff: string) (captures: EffectCapture list) : string option =
        captures |> List.tryPick (fun c -> if c.Eff = eff then Some c.Value else None)

    /// `firstCaptureBreak` from `cfg.Genesis` (Phase 296) — the capture chain's genesis read from the
    /// config rather than hard-wired `""`, through the one chain walker. Only `cfg.Genesis` is read: a
    /// capture's pre-image is the capture format, not the op payload.
    let firstCaptureBreak (cfg: StreamConfig) (hashFn: HashFn) (captures: EffectCapture list) : ChainBreak option =
        ChainShape.walk (captureShape cfg) hashFn (Anchor.genesis cfg) captures

    /// Recompute the capture chain and confirm every link — the capture analogue of `verifyChain`.
    /// A tampered captured value (or a reordered / dropped capture) fails this, so a recorded
    /// effect value is tamper-evident exactly like an op.
    let verifyCaptures (cfg: StreamConfig) (hashFn: HashFn) (captures: EffectCapture list) : bool =
        firstCaptureBreak cfg hashFn captures |> Option.isNone

    /// `verifyCaptures` against an ANCHORED head (Phase 301), under `cfg`: the chain is intact and its
    /// head is `head` — the value a host recorded when the session closed. A journal truncated at the
    /// tail still verifies on its own; against its anchor it does not.
    let verifyCapturesAt (cfg: StreamConfig) (hashFn: HashFn) (head: string) (captures: EffectCapture list) : bool =
        verifyCaptures cfg hashFn captures && captureHead cfg captures = head

    /// Re-mint a capture log from one config to another (Phase 360): verify it under `fromCfg`
    /// (`firstCaptureBreak`; a break is `Error`), then re-derive every `PrevHash` / `Hash` with
    /// the tags spelled as `toCfg` spells them, from `toCfg.Genesis`. The values are carried byte for byte;
    /// the result verifies under `toCfg`.
    let rehashCaptures
        (fromCfg: StreamConfig)
        (toCfg: StreamConfig)
        (hashFn: HashFn)
        (captures: EffectCapture list)
        : Result<EffectCapture list, ChainBreak> =
        ChainShape.rehash
            (captureShape fromCfg)
            hashFn
            (captureShape toCfg)
            hashFn
            (Anchor.genesis fromCfg)
            toCfg.Genesis
            id
            captures

    /// The capture line: the chained line (`linked`) over the capture's payload with `value` embedded.
    let private captureLine (c: EffectCapture) (value: string) : string =
        Jsonl.linked (capturePayload Jsonl.quote c.Seq c.Eff c.Determinism value) c.PrevHash c.Hash

    /// One JSON object per line for a capture log — the `value` field embedded as raw JSON (the
    /// domain `Codec` output), so a round-trip preserves it byte-for-byte. Lets a recorded session
    /// persist its captures alongside its ops, so "replay exactly what happened" holds *from the
    /// file*.
    let toJsonl (captures: EffectCapture list) : string =
        captures |> List.map (fun c -> captureLine c c.Value) |> String.concat "\n"

    /// `EffectCapture.toJsonl` that refuses a captured value the reader cannot read back (Phase 301) — the
    /// `Jsonl.checkRaw` check over each `Value` (member `value`), and since Phase 473 over the `eff`,
    /// `det`, `prevHash` and `hash` strings it quotes, by member. A capture's value is hashed raw, so
    /// a value with a line break or whitespace either side read back changed and failed
    /// `verifyCaptures`. On `Ok` the text is `EffectCapture.toJsonl`'s, byte for byte.
    let tryToJsonl (captures: EffectCapture list) : Result<string, JsonlWriteFault> =
        Jsonl.checkedLines
            "value"
            (fun (c: EffectCapture) ->
                [ "eff", Jsonl.jstr c.Eff
                  "det", Jsonl.jstr c.Determinism
                  "value", c.Value
                  "prevHash", Jsonl.jstr c.PrevHash
                  "hash", Jsonl.jstr c.Hash ])
            captureLine
            captures

    /// Parse a capture log back from JSONL (Phase 27) — the `value` raw span is preserved
    /// byte-for-byte (the domain decoder receives exactly what `Codec` produced), so a round-trip
    /// is identical and the chain still `verifyCaptures`. Uses the same self-contained, Fable-clean
    /// line scanner as `fromJsonl`; a malformed line is a named `Error`, never an exception.
    let ofJsonl (text: string) : Result<EffectCapture list, JsonlFault> =
        text
        |> Jsonl.scanRecords (fun l ->
            Jsonl.linkedOf l (fun _ ->
                Jsonl.stringField "eff" l
                |> Jsonl.bindR (fun eff ->
                    Jsonl.stringField "det" l
                    |> Jsonl.bindR (fun det -> Jsonl.rawField "value" l |> Result.map (fun value -> eff, det, value))))
            |> Result.map (fun (seq, (eff, det, value), prevHash, hash) ->
                { Seq = seq
                  Eff = eff
                  Determinism = det
                  Value = value
                  PrevHash = prevHash
                  Hash = hash }))

/// The keyed capture journal (Phase 318; its JSONL since Phase 530; the public module itself since Phase
/// 516): journal an invocation under its INVOCATION KEY in two phases, settle it, replay it by key, and
/// verify, write and read the journal. Each verb that hashes takes the config and hash the journal is
/// chained under. One line per record, the chained line over the record's hash payload —
/// `{"capture":"keyed","seq":…,"key":…,"occ":…,"det":…,"phase":…,"value":…,"prevHash":…,"hash":…}` — so
/// the bytes a line carries are the bytes its canonical hash covers, and a journal read back verifies
/// (`KeyedCapture.verifyKeyedCaptures`) exactly as the one written.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module KeyedCapture =

    let private phaseTag (p: CapturePhase) : string =
        match p with
        | CapturePhase.Attempted -> "attempted"
        | CapturePhase.Completed -> "completed"
        | CapturePhase.Refused -> "refused"

    /// The keyed record's hash pre-image. The tag `"keyed"` keeps it disjoint from a positional
    /// capture's (`"capture":true`), so a record of one journal never verifies in the other.
    let private keyedPayload
        (quote: string -> string)
        (seq: int)
        (key: string)
        (occ: int)
        (det: string)
        (phase: CapturePhase)
        (value: string)
        : string =
        "{\"capture\":\"keyed\",\"seq\":"
        + string seq
        + ",\"key\":"
        + quote key
        + ",\"occ\":"
        + string occ
        + ",\"det\":"
        + quote det
        + ",\"phase\":"
        + quote (phaseTag phase)
        + ",\"value\":"
        + value
        + "}"

    /// The keyed record's shape under `cfg`'s spelling (Phase 530; the config's since Phase 516): the
    /// chain verbs' instance for the keyed journal.
    let private keyedShape (cfg: StreamConfig) : ChainShape<KeyedCapture> =
        { SeqOf = fun c -> c.Seq
          PrevOf = fun c -> c.PrevHash
          HashOf = fun c -> c.Hash
          PayloadOf = fun c -> keyedPayload cfg.Quote c.Seq c.Key c.Occurrence c.Determinism c.Phase c.Value
          Link = fun c prev hash -> { c with PrevHash = prev; Hash = hash } }

    /// Append one keyed record at the journal's tip.
    let private appendKeyed
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (key: string)
        (occ: int)
        (det: string)
        (phase: CapturePhase)
        (value: string)
        (captures: KeyedCapture list)
        : KeyedCapture list =
        ChainShape.append
            (keyedShape cfg)
            hashFn
            (Anchor.genesis cfg)
            (fun seq ->
                { Seq = seq
                  Key = key
                  Occurrence = occ
                  Determinism = det
                  Phase = phase
                  Value = value
                  PrevHash = ""
                  Hash = "" })
            captures

    /// How many attempts the journal holds under `key`.
    let private attemptsOf (key: string) (captures: KeyedCapture list) : int =
        captures
        |> List.filter (fun c -> c.Key = key && c.Phase = CapturePhase.Attempted)
        |> List.length

    /// The attempt journalled under `key` at `occurrence`.
    let private attemptAt (key: string) (occurrence: int) (captures: KeyedCapture list) : KeyedCapture option =
        captures
        |> List.tryFind (fun c -> c.Key = key && c.Occurrence = occurrence && c.Phase = CapturePhase.Attempted)

    /// The settlement journalled under `key` at `occurrence`.
    let private settlementAt (key: string) (occurrence: int) (captures: KeyedCapture list) : KeyedCapture option =
        captures
        |> List.tryFind (fun c -> c.Key = key && c.Occurrence = occurrence && c.Phase <> CapturePhase.Attempted)

    /// The value of an attempt that carries no identity: every one written before `0.50.0`.
    [<Literal>]
    let private Unbound = "null"

    /// The identity an attempt carries (Phase 825, DECISIONS.md D325): the SHA-256 of the invocation's
    /// pre-image in UTF-8, as lowercase hex. UTF-8 writes every unpaired surrogate as `U+FFFD`, so two
    /// ill-formed pre-images could share that digest; one holding such a unit is digested as UTF-16LE
    /// behind its byte-order mark instead, whose first byte `FF` begins no UTF-8 text.
    let private identityOf (invocation: string) : string =
        match Hash.trySha256Hex invocation with
        | Ok hex -> hex
        | Error _ ->
            Array.init (2 * invocation.Length + 2) (fun i ->
                let u = if i < 2 then 0xFEFF else int invocation[i / 2 - 1]
                byte (if i % 2 = 0 then u &&& 0xFF else u >>> 8))
            |> Hash.sha256HexOfBytes

    /// Why `attempt` is not an attempt of `invocation`, or `None`: an attempt that carries no identity
    /// is not checked.
    let private identityFault (invocation: string) (attempt: KeyedCapture) : KeyedCaptureFault option =
        if attempt.Value = Unbound then
            None
        else
            match Jsonl.unquote attempt.Value with
            | Error _ ->
                Some(KeyedCaptureFault.Undecodable("an attempt's identity is not a JSON string: " + attempt.Value))
            | Ok recorded ->
                let requested = identityOf invocation

                if recorded = requested then
                    None
                else
                    Some(KeyedCaptureFault.IdentityMismatch(attempt.Key, requested, recorded))

    /// Journal an ATTEMPT under `key` (Phase 318), chained under `cfg`, and answer the occurrence it was
    /// journalled at. `invocation` is the invocation's PRE-IMAGE (Phase 825): the text that names it
    /// exactly, no hash taken (`Capability.invocationPreimage`, `Query.invocationPreimagePage`). The
    /// attempt carries its SHA-256, never the text, so the journal does not hold the arguments; replay
    /// under the same key answers this invocation and refuses any other.
    let beginEffectKeyed
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (det: string)
        (key: string)
        (invocation: string)
        (captures: KeyedCapture list)
        : int * KeyedCapture list =
        let occ = attemptsOf key captures

        occ, appendKeyed cfg hashFn key occ det CapturePhase.Attempted (Jsonl.jstr (identityOf invocation)) captures

    /// Is the attempt journalled under `key` at `occurrence` an attempt of `invocation` (Phase 825)?
    /// `NotAttempted` when the journal holds no such attempt, `IdentityMismatch` when it is another
    /// invocation's, `Undecodable` when its identity is not a JSON string. An attempt written before
    /// `0.50.0` carries no identity and is `Ok`, unchecked. What a caller that holds an invocation and
    /// a ticket asks before it settles the one with the answer of the other.
    let checkInvocation
        (key: string)
        (occurrence: int)
        (invocation: string)
        (captures: KeyedCapture list)
        : Result<unit, KeyedCaptureFault> =
        match attemptAt key occurrence captures with
        | None -> Error(KeyedCaptureFault.NotAttempted(key, occurrence))
        | Some attempt ->
            match identityFault invocation attempt with
            | Some fault -> Error fault
            | None -> Ok()

    /// A settlement's phase and value: `Ok v` is `Completed` with `encode v`, `Error reason` is
    /// `Refused` with the reason as a JSON string.
    let private settlementOf (encode: 'v -> string) (outcome: Result<'v, string>) : CapturePhase * string =
        match outcome with
        | Ok v -> CapturePhase.Completed, encode v
        | Error reason -> CapturePhase.Refused, Jsonl.jstr reason

    /// SETTLE the attempt journalled under `key` at `occurrence` (Phase 318) with its outcome, under the
    /// attempt's own label. The ticket names one attempt, so no identity is asked for; a caller that also
    /// holds the invocation checks the two agree with `checkInvocation`.
    let settleEffectKeyed
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'v -> string)
        (key: string)
        (occurrence: int)
        (outcome: Result<'v, string>)
        (captures: KeyedCapture list)
        : Result<KeyedCapture list, KeyedCaptureFault> =
        match attemptAt key occurrence captures with
        | None -> Error(KeyedCaptureFault.NotAttempted(key, occurrence))
        | Some attempt ->
            if (settlementAt key occurrence captures).IsSome then
                Error(KeyedCaptureFault.AlreadySettled(key, occurrence))
            else
                let phase, value = settlementOf encode outcome
                Ok(appendKeyed cfg hashFn key occurrence attempt.Determinism phase value captures)

    /// Journal an invocation (Phase 318): the attempt under `key`, carrying the identity of `invocation`
    /// (`beginEffectKeyed`), then `effect`, then the settlement when it answers. A `deterministic` label
    /// runs `effect` and journals nothing.
    let captureEffectKeyed
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'v -> string)
        (det: string)
        (key: string)
        (invocation: string)
        (effect: unit -> Result<'v, string> option)
        (captures: KeyedCapture list)
        : CapturedEffect<'v> =
        if det = EffectCapture.deterministicTag then
            { Answer = effect ()
              Occurrence = 0
              Journal = captures }
        else
            let occ, attempted = beginEffectKeyed cfg hashFn det key invocation captures

            match effect () with
            | None ->
                { Answer = None
                  Occurrence = occ
                  Journal = attempted }
            | Some outcome ->
                // The attempt just appended is the one this settles, so its settlement is appended
                // directly rather than looked up again (Phase 496). Over a journal whose pairing holds
                // this is exactly what `settleEffectKeyed` writes. Over one already failing
                // the pairing check (a settlement at this occurrence with no attempt before it) the
                // settlement is still written and the journal fails that check as it did before:
                // total, and the malformation stays where `verifyKeyedCaptures` reports it.
                let phase, value = settlementOf encode outcome

                { Answer = Some outcome
                  Occurrence = occ
                  Journal = appendKeyed cfg hashFn key occ det phase value attempted }

    /// Replay one invocation from the keyed journal (Phase 318) — by its KEY, never its position.
    /// `cursor` counts the invocations already replayed under each key (start from `Map.empty`), so
    /// the n-th call under a key replays its n-th attempt. The answer is what the invocation settled
    /// to: `Some(Ok v)` for a completion, `Some(Error reason)` for a refusal — a failure replays as
    /// the same failure — and `None` for an attempt that never settled. Strict, as
    /// `replayEffectStrict` is: a key with no record is `NoCapture`, a key whose attempts are all
    /// replayed is `Exhausted`, an attempt under another label `LabelMismatch`, a non-canonical label
    /// `LabelNotCanonical`, a value the codec refuses `Undecodable`; the live `effect` runs for the
    /// `deterministic` label only, which never journals. Replaying calls under DIFFERENT keys in any
    /// order answers each the same.
    ///
    /// `invocation` is the pre-image `beginEffectKeyed` was handed (Phase 825). The key finds the
    /// attempt and the identity decides it: an attempt of another invocation under this key is
    /// `IdentityMismatch`, after the label is compared and before any value is read, and the cursor does
    /// not move. Two invocations sharing a key therefore replay in the order they were recorded and are
    /// refused in any other. An attempt written before `0.50.0` carries no identity and is answered by
    /// its key alone, as it always was.
    let replayEffectKeyed
        (decode: string -> Result<'v, string>)
        (det: string)
        (key: string)
        (invocation: string)
        (effect: unit -> Result<'v, string> option)
        (cursor: Map<string, int>)
        (captures: KeyedCapture list)
        : Result<Result<'v, string> option * Map<string, int>, KeyedCaptureFault> =
        if not (EffectCapture.isDeterminismLabel det) then
            Error(KeyedCaptureFault.LabelNotCanonical det)
        elif det = EffectCapture.deterministicTag then
            Ok(effect (), cursor)
        else
            let occ = cursor |> Map.tryFind key |> Option.defaultValue 0
            let mine = captures |> List.filter (fun c -> c.Key = key)

            match mine with
            | [] -> Error(KeyedCaptureFault.NoCapture key)
            | _ ->
                match attemptAt key occ mine with
                | None -> Error(KeyedCaptureFault.Exhausted(key, attemptsOf key mine))
                | Some attempt when attempt.Determinism <> det ->
                    Error(KeyedCaptureFault.LabelMismatch(key, det, attempt.Determinism))
                | Some attempt ->
                    match identityFault invocation attempt with
                    | Some fault -> Error fault
                    | None ->
                        let next = Map.add key (occ + 1) cursor

                        match settlementAt key occ mine with
                        | None -> Ok(None, next)
                        | Some c when c.Phase = CapturePhase.Completed ->
                            match decode c.Value with
                            | Ok v -> Ok(Some(Ok v), next)
                            | Error reason -> Error(KeyedCaptureFault.Undecodable reason)
                        | Some c ->
                            // The scanner's own `unquote` (Phase 530): the value is ONE JSON string, read to
                            // its last character, where a private copy wrapped it in an object and parsed a line.
                            match Jsonl.unquote c.Value with
                            | Ok reason -> Ok(Some(Error reason), next)
                            | Error _ ->
                                Error(
                                    KeyedCaptureFault.Undecodable("a refusal's reason is not a JSON string: " + c.Value)
                                )

    /// The first chain fault in a keyed journal, or `None` — through the one chain walker, from
    /// `cfg.Genesis`, so a keyed break localises exactly as an op break does.
    let firstKeyedCaptureBreak (cfg: StreamConfig) (hashFn: HashFn) (captures: KeyedCapture list) : ChainBreak option =
        ChainShape.walk (keyedShape cfg) hashFn (Anchor.genesis cfg) captures

    /// The first record at which the journal's PAIRING is not well formed, or `None`: under each key the
    /// attempts carry occurrences 0, 1, … in journal order, every settlement follows the attempt it settles
    /// and carries its label, and no attempt is settled twice.
    let private firstUnpaired (captures: KeyedCapture list) : KeyedCapture option =
        let rec go (attempts: Map<string, int>) (settled: Set<string * int>) (labels: Map<string * int, string>) =
            function
            | [] -> None
            | (c: KeyedCapture) :: rest ->
                let held = attempts |> Map.tryFind c.Key |> Option.defaultValue 0
                let ticket = c.Key, c.Occurrence

                match c.Phase with
                | CapturePhase.Attempted ->
                    if c.Occurrence = held && c.Determinism <> EffectCapture.deterministicTag then
                        go (Map.add c.Key (held + 1) attempts) settled (Map.add ticket c.Determinism labels) rest
                    else
                        Some c
                | _ ->
                    // a label is held for exactly the attempts already walked
                    if Map.tryFind ticket labels = Some c.Determinism && not (settled.Contains ticket) then
                        go attempts (settled.Add ticket) labels rest
                    else
                        Some c

        go Map.empty Set.empty Map.empty captures

    /// The journal is intact: its chain walks from `cfg.Genesis` (`firstKeyedCaptureBreak`) and its
    /// attempts and settlements pair. An attempt's identity is inside its record's hash, so an edited or
    /// removed one breaks the chain; whose identity it is, only a replay or `checkInvocation` asks.
    let verifyKeyedCaptures (cfg: StreamConfig) (hashFn: HashFn) (captures: KeyedCapture list) : bool =
        (firstKeyedCaptureBreak cfg hashFn captures).IsNone
        && (firstUnpaired captures).IsNone

    /// Carry a journal from one encoding to another (Phase 761, DECISIONS.md D330): hold it to what
    /// `verifyKeyedCaptures` holds it to under `fromCfg` — a broken chain is `KeyedRehashFault.Unverified`,
    /// a broken pairing `Unpaired` — then re-derive every `PrevHash` / `Hash` under `toCfg`, from
    /// `toCfg.Genesis`. The result verifies under `toCfg`, and the rehash back is the source.
    ///
    /// ONLY THE CHAIN MOVES. Every key, occurrence, label, phase and value is carried as it stands, an
    /// attempt's identity included, and an attempt that carries none is given none. So every invocation
    /// replays exactly as it did, provided the caller still spells it as it did when it was recorded. A
    /// config is how the journal is hashed and never how an invocation is spelled: `Query`'s keys and
    /// identities take no encoding, and a capability's take one only through its slot-tree arguments, by the
    /// profile the caller reads them under (`CapabilityCodec.decodeArgsJsonIn`). A caller that moves its
    /// journal goes on reading the arguments of a recorded invocation under the profile it recorded them
    /// under. One that reads them under another may ask for another key, which is refused as
    /// `KeyedCaptureFault.NoCapture` and never answered; running the effect on that refusal runs it a second time.
    let rehash
        (fromCfg: StreamConfig)
        (toCfg: StreamConfig)
        (hashFn: HashFn)
        (captures: KeyedCapture list)
        : Result<KeyedCapture list, KeyedRehashFault> =
        match
            ChainShape.rehash
                (keyedShape fromCfg)
                hashFn
                (keyedShape toCfg)
                hashFn
                (Anchor.genesis fromCfg)
                toCfg.Genesis
                id
                captures
        with
        | Error b -> Error(KeyedRehashFault.Unverified b)
        | Ok moved ->
            match firstUnpaired captures with
            | Some c -> Error(KeyedRehashFault.Unpaired(c.Seq, c.Key, c.Occurrence))
            | None -> Ok moved

    let private lineOf (c: KeyedCapture) (value: string) : string =
        Jsonl.linked (keyedPayload Jsonl.quote c.Seq c.Key c.Occurrence c.Determinism c.Phase value) c.PrevHash c.Hash

    /// The journal as JSONL, one line per record, joined by `\n`. Unchecked: a `Value` that is not one
    /// JSON value on one line is embedded as-is and will not read back; `tryToJsonl` refuses it.
    let toJsonl (captures: KeyedCapture list) : string =
        captures |> List.map (fun c -> lineOf c c.Value) |> String.concat "\n"

    /// `toJsonl` through the checked writer (`Jsonl.checkedLines`): every member a line carries is
    /// checked before any line is built, and the first the reader could not read back is the `Error`,
    /// by its 1-based line and member. On `Ok`, `toJsonl`'s text byte for byte.
    let tryToJsonl (captures: KeyedCapture list) : Result<string, JsonlWriteFault> =
        Jsonl.checkedLines
            "value"
            (fun (c: KeyedCapture) ->
                [ "key", Jsonl.jstr c.Key
                  "det", Jsonl.jstr c.Determinism
                  "phase", Jsonl.jstr (phaseTag c.Phase)
                  "value", c.Value
                  "prevHash", Jsonl.jstr c.PrevHash
                  "hash", Jsonl.jstr c.Hash ])
            lineOf
            captures

    /// Read a keyed journal back through the one scanner: structural only — verify it
    /// (`KeyedCapture.verifyKeyedCaptures`) before trusting it. A malformed line, a member of the wrong kind
    /// or a phase other than `attempted` / `completed` / `refused` is the `JsonlFault`, by its 1-based
    /// line; the `value` span is kept byte for byte.
    let ofJsonl (text: string) : Result<KeyedCapture list, JsonlFault> =
        text
        |> Jsonl.scanRecords (fun l ->
            Jsonl.linkedOf l (fun _ ->
                Jsonl.stringField "key" l
                |> Jsonl.bindR (fun key ->
                    Jsonl.intField "occ" l
                    |> Jsonl.bindR (fun occ ->
                        Jsonl.stringField "det" l
                        |> Jsonl.bindR (fun det ->
                            Jsonl.stringField "phase" l
                            |> Jsonl.bindR (fun tag ->
                                match tag with
                                | "attempted" -> Ok CapturePhase.Attempted
                                | "completed" -> Ok CapturePhase.Completed
                                | "refused" -> Ok CapturePhase.Refused
                                | other -> Error(Jsonl.refuse l (sprintf "unknown capture phase \"%s\"" other)))
                            |> Jsonl.bindR (fun phase ->
                                Jsonl.rawField "value" l
                                |> Result.map (fun value -> key, occ, det, phase, value))))))
            |> Result.map (fun (seq, (key, occ, det, phase, value), prevHash, hash) ->
                { Seq = seq
                  Key = key
                  Occurrence = occ
                  Determinism = det
                  Phase = phase
                  Value = value
                  PrevHash = prevHash
                  Hash = hash }))

/// The attestation descriptor's verbs (Phase 491; DECISIONS.md D187.7): its canonical encoding, its
/// seal, and the check that it describes a segment. The seal is `Sealed`'s one sealing step over the
/// descriptor's pre-image, and the check is `Sealed`'s one seal-then-tail verifier with the head and
/// range read off the walked segment's tip, so a descriptor is sealed and verified as a snapshot is.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module AttestationDescriptor =

    /// The claim's encoding under `cfg` (Phase 760; D296.1): a JSON object with its members in a fixed
    /// order — `stream`, `head` (`{"seq":…,"prevHash":…}`), `party` (`StreamConfig.spellActor cfg`),
    /// `algorithm`, `signedAt`, `keyId` and `evidence` (an array of `[claim id, verdict]` pairs, in
    /// order). Every string is spelled by `cfg.Quote`, so the encoding is injective under any config
    /// whose `Quote` is: two claims with one encoding are one claim. Under `StreamConfig.canonical` it
    /// is `encode`; under `StreamConfig.legacyEscape` a line feed, carriage return or tab in a string
    /// or in the party is spelled short.
    let encodeIn (cfg: StreamConfig) (claim: AttestationClaim) : string =
        let q = cfg.Quote

        "{\"stream\":"
        + q claim.StreamId
        + ",\"head\":{\"seq\":"
        + string claim.Head.Seq
        + ",\"prevHash\":"
        + q claim.Head.PrevHash
        + "},\"party\":"
        + StreamConfig.spellActor cfg claim.Party
        + ",\"algorithm\":"
        + q claim.Algorithm
        + ",\"signedAt\":"
        + string claim.SignedAt
        + ",\"keyId\":"
        + q claim.KeyId
        + ",\"evidence\":["
        + (claim.Evidence
           |> List.map (fun (id, verdict) -> "[" + q id + "," + q verdict + "]")
           |> String.concat ",")
        + "]}"

    /// The claim's canonical encoding: `encodeIn StreamConfig.canonical`, every string spelled by
    /// `JsonString.quote` and the party by `Actor.encode` — the bytes it has written since Phase 491.
    let encode (claim: AttestationClaim) : string = encodeIn StreamConfig.canonical claim

    /// The seal's pre-image under `cfg`: `{"attestation":1,"seq":<anchor seq>,"claim":<encodeIn cfg>}`,
    /// sealed as `hashFn anchor.PrevHash preimage`. `1` is the descriptor format's version. The leading
    /// member keeps the pre-image apart from every other chained kind's (an op record's opens `{"seq"`, a
    /// capture's `{"capture"`, a snapshot's `{"snapshot"`), so a descriptor's seal is never another
    /// record's hash by the spelling of its pre-image.
    let private preimageIn (cfg: StreamConfig) (d: AttestationDescriptor) : string =
        "{\"attestation\":1,\"seq\":"
        + string d.Anchor.Seq
        + ",\"claim\":"
        + encodeIn cfg d.State
        + "}"

    /// The one sealing step, under a config and a chain hash.
    let internal sealIn
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (anchor: Anchor)
        (claim: AttestationClaim)
        : AttestationDescriptor =
        Sealed.sealOver (preimageIn cfg) SnapshotMode.Strict hashFn anchor claim

    /// `claim` sealed at `anchor`, the anchor of the segment it covers, under the chain hash and the encoding
    /// named, which are the segment's stream's: the seal is `ChainHash.hashFn chainHash`'s, over the claim as
    /// `encodeIn (StreamConfig.ofProfile encoding)` spells it. `fnv1a-32` is refused
    /// (`AttestRefusal.LegacyChainHash`, Phase 765): a seal under it binds nothing. The segment is not read: the
    /// claim's `Head` is the signer's statement, and `firstFault` is what holds it to the records.
    let seal
        (encoding: EncodingProfile)
        (chainHash: ChainHash)
        (anchor: Anchor)
        (claim: AttestationClaim)
        : Result<AttestationDescriptor, AttestRefusal> =
        match chainHash with
        | ChainHash.Fnv1a32 -> Error(AttestRefusal.LegacyChainHash(ChainHash.name chainHash))
        | ChainHash.Sha256 -> Ok(sealIn (StreamConfig.ofProfile encoding) (ChainHash.hashFn chainHash) anchor claim)

    /// `firstFault` over the three members of the stream it reads.
    let internal firstFaultIn
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'Op -> string)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : DescriptorFault option =
        if d.Mode <> SnapshotMode.Strict then
            Some DescriptorFault.NotStrict
        else
            let shape = ChainShape.records cfg encode

            match Sealed.firstBreakOver (preimageIn cfg) hashFn shape d segment with
            | Some b -> Some(DescriptorFault.Broken b)
            | None ->
                let tip = ChainShape.tip shape d.Anchor segment

                if tip.Seq <> d.State.Head.Seq then
                    Some(DescriptorFault.RangeMismatch(d.State.Head.Seq, tip.Seq))
                elif tip.PrevHash <> d.State.Head.PrevHash then
                    Some(DescriptorFault.HeadMismatch(d.State.Head.PrevHash, tip.PrevHash))
                else
                    None

    /// The first way `d` fails to describe `segment` — the records of `s` from the descriptor's
    /// anchor: a non-`Strict` mode; the seal, recomputed under `s` (its hash and its config's spelling of
    /// the claim); the segment's chain, walked from
    /// the anchor by the one walker (a segment the walker refuses is refused); then the segment's tip
    /// against the claim's head, its sequence (the range) before its hash. `None` when the descriptor
    /// describes the segment exactly.
    let firstFault
        (s: Stream<'Op, 'State, 'Rej>)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : DescriptorFault option =
        firstFaultIn s.Config s.HashFn s.Witness.Encode d segment

/// Attestation of a chain's head (fuaran#320; the party-bound forms Phase 311; the public module since
/// Phase 516): sign the head through a host's `IAttestationSink`, and re-verify a signature against the
/// head a chain has now. Every verb that reads a head reads it under the config the chain was written
/// under, whose genesis is the head of an empty chain.
///
/// Since Phase 765 a mint takes the encoding and the chain hash BY NAME and answers a `NamedAttestation`
/// carrying both; it derives the config and the function from the names, and holds what it signs to them. There
/// are two ways to verify. The named verbs (`verifyNamed` and its party, descriptor and DAG forms) read the names
/// off the record. The verbs that take a `HashFn` or a `Stream` read none: a host that knows its chain's hash,
/// its own digest included, verifies through them, as does every record made before the names existed.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module Attestation =

    /// The default no-op attestation sink: never signs (`Sign` ⇒ `None`) and verifies nothing
    /// (`Verify` ⇒ `false`). Signing is opt-in — a stream that does not plug in a real sink behaves
    /// exactly as before. Enterprise hosts supply a KMS / HSM-backed `IAttestationSink`.
    let noAttestation: IAttestationSink =
        { new IAttestationSink with
            member _.Sign _ = None
            member _.Verify _ _ = false }

    /// Re-verify an attestation against a chain's *current* head (fuaran#320). Independent
    /// re-verification: a third party recomputes the head from the records (`verifyChain` proves the
    /// chain is intact; `head` reads its tip) and checks the signature covers exactly that head.
    let verifyAttestation
        (sink: IAttestationSink)
        (cfg: StreamConfig)
        (attestation: Attestation)
        (records: OpRecord<'Op> list)
        : bool =
        sink.Verify attestation (OpStream.head cfg records)

    /// What an attestation BY A PARTY signs (Phase 311): `hashFn head ("attest|" + Actor.encode
    /// party)` — the head bound to the identity of the party vouching for it, so one party's signature
    /// over a head is not another's, and a store several writers attest (one lane each) says WHO
    /// attested which head. The `attest|` prefix keeps the pre-image apart from a lane DAG node's
    /// (`Actor.encode actor + "|" + …`, which opens with `{`), so a subject is never a node id by the
    /// spelling of its pre-image. The sink signs and verifies this string exactly as it signs a bare
    /// head; `KeyId` still names the key, the party names who vouches.
    ///
    /// `attestationSubjectIn cfg` spells the party as `cfg` spells an actor (`StreamConfig.spellActor`,
    /// Phase 760); `attestationSubject` is it under `StreamConfig.canonical`, the bytes since Phase 311.
    let attestationSubjectIn (cfg: StreamConfig) (hashFn: HashFn) (party: Actor) (head: string) : string =
        hashFn head ("attest|" + StreamConfig.spellActor cfg party)

    /// `attestationSubjectIn StreamConfig.canonical`: the party spelled by `Actor.encode`.
    let attestationSubject (hashFn: HashFn) (party: Actor) (head: string) : string =
        attestationSubjectIn StreamConfig.canonical hashFn party head

    /// Does the chain's last record recompute under `cfg` and `hashFn`? True of an empty chain, whose head is
    /// the genesis and no hash. The records behind the tip are `OpStream.verifyChain`'s to walk.
    let private tipHolds
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'Op -> string)
        (records: OpRecord<'Op> list)
        : bool =
        match List.tryLast records with
        | None -> true
        | Some r -> OpStream.chainHashOf cfg hashFn r.Seq r.Actor (encode r.Op) r.PrevHash = r.Hash

    /// The one mint: refuse the legacy hash, hold what is signed to the names, sign the subject computed under
    /// them, and record them.
    let private mint
        (sink: IAttestationSink)
        (encoding: EncodingProfile)
        (chainHash: ChainHash)
        (holds: StreamConfig -> HashFn -> bool)
        (subject: StreamConfig -> HashFn -> string)
        : Result<NamedAttestation option, AttestRefusal> =
        let cfg = StreamConfig.ofProfile encoding
        let hashFn = ChainHash.hashFn chainHash

        match chainHash with
        | ChainHash.Fnv1a32 -> Error(AttestRefusal.LegacyChainHash(ChainHash.name chainHash))
        | ChainHash.Sha256 when not (holds cfg hashFn) ->
            Error(AttestRefusal.NotUnderNames(EncodingProfile.name encoding, ChainHash.name chainHash))
        | ChainHash.Sha256 ->
            sink.Sign(subject cfg hashFn)
            |> Option.map (fun signed ->
                { Attestation = signed
                  Encoding = Some(EncodingProfile.name encoding)
                  ChainHash = Some(ChainHash.name chainHash) })
            |> Ok

    /// Attest the current head of a chain at a commit / publish boundary (fuaran#320), under the encoding and
    /// the chain hash the chain was written under, by name. Signs the head hash via `sink`: O(commits), not
    /// O(ops), since the hash-chain already binds every prior op into the head. `Ok None` from the no-op sink.
    /// The signed attestation plus deterministic replay is the replay-as-provenance contract: a verifier
    /// re-derives the head from the op log, then verifies the signature against it.
    ///
    /// Refused (Phase 765): under `fnv1a-32`; and over a chain whose last record does not recompute under the
    /// two names, which is why the op's `encode` is taken. The rest of the chain is not walked, as before:
    /// `OpStream.verifyChain` is that act, and comes first.
    let attestHead
        (sink: IAttestationSink)
        (encoding: EncodingProfile)
        (chainHash: ChainHash)
        (encode: 'Op -> string)
        (records: OpRecord<'Op> list)
        : Result<NamedAttestation option, AttestRefusal> =
        mint sink encoding chainHash (fun cfg hashFn -> tipHolds cfg hashFn encode records) (fun cfg _ ->
            OpStream.head cfg records)

    /// `attestHead` by a named party (Phase 311): signs `attestationSubjectIn cfg hashFn party (head records)`,
    /// `cfg` and `hashFn` being the two names'. So a party is spelled as the encoding named spells it (before
    /// Phase 765 it was always the canonical spelling), and `verifyNamedAs` reads it back the same way.
    let attestHeadAs
        (sink: IAttestationSink)
        (encoding: EncodingProfile)
        (chainHash: ChainHash)
        (encode: 'Op -> string)
        (party: Actor)
        (records: OpRecord<'Op> list)
        : Result<NamedAttestation option, AttestRefusal> =
        mint sink encoding chainHash (fun cfg hashFn -> tipHolds cfg hashFn encode records) (fun cfg hashFn ->
            attestationSubjectIn cfg hashFn party (OpStream.head cfg records))

    /// `verifyAttestation` for a party's attestation (Phase 311): `true` only when the attestation
    /// names the subject this party's attestation of the chain's current head signs AND the sink
    /// accepts it there — so an attestation made by another party, or over another head, is refused
    /// before the sink is asked. The subject is the canonical one (`attestationSubject`) whatever `cfg` is,
    /// as every record made before Phase 765 has it.
    let verifyAttestationAs
        (sink: IAttestationSink)
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (party: Actor)
        (attestation: Attestation)
        (records: OpRecord<'Op> list)
        : bool =
        let subject = attestationSubject hashFn party (OpStream.head cfg records)
        attestation.Head = subject && sink.Verify attestation subject

    /// Sign a descriptor (Phase 491): the sink signs its seal, which binds the whole claim — stream,
    /// range, head, party, algorithm, time, key and evidence — to the anchor it hangs from. `Ok None` from
    /// the no-op sink. The claim's `KeyId` must name the key the sink signs with, or the attestation
    /// is refused at verification. The names are the ones the descriptor was sealed under (Phase 765): `fnv1a-32`
    /// is refused, and so is a seal that does not recompute under them.
    let ofDescriptor
        (sink: IAttestationSink)
        (encoding: EncodingProfile)
        (chainHash: ChainHash)
        (d: AttestationDescriptor)
        : Result<NamedAttestation option, AttestRefusal> =
        mint
            sink
            encoding
            chainHash
            (fun cfg hashFn -> (AttestationDescriptor.sealIn cfg hashFn d.Anchor d.State).Seal = d.Seal)
            (fun _ _ -> d.Seal)

    /// `verifyDescriptor` over the three members of the stream it reads.
    let private verifyDescriptorIn
        (sink: IAttestationSink)
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'Op -> string)
        (attestation: Attestation)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : Result<unit, AttestationFault> =
        match AttestationDescriptor.firstFaultIn cfg hashFn encode d segment with
        | Some f -> Error(AttestationFault.Descriptor f)
        | None ->
            if attestation.Head <> d.Seal then
                Error(AttestationFault.NotThisSeal(attestation.Head, d.Seal))
            elif attestation.KeyId <> d.State.KeyId then
                Error(AttestationFault.KeyMismatch(d.State.KeyId, attestation.KeyId))
            elif not (sink.Verify attestation d.Seal) then
                Error AttestationFault.SignatureRefused
            else
                Ok()

    /// Verify an attestation of a descriptor over `segment`, the records of `s` from the descriptor's
    /// anchor (Phase 491): the descriptor describes the segment (`AttestationDescriptor.firstFault`),
    /// the attestation signs exactly its seal, under the key its claim names, and the sink accepts the
    /// signature there. The sink is asked last, so a descriptor that does not describe the records is
    /// refused without it.
    let verifyDescriptor
        (sink: IAttestationSink)
        (s: Stream<'Op, 'State, 'Rej>)
        (attestation: Attestation)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : Result<unit, AttestationFault> =
        verifyDescriptorIn sink s.Config s.HashFn s.Witness.Encode attestation d segment

    /// The encoding and the chain hash a record was made under, the legacy hash among them (Phase 765). A name
    /// this version does not know is refused by name. A record with no encoding name reads as
    /// `EncodingProfile.V2`, written here as that literal and never as `EncodingProfile.current`, which moves
    /// (DECISIONS.md D296.3); one with no hash name reads as `fnv1a-32` (D296.4).
    let namesOfAcceptingLegacyHash
        (named: NamedAttestation)
        : Result<EncodingProfile * ChainHash, NamedAttestationFault> =
        let encoding =
            match named.Encoding with
            | None -> Ok EncodingProfile.V2
            | Some n ->
                match EncodingProfile.tryParse n with
                | Some p -> Ok p
                | None -> Error(NamedAttestationFault.UnknownEncoding n)

        let chainHash =
            match named.ChainHash with
            | None -> Ok ChainHash.Fnv1a32
            | Some n ->
                match ChainHash.tryParse n with
                | Some h -> Ok h
                | None -> Error(NamedAttestationFault.UnknownChainHash n)

        encoding |> Result.bind (fun p -> chainHash |> Result.map (fun h -> p, h))

    /// `namesOfAcceptingLegacyHash`, with `fnv1a-32` refused, whether the record names it or names no hash.
    let namesOf (named: NamedAttestation) : Result<EncodingProfile * ChainHash, NamedAttestationFault> =
        namesOfAcceptingLegacyHash named
        |> Result.bind (fun (encoding, chainHash) ->
            match chainHash with
            | ChainHash.Fnv1a32 -> Error(NamedAttestationFault.LegacyChainHash(ChainHash.name chainHash))
            | ChainHash.Sha256 -> Ok(encoding, chainHash))

    /// The one named verification of a chain's head: the names, the tip under them, the subject, the signature.
    let private verifyHeadBy
        (names: NamedAttestation -> Result<EncodingProfile * ChainHash, NamedAttestationFault>)
        (subject: StreamConfig -> HashFn -> string -> string)
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (named: NamedAttestation)
        (records: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        names named
        |> Result.bind (fun (encoding, chainHash) ->
            let cfg = StreamConfig.ofProfile encoding
            let hashFn = ChainHash.hashFn chainHash
            let expected = subject cfg hashFn (OpStream.head cfg records)

            if not (tipHolds cfg hashFn encode records) then
                Error(NamedAttestationFault.NotUnderNames(EncodingProfile.name encoding, ChainHash.name chainHash))
            elif named.Attestation.Head <> expected then
                Error(NamedAttestationFault.NotThisSubject(named.Attestation.Head, expected))
            elif not (sink.Verify named.Attestation expected) then
                Error NamedAttestationFault.SignatureRefused
            else
                Ok())

    let private bareHead (_: StreamConfig) (_: HashFn) (head: string) : string = head

    let private byParty (party: Actor) (cfg: StreamConfig) (hashFn: HashFn) (head: string) : string =
        attestationSubjectIn cfg hashFn party head

    /// Verify a named attestation of a chain's current head (Phase 765), reading the encoding and the chain hash
    /// off the record. In order: both names are known, and the hash is not `fnv1a-32`; the chain's last record
    /// recomputes under them; the attestation signs this head; the sink accepts it. Walk the chain as well
    /// (`OpStream.verifyChain`), as for `verifyAttestation`.
    ///
    /// A record made before the names existed names no hash, and is refused here as `LegacyChainHash`. One over
    /// a SHA-256 chain verifies through `verifyAttestation`, as it always has.
    let verifyNamed
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (named: NamedAttestation)
        (records: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        verifyHeadBy namesOf bareHead sink encode named records

    /// `verifyNamed` for a reader that accepts a head hashed under `fnv1a-32`, named or, in a record made before
    /// `0.50.0`, unnamed. Such an attestation says that the key signed this head and not that these are the
    /// records it signed: another chain with the same head is found in under a second.
    let verifyNamedAcceptingLegacyHash
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (named: NamedAttestation)
        (records: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        verifyHeadBy namesOfAcceptingLegacyHash bareHead sink encode named records

    /// `verifyNamed` for a party's attestation (`attestHeadAs`): the subject is that party's over this head, the
    /// party spelled as the encoding named spells it.
    let verifyNamedAs
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (party: Actor)
        (named: NamedAttestation)
        (records: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        verifyHeadBy namesOf (byParty party) sink encode named records

    /// `verifyNamedAs` for a reader that accepts `fnv1a-32`, as `verifyNamedAcceptingLegacyHash` does.
    let verifyNamedAsAcceptingLegacyHash
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (party: Actor)
        (named: NamedAttestation)
        (records: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        verifyHeadBy namesOfAcceptingLegacyHash (byParty party) sink encode named records

    let private verifyDescriptorBy
        (names: NamedAttestation -> Result<EncodingProfile * ChainHash, NamedAttestationFault>)
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (named: NamedAttestation)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        names named
        |> Result.bind (fun (encoding, chainHash) ->
            verifyDescriptorIn
                sink
                (StreamConfig.ofProfile encoding)
                (ChainHash.hashFn chainHash)
                encode
                named.Attestation
                d
                segment
            |> Result.mapError NamedAttestationFault.Descriptor)

    /// `verifyDescriptor` for a named attestation (Phase 765): the names are read as `verifyNamed` reads them,
    /// and the seal and the segment are recomputed under them.
    let verifyNamedDescriptor
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (named: NamedAttestation)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        verifyDescriptorBy namesOf sink encode named d segment

    /// `verifyNamedDescriptor` for a reader that accepts `fnv1a-32`, as `verifyNamedAcceptingLegacyHash` does.
    let verifyNamedDescriptorAcceptingLegacyHash
        (sink: IAttestationSink)
        (encode: 'Op -> string)
        (named: NamedAttestation)
        (d: AttestationDescriptor)
        (segment: OpRecord<'Op> list)
        : Result<unit, NamedAttestationFault> =
        verifyDescriptorBy namesOfAcceptingLegacyHash sink encode named d segment
