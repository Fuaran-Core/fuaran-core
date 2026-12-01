namespace Fuaran.Core

/// The content address of a wire value (Phase 382, `DECISIONS.md` D122 as amended): the typed
/// `Digest` of its canonical text under a NAMED `EncodingProfile`. This is the profile-pinned
/// constructor D122 proposed — the one place a `Digest` is minted over a JSON rendering — and it
/// hashes nothing but `Canonical`'s guarded output, so a consumer cannot digest a rendering it did
/// not pin: the profile is an argument, and the bytes are the profile's.
///
/// It is its own package, over the renderer (`Fuaran.Core.Wire`). Phase 382 placed it so because
/// the renderer and the hash then lived in two packages D2 kept apart; since D199 the hash and the
/// typed `Digest` are the text kernel's (`Fuaran.Core.Text`), below `Wire`. SHA-256 over the UTF-8
/// bytes of the text — `Hash.sha256Hex`'s
/// digest — so a store that keyed `sha256:` + `Hash.sha256Hex (Canonical.write (Rendering.ofProfile p) v)` reads the same
/// digest here, byte for byte.
[<RequireQualifiedAccess>]
module ContentAddress =

    open System.Runtime.CompilerServices

    /// SHA-256 over the UTF-8 bytes of `text`, through `Digest.ofSha256Bytes` — the bytes-level
    /// constructor the text kernel (`Fuaran.Core.Text`) keeps internal and grants to this package
    /// through its `InternalsVisibleTo` (D122, D199). `NoInlining` (D129): the F# optimiser would otherwise copy a body
    /// naming that internal member into a Release-built caller, which cannot reach it and fails with
    /// `MethodAccessException`. Both constructors below reach it only through here.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let private mint (text: string) : Digest =
        Digest.ofSha256Bytes (Hash.utf8Bytes text)

    /// The digest of `v`'s canonical text under `profile`: `Canonical.tryWrite (Rendering.ofProfile profile) v`, hashed.
    /// Refused exactly where `tryWrite` refuses (a non-finite float, an ill-formed string or a
    /// repeated member name, named with its path), because there the text would not mean `v`, two
    /// values would share it, or no reader would accept it (the repeated member, since Phase 495).
    let ofValue (profile: EncodingProfile) (v: JVal) : Result<Digest, string> =
        Canonical.tryWrite (Rendering.ofProfile profile) v |> Result.map mint

    /// The digest of stored text, admitted only when the text IS canonical under `profile`
    /// (`Canonical.isCanonical`): then its bytes are `ofValue profile` of the value it reads as, and
    /// the digest is the same one. Any other text — whitespace, a spelling of a control character
    /// `profile` does not write, text that does not parse — is refused, because its digest would
    /// not recompute from the value.
    let ofCanonicalText (profile: EncodingProfile) (text: string) : Result<Digest, string> =
        if isNull text then
            Error "the text is null"
        elif Canonical.isCanonical (Rendering.ofProfile profile) text then
            Ok(mint text)
        else
            Error(
                "the text is not canonical under "
                + EncodingProfile.name profile
                + ", so its digest would not recompute from the value it reads as"
            )
