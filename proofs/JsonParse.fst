(*
   JsonParse — an F* model of Fuaran.Core's recursive-descent JSON PARSER, with the two guards and
   the error classification as machine-checked theorems (fuaran-core Phase 146 — the boundary
   the `WireDecode` model (Phase 135) named and left open).

   WHAT IS MODELLED. `Fuaran.Core.Json.read` at no bound but the cap (src/Fuaran.Core.Wire/Json.fs),
   clause for clause: `skipWs`, `expect`, `parseString` with its eight short escapes, the
   `\uXXXX` path and — since Phase 306 — its refusal of a lone or ill-ordered surrogate,
   `parseNumber` with the JSON number grammar (`Json.isJsonNumber`, also since Phase 306) and the
   Int32 and int53 token guards behind it, `parseLiteral`, and the mutual `parseValue` /
   `parseObject` / `parseArray` with the explicit depth counter — including the `EraseMemberNull`
   fork, which lives in the member loop and nowhere else. Since Phase 467 the TOKEN surface of
   `Reader` is modelled too (section 14): `peek`, the kind of the value due unread; `read_null`,
   the literal read on the host's rule; and the canonical reading over them, proved to be the
   strict parse. The entry point's trailing-input check is
   modelled too, because `TrailingCharacters` is the one classified failure the parser does NOT
   raise through its internal exception. Since Phase 465 the descent also takes a LIMITS record
   (F#: `JsonLimits`, through `Json.read`'s `ReadOptions`): a string-length bound counted in code points
   as the string is read, an items-per-array and a members-per-object bound checked before the
   item or member is read, and the document-byte bound checked before anything is — each spent as
   the depth cap is, and each refused as `LimitExceeded`, a kind the descent carries internally
   and that NEITHER entry point reports as malformed JSON (section 13).

   WHAT IS PROVED, AND WHAT IS NOT. The ladder states both, once: the rows of `../proofs.json`
   whose `evidence.model` is this file, each with its `statement` and its `boundary`. `README.md`
   renders them in this model's section.

   WHAT IS NOT MODELLED, AND WHY — the theorem's boundary.

     - THE BREACH'S PATH, AND THE DOCUMENT'S BYTE COUNT (Phase 465). Production reports a breach
       with the decode path to the container it was raised in; the model reports the SUFFIX, as it
       does for every refusal, and the path is checked by the decode vectors rather than proved.
       The byte bound is a comparison on a UTF-8 length this alphabet cannot express (`COther`
       carries a character of unknown width), so it enters as a verdict, `bytes_ok`, exactly as
       the float readback does — what is modelled is that a false verdict is refused before the
       descent reads a character, and as `RLimit LBytes`.

     - THE VALUE OF A `\uXXXX` ESCAPE. Its two GUARDS are modelled and proved — a truncated escape
       is `TruncatedUnicodeEscape`, a bad hex digit is `BadHexDigit`, and the position each reports
       is production's — but the code point the four digits denote is carried symbolically
       (`OUni`), not computed. Computing it needs integers, which the extraction deliberately does
       not carry (README, finding 2). This is the grammar path the phase's time box names: the
       classification is proved, the transliteration is sampled by the differential.

     - THE OPT-IN REPLACEMENT READING (`SurrogatePolicy.ReplaceEscapes`, Phase 793). The parser
       modelled here is the one under `SurrogatePolicy.Refuse`, which `Json.parse` and every named
       policy but `ReadOptions.replacingSurrogates` read by. A read that asks for an escape of an
       unpaired surrogate as U+FFFD is outside every theorem below; `JsonReaderTests` holds it to a
       reference reading over every string body of up to four pieces.

     - THE FLOAT READBACK IS OPAQUE. `System.Double.TryParse`'s verdict on a token — parses
       finitely, parses to a non-finite, does not parse, and (Phase 253) parses finitely to a double
       whose canonical layout IS the token — is a PARAMETER (`float_read`), exactly as Phase 135
       made `float i` a parameter and Phase 136 made the hash one. Nothing in this model looks
       inside a float; what it decides is WHICH of the outcomes each verdict leads to, and that is
       the parser's own logic rather than .NET's.

     - THE DEPTH CAP IS A LIST, and the rendered cap in the message is a string parameter. F*'s
       `int` does not survive this extraction (README, finding 2), so `depth >= maxDepth` is spelt
       as an exhausted `list unit` budget, one element per descent — the same device `Chain.fst`
       uses for a sequence number, for the same reason. Every non-negative cap is representable.

     - THE ALPHABET. A character is a constructor of `ch` — one per character the parser
       DISTINGUISHES, plus `COther`, which carries the character verbatim as a string. So an
       arbitrary character is not abstracted away (two different `COther`s are different), but the
       model reads a `list ch` where production reads a .NET string, and the differential's bridge
       is what says those are the same sequence.

     - WHAT THE PARSER PRODUCES FOR A NUMBER is its TOKEN, not its value: `JInt`/`JFloat` carry the
       characters production handed to `Int32.TryParse` / `Double.TryParse`. Which CONSTRUCTOR is
       chosen is the guard under test and is modelled exactly; the numeral's value is .NET's to
       compute, and the differential compares it there.

   HOW TO READ IT. Every definition names its F# counterpart in the comment above it, and error
   MESSAGES are reproduced verbatim rather than classified, because the differential compares them:
   a model agreeing on the kind alone would not notice a parser that named the wrong expectation.
   The POSITION each failure reports is modelled as the input SUFFIX at the raise point, from which
   the host recovers production's index by subtraction — the one faithful way to carry a position
   through a model that has no integers.

   TERMINATION, which is the theorem rather than a formality. Every consuming parser carries
   `llen (rest) < llen (input)` in its RETURN TYPE; that refinement, and nothing else, is what lets
   the mutual group be accepted as `Tot`. The lexicographic order is `%[remaining input; phase]`
   with `parse_items` above `parse_value` above `parse_object`/`parse_array`, because those are the
   three edges that recurse at an unchanged input position.

   Apache-2.0, like everything beside it.
*)
module JsonParse

open Twin
open ListAlgebra

(* The parser is a large mutual group over a 47-constructor alphabet, so the default context makes
   the depth induction's queries expensive — 128s for the module, against 72s with upstream's
   context pruning, which is the successor to the proof hints the pinned release removed (README
   finding 1). The leg runs `--quake 3` three times from a cold cache, so that difference is worth
   having. Scoped here rather than added to `check.ps1`'s flags, for the reason `TreeOps.fst` gives
   at the same line: pruning changes which facts a query can see, so a module that has not been
   checked under it must not be switched to it as a side effect of another module's cost. *)
#set-options "--ext context_pruning"

(* ======================================================================================
   0. Lists, self-contained so the extraction needs only `Prims` and `ListAlgebra` (README, finding 2).
   ====================================================================================== *)

(* PROOF-ONLY — erased at extraction, and the measure every refinement below is written in. *)
[@@ noextract_to "FSharp"]
let rec llen (#a: Type) (l: list a) : Tot nat =
  match l with
  | [] -> 0
  | _ :: t -> 1 + llen t

let rec rev_app (#a: Type) (l acc: list a) : Tot (list a) (decreases l) =
  match l with
  | [] -> acc
  | x :: t -> rev_app t (x :: acc)

(* F#: `List.rev` — the one every accumulate-and-reverse walk here ends with, which is the shape
   `ResizeArray` + `List.ofSeq` has in production. *)
let rev (#a: Type) (l: list a) : Tot (list a) = rev_app l []

(* ======================================================================================
   1. The alphabet (F#: `char`, one constructor per character `Json.read`'s scanner
      distinguishes).

      `COther` carries the character itself, so a character the parser treats as ordinary is
      still ITSELF here — the model does not identify two of them. See the header's note.
   ====================================================================================== *)

type ch =
  (* whitespace — F#: `isWs` *)
  | CSpace | CTab | CNewline | CReturn
  (* structural *)
  | CQuote | CBackslash | CSlash
  | CLBrace | CRBrace | CLBrack | CRBrack | CColon | CComma
  (* numeric punctuation *)
  | CMinus | CPlus | CDot
  (* digits *)
  | CD0 | CD1 | CD2 | CD3 | CD4 | CD5 | CD6 | CD7 | CD8 | CD9
  (* the lowercase letters the parser reads: a-f are hex digits; l n r s t u spell the three
     literals and the short escapes *)
  | CLa | CLb | CLc | CLd | CLe | CLf | CLl | CLn | CLr | CLs | CLt | CLu
  (* the uppercase hex digits; CUe is also the exponent marker 'E' *)
  | CUa | CUb | CUc | CUd | CUe | CUf
  (* every other character, carried verbatim *)
  | COther : c:string -> ch
  (* a RAW surrogate code unit — U+D800-U+DBFF and U+DC00-U+DFFF — carried verbatim (Phase 306).
     The two are constructors rather than `COther`s because `parseString` distinguishes them: a
     string is well-formed UTF-16 or it is refused. Which class a raw unit is in is the bridge's
     to say, exactly as which character a `COther` carries is. *)
  | CHiSur : c:string -> ch
  | CLoSur : c:string -> ch
  (* a RAW C0 control unit other than the three whitespace ones above - U+0000-U+001F less tab,
     line feed and carriage return - carried verbatim with the `U+00XX` spelling production names
     it by (Phase 462). A constructor rather than a `COther` because `parseString` distinguishes
     it: a raw control inside a string is refused. Which units are controls, and the spelling, is
     the bridge's to say, exactly as a surrogate's class is. *)
  | CCtrl : c:string -> code:string -> ch

(* The one-character spelling, for the messages that name a character. F#: `string c`. *)
let ch_str (c: ch) : Tot string =
  match c with
  | CSpace -> " " | CTab -> "\t" | CNewline -> "\n" | CReturn -> "\r"
  | CQuote -> "\"" | CBackslash -> "\\" | CSlash -> "/"
  | CLBrace -> "{" | CRBrace -> "}" | CLBrack -> "[" | CRBrack -> "]"
  | CColon -> ":" | CComma -> ","
  | CMinus -> "-" | CPlus -> "+" | CDot -> "."
  | CD0 -> "0" | CD1 -> "1" | CD2 -> "2" | CD3 -> "3" | CD4 -> "4"
  | CD5 -> "5" | CD6 -> "6" | CD7 -> "7" | CD8 -> "8" | CD9 -> "9"
  | CLa -> "a" | CLb -> "b" | CLc -> "c" | CLd -> "d" | CLe -> "e" | CLf -> "f"
  | CLl -> "l" | CLn -> "n" | CLr -> "r" | CLs -> "s" | CLt -> "t" | CLu -> "u"
  | CUa -> "A" | CUb -> "B" | CUc -> "C" | CUd -> "D" | CUe -> "E" | CUf -> "F"
  | COther s -> s
  | CHiSur s -> s
  | CLoSur s -> s
  | CCtrl s _ -> s

let rec chs_str (l: list ch) : Tot string (decreases l) =
  match l with
  | [] -> ""
  | c :: t -> ch_str c ^ chs_str t

(* F#: `isWs`. *)
let is_ws (c: ch) : Tot bool = c = CSpace || c = CTab || c = CNewline || c = CReturn

(* F#: `c < ' '` in `parseString`'s run scanner (Phase 462) - the three whitespace controls, which
   the alphabet distinguishes for `isWs`, and every other raw control, which it carries as `CCtrl`. *)
let is_ctrl (c: ch) : Tot bool = c = CTab || c = CNewline || c = CReturn || CCtrl? c

(* The `U+00XX` spelling of a control, as the refusal names it: the three whitespace ones are
   spelt here, every other arrives spelt by the bridge. *)
let ctrl_code (c: ch) : Tot string =
  match c with
  | CTab -> "U+0009"
  | CNewline -> "U+000A"
  | CReturn -> "U+000D"
  | CCtrl _ code -> code
  | _ -> ""

let is_digit (c: ch) : Tot bool =
  c = CD0 || c = CD1 || c = CD2 || c = CD3 || c = CD4 ||
  c = CD5 || c = CD6 || c = CD7 || c = CD8 || c = CD9

(* F#: the accept set of `hexDigit`, whose reject arm is the `BadHexDigit` failure. The VALUE is
   not computed — see the header's note on `\uXXXX`. *)
let is_hex (c: ch) : Tot bool =
  is_digit c ||
  c = CLa || c = CLb || c = CLc || c = CLd || c = CLe || c = CLf ||
  c = CUa || c = CUb || c = CUc || c = CUd || c = CUe || c = CUf

(* F#: the eight arms of `parseString`'s escape match that are not `'u'`. *)
let is_short_escape (c: ch) : Tot bool =
  c = CQuote || c = CBackslash || c = CSlash ||
  c = CLn || c = CLr || c = CLt || c = CLb || c = CLf

(* F#: `peek () = 'e' || peek () = 'E'`. *)
let is_exp (c: ch) : Tot bool = c = CLe || c = CUe

(* ======================================================================================
   2. The value model (F#: `JVal`), and the classified failure (F#: `JsonErrorKind`).
   ====================================================================================== *)

(* A character of a DECODED string. `OLit` is a character copied through; `OEsc` is a short
   escape, keyed by the letter that spelled it; `OUni` carries a `\uXXXX`'s four hex digits
   rather than the code point they denote (header). *)
type och =
  | OLit : c:ch -> och
  | OEsc : e:ch -> och
  | OUni : h1:ch -> h2:ch -> h3:ch -> h4:ch -> och

(* F#: `JVal`. The two numeric cases carry the TOKEN — which constructor was chosen is the guard
   under test; the numeral's value is .NET's (header). *)
type jval =
  | JStr   : s:list och -> jval
  | JInt   : tok:list ch -> jval
  | JBool  : b:bool -> jval
  | JFloat : tok:list ch -> jval
  | JArr   : items:list jval -> jval
  | JObj   : fields:list (list och & jval) -> jval

(* F#: `JsonLimit` (Phase 465) — which bound a breach passed. *)
type limit =
  | LDepth
  | LString
  | LItems
  | LMembers
  | LBytes

(* F#: `JsonErrorKind` — all thirteen cases, in declaration order — and ONE more the descent
   carries internally. `LimitExceeded` is F#'s second scanner exception (`JsonLimitError`), not a
   case of `JsonErrorKind`: `parse` cannot produce it (its bounds are `Unbounded`, and
   `bounds_confined` says the kind arises only under a bound that is set), and `parse_limited`
   lifts it to `RLimit` before it is reported. Section 13. *)
type ekind =
  | UnexpectedChar
  | UnexpectedEndOfInput
  | ExpectedToken
  | UnterminatedString
  | UnterminatedEscape
  | TruncatedUnicodeEscape
  | BadEscape
  | BadHexDigit
  | MalformedNumber
  | NullNotRepresentable
  | MaxDepthExceeded
  | TrailingCharacters
  | DuplicateMember
  | LimitExceeded : l:limit -> ekind

(* F#: one field of `JsonLimits` (Phase 465). `Unbounded` is the `Int32.MaxValue` production
   passes for an entry point that states no such limit; a bounded one is spent as the depth cap
   is — one element per unit counted — for the reason the header gives (the extraction carries no
   integers). *)
type bound =
  | Unbounded : bound
  | Bounded : m:list unit -> bound

(* F#: the three fields of `JsonLimits` the DESCENT enforces. The depth cap stays the budget `b`
   every parser already threads; the byte bound is the entry point's (`parse_limited`). *)
type lims = { lstr: bound; litems: bound; lmembers: bound }

(* F#: `JsonLimits.depthOnly` — the record every pre-existing entry point runs under. *)
let unbounded: lims = { lstr = Unbounded; litems = Unbounded; lmembers = Unbounded }

(* F#: `count >= max` — a count that stands at `acc` (the units, items or members taken so far,
   AS A LIST: the string reader counts in `unit`s, the two loops hand their accumulators) has used
   the bound up, so the NEXT one breaches it. Checked BEFORE that next thing is read, which is
   §21.2's "on the way down": nothing past the bound is ever read or built. Spelt by walking the
   two lists together, because `llen` is proof-only (section 0); the refinement is what the
   proofs read. *)
let rec spent_by (#a: Type) (m: list unit) (acc: list a)
  : Tot (b: bool { b == (llen acc >= llen m) }) (decreases m) =
  match m, acc with
  | [], _ -> true
  | _, [] -> false
  | _ :: mt, _ :: at -> spent_by mt at

let spent (#a: Type) (bd: bound) (acc: list a)
  : Tot (b: bool { b == (match bd with Unbounded -> false | Bounded m -> llen acc >= llen m) }) =
  match bd with
  | Unbounded -> false
  | Bounded m -> spent_by m acc

(* F#: `NullPolicy`. *)
type policy =
  | RejectNull
  | EraseMemberNull

(* What a sub-parser returns: a value plus the REMAINING input, or a classified failure at the
   suffix production's `i` pointed at when it raised. F#: the `JVal` returned and `i` advanced, or
   `raise (JsonParseError(kind, msg, i))`. *)
type pres (a: Type) =
  | POk  : v:a -> rest:list ch -> pres a
  | PErr : k:ekind -> msg:string -> at:list ch -> pres a

(* F#: the entry point's `Result<JVal, JsonError>`. `at` is the suffix; the host recovers
   `JsonError.Position` as `input.Length - llen at`. *)
type jresult =
  | ROk  : v:jval -> jresult
  | RErr : k:ekind -> msg:string -> at:list ch -> jresult
  (* F#: `JsonRefusal.LimitExceeded` (Phase 465) — a DISTINCT outcome, never a `JsonError`: the
     limit passed and the suffix at the breach. Only `parse_limited` produces it. *)
  | RLimit : l:limit -> at:list ch -> jresult

(* ---- the messages, verbatim from Json.fs ---- *)

let msg_expect_char (c: ch) : Tot string = "expected '" ^ ch_str c ^ "'"
let msg_expect_lit (l: string) : Tot string = "expected '" ^ l ^ "'"
let msg_unexpected_char (c: ch) : Tot string = "unexpected character '" ^ ch_str c ^ "'"
let msg_bad_escape (e: ch) : Tot string = "bad escape '\\" ^ ch_str e ^ "'"
let msg_malformed (tok: list ch) : Tot string = "malformed number: " ^ chs_str tok

(* F#: the two refusals of `parseString`'s `append` (and of its closing quote), verbatim. *)
let msg_lone_high: string = "ill-formed string: a high surrogate not followed by a low surrogate"
let msg_lone_low: string = "ill-formed string: a low surrogate with no high surrogate before it"

let msg_nonfinite (tok: list ch) : Tot string =
  "number outside the finite double range; it cannot round-trip on the wire: " ^ chs_str tok

let msg_int53 (tok: list ch) : Tot string =
  "integer literal outside the int53 safe range (|n| > 2^53); it cannot round-trip without precision loss: "
  ^ chs_str tok

let msg_null_strict: string = "null is not representable in the Fuaran wire JVal model"

(* F#: the two Phase 462 refusals, verbatim. *)
let msg_ctrl (c: ch) : Tot string = "unescaped control character " ^ ctrl_code c ^ " in a string"
let msg_duplicate: string = "repeated member name in one object"

let msg_null_tolerant: string =
  "null is not representable in the Fuaran wire JVal model, and this position has no absence to erase it to (only an object-member null is erased)"

(* F#: `"max nesting depth " + string maxDepth + " exceeded"`. The rendered cap is a parameter for
   the same reason the cap itself is a list — see the header. *)
let msg_depth (rendered_cap: string) : Tot string =
  "max nesting depth " ^ rendered_cap ^ " exceeded"

(* A limit breach carries no sentence: production's `JsonLimitBreach` is typed (the limit, the
   declared value, the path, the position) and never echoes the input. The descent's internal
   carrier spells its message empty for that reason. *)
let msg_limit: string = ""

(* ======================================================================================
   3. The two numeric guards, WITHOUT integers.

      Production compares the digit string against a decimal LITERAL; the model compares the digit
      LIST against that literal's digits. The `16` and the `10` disappear: each is the length of
      its own limit, which is exactly why production writes it.
   ====================================================================================== *)

let rec len_lt (x y: list ch) : Tot bool (decreases x) =
  match x, y with
  | [], [] -> false
  | [], _ :: _ -> true
  | _ :: _, [] -> false
  | _ :: xt, _ :: yt -> len_lt xt yt

let rec len_eq (x y: list ch) : Tot bool (decreases x) =
  match x, y with
  | [], [] -> true
  | [], _ :: _ -> false
  | _ :: _, [] -> false
  | _ :: xt, _ :: yt -> len_eq xt yt

[@@ noextract_to "FSharp"]
let rec len_lt_spec (x y: list ch)
  : Lemma (ensures len_lt x y == (llen x < llen y)) (decreases x) [SMTPat (len_lt x y)] =
  match x, y with
  | _ :: xt, _ :: yt -> len_lt_spec xt yt
  | _ -> ()

[@@ noextract_to "FSharp"]
let rec len_eq_spec (x y: list ch)
  : Lemma (ensures len_eq x y == (llen x = llen y)) (decreases x) [SMTPat (len_eq x y)] =
  match x, y with
  | _ :: xt, _ :: yt -> len_eq_spec xt yt
  | _ -> ()

let rec mem_ch (c: ch) (l: list ch) : Tot bool (decreases l) =
  match l with
  | [] -> false
  | x :: t -> x = c || mem_ch c t

(* The digits in ascending order, and `after` — the suffix strictly beyond a digit. Together they
   are the digit ORDER, spelled without a numeral. *)
let digits_asc: list ch = [CD0; CD1; CD2; CD3; CD4; CD5; CD6; CD7; CD8; CD9]

let rec after (c: ch) (l: list ch) : Tot (list ch) (decreases l) =
  match l with
  | [] -> []
  | x :: t -> if x = c then t else after c t

let digit_lt (a b: ch) : Tot bool = mem_ch b (after a digits_asc)

(* F#: `System.String.CompareOrdinal(digits, limit) <= 0`, which production only ever evaluates at
   equal lengths — and for equal-length digit strings ordinal order IS numeric order. *)
let rec dig_le (x y: list ch) : Tot bool (decreases x) =
  match x, y with
  | [], [] -> true
  | a :: xt, b :: yt -> if a = b then dig_le xt yt else digit_lt a b
  | _ -> false

(* Leading zeros removed, keeping one digit. This is what `Int32.TryParse` does to a digit string
   (it reads the VALUE), and it is precisely what production's int53 test does NOT do — which is
   the finding in the header. *)
let rec strip0 (d: list ch)
  : Tot (r: list ch { llen r <= llen d /\ (r == d \/ llen r < llen d) }) (decreases d) =
  match d with
  | CD0 :: t -> if Nil? t then d else strip0 t
  | _ -> d

(* 9007199254740992 = 2^53 — F#: the literal in `parseNumber`'s int53 comparison. *)
let lim_i53: list ch = [CD9; CD0; CD0; CD7; CD1; CD9; CD9; CD2; CD5; CD4; CD7; CD4; CD0; CD9; CD9; CD2]

(* 2147483647 / 2147483648 — the Int32 range `System.Int32.TryParse` accepts. *)
let lim_i32_pos: list ch = [CD2; CD1; CD4; CD7; CD4; CD8; CD3; CD6; CD4; CD7]
let lim_i32_neg: list ch = [CD2; CD1; CD4; CD7; CD4; CD8; CD3; CD6; CD4; CD8]

(* F#: `digits.Length < 16 || (digits.Length = 16 && CompareOrdinal(digits, "9007199254740992") <= 0)`
   — production's guard, on production's RAW digit string. *)
let int53_safe (d: list ch) : Tot bool =
  len_lt d lim_i53 || (len_eq d lim_i53 && dig_le d lim_i53)

(* The same test on the VALUE the digits denote. The two differ exactly on a leading-zero token,
   and that difference is `int53_guard_conservative` below. *)
let int53_safe_value (d: list ch) : Tot bool = int53_safe (strip0 d)

(* F#: `Json.readInt32 tok` — `Int32.TryParse` under the INVARIANT culture with a leading sign and
   digits and nothing else (Phase 299) — at the level this model works: does the token name a
   value in the Int32 range? A token with no digit at all (`-`) does not. The test is LEXICAL and
   so culture-free by construction; until Phase 299 production's reader was the ambient-culture
   one, which under a culture whose negative sign is not U+002D refused `-5`, and this definition
   then described a function production was not running. The differential's fa-IR and he-IL leg
   is what holds the two together. *)
let int32_fits (neg: bool) (d: list ch) : Tot bool =
  let s = strip0 d in
  let lim = if neg then lim_i32_neg else lim_i32_pos in
  not (Nil? s) && (len_lt s lim || (len_eq s lim && dig_le s lim))

(* ======================================================================================
   4. The scanners (F#: `skipWs`, `expect`, `parseString`, `parseNumber`).

      Each carries its consumption in its RETURN TYPE — the termination argument for section 5,
      and the confinement of the error kinds it can raise, which is half of `error_kind_exhaustive`.
   ====================================================================================== *)

(* The kinds `parseString` can raise. Every other kind arising inside a string would be a defect
   this refinement catches at the definition rather than in a test. *)
let str_kind (k: ekind) : Tot bool =
  k = ExpectedToken || k = UnterminatedString || k = UnterminatedEscape ||
  k = TruncatedUnicodeEscape || k = BadEscape || k = BadHexDigit ||
  k = LimitExceeded LString

(* The string bound's CONFINEMENT (Phase 465): its breach arises only under a bound that is set.
   Carried in `string_body`'s and `parse_string`'s return types, so `parse` — which passes
   `Unbounded` — is seen by the type-checker never to meet it. *)
let str_confined (#a: Type) (lstr: bound) (r: pres a) : Tot bool =
  match r with
  | PErr (LimitExceeded LString) _ _ -> Bounded? lstr
  | _ -> true

(* F#: `skipWs`. *)
let rec skip_ws (s: list ch) : Tot (r: list ch { llen r <= llen s }) (decreases s) =
  match s with
  | [] -> []
  | c :: t -> if is_ws c then skip_ws t else s

(* F#: `expect c` — the failure captures `i` UNADVANCED, so the suffix is the one it was given. *)
let expect (c: ch) (s: list ch)
  : Tot (r: pres unit { (POk? r ==> llen (POk?.rest r) < llen s) /\
                        (PErr? r ==> PErr?.k r == ExpectedToken) }) =
  match s with
  | x :: t -> if x = c then POk () t else PErr ExpectedToken (msg_expect_char c) s
  | [] -> PErr ExpectedToken (msg_expect_char c) s

(* ---- well-formed UTF-16, without integers (Phase 299's refusal; modelled by Phase 306) ----

   F#: `isHighSurrogate` / `isLowSurrogate`, on the unit `append` is handed. The model has no code
   points, and does not need them: whether a unit is a surrogate is decided by what SPELLS it. A
   raw unit is one of the two surrogate constructors or it is not. A `\uXXXX` escape is a
   surrogate exactly when its first hex digit is `D` and its second is `8`-`F` — `8`-`B` the high
   half, `C`-`F` the low — which is the range test read off the digits. A short escape is never
   one: the eight it can spell are all below U+0080. *)
type sclass =
  | SNone
  | SHigh
  | SLow

let lit_class (c: ch) : Tot sclass =
  match c with
  | CHiSur _ -> SHigh
  | CLoSur _ -> SLow
  | _ -> SNone

let uni_class (a b: ch) : Tot sclass =
  if a = CLd || a = CUd then
    (if b = CD8 || b = CD9 || b = CLa || b = CLb || b = CUa || b = CUb then SHigh
     else if b = CLc || b = CLd || b = CLe || b = CLf ||
             b = CUc || b = CUd || b = CUe || b = CUf then SLow
     else SNone)
  else SNone

(* The class of a DECODED character — what `append` saw when it was handed this one. *)
let och_class (o: och) : Tot sclass =
  match o with
  | OLit c -> lit_class c
  | OEsc _ -> SNone
  | OUni a b _ _ -> uni_class a b

(* F#: the two tests `append` opens with. `pending` is `pendingHigh` — the last unit appended was
   a high surrogate still waiting for its low half. `Some` is the refusal's message. *)
let sur_fault (pending: bool) (cls: sclass) : Tot (option string) =
  if pending && cls <> SLow then Some msg_lone_high
  else if not pending && cls = SLow then Some msg_lone_low
  else None

(* F#: the body of `parseString`'s `while not fin` loop. The escape arms are in production's own
   order, and each failure's suffix is the one production's `i` pointed at when it raised: the
   truncated-escape and bad-hex-digit failures are AFTER `\u` (the two characters are consumed
   before the length test), and `BadEscape` is after the escape letter too.

   THE SURROGATE REFUSAL (Phase 299) is `append`'s, and it fires AFTER the unit is consumed — a raw
   character after `i <- i + 1`, a short escape after its letter, a `\u` escape after `i <- i + 4`
   — so its suffix is what follows the unit. A closing quote met while a high surrogate is pending
   is the same refusal, after the quote. The end-of-input test runs first in production's loop, so
   an unterminated string is `UnterminatedString` whatever is pending.

   THE STRING BOUND (Phase 465) is `check`'s third test, after the two surrogate tests and before
   the unit is appended: `n` is the CODE POINTS taken so far (§21.6's unit — a low half that
   completes a pending high is not a new one, so it is counted exactly when nothing is pending),
   and a unit that would be the `max + 1`-th is refused after it, at the suffix the surrogate
   refusal would report, before anything is built from it. *)
let rec string_body (lstr: bound) (n: list unit) (pending: bool) (acc: list och) (s: list ch)
  : Tot (r: pres (list och) { (POk? r ==> llen (POk?.rest r) < llen s) /\
                              (PErr? r ==> str_kind (PErr?.k r)) /\ str_confined lstr r })
        (decreases s) =
  (* `check u`'s count: the unit is a code point of its own unless it completes a pending pair. *)
  let n' = if pending then n else () :: n in
  let over = not pending && spent lstr n in
  match s with
  | [] -> PErr UnterminatedString "unterminated string" []
  | CQuote :: t -> if pending then PErr BadEscape msg_lone_high t else POk (rev acc) t
  | CBackslash :: t ->
    (match t with
     | [] -> PErr UnterminatedEscape "unterminated escape" []
     | CLu :: u ->
       (match u with
        | a :: b :: c :: d :: r ->
          if is_hex a && is_hex b && is_hex c && is_hex d then
            (match sur_fault pending (uni_class a b) with
             | Some m -> PErr BadEscape m r
             | None ->
               if over then PErr (LimitExceeded LString) msg_limit r
               else string_body lstr n' (uni_class a b = SHigh) (OUni a b c d :: acc) r)
          else
            (* F# evaluates the four `hexDigit` calls left to right and `fail` captures `i`, which
               `i <- i + 4` has not yet advanced — so the position is the FIRST hex digit whichever
               of the four is bad. *)
            PErr BadHexDigit "bad hex digit in \\u escape" u
        | _ -> PErr TruncatedUnicodeEscape "truncated \\u escape" u)
     | e :: u ->
       if is_short_escape e then
         (match sur_fault pending SNone with
          | Some m -> PErr BadEscape m u
          | None ->
            if over then PErr (LimitExceeded LString) msg_limit u
            else string_body lstr n' false (OEsc e :: acc) u)
       else PErr BadEscape (msg_bad_escape e) u)
  | c :: t ->
    (* Phase 462: a raw control is refused AT the character, before the surrogate test - production's
       `scanRun` tests `c < ' '` before it advances `i` and before `check`. *)
    if is_ctrl c then PErr BadEscape (msg_ctrl c) s
    else
      (match sur_fault pending (lit_class c) with
       | Some m -> PErr BadEscape m t
       | None ->
         if over then PErr (LimitExceeded LString) msg_limit t
         else string_body lstr n' (lit_class c = SHigh) (OLit c :: acc) t)

(* F#: `parseString`. `pendingHigh` starts false, and the code-point count at zero. *)
let parse_string (lstr: bound) (s: list ch)
  : Tot (r: pres (list och) { (POk? r ==> llen (POk?.rest r) < llen s) /\
                              (PErr? r ==> str_kind (PErr?.k r)) /\ str_confined lstr r }) =
  match expect CQuote s with
  | PErr k m a -> PErr k m a
  | POk _ t -> string_body lstr [] false [] t

(* F#: the three `while … digit` loops of `parseNumber`. *)
let rec take_digits (s: list ch)
  : Tot (p: (list ch & list ch) { llen (snd p) <= llen s /\
                                  (Cons? (fst p) ==> llen (snd p) < llen s) })
        (decreases s) =
  match s with
  | d :: t ->
    if is_digit d then
      let (ds, r) = take_digits t in
      (d :: ds, r)
    else ([], s)
  | [] -> ([], s)

(* F#: the token scan of `parseNumber` — optional sign, integer digits, optional fraction,
   optional exponent — returning the token, whether it is a FLOAT token, and the rest. It consumes
   at least one character, because `parseValue` only reaches it on `-` or a digit. *)
let scan_number (s: list ch)
  : Tot (p: (list ch & bool & list ch) { let (_, _, r) = p in llen r <= llen s })
  =
  let (neg, s1) = (match s with CMinus :: t -> ([CMinus], t) | _ -> ([], s)) in
  let (ints, s2) = take_digits s1 in
  let (frac, isf1, s3) =
    (match s2 with
     | CDot :: t -> let (fs, r) = take_digits t in (CDot :: fs, true, r)
     | _ -> ([], false, s2)) in
  let (expo, isf2, s4) =
    (match s3 with
     | e :: t ->
       if is_exp e then
         (match t with
          | sg :: u ->
            if sg = CPlus || sg = CMinus then
              let (ds, r) = take_digits u in (e :: sg :: ds, true, r)
            else let (ds, r) = take_digits t in (e :: ds, true, r)
          | [] -> ([e], true, []))
       else ([], false, s3)
     | [] -> ([], false, s3)) in
  (app neg (app ints (app frac expo)), isf1 || isf2, s4)

(* The verdicts `System.Double.TryParse` plus the finiteness gate can reach, with the finite one
   split by Phase 253: `FCanonical` is a finite double whose canonical float layout
   (`FloatLayout.finite`) IS the token, `FFinite` any other finite read. A PARAMETER: see the
   header's note on opacity — which layout .NET writes is .NET's to compute, as the read is. *)
type freadv =
  | FFinite
  | FNonFinite
  | FUnparsable
  | FCanonical

(* F#: `Json.isJsonNumber` (Phase 299) — the JSON number grammar, exactly (RFC 8259 §6): an
   optional `-`; then `0`, or a non-zero digit and any digits after it; then, optionally, a `.`
   and at least one digit; then, optionally, `e` or `E`, an optional sign and at least one digit —
   in production's own three steps. (The grammar is not written here as a regular expression: its
   star-then-parenthesis would close this comment.) `after_int` is the integer part: a lone `0`, or a non-zero
   digit and the digits after it — so a leading zero leaves digits unread and the token fails the
   final `k = n`. `after_frac` and `after_exp` each take their optional part and at least one
   digit of it. *)
let after_int (s: list ch) : Tot (option (list ch)) =
  match s with
  | CD0 :: t -> Some t
  | d :: _ -> if is_digit d then Some (snd (take_digits s)) else None
  | [] -> None

let after_frac (s: list ch) : Tot (option (list ch)) =
  match s with
  | CDot :: t -> let (ds, r) = take_digits t in if Cons? ds then Some r else None
  | _ -> Some s

let after_exp (s: list ch) : Tot (option (list ch)) =
  match s with
  | e :: t ->
    if is_exp e then
      (let u = (match t with
                | sg :: v -> if sg = CPlus || sg = CMinus then v else t
                | [] -> t) in
       let (ds, r) = take_digits u in
       if Cons? ds then Some r else None)
    else Some s
  | [] -> Some s

let is_json_number (tok: list ch) : Tot bool =
  let start = (match tok with CMinus :: t -> t | _ -> tok) in
  match after_int start with
  | None -> false
  | Some s1 ->
    (match after_frac s1 with
     | None -> false
     | Some s2 ->
       (match after_exp s2 with
        | None -> false
        | Some s3 -> Nil? s3))

(* What `parseNumber` decides once the token is scanned, in production's own branch order: the
   grammar first (Phase 299 — a token outside it is `malformed number: <tok>` before anything
   reads it), then the two numeric guards. *)
let classify_number (float_read: list ch -> freadv) (tok: list ch) (isf: bool)
  : Tot (r: pres jval { PErr? r ==> PErr?.k r == MalformedNumber }) =
  let (neg, digits) = (match tok with CMinus :: t -> (true, t) | _ -> (false, tok)) in
  if not (is_json_number tok) then PErr MalformedNumber (msg_malformed tok) []
  else if isf then
    (match float_read tok with
     | FFinite -> POk (JFloat tok) []
     | FCanonical -> POk (JFloat tok) []
     | FNonFinite -> PErr MalformedNumber (msg_nonfinite tok) []
     | FUnparsable -> PErr MalformedNumber (msg_malformed tok) [])
  else if int32_fits neg digits then POk (JInt tok) []
  else if int53_safe digits then
    (* F#: the SECOND `Double.TryParse`, which has no finiteness gate — an int53-safe token cannot
       overflow a double, and the model reproduces the absence rather than repairing it. *)
    (match float_read tok with
     | FUnparsable -> PErr MalformedNumber (msg_malformed tok) []
     | _ -> POk (JFloat tok) [])
  else
    (* F#: the THIRD `Double.TryParse` (Phase 253) — past 2^53 the token is read exactly when it is
       the canonical layout of the finite double it reads as, and refused by the guard otherwise. *)
    (match float_read tok with
     | FCanonical -> POk (JFloat tok) []
     | _ -> PErr MalformedNumber (msg_int53 tok) [])

(* F#: `parseNumber` whole. Both failures fire AFTER the token scan, so their position is the end
   of the token — which is where production's `i` stands when `fail` captures it. *)
let parse_number (float_read: list ch -> freadv) (s: list ch)
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) <= llen s) /\
                        (PErr? r ==> PErr?.k r == MalformedNumber) }) =
  let (tok, isf, rest) = scan_number s in
  match classify_number float_read tok isf with
  | POk v _ -> POk v rest
  | PErr k m _ -> PErr k m rest

(* ======================================================================================
   5. The recursive descent (F#: `parseValue` / `parseObject` / `parseArray`), with the depth
      counter and the `EraseMemberNull` fork.

      Two refinements ride every signature. `llen rest < llen s` is the termination argument. And
      `MaxDepthExceeded ==> starts_container at` is the DEPTH GUARD'S CONFINEMENT: the kind is
      raised at a `{` or a `[` and nowhere else, checked at every call site by the type-checker
      rather than asserted once by a lemma.
   ====================================================================================== *)

let starts_container (s: list ch) : Tot bool =
  match s with
  | CLBrace :: _ -> true
  | CLBrack :: _ -> true
  | _ -> false

(* Every kind except `TrailingCharacters`, which the entry point raises and the descent cannot. *)
let val_kind (k: ekind) : Tot bool = k <> TrailingCharacters

let depth_confined (#a: Type) (r: pres a) : Tot bool =
  match r with
  | PErr k _ at -> val_kind k && (k <> MaxDepthExceeded || starts_container at)
  | POk _ _ -> true

(* THE BOUNDS' CONFINEMENT (Phase 465), the third refinement every descent signature carries: a
   breach of a bound arises only under that bound being SET, the depth breach rides
   `MaxDepthExceeded` (the kind the cap has always raised; `parse_limited` lifts it), and the byte
   bound never arises in the descent at all. So `parse`, which passes `unbounded`, is seen by the
   type-checker to raise none of them, which is what keeps its thirteen kinds thirteen. *)
let bounds_confined (#a: Type) (lim: lims) (r: pres a) : Tot bool =
  match r with
  | PErr (LimitExceeded LString) _ _ -> Bounded? lim.lstr
  | PErr (LimitExceeded LItems) _ _ -> Bounded? lim.litems
  | PErr (LimitExceeded LMembers) _ _ -> Bounded? lim.lmembers
  | PErr (LimitExceeded LDepth) _ _ -> false
  | PErr (LimitExceeded LBytes) _ _ -> false
  | _ -> true

(* F#: the `tolerateMemberNull && i + 4 <= n && input.Substring(i, 4) = "null"` test, and the
   `i <- i + 4` it guards — the ONE place in the parser that erases anything. *)
let drop_null4 (s: list ch) : Tot (o: option (list ch) { Some? o ==> llen (Some?.v o) < llen s }) =
  match s with
  | CLn :: CLu :: CLl :: CLl :: t -> Some t
  | _ -> None

(* F#: the member-name set `objectLoop` keeps (Phase 462) - whether `k` names a member already
   accumulated. The accumulator IS the set: a member erased under `EraseMemberNull` was never
   accumulated, so it is not an occurrence (DECISIONS.md D157). *)
let rec has_key (k: list och) (fs: list (list och & jval)) : Tot bool (decreases fs) =
  match fs with
  | [] -> false
  | (k', _) :: t -> k = k' || has_key k t

let rec parse_value
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit) (s: list ch)
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) < llen s) /\ depth_confined r /\
                        bounds_confined lim r })
        (decreases %[llen s; 2])
  =
  let w = skip_ws s in
  match w with
  | [] -> PErr UnexpectedEndOfInput "unexpected end of input" []
  | CQuote :: _ ->
    (match parse_string lim.lstr w with
     | PErr k m a -> PErr k m a
     | POk cs r -> POk (JStr cs) r)
  | CLBrace :: _ -> parse_object float_read cap lim tol b w
  | CLBrack :: _ -> parse_array float_read cap lim tol b w
  (* F#: `parseLiteral "true" (JBool true)`, inlined — the model has the four characters where
     production has a `Substring` comparison, and the failure's position is the same. *)
  | CLt :: CLr :: CLu :: CLe :: t -> POk (JBool true) t
  | CLt :: _ -> PErr ExpectedToken (msg_expect_lit "true") w
  | CLf :: CLa :: CLl :: CLs :: CLe :: t -> POk (JBool false) t
  | CLf :: _ -> PErr ExpectedToken (msg_expect_lit "false") w
  (* F#: the `'n'` arm. Under the tolerant policy a MEMBER null never reaches here — the member
     loop absorbs it — so a null arriving here has no absence to erase it to, and says so. The four
     characters decide, as for `true` and `false`: any other text beginning with `n` is the
     literal's own refusal at its first character (Phase 733). *)
  | CLn :: CLu :: CLl :: CLl :: _ ->
    PErr NullNotRepresentable (if tol then msg_null_tolerant else msg_null_strict) w
  | CLn :: _ -> PErr ExpectedToken (msg_expect_lit "null") w
  | c :: _ ->
    if c = CMinus || is_digit c then
      (match parse_number float_read w with
       | PErr k m a -> PErr k m a
       | POk v r -> POk v r)
    else PErr UnexpectedChar (msg_unexpected_char c) w

(* `w` is refined to a container position because `parseValue` only ever calls `parseObject` after
   matching `'{'` — and because that is what makes the depth error's CONFINEMENT checkable here
   rather than asserted about the caller. *)
and parse_object
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (w: list ch { starts_container w })
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) < llen w) /\ depth_confined r /\
                        bounds_confined lim r })
        (decreases %[llen w; 1])
  =
  (* F#: `if depth >= maxDepth then fail MaxDepthExceeded …`, BEFORE `expect '{'` — so the
     position is the brace itself, which is what `starts_container` above records. *)
  match b with
  | [] -> PErr MaxDepthExceeded (msg_depth cap) w
  | _ :: b' ->
    (match expect CLBrace w with
     | PErr k m a -> PErr k m a
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrace :: t2 -> POk (JObj []) t2
        | _ ->
          (match parse_members float_read cap lim tol b' [] t1 with
           | PErr k m a -> PErr k m a
           | POk fs r -> POk (JObj fs) r)))

and parse_array
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (w: list ch { starts_container w })
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) < llen w) /\ depth_confined r /\
                        bounds_confined lim r })
        (decreases %[llen w; 1])
  =
  match b with
  | [] -> PErr MaxDepthExceeded (msg_depth cap) w
  | _ :: b' ->
    (match expect CLBrack w with
     | PErr k m a -> PErr k m a
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrack :: t2 -> POk (JArr []) t2
        | _ ->
          (match parse_items float_read cap lim tol b' [] t1 with
           | PErr k m a -> PErr k m a
           | POk xs r -> POk (JArr xs) r)))

(* F#: the `while go` loop of `parseObject`. The budget it is given is already the CHILD's — the
   members' values sit one level down.

   THE MEMBERS BOUND (Phase 465) is tested after the loop's `skipWs` and BEFORE the key is read, at
   the key's opening quote: the members accumulated so far ARE the count (an erased member null was
   never accumulated and is not one, which is what keeps section 11's bridge true under it), and a
   member that would be the `max + 1`-th is refused before a character of it is read. *)
and parse_members
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Tot (r: pres (list (list och & jval)) { (POk? r ==> llen (POk?.rest r) <= llen s) /\
                                            depth_confined r /\ bounds_confined lim r })
        (decreases %[llen s; 0])
  =
  let w = skip_ws s in
  if spent lim.lmembers acc then PErr (LimitExceeded LMembers) msg_limit w
  else
  match parse_string lim.lstr w with
  | PErr k m a -> PErr k m a
  | POk key t ->
    let t1 = skip_ws t in
    (match expect CColon t1 with
     | PErr k m a -> PErr k m a
     | POk _ t2 ->
       let t3 = skip_ws t2 in
       let erased = if tol then drop_null4 t3 else None in
       (match erased with
        | Some t4 ->
          (* The member is consumed and NOT added — the object reads as though it were omitted. *)
          let t5 = skip_ws t4 in
          (match t5 with
           | CComma :: t6 -> parse_members float_read cap lim tol b acc t6
           | CRBrace :: t6 -> POk (rev acc) t6
           | _ -> PErr ExpectedToken "expected ',' or '}'" t5)
        | None ->
          (match parse_value float_read cap lim tol b t3 with
           | PErr k m a -> PErr k m a
           | POk v t4 ->
             (* Phase 462: a repeated name is refused when the member is ACCUMULATED - after its
                value is read, so a refusal inside the value still wins, and under the strict policy
                a repeated member whose value is `null` is the null's refusal. The position is the
                name's opening quote: production resets `i` to `keyAt`, the position after the
                loop's `skipWs`, which is `w`. *)
             if has_key key acc then PErr DuplicateMember msg_duplicate w
             else
               let t5 = skip_ws t4 in
               (match t5 with
                | CComma :: t6 -> parse_members float_read cap lim tol b ((key, v) :: acc) t6
                | CRBrace :: t6 -> POk (rev ((key, v) :: acc)) t6
                | _ -> PErr ExpectedToken "expected ',' or '}'" t5))))

(* F#: the `while go` loop of `parseArray`. Note it calls `parseValue` at the CURRENT position —
   the one edge in this group that recurses without consuming, which is why `parse_items` sits
   above `parse_value` in the termination order.

   THE ITEMS BOUND (Phase 465) is tested at the loop's head, BEFORE the item's value is read — at
   the position after the `[` (and its whitespace) or after the `,`, which is where production's
   `item ()` is called: the items accumulated so far are the count, and an item that would be the
   `max + 1`-th is refused before a character of it is read. *)
and parse_items
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list jval) (s: list ch)
  : Tot (r: pres (list jval) { (POk? r ==> llen (POk?.rest r) <= llen s) /\ depth_confined r /\
                               bounds_confined lim r })
        (decreases %[llen s; 3])
  =
  if spent lim.litems acc then PErr (LimitExceeded LItems) msg_limit s
  else
  match parse_value float_read cap lim tol b s with
  | PErr k m a -> PErr k m a
  | POk v t ->
    let t1 = skip_ws t in
    (match t1 with
     | CComma :: t2 -> parse_items float_read cap lim tol b (v :: acc) t2
     | CRBrack :: t2 -> POk (rev (v :: acc)) t2
     | _ -> PErr ExpectedToken "expected ',' or ']'" t1)

(* F#: the scanner's `document` (`Json.read`) — the value, then `skipWs`, then the leftover test.
   `TrailingCharacters` is the one classified failure NOT raised through `JsonParseError`: it is
   constructed here, from the leftover, which is why this model's theorems are stated about this entry point
   rather than about the raise sites. Runs the descent at NO bound (`unbounded`) — every
   pre-existing entry point does, and `bounds_confined` is what makes the `RErr k` arm below carry
   one of the thirteen kinds and never `LimitExceeded`. *)
let parse
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (s: list ch)
  : Tot jresult =
  let tol = EraseMemberNull? pol in
  match parse_value float_read cap unbounded tol b s with
  | PErr k m a -> RErr k m a
  | POk v r ->
    let r1 = skip_ws r in
    if Nil? r1 then ROk v else RErr TrailingCharacters "trailing characters" r1

(* F#: `Json.read` (Phase 465; one read since Phase 519). The byte verdict first — before a character is read,
   §21.7 — then the same descent under the record's bounds, and every breach LIFTED to `RLimit`:
   the depth cap's `MaxDepthExceeded` becomes `RLimit LDepth` at the same suffix (production
   converts the scanner's one depth refusal to the breach at the catch, with the path the scanner
   still holds), and each `LimitExceeded l` becomes `RLimit l`. What is left in `RErr` is exactly
   what `parse` reports: a breach is never malformed JSON. *)
let parse_limited
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (lim: lims)
  (bytes_ok: bool) (s: list ch)
  : Tot jresult =
  if not bytes_ok then RLimit LBytes s
  else
    let tol = EraseMemberNull? pol in
    match parse_value float_read cap lim tol b s with
    | PErr MaxDepthExceeded _ a -> RLimit LDepth a
    | PErr (LimitExceeded l) _ a -> RLimit l a
    | PErr k m a -> RErr k m a
    | POk v r ->
      let r1 = skip_ws r in
      if Nil? r1 then ROk v else RErr TrailingCharacters "trailing characters" r1

(* ======================================================================================
   6. THEOREM — TOTALITY.

      That the parser is `Tot` is carried by its type: F* admits the mutual group above only after
      showing every function is defined on every input of its domain and terminates. That is the
      content of this theorem and not a formality — a recursive-descent parser over a mutable index
      has no syntactic reason to stop, and the refinements in section 5 are the argument that it
      does. What the lemma ADDS is that the outcome is exactly one of the two, so there is no input
      for which the parser is silent and none for which it both accepts and refuses.
   ====================================================================================== *)

let parse_total (float_read: list ch -> freadv) (cap: string) (pol: policy)
                (b: list unit) (s: list ch)
  : Lemma (ensures (let r = parse float_read cap pol b s in
                    (ROk? r \/ RErr? r) /\ ~(ROk? r /\ RErr? r)))
  = ()

(* ======================================================================================
   7. THEOREM — THE DEPTH BOUND.

      Three statements, because the obvious one-line form is false. "Input nested past the bound
      fails with MaxDepthExceeded and never otherwise" ignores that the parser is left to right and
      the FIRST failure wins: `[bad, [[[…]]]]` is an `UnexpectedChar` however deep it goes. What is
      true, and is proved here:

        1. the kind is CONFINED to a container position — `depth_confined`, carried in every
           signature in section 5 and re-checked at every call site;
        2. on the canonical nesting family the boundary is EXACT, at every depth and for every
           suffix — `depth_bound_exact`;
        3. the bound does not touch what is not nested — `depth_bound_scalars_unaffected`.
   ====================================================================================== *)

(* The canonical family, generalised over the SUFFIX — which is what makes it inductive. A model
   that only spoke about whole documents would need a prefix-determinism lemma; a model that
   threads the tail needs none.

   The innermost value is the empty STRING rather than a number, deliberately: a number scan is
   greedy (`take_digits` runs to the first non-digit), so a numeric innermost value would make the
   statement depend on what the suffix begins with. A string ends at its closing quote whatever
   follows, which is what lets the suffix be arbitrary. *)
[@@ noextract_to "FSharp"]
let rec nest_arr_at (k: list unit) (rest: list ch) : Tot (list ch) (decreases k) =
  match k with
  | [] -> CQuote :: CQuote :: rest
  | _ :: t -> CLBrack :: nest_arr_at t (CRBrack :: rest)

[@@ noextract_to "FSharp"]
let nest_arr (k: list unit) : Tot (list ch) = nest_arr_at k []

(* One level of nesting is three unfoldings — `parse_value` into `parse_array` into `parse_items`
   and back — so the two inductions below need more fuel than the default 2. Scoped, per the
   README's note on `--ext context_pruning`: never in `check.ps1`. *)
#push-options "--fuel 6 --ifuel 3 --z3rlimit 60"

(* Enough budget: the parse accepts and leaves EXACTLY the suffix, at every depth. At NO bound,
   because the family is about the depth cap alone: an items bound of zero would refuse the inner
   array's one item (section 13 is where those bounds are stated). *)
[@@ noextract_to "FSharp"]
let rec nest_accepts
  (float_read: list ch -> freadv) (cap: string) (tol: bool) (b k: list unit) (rest: list ch)
  : Lemma (requires llen b >= llen k)
          (ensures (let r = parse_value float_read cap unbounded tol b (nest_arr_at k rest) in
                    POk? r /\ POk?.rest r == rest))
          (decreases k)
  =
  match k with
  | [] -> ()
  | _ :: kt ->
    (match b with
     | _ :: bt -> nest_accepts float_read cap tol bt kt (CRBrack :: rest)
     | [] -> ())

(* Too little budget: the parse refuses, and refuses with THIS kind — not with some other failure
   that happens to fire first, because there is nothing else wrong with the document. *)
[@@ noextract_to "FSharp"]
let rec nest_refuses
  (float_read: list ch -> freadv) (cap: string) (tol: bool) (b k: list unit) (rest: list ch)
  : Lemma (requires llen b < llen k)
          (ensures (let r = parse_value float_read cap unbounded tol b (nest_arr_at k rest) in
                    PErr? r /\ PErr?.k r == MaxDepthExceeded))
          (decreases k)
  =
  match k with
  | [] -> ()
  | _ :: kt ->
    (match b with
     | [] -> ()
     | _ :: bt -> nest_refuses float_read cap tol bt kt (CRBrack :: rest))

#pop-options

(* THE BOUNDARY, EXACTLY. For every nesting depth and every cap, the document nested k deep is
   accepted iff the cap is at least k — and when it is not, the refusal is the named one. *)
let depth_bound_exact
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b k: list unit)
  : Lemma (ensures (let r = parse float_read cap pol b (nest_arr k) in
                    (llen b >= llen k ==> ROk? r) /\
                    (llen b < llen k ==> RErr? r /\ RErr?.k r == MaxDepthExceeded)))
  =
  let tol = EraseMemberNull? pol in
  if llen b >= llen k then nest_accepts float_read cap tol b k []
  else nest_refuses float_read cap tol b k []

(* … and the guard touches nothing that is not nested: a scalar parses at a cap of zero, where
   every container is refused. Both halves matter — the first says the bound is not a blanket
   refusal, the second says it is not vacuous. *)
let depth_bound_scalars_unaffected
  (float_read: list ch -> freadv) (cap: string) (pol: policy)
  : Lemma (requires float_read [CD0] <> FUnparsable)
          (ensures ROk? (parse float_read cap pol [] [CD0]) /\
                   (let r = parse float_read cap pol [] [CLBrack; CRBrack] in
                    RErr? r /\ RErr?.k r == MaxDepthExceeded) /\
                   (let r = parse float_read cap pol [] [CLBrace; CRBrace] in
                    RErr? r /\ RErr?.k r == MaxDepthExceeded))
  = ()

(* ======================================================================================
   8. THEOREM — THE INT53 GUARD.

      What the phase's own task list calls `int53_guard_exact` is proved here in the strongest form
      that is TRUE, which is not exactness: see the finding in the header. Three results.
   ====================================================================================== *)

(* SOUNDNESS. Production's guard, on the raw digit string, never admits an integer whose VALUE is
   outside the int53 range. This is the half that matters: a guard that over-refuses costs a user
   an error message, a guard that under-refuses costs a corrupted identifier. *)
let int53_guard_sound (d: list ch)
  : Lemma (ensures int53_safe d ==> int53_safe_value d)
  = ()

(* CONSERVATISM, exhibited rather than described. `0009007199254740992` is exactly 2^53 — the
   largest int53-safe integer there is — and production refuses it, because its guard measures the
   string and the leading zeros make the string long. The comment justifying the lexical comparison
   says "JSON forbids leading zeros"; this parser's digit loop does not. *)
(* `0009007199254740992` — 2^53 with three leading zeros. *)
[@@ noextract_to "FSharp"]
let int53_conservative_witness: list ch =
  [CD0; CD0; CD0; CD9; CD0; CD0; CD7; CD1; CD9; CD9; CD2; CD5; CD4; CD7; CD4; CD0; CD9; CD9; CD2]

let int53_guard_conservative (_: unit)
  : Lemma (ensures int53_safe_value int53_conservative_witness /\
                   int53_safe int53_conservative_witness == false)
  =
  assert_norm (int53_safe_value int53_conservative_witness == true);
  assert_norm (int53_safe int53_conservative_witness == false)

(* The two limits' lengths — the `10` and the `16` production writes as literals, recovered here by
   computation from the limits themselves, which is the point of spelling them as digit lists. *)
[@@ noextract_to "FSharp"]
let limit_lengths (_: unit)
  : Lemma (ensures llen lim_i32_pos == 10 /\ llen lim_i32_neg == 10 /\ llen lim_i53 == 16)
  =
  assert_norm (llen lim_i32_pos == 10);
  assert_norm (llen lim_i32_neg == 10);
  assert_norm (llen lim_i53 == 16)

(* The Int32 range is inside the int53 range — so the branch that produces `JInt`, which runs no
   int53 test at all, needs none. *)
let int32_within_int53 (neg: bool) (d: list ch)
  : Lemma (ensures int32_fits neg d ==> int53_safe_value d)
  = limit_lengths ()

(* THE GUARD, STATED OVER THE PARSER. Every integer token the parser accepts — `JInt` by the Int32
   range, `JFloat` by the guard, or `JFloat` past it — denotes an int53-safe value OR is the
   canonical layout of the double it reads as (`FCanonical`). This is the claim worth having, and
   note WHERE it lives: the Int32 branch is not guarded and does not need to be, which is the
   correction the phase's brief needed.

   THE SECOND DISJUNCT IS PHASE 253's. Until then the statement was the first disjunct alone, and
   it was true: the parser refused every integer token past 2^53. But the canonical float layout
   writes a finite double whose base-10 exponent is 15 or 16 in fixed point, so 1e16 renders as an
   integer token past 2^53 that the parser refused — a document Core wrote that Core could not
   read. The guard now admits exactly those tokens. What it protects is unchanged in kind: a token
   it admits past 2^53 re-renders to itself, so no reading of it moves a digit of the wire, and a
   token that would (2^53 + 1, a 19-digit identifier) is still refused by name. What it no longer
   says is that the VALUE is int53-safe — a canonical layout past 2^53 can spell its double with
   trailing zeros where the double's exact value has other digits, which is a fact about the
   double, and why an identifier past 2^53 travels as a string. *)
let int53_guard_exact (float_read: list ch -> freadv) (tok: list ch)
  : Lemma (ensures (let digits = (match tok with CMinus :: t -> t | _ -> tok) in
                    POk? (classify_number float_read tok false) ==>
                    (int53_safe_value digits \/ float_read tok == FCanonical)))
  =
  let digits = (match tok with CMinus :: t -> t | _ -> tok) in
  let neg = (match tok with CMinus :: _ -> true | _ -> false) in
  int32_within_int53 neg digits;
  int53_guard_sound digits

(* … and the refusal is classified: an integer token of the grammar that is not int53-safe, and is
   not the canonical layout of its double, is refused, by name. (A token OUTSIDE the grammar is
   refused before the guard reads it, in other words — `number_grammar_is_checked_first` below.) *)
let int53_guard_refuses (float_read: list ch -> freadv) (tok: list ch)
  : Lemma (ensures (let digits = (match tok with CMinus :: t -> t | _ -> tok) in
                    let neg = (match tok with CMinus :: _ -> true | _ -> false) in
                    (is_json_number tok /\ not (int32_fits neg digits) /\ not (int53_safe digits) /\
                     float_read tok <> FCanonical) ==>
                    (let r = classify_number float_read tok false in
                     PErr? r /\ PErr?.k r == MalformedNumber /\ PErr?.msg r == msg_int53 tok)))
  = ()

(* … and the admission is exact (Phase 253): an integer token of the grammar past both ranges that
   IS the canonical layout of its double is read, as that double — the case that made a canonical
   rendering of 1e16 unreadable before it. *)
let canonical_layout_past_int53_is_read (float_read: list ch -> freadv) (tok: list ch)
  : Lemma (ensures (let digits = (match tok with CMinus :: t -> t | _ -> tok) in
                    let neg = (match tok with CMinus :: _ -> true | _ -> false) in
                    (is_json_number tok /\ not (int32_fits neg digits) /\ not (int53_safe digits) /\
                     float_read tok == FCanonical) ==>
                    classify_number float_read tok false == POk (JFloat tok) []))
  = ()

(* ---- THE GRAMMAR CLOSES THE FINDING (Phases 299 and 306) ----

   `int53_guard_conservative` above is a fact about the PREDICATE: on a zero-padded digit string
   the lexical test refuses a value that is safe. Until Phase 299 it was also a fact about the
   PARSER, which read such a token. It no longer is. `parseNumber` now holds every token to the
   JSON number grammar before either guard sees it, the grammar has no leading zero, and on an
   unpadded digit string the lexical test and the test on the value are one test. So over the
   tokens the parser reads, the guard is EXACT — which is what the phase that wrote it asked for,
   and what the comment in Json.fs justifying the lexical comparison always assumed. *)

[@@ noextract_to "FSharp"]
let rec all_digits (d: list ch) : Tot bool (decreases d) =
  match d with
  | [] -> true
  | c :: t -> is_digit c && all_digits t

(* An integer token of the grammar carries no padding: it is `0`, or it begins with a non-zero
   digit. So stripping leading zeros — what reading the VALUE does — changes nothing. *)
[@@ noextract_to "FSharp"]
let json_integer_is_unpadded (d: list ch)
  : Lemma (requires all_digits d /\ is_json_number d) (ensures strip0 d == d) =
  match d with
  | CD0 :: t -> (match t with
                 | [] -> ()
                 | _ :: _ -> ())
  | _ -> ()

(* The grammar is tested FIRST: a token outside it is `malformed number: <tok>`, whatever the two
   guards would have said of its digits. *)
let number_grammar_is_checked_first (float_read: list ch -> freadv) (tok: list ch) (isf: bool)
  : Lemma (ensures (not (is_json_number tok) ==>
                      classify_number float_read tok isf
                      == PErr MalformedNumber (msg_malformed tok) []) /\
                   (POk? (classify_number float_read tok isf) ==> is_json_number tok))
  = ()

(* THE GUARD IS EXACT ON THE GRAMMAR. For an integer token the parser's grammar admits: the
   lexical test IS the test on the value, and the token is accepted exactly when its value is in
   the Int32 range, or is int53-safe and the float reader reads it, or (Phase 253) is the canonical
   layout of the double it reads as. *)
let int53_guard_exact_on_the_grammar (float_read: list ch -> freadv) (tok: list ch)
  : Lemma (requires (let digits = (match tok with CMinus :: t -> t | _ -> tok) in
                     is_json_number tok /\ all_digits digits))
          (ensures (let digits = (match tok with CMinus :: t -> t | _ -> tok) in
                    let neg = (match tok with CMinus :: _ -> true | _ -> false) in
                    int53_safe digits == int53_safe_value digits /\
                    (POk? (classify_number float_read tok false) <==>
                       (int32_fits neg digits \/
                        (int53_safe_value digits /\ float_read tok <> FUnparsable) \/
                        float_read tok == FCanonical))))
  =
  let digits = (match tok with CMinus :: t -> t | _ -> tok) in
  json_integer_is_unpadded digits

(* … and the padded witness of `int53_guard_conservative` is refused BY THE GRAMMAR, as a malformed
   number, not by the guard as an unsafe integer. The value it denotes was never the problem. *)
let padded_token_is_refused_by_the_grammar (float_read: list ch -> freadv)
  : Lemma (ensures classify_number float_read int53_conservative_witness false
                   == PErr MalformedNumber (msg_malformed int53_conservative_witness) [])
  =
  assert_norm (is_json_number int53_conservative_witness == false)

(* The grammar's boundary, by witness: the tokens the scanner collects that the grammar refuses —
   `01`, `1.`, `-.5`, `1.e5`, `1e`, `1e+`, `-` — beside the ones it reads — `0`, `-0`, `0.5`,
   `1E+2`, `-0.5e-3`. *)
let number_grammar_boundary (_: unit)
  : Lemma (ensures
      not (is_json_number [CD0; CD1]) /\
      not (is_json_number [CD1; CDot]) /\
      not (is_json_number [CMinus; CDot; CD5]) /\
      not (is_json_number [CD1; CDot; CLe; CD5]) /\
      not (is_json_number [CD1; CLe]) /\
      not (is_json_number [CD1; CLe; CPlus]) /\
      not (is_json_number [CMinus]) /\
      is_json_number [CD0] /\
      is_json_number [CMinus; CD0] /\
      is_json_number [CD0; CDot; CD5] /\
      is_json_number [CD1; CUe; CPlus; CD2] /\
      is_json_number [CMinus; CD0; CDot; CD5; CLe; CMinus; CD3])
  =
  assert_norm (
      not (is_json_number [CD0; CD1]) /\
      not (is_json_number [CD1; CDot]) /\
      not (is_json_number [CMinus; CDot; CD5]) /\
      not (is_json_number [CD1; CDot; CLe; CD5]) /\
      not (is_json_number [CD1; CLe]) /\
      not (is_json_number [CD1; CLe; CPlus]) /\
      not (is_json_number [CMinus]) /\
      is_json_number [CD0] /\
      is_json_number [CMinus; CD0] /\
      is_json_number [CD0; CDot; CD5] /\
      is_json_number [CD1; CUe; CPlus; CD2] /\
      is_json_number [CMinus; CD0; CDot; CD5; CLe; CMinus; CD3])

(* ======================================================================================
   9. THEOREM — THE ERROR CLASSIFICATION IS EXHAUSTIVE.

      Two halves, and the second is the one a closed union does not give you for free.

      CONFINED. Every signature in sections 4 and 5 carries the kinds its layer may raise, so the
      confinement is checked by the type-checker at every call site: `parse_string` cannot report a
      number failure, the descent cannot report `TrailingCharacters`, and `MaxDepthExceeded` cannot
      arise anywhere but at a `{` or a `[`. A lemma asserting this once would be weaker — it would
      hold of the model as written and say nothing about the next edit.

      REACHABLE. Every one of the twelve kinds is produced by some input. A classification whose
      cases are unreachable is closed but not exhaustive, and the difference is exactly what makes
      the differential's coverage mean anything.
   ====================================================================================== *)

(* Exactly one outcome, and the failure is always classified — the parser has no third answer and
   no unnamed refusal. *)
let error_kind_total (float_read: list ch -> freadv) (cap: string) (pol: policy)
                     (b: list unit) (s: list ch)
  : Lemma (ensures (let r = parse float_read cap pol b s in
                    ROk? r \/ (RErr? r /\ (let k = RErr?.k r in
                      k = UnexpectedChar || k = UnexpectedEndOfInput || k = ExpectedToken ||
                      k = UnterminatedString || k = UnterminatedEscape ||
                      k = TruncatedUnicodeEscape || k = BadEscape || k = BadHexDigit ||
                      k = MalformedNumber || k = NullNotRepresentable ||
                      k = MaxDepthExceeded || k = TrailingCharacters ||
                      k = DuplicateMember))))
  = ()

(* `TrailingCharacters` is the entry point's alone: the descent cannot produce it, which is the
   model's reading of production raising eleven kinds through `JsonParseError` and constructing the
   twelfth from the leftover-input test. *)
let trailing_is_the_entry_points_alone
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit) (s: list ch)
  : Lemma (ensures (let r = parse_value float_read cap lim tol b s in
                    PErr? r ==> PErr?.k r <> TrailingCharacters))
  = ()

(* `MaxDepthExceeded` is a container's alone. *)
let depth_error_only_at_a_container
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit) (s: list ch)
  : Lemma (ensures (let r = parse_value float_read cap lim tol b s in
                    (PErr? r /\ PErr?.k r == MaxDepthExceeded) ==> starts_container (PErr?.at r)))
  = ()

(* The witness parser: a cap of two, the strict policy, and a float reader that accepts every token
   it is shown. The witnesses below choose tokens whose classification does not depend on it. *)
[@@ noextract_to "FSharp"]
let fr_all_finite (_: list ch) : Tot freadv = FFinite

[@@ noextract_to "FSharp"]
let w_parse (s: list ch) : Tot jresult =
  parse fr_all_finite "2" RejectNull [(); ()] s

(* A 17-digit integer — outside the Int32 range and outside the int53 one, so it reaches
   `MalformedNumber` through the GUARD rather than through the float reader. A witness that leaned
   on the reader would be a witness about the parameter, not about the parser. *)
[@@ noextract_to "FSharp"]
let nines17: list ch =
  [CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9; CD9]

[@@ noextract_to "FSharp"]
let w_kind (s: list ch) (k: ekind) : Tot bool =
  match w_parse s with
  | RErr k' _ _ -> k' = k
  | ROk _ -> false

(* The thirteenth witness (Phase 462): `{"a":0,"a":0}`. Extracted, because a twin reads it. *)
let dup_doc: list ch =
  [CLBrace; CQuote; CLa; CQuote; CColon; CD0; CComma; CQuote; CLa; CQuote; CColon; CD0; CRBrace]

(* EVERY ONE OF THE THIRTEEN IS REACHABLE. Thirteen inputs, one per case, each named by what it is:
   `%`, ``, `tru`, `"a`, `"\`, `"\u1`, `"\q`, `"\uzzzz`, `1e`, `null`, `[[[`, `0 0`,
   `{"a":0,"a":0}`. *)
let error_kind_exhaustive: unit -> Lemma (ensures
  w_kind [COther "%"] UnexpectedChar /\
  w_kind [] UnexpectedEndOfInput /\
  w_kind [CLt; CLr; CLu] ExpectedToken /\
  w_kind [CQuote; CLa] UnterminatedString /\
  w_kind [CQuote; CBackslash] UnterminatedEscape /\
  w_kind [CQuote; CBackslash; CLu; CD1] TruncatedUnicodeEscape /\
  w_kind [CQuote; CBackslash; COther "q"] BadEscape /\
  w_kind [CQuote; CBackslash; CLu; COther "z"; COther "z"; COther "z"; COther "z"] BadHexDigit /\
  w_kind nines17 MalformedNumber /\
  w_kind [CLn; CLu; CLl; CLl] NullNotRepresentable /\
  w_kind [CLBrack; CLBrack; CLBrack] MaxDepthExceeded /\
  w_kind [CD0; CSpace; CD0] TrailingCharacters /\
      w_kind dup_doc DuplicateMember)
  = fun () -> assert_norm (
      w_kind [COther "%"] UnexpectedChar /\
      w_kind [] UnexpectedEndOfInput /\
      w_kind [CLt; CLr; CLu] ExpectedToken /\
      w_kind [CQuote; CLa] UnterminatedString /\
      w_kind [CQuote; CBackslash] UnterminatedEscape /\
      w_kind [CQuote; CBackslash; CLu; CD1] TruncatedUnicodeEscape /\
      w_kind [CQuote; CBackslash; COther "q"] BadEscape /\
      w_kind [CQuote; CBackslash; CLu; COther "z"; COther "z"; COther "z"; COther "z"] BadHexDigit /\
      w_kind nines17 MalformedNumber /\
      w_kind [CLn; CLu; CLl; CLl] NullNotRepresentable /\
      w_kind [CLBrack; CLBrack; CLBrack] MaxDepthExceeded /\
      w_kind [CD0; CSpace; CD0] TrailingCharacters /\
      w_kind dup_doc DuplicateMember)

(* ======================================================================================
   10. The read policy at the parser, where Phase 135 said it lives.

       `WireDecode.fst` models the `NullPolicy` as a document-level normalisation and names, at
       level 3 of its ladder, the assumption that the parser's member-null absorption is equivalent
       to erasing member nulls from the strict tree. This model does not discharge that — relating
       two models is its own phase — but it does put the fork where production puts it, so the
       differential exercises both policies against the real parser, which is the evidence that
       assumption rests on.
   ====================================================================================== *)

(* The policies differ on a member null and agree everywhere else — stated here as the two facts
   the differential checks: the tolerant reader erases `{"a":null}` to `{}`, and the strict one
   refuses it by name. Both are about the ONE fork, which is the whole claim. *)
let member_null_erased (float_read: list ch -> freadv) (cap: string)
  : Lemma (ensures
      (let doc = [CLBrace; CQuote; CLa; CQuote; CColon; CLn; CLu; CLl; CLl; CRBrace] in
       parse float_read cap EraseMemberNull [(); ()] doc == ROk (JObj []) /\
       (let r = parse float_read cap RejectNull [(); ()] doc in
        RErr? r /\ RErr?.k r == NullNotRepresentable)))
  = ()

(* … and a null the tolerant policy declines to erase is still refused, in DIFFERENT words, which
   is the distinction Json.fs makes deliberately ("since the remedy is different"). *)
let off_policy_null_still_refused (float_read: list ch -> freadv) (cap: string)
  : Lemma (ensures
      (let doc = [CLBrack; CLn; CLu; CLl; CLl; CRBrack] in
       (let r = parse float_read cap EraseMemberNull [(); ()] doc in
        RErr? r /\ RErr?.k r == NullNotRepresentable /\ RErr?.msg r == msg_null_tolerant) /\
       (let r = parse float_read cap RejectNull [(); ()] doc in
        RErr? r /\ RErr?.k r == NullNotRepresentable /\ RErr?.msg r == msg_null_strict)))
  = ()

(* ======================================================================================
   11. THEOREM — THE NULL-ABSORPTION BRIDGE (Phase 190).

       Section 10 put the fork where production puts it and left the bridge open: the ladder's
       `parser-null-absorption` row ASSUMED that the member loop's absorption of an object-member
       null is equivalent to erasing member nulls from the tree the strict grammar would otherwise
       produce. This section discharges it, in this model's own terms, as three statements — and it
       is three rather than one because the obvious single form is not statable here.

       WHY IT CANNOT BE ONE EQUATION ABOUT TREES. `jval` is production's `JVal`, which has NO null
       constructor (section 2), so "the strict tree, with its member nulls erased" names nothing:
       the strict parser does not build a tree containing a null, it REFUSES at the token. The
       erasure therefore has to be stated where it is observable — on the DOCUMENT — and the claim
       becomes that absorbing a member null is exactly not having written it:

         - `member_null_absorbed` — the fork itself, universally. Reading `"k":null,` and dropping
           the member leaves the parser in the state it would have been in had those characters not
           been there, for EVERY key, every accumulated member list, every remaining budget and
           every suffix. That the budget and the accumulator are arbitrary is what makes this "at
           every depth, at any position in any object": `parse_members` with budget `b` is exactly
           what runs inside an object at depth `cap - llen b`, and `acc` is the members already
           read.
         - `all_nulls_is_the_empty_object` — the shape the first statement's composition cannot
           reach, because `{}` is read by `parse_object`'s own empty-object branch and not by a
           member list: an object whose members are ALL nulls is the empty object.
         - `policies_agree_off_the_fork` — and NOWHERE ELSE do the two policies differ. Every
           outcome the strict parser reaches other than a null refusal, the tolerant parser reaches
           identically: same value, or same kind AND message AND position.

       Together those are the row's sentence: the tolerant parse of a document is the strict parse
       of that document with its member nulls deleted (`null_absorption_is_erasure` composes them
       at the entry point), and the absorption changes nothing else.

       THE BOUNDARY. The absorbed member is spelt without interior whitespace — `"k":null,` rather
       than `"k" : null ,`. The whitespace a real document may carry there is read by `skip_ws`,
       which is policy-INDEPENDENT and therefore inside `policies_agree_off_the_fork`'s reach
       rather than inside the fork's. And the key is `plain_all` — carrying no quote and no
       backslash — which is what lets these lemmas unfold `parse_string` without a fact about
       escapes; the absorption does not read the key at all, so that hypothesis is a proof
       convenience rather than a restriction on the parser. Both spellings, the whitespace-bearing
       fork and the escaped key, are what the differential's erase-then-compare probe sweeps.
       Grammar conformance to RFC 8259 stays unclaimed, as the phase says.
   ====================================================================================== *)

(* `skip_ws` lands past the whitespace, so running it twice is running it once. Needed because the
   composition below meets `parse_members` at a position `parse_object` has already skipped. *)
[@@ noextract_to "FSharp"]
let rec skip_ws_idem (s: list ch) : Lemma (ensures skip_ws (skip_ws s) == skip_ws s) (decreases s) =
  match s with
  | [] -> ()
  | c :: t -> if is_ws c then skip_ws_idem t else ()

(* ---- the key, spelt out, so the absorbed member's key can be ANY key ---- *)

(* A character a string literal carries through unchanged. `parse_string`'s only two structural
   characters are the quote that ends it and the backslash that opens an escape; a raw surrogate
   is excluded too, because the loop tracks those (it copies a well-formed PAIR through, and
   refuses a lone one). *)
[@@ noextract_to "FSharp"]
let plain (c: ch) : Tot bool =
  c <> CQuote && c <> CBackslash && not (CHiSur? c) && not (CLoSur? c) && not (is_ctrl c)

[@@ noextract_to "FSharp"]
let rec plain_all (l: list ch) : Tot bool (decreases l) =
  match l with
  | [] -> true
  | c :: t -> plain c && plain_all t

(* The decoded key, accumulated exactly as `string_body` accumulates it — reversed onto the
   accumulator, so the lemma below needs no fact about `rev` or `app` at all. *)
[@@ noextract_to "FSharp"]
let rec olit_onto (key: list ch) (acc: list och) : Tot (list och) (decreases key) =
  match key with
  | [] -> acc
  | c :: t -> olit_onto t (OLit c :: acc)

[@@ noextract_to "FSharp"]
let rec string_body_plain (n: list unit) (acc: list och) (key: list ch) (tail: list ch)
  : Lemma (requires plain_all key)
          (ensures string_body Unbounded n false acc (app key (CQuote :: tail))
                   == POk (rev (olit_onto key acc)) tail)
          (decreases key) =
  match key with
  | [] -> ()
  | c :: t -> string_body_plain (() :: n) (OLit c :: acc) t tail

[@@ noextract_to "FSharp"]
let parse_string_plain (key: list ch) (tail: list ch)
  : Lemma (requires plain_all key)
          (ensures parse_string Unbounded (CQuote :: app key (CQuote :: tail))
                   == POk (rev (olit_onto key [])) tail) =
  string_body_plain [] [] key tail

(* ---- the fork: absorbing a member null is not having written it ---- *)

(* The text of ONE member whose value is `null`, and the comma that keeps the member list going.
   F#: the four characters `input.Substring(i, 4) = "null"` compares and the `i <- i + 4`. *)
[@@ noextract_to "FSharp"]
let null_member (key: list ch) (rest: list ch) : Tot (list ch) =
  CQuote :: app key (CQuote :: CColon :: CLn :: CLu :: CLl :: CLl :: CComma :: rest)

(* THE FORK, EXACTLY. For every key, every accumulated member list, every remaining budget and
   every suffix: the member is consumed and the parser is left where it would have been had the
   member not been written. Not "the same value" — the same RESULT, error cases included. *)
let member_null_absorbed
  (float_read: list ch -> freadv) (cap: string) (b: list unit)
  (acc: list (list och & jval)) (key: list ch) (rest: list ch)
  : Lemma (requires plain_all key)
          (ensures parse_members float_read cap unbounded true b acc (null_member key rest)
                   == parse_members float_read cap unbounded true b acc rest) =
  parse_string_plain key (CColon :: CLn :: CLu :: CLl :: CLl :: CComma :: rest)

(* A RUN of them, so the erasure is not one member but every member null in an object's list. *)
[@@ noextract_to "FSharp"]
let rec null_members (keys: list (list ch)) (rest: list ch) : Tot (list ch) (decreases keys) =
  match keys with
  | [] -> rest
  | k :: t -> null_member k (null_members t rest)

[@@ noextract_to "FSharp"]
let rec plain_keys (keys: list (list ch)) : Tot bool (decreases keys) =
  match keys with
  | [] -> true
  | k :: t -> plain_all k && plain_keys t

let rec null_members_absorbed
  (float_read: list ch -> freadv) (cap: string) (b: list unit)
  (acc: list (list och & jval)) (keys: list (list ch)) (rest: list ch)
  : Lemma (requires plain_keys keys)
          (ensures parse_members float_read cap unbounded true b acc (null_members keys rest)
                   == parse_members float_read cap unbounded true b acc rest)
          (decreases keys) =
  match keys with
  | [] -> ()
  | k :: t ->
    member_null_absorbed float_read cap b acc k (null_members t rest);
    null_members_absorbed float_read cap b acc t rest

(* ---- and nowhere else: the two policies agree off the fork ---- *)

(* The fork, named: the ONE outcome on which the two policies are permitted to differ. Everything
   else the strict parser reaches, the tolerant parser reaches identically. *)
[@@ noextract_to "FSharp"]
let off_fork (#a: Type) (r: pres a) : Tot bool =
  match r with
  | POk _ _ -> true
  | PErr k _ _ -> k <> NullNotRepresentable

(* One lemma per member of the mutual group, in the group's own termination order — because the
   claim is about a recursive descent and the induction has to follow the descent. The `false`
   side is the strict reader; where it lands off the fork, the `true` side is the same result, so
   the tolerant policy cannot change a value, a classification, a message or a position anywhere
   except at a member null.

   The `Some` case of `parse_members` is where the hypothesis does the work: the tolerant reader
   absorbs, the strict reader hands the four characters to `parse_value`, which refuses them by
   name — so the strict side is ON the fork there and the two are allowed to part. *)
let rec policies_agree_value
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit) (s: list ch)
  : Lemma (ensures (let rs = parse_value float_read cap lim false b s in
                    off_fork rs ==> parse_value float_read cap lim true b s == rs))
          (decreases %[llen s; 2]) =
  let w = skip_ws s in
  match w with
  | CLBrace :: _ -> policies_agree_object float_read cap lim b w
  | CLBrack :: _ -> policies_agree_array float_read cap lim b w
  | _ -> ()

and policies_agree_object
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures (let rs = parse_object float_read cap lim false b w in
                    off_fork rs ==> parse_object float_read cap lim true b w == rs))
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrace w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrace :: _ -> ()
        | _ -> policies_agree_members float_read cap lim b' [] t1))

and policies_agree_array
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures (let rs = parse_array float_read cap lim false b w in
                    off_fork rs ==> parse_array float_read cap lim true b w == rs))
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrack w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrack :: _ -> ()
        | _ -> policies_agree_items float_read cap lim b' [] t1))

and policies_agree_members
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Lemma (ensures (let rs = parse_members float_read cap lim false b acc s in
                    off_fork rs ==> parse_members float_read cap lim true b acc s == rs))
          (decreases %[llen s; 0]) =
  let w = skip_ws s in
  match parse_string lim.lstr w with
  | PErr _ _ _ -> ()
  | POk key t ->
    let t1 = skip_ws t in
    (match expect CColon t1 with
     | PErr _ _ _ -> ()
     | POk _ t2 ->
       let t3 = skip_ws t2 in
       (match drop_null4 t3 with
        | Some _ -> ()
        | None ->
          policies_agree_value float_read cap lim b t3;
          (match parse_value float_read cap lim false b t3 with
           | PErr _ _ _ -> ()
           | POk v t4 ->
             let t5 = skip_ws t4 in
             (match t5 with
              | CComma :: t6 -> policies_agree_members float_read cap lim b ((key, v) :: acc) t6
              | _ -> ()))))

and policies_agree_items
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (acc: list jval) (s: list ch)
  : Lemma (ensures (let rs = parse_items float_read cap lim false b acc s in
                    off_fork rs ==> parse_items float_read cap lim true b acc s == rs))
          (decreases %[llen s; 3]) =
  policies_agree_value float_read cap lim b s;
  (match parse_value float_read cap lim false b s with
   | PErr _ _ _ -> ()
   | POk v t ->
     let t1 = skip_ws t in
     (match t1 with
      | CComma :: t2 -> policies_agree_items float_read cap lim b (v :: acc) t2
      | _ -> ()))

(* THE SECOND HALF, at the entry point. A document the strict reader ACCEPTS, the tolerant reader
   accepts to the same value; a document it refuses for any reason other than a null, the tolerant
   reader refuses with the same kind, the same message and the same position. So the tolerance is
   a read normalisation at one position and not a second grammar. *)
let policies_agree_off_the_fork
  (float_read: list ch -> freadv) (cap: string) (b: list unit) (s: list ch)
  : Lemma (ensures (let rs = parse float_read cap RejectNull b s in
                    let rt = parse float_read cap EraseMemberNull b s in
                    (ROk? rs ==> rt == rs) /\
                    ((RErr? rs /\ RErr?.k rs <> NullNotRepresentable) ==> rt == rs))) =
  policies_agree_value float_read cap unbounded b s

(* ---- the shape the composition cannot reach: an object that is ALL nulls ---- *)

(* The last member of an object, so the run above can be closed by the brace rather than by
   another member. *)
[@@ noextract_to "FSharp"]
let null_member_last (key: list ch) (rest: list ch) : Tot (list ch) =
  CQuote :: app key (CQuote :: CColon :: CLn :: CLu :: CLl :: CLl :: CRBrace :: rest)

let member_null_last_absorbed
  (float_read: list ch -> freadv) (cap: string) (b: list unit)
  (acc: list (list och & jval)) (key: list ch) (rest: list ch)
  : Lemma (requires plain_all key)
          (ensures parse_members float_read cap unbounded true b acc (null_member_last key rest)
                   == POk (rev acc) rest) =
  parse_string_plain key (CColon :: CLn :: CLu :: CLl :: CLl :: CRBrace :: rest)

(* An object whose members are ALL nulls reads as the EMPTY object — the same result, to the
   suffix, as the document `{}` under either policy. This is the one erased shape the run's
   composition cannot express, because `{}` is read by `parse_object`'s own empty-object branch
   and never enters a member list, so the two documents are not related by a `parse_members`
   equation. Section 10's `member_null_erased` is its one-member witness at a concrete document;
   this is the statement over every key list and every suffix. *)
let all_nulls_is_the_empty_object
  (float_read: list ch -> freadv) (cap: string) (b: list unit)
  (keys: list (list ch)) (key: list ch) (rest: list ch)
  : Lemma (requires plain_keys keys /\ plain_all key /\ Cons? b)
          (ensures parse float_read cap EraseMemberNull b
                     (CLBrace :: null_members keys (null_member_last key rest))
                   == parse float_read cap RejectNull b (CLBrace :: CRBrace :: rest)) =
  match b with
  | _ :: b' ->
    null_members_absorbed float_read cap b' [] keys (null_member_last key rest);
    member_null_last_absorbed float_read cap b' [] key rest

(* ---- the composition: THE BRIDGE ---- *)

(* The erased object must still BE an object with a member for the two documents to be related by
   the run's equation: `{` followed by `}` is `parse_object`'s empty-object branch, which is the
   lemma above and not this one. *)
[@@ noextract_to "FSharp"]
let members_follow (s: list ch) : Tot bool =
  match skip_ws s with
  | CRBrace :: _ -> false
  | _ -> true

(* `parse_members` skips whitespace before it reads anything, so being handed a position already
   skipped is being handed the position. Needed because `parse_object` skips before it descends
   and the run's equation is stated at the unskipped suffix. *)
let parse_members_skip_ws
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Lemma (ensures parse_members float_read cap lim tol b acc (skip_ws s)
                   == parse_members float_read cap lim tol b acc s) =
  skip_ws_idem s

(* THE BRIDGE, AT THE ENTRY POINT. For every member-null run at the head of an object whose
   remaining member list is non-empty: the TOLERANT parse of the document is the STRICT parse of
   the document with those members deleted — the value, or the kind and message and position,
   whichever the strict reader reached. Which is the ladder row's sentence, with "the tree the
   strict grammar would otherwise produce" spelt as the document that produces it, because this
   model's value type has no null to erase from a tree (see the section header).

   Both hypotheses are needed and neither is idle. `Cons? b` because with no budget at all the
   object is refused before its members are read, and the two documents differ in length and so
   in the position that refusal reports. `members_follow rest` because of the empty-object branch
   above. The statement is quantified over the run, the suffix, the budget and the cap, so the
   suffix may be anything at all — further members, nested objects, or a malformed tail the
   strict reader refuses.

   WHAT THIS ONE DOES NOT SAY, precisely, because the difference matters. The nulls it absorbs sit
   in the TOP-LEVEL object. It does not read as "nulls at any depth", and it could not: a null
   nested inside `rest` makes the ERASED document's strict parse refuse with
   `NullNotRepresentable`, which is exactly what both hypotheses exclude. The every-depth
   statement is `member_null_absorbed` and `null_members_absorbed` above — they are quantified
   over the remaining budget `b` and the accumulated member list `acc`, which IS an object at any
   depth and any position in its member list, and they are the stronger of the two claims for
   that reason. This lemma is their composition at the one place a document is entered. *)
let null_absorption_is_erasure
  (float_read: list ch -> freadv) (cap: string) (b: list unit)
  (keys: list (list ch)) (rest: list ch)
  : Lemma (requires plain_keys keys /\ Cons? b /\ members_follow rest)
          (ensures
            (let erased = parse float_read cap RejectNull b (CLBrace :: rest) in
             let absorbed = parse float_read cap EraseMemberNull b
                              (CLBrace :: null_members keys rest) in
             (ROk? erased ==> absorbed == erased) /\
             ((RErr? erased /\ RErr?.k erased <> NullNotRepresentable) ==> absorbed == erased))) =
  policies_agree_off_the_fork float_read cap b (CLBrace :: rest);
  match b with
  | _ :: b' ->
    (match keys with
     | [] -> ()
     | _ ->
       null_members_absorbed float_read cap b' [] keys rest;
       parse_members_skip_ws float_read cap unbounded true b' [] rest)

(* NON-VACUITY, exhibited rather than described — the guard the theorem above needs most, because
   a bridge whose hypotheses nothing satisfies would verify and say nothing. One document where
   both hypotheses hold and the strict reader ACCEPTS: `{"b":true}` erased, `{"a":null,"b":true}`
   absorbed, at a budget of two. *)
let null_absorption_is_erasure_witness (float_read: list ch -> freadv) (cap: string)
  : Lemma (ensures
      (let keys = [[CLa]] in
       let rest = [CQuote; CLb; CQuote; CColon; CLt; CLr; CLu; CLe; CRBrace] in
       plain_keys keys /\ members_follow rest /\
       ROk? (parse float_read cap RejectNull [(); ()] (CLBrace :: rest)) /\
       parse float_read cap EraseMemberNull [(); ()] (CLBrace :: null_members keys rest)
         == parse float_read cap RejectNull [(); ()] (CLBrace :: rest))) =
  null_absorption_is_erasure
    float_read cap [(); ()] [[CLa]] [CQuote; CLb; CQuote; CColon; CLt; CLr; CLu; CLe; CRBrace]

(* ======================================================================================
   12. THEOREM — WHAT THE PARSER ACCEPTS IS WELL-FORMED UTF-16 (Phase 299's refusal, proved
       by Phase 306).

       Phase 299 made `parseString` refuse a lone or ill-ordered surrogate. This section says
       what that buys, at the level a digest consumer needs: EVERY string and EVERY member key in
       a value the parser returns is well-formed UTF-16 — each high surrogate is followed at once
       by a low one, and each low one follows a high one, whichever spelling each unit arrived in.
       `Utf8.fst` proves the UTF-8 encoding injective on exactly those strings, so over what this
       parser admits a canonical rendering's bytes name one value.

       The model has no code points (header), so well-formedness is stated over the surrogate
       CLASS of each decoded character, which `och_class` reads off the spelling: a raw unit by
       its constructor, a `\uXXXX` escape by its first two hex digits, a short escape never. That
       classification is production's range test on the unit, and its agreement with production
       is the differential's to measure — a raw unit's class is the bridge's (level 3).
   ====================================================================================== *)

(* The state `pendingHigh` is in after `append` has been handed each character of `l` in turn,
   starting from `p` — or `None` where one of them was refused. *)
let rec fwd_state (p: bool) (l: list och) : Tot (option bool) (decreases l) =
  match l with
  | [] -> Some p
  | o :: t ->
    (match sur_fault p (och_class o) with
     | Some _ -> None
     | None -> fwd_state (och_class o = SHigh) t)

(* WELL-FORMED UTF-16, for a decoded string: every unit was accepted, and no high surrogate is
   left waiting at the end. *)
let ochs_well_formed (l: list och) : Tot bool = fwd_state false l = Some false

(* The same state, read off the ACCUMULATOR — which holds the decoded characters newest first. *)
[@@ noextract_to "FSharp"]
let rec racc_state (acc: list och) : Tot (option bool) (decreases acc) =
  match acc with
  | [] -> Some false
  | o :: rest ->
    (match racc_state rest with
     | None -> None
     | Some p ->
       (match sur_fault p (och_class o) with
        | Some _ -> None
        | None -> Some (och_class o = SHigh)))

[@@ noextract_to "FSharp"]
let rec fwd_rev_app (acc l: list och)
  : Lemma (ensures fwd_state false (rev_app acc l)
                   == (match racc_state acc with
                       | None -> None
                       | Some p -> fwd_state p l))
          (decreases acc) =
  match acc with
  | [] -> ()
  | o :: rest -> fwd_rev_app rest (o :: l)

(* The loop's invariant: `pending` IS the state of the accumulator, at every step, so a string the
   loop closes is one whose every unit was accepted and whose last unit left nothing pending. *)
[@@ noextract_to "FSharp"]
let rec string_body_keeps_well_formed (lstr: bound) (n: list unit) (pending: bool) (acc: list och) (s: list ch)
  : Lemma (requires racc_state acc == Some pending)
          (ensures (match string_body lstr n pending acc s with
                    | POk cs _ -> ochs_well_formed cs
                    | PErr _ _ _ -> True))
          (decreases s) =
  match s with
  | [] -> ()
  | CQuote :: _ -> if pending then () else fwd_rev_app acc []
  | CBackslash :: t ->
    (match t with
     | [] -> ()
     | CLu :: u ->
       (match u with
        | a :: b :: c :: d :: r ->
          if is_hex a && is_hex b && is_hex c && is_hex d then
            (match sur_fault pending (uni_class a b) with
             | Some _ -> ()
             | None ->
               string_body_keeps_well_formed lstr (if pending then n else () :: n)
                 (uni_class a b = SHigh) (OUni a b c d :: acc) r)
          else ()
        | _ -> ())
     | e :: u ->
       if is_short_escape e then
         (match sur_fault pending SNone with
          | Some _ -> ()
          | None -> string_body_keeps_well_formed lstr (if pending then n else () :: n) false (OEsc e :: acc) u)
       else ())
  | c :: t ->
    if is_ctrl c then ()
    else
      (match sur_fault pending (lit_class c) with
       | Some _ -> ()
       | None ->
         string_body_keeps_well_formed lstr (if pending then n else () :: n)
           (lit_class c = SHigh) (OLit c :: acc) t)

(* A STRING THE PARSER ACCEPTS IS WELL-FORMED. *)
let parse_string_accepts_only_well_formed (lstr: bound) (s: list ch)
  : Lemma (ensures (match parse_string lstr s with
                    | POk cs _ -> ochs_well_formed cs
                    | PErr _ _ _ -> True)) =
  match expect CQuote s with
  | PErr _ _ _ -> ()
  | POk _ t -> string_body_keeps_well_formed lstr [] false [] t

(* ---- lifted over a value: every string, and every member key ---- *)

let rec jval_wf (v: jval) : Tot bool =
  match v with
  | JStr s -> ochs_well_formed s
  | JArr xs -> jvals_wf xs
  | JObj fs -> fields_wf fs
  | _ -> true

and jvals_wf (xs: list jval) : Tot bool =
  match xs with
  | [] -> true
  | x :: t -> jval_wf x && jvals_wf t

and fields_wf (fs: list (list och & jval)) : Tot bool =
  match fs with
  | [] -> true
  | (k, v) :: t -> ochs_well_formed k && jval_wf v && fields_wf t

[@@ noextract_to "FSharp"]
let rec rev_app_vals_wf (acc l: list jval)
  : Lemma (requires jvals_wf acc /\ jvals_wf l) (ensures jvals_wf (rev_app acc l))
          (decreases acc) =
  match acc with
  | [] -> ()
  | x :: rest -> rev_app_vals_wf rest (x :: l)

[@@ noextract_to "FSharp"]
let rec rev_app_fields_wf (acc l: list (list och & jval))
  : Lemma (requires fields_wf acc /\ fields_wf l) (ensures fields_wf (rev_app acc l))
          (decreases acc) =
  match acc with
  | [] -> ()
  | kv :: rest -> rev_app_fields_wf rest (kv :: l)

(* One lemma per member of the mutual group, in the group's own termination order, as section
   11's `policies_agree_*` are and for the same reason: the claim is about a recursive descent and
   the induction has to follow the descent. The two loops carry their accumulators' invariant. *)
[@@ noextract_to "FSharp"]
let rec parsed_value_wf
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit) (s: list ch)
  : Lemma (ensures (match parse_value float_read cap lim tol b s with
                    | POk v _ -> jval_wf v
                    | PErr _ _ _ -> True))
          (decreases %[llen s; 2]) =
  let w = skip_ws s in
  match w with
  | CQuote :: _ -> parse_string_accepts_only_well_formed lim.lstr w
  | CLBrace :: _ -> parsed_object_wf float_read cap lim tol b w
  | CLBrack :: _ -> parsed_array_wf float_read cap lim tol b w
  | _ -> ()

and parsed_object_wf
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures (match parse_object float_read cap lim tol b w with
                    | POk v _ -> jval_wf v
                    | PErr _ _ _ -> True))
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrace w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrace :: _ -> ()
        | _ -> parsed_members_wf float_read cap lim tol b' [] t1))

and parsed_array_wf
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures (match parse_array float_read cap lim tol b w with
                    | POk v _ -> jval_wf v
                    | PErr _ _ _ -> True))
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrack w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrack :: _ -> ()
        | _ -> parsed_items_wf float_read cap lim tol b' [] t1))

and parsed_members_wf
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Lemma (requires fields_wf acc)
          (ensures (match parse_members float_read cap lim tol b acc s with
                    | POk fs _ -> fields_wf fs
                    | PErr _ _ _ -> True))
          (decreases %[llen s; 0]) =
  let w = skip_ws s in
  parse_string_accepts_only_well_formed lim.lstr w;
  match parse_string lim.lstr w with
  | PErr _ _ _ -> ()
  | POk key t ->
    let t1 = skip_ws t in
    (match expect CColon t1 with
     | PErr _ _ _ -> ()
     | POk _ t2 ->
       let t3 = skip_ws t2 in
       let erased = if tol then drop_null4 t3 else None in
       (match erased with
        | Some t4 ->
          let t5 = skip_ws t4 in
          (match t5 with
           | CComma :: t6 -> parsed_members_wf float_read cap lim tol b acc t6
           | CRBrace :: _ -> rev_app_fields_wf acc []
           | _ -> ())
        | None ->
          parsed_value_wf float_read cap lim tol b t3;
          (match parse_value float_read cap lim tol b t3 with
           | PErr _ _ _ -> ()
           | POk v t4 ->
             let t5 = skip_ws t4 in
             (match t5 with
              | CComma :: t6 -> parsed_members_wf float_read cap lim tol b ((key, v) :: acc) t6
              | CRBrace :: _ -> rev_app_fields_wf ((key, v) :: acc) []
              | _ -> ()))))

and parsed_items_wf
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list jval) (s: list ch)
  : Lemma (requires jvals_wf acc)
          (ensures (match parse_items float_read cap lim tol b acc s with
                    | POk xs _ -> jvals_wf xs
                    | PErr _ _ _ -> True))
          (decreases %[llen s; 3]) =
  parsed_value_wf float_read cap lim tol b s;
  (match parse_value float_read cap lim tol b s with
   | PErr _ _ _ -> ()
   | POk v t ->
     let t1 = skip_ws t in
     (match t1 with
      | CComma :: t2 -> parsed_items_wf float_read cap lim tol b (v :: acc) t2
      | CRBrack :: _ -> rev_app_vals_wf (v :: acc) []
      | _ -> ()))

(* THE THEOREM, at the entry point. Whatever document it is given, under either null policy and
   at any cap: a value the parser returns holds no string and no member key that is not
   well-formed UTF-16. *)
let parse_accepts_only_well_formed_strings
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (s: list ch)
  : Lemma (ensures (match parse float_read cap pol b s with
                    | ROk v -> jval_wf v
                    | RErr _ _ _ -> True)) =
  parsed_value_wf float_read cap unbounded (EraseMemberNull? pol) b s

(* ======================================================================================
   12c. THEOREM — A PARSED OBJECT HAS PAIRWISE DISTINCT MEMBER NAMES (Phase 462).

       The refusal in `parse_members` is `has_key key acc` over the members accumulated so far,
       so the property is the loop's invariant made visible: every accumulator the loop builds
       carries distinct names, and the object it returns is that accumulator reversed. Lifted
       over a value as section 12 lifts well-formedness, in the group's own termination order,
       and stated at the entry point under either policy and at any cap. An erased member null
       is never accumulated, which is why the tolerant reading needs no clause of its own here.
   ====================================================================================== *)

let rec keys_distinct (fs: list (list och & jval)) : Tot bool (decreases fs) =
  match fs with
  | [] -> true
  | (k, _) :: t -> not (has_key k t) && keys_distinct t

let rec jval_distinct (v: jval) : Tot bool =
  match v with
  | JArr xs -> jvals_distinct xs
  | JObj fs -> keys_distinct fs && fields_distinct fs
  | _ -> true

and jvals_distinct (xs: list jval) : Tot bool =
  match xs with
  | [] -> true
  | x :: t -> jval_distinct x && jvals_distinct t

(* The VALUES of each member; the names are `keys_distinct`'s. *)
and fields_distinct (fs: list (list och & jval)) : Tot bool =
  match fs with
  | [] -> true
  | (_, v) :: t -> jval_distinct v && fields_distinct t

(* No name of `a` is a name of `l`. *)
[@@ noextract_to "FSharp"]
let rec apart (a l: list (list och & jval)) : Tot bool (decreases a) =
  match a with
  | [] -> true
  | (k, _) :: t -> not (has_key k l) && apart t l

[@@ noextract_to "FSharp"]
let rec apart_nil (a: list (list och & jval)) : Lemma (ensures apart a []) (decreases a) =
  match a with
  | [] -> ()
  | _ :: t -> apart_nil t

[@@ noextract_to "FSharp"]
let rec apart_cons (a: list (list och & jval)) (x: (list och & jval)) (l: list (list och & jval))
  : Lemma (requires apart a l /\ not (has_key (fst x) a))
          (ensures apart a (x :: l)) (decreases a) =
  match a with
  | [] -> ()
  | _ :: t -> apart_cons t x l

(* Reversal keeps the names distinct: the accumulator's names are distinct and apart from the
   tail's, and each step moves one across. *)
[@@ noextract_to "FSharp"]
let rec rev_app_keys_distinct (acc l: list (list och & jval))
  : Lemma (requires keys_distinct acc /\ keys_distinct l /\ apart acc l)
          (ensures keys_distinct (rev_app acc l)) (decreases acc) =
  match acc with
  | [] -> ()
  | (k, v) :: t -> apart_cons t (k, v) l; rev_app_keys_distinct t ((k, v) :: l)

[@@ noextract_to "FSharp"]
let rec rev_app_fields_distinct (acc l: list (list och & jval))
  : Lemma (requires fields_distinct acc /\ fields_distinct l)
          (ensures fields_distinct (rev_app acc l)) (decreases acc) =
  match acc with
  | [] -> ()
  | kv :: rest -> rev_app_fields_distinct rest (kv :: l)

[@@ noextract_to "FSharp"]
let rec rev_app_vals_distinct (acc l: list jval)
  : Lemma (requires jvals_distinct acc /\ jvals_distinct l)
          (ensures jvals_distinct (rev_app acc l)) (decreases acc) =
  match acc with
  | [] -> ()
  | x :: rest -> rev_app_vals_distinct rest (x :: l)

[@@ noextract_to "FSharp"]
let rev_keys_distinct (acc: list (list och & jval))
  : Lemma (requires keys_distinct acc /\ fields_distinct acc)
          (ensures keys_distinct (rev acc) /\ fields_distinct (rev acc)) =
  apart_nil acc;
  rev_app_keys_distinct acc [];
  rev_app_fields_distinct acc []

[@@ noextract_to "FSharp"]
let rec parsed_value_distinct
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit) (s: list ch)
  : Lemma (ensures (match parse_value float_read cap lim tol b s with
                    | POk v _ -> jval_distinct v
                    | PErr _ _ _ -> True))
          (decreases %[llen s; 2]) =
  let w = skip_ws s in
  match w with
  | CLBrace :: _ -> parsed_object_distinct float_read cap lim tol b w
  | CLBrack :: _ -> parsed_array_distinct float_read cap lim tol b w
  | _ -> ()

and parsed_object_distinct
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures (match parse_object float_read cap lim tol b w with
                    | POk v _ -> jval_distinct v
                    | PErr _ _ _ -> True))
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrace w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrace :: _ -> ()
        | _ -> parsed_members_distinct float_read cap lim tol b' [] t1))

and parsed_array_distinct
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures (match parse_array float_read cap lim tol b w with
                    | POk v _ -> jval_distinct v
                    | PErr _ _ _ -> True))
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrack w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrack :: _ -> ()
        | _ -> parsed_items_distinct float_read cap lim tol b' [] t1))

and parsed_members_distinct
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Lemma (requires keys_distinct acc /\ fields_distinct acc)
          (ensures (match parse_members float_read cap lim tol b acc s with
                    | POk fs _ -> keys_distinct fs /\ fields_distinct fs
                    | PErr _ _ _ -> True))
          (decreases %[llen s; 0]) =
  let w = skip_ws s in
  match parse_string lim.lstr w with
  | PErr _ _ _ -> ()
  | POk key t ->
    let t1 = skip_ws t in
    (match expect CColon t1 with
     | PErr _ _ _ -> ()
     | POk _ t2 ->
       let t3 = skip_ws t2 in
       let erased = if tol then drop_null4 t3 else None in
       (match erased with
        | Some t4 ->
          let t5 = skip_ws t4 in
          (match t5 with
           | CComma :: t6 -> parsed_members_distinct float_read cap lim tol b acc t6
           | CRBrace :: _ -> rev_keys_distinct acc
           | _ -> ())
        | None ->
          parsed_value_distinct float_read cap lim tol b t3;
          (match parse_value float_read cap lim tol b t3 with
           | PErr _ _ _ -> ()
           | POk v t4 ->
             if has_key key acc then ()
             else
               let t5 = skip_ws t4 in
               (match t5 with
                | CComma :: t6 ->
                    parsed_members_distinct float_read cap lim tol b ((key, v) :: acc) t6
                | CRBrace :: _ -> rev_keys_distinct ((key, v) :: acc)
                | _ -> ()))))

and parsed_items_distinct
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit)
  (acc: list jval) (s: list ch)
  : Lemma (requires jvals_distinct acc)
          (ensures (match parse_items float_read cap lim tol b acc s with
                    | POk xs _ -> jvals_distinct xs
                    | PErr _ _ _ -> True))
          (decreases %[llen s; 3]) =
  parsed_value_distinct float_read cap lim tol b s;
  (match parse_value float_read cap lim tol b s with
   | PErr _ _ _ -> ()
   | POk v t ->
     let t1 = skip_ws t in
     (match t1 with
      | CComma :: t2 -> parsed_items_distinct float_read cap lim tol b (v :: acc) t2
      | CRBrack :: _ -> rev_app_vals_distinct (v :: acc) []
      | _ -> ()))

(* THE THEOREM, at the entry point: a value the parser returns holds no object that carries a
   member name twice. *)
let parse_accepts_only_distinct_member_names
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (s: list ch)
  : Lemma (ensures (match parse float_read cap pol b s with
                    | ROk v -> jval_distinct v
                    | RErr _ _ _ -> True)) =
  parsed_value_distinct float_read cap unbounded (EraseMemberNull? pol) b s

(* THE REFUSALS, by witness, each with the kind, the message and the position production reports:
   a raw lone high surrogate (refused at the closing quote, after it), a raw lone low one (after
   the unit), an escaped high followed by an escaped high (after the second escape), and a high
   followed by a short escape (after its letter). And the acceptances beside them: a raw pair, an
   escaped pair, and one of each. *)
let surrogate_refusals (_: unit)
  : Lemma (ensures
      parse_string Unbounded [CQuote; CHiSur "h"; CQuote] == PErr BadEscape msg_lone_high [] /\
      parse_string Unbounded [CQuote; CLoSur "l"; CQuote] == PErr BadEscape msg_lone_low [CQuote] /\
      parse_string Unbounded [CQuote; CBackslash; CLu; CUd; CD8; CD0; CD0;
                            CBackslash; CLu; CUd; CD8; CD0; CD0; CQuote]
        == PErr BadEscape msg_lone_high [CQuote] /\
      parse_string Unbounded [CQuote; CBackslash; CLu; CUd; CD8; CD3; CUd; CBackslash; CLn; CQuote]
        == PErr BadEscape msg_lone_high [CQuote] /\
      POk? (parse_string Unbounded [CQuote; CHiSur "h"; CLoSur "l"; CQuote]) /\
      POk? (parse_string Unbounded [CQuote; CBackslash; CLu; CUd; CD8; CD3; CUd;
                                  CBackslash; CLu; CUd; CUe; CD0; CD0; CQuote]) /\
      POk? (parse_string Unbounded [CQuote; CHiSur "h"; CBackslash; CLu; CLd; CLe; CD0; CD0; CQuote]))
  =
  assert_norm (
      parse_string Unbounded [CQuote; CHiSur "h"; CQuote] == PErr BadEscape msg_lone_high [] /\
      parse_string Unbounded [CQuote; CLoSur "l"; CQuote] == PErr BadEscape msg_lone_low [CQuote] /\
      parse_string Unbounded [CQuote; CBackslash; CLu; CUd; CD8; CD0; CD0;
                            CBackslash; CLu; CUd; CD8; CD0; CD0; CQuote]
        == PErr BadEscape msg_lone_high [CQuote] /\
      parse_string Unbounded [CQuote; CBackslash; CLu; CUd; CD8; CD3; CUd; CBackslash; CLn; CQuote]
        == PErr BadEscape msg_lone_high [CQuote] /\
      POk? (parse_string Unbounded [CQuote; CHiSur "h"; CLoSur "l"; CQuote]) /\
      POk? (parse_string Unbounded [CQuote; CBackslash; CLu; CUd; CD8; CD3; CUd;
                                  CBackslash; CLu; CUd; CUe; CD0; CD0; CQuote]) /\
      POk? (parse_string Unbounded [CQuote; CHiSur "h"; CBackslash; CLu; CLd; CLe; CD0; CD0; CQuote]))

(* ======================================================================================
   12b. THE TWO DECODE-DETERMINISM ROWS (Phase 462), exhibited.

       A raw control inside a string is refused at the character, in any string position and
       before the surrogate test; an escaped one is read. A repeated member name is refused at
       its opening quote, whether the values agree, whether the names are adjacent, and in a
       nested object; the same name in two sibling objects, or at two depths, is not repeated.
       Under the tolerant policy an ERASED member null is not an occurrence of its name.
   ====================================================================================== *)

let raw_control_refused (_: unit)
  : Lemma (ensures
      parse_string Unbounded [CQuote; CLa; CTab; CLb; CQuote] == PErr BadEscape (msg_ctrl CTab) [CTab; CLb; CQuote] /\
      parse_string Unbounded [CQuote; CCtrl "x" "U+0001"; CQuote]
        == PErr BadEscape (msg_ctrl (CCtrl "x" "U+0001")) [CCtrl "x" "U+0001"; CQuote] /\
      parse_string Unbounded [CQuote; CHiSur "h"; CNewline; CQuote] == PErr BadEscape (msg_ctrl CNewline) [CNewline; CQuote] /\
      POk? (parse_string Unbounded [CQuote; CBackslash; CLt; CBackslash; CLu; CD0; CD0; CD0; CD1; CQuote]))
  =
  assert_norm (
      parse_string Unbounded [CQuote; CLa; CTab; CLb; CQuote] == PErr BadEscape (msg_ctrl CTab) [CTab; CLb; CQuote] /\
      parse_string Unbounded [CQuote; CCtrl "x" "U+0001"; CQuote]
        == PErr BadEscape (msg_ctrl (CCtrl "x" "U+0001")) [CCtrl "x" "U+0001"; CQuote] /\
      parse_string Unbounded [CQuote; CHiSur "h"; CNewline; CQuote] == PErr BadEscape (msg_ctrl CNewline) [CNewline; CQuote] /\
      POk? (parse_string Unbounded [CQuote; CBackslash; CLt; CBackslash; CLu; CD0; CD0; CD0; CD1; CQuote]))

(* `{"a":0,"b":0,"a":0}` refused at the second `"a"`; `[{"a":0},{"a":0}]` and `{"a":{"a":0}}` read;
   `{"a":null,"a":0}` under the tolerant policy is `{"a":0}` and under the strict one a refusal. *)
[@@ noextract_to "FSharp"]
let dup_apart: list ch =
  [CLBrace; CQuote; CLa; CQuote; CColon; CD0; CComma; CQuote; CLb; CQuote; CColon; CD0; CComma;
   CQuote; CLa; CQuote; CColon; CD0; CRBrace]

[@@ noextract_to "FSharp"]
let dup_siblings: list ch =
  [CLBrack; CLBrace; CQuote; CLa; CQuote; CColon; CD0; CRBrace; CComma;
   CLBrace; CQuote; CLa; CQuote; CColon; CD0; CRBrace; CRBrack]

[@@ noextract_to "FSharp"]
let dup_depths: list ch =
  [CLBrace; CQuote; CLa; CQuote; CColon; CLBrace; CQuote; CLa; CQuote; CColon; CD0; CRBrace; CRBrace]

[@@ noextract_to "FSharp"]
let dup_erased: list ch =
  [CLBrace; CQuote; CLa; CQuote; CColon; CLn; CLu; CLl; CLl; CComma; CQuote; CLa; CQuote; CColon; CD0; CRBrace]

(* The witness parser of section 9 with a budget of three, so the nested object is in reach. *)
[@@ noextract_to "FSharp"]
let w3_parse (pol: policy) (s: list ch) : Tot jresult = parse fr_all_finite "3" pol [(); (); ()] s

let repeated_member_refused (_: unit)
  : Lemma (ensures
      w3_parse RejectNull dup_apart
        == RErr DuplicateMember msg_duplicate [CQuote; CLa; CQuote; CColon; CD0; CRBrace] /\
      ROk? (w3_parse RejectNull dup_siblings) /\
      ROk? (w3_parse RejectNull dup_depths) /\
      w3_parse EraseMemberNull dup_erased == ROk (JObj [([OLit CLa], JInt [CD0])]) /\
      RErr? (w3_parse RejectNull dup_erased))
  = assert_norm (
      w3_parse RejectNull dup_apart
        == RErr DuplicateMember msg_duplicate [CQuote; CLa; CQuote; CColon; CD0; CRBrace] /\
      ROk? (w3_parse RejectNull dup_siblings) /\
      ROk? (w3_parse RejectNull dup_depths) /\
      w3_parse EraseMemberNull dup_erased == ROk (JObj [([OLit CLa], JInt [CD0])]) /\
      RErr? (w3_parse RejectNull dup_erased))

(* ======================================================================================
   13. THEOREM — THE LIMITS (Phase 465).

       Four statements and an exhibit. The limited entry point at NO bound is the parser (so the
       pre-existing entry points, which run the descent exactly as `parse` does, answer every
       document as they always have); a breach is a `RLimit` and never a `RErr`, whatever bounds
       are set; the byte verdict is checked before a character is read; and on the canonical
       families the two linear bounds are EXACT — accepted at the bound, refused one past it — at
       every length and every bound. The members bound, the depth lift, a breach outranking a
       later malformed item, and the string bound reaching a member key are exhibited at concrete
       documents, as section 12b exhibits Phase 462's rows.
   ====================================================================================== *)

(* The limited entry point at no bound IS the parser: every outcome `parse` reaches it reaches,
   the one difference being the depth cap's refusal, lifted to `RLimit LDepth` at the same suffix.
   Nothing to prove: both run `parse_value` at `unbounded`, and `bounds_confined` is what makes the
   remaining `RErr` arms coincide. *)
let limited_at_no_bound_is_the_parser
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (s: list ch)
  : Lemma (ensures (let p = parse float_read cap pol b s in
                    let l = parse_limited float_read cap pol b unbounded true s in
                    (ROk? p ==> l == p) /\
                    ((RErr? p /\ RErr?.k p <> MaxDepthExceeded) ==> l == p) /\
                    ((RErr? p /\ RErr?.k p == MaxDepthExceeded) ==> l == RLimit LDepth (RErr?.at p)) /\
                    (RLimit? l ==> RLimit?.l l == LDepth)))
  = ()

(* A BREACH IS NEVER MALFORMED JSON. Whatever bounds are set, a refusal the limited entry point
   reports as `RErr` carries one of the thirteen kinds `parse` reports — never the descent's
   internal `LimitExceeded` — and a breach is the distinct `RLimit`. The production counterpart is
   `JsonRefusal`'s two cases, and `DecodeError.ofJsonRefusal` mapping the second to
   `LimitExceeded` and never to `InvalidJson`. *)
let limit_never_reported_as_malformed
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (lim: lims)
  (bytes_ok: bool) (s: list ch)
  : Lemma (ensures (let r = parse_limited float_read cap pol b lim bytes_ok s in
                    ROk? r \/ RLimit? r \/
                    (RErr? r /\ (let k = RErr?.k r in
                      k = UnexpectedChar || k = UnexpectedEndOfInput || k = ExpectedToken ||
                      k = UnterminatedString || k = UnterminatedEscape ||
                      k = TruncatedUnicodeEscape || k = BadEscape || k = BadHexDigit ||
                      k = MalformedNumber || k = NullNotRepresentable ||
                      k = TrailingCharacters || k = DuplicateMember))))
  = ()

(* THE BYTE VERDICT IS CHECKED FIRST: a false verdict is `RLimit LBytes` at the start of the
   input, before the descent has read a character — whatever the input, whatever the bounds. *)
let bytes_checked_before_the_descent
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (lim: lims)
  (s: list ch)
  : Lemma (ensures parse_limited float_read cap pol b lim false s == RLimit LBytes s)
  = ()

(* ---- the string bound, exactly, on the family `"aaa…a"` ---- *)

(* `k` characters `a`, then the suffix. *)
[@@ noextract_to "FSharp"]
let rec rep_a (k: list unit) (rest: list ch) : Tot (list ch) (decreases k) =
  match k with
  | [] -> rest
  | _ :: t -> CLa :: rep_a t rest

(* The decoded characters, accumulated as `string_body` accumulates them. *)
[@@ noextract_to "FSharp"]
let rec olit_a (k: list unit) (acc: list och) : Tot (list och) (decreases k) =
  match k with
  | [] -> acc
  | _ :: t -> olit_a t (OLit CLa :: acc)

(* A record with ONE bound set. *)
let only_str (m: list unit) : lims = { lstr = Bounded m; litems = Unbounded; lmembers = Unbounded }
let only_items (m: list unit) : lims = { lstr = Unbounded; litems = Bounded m; lmembers = Unbounded }
let only_members (m: list unit) : lims = { lstr = Unbounded; litems = Unbounded; lmembers = Bounded m }

#push-options "--fuel 6 --ifuel 3 --z3rlimit 80"

(* Within the bound: every character is taken, and the string closes at its quote. Generalised
   over the count already taken and the accumulator, which is what makes it inductive. *)
[@@ noextract_to "FSharp"]
let rec str_accepts (m k n: list unit) (acc: list och) (rest: list ch)
  : Lemma (requires llen n + llen k <= llen m)
          (ensures string_body (Bounded m) n false acc (rep_a k (CQuote :: rest))
                   == POk (rev (olit_a k acc)) rest)
          (decreases k) =
  match k with
  | [] -> ()
  | _ :: t -> str_accepts m t (() :: n) (OLit CLa :: acc) rest

(* Past the bound: the `max + 1`-th character is refused as the string bound's breach — and with
   THIS kind, because there is nothing else wrong with the string. *)
[@@ noextract_to "FSharp"]
let rec str_refuses (m k n: list unit) (acc: list och) (rest: list ch)
  : Lemma (requires llen n <= llen m /\ llen n + llen k > llen m)
          (ensures (let r = string_body (Bounded m) n false acc (rep_a k (CQuote :: rest)) in
                    PErr? r /\ PErr?.k r == LimitExceeded LString))
          (decreases k) =
  match k with
  | [] -> ()
  | _ :: t -> if llen n >= llen m then () else str_refuses m t (() :: n) (OLit CLa :: acc) rest

(* THE STRING BOUND, EXACTLY: the document `"aaa…a"` of `k` characters, under a string bound of
   `m` code points and no other, is accepted iff `k <= m`, and refused as `RLimit LString`
   otherwise — at every `k` and every `m`. *)
let string_bound_exact
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (m k: list unit)
  : Lemma (ensures (let r = parse_limited float_read cap pol b (only_str m) true
                              (CQuote :: rep_a k [CQuote]) in
                    (llen k <= llen m ==> r == ROk (JStr (rev (olit_a k [])))) /\
                    (llen k > llen m ==> RLimit? r /\ RLimit?.l r == LString)))
  = if llen k <= llen m then str_accepts m k [] [] [] else str_refuses m k [] [] []

(* ---- the items bound, exactly, on the family `["","",…,""]` ---- *)

(* The innermost value is the empty STRING, for the reason section 7's family gives: it ends at
   its own quote whatever follows. `more_strs k` is `,"",…,""]` with `k` further items. *)
[@@ noextract_to "FSharp"]
let rec more_strs (k: list unit) : Tot (list ch) (decreases k) =
  match k with
  | [] -> [CRBrack]
  | _ :: t -> CComma :: CQuote :: CQuote :: more_strs t

[@@ noextract_to "FSharp"]
let rec empties (k: list unit) (acc: list jval) : Tot (list jval) (decreases k) =
  match k with
  | [] -> acc
  | _ :: t -> empties t (JStr [] :: acc)

(* Within the bound: every item is read, and the array closes at its bracket. *)
[@@ noextract_to "FSharp"]
let rec items_accept
  (float_read: list ch -> freadv) (cap: string) (tol: bool) (b: list unit) (m k: list unit)
  (acc: list jval)
  : Lemma (requires llen acc + llen k + 1 <= llen m)
          (ensures parse_items float_read cap (only_items m) tol b acc
                     (CQuote :: CQuote :: more_strs k)
                   == POk (rev (empties k (JStr [] :: acc))) [])
          (decreases k) =
  match k with
  | [] -> ()
  | _ :: t -> items_accept float_read cap tol b m t (JStr [] :: acc)

(* Past the bound: the `max + 1`-th item is refused BEFORE it is read, as the items bound's
   breach. *)
[@@ noextract_to "FSharp"]
let rec items_refuse
  (float_read: list ch -> freadv) (cap: string) (tol: bool) (b: list unit) (m k: list unit)
  (acc: list jval)
  : Lemma (requires llen acc <= llen m /\ llen acc + llen k + 1 > llen m)
          (ensures (let r = parse_items float_read cap (only_items m) tol b acc
                              (CQuote :: CQuote :: more_strs k) in
                    PErr? r /\ PErr?.k r == LimitExceeded LItems))
          (decreases k) =
  match k with
  | [] -> ()
  | _ :: t ->
    if llen acc >= llen m then () else items_refuse float_read cap tol b m t (JStr [] :: acc)

(* THE ITEMS BOUND, EXACTLY: the array of `k + 1` empty strings, under an items bound of `m` and
   no other, is accepted iff `k + 1 <= m`, and refused as `RLimit LItems` otherwise. The depth
   budget must admit the one container. *)
let items_bound_exact
  (float_read: list ch -> freadv) (cap: string) (pol: policy) (b: list unit) (m k: list unit)
  : Lemma (requires Cons? b)
          (ensures (let r = parse_limited float_read cap pol b (only_items m) true
                              (CLBrack :: CQuote :: CQuote :: more_strs k) in
                    (llen k + 1 <= llen m ==> r == ROk (JArr (rev (empties k [JStr []])))) /\
                    (llen k + 1 > llen m ==> RLimit? r /\ RLimit?.l r == LItems)))
  = let tol = EraseMemberNull? pol in
    match b with
    | _ :: b' ->
      if llen k + 1 <= llen m then items_accept float_read cap tol b' m k []
      else items_refuse float_read cap tol b' m k []

#pop-options

(* ---- the rest, exhibited ---- *)

(* The witness parser of section 9 under a limits record, with the byte verdict true. *)
[@@ noextract_to "FSharp"]
let wl_parse (lim: lims) (b: list unit) (s: list ch) : Tot jresult =
  parse_limited fr_all_finite "2" RejectNull b lim true s

(* `{"a":"","b":""}`. *)
[@@ noextract_to "FSharp"]
let obj2: list ch =
  [CLBrace; CQuote; CLa; CQuote; CColon; CQuote; CQuote; CComma;
   CQuote; CLb; CQuote; CColon; CQuote; CQuote; CRBrace]

(* `["","",%]` — two items within an items bound of two, then one the grammar would refuse.
   Extracted, because a twin reads it. *)
let bad3: list ch =
  [CLBrack; CQuote; CQuote; CComma; CQuote; CQuote; CComma; COther "%"; CRBrack]

(* `{"ab":""}` — a member KEY of two code points. *)
[@@ noextract_to "FSharp"]
let keydoc: list ch =
  [CLBrace; CQuote; CLa; CLb; CQuote; CColon; CQuote; CQuote; CRBrace]

(* THE EXHIBITS. The members bound: `{"a":"","b":""}` under two is read, under one is refused at
   the second key's opening quote, and `{}` under zero is read. The empty array under an items
   bound of zero is read. The depth cap under the limited entry point is `RLimit LDepth` at the
   second bracket of `[[]]`. A breach OUTRANKS a later malformed item: `["","",%]` under an items
   bound of two is the items breach, not `UnexpectedChar`, because the third item is refused
   before it is read. The string bound reaches a member key: `{"ab":""}` under a string bound of
   one is refused after the key's second character. And a false byte verdict is refused before
   anything is read. *)
let limits_exhibited (_: unit)
  : Lemma (ensures
      ROk? (wl_parse (only_members [(); ()]) [()] obj2) /\
      wl_parse (only_members [()]) [()] obj2
        == RLimit LMembers [CQuote; CLb; CQuote; CColon; CQuote; CQuote; CRBrace] /\
      ROk? (wl_parse (only_members []) [()] [CLBrace; CRBrace]) /\
      ROk? (wl_parse (only_items []) [()] [CLBrack; CRBrack]) /\
      wl_parse unbounded [()] [CLBrack; CLBrack; CRBrack; CRBrack]
        == RLimit LDepth [CLBrack; CRBrack; CRBrack] /\
      wl_parse (only_items [(); ()]) [()] bad3 == RLimit LItems [COther "%"; CRBrack] /\
      wl_parse (only_str [()]) [()] keydoc
        == RLimit LString [CQuote; CColon; CQuote; CQuote; CRBrace] /\
      parse_limited fr_all_finite "2" RejectNull [()] unbounded false [COther "%"]
        == RLimit LBytes [COther "%"])
  = assert_norm (
      ROk? (wl_parse (only_members [(); ()]) [()] obj2) /\
      wl_parse (only_members [()]) [()] obj2
        == RLimit LMembers [CQuote; CLb; CQuote; CColon; CQuote; CQuote; CRBrace] /\
      ROk? (wl_parse (only_members []) [()] [CLBrace; CRBrace]) /\
      ROk? (wl_parse (only_items []) [()] [CLBrack; CRBrack]) /\
      wl_parse unbounded [()] [CLBrack; CLBrack; CRBrack; CRBrack]
        == RLimit LDepth [CLBrack; CRBrack; CRBrack] /\
      wl_parse (only_items [(); ()]) [()] bad3 == RLimit LItems [COther "%"; CRBrack] /\
      wl_parse (only_str [()]) [()] keydoc
        == RLimit LString [CQuote; CColon; CQuote; CQuote; CRBrace] /\
      parse_limited fr_all_finite "2" RejectNull [()] unbounded false [COther "%"]
        == RLimit LBytes [COther "%"])

(* ======================================================================================
   14. THE TOKEN READER (Phase 467) — `Reader.peek`, `Reader.readNull`, and the canonical
       reading over them proved to BE the parse.

      Production's `Reader` (src/Fuaran.Core.Wire/Decoder.fs) reads a document through the
      scanner `Json.read` runs; since Phase 467 it also answers the KIND of the value due without
      reading it (`Reader.peek`, F#: `JsonToken`) and reads a `null` token on the host's own rule
      (`Reader.readNull`), so a wire host whose null answer depends on WHERE the null stands reads
      with Core's reader alone. What is modelled here is the token dispatch (`peek_at`, the match
      `parseValue` makes, answered instead of taken), the null read (`read_null`, the literal
      consumed with no policy consulted), and the CANONICAL reading over the token surface — the
      one every host's reading specialises: a container is walked through the scanner's own
      member and item loops (production: `Reader.members` / `Reader.items` run `objectLoop` /
      `arrayLoop`), a scalar is read through `Reader.value` (production: `parseValue` at that
      position), and a null is left to `Reader.value` too, which answers it by the policy. That
      reading admits exactly the strict grammar's language, and the theorem is that it IS the
      strict parse: `read_rebuilt` equals `parse_limited` under `RejectNull` on EVERY input — the
      same value, or the same kind, message and position, or the same breach — not merely on the
      null-free ones, which fall out as the corollary `reader_rebuilds_every_accepted_document`.

      What is NOT modelled: the path a host reads at a null (`Reader.path`; the breach's path is
      outside this model too, section 13) and the re-scan after a shape mismatch, which admits
      the nulls the host read — both are checked by the differential (`JsonReaderTests.fs`).
   ====================================================================================== *)

(* F#: `JsonToken`. *)
type tok =
  | TNull
  | TBool
  | TNumber
  | TString
  | TArray
  | TObject

(* F#: `Scanner.Token` at a value position (`w`, whitespace already skipped) — the first
   character's kind, unconsumed. `None` where no value can start: the end of input, or a character
   outside the grammar — which production raises as the grammar's refusal, and which the canonical
   reading below hands to `parse_value`, which names it. The refinement is what the reading's
   dispatch reads: a container token stands exactly where a container starts. *)
let peek_at (w: list ch)
  : Tot (o: option tok { (o == Some TObject <==> (Cons? w /\ CLBrace? (Cons?.hd w))) /\
                         (o == Some TArray <==> (Cons? w /\ CLBrack? (Cons?.hd w))) }) =
  match w with
  | CQuote :: _ -> Some TString
  | CLBrace :: _ -> Some TObject
  | CLBrack :: _ -> Some TArray
  | CLt :: _ -> Some TBool
  | CLf :: _ -> Some TBool
  | CLn :: _ -> Some TNull
  | c :: _ -> if c = CMinus || is_digit c then Some TNumber else None
  | [] -> None

(* F#: `Reader.peek` — the token at the cursor, whitespace skipped first. *)
let peek (s: list ch) : Tot (option tok) = peek_at (skip_ws s)

(* F#: `Scanner.Null` (`Reader.readNull`) — the four characters of the literal consumed on the
   HOST's rule, no policy consulted; a near miss (`nul`) is the literal's own refusal at the value
   position, as `parseLiteral` names it. *)
let read_null (s: list ch) : Tot (pres unit) =
  let w = skip_ws s in
  match w with
  | CLn :: CLu :: CLl :: CLl :: t -> POk () t
  | _ -> PErr ExpectedToken (msg_expect_lit "null") w

(* A token is due exactly where `parse_value` can read one: where `peek` answers `None` the
   descent refuses, by the grammar. *)
let no_token_no_value
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (tol: bool) (b: list unit) (s: list ch)
  : Lemma (ensures None? (peek s) ==> PErr? (parse_value float_read cap lim tol b s))
  = ()

(* THE CANONICAL READING over the token surface, under the strict policy. One function per member
   of the parser's group, in the group's own termination order, with the parser's own refinements:
   `rebuild_value` dispatches on the token, a container through the loops below, everything else
   (a scalar, a null, no value) through `parse_value` AT THAT POSITION — which is what
   `Reader.value` runs — and the two loops are `objectLoop` / `arrayLoop` with the host's reading
   where `parseValue` stood. F#: `rebuilt` in `tests/Fuaran.Core.Tests/JsonReaderTests.fs`, the
   reading the differential holds production to. *)
let rec rebuild_value
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit) (s: list ch)
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) < llen s) /\ depth_confined r /\
                        bounds_confined lim r })
        (decreases %[llen s; 2])
  =
  let w = skip_ws s in
  match peek_at w with
  | Some TObject -> rebuild_object float_read cap lim b w
  | Some TArray -> rebuild_array float_read cap lim b w
  | _ -> parse_value float_read cap lim false b s

and rebuild_object
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (w: list ch { starts_container w })
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) < llen w) /\ depth_confined r /\
                        bounds_confined lim r })
        (decreases %[llen w; 1])
  =
  match b with
  | [] -> PErr MaxDepthExceeded (msg_depth cap) w
  | _ :: b' ->
    (match expect CLBrace w with
     | PErr k m a -> PErr k m a
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrace :: t2 -> POk (JObj []) t2
        | _ ->
          (match rebuild_members float_read cap lim b' [] t1 with
           | PErr k m a -> PErr k m a
           | POk fs r -> POk (JObj fs) r)))

and rebuild_array
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (w: list ch { starts_container w })
  : Tot (r: pres jval { (POk? r ==> llen (POk?.rest r) < llen w) /\ depth_confined r /\
                        bounds_confined lim r })
        (decreases %[llen w; 1])
  =
  match b with
  | [] -> PErr MaxDepthExceeded (msg_depth cap) w
  | _ :: b' ->
    (match expect CLBrack w with
     | PErr k m a -> PErr k m a
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrack :: t2 -> POk (JArr []) t2
        | _ ->
          (match rebuild_items float_read cap lim b' [] t1 with
           | PErr k m a -> PErr k m a
           | POk xs r -> POk (JArr xs) r)))

(* F#: `Reader.members` — `objectLoop` with the host's reading of each value. The strict loop
   has no erasure fork: every member's value is read, a null among them answered by
   `rebuild_value`'s own dispatch. *)
and rebuild_members
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Tot (r: pres (list (list och & jval)) { (POk? r ==> llen (POk?.rest r) <= llen s) /\
                                            depth_confined r /\ bounds_confined lim r })
        (decreases %[llen s; 0])
  =
  let w = skip_ws s in
  if spent lim.lmembers acc then PErr (LimitExceeded LMembers) msg_limit w
  else
  match parse_string lim.lstr w with
  | PErr k m a -> PErr k m a
  | POk key t ->
    let t1 = skip_ws t in
    (match expect CColon t1 with
     | PErr k m a -> PErr k m a
     | POk _ t2 ->
       let t3 = skip_ws t2 in
       (match rebuild_value float_read cap lim b t3 with
        | PErr k m a -> PErr k m a
        | POk v t4 ->
          if has_key key acc then PErr DuplicateMember msg_duplicate w
          else
            let t5 = skip_ws t4 in
            (match t5 with
             | CComma :: t6 -> rebuild_members float_read cap lim b ((key, v) :: acc) t6
             | CRBrace :: t6 -> POk (rev ((key, v) :: acc)) t6
             | _ -> PErr ExpectedToken "expected ',' or '}'" t5)))

(* F#: `Reader.items` — `arrayLoop` with the host's reading of each item. *)
and rebuild_items
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (acc: list jval) (s: list ch)
  : Tot (r: pres (list jval) { (POk? r ==> llen (POk?.rest r) <= llen s) /\ depth_confined r /\
                               bounds_confined lim r })
        (decreases %[llen s; 3])
  =
  if spent lim.litems acc then PErr (LimitExceeded LItems) msg_limit s
  else
  match rebuild_value float_read cap lim b s with
  | PErr k m a -> PErr k m a
  | POk v t ->
    let t1 = skip_ws t in
    (match t1 with
     | CComma :: t2 -> rebuild_items float_read cap lim b (v :: acc) t2
     | CRBrack :: t2 -> POk (rev (v :: acc)) t2
     | _ -> PErr ExpectedToken "expected ',' or ']'" t1)

(* F#: `Reader.read` with the canonical reading — the byte verdict, the reading, the trailing-input
   test, and every breach lifted exactly as `parse_limited` lifts it. *)
let read_rebuilt
  (float_read: list ch -> freadv) (cap: string) (b: list unit) (lim: lims) (bytes_ok: bool)
  (s: list ch)
  : Tot jresult =
  if not bytes_ok then RLimit LBytes s
  else
    match rebuild_value float_read cap lim b s with
    | PErr MaxDepthExceeded _ a -> RLimit LDepth a
    | PErr (LimitExceeded l) _ a -> RLimit l a
    | PErr k m a -> RErr k m a
    | POk v r ->
      let r1 = skip_ws r in
      if Nil? r1 then ROk v else RErr TrailingCharacters "trailing characters" r1

(* ---- THEOREM — the canonical reading IS the strict parse ---- *)

(* One lemma per member of the group, in the group's own termination order, following the
   descent as section 11's induction does. The token dispatch is the only place the two differ in
   shape, and `peek_at`'s refinement is what closes it: a container token stands exactly where
   `parse_value` dispatches to the container, and everywhere else the reading IS `parse_value`. *)
[@@ noextract_to "FSharp"]
let rec rebuild_is_parse_value
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit) (s: list ch)
  : Lemma (ensures rebuild_value float_read cap lim b s == parse_value float_read cap lim false b s)
          (decreases %[llen s; 2]) =
  let w = skip_ws s in
  match w with
  | CLBrace :: _ -> rebuild_is_parse_object float_read cap lim b w
  | CLBrack :: _ -> rebuild_is_parse_array float_read cap lim b w
  | _ -> ()

and rebuild_is_parse_object
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures rebuild_object float_read cap lim b w == parse_object float_read cap lim false b w)
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrace w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrace :: _ -> ()
        | _ -> rebuild_is_parse_members float_read cap lim b' [] t1))

and rebuild_is_parse_array
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (w: list ch { starts_container w })
  : Lemma (ensures rebuild_array float_read cap lim b w == parse_array float_read cap lim false b w)
          (decreases %[llen w; 1]) =
  match b with
  | [] -> ()
  | _ :: b' ->
    (match expect CLBrack w with
     | PErr _ _ _ -> ()
     | POk _ t ->
       let t1 = skip_ws t in
       (match t1 with
        | CRBrack :: _ -> ()
        | _ -> rebuild_is_parse_items float_read cap lim b' [] t1))

and rebuild_is_parse_members
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (acc: list (list och & jval)) (s: list ch)
  : Lemma (ensures rebuild_members float_read cap lim b acc s ==
                   parse_members float_read cap lim false b acc s)
          (decreases %[llen s; 0]) =
  let w = skip_ws s in
  if spent lim.lmembers acc then ()
  else
  match parse_string lim.lstr w with
  | PErr _ _ _ -> ()
  | POk key t ->
    let t1 = skip_ws t in
    (match expect CColon t1 with
     | PErr _ _ _ -> ()
     | POk _ t2 ->
       let t3 = skip_ws t2 in
       rebuild_is_parse_value float_read cap lim b t3;
       (match parse_value float_read cap lim false b t3 with
        | PErr _ _ _ -> ()
        | POk v t4 ->
          if has_key key acc then ()
          else
            let t5 = skip_ws t4 in
            (match t5 with
             | CComma :: t6 -> rebuild_is_parse_members float_read cap lim b ((key, v) :: acc) t6
             | _ -> ())))

and rebuild_is_parse_items
  (float_read: list ch -> freadv) (cap: string) (lim: lims) (b: list unit)
  (acc: list jval) (s: list ch)
  : Lemma (ensures rebuild_items float_read cap lim b acc s == parse_items float_read cap lim false b acc s)
          (decreases %[llen s; 3]) =
  rebuild_is_parse_value float_read cap lim b s;
  (match parse_value float_read cap lim false b s with
   | PErr _ _ _ -> ()
   | POk v t ->
     let t1 = skip_ws t in
     (match t1 with
      | CComma :: t2 -> rebuild_is_parse_items float_read cap lim b (v :: acc) t2
      | _ -> ()))

(* THE READER REBUILDS THE PARSE. For every document, every limits record, every byte verdict and
   every depth budget, the canonical reading over the token surface answers exactly what the
   strict limited parse answers — the same value, the same kind, message and position, or the same
   breach at the same suffix. Production: `Reader.read` with the `rebuilt` reading is `Json.read`
   under `RejectNull`, and so every host reading that specialises it (reading a null on its own
   rule where `rebuilt` hands it to the policy) departs from the parse at the nulls it admits and
   nowhere else. *)
[@@ noextract_to "FSharp"]
let reader_rebuilds_the_parse
  (float_read: list ch -> freadv) (cap: string) (b: list unit) (lim: lims) (bytes_ok: bool)
  (s: list ch)
  : Lemma (ensures read_rebuilt float_read cap b lim bytes_ok s ==
                   parse_limited float_read cap RejectNull b lim bytes_ok s) =
  rebuild_is_parse_value float_read cap lim b s

(* The corollary in the shape the phase names: on every document the strict parse ACCEPTS — a
   null-free one, since the strict policy refuses every null — the reader's tokens rebuild
   exactly the value `parse` returns. *)
[@@ noextract_to "FSharp"]
let reader_rebuilds_every_accepted_document
  (float_read: list ch -> freadv) (cap: string) (b: list unit) (s: list ch)
  : Lemma (ensures (let p = parse float_read cap RejectNull b s in
                    ROk? p ==> read_rebuilt float_read cap b unbounded true s == p)) =
  limited_at_no_bound_is_the_parser float_read cap RejectNull b s;
  reader_rebuilds_the_parse float_read cap b unbounded true s

(* ======================================================================================
   TWINS (Phase 309) — the extractor premise, sampled at this model. What a twin is, why it
   is here and how the list is evaluated are `Twin`'s (Phase 504), which every model opens.
   ====================================================================================== *)

(* `{"a":[1,{"b":"c"}]}` — a document the token reading walks through every arm. *)
let nested_doc: list ch =
  [ CLBrace; CQuote; CLa; CQuote; CColon; CLBrack; CD1; CComma; CLBrace; CQuote; CLb; CQuote;
    CColon; CQuote; CLc; CQuote; CRBrace; CRBrack; CRBrace ]

(* The reading accepts it — a top-level boolean, because a discriminator inside the twins list
   extracts to a multi-line match F#'s parser refuses in that position. *)
let rebuilt_nested_accepts: bool =
  ROk? (read_rebuilt (fun _ -> FFinite) "c" [ (); (); () ] unbounded true nested_doc)

let twins : list twin = [
  { tname = "a-negative-fraction-is-a-number";
    tholds = (fun () -> is_json_number [ CMinus; CD0; CDot; CD5 ] = true) };
  { tname = "a-leading-zero-then-digit-is-not";
    tholds = (fun () -> is_json_number [ CD0; CD1 ] = false) };
  { tname = "parse-string-stops-at-the-quote";
    tholds = (fun () -> parse_string Unbounded [ CQuote; CLa; CQuote; CSpace ] = POk [ OLit CLa ] [ CSpace ]) };
  { tname = "parse-reads-true";
    tholds = (fun () -> parse (fun _ -> FFinite) "c" RejectNull [] [ CLt; CLr; CLu; CLe ] = ROk (JBool true)) };
  { tname = "parse-refuses-trailing-characters";
    tholds = (fun () ->
      parse (fun _ -> FFinite) "c" RejectNull [] [ CLt; CLr; CLu; CLe; CSpace; CComma ]
      = RErr TrailingCharacters "trailing characters" [ CComma ]) };
  { tname = "parse-refuses-a-repeated-member";
    tholds = (fun () ->
      parse (fun _ -> FFinite) "c" RejectNull [ (); () ] dup_doc
      = RErr DuplicateMember msg_duplicate [ CQuote; CLa; CQuote; CColon; CD0; CRBrace ]) };
  { tname = "parse-string-refuses-a-raw-control";
    tholds = (fun () ->
      parse_string Unbounded [ CQuote; CTab; CQuote ] = PErr BadEscape (msg_ctrl CTab) [ CTab; CQuote ]) };
  { tname = "parse-limited-refuses-the-third-item-before-reading-it";
    tholds = (fun () ->
      parse_limited (fun _ -> FFinite) "c" RejectNull [ () ] (only_items [ (); () ]) true bad3
      = RLimit LItems [ COther "%"; CRBrack ]) };
  { tname = "parse-limited-at-no-bound-reads-what-parse-reads";
    tholds = (fun () ->
      parse_limited (fun _ -> FFinite) "c" RejectNull [] unbounded true [ CLt; CLr; CLu; CLe ]
      = ROk (JBool true)) };
  { tname = "peek-names-a-null-without-reading-it";
    tholds = (fun () -> peek [ CSpace; CLn; CLu; CLl; CLl ] = Some TNull) };
  { tname = "read-null-refuses-a-near-miss-as-the-literal";
    tholds = (fun () ->
      read_null [ CLn; CLu; CLl ] = PErr ExpectedToken (msg_expect_lit "null") [ CLn; CLu; CLl ]) };
  { tname = "the-rebuilt-reading-reads-what-parse-limited-reads";
    tholds = (fun () ->
      read_rebuilt (fun _ -> FFinite) "c" [ (); (); () ] unbounded true nested_doc
      = parse_limited (fun _ -> FFinite) "c" RejectNull [ (); (); () ] unbounded true nested_doc) };
  { tname = "the-rebuilt-reading-accepts-a-nested-document";
    tholds = (fun () -> rebuilt_nested_accepts = true) } ]

let _ = assert_norm (twins_hold twins == true)
