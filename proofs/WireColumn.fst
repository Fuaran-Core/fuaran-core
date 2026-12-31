(*
   WireColumn — an F* model of the COLUMNAR CODEC, with its image and its round trip as machine-checked
   theorems (fuaran-core Phase 306).

   WHAT IS MODELLED. `src/Fuaran.Core.Column/` at the LIST LEVEL: a column is its name, its type
   and its cells, `{ name; ctype; cells }`, and over that column `ColumnType.tag` / `ofTag` /
   `widens`, `Cell.typeOf`, `DecimalText.tryCanonical` / `isCanonical`, `Table.validate`'s five
   clauses with the cell scan `firstUncarriableCell` performed before Phase 417, and
   `ColumnCodec.encodeJson` / `decodeJson` / `tryEncode` with every private function those three
   reach (`absentSlot`, the cell encoder `cellJson` that `columnJson` applied per cell, `schemaJson`,
   the cell reader `decodeCell` that `decodeColumn` applied per slot, `decodeSchemaEntry`,
   `decodeSchema`, `columnParts`, `uniqueColumnKeys`), each clause for clause as the source had
   it. The level is the `JVal`: `encodeJson` builds one and `decodeJson` reads one, and everything
   the codec decides it decides there. The strings either side of it are `Canonical.write Rendering.CrossHost` and the
   parser, which `WireCanon.fst` and `JsonParse.fst` already model; section 9 says exactly how far
   this module's theorems compose with those, and where they stop.

   WHAT THE SOURCE IS NOW, AND WHY THE LIST MODEL STANDS (Phase 419). Since Phase 417 a column is
   NOT a cell list: `Column` holds one typed `Vector` and a validity mask behind the `ColumnData`
   union, `Table.validate`'s clause (e) scans the typed storage (a mask of the wrong length first,
   then the case's own scan at the present rows), `columnJson` walks the vector and the mask rather
   than mapping `cellJson` over cells, and `decodeColumn` fills a typed vector through typed readers
   rather than building cells. The cells are reached through `Column.toCells`, built through
   `Column.ofCells`. This module keeps the list form, and `ColumnRefinement.fst` is the bridge that
   makes its theorems about the code that runs: it models the typed column clause for clause —
   every `Vector` read through its `toArray`, so the models see CONTENTS and never storage — and
   proves the map from the typed column to this module's column (name, the case's type, `toCells`)
   a bijection on the columns `validate` accepts, under which `validate` and `encodeJson` agree
   (`validate_agrees`, `encode_agrees`), with `ofCells` then `toCells` answering this module's
   `norm_cells` (`to_cells_of_cells`) and `ofCells` of `toCells` the column itself
   (`of_cells_to_cells`). Theorems 1 and 2 below are restated there OF THE TYPED COLUMN
   (`typed_decode_image_is_valid`, `typed_round_trip`), and the widening half of `normal_table` is
   proved VACUOUS on it (`norm_cells_vacuous`): a typed float or decimal column holds no `Int` to
   widen, so of the three refutations in section 8 only the column-order one still arises for a
   typed table, and a typed table in schema order round-trips LITERALLY
   (`typed_round_trip_in_schema_order`). One consequence for the differential is recorded where it
   bites: clause (e)'s `TypeMismatch` arm (a present cell outside its column's type) is proved
   unreachable through the map, so from production it is reached only through clause (c), a column
   whose type is not its schema entry's.

   WHY THE PHASE EXISTS. The source makes two promises in doc comments. `Table.validate`: "Over
   what it accepts, `ColumnCodec.tryEncode` is exactly `Ok (encode src)` … and `ColumnCodec.decode`
   ends in it, so a table that encodes is a table that decodes." And the codec law the suite
   samples: a table that encodes comes back. A law samples; a quantifier does not. Two statements
   close the gap:

     - THE IMAGE (`decode_image_is_valid`, `encode_image_revalidates`). Whatever `decode_json`
       answers `Embedded t` for is a table `validate` accepts. Read off the last line of
       production's decode that is true by construction, so the content worth proving is the half
       that is NOT: the table decode REBUILDS from the encoding of a validated table — schema
       order, schema names, widened cells — is itself one `validate` accepts. Without that the
       final `validate` could refuse the encoder's own output and the round trip would be an
       error.
     - THE ROUND TRIP (`round_trip`). For every table `validate` accepts,
       `decode_json (encode_json (Embedded t)) == Good (Embedded (normal_table t))`.

   WHAT IS PROVED, AND WHAT IS NOT. The ladder states both, once: the rows of `../proofs.json`
   whose `evidence.model` is this file, each with its `statement` and its `boundary`. `README.md`
   renders them in this model's section.

   WHAT DECODE ACCEPTS THAT ENCODE NEVER WRITES. The converse direction — `encode (decode d) = d` —
   is not claimed and is false; section 8 exhibits why, because each is a fact about the shipped
   decoder worth a reader's attention: a `columns` member the schema does not name is read past —
   the must-ignore rule `decodeJson`'s doc comment states, where `validate` REFUSES the table that
   document would have meant (`decode_drops_a_column_outside_the_schema`,
   `validate_refuses_a_column_outside_the_schema`); a masked slot is never read, so any value may
   sit in it (`decode_never_reads_a_masked_slot`); under an empty schema `columns` need not be an
   object at all (`decode_never_reads_columns_under_an_empty_schema`); and a surplus root member
   is read past unless it is called `ref`, which wins over `columns`
   (`decode_ignores_a_surplus_root_member`, `ref_wins_over_columns`).

   WHAT IS NOT MODELLED, AND WHY THAT DOES NOT WEAKEN THE TWO THEOREMS.

     - THE LENIENT-INGEST ARMS. `decodeJson` reads five shapes the encoder never writes: a
       document with no `schema` (types inferred per `inferColumnType`), a column that is a bare
       array (`columnParts`), a wrapped column with no `validity` mask, an epoch NUMBER in a
       timestamp column (`epochToIso` / `isoOfEpochSeconds`), and a whole-valued JSON FLOAT in a
       decimal column. Where production enters one of those arms the model answers
       `Bad OutOfModel` — a verdict of the MODEL, not a refusal of the codec — so a differential
       over the model must skip exactly those documents. The theorems lose nothing by it: both are
       about the image of `encode_json`, which always writes the schema, always writes the wrapped
       `{values, validity}` form, writes a timestamp and a decimal as a string, and so never
       reaches an arm that answers `OutOfModel`. `round_trip` concluding `Good` is itself the proof
       of that. `decode_image_is_valid` holds for every input because `OutOfModel` is a `Bad`.
       One consequence is stated rather than left to be found: the model's float arm in a
       timestamp and a decimal column is `OutOfModel` WHICHEVER way production's guard falls (the
       guard is float arithmetic the model does not carry), so a fractional float there, which
       production refuses as a `TypeMismatch`, is also outside the differential.

     - THE NUMBERS ARE OPAQUE, as they are in `WireCanon.fst` and for the same reason: `jval` is
       parametric in the int and float carriers, and what a host computes about a number is a
       field of the `host` record — `to_float` (F#: `float i`), `int_text` (F#: `string i`),
       `finite` (F#: `JVal.nonFiniteToken f = None`). The two facts the codec needs about them are
       NAMED HYPOTHESES of the theorems, never assumptions of the module:
         * `int_text_canonical` — the decimal text of an int is canonical decimal text. It is what
           makes an `Int` in a decimal column decode at all.
         * `int_floats_finite` — the float of an int is finite. It is what lets the widened cell
           through the `validate` decode ends in.
         * `int_text_int64` (Phase 893) — the decimal text of an int is canonical int64 text. It is
           what makes an `Int` in an int64 column decode.
       All three are facts about .NET's `Int32`, true of every one of its values, and sampled by the
       differential rather than proved here. Section 8 shows each is NECESSARY, not merely
       convenient: a host where one fails is a host where the round trip is an error.

     - THE CALENDAR IS MODELLED SINCE PHASE 430, in `Temporal.fst`, which this module opens:
       `TemporalText.isCanonicalDate` / `isCanonicalTimestamp` / `tryInstant` / `unitOf` are that
       module's `is_canonical_date` / `is_canonical_timestamp` / `try_instant` / `unit_of` over the
       same character alphabet, with the calendar's round trips proved there. Until Phase 430 the two
       predicates were fields of the `host` record (`is_date`, `is_timestamp`), because digit
       arithmetic over a Gregorian calendar was exactly what the theorems did not need; what moved
       them into the model is the UNIT (Phase 422): `Cell.typeOf` names a timestamp's coarsest unit
       from its text, so the cell typing that `validate`'s clause (e) and `ofCells` read cannot be a
       host field without making every theorem about the typing a theorem about the host. The two
       theorems still need of it only what they needed before: `validate` and `decodeCell` ask the
       same predicate of the same text, and a unit's reading is the coarsest unit widened
       (`Temporal.unit_of_coarsest`), which is what makes a validated timestamp decode.

     - THE 64-BIT INTEGER IS TEXT (Phase 893). An `int64` crosses the wire as the JSON string of
       its canonical decimal digits, and the model carries it as that text: `Int64 s`, with
       `is_int64_text` the shape (an optional `-`, then `0` or digits with no leading zero, and no `-0`) and the range (the magnitude, by
       length and then digit by digit, against the two bounds' digits). No integer enters the
       extraction. Production holds an `int64` and writes `string i`; that the two agree — the
       text of every `int64` is canonical, and every canonical text is one `int64`'s — is the
       bridge's, sampled by the differential, exactly as `int_text` is for an `Int32`.

     - THE DECIMAL CANONICALISER IS MODELLED, not abstracted, because it is trimming and no
       arithmetic: `parts`, `render` and `tryCanonical` clause for clause over the character
       alphabet `WireCanon` already has. `DecimalText.compare` / `add` / `tryToFloat` are the
       aggregate's, not the codec's, and are not here.

     - `Column.aggregate`, `Schema.diff` / `classify` / `fingerprint`, `errorString`. None is on
       the path between a table and its encoding.

     - ERROR PROSE. `ColumnError`'s cases are kept and their free-text details are not: a
       `MalformedShape` here carries no message, a `TypeMismatch` its column and the expected
       type, a `LengthMismatch` and a `RaggedColumns` their column and not the two counts. The
       theorems are about the `Good` path; the classes are kept so a differential can compare
       WHICH refusal, first found in production's order, and the counts are dropped because the
       extraction carries no integers (README, finding 2).

     - THE ACCUMULATE-AND-REVERSE LOOPS. Production's three `go acc` loops (`decodeSchema`,
       `decodeColumn`, `decodeJson`) build a reversed list and reverse it on success. The model
       writes each as the direct recursion it is equal to: the first error in list order wins in
       both, and the success value is the list in order. That equality is sampled by the
       differential, not proved — it is a claim about `List.rev`, not about the codec.

     - SETS ARE LISTS. `Table.firstDuplicate` threads an F# `Set<string>`; the model threads a
       list and asks `mem`. The standing `sets-are-lists` bridge, used at membership only.

   WHY `WireCanon` IS OPENED. For `jval`, `ch`, `mem`, `app` and `keys_of` — so that the value this
   codec builds is the SAME type the canonical renderer is proved about, and section 9's
   composition is a statement rather than a coercion. It is the choice `WireVersioning.fst` makes
   and for its reason. Of `WireCanon`'s PROOFS, section 9 takes `read_render` and
   `normalise_keeps_keys`, and section 2 takes the one list fact `app_nil`; nothing else.

   WHY THE MODULE IS `WireColumn` AND NOT `Column`. The reason `WireVersioning.fst` gives for its
   own prefix: the extracted oracle is a TOP-LEVEL F# module, and the differential host opens
   `Fuaran.Core`, which already carries a type AND a module called `Column`. The two would shadow
   each other exactly where the differential needs both in one expression. The phase's shard names
   the unprefixed file; this paragraph is the correction.

   HOW TO READ IT. Every definition names its F# counterpart in the comment above it. Sections 1-5
   are the model (types, decimal text, validate, encode, decode), 6 the normal form and the two
   named hypotheses, 7 the two theorems and their corollaries, 8 the refutations, the necessity
   of the hypotheses and the decode-only acceptances, 9 the join to the canonical renderer. No
   `assume`, no `admit`; every fuel setting is scoped to the computations that need it.

   Apache-2.0, like everything beside it.
*)
module WireColumn

open Twin
open ListAlgebra

(* Opening `WireCanon` brings its whole context into every query here, and this module's queries
   are list inductions that need none of it. Pruned for the reason `WireVersioning.fst` gives at
   the same line, and scoped here rather than in the leg's flags for the reason `WireCanon.fst`
   gives at its. *)
#set-options "--ext context_pruning"

open WireCanon
open Temporal

(* ======================================================================================
   1. THE TYPES (F#: `ColumnType`, `Cell`, `Column`, `Schema`, `Table`, `DataSource`,
      `ColumnError`), and what a host computes about a number.
   ====================================================================================== *)

(* F#: `ColumnType`, in declaration order. A timestamp type carries its `TimeUnit` (Phase 422;
   `Temporal.time_unit`). *)
type column_type =
  | IntType
  | FloatType
  | BoolType
  | StringType
  | DateType
  | TimestampType : u:time_unit -> column_type
  | DecimalType
  (* Phase 893 — appended, so every earlier case keeps its place. *)
  | Int64Type

(* F#: `Cell`, in declaration order — `Decimal` after `Null`, as production has it so that every
   case published before it kept its tag. Text is a character list, as it is everywhere in
   `WireCanon`. *)
type cell (num flt: eqtype) =
  | Int       : i:num -> cell num flt
  | Float     : f:flt -> cell num flt
  | Bool      : b:bool -> cell num flt
  | Str       : s:list ch -> cell num flt
  | Date      : s:list ch -> cell num flt
  | Timestamp : s:list ch -> cell num flt
  | Null      : cell num flt
  | Decimal   : s:list ch -> cell num flt
  (* Phase 893 — an `int64`, as its canonical decimal text (see the header). *)
  | Int64     : s:list ch -> cell num flt

(* F#: `{ Name: string; Type: ColumnType; Cells: Cell list }`. `type` is a keyword here. *)
type column (num flt: eqtype) = {
  name: list ch;
  ctype: column_type;
  cells: list (cell num flt);
}

(* F#: `{ Schema: Schema; Columns: Column list }`, with `Schema = (string * ColumnType) list`. *)
type table (num flt: eqtype) = {
  schema: list (list ch & column_type);
  columns: list (column num flt);
}

(* F#: `DataSource`. *)
type data_source (num flt: eqtype) =
  | Embedded : t:table num flt -> data_source num flt
  | Ref      : r:list ch -> data_source num flt

(* F#: the five details `Table.validate` and `uniqueColumnKeys` spell inside a `Malformed`. The
   prose is dropped and the fault is kept, with the name production puts in the message where it
   names one. *)
type table_fault =
  | DuplicateSchemaName : n:list ch -> table_fault
  | DuplicateColumnName : n:list ch -> table_fault
  | SchemaNameWithoutColumn
  | ColumnOutsideSchema
  | DuplicateColumnKey  : k:list ch -> table_fault

(* F#: `ColumnError`, less `NotJson` (the string level, which this module does not model) and less
   each case's prose — see the header. `MissingColumn n` is production's
   `MissingField ("columns." + n)`, kept apart so the model need not spell a concatenation.
   `OutOfModel` is NOT a production case: it is the model's verdict on a document that enters a
   lenient-ingest arm, and a differential skips every document it is answered for. *)
type column_error =
  | MissingField   : field:list ch -> column_error
  | MissingColumn  : col:list ch -> column_error
  | MalformedShape : column_error
  | UnknownType    : got:list ch -> column_error
  | TypeMismatch   : col:list ch -> expected:column_type -> column_error
  | LengthMismatch : col:list ch -> column_error
  | NonFiniteFloat : col:list ch -> column_error
  | Malformed      : fault:table_fault -> column_error
  | RaggedColumns  : col:list ch -> column_error
  | OutOfModel     : column_error

(* F#: `Result<'T, ColumnError>`. Not `WireCanon.outcome`, whose error is a string. *)
type res (a: Type) =
  | Good : v:a -> res a
  | Bad  : e:column_error -> res a

(* What the HOST computes about a number and about temporal text — every fact the codec reads and
   the model does not derive. See the header for why each is a parameter. *)
noeq
type host (num flt: eqtype) = {
  (* F#: `float i`. The `Int -> Float` widening. *)
  to_float     : num -> flt;
  (* F#: `string i`. The `Int -> Decimal` widening. The same function `WireCanon.wire`'s `int_str`
     names; a second field here only so that this record stands without a comparator and a reader
     it has no use for. *)
  int_text     : num -> list ch;
  (* F#: `JVal.nonFiniteToken f = None`. *)
  finite       : flt -> bool;
  (* F#: the literals `0` and `0.0` of `absentSlot`. *)
  zero_int     : num;
  zero_float   : flt;
}

(* ---- the member names and type tags the codec spells, in `WireCanon`'s alphabet ----

   Named constants for the reason `WireCanon`'s `true_chars` is one: a spelling the model must get
   exactly right is a definition, not a literal buried in a guard. `a`-`f` are hex-digit
   constructors and `u` is `CLu` in that alphabet, which is why these read oddly. *)

let schema_key : list ch =
  [CPlain "s"; CHexCh HDc; CPlain "h"; CHexCh HDe; CPlain "m"; CHexCh HDa]

let columns_key : list ch =
  [CHexCh HDc; CPlain "o"; CPlain "l"; CLu; CPlain "m"; CPlain "n"; CPlain "s"]

let ref_key : list ch = [CPlain "r"; CHexCh HDe; CHexCh HDf]

let name_key : list ch = [CPlain "n"; CHexCh HDa; CPlain "m"; CHexCh HDe]

let type_key : list ch = [CPlain "t"; CPlain "y"; CPlain "p"; CHexCh HDe]

let values_key : list ch =
  [CPlain "v"; CHexCh HDa; CPlain "l"; CLu; CHexCh HDe; CPlain "s"]

let validity_key : list ch =
  [CPlain "v"; CHexCh HDa; CPlain "l"; CPlain "i"; CHexCh HDd; CPlain "i"; CPlain "t"; CPlain "y"]

(* `timestamp`, the seconds tag and the stem of the three sub-second tags (`timestamp_ms`,
   `timestamp_us`, `timestamp_ns`; Phase 422). `u` is `CLu` in this alphabet. *)
let timestamp_tag : list ch =
  [CPlain "t"; CPlain "i"; CPlain "m"; CHexCh HDe; CPlain "s"; CPlain "t"; CHexCh HDa;
   CPlain "m"; CPlain "p"]

(* F#: `ColumnType.tag`. *)
let tag (t: column_type) : Tot (list ch) =
  match t with
  | IntType -> [CPlain "i"; CPlain "n"; CPlain "t"]
  | FloatType -> [CHexCh HDf; CPlain "l"; CPlain "o"; CHexCh HDa; CPlain "t"]
  | BoolType -> [CHexCh HDb; CPlain "o"; CPlain "o"; CPlain "l"]
  | StringType -> [CPlain "s"; CPlain "t"; CPlain "r"; CPlain "i"; CPlain "n"; CPlain "g"]
  | DateType -> [CHexCh HDd; CHexCh HDa; CPlain "t"; CHexCh HDe]
  | TimestampType Seconds -> timestamp_tag
  | TimestampType Milliseconds -> app timestamp_tag [CPlain "_"; CPlain "m"; CPlain "s"]
  | TimestampType Microseconds -> app timestamp_tag [CPlain "_"; CLu; CPlain "s"]
  | TimestampType Nanoseconds -> app timestamp_tag [CPlain "_"; CPlain "n"; CPlain "s"]
  | DecimalType ->
      [CHexCh HDd; CHexCh HDe; CHexCh HDc; CPlain "i"; CPlain "m"; CHexCh HDa; CPlain "l"]
  | Int64Type -> [CPlain "i"; CPlain "n"; CPlain "t"; CHexCh HD6; CHexCh HD4]

(* F#: `ColumnType.all`, in its order — which is `ofTag`'s search order. The three sub-second
   timestamp types are APPENDED after `DecimalType` (Phase 422), so the enumeration keeps its
   earlier prefix in its earlier order, and `Int64Type` after them (Phase 893). *)
let all_types : list column_type =
  [IntType; FloatType; BoolType; StringType; DateType; TimestampType Seconds; DecimalType;
   TimestampType Milliseconds; TimestampType Microseconds; TimestampType Nanoseconds; Int64Type]

(* F#: `List.tryFind (fun t -> tag t = s)`. *)
let rec find_tag (s: list ch) (ts: list column_type) : Tot (option column_type) (decreases ts) =
  match ts with
  | [] -> None
  | t :: rest -> if tag t = s then Some t else find_tag s rest

(* F#: `ColumnType.ofTag`. *)
let of_tag (s: list ch) : Tot (option column_type) = find_tag s all_types

(* F#: `ColumnType.widens`, clause for clause: `Int -> Float`, `Int -> Decimal`, `Int -> Int64`
   and `Int64 -> Decimal` (Phase 893; `Int64 -> Float` is not a widening), a coarser timestamp unit
   into a finer one (`TimeUnit.widens`, Phase 422), else the identity (production compares `tag`s,
   which is the identity). *)
let widens (from target: column_type) : Tot bool =
  match from, target with
  | TimestampType a, TimestampType b -> unit_widens a b
  | _ ->
      from = target
      || (from = IntType && target = FloatType)
      || (from = IntType && target = DecimalType)
      || (from = IntType && target = Int64Type)
      || (from = Int64Type && target = DecimalType)

(* F#: `Cell.typeOf`. *)
let type_of (#num #flt: eqtype) (c: cell num flt) : Tot (option column_type) =
  match c with
  | Int _ -> Some IntType
  | Float _ -> Some FloatType
  | Bool _ -> Some BoolType
  | Str _ -> Some StringType
  | Date _ -> Some DateType
  (* The COARSEST unit holding the instant exactly (Phase 422): seconds with no fraction, and so
     on; so a timestamp widens into every finer column and a seconds column refuses a fraction. *)
  | Timestamp s -> Some (TimestampType (unit_of s))
  | Decimal _ -> Some DecimalType
  | Int64 _ -> Some Int64Type
  | Null -> None

(* ======================================================================================
   2. DECIMAL TEXT (F#: `DecimalText.parts` / `render` / `tryCanonical` / `isCanonical` /
      `zero`).

      The grammar read is `-?[0-9]+(\.[0-9]+)?`; the form written has no leading zero, no
      trailing fraction zero, no point where the fraction is zero and no sign on zero. It is
      trimming over characters, so it is modelled rather than taken as a parameter.
   ====================================================================================== *)

let zero_ch : ch = CHexCh HD0

(* F#: `c >= '0' && c <= '9'`. *)
let is_digit (c: ch) : Tot bool =
  match c with
  | CHexCh d -> is_dec d
  | _ -> false

let rec all_digits (s: list ch) : Tot bool =
  match s with
  | [] -> true
  | c :: t -> is_digit c && all_digits t

(* F#: `isDigits` — non-empty and every character a digit. *)
let is_digits (s: list ch) : Tot bool = Cons? s && all_digits s

(* F#: `body.IndexOf '.'` with the two `Substring`s either side of it — `None` for `dot < 0`, and
   otherwise the text before the FIRST point and the text after it. *)
let rec split_dot (s: list ch) : Tot (option (list ch & list ch)) (decreases s) =
  match s with
  | [] -> None
  | c :: t ->
      if c = CDot then Some ([], t)
      else (match split_dot t with
            | None -> None
            | Some (before, after) -> Some (c :: before, after))

(* F#: `ip.TrimStart '0'`. *)
let rec trim_start (s: list ch) : Tot (list ch) (decreases s) =
  match s with
  | [] -> []
  | c :: t -> if c = zero_ch then trim_start t else s

(* F#: `fp.TrimEnd '0'`. *)
let rec trim_end (s: list ch) : Tot (list ch) (decreases s) =
  match s with
  | [] -> []
  | c :: t ->
      let r = trim_end t in
      if c = zero_ch && Nil? r then [] else c :: r

(* F#: the `(negative, ip, fp)` triple `parts` returns. A record rather than a tuple so the
   extraction names its fields. *)
type dparts = {
  negative: bool;
  ip: list ch;
  fp: list ch;
}

(* F#: `DecimalText.parts`, clause for clause. `isNull (box s) || s.Length = 0` is the empty list
   here — a character list has no null. *)
let parts (s: list ch) : Tot (option dparts) =
  match s with
  | [] -> None
  | c0 :: rest ->
      let neg = (c0 = CMinus) in
      let body = if neg then rest else s in
      (match split_dot body with
       | None ->
           if not (is_digits body) then None
           else
             let ip' = trim_start body in
             Some ({ negative = neg && Cons? ip'; ip = ip'; fp = [] })
       | Some (ip0, fp0) ->
           if not (is_digits ip0 && is_digits fp0) then None
           else
             let ip' = trim_start ip0 in
             let fp' = trim_end fp0 in
             let is_zero = Nil? ip' && Nil? fp' in
             Some ({ negative = neg && not is_zero; ip = ip'; fp = fp' }))

(* F#: `DecimalText.render`. *)
let render_parts (p: dparts) : Tot (list ch) =
  app (if p.negative then [CMinus] else [])
      (app (if Nil? p.ip then [zero_ch] else p.ip)
           (if Nil? p.fp then [] else CDot :: p.fp))

(* F#: `DecimalText.maxDigits` (Phase 827, DECISIONS.md D328). *)
let max_digits : nat = 4096

(* F#: `DecimalText.withinLimit`, over the parts the text is written from: the digits written, the lone `0`
   of an empty integer part one of them. *)
let within (p: dparts) : Tot bool =
  (if Nil? p.ip then 1 else len p.ip) + len p.fp <= max_digits

(* F#: `DecimalText.tryCanonical`. *)
let try_canonical (s: list ch) : Tot (option (list ch)) =
  match parts s with
  | None -> None
  | Some p -> if within p then Some (render_parts p) else None

(* F#: `DecimalText.isCanonical`. *)
let is_canonical (s: list ch) : Tot bool = try_canonical s = Some s

(* F#: `DecimalText.zero`. *)
let dec_zero : list ch = [zero_ch]

(* ---- the canonical form is a FIXED POINT of the canonicaliser ----

   `Cell`'s doc comment says a decimal is "carried as its CANONICAL text" and that "the codec does
   the same on decode". For that to mean anything, what `tryCanonical` WRITES must be text
   `isCanonical` ACCEPTS — otherwise the decoder would build a cell the `validate` it ends in
   refuses. It is a fact about trimming, and it is proved here rather than sampled. *)

[@@ noextract_to "FSharp"]
let rec trim_start_digits (s: list ch)
  : Lemma (requires all_digits s)
          (ensures all_digits (trim_start s) /\
                   (match trim_start s with
                    | [] -> True
                    | c :: _ -> c =!= zero_ch))
          (decreases s) =
  match s with
  | [] -> ()
  | c :: t -> if c = zero_ch then trim_start_digits t else ()

[@@ noextract_to "FSharp"]
let rec trim_end_digits (s: list ch)
  : Lemma (requires all_digits s)
          (ensures all_digits (trim_end s) /\ trim_end (trim_end s) == trim_end s)
          (decreases s) =
  match s with
  | [] -> ()
  | _ :: t -> trim_end_digits t

(* A run of digits carries no point, so the FIRST point of `digits ++ "." ++ fp` is that one. *)
[@@ noextract_to "FSharp"]
let rec split_dot_digits (d: list ch)
  : Lemma (requires all_digits d) (ensures None? (split_dot d)) (decreases d) =
  match d with
  | [] -> ()
  | _ :: t -> split_dot_digits t

[@@ noextract_to "FSharp"]
let rec split_dot_digits_dot (d fp: list ch)
  : Lemma (requires all_digits d) (ensures split_dot (app d (CDot :: fp)) == Some (d, fp))
          (decreases d) =
  match d with
  | [] -> ()
  | _ :: t -> split_dot_digits_dot t fp

(* PROOF-ONLY — what `parts` guarantees of the triple it returns: both digit strings are digits,
   the integer part has no leading zero, the fraction no trailing one, and zero carries no sign. *)
[@@ noextract_to "FSharp"]
let well_parted (p: dparts) : Tot bool =
  all_digits p.ip
  && (match p.ip with
      | [] -> true
      | c :: _ -> c <> zero_ch)
  && all_digits p.fp
  && trim_end p.fp = p.fp
  && (not p.negative || Cons? p.ip || Cons? p.fp)

[@@ noextract_to "FSharp"]
let parts_well_parted (s: list ch)
  : Lemma (requires Some? (parts s)) (ensures well_parted (Some?.v (parts s))) =
  match s with
  | [] -> ()
  | c0 :: rest ->
      let body = if c0 = CMinus then rest else s in
      (match split_dot body with
       | None -> trim_start_digits body
       | Some (ip0, fp0) -> trim_start_digits ip0; trim_end_digits fp0)

[@@ noextract_to "FSharp"]
let parts_of_render (p: dparts)
  : Lemma (requires well_parted p) (ensures parts (render_parts p) == Some p) =
  let ipz = if Nil? p.ip then [zero_ch] else p.ip in
  if Nil? p.fp then (app_nil ipz; split_dot_digits ipz)
  else split_dot_digits_dot ipz p.fp

(* THE FIXED POINT: whatever `tryCanonical` answers is itself canonical. *)
let try_canonical_is_idempotent (s: list ch)
  : Lemma (requires Some? (try_canonical s))
          (ensures is_canonical (Some?.v (try_canonical s))) =
  parts_well_parted s;
  parts_of_render (Some?.v (parts s))

(* F#: `DecimalText.zero` is canonical — so the absent slot of a decimal column is text the column
   would accept, which the date and timestamp columns' `""` is not. Nothing reads a masked slot
   (section 8), so neither matters to a decode; it is recorded because the two placeholders are
   not alike and a reader might assume they are. *)
let dec_zero_is_canonical () : Lemma (ensures is_canonical dec_zero) =
  assert_norm (is_canonical dec_zero)

(* ---- 2b. THE 64-BIT INTEGER'S TEXT (F#: `Int64Text.isCanonical`; Phase 893) ----

   The shape is an optional `-`, then `0` or digits with no leading zero, and never `-0`; the range is the magnitude against the digits
   of 9223372036854775807 (a non-negative text) or 9223372036854775808 (a negative one). The
   magnitude is compared by length and then digit by digit, as production compares it — no number
   is formed, here or there. *)

(* The ten decimal digits, in order. *)
let dec_order : list ch =
  [CHexCh HD0; CHexCh HD1; CHexCh HD2; CHexCh HD3; CHexCh HD4;
   CHexCh HD5; CHexCh HD6; CHexCh HD7; CHexCh HD8; CHexCh HD9]

(* Does `a` come strictly before `b` in `order`? *)
let rec comes_before (a b: ch) (order: list ch) : Tot bool (decreases order) =
  match order with
  | [] -> false
  | c :: t -> if c = b then false else if c = a then true else comes_before a b t

(* F#: `String.CompareOrdinal` of two digit strings of one length, `<= 0`. *)
let rec digits_le (a b: list ch) : Tot bool (decreases a) =
  match a, b with
  | [], [] -> true
  | x :: xt, y :: yt -> if x = y then digits_le xt yt else comes_before x y dec_order
  | _ -> false

(* Is `a` strictly shorter than `b`? *)
let rec shorter (#t: Type) (a b: list t) : Tot bool (decreases a) =
  match a, b with
  | [], _ :: _ -> true
  | _ :: at, _ :: bt -> shorter at bt
  | _ -> false

(* The magnitude of a digit run with no leading zero is at most `bound`'s: shorter, or as long
   (neither shorter) and not after it digit by digit. *)
let magnitude_le (a bound: list ch) : Tot bool =
  shorter a bound || (not (shorter bound a) && digits_le a bound)

(* 9223372036854775807, the largest int64's digits. *)
let int64_max_digits : list ch =
  [CHexCh HD9; CHexCh HD2; CHexCh HD2; CHexCh HD3; CHexCh HD3; CHexCh HD7; CHexCh HD2;
   CHexCh HD0; CHexCh HD3; CHexCh HD6; CHexCh HD8; CHexCh HD5; CHexCh HD4; CHexCh HD7;
   CHexCh HD7; CHexCh HD5; CHexCh HD8; CHexCh HD0; CHexCh HD7]

(* 9223372036854775808, the smallest int64's magnitude. *)
let int64_min_digits : list ch =
  [CHexCh HD9; CHexCh HD2; CHexCh HD2; CHexCh HD3; CHexCh HD3; CHexCh HD7; CHexCh HD2;
   CHexCh HD0; CHexCh HD3; CHexCh HD6; CHexCh HD8; CHexCh HD5; CHexCh HD4; CHexCh HD7;
   CHexCh HD7; CHexCh HD5; CHexCh HD8; CHexCh HD0; CHexCh HD8]

(* A digit run with no leading zero, `0` itself admitted. *)
let no_leading_zero (s: list ch) : Tot bool =
  match s with
  | c :: _ :: _ -> c <> zero_ch
  | _ -> true

(* F#: `Int64Text.isCanonical`. *)
let is_int64_text (s: list ch) : Tot bool =
  match s with
  | [] -> false
  | c0 :: rest ->
      if c0 = CMinus then
        is_digits rest
        && (match rest with
            | c :: _ -> c <> zero_ch
            | [] -> false)
        && magnitude_le rest int64_min_digits
      else is_digits s && no_leading_zero s && magnitude_le s int64_max_digits

(* A run whose magnitude is at most `bound`'s is no longer than it, so an int64's nineteen digits are far
   inside `max_digits`. *)
let rec shorter_len (#t: Type) (a b: list t)
  : Lemma (ensures shorter a b == (len a < len b)) (decreases a) =
  match a, b with
  | _ :: at, _ :: bt -> shorter_len at bt
  | _ -> ()

let magnitude_len (a bound: list ch)
  : Lemma (requires magnitude_le a bound) (ensures len a <= len bound) =
  shorter_len a bound; shorter_len bound a

(* `trim_start` leaves a digit run that does not start with a zero as it is. *)
[@@ noextract_to "FSharp"]
let trim_start_keeps (s: list ch)
  : Lemma (requires (match s with
                     | c :: _ -> c <> zero_ch
                     | [] -> True))
          (ensures trim_start s == s) =
  match s with
  | [] -> ()
  | _ :: _ -> ()

(* CANONICAL INT64 TEXT IS CANONICAL DECIMAL TEXT — so an `int64` widened into a decimal column is
   a decimal `validate` accepts, and decodes as the text it was written as. *)
let int64_text_is_canonical (s: list ch)
  : Lemma (requires is_int64_text s) (ensures is_canonical s) =
  match s with
  | c0 :: rest ->
      if c0 = CMinus then begin
        split_dot_digits rest;
        trim_start_keeps rest;
        app_nil rest;
        magnitude_len rest int64_min_digits;
        assert_norm (len int64_min_digits = 19)
      end
      else begin
        split_dot_digits s;
        magnitude_len s int64_max_digits;
        assert_norm (len int64_max_digits = 19);
        (match s with
         | [_] -> app_nil s
         | _ -> trim_start_keeps s; app_nil s)
      end

(* ======================================================================================
   3. VALIDATE (F#: `Table.firstDuplicate`, `Table.firstUncarriableCell`, `Table.validate`).

      Every `List.map` / `filter` / `tryPick` / `tryFind` production composes is written out as
      the first-order recursion it is, so the prover sees a definition rather than a closure.
   ====================================================================================== *)

(* F#: `t.Schema |> List.map fst`. *)
let rec schema_names (s: list (list ch & column_type)) : Tot (list (list ch)) (decreases s) =
  match s with
  | [] -> []
  | (n, _) :: t -> n :: schema_names t

(* F#: `t.Columns |> List.map (fun c -> c.Name)`. *)
let rec column_names (#num #flt: eqtype) (cs: list (column num flt))
  : Tot (list (list ch)) (decreases cs) =
  match cs with
  | [] -> []
  | c :: t -> c.name :: column_names t

(* F#: `Table.firstDuplicate`'s inner `go`, with the `Set` a list (the header's sets-are-lists). *)
let rec first_dup_go (seen names: list (list ch)) : Tot (option (list ch)) (decreases names) =
  match names with
  | [] -> None
  | n :: rest -> if mem n seen then Some n else first_dup_go (n :: seen) rest

(* F#: `Table.firstDuplicate`. *)
let first_duplicate (names: list (list ch)) : Tot (option (list ch)) = first_dup_go [] names

(* F#: `names |> List.filter (fun n -> not (List.contains n against))` — `missing` and `extra`. *)
let rec not_in (names against: list (list ch)) : Tot (list (list ch)) (decreases names) =
  match names with
  | [] -> []
  | n :: rest -> if mem n against then not_in rest against else n :: not_in rest against

(* F#: `t.Columns |> List.tryFind (fun c -> c.Name = name)` — `Table.tryColumn`, and the lookup
   `validate` and `encodeJson` both write inline. The FIRST column of that name. *)
let rec find_column (#num #flt: eqtype) (n: list ch) (cs: list (column num flt))
  : Tot (option (column num flt)) (decreases cs) =
  match cs with
  | [] -> None
  | c :: t -> if c.name = n then Some c else find_column n t

(* F#: `validate`'s `typeFault` — schema order drives the check, and a schema name with no column
   is passed over (it was refused earlier, as `missing`). *)
let rec type_fault (#num #flt: eqtype) (s: list (list ch & column_type))
                   (cs: list (column num flt))
  : Tot (option column_error) (decreases s) =
  match s with
  | [] -> None
  | (n, ty) :: rest ->
      (match find_column n cs with
       | Some c -> if c.ctype <> ty then Some (TypeMismatch n ty) else type_fault rest cs
       | None -> type_fault rest cs)

(* F#: `List.length a = List.length b`, written structurally because the extraction carries no
   integers (README, finding 2). Production compares two counts; this compares the two lists the
   counts are of, and is true exactly when the counts are equal. *)
let rec same_len (#a #b: Type) (xs: list a) (ys: list b) : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> true
  | _ :: xt, _ :: yt -> same_len xt yt
  | _ -> false

(* F#: `rest |> List.tryFind (fun c -> Column.length c <> len0) |> Option.map RaggedColumns`. *)
let rec first_ragged (#num #flt: eqtype) (cells0: list (cell num flt))
                     (rest: list (column num flt))
  : Tot (option column_error) (decreases rest) =
  match rest with
  | [] -> None
  | c :: t -> if same_len cells0 c.cells then first_ragged cells0 t else Some (RaggedColumns c.name)

(* F#: `validate`'s `ragged` — every column against the FIRST. *)
let ragged (#num #flt: eqtype) (cs: list (column num flt)) : Tot (option column_error) =
  match cs with
  | [] -> None
  | first :: rest -> first_ragged first.cells rest

(* F#: the body of `firstUncarriableCell`'s `tryPick`, for one cell, in its order: `Null` passes;
   a type that does not widen into the column's is a `TypeMismatch`; then a `Float` must be
   finite and a `Decimal` / `Date` / `Timestamp` must carry its canonical text. *)
let cell_fault (#num #flt: eqtype) (h: host num flt) (cname: list ch) (ty: column_type)
               (c: cell num flt)
  : Tot (option column_error) =
  match c with
  | Null -> None
  | _ ->
      let outside =
        (match type_of c with
         | Some t -> not (widens t ty)
         | None -> false) in
      if outside then Some (TypeMismatch cname ty)
      else
        (match c with
         | Float f -> if h.finite f then None else Some (NonFiniteFloat cname)
         | Decimal s -> if is_canonical s then None else Some MalformedShape
         | Int64 s -> if is_int64_text s then None else Some MalformedShape
         | Date s -> if is_canonical_date s then None else Some MalformedShape
         | Timestamp s -> if is_canonical_timestamp s then None else Some MalformedShape
         | _ -> None)

(* F#: `firstUncarriableCell` — the first fault in row order. Taken over the column's three fields
   rather than the record, so that the lemmas below can speak of a cell list on its own. *)
let rec first_uncarriable (#num #flt: eqtype) (h: host num flt) (cname: list ch)
                          (ty: column_type) (cs: list (cell num flt))
  : Tot (option column_error) (decreases cs) =
  match cs with
  | [] -> None
  | c :: t ->
      (match cell_fault h cname ty c with
       | Some e -> Some e
       | None -> first_uncarriable h cname ty t)

(* F#: `validate`'s `cellFault` — schema order, then row order. *)
let rec cells_fault (#num #flt: eqtype) (h: host num flt) (s: list (list ch & column_type))
                    (cs: list (column num flt))
  : Tot (option column_error) (decreases s) =
  match s with
  | [] -> None
  | (n, _) :: rest ->
      (match find_column n cs with
       | Some c ->
           (match first_uncarriable h c.name c.ctype c.cells with
            | Some e -> Some e
            | None -> cells_fault h rest cs)
       | None -> cells_fault h rest cs)

(* F#: `Table.validate`, clause for clause and in its order (a)-(e). *)
let validate (#num #flt: eqtype) (h: host num flt) (t: table num flt) : Tot (res unit) =
  let sn = schema_names t.schema in
  let cn = column_names t.columns in
  match first_duplicate sn with
  | Some n -> Bad (Malformed (DuplicateSchemaName n))
  | None ->
      (match first_duplicate cn with
       | Some n -> Bad (Malformed (DuplicateColumnName n))
       | None ->
           if Cons? (not_in sn cn) then Bad (Malformed SchemaNameWithoutColumn)
           else if Cons? (not_in cn sn) then Bad (Malformed ColumnOutsideSchema)
           else
             (match type_fault t.schema t.columns with
              | Some e -> Bad e
              | None ->
                  (match ragged t.columns with
                   | Some e -> Bad e
                   | None ->
                       (match cells_fault h t.schema t.columns with
                        | Some e -> Bad e
                        | None -> Good ()))))

(* ======================================================================================
   4. ENCODE (F#: `ColumnCodec.absentSlot`, `cellJson`, `columnJson`, `schemaJson`,
      `encodeJson`, `tryEncode`).
   ====================================================================================== *)

(* F#: `absentSlot` — the value a `Null` cell's slot carries. A placeholder of the column's JSON
   kind and never a cell: the validity mask says the cell is absent. *)
let absent_slot (#num #flt: eqtype) (h: host num flt) (ty: column_type) : Tot (jval num flt) =
  match ty with
  | IntType -> JInt h.zero_int
  | FloatType -> JFloat h.zero_float
  | BoolType -> JBool false
  | StringType -> JStr []
  | DateType -> JStr []
  | TimestampType _ -> JStr []
  | DecimalType -> JStr dec_zero
  | Int64Type -> JStr [zero_ch]

(* F#: `cellJson`. An `Int` in a float or decimal column is written as THAT type — the two
   widenings — and every other cell is written as-is, whether or not `validate` would take it. *)
let cell_json (#num #flt: eqtype) (h: host num flt) (ty: column_type) (c: cell num flt)
  : Tot (jval num flt) =
  match c with
  | Null -> absent_slot h ty
  | Int i ->
      (match ty with
       | FloatType -> JFloat (h.to_float i)
       | DecimalType -> JStr (h.int_text i)
       | Int64Type -> JStr (h.int_text i)
       | _ -> JInt i)
  | Float f -> JFloat f
  | Bool b -> JBool b
  | Str s -> JStr s
  | Date s -> JStr s
  | Timestamp s -> JStr s
  | Decimal s -> JStr s
  | Int64 s -> JStr s

(* F#: `c.Cells |> List.map (cellJson c.Type)`. *)
let rec values_json (#num #flt: eqtype) (h: host num flt) (ty: column_type)
                    (cs: list (cell num flt))
  : Tot (list (jval num flt)) (decreases cs) =
  match cs with
  | [] -> []
  | c :: t -> cell_json h ty c :: values_json h ty t

(* F#: `c.Cells |> List.map (fun cell -> JBool (not (Cell.isNull cell)))`. *)
let rec validity_json (#num #flt: eqtype) (cs: list (cell num flt))
  : Tot (list (jval num flt)) (decreases cs) =
  match cs with
  | [] -> []
  | c :: t -> JBool (not (Null? c)) :: validity_json t

(* F#: `columnJson`. *)
let column_json (#num #flt: eqtype) (h: host num flt) (c: column num flt) : Tot (jval num flt) =
  JObj [ (values_key, JArr (values_json h c.ctype c.cells));
         (validity_key, JArr (validity_json c.cells)) ]

(* F#: the `List.map` inside `schemaJson`. *)
let rec schema_json_items (#num #flt: eqtype) (s: list (list ch & column_type))
  : Tot (list (jval num flt)) (decreases s) =
  match s with
  | [] -> []
  | (n, ty) :: t -> JObj [ (name_key, JStr n); (type_key, JStr (tag ty)) ] :: schema_json_items t

(* F#: `List.tryFind (fun c -> c.Name = name) |> Option.defaultValue (Column.create name
   StringType [])` — the column `encodeJson` writes for a schema name, with the empty placeholder
   it papers a missing one over with. `validate` refuses the table that reaches the placeholder;
   it is modelled because `encode` does not. *)
let column_or_placeholder (#num #flt: eqtype) (n: list ch) (cs: list (column num flt))
  : Tot (column num flt) =
  match find_column n cs with
  | Some c -> c
  | None -> { name = n; ctype = StringType; cells = [] }

(* F#: the `t.Schema |> List.map (fun (name, _) -> …)` of `encodeJson` — one member per SCHEMA
   entry, keyed by the schema's name, in schema order. *)
let rec columns_json (#num #flt: eqtype) (h: host num flt) (s: list (list ch & column_type))
                     (cs: list (column num flt))
  : Tot (list (list ch & jval num flt)) (decreases s) =
  match s with
  | [] -> []
  | (n, _) :: t -> (n, column_json h (column_or_placeholder n cs)) :: columns_json h t cs

(* F#: `ColumnCodec.encodeJson`. *)
let encode_json (#num #flt: eqtype) (h: host num flt) (src: data_source num flt)
  : Tot (jval num flt) =
  match src with
  | Embedded t ->
      JObj [ (schema_key, JArr (schema_json_items t.schema));
             (columns_key, JObj (columns_json h t.schema t.columns)) ]
  | Ref r -> JObj [ (schema_key, JArr []); (ref_key, JStr r) ]

(* F#: `ColumnCodec.tryEncode`, at the `JVal` — `validate`, then `encodeJson`; a `ref` source
   carries no table and always encodes. *)
let try_encode_json (#num #flt: eqtype) (h: host num flt) (src: data_source num flt)
  : Tot (res (jval num flt)) =
  match src with
  | Ref _ -> Good (encode_json h src)
  | Embedded t ->
      (match validate h t with
       | Bad e -> Bad e
       | Good _ -> Good (encode_json h src))

(* ======================================================================================
   5. DECODE (F#: `Decoder.tryMember` and the codec's `getField` / `asArr` / `asStr`,
      `decodeCell`, `decodeSchemaEntry`, `decodeSchema`, `columnParts`, `decodeColumn`,
      `uniqueColumnKeys`, `decodeJson`).
   ====================================================================================== *)

(* F#: `fields |> List.tryFind (fun (k, _) -> k = name) |> Option.map snd` — the FIRST member of
   that name. *)
let rec find_kv (#num #flt: eqtype) (n: list ch) (fs: list (list ch & jval num flt))
  : Tot (option (jval num flt)) (decreases fs) =
  match fs with
  | [] -> None
  | (k, v) :: t -> if k = n then Some v else find_kv n t

(* F#: `Decoder.tryMember` — `None` where `el` has no such member OR is not an object. *)
let try_prop (#num #flt: eqtype) (n: list ch) (el: jval num flt) : Tot (option (jval num flt)) =
  match el with
  | JObj fs -> find_kv n fs
  | _ -> None

(* F#: `getField` = `Decoder.field name Decoder.json` through `ofDecodeError ""`. A missing
   member is `MissingField`; a non-object is `MalformedShape`. *)
let get_field (#num #flt: eqtype) (n: list ch) (el: jval num flt) : Tot (res (jval num flt)) =
  match el with
  | JObj fs ->
      (match find_kv n fs with
       | Some v -> Good v
       | None -> Bad (MissingField n))
  | _ -> Bad MalformedShape

(* F#: `asArr` = `Decoder.items`, its refusal through `ofDecodeError`. *)
let as_arr (#num #flt: eqtype) (el: jval num flt) : Tot (res (list (jval num flt))) =
  match el with
  | JArr xs -> Good xs
  | _ -> Bad MalformedShape

(* F#: `asStr` = `Decoder.str`, its refusal through `ofDecodeError`. *)
let as_str (#num #flt: eqtype) (el: jval num flt) : Tot (res (list ch)) =
  match el with
  | JStr s -> Good s
  | _ -> Bad MalformedShape

(* F#: `decodeCell`, arm for arm. Three arms are LENIENT INGEST and answer `OutOfModel` — an
   epoch number in a timestamp column (as a `JInt`, or as a `JFloat` whichever way the guard
   falls) and a JSON float in a decimal column (likewise). Every other arm is production's:
   an int column reads a `JInt`; a float column reads a `JFloat`, or a `JInt` widened; a date, a
   timestamp and a decimal read their text and check it; anything else is a `TypeMismatch`. *)
let decode_cell (#num #flt: eqtype) (h: host num flt) (cname: list ch) (ty: column_type)
                (v: jval num flt)
  : Tot (res (cell num flt)) =
  match ty with
  | IntType ->
      (match v with
       | JInt i -> Good (Int i)
       | _ -> Bad (TypeMismatch cname ty))
  | FloatType ->
      (match v with
       | JFloat f -> Good (Float f)
       | JInt i -> Good (Float (h.to_float i))
       | _ -> Bad (TypeMismatch cname ty))
  | BoolType ->
      (match v with
       | JBool b -> Good (Bool b)
       | _ -> Bad (TypeMismatch cname ty))
  | StringType ->
      (match v with
       | JStr s -> Good (Str s)
       | _ -> Bad (TypeMismatch cname ty))
  | DateType ->
      (match v with
       | JStr s -> if is_canonical_date s then Good (Date s) else Bad MalformedShape
       | _ -> Bad (TypeMismatch cname ty))
  (* F#: `readTimestamp` — the text read IN THE COLUMN'S UNIT (`tryInstant unit s`): a text that is
     not canonical, and a canonical one whose fraction is finer than the unit holds, are both the
     `MalformedShape` production spells (the second naming the finer tag; Phase 422, D143.4). *)
  | TimestampType u ->
      (match v with
       | JStr s -> if Some? (try_instant u s) then Good (Timestamp s) else Bad MalformedShape
       | JInt _ -> Bad OutOfModel
       | JFloat _ -> Bad OutOfModel
       | _ -> Bad (TypeMismatch cname ty))
  | DecimalType ->
      (match v with
       | JInt i -> Good (Decimal (h.int_text i))
       | JFloat _ -> Bad OutOfModel
       | JStr s ->
           (match try_canonical s with
            | Some canonical -> Good (Decimal canonical)
            | None -> Bad MalformedShape)
       | _ -> Bad (TypeMismatch cname ty))
  (* F#: the int64 row (Phase 893) — the canonical text of an int64, and nothing else: a text out
     of shape or out of range is a `MalformedShape`, a JSON number a `TypeMismatch`. *)
  | Int64Type ->
      (match v with
       | JStr s -> if is_int64_text s then Good (Int64 s) else Bad MalformedShape
       | _ -> Bad (TypeMismatch cname ty))

(* F#: `decodeSchemaEntry`. *)
let decode_schema_entry (#num #flt: eqtype) (el: jval num flt)
  : Tot (res (list ch & column_type)) =
  match get_field name_key el with
  | Bad e -> Bad e
  | Good name_el ->
      (match as_str name_el with
       | Bad e -> Bad e
       | Good n ->
           (match get_field type_key el with
            | Bad e -> Bad e
            | Good type_el ->
                (match as_str type_el with
                 | Bad e -> Bad e
                 | Good tg ->
                     (match of_tag tg with
                      | Some ty -> Good (n, ty)
                      | None -> Bad (UnknownType tg)))))

(* F#: `decodeSchema`'s `go` — see the header on the accumulate-and-reverse loops. *)
let rec decode_schema_items (#num #flt: eqtype) (xs: list (jval num flt))
  : Tot (res (list (list ch & column_type))) (decreases xs) =
  match xs with
  | [] -> Good []
  | x :: rest ->
      (match decode_schema_entry x with
       | Bad e -> Bad e
       | Good entry ->
           (match decode_schema_items rest with
            | Bad e -> Bad e
            | Good entries -> Good (entry :: entries)))

(* F#: `decodeSchema`. *)
let decode_schema (#num #flt: eqtype) (el: jval num flt)
  : Tot (res (list (list ch & column_type))) =
  match as_arr el with
  | Bad e -> Bad e
  | Good xs -> decode_schema_items xs

(* F#: `columnParts`. The bare-array column and the wrapped column with no `validity` are the
   two lenient shorthands, and answer `OutOfModel`; the wrapped `{values, validity}` form — the
   only one the encoder writes — is production's. *)
let column_parts (#num #flt: eqtype) (col_el: jval num flt)
  : Tot (res (list (jval num flt) & list (jval num flt))) =
  match col_el with
  | JArr _ -> Bad OutOfModel
  | _ ->
      (match get_field values_key col_el with
       | Bad e -> Bad e
       | Good values_el ->
           (match as_arr values_el with
            | Bad e -> Bad e
            | Good values ->
                (match try_prop validity_key col_el with
                 | None -> Bad OutOfModel
                 | Some validity_el ->
                     (match as_arr validity_el with
                      | Bad e -> Bad e
                      | Good validity -> Good (values, validity)))))

(* F#: `decodeColumn`'s `go`, over the two co-indexed arrays. A slot whose mask is `false` is
   `Null` and ITS VALUE IS NOT READ — that is the first arm, and it is why the absent slot can be
   a placeholder. A mask that is not a bool is a `MalformedShape`; the last arm is the uneven
   exhaustion production also carries and its length check makes unreachable. *)
let rec decode_cells (#num #flt: eqtype) (h: host num flt) (cname: list ch) (ty: column_type)
                     (values validity: list (jval num flt))
  : Tot (res (list (cell num flt))) (decreases values) =
  match values, validity with
  | [], [] -> Good []
  | v :: vs, p :: ps ->
      (match p with
       | JBool present ->
           if not present then
             (match decode_cells h cname ty vs ps with
              | Bad e -> Bad e
              | Good cs -> Good (Null :: cs))
           else
             (match decode_cell h cname ty v with
              | Bad e -> Bad e
              | Good c ->
                  (match decode_cells h cname ty vs ps with
                   | Bad e -> Bad e
                   | Good cs -> Good (c :: cs)))
       | _ -> Bad MalformedShape)
  | _ -> Bad MalformedShape

(* F#: `decodeColumn`. The column is built with the SCHEMA's name and the SCHEMA's type. *)
let decode_column (#num #flt: eqtype) (h: host num flt) (columns_obj: jval num flt)
                  (n: list ch) (ty: column_type)
  : Tot (res (column num flt)) =
  match try_prop n columns_obj with
  | None -> Bad (MissingColumn n)
  | Some col_el ->
      (match column_parts col_el with
       | Bad e -> Bad e
       | Good (values, validity) ->
           if not (same_len values validity) then Bad (LengthMismatch n)
           else
             (match decode_cells h n ty values validity with
              | Bad e -> Bad e
              | Good cs -> Good ({ name = n; ctype = ty; cells = cs })))

(* F#: `decodeJson`'s inner `go` over the schema — one column per schema entry, in schema order. *)
let rec decode_columns (#num #flt: eqtype) (h: host num flt) (columns_obj: jval num flt)
                       (s: list (list ch & column_type))
  : Tot (res (list (column num flt))) (decreases s) =
  match s with
  | [] -> Good []
  | (n, ty) :: rest ->
      (match decode_column h columns_obj n ty with
       | Bad e -> Bad e
       | Good c ->
           (match decode_columns h columns_obj rest with
            | Bad e -> Bad e
            | Good cs -> Good (c :: cs)))

(* F#: `uniqueColumnKeys`. A non-object passes here and is met (or not) by whoever reads it. *)
let unique_column_keys (#num #flt: eqtype) (columns_obj: jval num flt)
  : Tot (res (jval num flt)) =
  match columns_obj with
  | JObj fs ->
      (match first_duplicate (keys_of fs) with
       | Some k -> Bad (Malformed (DuplicateColumnKey k))
       | None -> Good columns_obj)
  | _ -> Good columns_obj

(* F#: `ColumnCodec.decodeJson`, in its order: the schema is read first (and must be well-formed
   even on a `ref`, which then keeps none); a `ref` member wins over `columns`; an embedded source
   reads `columns`, refuses a repeated key, decodes one column per schema entry, and ENDS in
   `validate`. The one arm not production's is the omitted schema on an embedded source, which is
   type inference and answers `OutOfModel`. *)
let decode_json (#num #flt: eqtype) (h: host num flt) (el: jval num flt)
  : Tot (res (data_source num flt)) =
  let schema_r : res (option (list (list ch & column_type))) =
    (match try_prop schema_key el with
     | Some schema_el ->
         (match decode_schema schema_el with
          | Bad e -> Bad e
          | Good s -> Good (Some s))
     | None -> Good None) in
  match schema_r with
  | Bad e -> Bad e
  | Good schema_opt ->
      (match try_prop ref_key el with
       | Some ref_el ->
           (match as_str ref_el with
            | Bad e -> Bad e
            | Good r -> Good (Ref r))
       | None ->
           (match get_field columns_key el with
            | Bad e -> Bad e
            | Good columns_el ->
                (match unique_column_keys columns_el with
                 | Bad e -> Bad e
                 | Good columns_obj ->
                     (match schema_opt with
                      | None -> Bad OutOfModel
                      | Some s ->
                          (match decode_columns h columns_obj s with
                           | Bad e -> Bad e
                           | Good cs ->
                               let t : table num flt = { schema = s; columns = cs } in
                               (match validate h t with
                                | Bad e -> Bad e
                                | Good _ -> Good (Embedded t)))))))

(* ======================================================================================
   6. THE NORMAL FORM — what a validated table comes back as.

      Two things move and nothing else does. COLUMN ORDER: decode rebuilds one column per schema
      entry, in schema order, named and typed by the schema. WIDENING: an `Int` in a float column
      comes back the `Float` of it, and an `Int` in a decimal column the `Decimal` of its digits.
      Extractable, because it is the right-hand side a differential compares production's
      `decode (encode t)` against.
   ====================================================================================== *)

(* What `decodeCell` makes of what `cellJson` wrote, for a cell `validate` accepted. *)
let norm_cell (#num #flt: eqtype) (h: host num flt) (ty: column_type) (c: cell num flt)
  : Tot (cell num flt) =
  match c with
  | Int i ->
      (match ty with
       | FloatType -> Float (h.to_float i)
       | DecimalType -> Decimal (h.int_text i)
       | Int64Type -> Int64 (h.int_text i)
       | _ -> c)
  (* An `int64` in a decimal column comes back the `Decimal` of its digits (Phase 893). *)
  | Int64 s ->
      (match ty with
       | DecimalType -> Decimal s
       | _ -> c)
  | _ -> c

let rec norm_cells (#num #flt: eqtype) (h: host num flt) (ty: column_type)
                   (cs: list (cell num flt))
  : Tot (list (cell num flt)) (decreases cs) =
  match cs with
  | [] -> []
  | c :: t -> norm_cell h ty c :: norm_cells h ty t

(* The column decode builds for the schema entry `(n, ty)`. *)
let normal_column (#num #flt: eqtype) (h: host num flt) (n: list ch) (ty: column_type)
                  (cs: list (column num flt))
  : Tot (column num flt) =
  { name = n; ctype = ty; cells = norm_cells h ty (column_or_placeholder n cs).cells }

let rec normal_columns (#num #flt: eqtype) (h: host num flt) (s: list (list ch & column_type))
                       (cs: list (column num flt))
  : Tot (list (column num flt)) (decreases s) =
  match s with
  | [] -> []
  | (n, ty) :: t -> normal_column h n ty cs :: normal_columns h t cs

let normal_table (#num #flt: eqtype) (h: host num flt) (t: table num flt) : Tot (table num flt) =
  { schema = t.schema; columns = normal_columns h t.schema t.columns }

(* A `ref` carries no table and is its own normal form. *)
let normal_source (#num #flt: eqtype) (h: host num flt) (src: data_source num flt)
  : Tot (data_source num flt) =
  match src with
  | Embedded t -> Embedded (normal_table h t)
  | Ref r -> Ref r

(* ---- THE TWO NAMED HYPOTHESES (the header's "the numbers are opaque") ---- *)

(* F#: `DecimalText.isCanonical (string i)` for every `int`. True of .NET's `Int32.ToString()` —
   an optional `-`, digits, no leading zero, no `-0` — and a fact about that layout, not about
   this codec. *)
let int_text_canonical (#num #flt: eqtype) (h: host num flt) : prop =
  forall (i: num). is_canonical (h.int_text i)

(* F#: `JVal.nonFiniteToken (float i) = None` for every `int`. True of every `Int32`. *)
let int_floats_finite (#num #flt: eqtype) (h: host num flt) : prop =
  forall (i: num). h.finite (h.to_float i)

(* F#: `Int64Text.isCanonical (string i)` for every `int` (Phase 893). True of `Int32.ToString()`,
   whose digits are canonical and whose magnitude is far inside the int64 range. *)
let int_text_int64 (#num #flt: eqtype) (h: host num flt) : prop =
  forall (i: num). is_int64_text (h.int_text i)

let host_ok (#num #flt: eqtype) (h: host num flt) : prop =
  int_text_canonical h /\ int_floats_finite h /\ int_text_int64 h

(* ======================================================================================
   7. THE TWO THEOREMS, and the list facts they stand on.
   ====================================================================================== *)

(* ---- 7a. what `validate` answering `Good` says, and what makes it answer so ---- *)

[@@ noextract_to "FSharp"]
let validate_good (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires validate h t == Good ())
          (ensures None? (first_duplicate (schema_names t.schema)) /\
                   None? (first_duplicate (column_names t.columns)) /\
                   Nil? (not_in (schema_names t.schema) (column_names t.columns)) /\
                   Nil? (not_in (column_names t.columns) (schema_names t.schema)) /\
                   None? (type_fault t.schema t.columns) /\
                   None? (ragged t.columns) /\
                   None? (cells_fault h t.schema t.columns)) = ()

[@@ noextract_to "FSharp"]
let validate_intro (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires None? (first_duplicate (schema_names t.schema)) /\
                    None? (first_duplicate (column_names t.columns)) /\
                    Nil? (not_in (schema_names t.schema) (column_names t.columns)) /\
                    Nil? (not_in (column_names t.columns) (schema_names t.schema)) /\
                    None? (type_fault t.schema t.columns) /\
                    None? (ragged t.columns) /\
                    None? (cells_fault h t.schema t.columns))
          (ensures validate h t == Good ()) = ()

(* ---- 7b. names: no duplicate means distinct, and distinct names mean one type per name ---- *)

[@@ noextract_to "FSharp"]
let rec first_dup_none (seen names: list (list ch))
  : Lemma (requires None? (first_dup_go seen names))
          (ensures distinct names /\ (forall (x: list ch). mem x names ==> not (mem x seen)))
          (decreases names) =
  match names with
  | [] -> ()
  | n :: rest -> first_dup_none (n :: seen) rest

(* PROOF-ONLY — the type the schema gives a name: the FIRST entry of that name. *)
[@@ noextract_to "FSharp"]
let rec lookup_type (n: list ch) (s: list (list ch & column_type))
  : Tot (option column_type) (decreases s) =
  match s with
  | [] -> None
  | (k, ty) :: t -> if k = n then Some ty else lookup_type n t

[@@ noextract_to "FSharp"]
let rec mem_entry_name (n: list ch) (ty: column_type) (s: list (list ch & column_type))
  : Lemma (requires mem (n, ty) s) (ensures mem n (schema_names s)) (decreases s) =
  match s with
  | [] -> ()
  | (k, kty) :: t -> if k = n && kty = ty then () else mem_entry_name n ty t

(* With distinct names, an entry IS its name's lookup — the fact that lets a column found by name
   be the column its schema entry meant. *)
[@@ noextract_to "FSharp"]
let rec distinct_lookup (s: list (list ch & column_type)) (n: list ch) (ty: column_type)
  : Lemma (requires distinct (schema_names s) /\ mem (n, ty) s)
          (ensures lookup_type n s == Some ty) (decreases s) =
  match s with
  | [] -> ()
  | (k, kty) :: t ->
      if k = n then (if kty = ty then () else mem_entry_name n ty t)
      else distinct_lookup t n ty

(* PROOF-ONLY — every entry of `rest` is its name's lookup in `s`. *)
[@@ noextract_to "FSharp"]
let rec agrees (rest s: list (list ch & column_type)) : Tot bool (decreases rest) =
  match rest with
  | [] -> true
  | (n, ty) :: t -> lookup_type n s = Some ty && agrees t s

[@@ noextract_to "FSharp"]
let rec distinct_agrees (rest s: list (list ch & column_type))
  : Lemma (requires distinct (schema_names s) /\
                    (forall (e: (list ch & column_type)). mem e rest ==> mem e s))
          (ensures agrees rest s) (decreases rest) =
  match rest with
  | [] -> ()
  | (n, ty) :: t -> distinct_lookup s n ty; distinct_agrees t s

[@@ noextract_to "FSharp"]
let rec not_in_subset (names against: list (list ch))
  : Lemma (requires forall (x: list ch). mem x names ==> mem x against)
          (ensures Nil? (not_in names against)) (decreases names) =
  match names with
  | [] -> ()
  | _ :: rest -> not_in_subset rest against

(* ---- 7c. the rebuilt columns: their names, and what a lookup among them finds ---- *)

[@@ noextract_to "FSharp"]
let rec normal_column_names (#num #flt: eqtype) (h: host num flt)
                            (s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (ensures column_names (normal_columns h s cs) == schema_names s) (decreases s) =
  match s with
  | [] -> ()
  | _ :: t -> normal_column_names h t cs

[@@ noextract_to "FSharp"]
let rec find_in_normal (#num #flt: eqtype) (h: host num flt) (n: list ch)
                       (s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (ensures find_column n (normal_columns h s cs)
                   == (match lookup_type n s with
                       | Some ty -> Some (normal_column h n ty cs)
                       | None -> None))
          (decreases s) =
  match s with
  | [] -> ()
  | (k, _) :: t -> if k = n then () else find_in_normal h n t cs

(* ---- 7d. what `validate` established about each schema entry ---- *)

(* PROOF-ONLY — the schema entry `(n, ty)` has a column, of that type, whose cells all carry. *)
[@@ noextract_to "FSharp"]
let entry_ok (#num #flt: eqtype) (h: host num flt) (cs: list (column num flt)) (n: list ch)
             (ty: column_type)
  : Tot bool =
  match find_column n cs with
  | Some c -> c.ctype = ty && None? (first_uncarriable h c.name c.ctype c.cells)
  | None -> false

[@@ noextract_to "FSharp"]
let rec entries_ok (#num #flt: eqtype) (h: host num flt) (cs: list (column num flt))
                   (rest: list (list ch & column_type))
  : Tot bool (decreases rest) =
  match rest with
  | [] -> true
  | (n, ty) :: t -> entry_ok h cs n ty && entries_ok h cs t

[@@ noextract_to "FSharp"]
let rec mem_name_finds (#num #flt: eqtype) (n: list ch) (cs: list (column num flt))
  : Lemma (requires mem n (column_names cs)) (ensures Some? (find_column n cs)) (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t -> if c.name = n then () else mem_name_finds n t

[@@ noextract_to "FSharp"]
let rec validated_entries_ok (#num #flt: eqtype) (h: host num flt) (cs: list (column num flt))
                             (rest: list (list ch & column_type))
  : Lemma (requires Nil? (not_in (schema_names rest) (column_names cs)) /\
                    None? (type_fault rest cs) /\
                    None? (cells_fault h rest cs))
          (ensures entries_ok h cs rest) (decreases rest) =
  match rest with
  | [] -> ()
  | (n, _) :: t -> mem_name_finds n cs; validated_entries_ok h cs t

(* ---- 7e. cells: a carriable cell stays carriable when widened, and decodes to its widening ---- *)

(* THE WIDENED CELL IS ONE `validate` ACCEPTS. This is where both hypotheses are spent: the float
   of an int must be finite, and the text of an int must be canonical decimal text. *)
[@@ noextract_to "FSharp"]
let norm_cell_carriable (#num #flt: eqtype) (h: host num flt) (cn cn': list ch)
                        (ty: column_type) (c: cell num flt)
  : Lemma (requires host_ok h /\ None? (cell_fault h cn ty c))
          (ensures None? (cell_fault h cn' ty (norm_cell h ty c))) =
  match c, ty with
  | Int64 s, DecimalType -> int64_text_is_canonical s
  | _ -> ()

[@@ noextract_to "FSharp"]
let rec norm_cells_carriable (#num #flt: eqtype) (h: host num flt) (cn cn': list ch)
                             (ty: column_type) (cs: list (cell num flt))
  : Lemma (requires host_ok h /\ None? (first_uncarriable h cn ty cs))
          (ensures None? (first_uncarriable h cn' ty (norm_cells h ty cs))) (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t -> norm_cell_carriable h cn cn' ty c; norm_cells_carriable h cn cn' ty t

(* `decodeCell` INVERTS `cellJson` on a present cell `validate` accepted, up to the widening. The
   case analysis is the whole proof: each of the seven column types meets only the cell cases that
   widen into it, and for each the arm `cellJson` wrote is the arm `decodeCell` reads. *)
[@@ noextract_to "FSharp"]
let decode_cell_inverts (#num #flt: eqtype) (h: host num flt) (cn cn': list ch)
                        (ty: column_type) (c: cell num flt)
  : Lemma (requires host_ok h /\ None? (cell_fault h cn ty c) /\ not (Null? c))
          (ensures decode_cell h cn' ty (cell_json h ty c) == Good (norm_cell h ty c)) =
  (* A timestamp `validate` accepted in a column at `u` has a canonical text whose coarsest unit
     widens into `u`, and that is exactly when `try_instant u` reads it (Phase 430). *)
  match c, ty with
  | Timestamp s, TimestampType u -> unit_of_coarsest u s
  | Int64 s, DecimalType -> int64_text_is_canonical s
  | _ -> ()

[@@ noextract_to "FSharp"]
let rec values_validity_same_len (#num #flt: eqtype) (h: host num flt) (ty: column_type)
                                 (cs: list (cell num flt))
  : Lemma (ensures same_len (values_json h ty cs) (validity_json cs)) (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: t -> values_validity_same_len h ty t

[@@ noextract_to "FSharp"]
let rec decode_cells_inverts (#num #flt: eqtype) (h: host num flt) (cn cn': list ch)
                             (ty: column_type) (cs: list (cell num flt))
  : Lemma (requires host_ok h /\ None? (first_uncarriable h cn ty cs))
          (ensures decode_cells h cn' ty (values_json h ty cs) (validity_json cs)
                   == Good (norm_cells h ty cs))
          (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t ->
      (if Null? c then () else decode_cell_inverts h cn cn' ty c);
      decode_cells_inverts h cn cn' ty t

(* ---- 7f. lengths: the rebuilt columns are as long as the ones they were built from ---- *)

(* PROOF-ONLY — every column is as long as `cells0`. *)
[@@ noextract_to "FSharp"]
let rec all_len (#num #flt: eqtype) (cells0: list (cell num flt)) (cols: list (column num flt))
  : Tot bool (decreases cols) =
  match cols with
  | [] -> true
  | c :: t -> same_len cells0 c.cells && all_len cells0 t

[@@ noextract_to "FSharp"]
let rec first_ragged_none (#num #flt: eqtype) (cells0: list (cell num flt))
                          (rest: list (column num flt))
  : Lemma (requires None? (first_ragged cells0 rest)) (ensures all_len cells0 rest)
          (decreases rest) =
  match rest with
  | [] -> ()
  | _ :: t -> first_ragged_none cells0 t

[@@ noextract_to "FSharp"]
let rec same_len_refl (#a: Type) (xs: list a)
  : Lemma (ensures same_len xs xs) (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: t -> same_len_refl t

[@@ noextract_to "FSharp"]
let rec same_len_bridge (#a #b #c: Type) (xs: list a) (ys: list b) (zs: list c)
  : Lemma (requires same_len xs ys /\ same_len xs zs) (ensures same_len ys zs) (decreases xs) =
  match xs, ys, zs with
  | _ :: xt, _ :: yt, _ :: zt -> same_len_bridge xt yt zt
  | _ -> ()

[@@ noextract_to "FSharp"]
let rec same_len_norm (#a: Type) (#num #flt: eqtype) (h: host num flt) (ty: column_type)
                      (xs: list a) (cs: list (cell num flt))
  : Lemma (requires same_len xs cs) (ensures same_len xs (norm_cells h ty cs)) (decreases cs) =
  match xs, cs with
  | _ :: xt, _ :: ct -> same_len_norm h ty xt ct
  | _ -> ()

[@@ noextract_to "FSharp"]
let rec found_has_len (#num #flt: eqtype) (cells0: list (cell num flt)) (n: list ch)
                      (cs: list (column num flt))
  : Lemma (requires all_len cells0 cs /\ Some? (find_column n cs))
          (ensures same_len cells0 (Some?.v (find_column n cs)).cells) (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t -> if c.name = n then () else found_has_len cells0 n t

[@@ noextract_to "FSharp"]
let rec normal_all_len (#num #flt: eqtype) (h: host num flt) (cells0: list (cell num flt))
                       (rest: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (requires all_len cells0 cs /\ entries_ok h cs rest)
          (ensures all_len cells0 (normal_columns h rest cs)) (decreases rest) =
  match rest with
  | [] -> ()
  | (n, ty) :: t ->
      found_has_len cells0 n cs;
      same_len_norm h ty cells0 (Some?.v (find_column n cs)).cells;
      normal_all_len h cells0 t cs

[@@ noextract_to "FSharp"]
let rec all_len_not_ragged (#num #flt: eqtype) (cells0 x: list (cell num flt))
                           (cols: list (column num flt))
  : Lemma (requires all_len cells0 cols /\ same_len cells0 x)
          (ensures None? (first_ragged x cols)) (decreases cols) =
  match cols with
  | [] -> ()
  | c :: t -> same_len_bridge cells0 x c.cells; all_len_not_ragged cells0 x t

[@@ noextract_to "FSharp"]
let normal_not_ragged (#num #flt: eqtype) (h: host num flt) (s: list (list ch & column_type))
                      (cs: list (column num flt))
  : Lemma (requires None? (ragged cs) /\ entries_ok h cs s)
          (ensures None? (ragged (normal_columns h s cs))) =
  match cs with
  | [] -> ()
  | first :: rest ->
      first_ragged_none first.cells rest;
      same_len_refl first.cells;
      normal_all_len h first.cells s cs;
      (match normal_columns h s cs with
       | [] -> ()
       | x :: xs -> all_len_not_ragged first.cells x.cells xs)

(* ---- 7g. the three per-schema checks of `validate`, over the rebuilt columns ---- *)

[@@ noextract_to "FSharp"]
let rec normal_type_fault (#num #flt: eqtype) (h: host num flt)
                          (rest s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (requires agrees rest s)
          (ensures None? (type_fault rest (normal_columns h s cs))) (decreases rest) =
  match rest with
  | [] -> ()
  | (n, _) :: t -> find_in_normal h n s cs; normal_type_fault h t s cs

[@@ noextract_to "FSharp"]
let rec normal_cells_fault (#num #flt: eqtype) (h: host num flt)
                           (rest s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (requires host_ok h /\ agrees rest s /\ entries_ok h cs rest)
          (ensures None? (cells_fault h rest (normal_columns h s cs))) (decreases rest) =
  match rest with
  | [] -> ()
  | (n, ty) :: t ->
      find_in_normal h n s cs;
      (match find_column n cs with
       | Some c -> norm_cells_carriable h c.name n ty c.cells
       | None -> ());
      normal_cells_fault h t s cs

(* ---- THEOREM 1, the half with content: THE ENCODER'S IMAGE RE-VALIDATES ----

   The table decode rebuilds from the encoding of a validated table — `normal_table` — is one
   `validate` accepts. Every clause of `validate` is re-established rather than inherited: the
   names are the schema's own, so they are distinct and neither side has a name the other lacks;
   each rebuilt column carries its schema entry's type; every rebuilt column is as long as the
   first column of the source; and every widened cell is one the codec carries, which is where
   the two hypotheses about the host are spent.

   This is what makes the `validate` at the end of `decodeJson` a check the encoder's own output
   always passes, and therefore what makes the round trip below a `Good` at all. *)
let encode_image_revalidates (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires host_ok h /\ validate h t == Good ())
          (ensures validate h (normal_table h t) == Good ()) =
  let s = t.schema in
  let cs = t.columns in
  validate_good h t;
  normal_column_names h s cs;
  not_in_subset (schema_names s) (schema_names s);
  first_dup_none [] (schema_names s);
  distinct_agrees s s;
  normal_type_fault h s s cs;
  validated_entries_ok h cs s;
  normal_not_ragged h s cs;
  normal_cells_fault h s s cs;
  validate_intro h (normal_table h t)

(* ---- THEOREM 1, the half production states: DECODE'S IMAGE LIES INSIDE `validate` ----

   Whatever `decode_json` answers `Embedded t` for is a table `validate` accepts — for EVERY host
   and EVERY input, with no hypothesis, because the last thing the embedded arm does is ask. It is
   stated because it is the sentence `Table.validate`'s doc comment makes ("`ColumnCodec.decode`
   ends in it"), and a sentence in a comment is what this directory exists to replace. *)
let decode_image_is_valid (#num #flt: eqtype) (h: host num flt) (el: jval num flt)
                          (t: table num flt)
  : Lemma (requires decode_json h el == Good (Embedded t))
          (ensures validate h t == Good ()) = ()

(* ---- 7h. the decode side: each reader inverts what its writer wrote ---- *)

[@@ noextract_to "FSharp"]
let of_tag_inverts_tag (ty: column_type) : Lemma (ensures of_tag (tag ty) == Some ty) =
  match ty with
  | IntType -> assert_norm (of_tag (tag IntType) == Some IntType)
  | FloatType -> assert_norm (of_tag (tag FloatType) == Some FloatType)
  | BoolType -> assert_norm (of_tag (tag BoolType) == Some BoolType)
  | StringType -> assert_norm (of_tag (tag StringType) == Some StringType)
  | DateType -> assert_norm (of_tag (tag DateType) == Some DateType)
  | TimestampType Seconds -> assert_norm (of_tag (tag (TimestampType Seconds)) == Some (TimestampType Seconds))
  | TimestampType Milliseconds ->
      assert_norm (of_tag (tag (TimestampType Milliseconds)) == Some (TimestampType Milliseconds))
  | TimestampType Microseconds ->
      assert_norm (of_tag (tag (TimestampType Microseconds)) == Some (TimestampType Microseconds))
  | TimestampType Nanoseconds ->
      assert_norm (of_tag (tag (TimestampType Nanoseconds)) == Some (TimestampType Nanoseconds))
  | DecimalType -> assert_norm (of_tag (tag DecimalType) == Some DecimalType)
  | Int64Type -> assert_norm (of_tag (tag Int64Type) == Some Int64Type)

(* The member names one object carries are pairwise different — five facts, each by computation. *)
[@@ noextract_to "FSharp"]
let keys_differ ()
  : Lemma (ensures name_key <> type_key /\ values_key <> validity_key /\
                   schema_key <> columns_key /\ schema_key <> ref_key /\ columns_key <> ref_key) =
  assert_norm (name_key <> type_key);
  assert_norm (values_key <> validity_key);
  assert_norm (schema_key <> columns_key);
  assert_norm (schema_key <> ref_key);
  assert_norm (columns_key <> ref_key)

[@@ noextract_to "FSharp"]
let rec decode_schema_inverts (#num #flt: eqtype) (s: list (list ch & column_type))
  : Lemma (ensures decode_schema_items #num #flt (schema_json_items s) == Good s)
          (decreases s) =
  match s with
  | [] -> ()
  | (_, ty) :: t ->
      keys_differ ();
      of_tag_inverts_tag ty;
      decode_schema_inverts #num #flt t

[@@ noextract_to "FSharp"]
let rec columns_json_keys (#num #flt: eqtype) (h: host num flt)
                          (s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (ensures keys_of (columns_json h s cs) == schema_names s) (decreases s) =
  match s with
  | [] -> ()
  | _ :: t -> columns_json_keys h t cs

(* The member the `columns` object carries for a name depends on the NAME alone, so a lookup by a
   schema name finds that name's column whether or not the schema repeats it. *)
[@@ noextract_to "FSharp"]
let rec find_in_columns_json (#num #flt: eqtype) (h: host num flt) (n: list ch)
                             (s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (ensures find_kv n (columns_json h s cs)
                   == (if mem n (schema_names s)
                       then Some (column_json h (column_or_placeholder n cs))
                       else None))
          (decreases s) =
  match s with
  | [] -> ()
  | (k, _) :: t -> if k = n then () else find_in_columns_json h n t cs

[@@ noextract_to "FSharp"]
let decode_column_inverts (#num #flt: eqtype) (h: host num flt)
                          (s: list (list ch & column_type)) (cs: list (column num flt))
                          (n: list ch) (ty: column_type)
  : Lemma (requires host_ok h /\ mem n (schema_names s) /\ entry_ok h cs n ty)
          (ensures decode_column h (JObj (columns_json h s cs)) n ty
                   == Good (normal_column h n ty cs)) =
  let c = column_or_placeholder n cs in
  keys_differ ();
  find_in_columns_json h n s cs;
  values_validity_same_len h c.ctype c.cells;
  decode_cells_inverts h c.name n ty c.cells

[@@ noextract_to "FSharp"]
let rec decode_columns_inverts (#num #flt: eqtype) (h: host num flt)
                               (s: list (list ch & column_type)) (cs: list (column num flt))
                               (rest: list (list ch & column_type))
  : Lemma (requires host_ok h /\ entries_ok h cs rest /\
                    (forall (x: list ch). mem x (schema_names rest) ==> mem x (schema_names s)))
          (ensures decode_columns h (JObj (columns_json h s cs)) rest
                   == Good (normal_columns h rest cs))
          (decreases rest) =
  match rest with
  | [] -> ()
  | (n, ty) :: t ->
      decode_column_inverts h s cs n ty;
      decode_columns_inverts h s cs t

(* `decodeJson`'s embedded arm, as the composition it is: given what each step answers, what the
   whole answers. Stated once so that the two round-trip theorems — the authored document, and
   the one with its members sorted — spend their own proof on their own steps. *)
[@@ noextract_to "FSharp"]
let decode_json_embedded (#num #flt: eqtype) (h: host num flt)
                         (el schema_el columns_el: jval num flt)
                         (s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (requires try_prop schema_key el == Some schema_el /\
                    decode_schema schema_el == Good s /\
                    None? (try_prop ref_key el) /\
                    get_field columns_key el == Good columns_el /\
                    unique_column_keys columns_el == Good columns_el /\
                    decode_columns h columns_el s == Good cs)
          (ensures decode_json h el
                   == (match validate h ({ schema = s; columns = cs }) with
                       | Bad e -> Bad e
                       | Good _ -> Good (Embedded ({ schema = s; columns = cs })))) = ()

(* ---- THEOREM 2: THE ROUND TRIP ----

   For every table `validate` accepts, decoding its encoding answers the table's NORMAL FORM —
   the columns in schema order, each `Int` widened into its column's type — and answers it as a
   `Good`, so no arm of the decoder refuses, and none that answers `OutOfModel` is reached.

   The proof is the decoder's own order: the schema array reads back as the schema; there is no
   `ref` member; `columns` is an object whose keys are the schema's names, which `validate` made
   distinct; each schema entry finds its column's member and reads its cells back widened; and the
   table so built is `normal_table t`, which theorem 1 says the final `validate` accepts. *)
let round_trip (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires host_ok h /\ validate h t == Good ())
          (ensures decode_json h (encode_json h (Embedded t))
                   == Good (Embedded (normal_table h t))) =
  let s = t.schema in
  let cs = t.columns in
  let columns_el : jval num flt = JObj (columns_json h s cs) in
  validate_good h t;
  keys_differ ();
  decode_schema_inverts #num #flt s;
  columns_json_keys h s cs;
  validated_entries_ok h cs s;
  decode_columns_inverts h s cs s;
  encode_image_revalidates h t;
  decode_json_embedded h (encode_json h (Embedded t)) (JArr (schema_json_items s)) columns_el s
    (normal_columns h s cs)

(* A `ref` source round-trips EXACTLY, on every host and with no hypothesis: the encoder writes
   the name beside an empty schema, and the decoder reads the empty schema, meets the `ref`
   member before it looks for `columns`, and keeps the name. *)
let ref_round_trip (#num #flt: eqtype) (h: host num flt) (r: list ch)
  : Lemma (ensures decode_json h (encode_json h (Ref #num #flt r)) == Good (Ref r)) =
  keys_differ ()

(* The two together, at the GUARDED entry point — the statement a caller of `tryEncode` holds:
   whatever it answers `Good` for decodes to the source's normal form. *)
let round_trip_guarded (#num #flt: eqtype) (h: host num flt) (src: data_source num flt)
                       (v: jval num flt)
  : Lemma (requires host_ok h /\ try_encode_json h src == Good v)
          (ensures decode_json h v == Good (normal_source h src)) =
  match src with
  | Ref r -> ref_round_trip h r
  | Embedded t -> round_trip h t

(* F#: the law `Table.validate`'s doc comment cites — "over what it accepts, `tryEncode` is
   exactly `Ok (encode src)`". At the `JVal`, and by the definition. *)
let try_encode_is_encode_on_valid (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires validate h t == Good ())
          (ensures try_encode_json h (Embedded t) == Good (encode_json h (Embedded t))) = ()

(* ---- 7i. the normal form is a FIXED POINT, so the round trip is exact from the first decode on ---- *)

[@@ noextract_to "FSharp"]
let rec norm_cells_idem (#num #flt: eqtype) (h: host num flt) (ty: column_type)
                        (cs: list (cell num flt))
  : Lemma (ensures norm_cells h ty (norm_cells h ty cs) == norm_cells h ty cs) (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: t -> norm_cells_idem h ty t

[@@ noextract_to "FSharp"]
let rec normal_columns_idem (#num #flt: eqtype) (h: host num flt)
                            (rest s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (requires agrees rest s)
          (ensures normal_columns h rest (normal_columns h s cs) == normal_columns h rest cs)
          (decreases rest) =
  match rest with
  | [] -> ()
  | (n, ty) :: t ->
      find_in_normal h n s cs;
      norm_cells_idem h ty (column_or_placeholder n cs).cells;
      normal_columns_idem h t s cs

(* Normalising twice is normalising once. It needs only that the schema's names are distinct,
   which `validate` establishes; stated under `validate` because that is what a caller holds. *)
let normal_table_is_idempotent (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires validate h t == Good ())
          (ensures normal_table h (normal_table h t) == normal_table h t) =
  validate_good h t;
  first_dup_none [] (schema_names t.schema);
  distinct_agrees t.schema t.schema;
  normal_columns_idem h t.schema t.schema t.columns

(* THE LITERAL ROUND TRIP, where it is true: on a table that is already its own normal form. *)
let round_trip_is_exact_on_a_normal_table (#num #flt: eqtype) (h: host num flt)
                                          (t: table num flt)
  : Lemma (requires host_ok h /\ validate h t == Good () /\ normal_table h t == t)
          (ensures decode_json h (encode_json h (Embedded t)) == Good (Embedded t)) =
  round_trip h t

(* And every table the codec hands back is one: encode what decode produced and decode it again,
   and the answer is the same table. The normalisation happens ONCE. *)
let second_round_trip_is_exact (#num #flt: eqtype) (h: host num flt) (t: table num flt)
  : Lemma (requires host_ok h /\ validate h t == Good ())
          (ensures decode_json h (encode_json h (Embedded (normal_table h t)))
                   == Good (Embedded (normal_table h t))) =
  encode_image_revalidates h t;
  normal_table_is_idempotent h t;
  round_trip h (normal_table h t)

(* ---- 7j. EVERY table decode answers is already normal — so what the corpus runner checks holds ----

   `Corpus.runCase`'s `RoundTrip` kind decodes a document and then asks that the DECODED value
   round-trips literally. That is a different question from theorem 2's — it starts from a
   document, any document, not from a table somebody validated — and it has the literal answer:
   decode never builds an `Int` in a float or decimal column, and always builds the columns in
   schema order, so its output is its own normal form. *)

[@@ noextract_to "FSharp"]
let rec decode_cells_normal (#num #flt: eqtype) (h: host num flt) (cn: list ch)
                            (ty: column_type) (values validity: list (jval num flt))
                            (cs: list (cell num flt))
  : Lemma (requires decode_cells h cn ty values validity == Good cs)
          (ensures norm_cells h ty cs == cs) (decreases values) =
  match values, validity with
  | _ :: vs, JBool _ :: ps ->
      (match decode_cells h cn ty vs ps with
       | Good rest -> decode_cells_normal h cn ty vs ps rest
       | Bad _ -> ())
  | _ -> ()

(* PROOF-ONLY — `cs` is one column per schema entry, in order, named and typed by it, with no
   cell left to widen. What `decode_columns` builds. *)
[@@ noextract_to "FSharp"]
let rec shaped (#num #flt: eqtype) (h: host num flt) (s: list (list ch & column_type))
               (cs: list (column num flt))
  : Tot bool (decreases s) =
  match s, cs with
  | [], [] -> true
  | (n, ty) :: st, c :: ct ->
      c.name = n && c.ctype = ty && norm_cells h ty c.cells = c.cells && shaped h st ct
  | _ -> false

[@@ noextract_to "FSharp"]
let decode_column_shaped (#num #flt: eqtype) (h: host num flt) (columns_obj: jval num flt)
                         (n: list ch) (ty: column_type) (c: column num flt)
  : Lemma (requires decode_column h columns_obj n ty == Good c)
          (ensures c.name == n /\ c.ctype == ty /\ norm_cells h ty c.cells == c.cells) =
  match try_prop n columns_obj with
  | None -> ()
  | Some col_el ->
      (match column_parts col_el with
       | Bad _ -> ()
       | Good (values, validity) -> decode_cells_normal h n ty values validity c.cells)

[@@ noextract_to "FSharp"]
let rec decode_columns_shaped (#num #flt: eqtype) (h: host num flt) (columns_obj: jval num flt)
                              (s: list (list ch & column_type)) (cs: list (column num flt))
  : Lemma (requires decode_columns h columns_obj s == Good cs) (ensures shaped h s cs)
          (decreases s) =
  match s with
  | [] -> ()
  | (n, ty) :: rest ->
      (match decode_column h columns_obj n ty with
       | Bad _ -> ()
       | Good c ->
           decode_column_shaped h columns_obj n ty c;
           (match decode_columns h columns_obj rest with
            | Bad _ -> ()
            | Good ct -> decode_columns_shaped h columns_obj rest ct))

[@@ noextract_to "FSharp"]
let rec mem_column_name (#num #flt: eqtype) (c: column num flt) (cs: list (column num flt))
  : Lemma (requires mem c cs) (ensures mem c.name (column_names cs)) (decreases cs) =
  match cs with
  | [] -> ()
  | x :: t -> if x = c then () else mem_column_name c t

(* Among distinctly-named columns, a lookup by a column's own name finds THAT column. *)
[@@ noextract_to "FSharp"]
let rec find_own_name (#num #flt: eqtype) (c: column num flt) (cs: list (column num flt))
  : Lemma (requires distinct (column_names cs) /\ mem c cs)
          (ensures find_column c.name cs == Some c) (decreases cs) =
  match cs with
  | [] -> ()
  | x :: t ->
      if x.name = c.name then (if x = c then () else mem_column_name c t)
      else find_own_name c t

[@@ noextract_to "FSharp"]
let rec shaped_is_normal (#num #flt: eqtype) (h: host num flt)
                         (rest: list (list ch & column_type)) (crest cs: list (column num flt))
  : Lemma (requires shaped h rest crest /\ distinct (column_names cs) /\
                    (forall (c: column num flt). mem c crest ==> mem c cs))
          (ensures normal_columns h rest cs == crest) (decreases rest) =
  match rest, crest with
  | _ :: rt, c :: ct -> find_own_name c cs; shaped_is_normal h rt ct cs
  | _ -> ()

(* EVERY TABLE DECODE ANSWERS IS ITS OWN NORMAL FORM — for every host and every document, with
   no hypothesis. *)
let decoded_table_is_normal (#num #flt: eqtype) (h: host num flt) (el: jval num flt)
                            (t: table num flt)
  : Lemma (requires decode_json h el == Good (Embedded t))
          (ensures normal_table h t == t) =
  validate_good h t;
  first_dup_none [] (column_names t.columns);
  (match get_field columns_key el with
   | Good columns_el -> decode_columns_shaped h columns_el t.schema t.columns
   | Bad _ -> ());
  shaped_is_normal h t.schema t.columns t.columns

(* THE LITERAL ROUND TRIP, where it is true of EVERYTHING: on a value the decoder produced.
   Decode any document; encode what came back; decode that — the same value, exactly. This is the
   check `Corpus.runCase` makes of a `RoundTrip` case, as a theorem. *)
let decoded_round_trip_is_exact (#num #flt: eqtype) (h: host num flt) (el: jval num flt)
                                (src: data_source num flt)
  : Lemma (requires host_ok h /\ decode_json h el == Good src)
          (ensures decode_json h (encode_json h src) == Good src) =
  match src with
  | Ref r -> ref_round_trip h r
  | Embedded t ->
      decode_image_is_valid h el t;
      decoded_table_is_normal h el t;
      round_trip h t

(* The cell `decodeCell` builds is one `validate` accepts — for ANY JSON value, not only one the
   encoder wrote — with the single exception of a non-finite `JFloat`, which no parser produces
   (the wire has no token for one) but a caller holding a `JVal` can construct. So of the clauses
   of the `validate` that ends `decodeJson`, the per-cell one is reachable only through that
   value; what the final check is otherwise FOR is the table's shape — a schema naming a column
   twice, and columns of different lengths. *)
let decode_cell_image_is_carriable (#num #flt: eqtype) (h: host num flt) (cn: list ch)
                                   (ty: column_type) (v: jval num flt) (c: cell num flt)
  : Lemma (requires host_ok h /\ decode_cell h cn ty v == Good c /\
                    (match v with
                     | JFloat f -> h.finite f
                     | _ -> True))
          (ensures None? (cell_fault h cn ty c)) =
  match ty, v with
  | DecimalType, JStr s -> try_canonical_is_idempotent s
  | _ -> ()

(* ======================================================================================
   8. THE REFUTATIONS, the necessity of the two hypotheses, and what decode accepts that
      encode never writes.

      Each is stated for EVERY host and every name rather than exhibited at a contrived one,
      which is the stronger form: no instantiation escapes them.
   ====================================================================================== *)

(* The one-column table the first two refutations and the two necessity lemmas are about. *)
let single_column_table (#num #flt: eqtype) (n: list ch) (ty: column_type)
                        (cs: list (cell num flt))
  : Tot (table num flt) =
  { schema = [(n, ty)]; columns = [{ name = n; ctype = ty; cells = cs }] }

(* The table the third refutation is about: two empty int columns, held in the order `b`, `a`
   under a schema that says `a`, `b`. *)
let reordered_table (#num #flt: eqtype) (a b: list ch) : Tot (table num flt) =
  { schema = [(a, IntType); (b, IntType)];
    columns = [{ name = b; ctype = IntType; cells = [] }; { name = a; ctype = IntType; cells = [] }] }

(* ---- the one-column table, computed once ----

   Three facts about `single_column_table`, each a finite computation, proved here at the fuel a
   computation needs so that the refutations below can cite them at the default. *)

#push-options "--fuel 3 --ifuel 1"

(* `validate` of a one-cell column is that cell's own verdict. *)
[@@ noextract_to "FSharp"]
let single_column_validate (#num #flt: eqtype) (h: host num flt) (n: list ch) (ty: column_type)
                           (c: cell num flt)
  : Lemma (ensures validate h (single_column_table n ty [c])
                   == (match cell_fault h n ty c with
                       | Some e -> Bad e
                       | None -> Good ())) = ()

(* Its normal form is the one-cell column of the widened cell. *)
[@@ noextract_to "FSharp"]
let single_column_normal (#num #flt: eqtype) (h: host num flt) (n: list ch) (ty: column_type)
                         (c: cell num flt)
  : Lemma (ensures normal_table h (single_column_table n ty [c])
                   == single_column_table n ty [norm_cell h ty c]) = ()

(* And what decode makes of its encoding, for ANY host: whatever `decodeCell` says of the one
   slot, and then whatever `validate` says of the table holding the cell it read. *)
[@@ noextract_to "FSharp"]
let single_cell_decode (#num #flt: eqtype) (h: host num flt) (n: list ch) (ty: column_type)
                       (c: cell num flt)
  : Lemma (requires not (Null? c))
          (ensures decode_json h (encode_json h (Embedded (single_column_table n ty [c])))
                   == (match decode_cell h n ty (cell_json h ty c) with
                       | Bad e -> Bad e
                       | Good c' ->
                           (match validate h (single_column_table n ty [c']) with
                            | Bad e -> Bad e
                            | Good _ -> Good (Embedded (single_column_table n ty [c']))))) =
  let t = single_column_table #num #flt n ty [c] in
  let columns_el : jval num flt = JObj (columns_json h t.schema t.columns) in
  keys_differ ();
  decode_schema_inverts #num #flt t.schema;
  match decode_cell h n ty (cell_json h ty c) with
  | Bad e -> ()
  | Good c' ->
      assert (decode_columns h columns_el t.schema
              == Good [{ name = n; ctype = ty; cells = [c'] }]);
      decode_json_embedded h (encode_json h (Embedded t)) (JArr (schema_json_items t.schema))
        columns_el t.schema [{ name = n; ctype = ty; cells = [c'] }]

(* `validate` accepts the reordered table: the two names are different, and that is all it asks. *)
[@@ noextract_to "FSharp"]
let reordered_table_is_valid (#num #flt: eqtype) (h: host num flt) (a b: list ch)
  : Lemma (requires a <> b)
          (ensures validate h (reordered_table #num #flt a b) == Good () /\
                   normal_table h (reordered_table #num #flt a b)
                   == { schema = [(a, IntType); (b, IntType)];
                        columns = [{ name = a; ctype = IntType; cells = [] };
                                   { name = b; ctype = IntType; cells = [] }] }) = ()

#pop-options

(* 1. AN `Int` IN A FLOAT COLUMN COMES BACK A `Float`. `validate` accepts the table — `Int`
      widens into `FloatType` — and the round trip answers a DIFFERENT table. The documented
      widening, not a defect; but it is why the theorem has a normal form on its right. *)
[@@ noextract_to "FSharp"]
let literal_round_trip_fails_on_a_widened_float (#num #flt: eqtype) (h: host num flt)
                                                (n: list ch) (i: num)
  : Lemma (requires host_ok h)
          (ensures (let t = single_column_table #num #flt n FloatType [Int i] in
                    validate h t == Good () /\
                    decode_json h (encode_json h (Embedded t))
                      == Good (Embedded (single_column_table n FloatType [Float (h.to_float i)])) /\
                    ~(decode_json h (encode_json h (Embedded t)) == Good (Embedded t)))) =
  let t = single_column_table #num #flt n FloatType [Int i] in
  single_column_validate h n FloatType (Int #num #flt i);
  single_column_normal h n FloatType (Int #num #flt i);
  round_trip h t

(* 2. AN `Int` IN A DECIMAL COLUMN COMES BACK A `Decimal`, the text of its digits. *)
[@@ noextract_to "FSharp"]
let literal_round_trip_fails_on_a_widened_decimal (#num #flt: eqtype) (h: host num flt)
                                                  (n: list ch) (i: num)
  : Lemma (requires host_ok h)
          (ensures (let t = single_column_table #num #flt n DecimalType [Int i] in
                    validate h t == Good () /\
                    decode_json h (encode_json h (Embedded t))
                      == Good (Embedded (single_column_table n DecimalType
                                           [Decimal (h.int_text i)])) /\
                    ~(decode_json h (encode_json h (Embedded t)) == Good (Embedded t)))) =
  let t = single_column_table #num #flt n DecimalType [Int i] in
  single_column_validate h n DecimalType (Int #num #flt i);
  single_column_normal h n DecimalType (Int #num #flt i);
  round_trip h t

(* 3. COLUMN ORDER IS NOT PRESERVED, because `validate` never required it. `Table`'s doc comment
      says "column order follows the schema"; `validate` checks the two name lists are the same
      SET and stops. A table whose `Columns` are in another order is accepted, encodes, and comes
      back in SCHEMA order — a different value of the same type. *)
[@@ noextract_to "FSharp"]
let literal_round_trip_fails_on_column_order (#num #flt: eqtype) (h: host num flt)
                                             (a b: list ch)
  : Lemma (requires host_ok h /\ a <> b)
          (ensures (let t = reordered_table #num #flt a b in
                    validate h t == Good () /\
                    decode_json h (encode_json h (Embedded t))
                      == Good (Embedded ({ schema = t.schema;
                                           columns = [{ name = a; ctype = IntType; cells = [] };
                                                      { name = b; ctype = IntType; cells = [] }] })) /\
                    ~(decode_json h (encode_json h (Embedded t)) == Good (Embedded t)))) =
  reordered_table_is_valid #num #flt h a b;
  round_trip h (reordered_table #num #flt a b)

(* ---- the two hypotheses are NECESSARY ----

   Neither is a convenience of the proof. On a host where the float of some int is not finite,
   `validate` accepts the table holding that int in a float column and the decoder REFUSES its
   encoding, by name. *)
[@@ noextract_to "FSharp"]
let int_floats_finite_is_necessary (#num #flt: eqtype) (h: host num flt) (n: list ch) (i: num)
  : Lemma (requires not (h.finite (h.to_float i)))
          (ensures (let t = single_column_table #num #flt n FloatType [Int i] in
                    validate h t == Good () /\
                    decode_json h (encode_json h (Embedded t)) == Bad (NonFiniteFloat n))) =
  single_column_validate h n FloatType (Int #num #flt i);
  single_cell_decode h n FloatType (Int #num #flt i);
  single_column_validate h n FloatType (Float #num #flt (h.to_float i))

(* And on a host where the text of some int is not canonical decimal text, the table holding
   that int in a decimal column is accepted and its encoding does NOT decode to its normal form:
   the text is refused outright, or canonicalised into a different cell. *)
[@@ noextract_to "FSharp"]
let int_text_canonical_is_necessary (#num #flt: eqtype) (h: host num flt) (n: list ch) (i: num)
  : Lemma (requires not (is_canonical (h.int_text i)))
          (ensures (let t = single_column_table #num #flt n DecimalType [Int i] in
                    validate h t == Good () /\
                    ~(decode_json h (encode_json h (Embedded t))
                        == Good (Embedded (normal_table h t))))) =
  single_column_validate h n DecimalType (Int #num #flt i);
  single_column_normal h n DecimalType (Int #num #flt i);
  single_cell_decode h n DecimalType (Int #num #flt i)

#push-options "--fuel 3 --ifuel 1"

(* ---- WHAT DECODE ACCEPTS THAT ENCODE NEVER WRITES ----

   Documents no `encode_json` produces, each decoded to a `Good`. They are why the converse round
   trip, `encode (decode d) = d`, is not claimed: the decoder is not injective, and these are the
   ways it is not that do NOT pass through a lenient-ingest arm. *)

(* (i) A `columns` member the schema does not name is READ PAST, not refused. `decodeJson`'s doc
       comment states it — "surplus members are must-ignore" — and this is that sentence as a
       lemma: the decoder only ever looks a column up by a schema name, so a member nobody asks
       for is never seen. The asymmetry worth knowing is with `validate`, which REFUSES the
       corresponding table — a column absent from the schema is a `Malformed` — so the wire
       tolerates what the in-memory value may not hold. The document below declares no columns
       and carries one. *)
[@@ noextract_to "FSharp"]
let decode_drops_a_column_outside_the_schema (#num #flt: eqtype) (h: host num flt)
                                             (k: list ch) (col: jval num flt)
  : Lemma (ensures decode_json h (JObj [ (schema_key, JArr []);
                                        (columns_key, JObj [ (k, col) ]) ])
                   == Good (Embedded ({ schema = []; columns = [] }))) =
  keys_differ ()

(* …where the table that document would have meant is one `validate` refuses. *)
[@@ noextract_to "FSharp"]
let validate_refuses_a_column_outside_the_schema (#num #flt: eqtype) (h: host num flt)
                                                 (c: column num flt)
  : Lemma (ensures validate h ({ schema = []; columns = [c] })
                   == Bad (Malformed ColumnOutsideSchema)) = ()

(* (ii) A MASKED SLOT IS NEVER READ. Whatever sits under a `false` in the validity mask — a value
        of the wrong kind, an array, an object — decodes to `Null`. This is what lets `absentSlot`
        write `""` into a date column, and it is also why two documents that differ only under
        the mask are one table. *)
[@@ noextract_to "FSharp"]
let decode_never_reads_a_masked_slot (#num #flt: eqtype) (h: host num flt) (n: list ch)
                                     (ty: column_type) (junk: jval num flt)
  : Lemma (ensures decode_json h
                     (JObj [ (schema_key, JArr [ JObj [ (name_key, JStr n);
                                                        (type_key, JStr (tag ty)) ] ]);
                             (columns_key,
                              JObj [ (n, JObj [ (values_key, JArr [junk]);
                                                (validity_key, JArr [JBool false]) ]) ]) ])
                   == Good (Embedded (single_column_table n ty [Null]))) =
  keys_differ ();
  decode_schema_inverts #num #flt [(n, ty)]

(* (iii) UNDER AN EMPTY SCHEMA, `columns` IS NEVER READ — so it need not be an object. The member
         must be PRESENT (`getField` refuses its absence) and that is all that is asked of it. *)
[@@ noextract_to "FSharp"]
let decode_never_reads_columns_under_an_empty_schema (#num #flt: eqtype) (h: host num flt)
                                                     (b: bool)
  : Lemma (ensures decode_json h (JObj [ (schema_key, JArr []); (columns_key, JBool b) ])
                   == Good (Embedded ({ schema = []; columns = [] }))) =
  keys_differ ()

(* The must-ignore rule at the ROOT: a member after `schema` and `columns` is read past, whatever
   it is called — with ONE exception, which is why the lemma has a premise. A member named `ref`
   is not surplus: the decoder asks for `ref` BEFORE it asks for `columns`, so its presence turns
   the document into a `Ref` and the columns beside it are never read. *)
[@@ noextract_to "FSharp"]
let decode_ignores_a_surplus_root_member (#num #flt: eqtype) (h: host num flt)
                                         (schema_el columns_el: jval num flt) (k: list ch)
                                         (v: jval num flt)
  : Lemma (requires k <> ref_key)
          (ensures decode_json h (JObj [ (schema_key, schema_el); (columns_key, columns_el);
                                        (k, v) ])
                   == decode_json h (JObj [ (schema_key, schema_el); (columns_key, columns_el) ])) =
  keys_differ ()

(* …and the exception, exhibited: `ref` beside `columns` is a `Ref`, and the columns are dropped. *)
[@@ noextract_to "FSharp"]
let ref_wins_over_columns (#num #flt: eqtype) (h: host num flt) (columns_el: jval num flt)
                          (r: list ch)
  : Lemma (ensures decode_json h (JObj [ (schema_key, JArr []); (columns_key, columns_el);
                                        (ref_key, JStr r) ])
                   == Good (Ref r)) =
  keys_differ ()

#pop-options

(* ======================================================================================
   9. THE JOIN TO THE CANONICAL RENDERER — how far the STRING level follows, and where it
      stops.

      `ColumnCodec.encode` is `Canonical.write Rendering.CrossHost (encodeJson src)`, and `WireCanon.fst` proves what a
      reader of those bytes gets back: `read (render v) == Ok (normalise v)` — the value with
      every object's members in canonical key order — on the subset it calls `canonical`. Two
      things are therefore needed to carry theorem 2 to the string, and this section proves the
      one that is about THIS codec and names the one that is not.

      PROVED: decode does not care about member order. `decode_json` reads every member by NAME,
      so it answers the same for the sorted document as for the authored one — for any
      comparator at all, with no premise about the key order (`round_trip_through_normalise`).

      THE BOUNDARY: `WireCanon`'s `canonical` admits a `JFloat` only where its layout carries a
      `.` or an `E`. A whole-valued float renders as the INTEGER token of the same digits and
      reads back as a `JInt` — that module's refutation 2, the wire's documented numeric
      normalisation. So `string_round_trip` below carries the premise `canonical w (encode_json
      …)`, and that premise EXCLUDES every table with a whole-valued float slot: a `Float 2.0`,
      an `Int` widened into a float column, and — the one a reader will not guess — any float
      column holding a `Null`, whose absent slot is `0.0`
      (`a_null_in_a_float_column_is_outside_canonical`). For those tables the string-level round
      trip is NOT proved here. What it needs is that a float column reads the integer token back
      as the same float, which is one arm of `decodeCell` and is proved for one cell
      (`float_column_reads_a_whole_token`); lifting that to a document needs a model of what the
      reader does to a whole-valued float token, which is `WireCanon`'s to supply and is not
      supplied there. It is a named gap, not a weakened theorem.
   ====================================================================================== *)

[@@ noextract_to "FSharp"]
let rec find_absent (#num #flt: eqtype) (n: list ch) (fs: list (list ch & jval num flt))
  : Lemma (requires not (mem n (keys_of fs))) (ensures None? (find_kv n fs)) (decreases fs) =
  match fs with
  | [] -> ()
  | _ :: t -> find_absent n t

(* Inserting a member does not change what a lookup by ANOTHER name finds, and a lookup by ITS
   name finds it — provided the list did not already carry that name. No premise about the
   comparator: wherever the member lands, it is the only one of its name. *)
[@@ noextract_to "FSharp"]
let rec find_in_inserted (#num #flt: eqtype) (w: wire num flt) (n: list ch)
                         (kv: (list ch & jval num flt)) (l: list (list ch & jval num flt))
  : Lemma (requires fst kv = n ==> None? (find_kv n l))
          (ensures find_kv n (insert_kv w kv l)
                   == (if fst kv = n then Some (snd kv) else find_kv n l))
          (decreases l) =
  match l with
  | [] -> ()
  | hd :: t -> if w.key_le (fst kv) (fst hd) then () else find_in_inserted w n kv t

[@@ noextract_to "FSharp"]
let rec find_in_sorted (#num #flt: eqtype) (w: wire num flt) (n: list ch)
                       (fs: list (list ch & jval num flt))
  : Lemma (requires distinct (keys_of fs))
          (ensures find_kv n (sort_kvs w fs) == find_kv n fs) (decreases fs) =
  match fs with
  | [] -> ()
  | kv :: t ->
      find_in_sorted w n t;
      (if fst kv = n then find_absent n t else ());
      find_in_inserted w n kv (sort_kvs w t)

[@@ noextract_to "FSharp"]
let rec find_in_normalised_kvs (#num #flt: eqtype) (w: wire num flt) (n: list ch)
                               (fs: list (list ch & jval num flt))
  : Lemma (ensures find_kv n (normalise_kvs w fs)
                   == (match find_kv n fs with
                       | Some v -> Some (normalise w v)
                       | None -> None))
          (decreases fs) =
  match fs with
  | [] -> ()
  | (k, _) :: t -> if k = n then () else find_in_normalised_kvs w n t

(* MEMBER LOOKUP COMMUTES WITH NORMALISATION, on an object whose keys are distinct. *)
[@@ noextract_to "FSharp"]
let find_in_normalised (#num #flt: eqtype) (w: wire num flt) (n: list ch)
                       (fs: list (list ch & jval num flt))
  : Lemma (requires distinct (keys_of fs))
          (ensures normalise w (JObj fs) == JObj (normalise_kvs w (sort_kvs w fs)) /\
                   find_kv n (normalise_kvs w (sort_kvs w fs))
                   == (match find_kv n fs with
                       | Some v -> Some (normalise w v)
                       | None -> None)) =
  find_in_sorted w n fs;
  find_in_normalised_kvs w n (sort_kvs w fs)

[@@ noextract_to "FSharp"]
let rec keys_of_inserted (#num #flt: eqtype) (w: wire num flt)
                         (kv: (list ch & jval num flt)) (l: list (list ch & jval num flt))
                         (x: list ch)
  : Lemma (ensures mem x (keys_of (insert_kv w kv l)) == (x = fst kv || mem x (keys_of l)))
          (decreases l) =
  match l with
  | [] -> ()
  | hd :: t -> if w.key_le (fst kv) (fst hd) then () else keys_of_inserted w kv t x

[@@ noextract_to "FSharp"]
let rec inserted_distinct (#num #flt: eqtype) (w: wire num flt)
                          (kv: (list ch & jval num flt)) (l: list (list ch & jval num flt))
  : Lemma (requires not (mem (fst kv) (keys_of l)) /\ distinct (keys_of l))
          (ensures distinct (keys_of (insert_kv w kv l))) (decreases l) =
  match l with
  | [] -> ()
  | hd :: t ->
      if w.key_le (fst kv) (fst hd) then ()
      else (keys_of_inserted w kv t (fst hd); inserted_distinct w kv t)

[@@ noextract_to "FSharp"]
let rec sorted_keys (#num #flt: eqtype) (w: wire num flt) (fs: list (list ch & jval num flt))
                    (x: list ch)
  : Lemma (ensures mem x (keys_of (sort_kvs w fs)) == mem x (keys_of fs)) (decreases fs) =
  match fs with
  | [] -> ()
  | kv :: t -> sorted_keys w t x; keys_of_inserted w kv (sort_kvs w t) x

(* Sorting moves members and repeats none, so distinct keys stay distinct. *)
[@@ noextract_to "FSharp"]
let rec sorted_distinct (#num #flt: eqtype) (w: wire num flt)
                        (fs: list (list ch & jval num flt))
  : Lemma (requires distinct (keys_of fs)) (ensures distinct (keys_of (sort_kvs w fs)))
          (decreases fs) =
  match fs with
  | [] -> ()
  | kv :: t ->
      sorted_distinct w t;
      sorted_keys w t (fst kv);
      inserted_distinct w kv (sort_kvs w t)

(* The converse of `first_dup_none`: distinct names carry no first duplicate. *)
[@@ noextract_to "FSharp"]
let rec distinct_no_first_dup (seen names: list (list ch))
  : Lemma (requires distinct names /\ (forall (x: list ch). mem x names ==> not (mem x seen)))
          (ensures None? (first_dup_go seen names)) (decreases names) =
  match names with
  | [] -> ()
  | n :: rest -> distinct_no_first_dup (n :: seen) rest

(* A cell's JSON is a scalar, and normalisation moves only object members. *)
[@@ noextract_to "FSharp"]
let rec normalise_values (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                         (ty: column_type) (cs: list (cell num flt))
  : Lemma (ensures normalise_items w (values_json h ty cs) == values_json h ty cs)
          (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: t -> normalise_values w h ty t

[@@ noextract_to "FSharp"]
let rec normalise_validity (#num #flt: eqtype) (w: wire num flt) (cs: list (cell num flt))
  : Lemma (ensures normalise_items w (validity_json #num #flt cs) == validity_json cs)
          (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: t -> normalise_validity w t

#push-options "--fuel 3 --ifuel 2"

[@@ noextract_to "FSharp"]
let column_parts_of_normalised (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                               (c: column num flt)
  : Lemma (ensures column_parts (normalise w (column_json h c)) == column_parts (column_json h c)) =
  let fs : list (list ch & jval num flt) =
    [ (values_key, JArr (values_json h c.ctype c.cells));
      (validity_key, JArr (validity_json c.cells)) ] in
  keys_differ ();
  find_in_normalised w values_key fs;
  find_in_normalised w validity_key fs;
  normalise_values w h c.ctype c.cells;
  normalise_validity w c.cells

[@@ noextract_to "FSharp"]
let rec decode_schema_of_normalised (#num #flt: eqtype) (w: wire num flt)
                                    (s: list (list ch & column_type))
  : Lemma (ensures decode_schema_items (normalise_items w (schema_json_items #num #flt s))
                   == Good s)
          (decreases s) =
  match s with
  | [] -> ()
  | (n, ty) :: t ->
      let fs : list (list ch & jval num flt) =
        [ (name_key, JStr n); (type_key, JStr (tag ty)) ] in
      keys_differ ();
      find_in_normalised w name_key fs;
      find_in_normalised w type_key fs;
      of_tag_inverts_tag ty;
      decode_schema_of_normalised #num #flt w t

#pop-options

[@@ noextract_to "FSharp"]
let decode_column_of_normalised (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                                (s: list (list ch & column_type)) (cs: list (column num flt))
                                (n: list ch) (ty: column_type)
  : Lemma (requires distinct (schema_names s))
          (ensures decode_column h (normalise w (JObj (columns_json h s cs))) n ty
                   == decode_column h (JObj (columns_json h s cs)) n ty) =
  columns_json_keys h s cs;
  find_in_normalised w n (columns_json h s cs);
  find_in_columns_json h n s cs;
  column_parts_of_normalised w h (column_or_placeholder n cs)

[@@ noextract_to "FSharp"]
let rec decode_columns_of_normalised (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                                     (s: list (list ch & column_type))
                                     (cs: list (column num flt))
                                     (rest: list (list ch & column_type))
  : Lemma (requires distinct (schema_names s))
          (ensures decode_columns h (normalise w (JObj (columns_json h s cs))) rest
                   == decode_columns h (JObj (columns_json h s cs)) rest)
          (decreases rest) =
  match rest with
  | [] -> ()
  | (n, ty) :: t ->
      decode_column_of_normalised w h s cs n ty;
      decode_columns_of_normalised w h s cs t

(* The three members `decodeJson` asks the root for, in the sorted document: the schema and the
   column map are there, normalised, and there is no `ref`. *)
#push-options "--fuel 3 --ifuel 2"

[@@ noextract_to "FSharp"]
let root_members_of_normalised (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                               (t: table num flt)
  : Lemma (ensures (let el = normalise w (encode_json h (Embedded t)) in
                    try_prop schema_key el
                    == Some (JArr (normalise_items w (schema_json_items t.schema))) /\
                    None? (try_prop ref_key el) /\
                    get_field columns_key el
                    == Good (normalise w (JObj (columns_json h t.schema t.columns))))) =
  let fs : list (list ch & jval num flt) =
    [ (schema_key, JArr (schema_json_items t.schema));
      (columns_key, JObj (columns_json h t.schema t.columns)) ] in
  keys_differ ();
  find_in_normalised w schema_key fs;
  find_in_normalised w ref_key fs;
  find_in_normalised w columns_key fs

(* The `ref` source likewise — two members, read by name. *)
let ref_round_trip_through_normalise (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                                     (r: list ch)
  : Lemma (ensures decode_json h (normalise w (encode_json h (Ref #num #flt r))) == Good (Ref r)) =
  let fs : list (list ch & jval num flt) = [ (schema_key, JArr []); (ref_key, JStr r) ] in
  keys_differ ();
  find_in_normalised w schema_key fs;
  find_in_normalised w ref_key fs

#pop-options

(* The sorted column map still names no column twice. *)
[@@ noextract_to "FSharp"]
let unique_keys_of_normalised (#num #flt: eqtype) (w: wire num flt)
                              (cols: list (list ch & jval num flt))
  : Lemma (requires distinct (keys_of cols))
          (ensures unique_column_keys (normalise w (JObj cols)) == Good (normalise w (JObj cols))) =
  sorted_distinct w cols;
  normalise_keeps_keys w (sort_kvs w cols);
  distinct_no_first_dup [] (keys_of (sort_kvs w cols))

(* ---- THEOREM 2, UP TO MEMBER ORDER ----

   The round trip survives `WireCanon.normalise`: decode the encoding with every object's members
   sorted into canonical key order — schema entries, the column map, each column's two arrays —
   and the answer is the one theorem 2 gives. For EVERY comparator; no premise about the key
   order is needed, because every member is read by name and `validate` made the names distinct. *)
let round_trip_through_normalise (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                                 (t: table num flt)
  : Lemma (requires host_ok h /\ validate h t == Good ())
          (ensures decode_json h (normalise w (encode_json h (Embedded t)))
                   == Good (Embedded (normal_table h t))) =
  let s = t.schema in
  let cs = t.columns in
  let cols = columns_json h s cs in
  validate_good h t;
  first_dup_none [] (schema_names s);
  root_members_of_normalised w h t;
  decode_schema_of_normalised #num #flt w s;
  columns_json_keys h s cs;
  unique_keys_of_normalised w cols;
  decode_columns_of_normalised w h s cs s;
  validated_entries_ok h cs s;
  decode_columns_inverts h s cs s;
  encode_image_revalidates h t;
  decode_json_embedded h (normalise w (encode_json h (Embedded t)))
    (JArr (normalise_items w (schema_json_items s))) (normalise w (JObj cols)) s
    (normal_columns h s cs)

(* ---- THEOREM 2 AT THE STRING, on `WireCanon`'s canonical subset ----

   Render the encoding canonically, read the bytes back, decode: the table's normal form. The
   first premise is `WireCanon`'s (the host's numeral reader inverts its numeral layout); the last
   is the boundary this section's header describes, and is NOT implied by `validate`. *)
let string_round_trip (#num #flt: eqtype) (w: wire num flt) (h: host num flt)
                      (t: table num flt)
  : Lemma (requires tok_read_ok w /\ host_ok h /\ validate h t == Good () /\
                    canonical w (encode_json h (Embedded t)))
          (ensures (match read w (render w (encode_json h (Embedded t))) with
                    | Ok (v, rest) ->
                        Nil? rest /\ decode_json h v == Good (Embedded (normal_table h t))
                    | Error _ -> False)) =
  read_render w (encode_json h (Embedded t));
  round_trip_through_normalise w h t

(* A `ref` source carries no float, so it is canonical on every wire and needs no such premise. *)
let ref_string_round_trip (#num #flt: eqtype) (w: wire num flt) (h: host num flt) (r: list ch)
  : Lemma (requires tok_read_ok w)
          (ensures (match read w (render w (encode_json h (Ref #num #flt r))) with
                    | Ok (v, rest) -> Nil? rest /\ decode_json h v == Good (Ref r)
                    | Error _ -> False)) =
  assert_norm (canonical w (encode_json h (Ref #num #flt r)));
  read_render w (encode_json h (Ref #num #flt r));
  ref_round_trip_through_normalise w h r

(* THE BOUNDARY, exhibited. Where the wire lays the absent slot's `0.0` out with no `.` and no
   `E` — which the shipped layout does: it is `0` — a float column holding ONE `Null` is a table
   `validate` accepts whose encoding is outside `canonical`, so `string_round_trip` says nothing
   about it. *)
[@@ noextract_to "FSharp"]
let a_null_in_a_float_column_is_outside_canonical (#num #flt: eqtype) (w: wire num flt)
                                                  (h: host num flt) (n: list ch)
  : Lemma (requires not (float_canonical w h.zero_float))
          (ensures (let t = single_column_table #num #flt n FloatType [Null] in
                    validate h t == Good () /\
                    not (canonical w (encode_json h (Embedded t))))) =
  let t = single_column_table #num #flt n FloatType [Null] in
  assert_norm (canonical w (encode_json h (Embedded t)) == float_canonical w h.zero_float)

(* What the gap needs, for one cell: a float column reads the INTEGER token a whole-valued float
   renders as back to the same float, wherever the host's `float` of that integer is that float.
   (It is not, for `-0.0`: the token is `0`, the integer is `0`, and `float 0` is `+0.0` — so at
   the string a `Float -0.0` cell comes back `Float 0.0`. Equal under F#'s `=`, a different bit
   pattern.) *)
let float_column_reads_a_whole_token (#num #flt: eqtype) (h: host num flt) (cn: list ch)
                                     (i: num) (f: flt)
  : Lemma (requires h.to_float i == f)
          (ensures decode_cell h cn FloatType (JInt i) == decode_cell h cn FloatType (JFloat f)) = ()

(* ======================================================================================
   10. THE SCHEMA ENTRY AS A FIELD (Phases 427 and 428).

   Since Phase 427 a schema entry is a `Field`: its name and type, and the metadata that says what
   the column MEANS — an optional unit (`UnitOfMeasure`, Phase 426's value; `proofs/Unit.fst` is
   its model), an optional label, an optional description, and an extension map of namespaced keys
   to strings a host preserves verbatim. `ColumnCodec.fieldJson` writes the entry with each stated
   member after `name` and `type`, and `decodeField` reads them back — parsing the unit's text and
   REFUSING a text the kit cannot parse, holding the three text members to strings, and the
   extension object to string members. `Table.validate` reads a field's name and type and nothing
   else, so the table model of sections 1 to 9 — `table`, `validate`, `encode_json`, `decode_json`
   and every theorem over them — stands UNCHANGED as the model of the entry's name-and-type half,
   and this section is the metadata layer over it:

     - `field`, `field_create`, the `with_*` builders and `has_metadata`, clause for clause with
       `Field.fs`. The extension map is held as a key-unique association list, in whatever order it
       arrived: production holds a `Map<string, string>` (key order), and the two are one map.
     - `field_json` / `decode_field` clause for clause with `ColumnCodec.fieldJson` / `decodeField`;
       `encode_json_f` / `decode_json_f` are `encodeJson` / `decodeJson` as Phase 427 left them, the
       schema read as fields and the columns written and read by the entries' names and types.
     - THE UNIT'S TEXT crosses between this module's alphabet (`ch`, the canonical encoder's) and
       `Unit.fst`'s (`uch`) through `ch_of_uch` / `uch_of_ch`, which are inverse on every character
       a canonical unit's text can carry (`uch_ch_inverse`, `unit_text_inverse`).

   THE THEOREMS, restated over fields:
     - `field_json_plain` / `encode_json_f_plain`: an entry with no metadata encodes EXACTLY as the
       `(name, type)` entry did — the document is byte for byte the one section 4 writes.
     - `decode_field_inverts`: for a well-formed field (its unit canonical, its extension keys
       distinct) `decode_field (field_json f) == Good f` — the metadata survives encode then decode,
       and the unit survives because `Unit.parse_render` says its text reads back to it.
     - `round_trip_f`: for every table whose stripped form `validate` accepts and whose fields are
       well-formed, `decode_json_f (encode_json_f (Embedded_f t))` is `Good (Embedded_f (normal_table_f t))`
       — the columns in the normal form section 6 defines, EVERY FIELD'S METADATA intact.
     - `decode_image_f_is_valid`: whatever `decode_json_f` answers `Embedded_f t` for is a table
       `validate` accepts, as before.
     - `decode_field_entry`: a field decode that answers is the entry decode of section 5 with
       metadata on top — the name and type it reads are the ones `decode_schema_entry` reads.

   The timestamp unit inside `ColumnType` (Phase 422) reaches this section through `tag` and
   `of_tag`, which Phase 430 gave their four timestamp spellings; nothing here reads it otherwise.
   ====================================================================================== *)

(* ---- the member names, in `WireCanon`'s alphabet, as `name_key` and `type_key` are above ---- *)

let unit_key : list ch = [CLu; CPlain "n"; CPlain "i"; CPlain "t"]

let label_key : list ch = [CPlain "l"; CHexCh HDa; CHexCh HDb; CHexCh HDe; CPlain "l"]

let description_key : list ch =
  [CHexCh HDd; CHexCh HDe; CPlain "s"; CHexCh HDc; CPlain "r"; CPlain "i"; CPlain "p"; CPlain "t";
   CPlain "i"; CPlain "o"; CPlain "n"]

let ext_key : list ch = [CHexCh HDe; CPlain "x"; CPlain "t"]

(* ---- the unit's text, between the two alphabets ---- *)

let ch_of_uch (c: Unit.uch) : Tot ch =
  match c with
  | Unit.La -> CHexCh HDa
  | Unit.Lb -> CHexCh HDb
  | Unit.Lc -> CHexCh HDc
  | Unit.Ld -> CHexCh HDd
  | Unit.Le -> CHexCh HDe
  | Unit.Lf -> CHexCh HDf
  | Unit.Lg -> CPlain "g"
  | Unit.Lh -> CPlain "h"
  | Unit.Li -> CPlain "i"
  | Unit.Lj -> CPlain "j"
  | Unit.Lk -> CPlain "k"
  | Unit.Ll -> CPlain "l"
  | Unit.Lm -> CPlain "m"
  | Unit.Ln -> CPlain "n"
  | Unit.Lo -> CPlain "o"
  | Unit.Lp -> CPlain "p"
  | Unit.Lq -> CPlain "q"
  | Unit.Lr -> CPlain "r"
  | Unit.Ls -> CPlain "s"
  | Unit.Lt -> CPlain "t"
  | Unit.Lu -> CLu
  | Unit.Lv -> CPlain "v"
  | Unit.Lw -> CPlain "w"
  | Unit.Lx -> CPlain "x"
  | Unit.Ly -> CPlain "y"
  | Unit.Lz -> CPlain "z"
  | Unit.UA -> CPlain "A"
  | Unit.UB -> CPlain "B"
  | Unit.UC -> CPlain "C"
  | Unit.UD -> CPlain "D"
  | Unit.UE -> CUpE
  | Unit.UF -> CPlain "F"
  | Unit.UG -> CPlain "G"
  | Unit.UH -> CPlain "H"
  | Unit.UI -> CPlain "I"
  | Unit.UJ -> CPlain "J"
  | Unit.UK -> CPlain "K"
  | Unit.UL -> CPlain "L"
  | Unit.UM -> CPlain "M"
  | Unit.UN -> CPlain "N"
  | Unit.UO -> CPlain "O"
  | Unit.UP -> CPlain "P"
  | Unit.UQ -> CPlain "Q"
  | Unit.UR -> CPlain "R"
  | Unit.US -> CPlain "S"
  | Unit.UT -> CPlain "T"
  | Unit.UU -> CPlain "U"
  | Unit.UV -> CPlain "V"
  | Unit.UW -> CPlain "W"
  | Unit.UX -> CPlain "X"
  | Unit.UY -> CPlain "Y"
  | Unit.UZ -> CPlain "Z"
  | Unit.D0 -> CHexCh HD0
  | Unit.D1 -> CHexCh HD1
  | Unit.D2 -> CHexCh HD2
  | Unit.D3 -> CHexCh HD3
  | Unit.D4 -> CHexCh HD4
  | Unit.D5 -> CHexCh HD5
  | Unit.D6 -> CHexCh HD6
  | Unit.D7 -> CHexCh HD7
  | Unit.D8 -> CHexCh HD8
  | Unit.D9 -> CHexCh HD9
  | Unit.Dot -> CDot
  | Unit.Slash -> CPlain "/"
  | Unit.LPar -> CPlain "("
  | Unit.RPar -> CPlain ")"
  | Unit.LBr -> CLBrack
  | Unit.RBr -> CRBrack
  | Unit.LCur -> CLBrace
  | Unit.RCur -> CRBrace
  | Unit.Pct -> CPlain "%"
  | Unit.Under -> CPlain "_"
  | Unit.Apos -> CPlain "'"
  | Unit.Minus -> CMinus
  | Unit.Plus -> CPlus
  | Unit.Star -> CPlain "*"
  | Unit.Caret -> CPlain "^"
  | Unit.Other -> CPlain "?"

let uch_of_plain (s: string) : Tot Unit.uch =
  if s = "g" then Unit.Lg
  else if s = "h" then Unit.Lh
  else if s = "i" then Unit.Li
  else if s = "j" then Unit.Lj
  else if s = "k" then Unit.Lk
  else if s = "l" then Unit.Ll
  else if s = "m" then Unit.Lm
  else if s = "n" then Unit.Ln
  else if s = "o" then Unit.Lo
  else if s = "p" then Unit.Lp
  else if s = "q" then Unit.Lq
  else if s = "r" then Unit.Lr
  else if s = "s" then Unit.Ls
  else if s = "t" then Unit.Lt
  else if s = "v" then Unit.Lv
  else if s = "w" then Unit.Lw
  else if s = "x" then Unit.Lx
  else if s = "y" then Unit.Ly
  else if s = "z" then Unit.Lz
  else if s = "A" then Unit.UA
  else if s = "B" then Unit.UB
  else if s = "C" then Unit.UC
  else if s = "D" then Unit.UD
  else if s = "F" then Unit.UF
  else if s = "G" then Unit.UG
  else if s = "H" then Unit.UH
  else if s = "I" then Unit.UI
  else if s = "J" then Unit.UJ
  else if s = "K" then Unit.UK
  else if s = "L" then Unit.UL
  else if s = "M" then Unit.UM
  else if s = "N" then Unit.UN
  else if s = "O" then Unit.UO
  else if s = "P" then Unit.UP
  else if s = "Q" then Unit.UQ
  else if s = "R" then Unit.UR
  else if s = "S" then Unit.US
  else if s = "T" then Unit.UT
  else if s = "U" then Unit.UU
  else if s = "V" then Unit.UV
  else if s = "W" then Unit.UW
  else if s = "X" then Unit.UX
  else if s = "Y" then Unit.UY
  else if s = "Z" then Unit.UZ
  else if s = "/" then Unit.Slash
  else if s = "(" then Unit.LPar
  else if s = ")" then Unit.RPar
  else if s = "%" then Unit.Pct
  else if s = "_" then Unit.Under
  else if s = "'" then Unit.Apos
  else if s = "*" then Unit.Star
  else if s = "^" then Unit.Caret
  else Unit.Other

let uch_of_ch (c: ch) : Tot Unit.uch =
  match c with
  | CHexCh d -> (match d with
      HD0 -> Unit.D0 | HD1 -> Unit.D1 | HD2 -> Unit.D2 | HD3 -> Unit.D3 | HD4 -> Unit.D4 | HD5 -> Unit.D5 | HD6 -> Unit.D6 | HD7 -> Unit.D7 | HD8 -> Unit.D8 | HD9 -> Unit.D9 | HDa -> Unit.La | HDb -> Unit.Lb | HDc -> Unit.Lc | HDd -> Unit.Ld | HDe -> Unit.Le | HDf -> Unit.Lf)
  | CLu -> Unit.Lu | CUpE -> Unit.UE | CDot -> Unit.Dot | CMinus -> Unit.Minus | CPlus -> Unit.Plus
  | CLBrack -> Unit.LBr | CRBrack -> Unit.RBr | CLBrace -> Unit.LCur | CRBrace -> Unit.RCur
  | CPlain s -> uch_of_plain s
  | _ -> Unit.Other

[@@ noextract_to "FSharp"]
let uch_ch_inverse (c: Unit.uch) : Lemma (requires c <> Unit.Other) (ensures uch_of_ch (ch_of_uch c) == c) =
  match c with
  | Unit.La -> assert_norm (uch_of_ch (ch_of_uch Unit.La) == Unit.La)
  | Unit.Lb -> assert_norm (uch_of_ch (ch_of_uch Unit.Lb) == Unit.Lb)
  | Unit.Lc -> assert_norm (uch_of_ch (ch_of_uch Unit.Lc) == Unit.Lc)
  | Unit.Ld -> assert_norm (uch_of_ch (ch_of_uch Unit.Ld) == Unit.Ld)
  | Unit.Le -> assert_norm (uch_of_ch (ch_of_uch Unit.Le) == Unit.Le)
  | Unit.Lf -> assert_norm (uch_of_ch (ch_of_uch Unit.Lf) == Unit.Lf)
  | Unit.Lg -> assert_norm (uch_of_ch (ch_of_uch Unit.Lg) == Unit.Lg)
  | Unit.Lh -> assert_norm (uch_of_ch (ch_of_uch Unit.Lh) == Unit.Lh)
  | Unit.Li -> assert_norm (uch_of_ch (ch_of_uch Unit.Li) == Unit.Li)
  | Unit.Lj -> assert_norm (uch_of_ch (ch_of_uch Unit.Lj) == Unit.Lj)
  | Unit.Lk -> assert_norm (uch_of_ch (ch_of_uch Unit.Lk) == Unit.Lk)
  | Unit.Ll -> assert_norm (uch_of_ch (ch_of_uch Unit.Ll) == Unit.Ll)
  | Unit.Lm -> assert_norm (uch_of_ch (ch_of_uch Unit.Lm) == Unit.Lm)
  | Unit.Ln -> assert_norm (uch_of_ch (ch_of_uch Unit.Ln) == Unit.Ln)
  | Unit.Lo -> assert_norm (uch_of_ch (ch_of_uch Unit.Lo) == Unit.Lo)
  | Unit.Lp -> assert_norm (uch_of_ch (ch_of_uch Unit.Lp) == Unit.Lp)
  | Unit.Lq -> assert_norm (uch_of_ch (ch_of_uch Unit.Lq) == Unit.Lq)
  | Unit.Lr -> assert_norm (uch_of_ch (ch_of_uch Unit.Lr) == Unit.Lr)
  | Unit.Ls -> assert_norm (uch_of_ch (ch_of_uch Unit.Ls) == Unit.Ls)
  | Unit.Lt -> assert_norm (uch_of_ch (ch_of_uch Unit.Lt) == Unit.Lt)
  | Unit.Lu -> assert_norm (uch_of_ch (ch_of_uch Unit.Lu) == Unit.Lu)
  | Unit.Lv -> assert_norm (uch_of_ch (ch_of_uch Unit.Lv) == Unit.Lv)
  | Unit.Lw -> assert_norm (uch_of_ch (ch_of_uch Unit.Lw) == Unit.Lw)
  | Unit.Lx -> assert_norm (uch_of_ch (ch_of_uch Unit.Lx) == Unit.Lx)
  | Unit.Ly -> assert_norm (uch_of_ch (ch_of_uch Unit.Ly) == Unit.Ly)
  | Unit.Lz -> assert_norm (uch_of_ch (ch_of_uch Unit.Lz) == Unit.Lz)
  | Unit.UA -> assert_norm (uch_of_ch (ch_of_uch Unit.UA) == Unit.UA)
  | Unit.UB -> assert_norm (uch_of_ch (ch_of_uch Unit.UB) == Unit.UB)
  | Unit.UC -> assert_norm (uch_of_ch (ch_of_uch Unit.UC) == Unit.UC)
  | Unit.UD -> assert_norm (uch_of_ch (ch_of_uch Unit.UD) == Unit.UD)
  | Unit.UE -> assert_norm (uch_of_ch (ch_of_uch Unit.UE) == Unit.UE)
  | Unit.UF -> assert_norm (uch_of_ch (ch_of_uch Unit.UF) == Unit.UF)
  | Unit.UG -> assert_norm (uch_of_ch (ch_of_uch Unit.UG) == Unit.UG)
  | Unit.UH -> assert_norm (uch_of_ch (ch_of_uch Unit.UH) == Unit.UH)
  | Unit.UI -> assert_norm (uch_of_ch (ch_of_uch Unit.UI) == Unit.UI)
  | Unit.UJ -> assert_norm (uch_of_ch (ch_of_uch Unit.UJ) == Unit.UJ)
  | Unit.UK -> assert_norm (uch_of_ch (ch_of_uch Unit.UK) == Unit.UK)
  | Unit.UL -> assert_norm (uch_of_ch (ch_of_uch Unit.UL) == Unit.UL)
  | Unit.UM -> assert_norm (uch_of_ch (ch_of_uch Unit.UM) == Unit.UM)
  | Unit.UN -> assert_norm (uch_of_ch (ch_of_uch Unit.UN) == Unit.UN)
  | Unit.UO -> assert_norm (uch_of_ch (ch_of_uch Unit.UO) == Unit.UO)
  | Unit.UP -> assert_norm (uch_of_ch (ch_of_uch Unit.UP) == Unit.UP)
  | Unit.UQ -> assert_norm (uch_of_ch (ch_of_uch Unit.UQ) == Unit.UQ)
  | Unit.UR -> assert_norm (uch_of_ch (ch_of_uch Unit.UR) == Unit.UR)
  | Unit.US -> assert_norm (uch_of_ch (ch_of_uch Unit.US) == Unit.US)
  | Unit.UT -> assert_norm (uch_of_ch (ch_of_uch Unit.UT) == Unit.UT)
  | Unit.UU -> assert_norm (uch_of_ch (ch_of_uch Unit.UU) == Unit.UU)
  | Unit.UV -> assert_norm (uch_of_ch (ch_of_uch Unit.UV) == Unit.UV)
  | Unit.UW -> assert_norm (uch_of_ch (ch_of_uch Unit.UW) == Unit.UW)
  | Unit.UX -> assert_norm (uch_of_ch (ch_of_uch Unit.UX) == Unit.UX)
  | Unit.UY -> assert_norm (uch_of_ch (ch_of_uch Unit.UY) == Unit.UY)
  | Unit.UZ -> assert_norm (uch_of_ch (ch_of_uch Unit.UZ) == Unit.UZ)
  | Unit.D0 -> assert_norm (uch_of_ch (ch_of_uch Unit.D0) == Unit.D0)
  | Unit.D1 -> assert_norm (uch_of_ch (ch_of_uch Unit.D1) == Unit.D1)
  | Unit.D2 -> assert_norm (uch_of_ch (ch_of_uch Unit.D2) == Unit.D2)
  | Unit.D3 -> assert_norm (uch_of_ch (ch_of_uch Unit.D3) == Unit.D3)
  | Unit.D4 -> assert_norm (uch_of_ch (ch_of_uch Unit.D4) == Unit.D4)
  | Unit.D5 -> assert_norm (uch_of_ch (ch_of_uch Unit.D5) == Unit.D5)
  | Unit.D6 -> assert_norm (uch_of_ch (ch_of_uch Unit.D6) == Unit.D6)
  | Unit.D7 -> assert_norm (uch_of_ch (ch_of_uch Unit.D7) == Unit.D7)
  | Unit.D8 -> assert_norm (uch_of_ch (ch_of_uch Unit.D8) == Unit.D8)
  | Unit.D9 -> assert_norm (uch_of_ch (ch_of_uch Unit.D9) == Unit.D9)
  | Unit.Dot -> assert_norm (uch_of_ch (ch_of_uch Unit.Dot) == Unit.Dot)
  | Unit.Slash -> assert_norm (uch_of_ch (ch_of_uch Unit.Slash) == Unit.Slash)
  | Unit.LPar -> assert_norm (uch_of_ch (ch_of_uch Unit.LPar) == Unit.LPar)
  | Unit.RPar -> assert_norm (uch_of_ch (ch_of_uch Unit.RPar) == Unit.RPar)
  | Unit.LBr -> assert_norm (uch_of_ch (ch_of_uch Unit.LBr) == Unit.LBr)
  | Unit.RBr -> assert_norm (uch_of_ch (ch_of_uch Unit.RBr) == Unit.RBr)
  | Unit.LCur -> assert_norm (uch_of_ch (ch_of_uch Unit.LCur) == Unit.LCur)
  | Unit.RCur -> assert_norm (uch_of_ch (ch_of_uch Unit.RCur) == Unit.RCur)
  | Unit.Pct -> assert_norm (uch_of_ch (ch_of_uch Unit.Pct) == Unit.Pct)
  | Unit.Under -> assert_norm (uch_of_ch (ch_of_uch Unit.Under) == Unit.Under)
  | Unit.Apos -> assert_norm (uch_of_ch (ch_of_uch Unit.Apos) == Unit.Apos)
  | Unit.Minus -> assert_norm (uch_of_ch (ch_of_uch Unit.Minus) == Unit.Minus)
  | Unit.Plus -> assert_norm (uch_of_ch (ch_of_uch Unit.Plus) == Unit.Plus)
  | Unit.Star -> assert_norm (uch_of_ch (ch_of_uch Unit.Star) == Unit.Star)
  | Unit.Caret -> assert_norm (uch_of_ch (ch_of_uch Unit.Caret) == Unit.Caret)
  | Unit.Other -> ()

let rec unit_text_of (t: Unit.text) : Tot (list ch) =
  match t with
  | [] -> []
  | c :: r -> ch_of_uch c :: unit_text_of r

let rec unit_text_to (s: list ch) : Tot Unit.text =
  match s with
  | [] -> []
  | c :: r -> uch_of_ch c :: unit_text_to r

[@@ noextract_to "FSharp"]
let rec unit_text_inverse (t: Unit.text)
  : Lemma (requires Unit.no_other t) (ensures unit_text_to (unit_text_of t) == t) =
  match t with
  | [] -> ()
  | c :: r -> uch_ch_inverse c; unit_text_inverse r

(* ---- the field (F#: `Field.fs`) ---- *)

(* F#: `Field` — the internal record, one member per metadata member; `Map<string, string>` as a
   key-unique association list. *)
type field = {
  fname: list ch;
  fty: column_type;
  funit: option Unit.uom;
  flabel: option (list ch);
  fdesc: option (list ch);
  fext: list (list ch & list ch);
}

(* F#: `Field.create` — a field of the name and type, no metadata: the entry `(name, ty)` was. *)
let field_create (n: list ch) (ty: column_type) : Tot field =
  { fname = n; fty = ty; funit = None; flabel = None; fdesc = None; fext = [] }

(* F#: `Map.add key value` on the extension map — replace the key's value where it is held, else
   add the member. *)
let rec ext_add (k v: list ch) (m: list (list ch & list ch)) : Tot (list (list ch & list ch)) =
  match m with
  | [] -> [(k, v)]
  | (k', v') :: t -> if k' = k then (k, v) :: t else (k', v') :: ext_add k v t

(* F#: `Field.withUnit` / `withLabel` / `withDescription` / `withExt`. *)
let with_unit (u: Unit.uom) (f: field) : Tot field = { f with funit = Some u }
let with_label (l: list ch) (f: field) : Tot field = { f with flabel = Some l }
let with_description (d: list ch) (f: field) : Tot field = { f with fdesc = Some d }
let with_ext (k v: list ch) (f: field) : Tot field = { f with fext = ext_add k v f.fext }

(* F#: `Field.hasMetadata`. *)
let has_metadata (f: field) : Tot bool =
  Some? f.funit || Some? f.flabel || Some? f.fdesc || Cons? f.fext

(* F#: `Schema = Field list`, and the entry a field is read as by `Table.validate` and the column
   walks: its name and type. *)
let entry_of (f: field) : Tot (list ch & column_type) = (f.fname, f.fty)

let rec entries (fs: list field) : Tot (list (list ch & column_type)) =
  match fs with
  | [] -> []
  | f :: t -> entry_of f :: entries t

(* F#: `Table` since Phase 427 — the schema a field list. `strip` is the table section 1 models. *)
type table_f (num flt: eqtype) = {
  fschema: list field;
  fcolumns: list (column num flt);
}

type data_source_f (num flt: eqtype) =
  | Embedded_f : t:table_f num flt -> data_source_f num flt
  | Ref_f      : r:list ch -> data_source_f num flt

let strip (#num #flt: eqtype) (t: table_f num flt) : Tot (table num flt) =
  { schema = entries t.fschema; columns = t.fcolumns }

(* F#: `Table.validate` since Phase 427 reads a field's name and type: the list model's `validate`
   of the stripped table, clause for clause. *)
let validate_f (#num #flt: eqtype) (h: host num flt) (t: table_f num flt) : Tot (res unit) =
  validate h (strip t)

(* ---- encode (F#: `fieldJson`, `schemaJson`, `encodeJson`) ---- *)

(* F#: `fieldJson`'s `stated` — the member when the value is stated, nothing when it is not. *)
let stated (#num #flt: eqtype) (k: list ch) (v: option (list ch)) : Tot (list (list ch & jval num flt)) =
  match v with
  | Some s -> [(k, JStr s)]
  | None -> []

(* F#: the `Map.toList |> List.map (fun (k, v) -> k, JStr v)` of the `ext` member. *)
let rec ext_json (#num #flt: eqtype) (m: list (list ch & list ch)) : Tot (list (list ch & jval num flt)) =
  match m with
  | [] -> []
  | (k, v) :: t -> (k, JStr v) :: ext_json t

(* The unit member's text: `Unit.render`, in this module's alphabet. *)
let unit_text (u: option Unit.uom) : Tot (option (list ch)) =
  match u with
  | Some u -> Some (unit_text_of (Unit.render u))
  | None -> None

(* F#: `ColumnCodec.fieldJson` — `name` and `type`, then `unit`, `label`, `description` when stated,
   then `ext` when the map is not empty. *)
let field_json (#num #flt: eqtype) (f: field) : Tot (jval num flt) =
  JObj (app [(name_key, JStr f.fname); (type_key, JStr (tag f.fty))]
            (app (stated unit_key (unit_text f.funit))
                 (app (stated label_key f.flabel)
                      (app (stated description_key f.fdesc)
                           (match f.fext with
                            | [] -> []
                            | _ -> [(ext_key, JObj (ext_json f.fext))])))))

(* F#: `schemaJson` since Phase 427 — `List.map fieldJson`. *)
let rec fields_json (#num #flt: eqtype) (fs: list field) : Tot (list (jval num flt)) =
  match fs with
  | [] -> []
  | f :: t -> field_json f :: fields_json t

(* F#: `ColumnCodec.encodeJson` since Phase 427: the schema as fields; the columns one per entry,
   keyed by its name, as section 4 writes them. *)
let encode_json_f (#num #flt: eqtype) (h: host num flt) (src: data_source_f num flt) : Tot (jval num flt) =
  match src with
  | Embedded_f t ->
      JObj [ (schema_key, JArr (fields_json t.fschema));
             (columns_key, JObj (columns_json h (entries t.fschema) t.fcolumns)) ]
  | Ref_f r -> JObj [ (schema_key, JArr []); (ref_key, JStr r) ]

(* ---- decode (F#: `optionalText`, `decodeField`, `decodeSchema`, `decodeJson`) ---- *)

(* F#: `optionalText` — absent is `None`; present and not a string is refused. *)
let optional_text (#num #flt: eqtype) (k: list ch) (el: jval num flt) : Tot (res (option (list ch))) =
  match try_prop k el with
  | None -> Good None
  | Some (JStr s) -> Good (Some s)
  | Some _ -> Bad MalformedShape

(* F#: `decodeField`'s `go` over the `ext` object — every member a string, each added through
   `withExt` in document order; a member of another kind is refused. *)
let rec decode_ext (#num #flt: eqtype) (f: field) (ms: list (list ch & jval num flt)) : Tot (res field) (decreases ms) =
  match ms with
  | [] -> Good f
  | (k, v) :: rest ->
      (match v with
       | JStr s -> decode_ext (with_ext k s f) rest
       | _ -> Bad MalformedShape)

(* F#: `decodeField` after the unit — `label`, `description`, then `ext`. *)
let decode_field_tail (#num #flt: eqtype) (el: jval num flt) (f: field) : Tot (res field) =
  match optional_text label_key el with
  | Bad e -> Bad e
  | Good l ->
      let f = (match l with Some l -> with_label l f | None -> f) in
      (match optional_text description_key el with
       | Bad e -> Bad e
       | Good d ->
           let f = (match d with Some d -> with_description d f | None -> f) in
           (match try_prop ext_key el with
            | None -> Good f
            | Some (JObj ms) -> decode_ext f ms
            | Some _ -> Bad MalformedShape))

(* F#: `decodeField` — `name` and `type` as `decodeSchemaEntry` read them, then `unit` through
   `Unit.parse` (a text the kit cannot parse is refused), then the rest. A member this codec does
   not know is read past. *)
let decode_field (#num #flt: eqtype) (el: jval num flt) : Tot (res field) =
  match decode_schema_entry el with
  | Bad e -> Bad e
  | Good (n, ty) ->
      let f0 = field_create n ty in
      (match optional_text unit_key el with
       | Bad e -> Bad e
       | Good None -> decode_field_tail el f0
       | Good (Some text) ->
           (match Unit.parse (unit_text_to text) with
            | Unit.Ok u -> decode_field_tail el (with_unit u f0)
            | Unit.Refused _ -> Bad MalformedShape))

(* F#: `decodeSchema`'s `go` since Phase 427 — see the header on the accumulate-and-reverse loops. *)
let rec decode_fields (#num #flt: eqtype) (xs: list (jval num flt)) : Tot (res (list field)) (decreases xs) =
  match xs with
  | [] -> Good []
  | x :: rest ->
      (match decode_field x with
       | Bad e -> Bad e
       | Good f ->
           (match decode_fields rest with
            | Bad e -> Bad e
            | Good fs -> Good (f :: fs)))

let decode_schema_f (#num #flt: eqtype) (el: jval num flt) : Tot (res (list field)) =
  match as_arr el with
  | Bad e -> Bad e
  | Good xs -> decode_fields xs

(* F#: `ColumnCodec.decodeJson` since Phase 427 — section 5's `decode_json` with the schema read as
   fields; the columns are decoded over the fields' names and types, and the table built carries
   the fields. *)
let decode_json_f (#num #flt: eqtype) (h: host num flt) (el: jval num flt) : Tot (res (data_source_f num flt)) =
  let schema_r : res (option (list field)) =
    (match try_prop schema_key el with
     | Some schema_el ->
         (match decode_schema_f schema_el with
          | Bad e -> Bad e
          | Good fs -> Good (Some fs))
     | None -> Good None) in
  match schema_r with
  | Bad e -> Bad e
  | Good schema_opt ->
      (match try_prop ref_key el with
       | Some ref_el ->
           (match as_str ref_el with
            | Bad e -> Bad e
            | Good r -> Good (Ref_f r))
       | None ->
           (match get_field columns_key el with
            | Bad e -> Bad e
            | Good columns_el ->
                (match unique_column_keys columns_el with
                 | Bad e -> Bad e
                 | Good columns_obj ->
                     (match schema_opt with
                      | None -> Bad OutOfModel
                      | Some fs ->
                          (match decode_columns h columns_obj (entries fs) with
                           | Bad e -> Bad e
                           | Good cs ->
                               let t : table_f num flt = { fschema = fs; fcolumns = cs } in
                               (match validate_f h t with
                                | Bad e -> Bad e
                                | Good _ -> Good (Embedded_f t)))))))

(* The normal form, over fields: the columns of section 6's, the fields as they were. *)
let normal_table_f (#num #flt: eqtype) (h: host num flt) (t: table_f num flt) : Tot (table_f num flt) =
  { fschema = t.fschema; fcolumns = normal_columns h (entries t.fschema) t.fcolumns }

(* ---- well-formedness: what production's field satisfies by construction ---- *)

let rec ext_keys (m: list (list ch & list ch)) : Tot (list (list ch)) =
  match m with
  | [] -> []
  | (k, _) :: t -> k :: ext_keys t

let rec ext_distinct (m: list (list ch & list ch)) : Tot bool =
  match m with
  | [] -> true
  | (k, _) :: t -> not (mem k (ext_keys t)) && ext_distinct t

(* A unit production holds is canonical; a map's keys are distinct. *)
let field_wf (f: field) : Tot bool =
  (match f.funit with None -> true | Some u -> Unit.canonical u) && ext_distinct f.fext

let rec fields_wf (fs: list field) : Tot bool =
  match fs with
  | [] -> true
  | f :: t -> field_wf f && fields_wf t

let rec all_plain (fs: list field) : Tot bool =
  match fs with
  | [] -> true
  | f :: t -> not (has_metadata f) && all_plain t

(* ---- THEOREM: an entry without metadata encodes exactly as before ---- *)

[@@ noextract_to "FSharp"]
let field_json_plain (#num #flt: eqtype) (f: field)
  : Lemma (requires not (has_metadata f))
          (ensures field_json #num #flt f == JObj [(name_key, JStr f.fname); (type_key, JStr (tag f.fty))]) = ()

[@@ noextract_to "FSharp"]
let rec fields_json_plain (#num #flt: eqtype) (fs: list field)
  : Lemma (requires all_plain fs) (ensures fields_json #num #flt fs == schema_json_items (entries fs)) =
  match fs with
  | [] -> ()
  | f :: t -> field_json_plain #num #flt f; fields_json_plain #num #flt t

[@@ noextract_to "FSharp"]
let encode_json_f_plain (#num #flt: eqtype) (h: host num flt) (t: table_f num flt)
  : Lemma (requires all_plain t.fschema)
          (ensures encode_json_f h (Embedded_f t) == encode_json h (Embedded (strip t))) =
  fields_json_plain #num #flt t.fschema

(* ---- THEOREM: the metadata survives encode then decode ---- *)

(* The six member names of a schema entry are pairwise different — by computation. *)
[@@ noextract_to "FSharp"]
let field_keys_differ ()
  : Lemma (ensures name_key <> type_key /\ name_key <> unit_key /\ name_key <> label_key /\
                   name_key <> description_key /\ name_key <> ext_key /\
                   type_key <> unit_key /\ type_key <> label_key /\ type_key <> description_key /\
                   type_key <> ext_key /\
                   unit_key <> label_key /\ unit_key <> description_key /\ unit_key <> ext_key /\
                   label_key <> description_key /\ label_key <> ext_key /\
                   description_key <> ext_key) =
  assert_norm (name_key <> type_key); assert_norm (name_key <> unit_key);
  assert_norm (name_key <> label_key); assert_norm (name_key <> description_key);
  assert_norm (name_key <> ext_key);
  assert_norm (type_key <> unit_key); assert_norm (type_key <> label_key);
  assert_norm (type_key <> description_key); assert_norm (type_key <> ext_key);
  assert_norm (unit_key <> label_key); assert_norm (unit_key <> description_key);
  assert_norm (unit_key <> ext_key);
  assert_norm (label_key <> description_key); assert_norm (label_key <> ext_key);
  assert_norm (description_key <> ext_key)

(* A lookup skips a stated member of another name, and finds its own. *)
[@@ noextract_to "FSharp"]
let find_kv_stated_other (#num #flt: eqtype) (k k': list ch) (v: option (list ch)) (m: list (list ch & jval num flt))
  : Lemma (requires k <> k') (ensures find_kv k (app (stated k' v) m) == find_kv k m) =
  match v with
  | Some _ -> ()
  | None -> ()

[@@ noextract_to "FSharp"]
let find_kv_stated_self (#num #flt: eqtype) (k: list ch) (v: option (list ch)) (m: list (list ch & jval num flt))
  : Lemma (ensures find_kv k (app (stated k v) m) == (match v with Some s -> Some (JStr s) | None -> find_kv k m)) =
  match v with
  | Some _ -> ()
  | None -> ()

(* The `ext` member, looked up by every other key, is not there. *)
[@@ noextract_to "FSharp"]
let find_kv_ext_other (#num #flt: eqtype) (k: list ch) (m: list (list ch & list ch))
  : Lemma (requires k <> ext_key)
          (ensures find_kv k (match m with | [] -> [] | _ -> [(ext_key, JObj (ext_json #num #flt m))]) == None) =
  match m with
  | [] -> ()
  | _ -> ()

(* Adding a fresh key appends it. *)
[@@ noextract_to "FSharp"]
let rec ext_add_fresh (k v: list ch) (m: list (list ch & list ch))
  : Lemma (requires not (mem k (ext_keys m))) (ensures ext_add k v m == app m [(k, v)]) =
  match m with
  | [] -> ()
  | _ :: t -> ext_add_fresh k v t

[@@ noextract_to "FSharp"]
let rec ext_keys_app (l m: list (list ch & list ch)) (k: list ch)
  : Lemma (mem k (ext_keys (app l m)) == (mem k (ext_keys l) || mem k (ext_keys m))) =
  match l with
  | [] -> ()
  | _ :: t -> ext_keys_app t m k

(* Reading the extension members back, in document order, rebuilds the map they were written from. *)
[@@ noextract_to "FSharp"]
let rec decode_ext_inverts (#num #flt: eqtype) (f: field) (m: list (list ch & list ch))
  : Lemma (requires ext_distinct m /\ (forall (k: list ch). mem k (ext_keys m) ==> not (mem k (ext_keys f.fext))))
          (ensures decode_ext #num #flt f (ext_json m) == Good ({ f with fext = app f.fext m }))
          (decreases m) =
  match m with
  | [] -> app_nil f.fext
  | (k, v) :: t ->
      ext_add_fresh k v f.fext;
      let f' = with_ext k v f in
      assert (f'.fext == app f.fext [(k, v)]);
      let aux (k': list ch) : Lemma (mem k' (ext_keys t) ==> not (mem k' (ext_keys f'.fext))) =
        ext_keys_app f.fext [(k, v)] k' in
      FStar.Classical.forall_intro aux;
      decode_ext_inverts #num #flt f' t;
      app_assoc f.fext [(k, v)] t

#push-options "--z3rlimit 120"
[@@ noextract_to "FSharp"]
let decode_field_inverts (#num #flt: eqtype) (f: field)
  : Lemma (requires field_wf f) (ensures decode_field #num #flt (field_json f) == Good f) =
  field_keys_differ ();
  let el : jval num flt = field_json f in
  let ut = unit_text f.funit in
  let e_tail : list (list ch & jval num flt) = (match f.fext with | [] -> [] | _ -> [(ext_key, JObj (ext_json f.fext))]) in
  let d_tail = app (stated description_key f.fdesc) e_tail in
  let l_tail = app (stated label_key f.flabel) d_tail in
  let u_tail = app (stated unit_key ut) l_tail in
  assert (el == JObj ((name_key, JStr f.fname) :: (type_key, JStr (tag f.fty)) :: u_tail));
  (* name and type, as the entry reader reads them *)
  of_tag_inverts_tag f.fty;
  assert (decode_schema_entry el == Good (f.fname, f.fty));
  (* each optional member is found by its own key and skipped by every other *)
  find_kv_stated_self #num #flt unit_key ut l_tail;
  find_kv_stated_other #num #flt unit_key label_key f.flabel d_tail;
  find_kv_stated_other #num #flt unit_key description_key f.fdesc e_tail;
  find_kv_ext_other #num #flt unit_key f.fext;
  find_kv_stated_other #num #flt label_key unit_key ut l_tail;
  find_kv_stated_self #num #flt label_key f.flabel d_tail;
  find_kv_stated_other #num #flt label_key description_key f.fdesc e_tail;
  find_kv_ext_other #num #flt label_key f.fext;
  find_kv_stated_other #num #flt description_key unit_key ut l_tail;
  find_kv_stated_other #num #flt description_key label_key f.flabel d_tail;
  find_kv_stated_self #num #flt description_key f.fdesc e_tail;
  find_kv_ext_other #num #flt description_key f.fext;
  find_kv_stated_other #num #flt ext_key unit_key ut l_tail;
  find_kv_stated_other #num #flt ext_key label_key f.flabel d_tail;
  find_kv_stated_other #num #flt ext_key description_key f.fdesc e_tail;
  assert (optional_text unit_key el == Good ut);
  assert (optional_text label_key el == Good f.flabel);
  assert (optional_text description_key el == Good f.fdesc);
  assert (try_prop ext_key el == (match f.fext with | [] -> None | _ -> Some (JObj (ext_json #num #flt f.fext))));
  (* the unit's text reads back to the unit *)
  let f0 = field_create f.fname f.fty in
  let f1 = (match f.funit with Some u -> with_unit u f0 | None -> f0) in
  (match f.funit with
   | Some u ->
       Unit.render_no_other u; unit_text_inverse (Unit.render u); Unit.parse_render u;
       assert (Unit.parse (unit_text_to (unit_text_of (Unit.render u))) == Unit.Ok u)
   | None -> ());
  assert (decode_field el == decode_field_tail el f1);
  (* the label and the description *)
  let f2 = (match f.flabel with Some l -> with_label l f1 | None -> f1) in
  let f3 = (match f.fdesc with Some d -> with_description d f2 | None -> f2) in
  assert (f3.fext == []);
  (* the extension members *)
  (match f.fext with
   | [] -> ()
   | _ -> decode_ext_inverts #num #flt f3 f.fext);
  assert (decode_field_tail el f1 == Good ({ f3 with fext = f.fext }));
  (match f with | Mkfield _ _ _ _ _ _ -> ())
#pop-options

[@@ noextract_to "FSharp"]
let rec decode_fields_inverts (#num #flt: eqtype) (fs: list field)
  : Lemma (requires fields_wf fs) (ensures decode_fields #num #flt (fields_json fs) == Good fs) =
  match fs with
  | [] -> ()
  | f :: t -> decode_field_inverts #num #flt f; decode_fields_inverts #num #flt t

(* `decodeJson`'s embedded arm over fields, as the composition it is — the twin of
   `decode_json_embedded`. *)
[@@ noextract_to "FSharp"]
let decode_json_f_embedded (#num #flt: eqtype) (h: host num flt)
                           (el schema_el columns_el: jval num flt)
                           (fs: list field) (cs: list (column num flt))
  : Lemma (requires try_prop schema_key el == Some schema_el /\
                    decode_schema_f schema_el == Good fs /\
                    None? (try_prop ref_key el) /\
                    get_field columns_key el == Good columns_el /\
                    unique_column_keys columns_el == Good columns_el /\
                    decode_columns h columns_el (entries fs) == Good cs)
          (ensures decode_json_f h el
                   == (match validate h ({ schema = entries fs; columns = cs }) with
                       | Bad e -> Bad e
                       | Good _ -> Good (Embedded_f ({ fschema = fs; fcolumns = cs })))) = ()

(* THE ROUND TRIP, OVER FIELDS. For every table whose name-and-type form `validate` accepts and
   whose fields are well-formed, decoding its encoding answers the normal form of its columns with
   every field's metadata intact. *)
[@@ noextract_to "FSharp"]
let round_trip_f (#num #flt: eqtype) (h: host num flt) (t: table_f num flt)
  : Lemma (requires host_ok h /\ validate h (strip t) == Good () /\ fields_wf t.fschema)
          (ensures decode_json_f h (encode_json_f h (Embedded_f t))
                   == Good (Embedded_f (normal_table_f h t))) =
  let fs = t.fschema in
  let s = entries fs in
  let cs = t.fcolumns in
  let t' = strip t in
  let columns_el : jval num flt = JObj (columns_json h s cs) in
  validate_good h t';
  keys_differ ();
  decode_fields_inverts #num #flt fs;
  columns_json_keys h s cs;
  validated_entries_ok h cs s;
  decode_columns_inverts h s cs s;
  encode_image_revalidates h t';
  decode_json_f_embedded h (encode_json_f h (Embedded_f t)) (JArr (fields_json fs)) columns_el fs
    (normal_columns h s cs)

(* A `ref` source round-trips exactly, as before. *)
[@@ noextract_to "FSharp"]
let ref_round_trip_f (#num #flt: eqtype) (h: host num flt) (r: list ch)
  : Lemma (ensures decode_json_f h (encode_json_f h (Ref_f #num #flt r)) == Good (Ref_f r)) =
  keys_differ ()

(* THE IMAGE, OVER FIELDS: whatever `decode_json_f` answers `Embedded_f t` for, `validate` accepts. *)
[@@ noextract_to "FSharp"]
let decode_image_f_is_valid (#num #flt: eqtype) (h: host num flt) (el: jval num flt) (t: table_f num flt)
  : Lemma (requires decode_json_f h el == Good (Embedded_f t))
          (ensures validate h (strip t) == Good ()) = ()

(* The field reader refines the entry reader: a field it answers has the name and type
   `decode_schema_entry` answers for the same object. *)
[@@ noextract_to "FSharp"]
let rec decode_ext_entry (#num #flt: eqtype) (f: field) (ms: list (list ch & jval num flt))
  : Lemma (requires Good? (decode_ext #num #flt f ms))
          (ensures (let g = Good?.v (decode_ext #num #flt f ms) in g.fname == f.fname /\ g.fty == f.fty))
          (decreases ms) =
  match ms with
  | [] -> ()
  | (k, v) :: rest ->
      (match v with
       | JStr s -> decode_ext_entry #num #flt (with_ext k s f) rest
       | _ -> ())

[@@ noextract_to "FSharp"]
let decode_field_entry (#num #flt: eqtype) (el: jval num flt)
  : Lemma (requires Good? (decode_field #num #flt el))
          (ensures decode_schema_entry el == Good (entry_of (Good?.v (decode_field #num #flt el)))) =
  match decode_schema_entry el with
  | Bad _ -> ()
  | Good (n, ty) ->
      let f0 = field_create n ty in
      let tail (f: field) : Lemma (requires Good? (decode_field_tail #num #flt el f))
                                  (ensures (let g = Good?.v (decode_field_tail #num #flt el f) in g.fname == f.fname /\ g.fty == f.fty)) =
        (match optional_text label_key el with
         | Bad _ -> ()
         | Good l ->
             let f = (match l with Some l -> with_label l f | None -> f) in
             (match optional_text description_key el with
              | Bad _ -> ()
              | Good d ->
                  let f = (match d with Some d -> with_description d f | None -> f) in
                  (match try_prop ext_key el with
                   | Some (JObj ms) -> decode_ext_entry #num #flt f ms
                   | _ -> ()))) in
      (match optional_text unit_key el with
       | Bad _ -> ()
       | Good None -> tail f0
       | Good (Some text) ->
           (match Unit.parse (unit_text_to text) with
            | Unit.Ok u -> tail (with_unit u f0)
            | Unit.Refused _ -> ()))


(* ======================================================================================
   TWINS (Phase 309) — the extractor premise, sampled at this model. What a twin is, why it
   is here and how the list is evaluated are `Twin`'s (Phase 504), which every model opens.
   ====================================================================================== *)

let twins : list twin = [
  { tname = "try-canonical-trims-zeros";
    tholds = (fun () ->
      try_canonical [ CHexCh HD0; CHexCh HD1; CDot; CHexCh HD5; CHexCh HD0 ] = Some [ CHexCh HD1; CDot; CHexCh HD5 ]) };
  { tname = "try-canonical-refuses-a-bare-point";
    tholds = (fun () -> try_canonical [ CHexCh HD1; CDot ] = None) };
  { tname = "of-tag-reads-int";
    tholds = (fun () -> of_tag [ CPlain "i"; CPlain "n"; CPlain "t" ] = Some IntType) };
  { tname = "of-tag-reads-the-four-timestamp-tags";
    tholds = (fun () ->
      of_tag timestamp_tag = Some (TimestampType Seconds)
      && of_tag (app timestamp_tag [CPlain "_"; CPlain "m"; CPlain "s"]) = Some (TimestampType Milliseconds)
      && of_tag (app timestamp_tag [CPlain "_"; CLu; CPlain "s"]) = Some (TimestampType Microseconds)
      && of_tag (app timestamp_tag [CPlain "_"; CPlain "n"; CPlain "s"]) = Some (TimestampType Nanoseconds)) };
  { tname = "widens-a-coarser-timestamp-into-a-finer-and-not-back";
    tholds = (fun () ->
      widens (TimestampType Seconds) (TimestampType Nanoseconds)
      && not (widens (TimestampType Milliseconds) (TimestampType Seconds))
      && widens (TimestampType Microseconds) (TimestampType Microseconds)
      && not (widens (TimestampType Seconds) DateType)) };
  { tname = "decode-cell-reads-a-timestamp-in-its-unit";
    tholds = (fun () ->
      let h : host int int = { to_float = (fun i -> i); int_text = (fun _ -> []); finite = (fun _ -> true);
                               zero_int = 0; zero_float = 0 } in
      let t = instant_text Milliseconds 0 500 in
      decode_cell h [] (TimestampType Milliseconds) (JStr t) = Good (Timestamp t)
      && decode_cell h [] (TimestampType Seconds) (JStr t) = Bad MalformedShape
      && type_of #int #int (Timestamp t) = Some (TimestampType Milliseconds)) };
  { tname = "int64-text-reads-the-bounds-and-refuses-past-them";
    tholds = (fun () ->
      is_int64_text int64_max_digits
      && is_int64_text (CMinus :: int64_min_digits)
      && not (is_int64_text int64_min_digits)
      && not (is_int64_text (CMinus :: [zero_ch]))
      && not (is_int64_text [zero_ch; CHexCh HD7])
      && is_int64_text [zero_ch]) };
  { tname = "widens-int-into-int64-and-int64-into-decimal-only";
    tholds = (fun () ->
      widens IntType Int64Type && widens Int64Type DecimalType
      && not (widens Int64Type FloatType) && not (widens Int64Type IntType)
      && not (widens DecimalType Int64Type)
      && of_tag (tag Int64Type) = Some Int64Type) };
  { tname = "field-json-plain-is-the-entry";
    tholds = (fun () ->
      field_json #int #int (field_create [CPlain "x"] IntType)
      = JObj [ (name_key, JStr [CPlain "x"]); (type_key, JStr (tag IntType)) ]) };
  { tname = "decode-field-reads-a-unit-back";
    tholds = (fun () ->
      let f = with_label [CPlain "s"] (with_unit Unit.km_per_h (field_create [CPlain "v"] FloatType)) in
      decode_field #int #int (field_json f) = Good f) } ]

let _ = assert_norm (twins_hold twins == true)
