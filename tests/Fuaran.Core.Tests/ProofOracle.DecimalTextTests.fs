module Fuaran.Core.Tests.ProofOracle.DecimalTextTests

// The `Proofs.Oracle` differential for `proofs/DecimalText.fst`: the extracted model
// (`proofs/oracle/DecimalText.fs`) run beside production.
// The bridges more than one model reads are in `ProofOracle.Bridges.fs`.

open System.IO
open Expecto

// Phase 279 — the extracted DECIMAL-TEXT model, bound the same way and for the same reason:
// production's `Fuaran.Core.DecimalText` module shares the model's name once `Fuaran.Core` is
// open.
module ModelDecimal = DecimalText

open Fuaran.Core
open Fuaran.Core.Tests
open Fuaran.Core.Tests.Reference
open Fuaran.Core.Tests.ProofOracle.Bridges

// ---------------------------------------------------------------------------

// The text bridge is the exporters' (`VectorOracle.DecimalModel`, Phase 478): the decimal law vectors
// are stamped by the same model through the same bridge.
let private decToSyms = VectorOracle.DecimalModel.toSyms

let private decFromSyms = VectorOracle.DecimalModel.ofSyms

/// A decimal text's render pair — `tryCanonical`'s answer and `add`'s, production's text beside the
/// model's symbols spelt back, `None` on a refused text.
let private decimalText: Differential<string option, FStar_Pervasives_Native.option<ModelDecimal.sym list>> =
    Differential.pair (sprintf "%A") (function
        | FStar_Pervasives_Native.Some c -> sprintf "%A" (Some(decFromSyms c))
        | FStar_Pervasives_Native.None -> sprintf "%A" (None: string option))

/// The order's render pair — the sign `compare` answers, `None` on a refused pair.
let private decimalOrder: Differential<int option, FStar_Pervasives_Native.option<Prims.int>> =
    Differential.pair (sprintf "%A") (function
        | FStar_Pervasives_Native.Some r -> sprintf "%A" (Some(int r))
        | FStar_Pervasives_Native.None -> sprintf "%A" (None: int option))

/// The decimal-text tally: the texts the canonicaliser read, rewrote and refused, and the pair
/// shapes the order and the sum were compared over.
let private decTally =
    Tally.empty
        [ "Accepted"
          "Refused"
          "Trimmed"
          "CrossSign"
          "DifferentScale"
          "Cancelled"
          "SumPastLimit" ]

/// `tryCanonical` beside the model's, over one text.
let private canonicalProbe (canonical: string -> string option) (s: string) (t: Tally) : Tally =
    Differential.compare
        decimalText
        (sprintf "tryCanonical %A" s)
        (canonical s)
        (ModelDecimal.try_canonical (decToSyms s))
        t

/// `compare` beside the model's, over one pair.
let private orderProbe (order: string -> string -> int option) (a: string, b: string) (t: Tally) : Tally =
    Differential.compare
        decimalOrder
        (sprintf "compare %A %A" a b)
        (order a b)
        (ModelDecimal.compare (decToSyms a) (decToSyms b))
        t

/// A decimal-text pool: texts the grammar accepts, shaped so that the clauses the theorems are
/// about are all reached — leading and trailing zeros to trim, a sign on zero to drop, bare and
/// fractional forms, a scale and a width that differ between the two operands of a pair, and
/// magnitudes past any host number type — and texts it refuses, one per refused form D72 K4
/// names (a leading `+`, a bare point either side, an exponent, white space, a separator, a
/// second point, an empty text, a lone sign, a non-ASCII digit).
let private decTexts (seed: int) (count: int) : string list =
    let mutable rng = ConfRng.ofSeed seed

    let draw n =
        let v, r = ConfRng.intBelow n rng
        rng <- r
        v

    let digits n =
        System.String(Array.init n (fun _ -> char (int '0' + draw 10)))

    let refusedForms =
        [ "+5"
          ".5"
          "5."
          "1e3"
          " 1"
          "1 "
          "1,5"
          "1.2.3"
          ""
          "-"
          "--1"
          "-."
          "0x1"
          "\u0967" ]

    [ for _ in 1..count ->
          let shape = draw 12

          if shape = 0 then
              refusedForms[draw (List.length refusedForms)]
          else
              let sign = if draw 3 = 0 then "-" else ""
              let lead = if draw 3 = 0 then "00" else ""
              let ipLen = if shape < 4 then draw 3 else 1 + draw 25
              let ip = if ipLen = 0 then "0" else digits ipLen

              let fp =
                  if shape % 2 = 0 then
                      ""
                  else
                      "." + digits (1 + draw 9) + (if draw 3 = 0 then "00" else "")

              sign + lead + ip + fp ]

/// Texts at the digit limit and past it (Phase 827), which no random draw reaches: digits either side of
/// the point, zeros and a sign the count does not see, and the lone `0` that it does.
let private limitTexts: string list =
    let run (c: char) n = System.String(c, n)
    let limit = DecimalText.maxDigits

    [ run '9' limit
      run '9' (limit + 1)
      "-00" + run '9' (limit - 7) + "." + run '3' 7 + "00"
      run '9' (limit - 7) + "." + run '3' 8
      "0." + run '1' (limit - 1)
      "0." + run '1' limit
      run '0' (limit + 9)
      run '9' (limit + 1) + "x" ]

/// A case whose pool holds `limitTexts`: the model recurses once a digit.
let private modelled (case: unit -> unit) : unit -> unit = fun () -> onBigStack case

let private decSign (n: int) : int =
    if n < 0 then -1
    elif n > 0 then 1
    else 0


[<Tests>]
let tests =
    testList
        "Proofs.Oracle"
        [
          // ---- Phase 279: the exact decimal's text arithmetic, beside production ----

          testCase
              "the decimal-text oracle agrees with DecimalText.tryCanonical, compare and add over a generated pool of texts and pairs"
          << modelled
          <| fun _ ->
              let texts = decTexts 2790 400 @ limitTexts

              let canonicals =
                  decTally
                  |> Differential.over texts (fun s t ->
                      let t = canonicalProbe DecimalText.tryCanonical s t

                      match ModelDecimal.try_canonical (decToSyms s) with
                      | FStar_Pervasives_Native.Some c ->
                          t |> Tally.bump "Accepted" |> Tally.bumpIf (decFromSyms c <> s) "Trimmed"
                      | FStar_Pervasives_Native.None -> Tally.bump "Refused" t)

              Differential.expectAgrees "the decimal-text canonicaliser" canonicals
              Expect.isGreaterThan (Tally.count "Accepted" canonicals) 250 "texts the canonicaliser read"

              Expect.isGreaterThan
                  (Tally.count "Trimmed" canonicals)
                  60
                  "texts it read AND rewrote (a zero trimmed, a sign on zero dropped)"

              Expect.isGreaterThan (Tally.count "Refused" canonicals) 20 "and texts it refused"

              // every pair: the order and the sum, each compared verbatim — the sign of the order,
              // the text of the sum, and `None` on exactly the pairs the model refuses
              // ... plus the pairs a random draw never reaches: two spellings of one magnitude
              // with opposite signs, so the difference arm cancels to zero and the sign-on-zero
              // clause of `add` is measured rather than hoped for
              let cancelling =
                  [ "12.50", "-12.5"
                    "-0.00100", "0.001"
                    "007", "-7"
                    "-123456789012345678901234.5", "123456789012345678901234.50"
                    "0", "-0.0" ]

              // ... and the limit: each of its texts beside a short one, a short fraction and itself, so a
              // sum is refused for an operand, for its own length, and answered at the limit
              let limits =
                  [ for a in limitTexts do
                        for b in [ "1"; "-0.5"; a ] do
                            a, b
                            b, a ]

              let pairs = List.zip (decTexts 2791 1500) (decTexts 2792 1500) @ cancelling @ limits

              let sums =
                  decTally
                  |> Differential.over pairs (fun (a, b) t ->
                      let t =
                          t
                          |> orderProbe DecimalText.compare (a, b)
                          |> Differential.compare
                              decimalText
                              (sprintf "add %A %A" a b)
                              (DecimalText.add a b)
                              (ModelDecimal.add (decToSyms a) (decToSyms b))

                      match DecimalText.tryCanonical a, DecimalText.tryCanonical b with
                      | Some ca, Some cb ->
                          t
                          |> Tally.bumpIf (ca.StartsWith "-" <> cb.StartsWith "-") "CrossSign"
                          |> Tally.bumpIf (ca.Contains "." <> cb.Contains ".") "DifferentScale"
                          |> Tally.bumpIf (DecimalText.add a b = Some "0") "Cancelled"
                          |> Tally.bumpIf (DecimalText.add a b = None) "SumPastLimit"
                      | _ -> t)

              Differential.expectAgrees "the decimal-text order and sum" sums
              Expect.isGreaterThan (Tally.count "CrossSign" sums) 100 "pairs of opposite sign (the difference arm)"

              Expect.isGreaterThan (Tally.count "DifferentScale" sums) 100 "pairs of different scale (the alignment)"

              Expect.isGreaterThan (Tally.count "Cancelled" sums) 0 "a pair that cancels to zero (the sign-on-zero arm)"

              Expect.isGreaterThan (Tally.count "SumPastLimit" sums) 2 "sums past the limit of admitted operands"

          testCase
              "a decimal-text canonicaliser that keeps the written scale, or an ORDINAL comparator over canonical text, DISAGREES with the model — the measurement can fail"
          <| fun _ ->
              // The deliberately wrong clause, one per theorem family. A canonicaliser that trims
              // the integer part and not the fraction is the K3 sentence with one clause missing;
              // an ordinal order over canonical texts is the order a string column would give.
              let keepsScale (s: string) : string option =
                  DecimalText.tryCanonical s
                  |> Option.map (fun c ->
                      let dot = s.IndexOf '.'

                      if dot < 0 || c.Contains "." then
                          c
                      else
                          c + "." + s.Substring(dot + 1))

              let ordinal (a: string) (b: string) : int option =
                  match DecimalText.tryCanonical a, DecimalText.tryCanonical b with
                  | Some ca, Some cb -> Some(decSign (System.String.CompareOrdinal(ca, cb)))
                  | _ -> None

              let texts = decTexts 2793 400
              let pairs = List.zip (decTexts 2794 600) (decTexts 2795 600)

              let canonicals (canonical: string -> string option) =
                  Differential.over texts (canonicalProbe canonical) decTally

              let orders (order: string -> string -> int option) =
                  Differential.over pairs (orderProbe order) decTally

              Differential.expectLoses "the scale-keeping canonicaliser" (canonicals keepsScale)
              Differential.expectLoses "the ordinal comparator" (orders ordinal)

              // and the shipped clauses do NOT lose on the same pools — the go-red is the clause,
              // not the pool
              Expect.isEmpty
                  (Tally.disagreements (canonicals DecimalText.tryCanonical))
                  "production's canonicaliser agrees on the pool the wrong one lost on"

              Expect.isEmpty
                  (Tally.disagreements (orders DecimalText.compare))
                  "production's comparator agrees on the pool the wrong one lost on"

          testCase "the theorems hold on the shipped DecimalText over the pool — idempotence, the order, the sum"
          <| fun _ ->
              // What the model proves, sampled on production: `canonical_idempotent`,
              // `compare_zero_iff_canonical`, `compare_antisymmetric`, `add_canonical`,
              // `add_commutative`, `add_zero_identity`. None of this is the differential —
              // it is the theorem's statement read at the shipped code, so a reader can see what
              // each one says without the model open.
              let texts =
                  decTexts 2796 300 |> List.choose DecimalText.tryCanonical |> List.distinct

              let pairs = List.zip (decTexts 2797 800) (decTexts 2798 800)

              for c in texts do
                  Expect.equal (DecimalText.tryCanonical c) (Some c) (sprintf "idempotent at %A" c)
                  Expect.equal (DecimalText.add c "0") (Some c) (sprintf "zero is the identity at %A" c)
                  Expect.equal (DecimalText.add c "-0.00") (Some c) (sprintf "and so is any zero, at %A" c)

              for a, b in pairs do
                  match DecimalText.compare a b, DecimalText.add a b with
                  | Some r, Some sum ->
                      Expect.equal (DecimalText.compare b a) (Some(-r)) (sprintf "antisymmetric at %A %A" a b)

                      Expect.equal
                          (r = 0)
                          (DecimalText.tryCanonical a = DecimalText.tryCanonical b)
                          (sprintf "0 exactly where the canonical forms agree, at %A %A" a b)

                      Expect.isTrue (DecimalText.isCanonical sum) (sprintf "the sum is canonical at %A %A" a b)
                      Expect.equal (DecimalText.add b a) (Some sum) (sprintf "commutative at %A %A" a b)
                  | None, None -> ()
                  | _ -> failtestf "compare and add refuse the same pairs, at %A %A" a b

          // ---- Phase 613: the in-place reading of canonical text, beside the model ----

          testCase
              "isCanonical is the model's fixed point, a canonical text is answered as itself, and Sum over canonical cells is the model's fold"
          << modelled
          <| fun _ ->
              // `isCanonical` is a scan with no parse behind it: it must accept exactly the texts
              // the model's canonicaliser gives back unchanged — the pool's refused forms, zeros to
              // trim and `-0` among them.
              let texts =
                  decTexts 6130 600
                  @ [ "-0"; "0"; "-0.5"; "0.0"; "00"; "10"; "1.10"; "-01" ]
                  @ limitTexts

              for s in texts do
                  let fixedPoint =
                      match ModelDecimal.try_canonical (decToSyms s) with
                      | FStar_Pervasives_Native.Some c -> decFromSyms c = s
                      | FStar_Pervasives_Native.None -> false

                  Expect.equal (DecimalText.isCanonical s) fixedPoint (sprintf "isCanonical %A" s)

                  // The two refusals of a text, told apart: past the limit, or outside the grammar.
                  Expect.equal
                      (DecimalText.isPastDigitLimit s)
                      (DecimalText.tryCanonical s = None
                       && Option.isSome (ofMOpt (ModelDecimal.parts (decToSyms s))))
                      (sprintf "isPastDigitLimit %A" s)

                  if fixedPoint then
                      match DecimalText.tryCanonical s with
                      | Some c -> Expect.isTrue (obj.ReferenceEquals(c, s)) (sprintf "no copy of %A" s)
                      | None -> failtestf "tryCanonical refused the canonical %A" s

              // The aggregate adds the admitted texts with no re-reading; its answer is the model's
              // sum folded left over the same canonical texts, signs, scales and cancellations mixed.
              let canonicals = decTexts 6131 3000 |> List.choose DecimalText.tryCanonical

              let modelSum =
                  canonicals
                  |> List.fold
                      (fun acc c ->
                          match ModelDecimal.add (decToSyms acc) (decToSyms c) with
                          | FStar_Pervasives_Native.Some r -> decFromSyms r
                          | FStar_Pervasives_Native.None -> failtestf "the model refused %A + %A" acc c)
                      "0"

              let column =
                  Column.ofDecimals "d" (Vector.ofArray (Array.ofList canonicals)) AllValid

              Expect.equal (Column.aggregate Sum column) (Ok(Decimal modelSum)) "Sum is the model's fold"

          testCase "Sum over a canonical decimal column allocates the running total and little else"
          <| fun _ ->
              // Before Phase 613 each row cost some 1,250 bytes: the row's text re-read, the total
              // padded and split, and a string per digit. What a row must allocate now is the new
              // total's text. The bound is generous; the old path is six times over it.
              let rows = 10000

              let texts =
                  Array.init rows (fun i ->
                      let k = ((int64 i * 7919L) % 2000003L) - 1000001L
                      let units = abs k
                      let text = sprintf "%d.%03d" (units / 1000L) (units % 1000L)

                      DecimalText.tryCanonical ((if k < 0L then "-" else "") + text)
                      |> Option.defaultValue "0")

              let column = Column.ofDecimals "d" (Vector.ofArray texts) AllValid
              Column.aggregate Sum column |> ignore
              let before = System.GC.GetAllocatedBytesForCurrentThread()
              Column.aggregate Sum column |> ignore
              let bytes = System.GC.GetAllocatedBytesForCurrentThread() - before
              Expect.isLessThan (bytes / int64 rows) 200L (sprintf "bytes a row (%d in all)" bytes) ]
