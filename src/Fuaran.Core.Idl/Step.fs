namespace Fuaran.Core.Idl

open Fuaran.Core

/// Phase 903 (DECISIONS.md D319) — one small machine the IDL's interpreters run on, so a value of any
/// depth is read and written without exhausting the stack, as D84 rules for the renderers. A walk is
/// written as it always was, one function per shape calling itself on each part, but in a `step`
/// expression: a call answers a description of the work at once, and [[Step.run]] performs it with
/// its pending continuations on a stack in the heap. Depth costs memory, never the process. The work
/// is done in the order the expression states it, so every answer, refusal and side effect keeps its
/// order. Fable-clean: no thread, no stack-size setting, nothing .NET-only.
type internal Work =
    /// A finished answer.
    | Done of obj
    /// Work not begun: begun when the machine reaches it, which is what keeps a call from recursing.
    | Later of (unit -> Work)
    /// Work, then what its answer is given to.
    | Then of Work * (obj -> Work)

/// A [[Work]] whose answer is a `'T`.
[<Struct>]
type internal Step<'T> = Step of Work

/// The combinators and the machine.
module internal Step =

    let inline private work (Step w: Step<'T>) : Work = w

    /// The answer `x`.
    let ret (x: 'T) : Step<'T> = Step(Done(box x))

    /// `m`, then `f` of its answer.
    let bind (f: 'T -> Step<'U>) (m: Step<'T>) : Step<'U> =
        Step(Then(work m, (fun o -> work (f (unbox<'T> o)))))

    /// `m`'s answer through `f`.
    let map (f: 'T -> 'U) (m: Step<'T>) : Step<'U> =
        Step(Then(work m, (fun o -> Done(box (f (unbox<'T> o))))))

    /// The work `f` describes, begun only when the machine reaches it.
    let delay (f: unit -> Step<'T>) : Step<'T> = Step(Later(fun () -> work (f ())))

    /// Every step's answer, in order: each is run, whatever the ones before it answered.
    let all (steps: Step<'T> list) : Step<'T list> =
        let rec go (acc: 'T list) (rest: Step<'T> list) : Step<'T list> =
            match rest with
            | [] -> ret (List.rev acc)
            | s :: tail -> s |> bind (fun x -> go (x :: acc) tail)

        delay (fun () -> go [] steps)

    /// Perform the work, with its pending continuations on a stack in the heap.
    let run (m: Step<'T>) : 'T =
        let pending = System.Collections.Generic.Stack<obj -> Work>()
        let mutable current = work m
        let mutable answer: obj = null
        let mutable finished = false

        while not finished do
            match current with
            | Then(w, k) ->
                pending.Push k
                current <- w
            | Later f -> current <- f ()
            | Done o ->
                if pending.Count = 0 then
                    answer <- o
                    finished <- true
                else
                    current <- pending.Pop () o

        unbox<'T> answer

/// The `step { }` expression.
type internal StepBuilder() =
    member _.Return(x: 'T) : Step<'T> = Step.ret x
    member _.ReturnFrom(m: Step<'T>) : Step<'T> = m
    member _.Bind(m: Step<'T>, f: 'T -> Step<'U>) : Step<'U> = Step.bind f m
    member _.Delay(f: unit -> Step<'T>) : Step<'T> = Step.delay f

[<AutoOpen>]
module internal StepExpression =
    /// The `step { }` expression ([[Step]]).
    let step = StepBuilder()

/// Phase 903 — structural equality over values, as F#'s `=` answers it (a float by IEEE equality, so a
/// NaN equals nothing), without recursion: the generated equality descends a frame per level, and the
/// omit-at-default test compares a value with a default of any depth.
module internal ValueEquality =

    /// One pair still to compare.
    type private Pair =
        | Values of IdlValue * IdlValue
        | Jsons of JVal * JVal

    /// Whether `a` and `b` are equal as `a = b` answers.
    let same (a: IdlValue) (b: IdlValue) : bool =
        let work = System.Collections.Generic.Stack<Pair>()
        let mutable equal = true

        // Each list pairwise, in a loop: `false` when the lengths differ or two keys do; otherwise every
        // pair still to compare is pushed.
        let pushAll (key: 'X -> string) (pair: 'X -> 'X -> Pair) (xs: 'X list) (ys: 'X list) =
            let mutable xs = xs
            let mutable ys = ys
            let mutable fits = true

            while fits && not (xs.IsEmpty && ys.IsEmpty) do
                match xs, ys with
                | x :: xt, y :: yt when key x = key y ->
                    work.Push(pair x y)
                    xs <- xt
                    ys <- yt
                | _ -> fits <- false

            fits

        let items (pair: 'X -> 'X -> Pair) = pushAll (fun _ -> "") pair
        let members = pushAll fst (fun (_, x) (_, y) -> Values(x, y))
        let entries = pushAll fst (fun (_, x) (_, y) -> Jsons(x, y))

        work.Push(Values(a, b))

        while equal && work.Count > 0 do
            equal <-
                match work.Pop() with
                | Values(x, y) ->
                    match x, y with
                    | VStr p, VStr q
                    | VEnum p, VEnum q -> p = q
                    | VInt p, VInt q -> p = q
                    | VBool p, VBool q -> p = q
                    | VFloat p, VFloat q -> p = q
                    | VAbsent, VAbsent
                    | VClosure, VClosure
                    | VOpaque, VOpaque -> true
                    | VJson p, VJson q ->
                        work.Push(Jsons(p, q))
                        true
                    | VUnion(t, fs), VUnion(u, gs) -> t = u && members fs gs
                    | VList xs, VList ys -> items (fun x y -> Values(x, y)) xs ys
                    | VNode(i, k, fs), VNode(j, l, gs) -> i = j && k = l && members fs gs
                    | VNodeEnv(i, e, k, fs), VNodeEnv(j, f, l, gs) -> i = j && k = l && members e f && members fs gs
                    | VRecord fs, VRecord gs
                    | VMap fs, VMap gs -> members fs gs
                    | _ -> false
                | Jsons(x, y) ->
                    match x, y with
                    | JStr p, JStr q -> p = q
                    | JInt p, JInt q -> p = q
                    | JBool p, JBool q -> p = q
                    | JFloat p, JFloat q -> p = q
                    | JArr xs, JArr ys -> items (fun x y -> Jsons(x, y)) xs ys
                    | JObj xs, JObj ys -> entries xs ys
                    | _ -> false

        equal
