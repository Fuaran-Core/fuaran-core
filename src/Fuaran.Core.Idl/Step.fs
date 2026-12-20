namespace Fuaran.Core.Idl

open Fuaran.Core

/// Phase 903 (DECISIONS.md D319) — one small machine the IDL's interpreters run on, so a value of any
/// depth is read and written without exhausting the stack, as D84 rules for the renderers. A walk is
/// written as it always was, one function per shape calling itself on each part. A part that cannot
/// nest is answered at once; a part that holds parts is written in a `step` expression, whose call
/// answers a description of the work, and [[Step.run]] performs it with its pending continuations on
/// a stack in the heap. Depth costs memory, never the process. The work is done in the order the
/// walk states it, so every answer, refusal and side effect keeps its order. Fable-clean: no thread,
/// no stack-size setting, nothing .NET-only.
[<RequireQualifiedAccess>]
type internal Work =
    /// A finished answer.
    | Done of obj
    /// Work not begun: begun when the machine reaches it, which is what keeps a call from recursing.
    | Later of (unit -> Work)
    /// Work, then what its answer is given to.
    | Then of Work * (obj -> Work)

/// An answer of type `'T`: given at once, which costs nothing, or still to be worked out.
[<Struct; RequireQualifiedAccess>]
type internal Step<'T> =
    | Answered of answer: 'T
    | Pending of work: Work

/// The combinators and the machine.
module internal Step =

    /// The work `m` describes, for the machine.
    let internal work (m: Step<'T>) : Work =
        match m with
        | Step.Answered x -> Work.Done(box x)
        | Step.Pending w -> w

    /// The answer `x`.
    let inline ret (x: 'T) : Step<'T> = Step.Answered x

    /// `m`, then `f` of its answer: at once when `m` is answered.
    let inline bind ([<InlineIfLambda>] f: 'T -> Step<'U>) (m: Step<'T>) : Step<'U> =
        match m with
        | Step.Answered x -> f x
        | Step.Pending w -> Step.Pending(Work.Then(w, (fun o -> work (f (unbox<'T> o)))))

    /// `m`'s answer through `f`: at once when `m` is answered.
    let inline map ([<InlineIfLambda>] f: 'T -> 'U) (m: Step<'T>) : Step<'U> =
        match m with
        | Step.Answered x -> Step.Answered(f x)
        | Step.Pending w -> Step.Pending(Work.Then(w, (fun o -> Work.Done(box (f (unbox<'T> o))))))

    /// The work `f` describes, begun only when the machine reaches it: what a part that holds parts is
    /// written in, so that a walk never calls itself on the stack.
    let inline delay ([<InlineIfLambda>] f: unit -> Step<'T>) : Step<'T> =
        Step.Pending(Work.Later(fun () -> work (f ())))

    /// [[fold]] from the part at `at`, with `state` gathered from the parts before it.
    let rec private foldFrom
        (part: int -> 'X -> Step<Result<'Y, 'E>>)
        (add: 'S -> 'Y -> 'S)
        (finish: 'S -> 'R)
        (at: int)
        (state: 'S)
        (parts: 'X list)
        : Step<Result<'R, 'E>> =
        let mutable at = at
        let mutable state = state
        let mutable parts = parts
        let mutable next = ValueNone

        while next.IsNone do
            match parts with
            | [] -> next <- ValueSome(Step.Answered(Ok(finish state)))
            | x :: rest ->
                match part at x with
                | Step.Answered(Ok y) ->
                    state <- add state y
                    parts <- rest
                    at <- at + 1
                | Step.Answered(Error e) -> next <- ValueSome(Step.Answered(Error e))
                | Step.Pending w ->
                    let before = state
                    let after = at + 1

                    next <-
                        ValueSome(
                            Step.Pending(
                                Work.Then(
                                    w,
                                    fun o ->
                                        match unbox<Result<'Y, 'E>> o with
                                        | Ok y -> work (foldFrom part add finish after (add before y) rest)
                                        | Error e -> Work.Done(box (Error e: Result<'R, 'E>))
                                )
                            )
                        )

        next.Value

    /// Each part's answer, `part` given its position and the part, in order, added to `state` by `add`,
    /// and the whole made by `finish`; or the first refusal. A plain loop takes every part answered at
    /// once, so only a part that holds parts reaches the machine, and a list of any length is taken
    /// without a frame per item.
    let fold
        (part: int -> 'X -> Step<Result<'Y, 'E>>)
        (add: 'S -> 'Y -> 'S)
        (state: 'S)
        (finish: 'S -> 'R)
        (parts: 'X list)
        : Step<Result<'R, 'E>> =
        foldFrom part add finish 0 state parts

    /// Each part's answer, in order, up to the first refusal ([[fold]]).
    let collect (part: int -> 'X -> Step<Result<'Y, 'E>>) (parts: 'X list) : Step<Result<'Y list, 'E>> =
        fold part (fun acc y -> y :: acc) [] List.rev parts

    /// Every step's answer, in order: each is run, whatever the ones before it answered.
    let all (steps: Step<'T> list) : Step<'T list> =
        collect (fun _ -> map (fun x -> (Ok x: Result<'T, unit>))) steps
        |> map (Result.defaultValue [])

    /// Perform the work, with its pending continuations on a stack in the heap.
    let run (m: Step<'T>) : 'T =
        match m with
        | Step.Answered x -> x
        | Step.Pending w ->
            let pending = System.Collections.Generic.Stack<obj -> Work>()
            let mutable current = w
            let mutable answer: obj = null
            let mutable finished = false

            while not finished do
                match current with
                | Work.Then(w, k) ->
                    pending.Push k
                    current <- w
                | Work.Later f -> current <- f ()
                | Work.Done o ->
                    if pending.Count = 0 then
                        answer <- o
                        finished <- true
                    else
                        current <- pending.Pop () o

            unbox<'T> answer

/// The `step { }` expression.
type internal StepBuilder() =
    member inline _.Return(x: 'T) : Step<'T> = Step.ret x
    member inline _.ReturnFrom(m: Step<'T>) : Step<'T> = m
    member inline _.Bind(m: Step<'T>, [<InlineIfLambda>] f: 'T -> Step<'U>) : Step<'U> = Step.bind f m
    member inline _.Delay([<InlineIfLambda>] f: unit -> Step<'T>) : Step<'T> = Step.delay f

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
