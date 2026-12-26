/-
  Annex D.1, package 07-reactivity-06: the command `svelte-model pkg-07-reactivity-06`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package on a program
  given as JSON and prints which effects run and which deriveds are evaluated, in order.

    { "src": [v...], "der": [D...], "eff": [E...], "ops": [O...] }    the machine of `Lifecycle.lean`
    { "machine": P }    a program P of `svelte-model machine`, whose runs nest (`XM.go`)

  An effect is `{"kind": "user" | "pre", "body": [S...], "td": [S...]?}`; the effects have no parent. A
  signal is {"s": i} or {"d": j}; a statement S is {"read": sig}, {"readU": sig} (inside `untrack`),
  {"write": [i, X]}, {"throw": true} or {"if": [k, [S...], [S...]]}, which goes on with the first list if
  the k-th value read is not 0 and with the second one otherwise; the expressions X are those of
  `svelte-model machine`. A derived D is {"fn": "sum" | "half" | "if", "reads": [sig...]}, as in
  `svelte-model pkg-07-reactivity-02`. An operation is {"set": [i, v]}, {"get": sig} or {"flush": true}.
  Output: for each operation, whether it returned normally, its events ("e" and an effect that runs, or
  "d" and the deriveds that one read or one step of a check evaluates, in no order) and the values of the
  sources.

  A `set` is `setOut`: the write of code outside any reaction, which makes the effects that it schedules
  `maybe-dirty` (step 4 of sec-scheduleeffect).

  The events are read off the states: a visit is `isDirtyEff` and then `runEffect`, and the deriveds
  evaluated by a step are those whose count `runs` it changes. The command checks that its final state is
  the one of `flush`.
-/
import SvelteReactivity.Pkg07Reactivity06Sched
import SvelteReactivity.Pkg07Reactivity02Command

namespace SvelteReactivity.Pkg07Reactivity06.Cmd

open Lean SvelteReactivity SvelteReactivity.XM.Cmd
open SvelteReactivity.Pkg05DerivedEffects06 (beforeFn)

/-- The function of an effect or its teardown; `n` bounds the nesting of the statements. -/
def mkEff : Nat → List Json → List Int → Eff Int
  | _, [], _ => .done
  | 0, _, _ => .done
  | n + 1, j :: rest, env =>
    if let .ok s := j.getObjVal? "read" then .read (parseSig s) (fun v => mkEff n rest (env ++ [v]))
    else if let .ok s := j.getObjVal? "readU" then .readU (parseSig s) (fun v => mkEff n rest (env ++ [v]))
    else if let .ok a := j.getObjVal? "write" then
      .write ((idx a 0).getNat?.toOption.getD 0) ((parseEx (idx a 1)).eval env) (mkEff n rest env)
    else if let .ok a := j.getObjVal? "if" then
      let c := env.getD ((idx a 0).getNat?.toOption.getD 0) 0
      mkEff n (arr (idx a (if c ≠ 0 then 1 else 2)) ++ rest) env
    else if (j.getObjVal? "throw").isOk then .throw
    else mkEff n rest env

/-- The graph of a program (sec-annex-d-core-executable). -/
def graphOf (j : Json) : Graph Int :=
  let effs := (arr (j.getObjValD "eff")).toArray
  let ders := (arr (j.getObjValD "der")).toArray
  let at' := fun (e : Nat) => effs.getD e Json.null
  { fn := fun k => Pkg07Reactivity02.Cmd.der (ders.getD k Json.null),
    eff := fun e => mkEff 1000 (arr ((at' e).getObjValD "body")) [],
    nEff := effs.size,
    parent := fun _ => none,
    kind := fun e => match ((at' e).getObjValAs? String "kind").toOption.getD "user" with
      | "pre" => .pre
      | _ => .user,
    teardown := fun e _ => match (at' e).getObjVal? "td" with
      | .ok t => some (mkEff 1000 (arr t) [])
      | .error _ => none }

/-- An event: an effect runs, or deriveds are evaluated. -/
inductive Ev where
  | eff (e : Nat)
  | der (l : List Nat)

/-- An event in the output (sec-annex-d-core-executable). -/
def Ev.json : Ev → Json
  | .eff e => Json.arr #[Json.str "e", .num e]
  | .der l => Json.arr (#[Json.str "d"] ++ (l.map (fun k => toJson k)).toArray)

/-- The deriveds below `n` that were evaluated between `a` and `b`. -/
def evals (n : Nat) (a b : DSt Int) : List Ev :=
  match (List.range n).flatMap (fun k => List.replicate (b.runs k - a.runs k) k) with
  | [] => []
  | l => [.der l]

/-- The evaluations of `checkAt`, dependency by dependency (step 4.b of sec-isdirty). -/
def checkEvs (g : Graph Int) (n : Nat) (σ : Src Int) : List (Dep Int) → DSt Int → List Ev
  | [], _ => []
  | d :: rest, ds =>
    let r := checkAt g σ [] [d] ds
    evals n ds r.2 ++ if r.1 then [] else checkEvs g n σ rest r.2

/-- The evaluations of the reads of a run, by the recursion of `execEff` (as `execTrail`). -/
def execEvs (g : Graph Int) (n e : Nat) : Eff Int → List (Dep Int) → St Int → List Ev
  | .done, _, _ => []
  | .throw, _, _ => []
  | .read s k, acc, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    evals n st.ds r.1 ++ execEvs g n e (k r.2) (record acc s (curVer st.src r.1 s) r.2) { st with ds := r.1 }
  | .readU s k, acc, st =>
    let r := getU g st.src [sigs acc] s st.ds
    evals n st.ds r.1 ++ execEvs g n e (k r.2) acc { st with ds := r.1 }
  | .write i v next, acc, st => execEvs g n e next acc (setBy g e st i v)

/-- The events of `visit g st e` (step 2.e of sec-traverseeffecttree, step 1.d of sec-runusereffects). -/
def visitEvs (g : Graph Int) (n : Nat) (st : St Int) (e : Nat) : List Ev :=
  if st.exc || !st.live e then [] else
  let c := if st.effStatus e = .maybeDirty then checkEvs g n st.src (st.effDeps e) st.ds else []
  let r := isDirtyEff g st e
  c ++ if r.1 then .eff e :: execEvs g n e (g.eff e) [] (runStart e (beforeFn g e r.2)) else []

/-- The events of the visits of a list of effects, and the state after them. -/
def visitsEvs (g : Graph Int) (n : Nat) (l : List Nat) (st : St Int) : List Ev × St Int :=
  l.foldl (fun (evs, a) e => (evs ++ visitEvs g n a e, visit g a e)) ([], st)

/-- The events of `flushLoop` (sec-flushbatch), and the state after it. -/
def loopEvs (g : Graph Int) (n : Nat) : Nat → St Int → List Ev × St Int
  | 0, st => ([], st)
  | m + 1, st =>
    if st.sched = [] ∧ st.mid = false then ([], st) else
    let (e1, _) := visitsEvs g n (travList g) { st with sched := [], again := false }
    let p := pass g st
    let e2 := if p.exc ∨ p.again then [] else (visitsEvs g n (userRun g p) { p with prev := fun _ => none }).1
    let st1 := step g st
    if st1.exc then (e1 ++ e2, st1) else
    let (e3, st2) := loopEvs g n m st1
    (e1 ++ e2 ++ e3, st2)

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  if let .ok p := j.getObjVal? "machine" then XM.Cmd.run p else
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let n := (arr (j.getObjValD "der")).length
  let limit := 1000
  let g := graphOf j
  let mut st := SvelteReactivity.init g (fun i => src.getD i 0)
  let mut out : Array Json := #[]
  for o in arr (j.getObjValD "ops") do
    let mut ok := true
    let mut evs : List Ev := []
    if let .ok a := o.getObjVal? "set" then
      let st' := setOut g st ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0)
      evs := evals n st.ds st'.ds
      st := st'
    else if let .ok s := o.getObjVal? "get" then
      let r := SvelteReactivity.get g st.src (parseSig s) st.ds
      evs := evals n st.ds r.1
      st := { st with ds := r.1 }
    else
      let (e, a) := loopEvs g n limit { st with flushing := true, tview := st.prev, mid := false, exc := false }
      evs := e
      let r := SvelteReactivity.flush g limit st
      ok := match r with | .ok _ => true | _ => false
      st := outState r
      if (List.range n).any (fun k => a.ds.runs k ≠ st.ds.runs k) || a.log ≠ st.log then
        throw "the events are not those of the flush"
    out := out.push (Json.mkObj [("ok", Json.bool ok), ("events", Json.arr (evs.map Ev.json).toArray),
      ("src", Json.arr ((List.range src.length).map (fun i => toJson (st.src.val i))).toArray)])
  return Json.mkObj [("steps", Json.arr out)]

/-- The command of the package 07-reactivity-06 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-06",
     summary := "run a program of effects and deriveds, and print which effects run and which deriveds are evaluated, in order (Annex D.1, package 07-reactivity-06)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity06.Cmd
