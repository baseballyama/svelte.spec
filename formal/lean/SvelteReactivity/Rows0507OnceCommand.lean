/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): the
  command `svelte-model run-once` (sec-annex-d-core-executable). It runs a program of nested
  effects in the base machine (`Lifecycle.lean`) and prints, after each `flushSync()` and after
  the destruction of the root, the runs and teardown calls of the effects, each with the instance
  of the effect (how many times the effect of that number had been created before), and whether
  the events of each flush are accepted by the once automaton (`onceRun`, the property that
  `flush_runs_once` proves when no function sets a source).

  Input: `{ "src": [int], "der": [Dv], "eff": [E], "ops": [O] }`. A derived `Dv` is
  `{ "reads": [R] }` (sec-createderived): it reads sources and deriveds with a smaller number and
  returns the sum of the values read. Effect `0` is the root (an `$effect.root`,
  kind `root`, no parent, no reads, no teardown). An effect `E` is
  `{ "parent": p, "kind": "user" | "pre", "reads": [R], "td": bool }`: its parent (an effect with
  a smaller number; the numbering is the tree order, sec-reactivity-effect-records), its kind
  (`$effect` or `$effect.pre`, sec-reactivity-effect-kinds), the sources its function reads (a
  read `R` is `{"r": i}`, Get of source `i`, or `{"d": j}`, Get of derived `j`, sec-get, with an
  optional condition `"if": [k, c]`:
  made only when the `k`-th value read is `c`), and whether its run returns a teardown that does
  nothing but is observed (sec-runteardown). A run creates its children after its reads
  (sec-createeffect). An operation `O` is `{"set": [i, v]}` (sec-set), `{"flush": true}`
  (`flushSync()`, sec-flush) or `{"destroy": true}` (the cleanup of the root, sec-destroyeffect).
  Each step of the output also gives, for each derived, how many times its function ran in the
  step (the instrumentation `DSt.runs`; `flush_derived_once` bounds it by one when no function sets
  a source).
-/
import SvelteReactivity.Rows0507OnceFlush
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.Once.Cmd

open Lean SvelteReactivity SvelteReactivity.Once SvelteReactivity.XM.Cmd

/-- A read (Get, sec-get) of an effect function or of a derived, with its optional condition
  (the input format of sec-annex-d-core-executable). -/
structure Rd where
  s : Sig
  cond : Option (Nat × Int)

/-- The function of an effect (sec-createeffect): its reads (sec-get); `env` holds the values
  read so far. -/
def mkFn : List Rd → List Int → Eff Int
  | [], _ => .done
  | r :: rest, env =>
    let go := match r.cond with
      | none => true
      | some (k, x) => env.getD k 0 == x
    if go then .read r.s (fun v => mkFn rest (env ++ [v])) else mkFn rest (env ++ [0])

/-- The function of a derived (sec-createderived): its reads (sec-get, sources or deriveds with a
  smaller number), with their conditions; it returns the sum of the values read. -/
def mkProg : List Rd → List Int → Prog Int
  | [], env => .pure (env.foldl (· + ·) 0)
  | r :: rest, env =>
    let go := match r.cond with
      | none => true
      | some (k, x) => env.getD k 0 == x
    if go then .read r.s (fun v => mkProg rest (env ++ [v])) else mkProg rest (env ++ [0])

/-- Parses a read `{"r": i}` or `{"d": j}` with an optional `"if": [k, c]` (sec-get; the input
  format of sec-annex-d-core-executable). -/
def parseRd (j : Json) : Rd :=
  let c := match j.getObjVal? "if" with
    | .ok cj => some ((idx cj 0).getNat?.toOption.getD 0, (idx cj 1).getInt?.toOption.getD 0)
    | .error _ => none
  let s := match j.getObjValAs? Nat "d" with
    | .ok k => Sig.der k
    | .error _ => Sig.src ((j.getObjValAs? Nat "r").toOption.getD 0)
  ⟨s, c⟩

/-- The runs (sec-runeffect) and teardown calls (sec-runteardown) among the events `L`, with the
  instance of each effect, given how many times each effect had been created before
  (sec-createeffect; `cnt`, with the top-level effects created once by `init`). -/
def obs (cnt : Array Nat) : List Event → Array Nat × List Json
  | [] => (cnt, [])
  | .create e :: l => obs (cnt.modify e (· + 1)) l
  | .run e _ :: l =>
    let (c, out) := obs cnt l
    (c, Json.arr #[Json.str "run", toJson e, toJson (cnt.getD e 1 - 1)] :: out)
  | .teardown e _ :: l =>
    let (c, out) := obs cnt l
    (c, Json.arr #[Json.str "td", toJson e, toJson (cnt.getD e 1 - 1)] :: out)
  | _ :: l => obs cnt l

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let effs := (arr (j.getObjValD "eff")).toArray
  let n := effs.size + 1
  let par := fun (e : Nat) => if e = 0 then none else
    some ((effs.getD (e - 1) Json.null).getObjValAs? Nat "parent" |>.toOption.getD 0)
  let kd := fun (e : Nat) => if e = 0 then Kind.root else
    match (effs.getD (e - 1) Json.null).getObjValAs? String "kind" |>.toOption.getD "user" with
    | "pre" => Kind.pre
    | _ => Kind.user
  let rds := fun (e : Nat) => if e = 0 then [] else
    (arr ((effs.getD (e - 1) Json.null).getObjValD "reads")).map parseRd
  let tdb := fun (e : Nat) => e ≠ 0 &&
    ((effs.getD (e - 1) Json.null).getObjValAs? Bool "td" |>.toOption.getD false)
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let ders := (arr (j.getObjValD "der")).toArray.map (fun d => (arr (d.getObjValD "reads")).map parseRd)
  let g : Graph Int :=
    { fn := fun k => mkProg (ders.getD k []) [],
      eff := fun e => mkFn (rds e) [],
      nEff := n,
      parent := par,
      kind := kd,
      teardown := fun e _ => if tdb e then some .done else none }
  let st0 := SvelteReactivity.init g (fun i => src.getD i 0)
  let cnt0 : Array Nat := (List.range n).toArray.map (fun e => if par e = none then 1 else 0)
  let step := fun (acc : List Json × Bool × St Int × Array Nat) (p : Json × Nat) =>
    let (out, ok, st, cnt) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      let i := (idx a 0).getNat?.toOption.getD 0
      let v := (idx a 1).getInt?.toOption.getD 0
      (out, ok, SvelteReactivity.set g st i v, cnt)
    else
      let (res, st', err) : String × St Int × Bool :=
        if (o.getObjValAs? Bool "destroy").toOption.getD false then ("ok", destroyTop g 0 st, false)
        else match flush g limit st with
          | .ok s => ("ok", s, false)
          | .depthExceeded s => ("depth", s, true)
          | .error s => ("error", s, true)
      let L := st'.ev.drop st.ev.length
      let (cnt', ev) := obs cnt L
      let evals := (List.range ders.size).map (fun d => toJson (st'.ds.runs d - st.ds.runs d))
      (out ++ [Json.mkObj [("op", Json.num k), ("result", Json.str res), ("events", Json.arr ev.toArray),
        ("evals", Json.arr evals.toArray),
        ("once", Json.bool (onceRun (fun _ => false) L).isSome)]], ok && !err, st', cnt')
  let (out, ok, _, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], true, st0, cnt0)
  return Json.mkObj [("ok", Json.bool ok), ("steps", Json.arr out.toArray)]

/-- The command of the run-once bound (`svelte-model run-once`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "run-once",
     summary := "run a program of nested $effect and $effect.pre effects under an $effect.root in the base reactivity machine and print, after each flushSync() and the destruction of the root, the runs and teardown calls with the instance of each effect, and whether each effect ran at most once since its creation (Annex D.1)",
     run := run }]

end SvelteReactivity.Once.Cmd
