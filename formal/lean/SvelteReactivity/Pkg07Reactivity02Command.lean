/-
  Annex D.1, package 07-reactivity-02: the command `svelte-model pkg-07-reactivity-02`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package on a
  program given as JSON: the flush of `Pkg05DerivedEffects06Flush.lean` with its history `flushT`, and
  DestroyEffect outside a flush with its history `destroyTopS`. The values of the teardown reads are
  those that TeardownValue computes (`tdValue`).

    { "src": [v...], "der": [D...], "eff": [E...], "ops": [O...], "limit": n? }

  The effects are numbered from 0 in tree order: `{"kind": "root"}` (an `$effect.root` without parent)
  or `{"kind": "user" | "pre", "parent": p, "body": [S...], "td": [S...]?}`. A signal is {"s": i} or
  {"d": j}; a statement S is {"read": sig}, {"readU": sig} (inside `untrack`) or {"write": [i, X]}, with
  the expressions X of `svelte-model machine`. A run performs its body, then creates its children. A
  derived D is {"fn": "sum" | "half" | "if", "reads": [sig...]}: the sum of its reads, half of it
  rounded down, or its second read if the first is not 0 and its third read otherwise. An operation is
  {"set": [i, v]}, {"flush": true} or {"destroy": e} (e a root).
  `limit` is the number of rounds after which a flush gives up (1000 if it is absent, sec-flushbatch).
  Output: for each flush or destruction, whether it returned normally, the runs and the teardown calls
  with the instance of the effect, the values that the teardowns read ("tdr", in order), and the values
  of the sources.
-/
import SvelteReactivity.Pkg07Reactivity02Reqs
import SvelteReactivity.Pkg05DerivedEffects06Command

namespace SvelteReactivity.Pkg07Reactivity02.Cmd

open Lean SvelteReactivity SvelteReactivity.XM.Cmd
open SvelteReactivity.Pkg05DerivedEffects06 (HE)
open SvelteReactivity.Pkg05DerivedEffects06.Cmd (mkEff written queueOf)

/-- The function of a derived (sec-createderived): it reads its signals, `env` holds the values so far,
  and `f` gives the result. -/
def mkDer (f : List Int → Int) : List Sig → List Int → Prog Int
  | [], env => .pure (f env)
  | s :: rest, env => .read s (fun v => mkDer f rest (env ++ [v]))

/-- The function of a derived of a program (sec-annex-d-core-executable): the reads of "if" depend on
  the value of the first one. -/
def der (j : Json) : Prog Int :=
  let reads := (arr (j.getObjValD "reads")).map parseSig
  match (j.getObjValAs? String "fn").toOption.getD "sum", reads with
  | "if", [c, a, b] => .read c (fun v => if v ≠ 0 then .read a .pure else .read b .pure)
  | "half", l => mkDer (fun env => env.foldl (· + ·) 0 / 2) l []
  | _, l => mkDer (fun env => env.foldl (· + ·) 0) l []

/-- The graph of a program (sec-annex-d-core-executable). -/
def graphOf (j : Json) : Graph Int :=
  let effs := (arr (j.getObjValD "eff")).toArray
  let ders := (arr (j.getObjValD "der")).toArray
  let at' := fun (e : Nat) => effs.getD e Json.null
  { fn := fun k => der (ders.getD k Json.null),
    eff := fun e => mkEff (arr ((at' e).getObjValD "body")) [],
    nEff := effs.size,
    parent := fun e => ((at' e).getObjValAs? Nat "parent").toOption,
    kind := fun e => match ((at' e).getObjValAs? String "kind").toOption.getD "user" with
      | "root" => .root
      | "pre" => .pre
      | _ => .user,
    teardown := fun e _ => match (at' e).getObjVal? "td" with
      | .ok t => some (mkEff (arr t) [])
      | .error _ => none }

open SvelteReactivity.Pkg05DerivedEffects06 in
/-- The user effects that each batch of a flush collects although they are clean (`userRunQ`), as
  `Pkg05DerivedEffects06.Cmd.queued`, which leaves one case out: a write of a teardown (of the effect `x`
  that runs again, or of its children) is made before the run of `x` is ActiveReaction, so step 3 of
  ScheduleEffect (sec-scheduleeffect) also puts `x` itself in [[Unprocessed]] if it depends on the
  source. The next batch then collects `x`, and runs it if an earlier effect of that batch makes it
  dirty. `q` is the [[Unprocessed]] list of the batch and `d` the effects whose status is `dirty`. -/
def queuedT (g : Graph Int) (m : Nat) : Nat → St Int → List Nat → List Nat → List (Nat × List Nat)
  | 0, _, _, _ => []
  | fuel + 1, st, q, d =>
    if settled st then [] else
    let users := userList g
    let (p, d) := (travList g).foldl (fun (a, d) x =>
      let b := visit g a x
      let w := written m a b
      (b, d ++ users.filter (fun y => w.any (fun i => directEff a (.src i) y))))
      ({ st with sched := [], again := false }, d)
    if p.exc then [] else
    if p.again then queuedT g m fuel { p with mid := true } q d else
    let (_, q', d') := (userRunQ g (fun _ => q) p).foldl (fun (a, q', d') x =>
      let b := visitC g (gen p) a x
      let t := if gen a x = gen p x ∧ a.live x = true ∧ (isDirtyEff g a x).1 = true then
        runTeardown g false x (destroyKids g (destroyable g x) x a) else a
      let wt := written m a t
      let wb := written m t b
      let out := users.filter (fun y => !(decide (x < y) && d.contains y) &&
        (wt.any (fun i => affEff a (.src i) y) || (decide (y ≠ x) && wb.any (fun i => affEff a (.src i) y))))
      (b, q' ++ out, if b.effStatus x = .dirty then x :: d' else d'))
      ({ p with prev := fun _ => none }, [], [])
    let st' := Pkg05DerivedEffects06.commit g (fun _ => q) p
    if st'.exc then [] else (p.ev.length, q) :: queuedT g m fuel st' q' d'

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let g := graphOf j
  let n := g.nEff
  let step := fun (acc : List Json × St Int × Array Nat) (p : Json × Nat) =>
    let (out, st, cnt) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      (out, SvelteReactivity.set g st ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0), cnt)
    else
      let (ok, st', h) : Bool × St Int × List (HE Int) :=
        if let .ok e := o.getObjValAs? Nat "destroy" then
          (true, destroyTop g e st, vals g (destroyTopS g e st).2)
        else
          let tab := (queuedT g src.length limit (Pkg05DerivedEffects06.flushStart st) [] []).filter (fun x => !x.2.isEmpty)
          let Q := queueOf tab
          let h := (flushT g Q limit 100 st).flatMap Phase.log
          match Pkg05DerivedEffects06.flush g Q limit 100 st with
          | .ok s => (true, s, h)
          | .depthExceeded s => (false, s, h)
          | .error s => (false, s, h)
      let (cnt', ev) := Once.Cmd.obs cnt (st'.ev.drop st.ev.length)
      (out ++ [Json.mkObj [("op", toJson k), ("ok", Json.bool ok), ("events", Json.arr ev.toArray),
        ("tdr", Json.arr (h.filterMap (fun x => match x with | .rd _ v => some (toJson v) | _ => none)).toArray),
        ("src", Json.arr ((List.range src.length).map (fun i => toJson (st'.src.val i))).toArray)]], st', cnt')
  let cnt0 : Array Nat := (List.range n).toArray.map (fun e => if g.parent e = none then 1 else 0)
  let (out, _, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step
    ([], SvelteReactivity.init g (fun i => src.getD i 0), cnt0)
  .ok (Json.mkObj [("steps", Json.arr out.toArray)])

/-- The command of the package 07-reactivity-02 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-02",
     summary := "run a program of effects whose teardowns read and write, in flushes of several batches and outside a flush, and print what every teardown read (Annex D.1, package 07-reactivity-02)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity02.Cmd
