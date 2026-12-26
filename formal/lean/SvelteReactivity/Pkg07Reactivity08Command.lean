/-
  Annex D.1, package 07-reactivity-08: the command `svelte-model pkg-07-reactivity-08` (sec-annex-d-core-executable), which
  runs the definitions that the theorems of the package are about.

  Input 1: { "ops": [O, ...] }, a program with `untrack` on the machine of `Pkg05DerivedEffects07Machine.lean`.
    O: { "run": P } (the host calls a function) | { "fire": i } (it calls the callback that the i-th "on" registered)
       | { "drain": true } (it performs the microtasks until there are none) | { "stop": i } (it calls the function that
       the i-th `$effect.root` returned)
    P: a list of statements over an accumulator `a`, which starts at 0 and is the result:
       { "read": i } | { "readD": d }       a += the value of source i, of derived d
       { "write": i, "v": k }               an assignment
       { "src": k } | { "der": P }          `$state(k)` | `$derived.by(P)`
       { "eff": kind, "fn": P }             kind: user, pre, root, and render, branch, boundary (a component)
       { "untrack": F, "try": text?, "show": text? }   a += `untrack(F)`; with "try", an exception is logged after the text and
                                            caught; with "show", the result is logged after the text
       { "call": P } | { "tryCall": P }     a += the result of the call; an exception of "tryCall" is logged and caught
       { "stopLast": true }                 calls the function that the last `$effect.root` of this function returned
       { "await": true } | { "micro": P } | { "on": P }   an `await`, `queueMicrotask(P)`, P is registered for later calls
       { "say": text, "a": true? } | { "who": text }   logs the text (and a; and `this` and the number of arguments)
       { "val": prim } | { "teardown": P } | { "throw": text }   returns a value, returns a function, throws
    F: P, or { "prim": "undefined" | "null" | number | { "str": text } }
  Output: { "log": [[entry, ...], ...] } (what each operation logged, then its exception if any), "bad".

  Input 2: { "vars": [[raw, E], ...], "der": [D...], "eff": [[S...]...], "ops": [O...] }, assignments on the machine of
  `Pkg05DerivedEffects02Machine.lean`; E, D and S are as in the command `pkg-05-derived-effects-02`, and raw says whether the variable is
  declared with `$state.raw`.
    O: { "assign": [i, V] } (an event handler assigns V to variable i) | { "mk": { key: E } } (an object literal is added to the list of
       objects) | { "take": i } (the value of variable i is added to that list) | { "override": [d, V] } (an assignment to a derived)
       | { "declare": d } | { "run": [S...] } | { "flush": true };  V: E, or { "o": k }, the k-th value of the list.
  Output: { "steps": [{ "eff": [runs...], "der": [evaluations...], "val": [value of each variable] }, ...] }; an object of the list is
  { "o": k }.
-/
import SvelteCore.Command
import SvelteReactivity.Pkg05DerivedEffects07Command
import SvelteReactivity.Pkg05DerivedEffects02Command
import SvelteReactivity.Pkg07Reactivity08Reqs
import SvelteReactivity.Pkg07Reactivity08Equality

namespace SvelteReactivity.Pkg07Reactivity08.Cmd

open Lean

section untrackPrograms
open SvelteReactivity.Pkg05DerivedEffects07 SvelteReactivity.Pkg05DerivedEffects07.Cmd

/-- The program of a list of statements, called with `cl`, read to a depth of `n`; `a` is the accumulator, `o` the last root. -/
def build : Nat → List Json → Call → Nat → Int → Prog
  | 0, _, _, _, _ => .throw .overflow
  | _ + 1, [], _, _, a => .ret (.prim (.num a))
  | n + 1, j :: rest, cl, o, a =>
    let fnOf (f : Json) : Pkg05DerivedEffects07.Val := match field f "prim" with
      | some p => .prim (prim p)
      | none => .fn (fun cl => build n (arr f) cl 1000000 0)
    let next := build n rest cl o
    let val (r : Except Err Prim) : Prog := match r with
      | .ok v => next (a + add v)
      | .error x => .throw x
    let caught (text : String) (r : Except Err Prim) : Prog := match r with
      | .ok v => next (a + add v)
      | .error x => .say (.str (text ++ " " ++ code x)) (next a)
    if let some i := field j "read" then .read (.src (nat i)) val
    else if let some d := field j "readD" then .read (.der (nat d)) val
    else if let some i := field j "write" then
      .write (nat i) (.num (int (j.getObjValD "v"))) (fun r => match r with | .ok _ => next a | .error x => .throw x)
    else if let some k := field j "src" then .mkSrc (.num (int k)) (fun _ => next a)
    else if let some f := field j "der" then .mkDer (fnOf f) (fun _ => next a)
    else if let some k := field j "eff" then
      .mkEff (kindOf (str k)) (fnOf (j.getObjValD "fn")) (fun r => match r with
        | .ok e => build n rest cl (if str k = "root" then e else o) a
        | .error x => .throw x)
    else if let some f := field j "untrack" then
      untrack (fnOf f) (fun r => match field j "try" with
        | some t => caught (str t) r
        | none => match r, field j "show" with
          | .ok v, some t => .say (.str (str t ++ " " ++ show_ v)) (next (a + add v))
          | r, _ => val r)
    else if let some f := field j "call" then .call false (fnOf f) .plain val
    else if let some f := field j "tryCall" then .call false (fnOf f) .plain (caught "caught")
    else if flag j "stopLast" then .stop o (fun r => match r with | .ok _ => next a | .error x => .throw x)
    else if flag j "await" then .await (next a)
    else if let some f := field j "micro" then .micro (fnOf f) (next a)
    else if let some f := field j "on" then .on (fnOf f) (fun _ => next a)
    else if let some s := field j "say" then
      .say (.str (str s ++ if flag j "a" then " " ++ toString a else "")) (next a)
    else if let some s := field j "who" then
      .say (.str (str s ++ " " ++ show_ cl.this ++ " " ++ toString cl.args.length)) (next a)
    else if let some p := field j "val" then .ret (.prim (prim p))
    else if let some f := field j "teardown" then .ret (fnOf f)
    else if let some s := field j "throw" then .throw (.user (.str (str s)))
    else .throw .missing

/-- One operation of the input. "drain" is a repetition of `Op.job`. -/
def perform (j : Json) (st : Pkg05DerivedEffects07.St) : Except String Pkg05DerivedEffects07.St :=
  if let some p := field j "run" then .ok (Pkg05DerivedEffects07.step fuel (.run (build 200 (arr p) .plain 1000000 0)) st)
  else if let some i := field j "fire" then .ok (Pkg05DerivedEffects07.step fuel (.fire (nat i)) st)
  else if flag j "drain" then .ok (drain fuel 1000 st)
  else if let some i := field j "stop" then
    let roots := (List.range st.ne).filter (fun e => decide ((st.effs e).kind = .root))
    .ok (Pkg05DerivedEffects07.step fuel (.run (.stop (roots.getD (nat i) 1000000) (fun _ => .ret (.prim .undef)))) st)
  else .error s!"unknown operation {j.compress}"

def runUntrack : List Json → Pkg05DerivedEffects07.St → Except String (List Json × Pkg05DerivedEffects07.St)
  | [], st => .ok ([], st)
  | j :: rest, st => do
    let st' ← perform j st
    let r ← runUntrack rest st'
    return (.arr ((st'.log.drop st.log.length).filterMap evJson).toArray :: r.1, r.2)

end untrackPrograms

section equalityPrograms
open SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg05DerivedEffects02.Cmd
open SvelteReactivity.Pkg07Reactivity08.Equality (VOp runV)

/-- The value of V; `objs` is the list of objects. -/
def valueOf (objs : List (JV Prim)) (j : Json) : JV Prim :=
  match j.getObjVal? "o" with
  | .ok k => objs.getD (nat k) .undef
  | .error _ => evalE [] j

/-- The operations of the machine for one operation of the input, and what is added to the list of objects. -/
def vopsOf (raw : Nat → Bool) (objs : List (JV Prim)) (w : W Prim) (j : Json) : List (VOp Prim) × List (JV Prim) :=
  if let .ok a := j.getObjVal? "assign" then
    let i := nat (idx a 0)
    ([.assign (raw i) i (valueOf objs (idx a 1))], [])
  else if let .ok a := j.getObjVal? "override" then ([.base (assignOp (nat (idx a 0)) (valueOf objs (idx a 1)))], [])
  else if let .ok (.obj m) := j.getObjVal? "mk" then
    ([.base (.handler (.act (.obj (m.toList.map (fun p => (p.1, evalE [] p.2)))) Code.done))], [.obj w.st.heap.length])
  else if let .ok i := j.getObjVal? "take" then ([], [w.st.d.sval (nat i)])
  else ([.base (opOf j)], [])

/-- A value as JSON; an object is its index in the list of objects. -/
def showV (objs : List (JV Prim)) (st : Pkg05DerivedEffects02.St Prim) (v : JV Prim) : Json :=
  match v with
  | .obj _ => match objs.idxOf? v with
    | some k => Json.mkObj [("o", toJson k)]
    | none => Json.str "another object"
  | v => valJ st v

def runEquality (j : Json) : Json :=
  let vars := (arr (j.getObjValD "vars")).toArray
  let raw := fun (i : Nat) => match idx (vars.getD i Json.null) 0 with | .bool b => b | _ => false
  let g := graphOf j
  let nd := (arr (j.getObjValD "der")).length
  let w0 : W Prim := W.init (vars.toList.map (fun v => evalE [] (idx v 1)))
  let step := fun (acc : List Json × List (JV Prim) × W Prim) (o : Json) =>
    let q := vopsOf raw acc.2.1 acc.2.2 o
    let w := runV g acc.2.2 q.1
    let objs := acc.2.1 ++ q.2
    (acc.1 ++ [Json.mkObj [
      ("eff", Json.arr ((List.range g.nEff).map (fun e => toJson (w.eruns e))).toArray),
      ("der", Json.arr ((List.range nd).map (fun d => toJson (w.st.d.runs d))).toArray),
      ("val", Json.arr ((List.range vars.size).map (fun i => showV objs w.st (w.st.d.sval i))).toArray)]], objs, w)
  Json.mkObj [("steps", Json.arr ((arr (j.getObjValD "ops")).foldl step ([], [], w0)).1.toArray)]

end equalityPrograms

def run (j : Json) : Except String Json := do
  if (j.getObjVal? "vars").isOk then return runEquality j
  let (log, st) ← runUntrack (Pkg05DerivedEffects07.Cmd.arr (j.getObjValD "ops")) Pkg05DerivedEffects07.init
  return Json.mkObj [("log", .arr log.toArray), ("bad", .bool st.bad)]

/-- The commands of the package. -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-08"
     summary := "untrack and reads outside reactions; assignments of equal and other values to $state and $state.raw variables (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg07Reactivity08.Cmd
