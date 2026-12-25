/-
  Annex D.1, package 01-source-text-04 (sec-annex-d-lean-script-labels): the commands `module-labels`
  and `module-await` of `svelte-model` (sec-annex-d-core-executable).

  `module-labels` evaluates a Svelte module with labelled statements, mounts a component that imports
  it, and performs operations. Input: { "vals", "items", "script": { "runes", "items" }, "ops" }, with
  the statements, the expressions and the operations of `script-labels`. Output: { "module",
  "mount", "ops", "vals", "ecma" }: what the evaluation of the module, the mount and each operation
  write to the console; the final values of the state variables; and what one evaluation of the
  module by ECMA-262 writes.

  `module-await` evaluates a module with top-level `await`s and then its importer. Input:
  { "promises": [{ "ok": v } | { "error": v }, ...], "stmts": [T, ...], "importer": E }. A statement T is
  { "log": E }, { "set": [x, E] }, { "throw": E }, { "await": [x, E] }, { "awaitPromise": [x, p] },
  { "if": [E, [T, ...], [T, ...]] }, { "forAwait": [x, [E, ...], [T, ...]] } or
  { "try": [[T, ...], x, [T, ...]] }; { "v": x } in an expression is the variable `x`, 0 at first.
  Output: { "steps", "uncaught", "ecma" }: the console after the first task and after each turn of the
  microtask queue, with that of the importer in the last one; the exceptions reported; and
  { "log", "turns", "exc", "importer" } of the evaluation by ECMA-262, with the value of the importer.
-/
import SvelteReactivity.Pkg01SourceText04Labels
import SvelteReactivity.Pkg01SourceText04Await
import SvelteReactivity.Pkg01SourceText02LabelsCommand

namespace SvelteReactivity.Pkg01SourceText04.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg01SourceText02
open SvelteReactivity.Pkg01SourceText02.Cmd SvelteReactivity.Pkg07Reactivity01

/-- Runs `module-labels` (req source.module.labeled-dollar). -/
def runLabels (j : Json) : Except String Json := do
  let items := (← parseScript (Json.mkObj [("runes", true), ("items", ← j.getObjVal? "items")])).items
  let S ← parseScript (← j.getObjVal? "script")
  let vals ← j.getObjValAs? (List Nat) "vals"
  let ops ← (← (← j.getObjVal? "ops").getArr?).toList.mapM parseLater
  let v0 : Nat → Nat := fun i => if i = 0 then 0 else vals.getD (i - 1) 0
  let sm := evalModule S items (10000 + moduleFuel items) (MS.init v0)
  let st0 := (TopOp.mount 0 (10000 + S.fuel)).run (component S) sm
  let (outs, st) := ops.foldl (fun (acc : List Json × MS Nat Unit Unit) o =>
    let st' := o.op.run (component S) acc.2
    (acc.1 ++ [toJson ((console st').drop (console acc.2).length)], st')) ([], st0)
  return Json.mkObj [("module", toJson (console sm)),
    ("mount", toJson ((console st0).drop (console sm).length)),
    ("ops", Json.arr outs.toArray), ("vals", toJson ((List.range vals.length).map (envOf st))),
    ("ecma", toJson (ecma items fun i => v0 (i + 1)).out)]

/-- The parameters of the host: no effect, and natural numbers as values. -/
def cfg : Cfg Nat Unit Unit Nat where
  g := component ⟨true, []⟩
  undef := 0
  truthy v := v != 0
  truthy_undef := rfl
  typeErr := 0
  flushErr := 0
  fuel := 100

/-- A statement of `module-await`, with `n` promises. -/
partial def parseT (n : Nat) (j : Json) : Except String (TS Nat n) := do
  let block (j : Json) : Except String (TS Nat n) := do
    return (← (← j.getArr?).toList.mapM (parseT n)).foldr .seq .skip
  if let .ok e := j.getObjVal? "log" then return .log (← parseExp e).val
  else if let .ok (.arr #[x, e]) := j.getObjVal? "set" then return .set (← x.getNat?) (← parseExp e).val
  else if let .ok e := j.getObjVal? "throw" then return .throw (← parseExp e).val
  else if let .ok (.arr #[x, e]) := j.getObjVal? "await" then
    return .awaitV (← x.getNat?) (← parseExp e).val
  else if let .ok (.arr #[x, p]) := j.getObjVal? "awaitPromise" then
    let p ← p.getNat?
    if h : p < n then return .awaitP (← x.getNat?) ⟨p, h⟩ else .error s!"unknown promise {p}"
  else if let .ok (.arr #[e, a, b]) := j.getObjVal? "if" then
    let e ← parseExp e
    return .ite (fun env => e.val env != 0) (← block a) (← block b)
  else if let .ok (.arr #[x, es, a]) := j.getObjVal? "forAwait" then
    let es ← (← es.getArr?).toList.mapM parseExp
    return .forAwait (← x.getNat?) (fun env => es.map (·.val env)) (← block a)
  else if let .ok (.arr #[a, x, b]) := j.getObjVal? "try" then
    return .tryCatch (← block a) (← x.getNat?) (← block b)
  else .error s!"unknown statement {j.compress}"

/-- The outcome of a promise of `module-await`. -/
def parseP (j : Json) : Except String (Except Nat Nat) :=
  if let .ok v := j.getObjValAs? Nat "ok" then .ok (.ok v)
  else if let .ok v := j.getObjValAs? Nat "error" then .ok (.error v)
  else .error s!"unknown promise {j.compress}"

/-- The logged values of a state of the host. -/
def logged (w : W Nat Unit Unit Nat) : List Nat := w.log.filterMap fun
  | .out v => some v
  | _ => none

/-- The exceptions that a state of the host has reported. -/
def uncaught (w : W Nat Unit Unit Nat) : List Nat := w.log.filterMap fun
  | .uncaught v => some v
  | _ => none

/-- The state in which the promises have the outcomes `ps`. -/
def start (ps : List (Except Nat Nat)) : W Nat Unit Unit Nat :=
  { W.init (fun _ => 0) with proms := ps.map .done }

theorem start_settled (ps : List (Except Nat Nat)) : Settled (fun p : Fin ps.length => ps[p]) (start ps) := by
  intro p
  show (ps.map _)[p.val]? = _
  rw [List.getElem?_map, List.getElem?_eq_getElem p.isLt]; rfl

/-- Runs `module-await` (req source.module.top-level-await). -/
def runAwait (j : Json) : Except String Json := do
  let ps ← (← (← j.getObjVal? "promises").getArr?).toList.mapM parseP
  let s := (← (← (← j.getObjVal? "stmts").getArr?).toList.mapM (parseT ps.length)).foldr .seq .skip
  let e ← parseExp (← j.getObjVal? "importer")
  let r := ecmaAwait (fun p : Fin ps.length => ps[p]) s fun _ => 0
  let w0 := task cfg (moduleTask cfg.undef s (fun env => .log (e.val env) (.ret 0)) fun _ => 0) (start ps)
  let steps := (List.range (r.turns + 1)).map fun n => microtasks cfg n w0
  return Json.mkObj [("steps", toJson (steps.map logged)),
    ("uncaught", toJson ((steps.getLast?.map uncaught).getD [])),
    ("ecma", Json.mkObj [("log", toJson r.log), ("turns", toJson r.turns), ("exc", toJson r.exc),
      ("importer", toJson (e.val r.env))])]

/-- The commands (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "module-labels",
     summary := "evaluate a Svelte module with labelled statements, mount a component that imports it, and report the output of each step (Annex D.1, package 01-source-text-04)",
     run := runLabels },
   { name := "module-await",
     summary := "evaluate a Svelte module with top-level awaits and its importer, and report the output after each microtask (Annex D.1, package 01-source-text-04)",
     run := runAwait }]

end SvelteReactivity.Pkg01SourceText04.Cmd
