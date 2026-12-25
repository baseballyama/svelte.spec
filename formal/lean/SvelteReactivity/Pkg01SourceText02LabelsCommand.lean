/-
  Annex D.1, labelled statements at the top level of the instance script
  (sec-annex-d-lean-script-labels): the command `svelte-model script-labels`
  (sec-annex-d-core-executable), which mounts a component whose instance script is given as JSON on
  the machine and performs operations.

  Input: { "runes": bool, "vals": [n, ...], "items": [{ "label": string?, "body": S }, ...],
           "ops": [{ "set": [i, n] } | { "flush": true }, ...] }
  A statement S is { "log": E }, { "set": [i, E] }, { "if": [E, S, S] }, { "block": [S, ...] },
  { "label": [string, S] } or { "break": string }; an expression E is a number, { "v": i } (a state
  variable) or { "add": [E, E] }.
  Output: { "ordinary", "mount", "ops", "vals", "ecma" }: whether no statement is a legacy reactive
  statement; what the mount writes to the console; what each operation writes; the final values of
  the state variables; and the output of one evaluation by ECMA-262 (`ev`).
-/
import SvelteReactivity.Pkg01SourceText02Labels
import SvelteCore

namespace SvelteReactivity.Pkg01SourceText02.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg01SourceText02

/-- An expression (sec-annex-d-core-executable). -/
partial def parseExp (j : Json) : Except String Exp :=
  if let .ok n := j.getNat? then .ok (.num n)
  else if let .ok i := j.getObjValAs? Nat "v" then .ok (.var i)
  else if let .ok (.arr #[a, b]) := j.getObjVal? "add" then do return .add (← parseExp a) (← parseExp b)
  else .error s!"unknown expression {j.compress}"

/-- A statement (sec-annex-d-core-executable). -/
partial def parseStm (j : Json) : Except String Stm :=
  if let .ok e := j.getObjVal? "log" then do return .log (← parseExp e)
  else if let .ok (.arr #[i, e]) := j.getObjVal? "set" then do return .set (← i.getNat?) (← parseExp e)
  else if let .ok (.arr #[c, a, b]) := j.getObjVal? "if" then do
    return .cond (← parseExp c) (← parseStm a) (← parseStm b)
  else if let .ok (.arr ss) := j.getObjVal? "block" then do return block (← ss.toList.mapM parseStm)
  else if let .ok (.arr #[l, s]) := j.getObjVal? "label" then do return .labeled (← l.getStr?) (← parseStm s)
  else if let .ok l := j.getObjValAs? String "break" then .ok (.brk l)
  else .error s!"unknown statement {j.compress}"

/-- The script of the input (sec-mode-determination). -/
def parseScript (j : Json) : Except String Script := do
  let items ← (← (← j.getObjVal? "items").getArr?).toList.mapM fun it => do
    return (⟨(it.getObjValAs? String "label").toOption, ← parseStm (← it.getObjVal? "body")⟩ : Item)
  return ⟨← j.getObjValAs? Bool "runes", items⟩

/-- An operation after the mount. -/
def parseLater (j : Json) : Except String Later :=
  if let .ok (.arr #[i, v]) := j.getObjVal? "set" then do return .set (← i.getNat?) (← v.getNat?)
  else .ok (.flush 10000)

/-- Whether no statement of the script is a legacy reactive statement (`Script.Ordinary`,
  req mode.runes.other-labels). -/
def ordinaryB (S : Script) : Bool := S.runes || S.items.all fun it => it.label != some "$"

theorem ordinaryB_iff (S : Script) : ordinaryB S = true ↔ S.Ordinary := by
  unfold ordinaryB Script.Ordinary
  simp [Bool.or_eq_true, List.all_eq_true]

/-- Runs the program (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let S ← parseScript j
  let vals ← j.getObjValAs? (List Nat) "vals"
  let ops ← (← (← j.getObjVal? "ops").getArr?).toList.mapM parseLater
  let v0 : Nat → Nat := fun i => if i = 0 then 0 else vals.getD (i - 1) 0
  let st0 := (TopOp.mount 0 (10000 + S.fuel)).run (component S) (MS.init v0)
  let (outs, st) := ops.foldl (fun (acc : List Json × MS Nat Unit Unit) o =>
    let st' := o.op.run (component S) acc.2
    (acc.1 ++ [toJson ((console st').drop (console acc.2).length)], st')) ([], st0)
  return Json.mkObj [("ordinary", toJson (ordinaryB S)), ("mount", toJson (console st0)),
    ("ops", Json.arr outs.toArray), ("vals", toJson ((List.range vals.length).map (envOf st))),
    ("ecma", toJson (S.run fun i => v0 (i + 1)).out)]

/-- The command (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "script-labels",
     summary := "mount a component whose instance script has labelled statements and report its output, at the mount and after each change of state (Annex D.1, package 01-source-text-02)",
     run := run }]

end SvelteReactivity.Pkg01SourceText02.Cmd
