/-
  Annex D.6 (SvelteRender), work package 11-bindings-07: the subcommand `bindings-groups`.

  Input: `vars`, the values of the bound places, and `steps`: `{"render": [occ, ...]}` (the document after a flush),
  `"micro"`, `"flush"`, `{"toggle": uid}` and `{"assign": [place, value]}`. An `occ` is a group binding (`Occ`): `uid`, `inst`,
  `box`, `expr`, `ctx` (the scopes around it, innermost first, each with `id`, `names`, `each` and `item`), `gv`, `loc`. Values have the
  JSON form of `Pkg11Bindings05Command.lean`. Output: after each step the checked properties in document order, the values of the places, and
  the members of the groups. The states are those of `run`, which the theorems of `Pkg11Bindings07Reqs.lean` are about.
-/
import SvelteRender.Pkg11Bindings05Command
import SvelteRender.Pkg11Bindings07Reqs

namespace SvelteRender.Pkg11Bindings07.Cmd

open Lean SvelteRender.Pkg11Bindings05.Cmd

/-- The values of the executable satisfy `SvzLaws`. -/
theorem svzLaws : SvzLaws ops where
  refl a := by simp [ops]
  symm a b h := by simp only [ops, beq_iff_eq] at h ⊢; exact h.symm
  trans a b c h h' := by simp only [ops, beq_iff_eq] at h h' ⊢; exact h.trans h'

/-- An expression from its JSON form. -/
partial def exprOf (j : Json) : Except String Expr := do
  if let .str "this" := j then return .this
  if let .ok n := j.getObjValAs? String "id" then return .id n
  if let .ok s := j.getObjValAs? String "str" then return .lit (.str s)
  if let .ok s := j.getObjValAs? String "lit" then return .lit (.other s)
  if let .ok s := j.getObjValAs? String "raw" then return .raw s
  let two (k : String) : Except String (Json × Json) := do
    let .ok [a, b] := j.getObjValAs? (List Json) k | throw s!"not an expression: {j.compress}"
    return (a, b)
  if let .ok (o, p) := two "dot" then return .dot (← exprOf o) (← p.getStr?)
  if let .ok (o, k) := two "idx" then return .idx (← exprOf o) (← exprOf k)
  let (a, b) ← two "op"
  return .op "" (← exprOf a) (← exprOf b)

/-- A scope with its item. -/
def frameOf (j : Json) : Except String (Frame × Nat) := do
  let each ← match j.getObjVal? "each" with
    | .ok .null | .error _ => pure none
    | .ok e => some <$> exprOf e
  return (⟨← j.getObjValAs? Nat "id", ← j.getObjValAs? (List String) "names", each⟩, (j.getObjValAs? Nat "item").toOption.getD 0)

/-- A group binding. -/
def occOf (j : Json) : Except String (Occ Val) := do
  return ⟨← j.getObjValAs? Nat "uid", ← j.getObjValAs? Nat "inst", ← j.getObjValAs? Bool "box", ← exprOf (← j.getObjVal? "expr"),
    ← (← j.getObjValAs? (List Json) "ctx").mapM frameOf, ← valOf (← j.getObjVal? "gv"), ← j.getObjValAs? Nat "loc"⟩

/-- A step. -/
def stepOf (j : Json) : Except String (Step Val) := do
  if let .str "micro" := j then return .micro
  if let .str "flush" := j then return .flush
  if let .ok u := j.getObjValAs? Nat "toggle" then return .toggle u
  if let .ok os := j.getObjValAs? (List Json) "render" then
    let doc ← os.mapM occOf
    unless Uniq doc do throw "an element occurs twice in the document"
    return .render doc
  let .ok [l, v] := j.getObjValAs? (List Json) "assign" | throw s!"not a step: {j.compress}"
  return .assign (← fromJson? l) (← valOf v)

/-- The JSON form of a state. -/
def stateJ (n : Nat) (s : St Val) : Json :=
  .mkObj [("checked", toJson (s.doc.map (fun o => s.checked o.uid))),
    ("vars", .arr ((List.range n).map (fun i => valJ (s.vars i))).toArray),
    ("groups", toJson (s.groups.map (·.members)))]

/-- The run of an input. -/
def runGroups (j : Json) : Except String Json := do
  let vars ← (← j.getObjValAs? (List Json) "vars").mapM valOf
  let steps ← (← j.getObjValAs? (List Json) "steps").mapM stepOf
  let (_, out) := steps.foldl (fun (acc : St Val × Array Json) st =>
    let s := step ops acc.1 st
    (s, acc.2.push (stateJ vars.length s))) (start (fun i => vars.getD i .undef), #[])
  return .mkObj [("states", .arr out)]

/-- The subcommand `bindings-groups` (sec-annex-d-render-pkg-11-07). -/
def command : SvelteCore.Command where
  name := "bindings-groups"
  summary := "run a page of checkboxes and radio buttons with bind:group whose binding groups get and lose members"
  run := runGroups

end SvelteRender.Pkg11Bindings07.Cmd
