/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the subcommand `derived-binding` of `svelte-model`
  (sec-annex-d-core-executable): `<input bind:value={d}>` for a writable derived.

  Input: `{"vals": [n], "fns": [e], "bound": d, "steps": [[op]]}`. `fns` are the functions of the deriveds; an
  expression is a number, `{"v": i}` (source `i`), `{"d": j}` (a derived before it), `{"add": [e, e]}` or
  `{"cond": [e, e, e]}`. An operation is `{"input": n}` (the user changes the element), `{"assign": n}` or
  `{"set": [i, n]}`. A flush follows each step. Output: after the start and after each step, the value of the
  bound derived and the value that the element shows.
-/
import SvelteRender.Pkg05DerivedEffects08Binding
import SvelteCore

namespace SvelteRender.Pkg05DerivedEffects08.Bind.Cmd

open Lean (Json)
open SvelteReactivity (Sig)

/-- An expression from JSON. -/
partial def be (j : Json) : Except String BE :=
  match j.getNat? with
  | .ok n => .ok (.lit n)
  | .error _ =>
    match j.getObjVal? "v", j.getObjVal? "d", j.getObjVal? "add", j.getObjVal? "cond" with
    | .ok i, _, _, _ => return .get (.src (← i.getNat?))
    | _, .ok i, _, _ => return .get (.der (← i.getNat?))
    | _, _, .ok (.arr #[a, b]), _ => return .add (← be a) (← be b)
    | _, _, _, .ok (.arr #[c, a, b]) => return .cond (← be c) (← be a) (← be b)
    | _, _, _, _ => .error s!"unknown expression {j.compress}"

/-- An operation from JSON. -/
def op (j : Json) : Except String (BOp Nat) := do
  if let .ok w := j.getObjVal? "input" then return .input (← w.getNat?)
  if let .ok w := j.getObjVal? "assign" then return .prog (← w.getNat?)
  match j.getObjVal? "set" with
  | .ok (.arr #[i, v]) => return .set (← i.getNat?) (← v.getNat?)
  | _ => .error s!"unknown operation {j.compress}"

/-- The value of the derived and of the element. -/
def seen (d : Nat) (b : BSt Nat Unit Unit) : Json :=
  .arr #[match b.ds.dval d with | some (.ok v) => Lean.toJson v | _ => .null, Lean.toJson b.el]

/-- The subcommand `derived-binding` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "derived-binding"
  summary := "client: a two-way binding of a writable derived (input: {vals, fns, bound, steps})"
  run j := do
    let list (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
    let vals ← (← list "vals").mapM (·.getNat?)
    let es ← (← list "fns").mapM be
    let d ← (← j.getObjVal? "bound").getNat?
    unless d < es.length ∧ (List.range es.length).all (fun i => (es.getD i (.lit 0)).belowB i) do
      throw "a derived may read only the deriveds before it"
    let steps ← (← list "steps").mapM fun s => do (← s.getArr?).toList.mapM op
    let g := graph es
    let b0 := mount g d (vals.getD · 0) 0
    let (_, out) := steps.foldl (fun (b, out) ops =>
      let b := runs g d (ops ++ [.flush]) b
      (b, out ++ [seen d b])) (b0, [seen d b0])
    return .arr out.toArray

end SvelteRender.Pkg05DerivedEffects08.Bind.Cmd
