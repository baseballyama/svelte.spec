/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-04: the subcommand `slide-draw` of
  `svelte-model` (sec-annex-d-core-executable). It runs `transition`, `cssText`, `specDecls` and `step`,
  the functions that the theorems are about.

  Input: { "calls": [call, ...] }, each call as an input of `transition-config` with `fn` "slide" or
    "draw". Output: the list of the outputs of `transition-config`, with the declarations of the
    clause (`specDecls`) as `decls`.
  Input: { "program": [step, ...], "dev": bool }. A step is "queue" (the program queues a microtask),
    "job" (the oldest microtask runs), "checkpoint" (`checkpoint`), or { "fn": name, "display": value,
    "params": V | { "props": [[name, V], ...] } }, a call. Output: for each step the codes of the warnings that it emits.
  Input: { "regExp": true }. Output: the source of the regular expression of the warning.
-/
import SvelteRender.Pkg21StdlibMotion03Command
import SvelteRender.Pkg21StdlibMotion04

namespace SvelteRender
namespace Pkg21StdlibMotion04
namespace Cmd

open Lean
open SvelteStdlib.Pkg21StdlibMotion01 (parseD Dbl)
open Pkg21StdlibMotion03
open Pkg21StdlibMotion03.Cmd (execJs oneCall parseProps parseV styleOf)

/-- The parameters argument of an input. (sec-transition-common) -/
def parseArg (j : Json) : Except String Arg := do
  let p ← j.getObjVal? "params"
  match p.getObjVal? "props" with
  | .ok l => return .obj (getP (← parseProps l))
  | .error _ => match ← parseV p with
    | .undef => return .undef
    | .null => return .null
    | _ => throw "bad params"

/-- One call: the output of `transition-config`, with the declarations of the clause.
    (sec-transition-slide, sec-transition-draw) -/
def call (j : Json) : Except String Json := do
  let out ← oneCall j
  let f ← j.getObjValAs? String "fn"
  let now ← styleOf j "style"
  let len ← parseD (← j.getObjVal? "length")
  let W : World := { style := fun _ => now, rect := fun _ _ => .zero false, length := fun _ => len }
  let g := (← parseArg j).get
  let decls ← (← j.getObjValAs? (List Json) "calls").mapM fun p => do
    match specDecls execJs W f 0 g (← parseD (← p.getArrVal? 0)) (← parseD (← p.getArrVal? 1)) with
    | some l => pure (l.map fun d => [d.1, valueText execJs d.2])
    | none => throw s!"no declarations for {f}"
  return out.setObjVal! "decls" (toJson decls)

/-- The steps that an element of a program stands for, in a state. (sec-transition-slide-warning) -/
def parseStep (r : Rt) (j : Json) : Except String (List Ev) := do
  match j with
  | .str "queue" => return [.queue]
  | .str "job" => return [.job]
  | .str "checkpoint" => return checkpoint r
  | j =>
    let d ← j.getObjValAs? String "display"
    let W : World := { style := fun _ p => if p = "display" then d else "", rect := fun _ _ => .zero false, length := fun _ => .zero false }
    return [.call W (← j.getObjValAs? String "fn") 0 (← parseArg j)]

/-- The warnings of each step of a program. (sec-transition-slide-warning) -/
def program (dev : Bool) : Rt → List Json → Except String (List (List String))
  | _, [] => .ok []
  | r, j :: l => do
    let r' := runs execJs dev r (← parseStep r j)
    return r'.emitted.drop r.emitted.length :: (← program dev r' l)

/-- The subcommand `slide-draw`. (sec-annex-d-core-executable) -/
def slideDraw (j : Json) : Except String Json := do
  if let .ok true := j.getObjValAs? Bool "regExp" then return .str ("(" ++ "|".intercalate displayWords ++ ")")
  match j.getObjValAs? (List Json) "program" with
  | .ok l => return toJson (← program (← j.getObjValAs? Bool "dev") {} l)
  | .error _ => return .arr (← (← j.getObjValAs? (List Json) "calls").mapM call).toArray

/-- The subcommand `slide-draw`. (sec-annex-d-core-executable) -/
def slideDrawCommand : SvelteCore.Command :=
  { name := "slide-draw",
    summary := "slide and draw of svelte/transition: configuration, declarations of the clause, and the runtime warning of slide in a program",
    run := slideDraw }

end Cmd
end Pkg21StdlibMotion04
end SvelteRender
