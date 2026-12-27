/-
  Annex D.12 (SvelteElements), work package 00-front-13: the subcommand `pkg-00-front-13` of `svelte-model`
  (sec-annex-d-core-executable): the compile warnings of a compiler instance.

  Input: one object, or an array of objects, `{"once": Bool, "counts": Bool, "jobs": [job]}` (`Policy`;
  `counts`, false if absent, is the same for all warnings). A job is a component in the form of
  `check-unified` or a module in the form of `check-module-unified` (with `source`, its text), with `object`, the
  compile options in the form of `pkg-01-source-text-11`, and `js`, the comments, nodes and literals of its
  JavaScript in the form of `check-ignores`. A component with a `style` element has `forms`, a list of
  `{"span", "form"}`: the forms of the expressions in its attributes (`SvelteStyle.GExprJ`). Output: for each job
  `{"result": "rejected" | "malformed" | "accepted", "warnings": [{"code", "span"}]}`, the result of `session`.
-/
import SvelteElements.Pkg00Front13

namespace SvelteElements.Pkg00Front13

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg00Front13

/-- Reads a job (sec-annex-d-core-executable). -/
def readJob (j : Lean.Json) : Except String Job := do
  let options ← Pkg01SourceText11.readValue (← j.getObjVal? "object")
  let js : Pkg02Markup05.JsFacts ← Lean.fromJson? (← j.getObjVal? "js")
  match j.getObjVal? "roots" with
  | .ok _ =>
    let side ← match j.getObjVal? "side" with
      | .ok Lean.Json.null | .error _ => pure {}
      | .ok v => SideTable.ofJson v
    return .module { input := { m := ← Lean.fromJson? j, side, options, filename := Pkg01SourceText11.filenameOption options },
                     source := ← (← j.getObjVal? "source").getStr?, js }
  | .error _ =>
    let (u, c) ← Pkg08Async01.readComponent j
    let forms ← match j.getObjVal? "forms" with
      | .ok v => (← v.getArr?).toList.mapM fun p => do
        return (← Lean.fromJson? (← p.getObjVal? "span"), ← Lean.fromJson? (← p.getObjVal? "form"))
      | .error _ => if c.styles.isEmpty then pure [] else .error "a component with a style element needs forms"
    return .component { input := Pkg01SourceText11.inputOf u options fun _ => [], js, component := c, forms }

/-- The JSON form of a result. -/
def Result.toJson : Result → Lean.Json
  | .rejected => Lean.Json.mkObj [("result", "rejected"), ("warnings", Lean.Json.arr #[])]
  | .malformed => Lean.Json.mkObj [("result", "malformed"), ("warnings", Lean.Json.arr #[])]
  | .accepted ws => Lean.Json.mkObj [("result", "accepted"), ("warnings", Lean.Json.arr (ws.map fun w =>
      Lean.Json.mkObj [("code", Lean.toJson w.1), ("span", Lean.toJson w.2)]).toArray)]

/-- The output for one compiler instance (sec-annex-d-core-executable). -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let jobs ← (← (← j.getObjVal? "jobs").getArr?).toList.mapM readJob
  let counts ← match j.getObjVal? "counts" with
    | .ok v => v.getBool?
    | .error _ => pure false
  return Lean.Json.arr ((session ⟨← (← j.getObjVal? "once").getBool?, fun _ _ => counts⟩ [] jobs).map Result.toJson).toArray

/-- The subcommand `pkg-00-front-13` (sec-annex-d-core-executable). -/
def command : Command where
  name := "pkg-00-front-13"
  summary := "all compile warnings of a compiler instance that compiles components and Svelte modules one after " ++
    "another (sec-conformance-compiler; input: {once, counts, jobs}, or an array of them)"
  run := runEach runOne

end SvelteElements.Pkg00Front13
