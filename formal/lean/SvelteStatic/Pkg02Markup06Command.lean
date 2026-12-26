/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the subcommand `check-structure` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: one object, or an array of objects, with the fields of the input of `check-codes`
  (`component`, `syntax`, `static`, `options`, `codes`, `compileOptions`, `filtered`).
  Output: `diagnostics`, the diagnostics of `checkAll` with the codes `node_invalid_placement`,
  `node_invalid_placement_ssr` and `element_implicitly_closed`
  (`node_invalid_placement_iff`, `node_invalid_placement_ssr_iff`, `element_implicitly_closed_iff`); and
  `closing`, what HandleStartTag and HandleEndTag give for the tags of the template (`source_warnings`):
  the spans of the elements for which they emit the warning, or the code of the error that they throw
  (`closing_error_iff`): a source text that the grammar matches and that has such an error is rejected.
-/
import SvelteStatic.Pkg02Markup06Errors
import SvelteStatic.LateCommand

namespace SvelteStatic.Pkg02Markup06

open SvelteCore

/-- The code of the error that HandleEndTag throws (sec-closed-by-end-tag). -/
def CloseError.code : CloseError → String
  | .invalid => "element_invalid_closing_tag"
  | .autoclosed => "element_invalid_closing_tag_autoclosed"
  | .unclosed => "element_unclosed"

/-- The diagnostics of `checkAll` that the package is about
    (sec-content-restrictions-errors, sec-implicitly-closed-elements). -/
def structureDiags (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) : List XDiagnostic :=
  (checkAll syn st jc co filtered c).filter fun d => !Clean.ok d.code

/-- The command reports the three codes exactly where `checkAll` does
    (sec-content-restrictions-errors, sec-implicitly-closed-elements). -/
theorem mem_structureDiags (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) (k : XCode) (s : Span) :
    xdiag k s ∈ structureDiags syn st jc co filtered c ↔ xdiag k s ∈ checkAll syn st jc co filtered c ∧
      (k = .node_invalid_placement ∨ k = .node_invalid_placement_ssr ∨ k = .element_implicitly_closed) := by
  unfold structureDiags
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  show (!Clean.ok (.ext k)) = true ↔ _
  cases k <;> simp [Clean.ok]

/-- The output of `check-structure` for one input (sec-annex-d-core-executable). -/
def runStructureOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← match j.getObjVal? "codes" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let co : OptValue ← match j.getObjVal? "compileOptions" with
    | .ok Lean.Json.null | .error _ => pure i.options.toCompile
    | .ok v => Lean.fromJson? v
  let filtered : List String ← match j.getObjVal? "filtered" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let ds := structureDiags i.«syntax».toJsSyntax i.«static».toJsStatic codes.toJsCodes co filtered i.component
  let closing := match closing i.component with
    | .ok s => Lean.Json.mkObj [("warnings", Lean.toJson s.out)]
    | .error e => Lean.Json.mkObj [("error", Lean.Json.str e.code)]
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map XDiagnostic.toJson).toArray), ("closing", closing)]

/-- The subcommand `check-structure` (sec-annex-d-core-executable). -/
def checkStructureCommand : Command where
  name := "check-structure"
  summary := "the placement of elements and text and the implicitly closed elements of a component: the " ++
    "diagnostics of check-codes with their codes, and what HandleStartTag and HandleEndTag emit " ++
    "(input: the input of check-codes, or an array of them)"
  run := Es.runEach runStructureOne

end SvelteStatic.Pkg02Markup06
