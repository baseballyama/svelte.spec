/-
  Annex D.6 (SvelteRender), package 10-template-tags-07: the subcommand `snippet-props` of
  `svelte-model` (sec-annex-d-core-executable): the props that the content of component elements gives,
  and the DOM of a component after the instantiation and after each update of its state.

  Input: one object, or an array of objects, as for `component-content`: `{"main", "components":
  [{"name", "props": [{"name", "default"}], "fragment"}], "steps": [[[name, expression]]],
  "compileOptions", "fuel"}`; the compile option `preserveComments` is read too, and the templates may
  have `svelte:component` (whose `this` names a component), `svelte:self`, and `slot` attributes.
  Output: `{"steps": [{"html"} | {"error"}]}`: the canonical DOM after each step.

  The program is `progPC`, which the theorems of `Pkg10TemplateTags07Props` are about.

  An input `{"element", "preserveWhitespace", "preserveComments"}` is answered by `{"names": [name]}`:
  the names of `componentSnippetProps` for the element, also when it has spread attributes and
  bindings, which the lowering rejects (`names_eq`, with `content_wins` and `snippet_wins` of package
  15-components-05).
-/
import SvelteRender.Pkg10TemplateTags07Props
import SvelteRender.Pkg15Components05Command

namespace SvelteRender.Pkg10TemplateTags07

open SvelteCore SvelteRender SvelteRender.Tiny Lean
open SvelteRender.Cmd (RenderInE stepScope mkJs)
open SvelteRender.Pkg15Components05 (runSteps)

/-- An input that asks for the props that the content of one element gives (sec-componentsnippetprops). -/
structure ElementIn where
  element : Element
  preserveWhitespace : Bool
  preserveComments : Bool
deriving FromJson

/-- The compile option `preserveComments` of an input (options.preserve-comments; default `false`). -/
def commentsOf (j : Json) : Bool :=
  match j.getObjVal? "compileOptions" with
  | .ok o => ((o.getObjVal? "preserveComments").bind Json.getBool?).toOption.getD false
  | .error _ => false

/-- The command on one input. -/
def runProps (j : Json) : Except String Json := do
  if (j.getObjVal? "element").isOk then
    let i ← (fromJson? j : Except String ElementIn)
    return Json.mkObj [("names", toJson
      ((componentSnippetProps i.preserveWhitespace i.preserveComments i.element).map (·.1)))]
  let inp ← (fromJson? j : Except String RenderInE)
  let co ← Rows.Cmd.compileOf j
  let P ← progPC co (commentsOf j) Tiny.renderCall (inp.components.map fun c =>
    { name := c.name, props := c.props.map (fun p => (p.name, p.default.map mkJs)), fragment := c.fragment })
  let d ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scopes ← inp.steps.mapM fun st => do
    let st ← (fromJson? st : Except String (List (String × String)))
    stepScope st
  pure (Json.mkObj [("steps", Json.arr (runSteps P (inp.fuel.getD 64) d.body 0 none scopes).toArray)])

/-- `svelte-model snippet-props` (sec-annex-d-core-executable): an input object, or an array of them
    answered by an array. -/
def propsCommand : SvelteCore.Command where
  name := "snippet-props"
  summary := "the props of component, svelte:component and svelte:self elements from their content, and the DOM after each step (componentSnippetProps, progPC, mount, update; Annex D.6); input as component-content"
  run j := match j with
    | .arr items => pure (Json.arr (items.map fun i => match runProps i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.mkObj [("input", Json.str e)])]))
    | _ => runProps j

end SvelteRender.Pkg10TemplateTags07
