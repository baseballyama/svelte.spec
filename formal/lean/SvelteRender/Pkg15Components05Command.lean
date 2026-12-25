/-
  Annex D.6 (SvelteRender), package 15-components-05: the subcommand `component-content` of
  `svelte-model` (sec-annex-d-core-executable): the props that component elements give for their
  attributes, snippet blocks and content, and the DOM of a component after the instantiation and
  after each update of its state.

  Input: one object, or an array of objects, as for `render-options`: `{"main", "components":
  [{"name", "props": [{"name", "default"}], "fragment"}], "steps": [[[name, expression]]],
  "compileOptions", "fuel"}`; a step gives the values of the variables of the main component.
  Output: `{"props": [[name]], "steps": [{"html"} | {"error"}]}`: the names of the props of each
  component element that is a direct node of the template of the main component or of an element in
  it, and the canonical DOM after each step.

  The program is `progOf`, which the theorems of `Pkg15Components05Props` and
  `Pkg15Components05Render` are about, and the DOM is that of `mount` and `update`
  (`mount_in_place`, `update_in_place`, `recursion_mount`). An expression of the tiny language may
  read a snippet as a value (`children === undefined`): `ctxS` gives it as an opaque value.

  An input `{"start", "children", "preserve"}` with the items of a start tag and the content of a
  component element is answered by `{"names": [name]}`, the props that the content gives:
  `contentNames`, which `content_wins`, `snippet_wins` and `children_only_from` of
  `Pkg15Components05Layers` are about, also with spread attributes, which the lowering rejects.
-/
import SvelteRender.Pkg15Components05Layers
import SvelteRender.Command
import SvelteRender.RowsOptionsCommand
import SvelteRender.Tiny

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Tiny Lean
open SvelteRender.Cmd (RenderInE stepScope errJson canon mkJs)
open SvelteRender.Rows (CompileRun)

/-- A scope in which the snippets can be read as values: an opaque value, which is not undefined, equal
    only to itself and truthy (sec-snippet-values). -/
def asValues (sc : Scope TV) : Scope TV :=
  sc.map fun (n, b) => (n, match b with
    | .val v => .val v
    | .snip sid _ => .val (.host sid))

/-- `Tiny.ctx` with snippets as values in expressions (sec-annex-d-render-tiny). -/
def ctxS : RCtx TV :=
  { Tiny.ctx with
    eval := fun sc e => Tiny.ctx.eval (asValues sc) e
    bind := fun sc p v => Tiny.ctx.bind (asValues sc) p v
    bindParams := fun sc p vs => Tiny.ctx.bindParams (asValues sc) p vs }

mutual
/-- The names of the props of the component nodes of a list, and of those in its elements, in document
    order (sec-createcomponentprops). -/
def propNamesL : List RNode → List (List String)
  | [] => []
  | n :: ns => propNames n ++ propNamesL ns
/-- `propNamesL` for a node. -/
def propNames : RNode → List (List String)
  | .comp _ props snips => [(props.map (·.1) ++ snips.map (·.1)).eraseDups]
  | .element _ _ _ cs => propNamesL cs
  | _ => []
end

/-- The DOM after each step (sec-annex-d-render-executable): `mount` for the first scope, `update` for
    the others, and `mount` again after an error. -/
def runSteps (P : Prog) (fuel : Nat) (body : List RNode) :
    Nat → Option (List (Inst TV)) → List (Scope TV) → List Json
  | _, _, [] => []
  | g, cur, sc :: rest =>
    let res := match cur with
      | none => mount P ctxS g fuel [] sc body
      | some is => update P ctxS g fuel [] sc body is
    match res with
    | .ok is => Json.mkObj [("html", Json.str (canon (Tree.stripL (Inst.viewL is))))] ::
        runSteps P fuel body (g + 1) (some is) rest
    | .error e => errJson e :: runSteps P fuel body (g + 1) none rest

/-- An input that asks for the props that the content of a component element gives
    (sec-createcomponentprops steps 4 and 5). -/
structure NamesIn where
  start : List AttrItem
  children : List Node
  preserve : Bool
deriving FromJson

/-- The command on one input. -/
def runContent (j : Json) : Except String Json := do
  if (j.getObjVal? "start").isOk then
    let i ← (fromJson? j : Except String NamesIn)
    return Json.mkObj [("names", toJson (contentNames i.preserve i.start i.children))]
  let inp ← (fromJson? j : Except String RenderInE)
  let co ← Rows.Cmd.compileOf j
  let P ← progOf co Tiny.renderCall (inp.components.map fun c =>
    { name := c.name, props := c.props.map (fun p => (p.name, p.default.map mkJs)), fragment := c.fragment })
  let d ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scopes ← inp.steps.mapM fun st => do
    let st ← (fromJson? st : Except String (List (String × String)))
    stepScope st
  pure (Json.mkObj [("props", toJson (propNamesL d.body)),
    ("steps", Json.arr (runSteps P (inp.fuel.getD 64) d.body 0 none scopes).toArray)])

/-- `svelte-model component-content` (sec-annex-d-core-executable): an input object, or an array of them
    answered by an array. -/
def contentCommand : SvelteCore.Command where
  name := "component-content"
  summary := "the props of component elements from attributes, snippet blocks and content, and the DOM after each step (progOf, mount, update; Annex D.6); input as render-options"
  run j := match j with
    | .arr items => pure (Json.arr (items.map fun i => match runContent i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.mkObj [("input", Json.str e)])]))
    | _ => runContent j

end SvelteRender.Pkg15Components05
