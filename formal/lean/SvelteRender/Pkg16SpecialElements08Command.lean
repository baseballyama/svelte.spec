/-
  Annex D.6 (SvelteRender), package 16-special-elements-08, part 4: the command
  `svelte-model element-namespaces`, which runs the machine of SvelteRender/Pkg16SpecialElements08.lean
  (`runAll`; `runAll_run`) with the tiny JavaScript of `render` (`SvelteRender/Tiny.lean`).

  Input: that of `render` with root scopes as steps (sec-annex-d-render-executable), and
  `compileOptions {namespace?, preserveWhitespace?}` as in `render-options`. Output: `states`, for each
  step the elements of the DOM in document order, each as [in document.head, identity, namespace, local
  name]; and `error`, the exception that ended the run, or null.
-/
import SvelteRender.Command
import SvelteRender.RowsOptionsCommand
import SvelteRender.Pkg16SpecialElements08

namespace SvelteRender.Pkg16SpecialElements08.Cmd

open SvelteCore SvelteRender SvelteRender.Cmd Lean

/-- An element of the DOM as JSON (sec-annex-d-render-executable). -/
def domJson (e : DomEl) : Json := Json.arr #[toJson e.inHead, toJson e.id, toJson e.ns, toJson e.name]

/-- The component of an input of `render` (sec-annex-d-render-executable). -/
def compOf (c : CompIn) : Comp :=
  { name := c.name, props := c.props.map (fun p => (p.name, p.default.map mkJs)), fragment := c.fragment }

/-- The root scope of a step: names and expression texts (sec-annex-d-render-executable). -/
def scopeOfStep (st : List (String × String)) : Except String (List (String × Tiny.TV)) :=
  st.mapM fun (n, e) => match Tiny.ctx.eval [] (mkJs e) with
    | .ok v => pure (n, v)
    | .error _ => throw s!"cannot evaluate the value of {n}: {e}"

/-- The command on one input (sec-term-mount, sec-term-flush): the states of `runAll`, oldest first. -/
def run (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String RenderIn)
  let co ← Rows.Cmd.compileOf j
  let comps := inp.components.map compOf
  let d ← match comps.find? (·.name == inp.main) with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scs ← inp.steps.mapM scopeOfStep
  let (h, err) := runAll { comps, co } Tiny.ctx Tiny.renderCall d scs
  pure (Json.mkObj [("states", Json.arr ((h.reverse.map fun s =>
      Json.arr ((domL false s.root).map domJson).toArray).toArray)),
    ("error", match err with
      | some e => errJson e
      | none => Json.null)])

/-- `svelte-model element-namespaces` (sec-annex-d-core-executable): an input object, or an array of them
    answered by an array. -/
def command : SvelteCore.Command where
  name := "element-namespaces"
  summary := "the namespaces of the elements of a program with svelte:element, also with an xmlns expression, after a mount and updates (SvelteElementNamespace, ElementCreationNamespace; Annex D.6); input as render, with compileOptions {namespace?, preserveWhitespace?}"
  run j := match j with
    | .arr items => do
      let out ← items.mapM run
      pure (Json.arr out)
    | _ => run j

end SvelteRender.Pkg16SpecialElements08.Cmd
