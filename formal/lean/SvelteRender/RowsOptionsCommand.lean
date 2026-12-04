/-
  Annex D.6 (SvelteRender), row 01 (sec-compile-options): the command `svelte-model
  render-options`, the machine of `render` (`mount` and `update`, sec-annex-d-render-executable)
  run on the lowering with the compile options `namespace` and `preserveWhitespace`
  (`lowerComponentCo`, ResolveComponentOptions step 2, sec-resolvecomponentoptions).

  `render` lowers every component with `Unify.lowerComponent`, the case of the default compile
  options (`lowerComponentCo_default`), so until now `lowerComponentCo` ran only in `#guard` checks
  and had no generated tests (sec-annex-d-render-rows-options-not-proved). This command reads the
  input of `render` and a `compileOptions` object (`namespace`: `"html"`, `"svg"` or `"mathml"`;
  `preserveWhitespace`: a Boolean), lowers every component with `lowerComponentCo` of these
  options, and runs the steps of `render` (`runRenderWith`, of which `render` is the case of
  `Unify.lowerComponent`, `runRender_eq`), with the same output. The
  theorems of SvelteRender/RowsOptionsLower.lean (`lowerCo_preserve`, `lowerCo_namespace`) are
  about this lowering; `tools/gen-lean-render-options-tests.js` writes the tests of
  `tests/suite/90-formal-render-options` from this command.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-options).
-/
import SvelteRender.Command
import SvelteRender.RowsOptions

namespace SvelteRender.Rows.Cmd

open SvelteCore SvelteRender SvelteRender.Cmd SvelteRender.Tiny Lean

/-- The compile options of the input (sec-compile-options-list): `namespace` and
    `preserveWhitespace`, each absent when not given. -/
structure CompileIn where
  «namespace» : Option String := none
  preserveWhitespace : Option Bool := none
deriving FromJson

/-- The compile options as `CompileRun` (options.namespace, options.preserve-whitespace); an
    unknown namespace is an input error (options.namespace: the value is one of `"html"`,
    `"svg"`, `"mathml"`). -/
def CompileIn.toRun (c : CompileIn) : Except String CompileRun := do
  let ns ← match c.«namespace» with
    | none => pure none
    | some "html" => pure (some .html)
    | some "svg" => pure (some .svg)
    | some "mathml" => pure (some .mathml)
    | some v => throw s!"unknown namespace {v}"
  pure { ns, preserveWhitespace := c.preserveWhitespace }

/-- **The steps of `render` with a given lowering** (sec-annex-d-render-executable): the body of
    `Cmd.runRender` (mount, then update for each step, events and the document title included),
    with the lowering of each template as a parameter. `runRender_eq` shows that `render` is this
    function with `Unify.lowerComponent`, so the two cannot drift apart without breaking the
    build. -/
def runRenderWith (lowerC : List String → List Node → Lower.LM (List RNode)) (j : Json) :
    Except String Json := do
  let inp ← (fromJson? j : Except String RenderInE)
  let names := inp.components.map (·.name)
  let lowerAll : Lower.LM (List (String × CompDef)) := inp.components.mapM fun c => do
    -- the lowering of the template (sec-instantiatefragment)
    let body ← lowerC names c.fragment
    pure (c.name, { props := c.props.map (fun p => (p.name, p.default.map mkJs)), body := body })
  let (comps, st) ← lowerAll.run {}
  let P : Prog := { snippets := st.snippets, comps := comps }
  let mainDef ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let fuel := inp.fuel.getD 64
  let mut out : Array Json := #[]
  let mut cur : Option (List (Inst TV)) := none
  let mut g := 0
  let mut prevScope : Scope TV := []
  let mut title : Option String := none
  let mut prevTitles : List (NodeId × String) := []
  for stj in inp.steps do
    let (sc, set) ← match stj with
      | .obj _ => do
        let ev ← (stj.getObjValAs? EventIn "event" : Except String EventIn)
        let sites ← match boundSites mainDef.body with
          | some s => pure s
          | none => throw "an event step with a bound element that is not static"
        let (sc, n, v) ← eventScope sites prevScope ev
        pure (sc, some (n, v))
      | _ => do
        let stp ← (fromJson? stj : Except String (List (String × String)))
        let sc ← stepScope stp
        pure (sc, none)
    prevScope := sc
    let setJson : List (String × Json) := match set with
      | some (n, v) => [("set", toJson [n, Tiny.toStr v])]
      | none => []
    let rendered := render P ctx fuel sc mainDef.body
    let res := match cur with
      | none => mount P ctx g fuel [] sc mainDef.body
      | some is => update P ctx g fuel [] sc mainDef.body is
    match res with
    | .ok is =>
      if !rawOkL (Inst.viewL is) then
        out := out.push (errJson (.model "an HTML tag with markup that the model does not parse"))
        cur := some is
      else
      let rend := match rendered with
        | .ok ts => Json.str (canon (Tree.stripL ts))
        | .error e => errJson e
      let view := Inst.viewL is
      let ts := titlesOfL false is
      title := nextTitle prevTitles ts title
      prevTitles := ts
      out := out.push (Json.mkObj ([("html", Json.str (canon (Tree.stripL view))), ("rendered", rend),
        ("elements", toJson (elemIdsL is)), ("texts", toJson (textIdsL is)),
        ("clicks", toJson (clicks is))] ++ headJson view title ++ setJson))
      cur := some is
    | .error e =>
      out := out.push (errJson e)
      cur := none
      prevTitles := []
    g := g + 1
  pure (Json.mkObj [("steps", Json.arr out)])

/-- **`render` is `runRenderWith` with the lowering of the default compile options**
    (sec-annex-d-render-executable): the command `render` runs exactly these steps. -/
theorem runRender_eq :
    SvelteRender.Cmd.runRender =
      runRenderWith (fun names fragment => Unify.lowerComponent names Tiny.renderCall fragment) :=
  rfl

/-- The compile options of an input of `render-options` (sec-compile-options-list): its field
    `compileOptions`, the default compile options when it is absent or null. -/
def compileOf (j : Json) : Except String CompileRun :=
  match j.getObjVal? "compileOptions" with
  | .ok Json.null | .error _ => pure {}
  | .ok v => do let c : CompileIn ← fromJson? v; c.toRun

/-- The command `render-options` on one input (sec-annex-d-render-executable,
    sec-resolvecomponentoptions): the steps of `render` (`runRenderWith`) on the lowering of every
    component with the compile options of the input (`lowerComponentCo`, ResolveComponentOptions
    step 2). -/
def runRenderCo (j : Json) : Except String Json := do
  let co ← compileOf j
  runRenderWith (fun names fragment => lowerComponentCo co names Tiny.renderCall fragment) j

/-- **`render-options` with the default compile options is `render`** (options.namespace,
    options.preserve-whitespace: the defaults `"html"` and `false`; `lowerComponentCo_default`):
    on an input whose compile options are absent, the command computes what `render` computes. -/
theorem runRenderCo_default (j : Json) (h : compileOf j = .ok {}) :
    runRenderCo j = SvelteRender.Cmd.runRender j := by
  unfold runRenderCo
  rw [h, runRender_eq]
  show runRenderWith (fun names fragment => lowerComponentCo {} names Tiny.renderCall fragment) j = _
  congr 1
  funext names fragment
  exact lowerComponentCo_default names Tiny.renderCall fragment

/-- `svelte-model render-options` (sec-annex-d-core-executable): an input object, or an array of
    them answered by an array. -/
def renderOptionsCommand : SvelteCore.Command where
  name := "render-options"
  summary := "render with the compile options namespace and preserveWhitespace (lowerComponentCo, ResolveComponentOptions step 2; Annex D.6); input as render, with compileOptions {namespace?, preserveWhitespace?}"
  run j := match j with
    | .arr items => pure (Json.arr (items.map fun i => match runRenderCo i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.mkObj [("input", Json.str e)])]))
    | _ => runRenderCo j

end SvelteRender.Rows.Cmd
