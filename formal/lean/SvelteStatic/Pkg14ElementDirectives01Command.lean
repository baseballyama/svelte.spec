/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: the subcommand `element-directives`
  of `svelte-model` (sec-annex-d-core-executable).

  Input: one object, or an array of objects, with the fields of the input of `check` (`component`,
  `syntax`, `static`, `options`) and `es`: the syntax trees of the JavaScript of the component, each
  group `{"roots": [Es], "span": Span}` as in the input of `check-es`. Output: `{"mode",
  "diagnostics", "actions"}`: the result of `check` with the answers about `await` computed from
  the trees (`withTrees`, the function of the theorems `use_await` and `attach_await`), and for each
  reference of the name of a `use:` directive `{"span", "name", "binding"}`: its position, the first
  part of the name, and the position of the declaration it denotes, or null (use.name.scope).
-/
import SvelteStatic.Pkg14ElementDirectives01Rules
import SvelteStatic.Pkg14ElementDirectives01Scope
import SvelteStatic.EsCommand

namespace SvelteStatic.Pkg14ElementDirectives01

open SvelteCore Lean

/-- The syntax trees of an expression: those of the groups that cover it
    (sec-annex-d-static-es). -/
def treesOf (gs : List Es.Group) (ex : Js) : List Es.Es :=
  (gs.filter (fun g => Es.covers g.span ex.span)).flatMap (·.roots)

/-- The positions of the names of the `use:` directives of the template (sec-use-directive-syntax). -/
def actionSpans (st : JsStatic) (c : Component) : List Span :=
  (fragVisits st c).flatMap (fun v => v.nodes.flatMap (fun
    | .element e => e.attributes.filterMap (fun
      | .directive d => if d.kind == .use then some d.nameSpan else none
      | _ => none)
    | _ => []))

/-- The references of the component at the name of a `use:` directive, with the bindings that they
    denote (use.name.scope). -/
def actionBindings (syn : JsSyntax) (st : JsStatic) (c : Component) : List (RefOcc × Option Binding) :=
  ((refOccs syn st c).filter (fun r => (actionSpans st c).contains r.ref.span)).map
    (fun r => (r, r.binding))

/-- **use.name.scope, for what the subcommand reports**: every `use:` directive of the template is
    listed, with the binding that its first part denotes in the scope of its element. -/
theorem actionBindings_use (syn : JsSyntax) (st : JsStatic) (c : Component) (e : Element) (env : Env)
    (he : ElementScope st c e env) (d : Directive) (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .use) :
    ∃ r, r.ref = actionReference d ∧
      (r, resolve env (firstSegment d.name)) ∈ actionBindings syn st c := by
  obtain ⟨r, hr, href, -, hb⟩ := use_reference syn st c e env he d hd hk
  refine ⟨r, href, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, by rw [hb]⟩⟩
  obtain ⟨v, hv, hn, -⟩ := (elementScope_iff st c e env).mpr he
  rw [href, List.contains_iff_mem]
  refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, hn, ?_⟩⟩
  exact List.mem_filterMap.mpr ⟨_, hd, by simp only [hk]; rfl⟩

/-- The output of `element-directives` for one input
    (sec-annex-d-core-executable). -/
def runOne (j : Json) : Except String Json := do
  let i : CheckInput ← fromJson? j
  let gs : List Es.Group ← match j.getObjVal? "es" with
    | .ok Json.null | .error _ => pure []
    | .ok v => fromJson? v
  let syn := withTrees i.«syntax».toJsSyntax (treesOf gs)
  let st := i.«static».toJsStatic
  return Json.mkObj
    [("mode", toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Json.arr ((check syn st i.options i.component).map Diagnostic.toJson).toArray),
     ("actions", Json.arr ((actionBindings syn st i.component).map (fun (r, b) => Json.mkObj
       [("span", toJson r.ref.span), ("name", toJson r.ref.name),
        ("binding", match b with | some b => toJson b.span | none => Json.null)])).toArray)]

/-- The subcommand `element-directives` (sec-annex-d-core-executable). -/
def directivesCommand : SvelteCore.Command where
  name := "element-directives"
  summary := "static semantics of element directives: `check` with the awaits computed from syntax " ++
    "trees, and the bindings of the names of actions (input: {component, syntax, static, options, " ++
    "es} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runOne x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runOne j

end SvelteStatic.Pkg14ElementDirectives01
