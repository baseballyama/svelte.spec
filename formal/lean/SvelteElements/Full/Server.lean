/-
  Annex D.12 (SvelteElements): server rendering of custom renderer components
  (sec-custom-renderer-server-rendering), of custom element components (sec-custom-element-server),
  and the resolution of the `svelte` package (sec-custom-renderer-module-resolution).

  A tree of components and DOM content is server-rendered: a custom renderer component contributes
  nothing and runs nothing (renderer.server.renders-nothing, renderer.server.no-script); a custom
  element component renders as the same component compiled without the option
  (ce.server.ordinary) and adds no style sheet to the head (ce.server.no-css).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Crossing

namespace SvelteElements.Full

/-- A node of a server-rendered tree (sec-custom-renderer-server-rendering): text, an element with
    children, or a component instance with its kind (a custom renderer component or not), what
    its instance script logs, and its template. -/
inductive SNode where
  | text (s : String)
  | el (name : String) (children : List SNode)
  | comp (customRenderer : Bool) (script : List String) (template : List SNode)

mutual
/-- Server rendering (sec-api-render) of a node: its HTML and the logs of the instance scripts it
    runs, in order. A custom renderer component contributes nothing and runs nothing
    (renderer.server.renders-nothing, renderer.server.no-script); markers are not modelled. -/
def ssrNode : SNode → String × List String
  | .text s => (s, [])
  | .el n cs => let r := ssrList cs; ("<" ++ n ++ ">" ++ r.1 ++ "</" ++ n ++ ">", r.2)
  | .comp true _ _ => ("", [])
  | .comp false script tpl => let r := ssrList tpl; (r.1, script ++ r.2)

/-- Server rendering of a list of nodes (sec-api-render, sec-custom-renderer-server-rendering). -/
def ssrList : List SNode → String × List String
  | [] => ("", [])
  | n :: ns => let a := ssrNode n; let b := ssrList ns; (a.1 ++ b.1, a.2 ++ b.2)
end

mutual
/-- The tree with every custom renderer component removed (renderer.server.renders-nothing). -/
def pruneNode : SNode → List SNode
  | .text s => [.text s]
  | .el n cs => [.el n (pruneList cs)]
  | .comp true _ _ => []
  | .comp false script tpl => [.comp false script (pruneList tpl)]

/-- `pruneNode` for each node of a list (renderer.server.renders-nothing). -/
def pruneList : List SNode → List SNode
  | [] => []
  | n :: ns => pruneNode n ++ pruneList ns
end

mutual
/-- The logs of the instance scripts of the components of a tree that are not custom renderer
    components and are not inside one (renderer.server.no-script). -/
def scriptsNode : SNode → List String
  | .text _ => []
  | .el _ cs => scriptsList cs
  | .comp true _ _ => []
  | .comp false script tpl => script ++ scriptsList tpl

/-- `scriptsNode` for each node of a list (renderer.server.no-script). -/
def scriptsList : List SNode → List String
  | [] => []
  | n :: ns => scriptsNode n ++ scriptsList ns
end

theorem ssrList_append (xs ys : List SNode) :
    ssrList (xs ++ ys) = ((ssrList xs).1 ++ (ssrList ys).1, (ssrList xs).2 ++ (ssrList ys).2) := by
  induction xs with
  | nil => simp [ssrList]
  | cons x xs ih => simp [ssrList, ih, String.append_assoc]

mutual
theorem prune_node (n : SNode) : ssrList (pruneNode n) = ssrNode n ∧ (ssrNode n).2 = scriptsNode n := by
  match n with
  | .text s => simp [pruneNode, ssrList, ssrNode, scriptsNode]
  | .el nm cs =>
    obtain ⟨h1, h2⟩ := prune_list cs
    simp [pruneNode, ssrList, ssrNode, scriptsNode, h1, h2]
  | .comp true _ _ => simp [pruneNode, ssrList, ssrNode, scriptsNode]
  | .comp false script tpl =>
    obtain ⟨h1, h2⟩ := prune_list tpl
    simp [pruneNode, ssrList, ssrNode, scriptsNode, h1, h2]

theorem prune_list (ns : List SNode) : ssrList (pruneList ns) = ssrList ns ∧ (ssrList ns).2 = scriptsList ns := by
  match ns with
  | [] => simp [pruneList, ssrList, scriptsList]
  | n :: ns =>
    obtain ⟨a1, a2⟩ := prune_node n
    obtain ⟨b1, b2⟩ := prune_list ns
    simp only [pruneList, ssrList_append, a1, b1, ssrList, scriptsList, a2, b2]
    exact ⟨trivial, trivial⟩
end

/-- renderer.server.renders-nothing, renderer.server.no-script: server rendering a tree gives the
    HTML of the same tree without its custom renderer components (the DOM content around them is
    rendered normally), and runs exactly the instance scripts of the components that are not
    custom renderer components and not inside one. -/
theorem server_renders_nothing (ns : List SNode) :
    (ssrList ns).1 = (ssrList (pruneList ns)).1 ∧ (ssrList ns).2 = scriptsList ns :=
  ⟨by rw [(prune_list ns).1], (prune_list ns).2⟩

/-! ## Custom element components on the server -/

/-- Server rendering of a component compiled with or without the custom element option
    (sec-custom-element-server): the option is not an input of server rendering, which renders
    the component as an ordinary one, `slot` elements included (ce.slot.regular-instance); the
    head gets the style sheet when `css` is `"injected"` and the component is not a custom element
    component (ce.server.no-css). -/
def ssrComponent (_customElement : Bool) (body : List SNode) : String := (ssrList body).1

/-- Whether server rendering adds the style sheet of a component to the head
    (sec-custom-element-server, ce.server.no-css): only with `css: "injected"` and when the
    component is not a custom element component. -/
def ssrHeadCss (customElement cssInjected : Bool) : Bool := cssInjected && !customElement

/-- ce.server.ordinary: the HTML is the same with and without the custom element option. Restates
    the definition. -/
theorem ce_server_ordinary (body : List SNode) : ssrComponent true body = ssrComponent false body := rfl

/-- ce.server.no-css: a custom element component adds no style sheet to the head. -/
theorem ce_server_no_css (css : Bool) : ssrHeadCss true css = false := by simp [ssrHeadCss]

/-! ## Module resolution -/

/-- The implementation of `svelte` that a set of export conditions selects
    (sec-custom-renderer-module-resolution): the client implementation with `browser` or
    `svelte-custom-renderer`, the server implementation otherwise. -/
inductive Impl where
  | client
  | server
deriving DecidableEq, Repr

/-- The resolution of `svelte` by export conditions (sec-custom-renderer-module-resolution). -/
def resolveSvelte (conds : List String) : Impl :=
  if conds.contains "browser" || conds.contains "svelte-custom-renderer" then .client else .server

/-- `createRenderer(r)` of `svelte/renderer` in an implementation (renderer.module.create-renderer,
    renderer.server.module-stub): the argument unchanged on the client, the error
    `custom_renderer_unavailable_on_server` on the server. -/
def createRenderer {R : Type} (i : Impl) (r : R) : Except String R :=
  match i with
  | .client => .ok r
  | .server => .error "custom_renderer_unavailable_on_server"

/-- renderer.module.create-renderer, renderer.server.module-stub,
    sec-custom-renderer-module-resolution: with the condition `svelte-custom-renderer` (as with
    `browser`) `createRenderer` returns its argument; without either it throws
    `custom_renderer_unavailable_on_server`. -/
theorem create_renderer_resolution {R : Type} (conds : List String) (r : R) :
    ("svelte-custom-renderer" ∈ conds ∨ "browser" ∈ conds → createRenderer (resolveSvelte conds) r = .ok r) ∧
      ("svelte-custom-renderer" ∉ conds ∧ "browser" ∉ conds →
        createRenderer (resolveSvelte conds) r = .error "custom_renderer_unavailable_on_server") := by
  constructor
  · rintro (h | h) <;> simp [resolveSvelte, createRenderer, h]
  · rintro ⟨h1, h2⟩; simp [resolveSvelte, createRenderer, h1, h2]

end SvelteElements.Full
