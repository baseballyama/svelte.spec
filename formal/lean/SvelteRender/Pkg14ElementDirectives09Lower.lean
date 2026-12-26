/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the templates `T` of components, from
  their abstract syntax (sec-instantiatefragment), over the scopes of the tiny expression language
  (sec-annex-d-render-tiny).

  A component element is replaced by the template of its component, whose scope has the values of the
  props; its content is rendered where that template has `{@render children()}`, in the scope of the
  component that contains it (component.props.children, snippet.scope.closure).
-/
import SvelteRender.Pkg14ElementDirectives09
import SvelteRender.Pkg14ElementDirectives05Command
import SvelteRender.Pkg15Components03Command
import SvelteRender.Command

namespace SvelteRender.Pkg14ElementDirectives09

open SvelteCore SvelteRender.Tiny

/-- A scope: the values of the names of a component, and the scope of the component that renders it. -/
inductive Scp where
  | mk (vars : List (String × TV)) (parent : Option Scp)

/-- The values of the names. -/
def Scp.vars : Scp → List (String × TV)
  | .mk vs _ => vs

/-- Further names, as in an each item (sec-createeachblock). -/
def Scp.with (s : Scp) (bs : List (String × TV)) : Scp :=
  match s with
  | .mk vs p => .mk (bs ++ vs) p

/-- The scope in which the content of the component element is rendered (snippet.scope.closure). -/
def Scp.outer : Scp → Scp
  | .mk _ (some p) => p
  | s => s

/-- The scope for the oracle. -/
def Scp.sc (s : Scp) : Scope TV := valBinds s.vars

/-- The value of an expression; the templates of the model have no expression that throws. -/
def evalS (s : Scp) (e : Js) : TV := match ctx.eval s.sc e with
  | .ok v => v
  | .error _ => .undef

/-- The label of the function that a value is, or `none` for another value (use.nullish, attach.falsy). -/
def labelOf (v : TV) : Option String := (Pkg14ElementDirectives05.fnLabel v).map toStr

/-- The `use:` directives and attach tags of a start tag, in source order: the name of an action is
    evaluated as an expression (sec-use-directive-static-semantics). -/
def dirsOf (items : List AttrItem) : List (Dir Scp) :=
  items.filterMap fun
    | .directive d =>
      if d.kind = .use then
        some ⟨false, fun s => labelOf (evalS s ⟨.expression, d.nameSpan, d.name⟩)⟩
      else none
    | .attach e _ => some ⟨true, fun s => labelOf (evalS s e)⟩
    | _ => none

/-- The attributes with the `class:` and `style:` directives of a start tag in a scope: `attrsOf`, the
    function of `render` (sec-attribute-runtime-client). -/
def dataOf (spread : Bool) (as : List RAttr) (s : Scp) : EData TV :=
  match attrsOf ctx spread s.sc as with
  | .ok d => d
  | .error _ => ⟨[("error", "")], none, none, []⟩

/-- The nodes of a fragment, in order. -/
def seqAll {V σ : Type} : List (T V σ) → T V σ
  | [] => .nil
  | t :: ts => .seq t (seqAll ts)

/-- The special element that a node is (sec-svelte-window, sec-svelte-document, sec-svelte-body). -/
def targetOf : ElementForm → Option Target
  | .special .window => some .window
  | .special .document => some .document
  | .special .body => some .body
  | _ => none

/-- The special elements of a fragment, which are not rendered in place and are created before the other
    nodes (sec-cleanfragmentnodes step 1, sec-instantiatefragment). -/
def specialsOf (ns : List Node) : List (T TV Scp) :=
  ns.filterMap fun
    | .element e => (targetOf e.form).map (fun t => .special t (dirsOf e.attributes))
    | _ => none

/-- A text run (sec-evaluatetextrun). -/
def textOf (parts : List TPart) (s : Scp) : String :=
  match textRun ctx s.sc parts with
  | .ok t => t
  | .error _ => "error"

/-- A component of the input: its name, the calls of `$effect.pre` and `$effect` in its script, and its
    template. -/
structure CompIn where
  name : String
  pre : List String
  effs : List String
  component : Component
deriving Lean.FromJson

/-- The items that an each block shows, with their keys and scopes (sec-createeachblock step 3.d). An item of
    a block without a key expression has its index as its key (sec-eachitemkey). -/
def eachSel (b : EachBlock) (s : Scp) : List (Key TV × Scp) :=
  let xs := match ctx.list (evalS s b.expression) with
    | .ok xs => xs
    | .error _ => []
  if xs.isEmpty then [(.branch 1, s)]
  else (indexed xs 0).map (fun (x, i) =>
    let bs := match b.context with
      | some p => match ctx.bind s.sc p x with
        | .ok bs => bs
        | .error _ => []
      | none => []
    let ib := match b.index with
      | some n => [(n.name, TV.num i)]
      | none => []
    let s' := s.with (bs ++ ib)
    (.item (match b.key with
      | some k => evalS s' k
      | none => .num i), s'))

mutual
/-- The template of a fragment (sec-instantiatefragment). `kids` is the content that `{@render children()}`
    renders. -/
def lowerL (cs : List CompIn) (kids : T TV Scp) : Nat → Ns → List Node → Except String (T TV Scp)
  | 0, _, _ => throw "nesting"
  | n + 1, ns, nodes => do
    let body ← lowerRuns cs kids n ns (Lower.cleanWs false (nodes.filter Lower.rendersInPlace))
    pure (.seq (seqAll (specialsOf nodes)) (seqAll body))

/-- The nodes that render in place, with their text runs (sec-expression-tag-runtime). -/
def lowerRuns (cs : List CompIn) (kids : T TV Scp) : Nat → Ns → List Node → Except String (List (T TV Scp))
  | 0, _, _ => throw "nesting"
  | _ + 1, _, [] => pure []
  | n + 1, ns, nd :: rest => do
    let tail ← lowerRuns cs kids n ns rest
    let node ← match nd with
      | .text t => pure (.text (textOf [.text t.data]))
      | .expressionTag t => pure (.text (textOf [.expr t.expr]))
      | .ifBlock b => do
        let bodies ← b.branches.mapM (fun br => lowerL cs kids n ns br.body)
        let alt ← match b.alternate with
          | some a => lowerL cs kids n ns a
          | none => pure .nil
        pure (.block (fun s =>
            let i := (b.branches.findIdx? (fun br => toBoolean (evalS s br.test))).getD b.branches.length
            [(.branch i, s)])
          (fun
            | .branch i => (bodies[i]?).getD alt
            | _ => .nil))
      | .eachBlock b => do
        let body ← lowerL cs kids n ns b.body
        let fb ← match b.fallback with
          | some f => lowerL cs kids n ns f
          | none => pure .nil
        pure (.block (eachSel b) (fun
          | .item _ => body
          | _ => fb))
      | .keyBlock b => do
        let body ← lowerL cs kids n ns b.body
        pure (.block (fun s => [(.item (evalS s b.expression), s)]) (fun _ => body))
      | .renderTag t =>
        if t.expr.text = "children()" then pure (.block (fun s => [(.branch 0, s.outer)]) (fun _ => kids))
        else throw "render tag"
      | .element e => match e.form with
        | .regular => do
          let ens := Lower.elementNs ns e.name
          let as ← Lower.lowerAttrs e.attributes
          let c ← lowerL cs kids n (Lower.childNs ens e.name) e.children
          pure (.el false ens e.name (dataOf false as) (dirsOf e.attributes) c)
        | .special .element => do
          let tag ← match e.attributes.findSome? (fun
              | .attribute a => if a.name = "this" then a.value.singleExpression? else none
              | _ => none) with
            | some t => pure t
            | none => throw "svelte:element: this"
          let as ← Lower.lowerAttrs (e.attributes.filter (fun
            | .attribute a => a.name != "this"
            | _ => true))
          let c ← lowerL cs kids n ns e.children
          pure (T.dyn (fun s => match evalS s tag with
              | .str t => if t = "" then none else some t
              | _ => none)
            (creationNs ns) (fun t => normTag (creationNs ns t) t) (dataOf true as) (dirsOf e.attributes) c)
        | .component => match cs.find? (·.name = e.name) with
          | some d => do
            let content ← lowerL cs kids n ns e.children
            let props := e.attributes.filterMap (fun
              | .attribute a => some (a.name, Lower.avalOf a.value)
              | _ => none)
            let c ← lowerL cs content n .html d.component.fragment
            pure (.comp (fun s => .mk (props.map (fun p => (p.1, match attrValue ctx s.sc p.2 with
              | .ok v => v
              | .error _ => .undef))) (some s)) d.pre d.effs c)
          | none => throw s!"component {e.name}"
        | _ => throw s!"element {e.name}"
      | _ => throw "node"
    pure (node :: tail)
end

/-- The root component of an input. -/
def lowerRoot (cs : List CompIn) : Except String (T TV Scp) := match cs with
  | [] => throw "no component"
  | d :: _ => do
    let c ← lowerL cs .nil 1000 .html d.component.fragment
    pure (.comp id d.pre d.effs c)

/-! ## The special elements -/

/-- `<svelte:window>`, `<svelte:document>` and `<svelte:body>` anywhere in a fragment are special nodes of
    its template, with their `use:` directives and attach tags in source order. -/
theorem lower_special (cs : List CompIn) (kids : T TV Scp) (n : Nat) (ns : Ns) (nodes : List Node)
    (t : T TV Scp) (h : lowerL cs kids n ns nodes = .ok t) (e : Element) (he : Node.element e ∈ nodes)
    (g : Target) (hg : targetOf e.form = some g) :
    ∃ sp body, t = .seq (seqAll sp) body ∧ T.special g (dirsOf e.attributes) ∈ sp := by
  cases n with
  | zero => rw [lowerL] at h; cases h
  | succ n =>
    rw [lowerL] at h
    cases hb : lowerRuns cs kids n ns (Lower.cleanWs false (nodes.filter Lower.rendersInPlace)) with
    | error _ => rw [hb] at h; cases h
    | ok body =>
      rw [hb] at h
      cases h
      exact ⟨_, _, rfl, List.mem_filterMap.mpr ⟨_, he, by simp only [hg, Option.map]⟩⟩

end SvelteRender.Pkg14ElementDirectives09
