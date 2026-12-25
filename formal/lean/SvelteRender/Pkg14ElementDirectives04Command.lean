/-
  Annex D.6 (SvelteRender), work package 14-element-directives-04: the subcommand
  `style-directives` of `svelte-model` (sec-annex-d-core-executable): the inline styles of the
  elements of a template with `style:` directives, after mounting and after each update.

  Input: one object, or an array of objects, `{"component": Component, "steps": [{"vars": [[name,
  text]], "stores": [[name, text]]}]}`: the abstract syntax of a component, and for each step the
  bindings of its instance scope and the values of its stores, each the value of an expression of
  the tiny language. The template may contain regular elements and `<svelte:element>`, text and
  expression tags. Output: `{"steps": [[{"tag", "style", "attribute"}]]}`: for each step the elements
  of the instance `run` in document order, with the declarations of the inline style, sorted by
  name, each `[name, value, priority]`, and whether there is a `style` attribute (which the
  specification determines only after mounting: style.no-attribute).

  The input is rejected if two directives of a start tag have the same CSS name, or one has a name
  with white space, the hypotheses of the theorems; and if a step gives a directive a value that is
  not a value of its property.
-/
import SvelteRender.Pkg14ElementDirectives04Tiny
import SvelteRender.Command

namespace SvelteRender.Pkg14ElementDirectives04

open SvelteCore Lean SvelteRender.Tiny
open SvelteRender.Lower (avalOf elementNs childNs)

/-- The hypotheses of the theorems about the directives of a start tag, as a computation. -/
def tagOK (items : List AttrItem) : Bool :=
  decide (cssNames items).Nodup && (styleDirs items).all (fun d => d.name.toList.all (fun c => !isAsciiWs c))

theorem tagOK_iff (items : List AttrItem) :
    tagOK items = true ↔ (cssNames items).Nodup ∧ ∀ d ∈ styleDirs items, NoWs d.name.toList := by
  simp only [tagOK, NoWs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']

/-- The template of elements of a fragment (sec-elementnamespace): the namespace
    of each element. `n` bounds the nesting. -/
def treeOf : Nat → Ns → List Node → Except String (List TNode)
  | 0, _, _ => .error "nesting"
  | n + 1, ns, nodes => do
    let ts ← nodes.mapM (fun node => match node with
      | .element e => do
        match e.form with
        | .regular => do
          let ens := elementNs ns e.name
          let kids ← treeOf n (childNs ens e.name) e.children
          pure [TNode.el ens e.name e.attributes kids]
        | .special .element => do
          let isThis : AttrItem → Bool := fun
            | .attribute a => a.name == "this"
            | _ => false
          let te ← match e.attributes.find? isThis with
            | some (.attribute a) => match a.value.singleExpression? with
              | some e => pure e
              | none => .error "unsupported: the tag of svelte:element"
            | _ => .error "svelte:element without a tag"
          let kids ← treeOf n ns e.children
          pure [TNode.dyn ns te
            (e.attributes.filter (fun i => !isThis i)) kids]
        | _ => .error s!"unsupported element {e.name}"
      | .text _ | .expressionTag _ => pure []
      | _ => .error "unsupported node")
    pure ts.flatten

mutual
/-- The elements of the instance of a node with their tag names, in document order. -/
def outN : TNode → TInst TV → List (String × Host TV)
  | .el _ tag items kids, .el st ks => (tag, ⟨false, items, st⟩) :: outL kids ks
  | .dyn _ _ items kids, .dyn tag st ks => (tag, ⟨true, items, st⟩) :: outL kids ks
  | _, _ => []
/-- The elements of the instance of a fragment with their tag names, in document order. -/
def outL : List TNode → List (TInst TV) → List (String × Host TV)
  | t :: ts, x :: xs => outN t x ++ outL ts xs
  | _, _ => []
end

mutual
/-- The elements of the output are those of the theorems. -/
theorem outN_hosts : ∀ (t : TNode) (x : TInst TV), (outN t x).map (·.2) = hostsN t x
  | .el _ _ items kids, .el st ks => by simp [outN, hostsN, outL_hosts kids ks]
  | .dyn _ _ items kids, .dyn _ st ks => by simp [outN, hostsN, outL_hosts kids ks]
  | .el .., .none | .el .., .dyn .. | .dyn .., .none | .dyn .., .el .. => by simp [outN, hostsN]
/-- The elements of the output are those of the theorems. -/
theorem outL_hosts : ∀ (ts : List TNode) (xs : List (TInst TV)), (outL ts xs).map (·.2) = hostsL ts xs
  | [], _ => by simp [outL, hostsL]
  | _ :: _, [] => by simp [outL, hostsL]
  | t :: ts, x :: xs => by simp [outL, hostsL, outN_hosts t x, outL_hosts ts xs]
end

/-- One element of the output: its tag, the declarations of its inline style (`Host.get`) sorted by
    name, and whether it has a `style` attribute. -/
def hostJson (p : String × Host TV) : Json :=
  let names := Cmd.sortBy (fun a b => decide (a < b)) ((p.2.st.sty.attr.getD []).map (·.1))
  Json.mkObj [("tag", toJson p.1),
    ("style", toJson (names.filterMap fun n => (p.2.get n).map fun (v, i) => [n, v, if i then "important" else ""])),
    ("attribute", toJson p.2.st.sty.attr.isSome)]

/-- The bindings and the stores of a step. -/
structure StepIn where
  vars : List (String × String)
  stores : List (String × String) := []
deriving Lean.FromJson

/-- The input of `style-directives`. -/
structure StyleInput where
  component : Component
  steps : List StepIn
deriving Lean.FromJson

/-- The scope of a step: the values of the bindings, with the store subscriptions of the template
    (sec-store-subscriptions). -/
def scopeOf (s : StepIn) : Except String (Scope TV) := do
  let value (p : String × String) : Except String (String × TV) :=
    match ctx.eval [] ⟨.expression, ⟨0, 0⟩, p.2⟩ with
    | .ok v => pure (p.1, v)
    | .error _ => throw s!"{p.1}: {p.2}"
  let vars ← s.vars.mapM value
  let stores ← s.stores.mapM value
  pure (withStores stores (vars.map (fun (n, v) => (n, .val v))))

/-- The output of `style-directives` for one input: `run` for every prefix of the steps. -/
def runStyles (j : Json) : Except String Json := do
  let i : StyleInput ← fromJson? j
  let ts ← treeOf 64 .html i.component.fragment
  if !(tagsL ts).all tagOK then throw "the names of the directives of a start tag"
  let scs ← i.steps.mapM scopeOf
  let outs ← (List.range scs.length).mapM (fun k => match run tinyX ctx ts (scs.take (k + 1)) with
    | .ok is => pure (toJson ((outL ts is).map hostJson))
    | .error (.js v) => throw s!"exception: {toStr v}"
    | .error (.model m) => throw m)
  return Json.mkObj [("steps", Json.arr outs.toArray)]

/-- The subcommand `style-directives`. -/
def styleCommand : SvelteCore.Command where
  name := "style-directives"
  summary := "the inline styles of the elements of a template with style: directives, after mounting and " ++
    "after each update (input: {component, steps} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runStyles x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runStyles j

end SvelteRender.Pkg14ElementDirectives04
