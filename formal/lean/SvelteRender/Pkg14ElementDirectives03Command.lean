/-
  Annex D.6 (SvelteRender), work package 14-element-directives-03: the subcommand
  `class-directives` of `svelte-model` (sec-annex-d-core-executable): the classes of the elements of
  a template with `class:` directives, after mounting and after each update.

  Input: one object, or an array of objects, `{"component": Component, "steps": [{"vars": [[name,
  text]], "stores": [[name, text]]}], "styled": [name]}`: the abstract syntax of a component; for
  each step the bindings of its instance scope and the values of its stores, each the value of an
  expression of the tiny language; and the names of the elements that a selector of its `style`
  element matches (`"*"` for every element). The template may contain regular elements and
  `<svelte:element>`, text and expression tags. Output: `{"steps": [[{"tag", "ns", "classes", "scoped",
  "attribute"}]]}`: for each step the elements of the instance `run` in document order, with the
  sorted distinct classes other than the scoping class, whether the scoping class is in the class
  list, and whether there is a `class` attribute (which the specification determines only after
  mounting, for a base without white space: class.no-attribute).

  The input is rejected if a start tag does not satisfy `TagOK`, the hypothesis of the theorems.
-/
import SvelteRender.Pkg14ElementDirectives03Tiny
import SvelteRender.Command

namespace SvelteRender.Pkg14ElementDirectives03

open SvelteCore Lean SvelteRender.Tiny
open SvelteRender.Lower (avalOf elementNs childNs)

instance (n : String) : Decidable (ValidName n) := by unfold ValidName NoWs; infer_instance

/-- `TagOK` as a computation. -/
def tagOK (p : Option String × List AttrItem) : Bool :=
  decide (classNames p.2).Nodup && (classNames p.2 ++ p.1.toList).all (fun n => decide (ValidName n))

theorem tagOK_iff (p : Option String × List AttrItem) : tagOK p = true ↔ TagOK p := by
  obtain ⟨h, items⟩ := p
  simp only [tagOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun n hn => h2 n (.inl hn), fun n hn => h2 n (.inr (by simpa using hn))⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun n hn => hn.elim (h2 n) (fun hn => h3 n (by simpa using hn))⟩⟩

/-- The template of elements of a fragment (sec-elements-static-semantics-namespace): the namespace
    of each element, and its scoping class when `styled` names it. `n` bounds the nesting. -/
def treeOf (hash : String) (styled : List String) : Nat → Ns → List Node → Except String (List TNode)
  | 0, _, _ => .error "nesting"
  | n + 1, ns, nodes => do
    let ts ← nodes.mapM (fun node => match node with
      | .element e => do
        let own (tag : String) := if styled.contains tag || styled.contains "*" then some hash else none
        match e.form with
        | .regular => do
          let ens := elementNs ns e.name
          let kids ← treeOf hash styled n (childNs ens e.name) e.children
          pure [TNode.el ens e.name (own e.name) e.attributes kids]
        | .special .element => do
          let isThis : AttrItem → Bool := fun
            | .attribute a => a.name == "this"
            | _ => false
          let te ← match e.attributes.find? isThis with
            | some (.attribute a) => match a.value.singleExpression? with
              | some e => pure e
              | none => .error "unsupported: the tag of svelte:element"
            | _ => .error "svelte:element without a tag"
          let kids ← treeOf hash styled n ns e.children
          -- the tag is known only at run time: every selector may match it (sec-styling)
          pure [TNode.dyn ns te (if styled.isEmpty then none else some hash)
            (e.attributes.filter (fun i => !isThis i)) kids]
        | _ => .error s!"unsupported element {e.name}"
      | .text _ | .expressionTag _ => pure []
      | _ => .error "unsupported node")
    pure ts.flatten

mutual
/-- The elements of the instance of a node with their tag names, in document order. -/
def outN : TNode → TInst TV → List (String × Host TV)
  | .el _ tag hash items kids, .el st ks => (tag, ⟨false, hash, items, st⟩) :: outL kids ks
  | .dyn _ _ hash items kids, .dyn tag st ks => (tag, ⟨true, hash, items, st⟩) :: outL kids ks
  | _, _ => []
/-- The elements of the instance of a fragment with their tag names, in document order. -/
def outL : List TNode → List (TInst TV) → List (String × Host TV)
  | t :: ts, x :: xs => outN t x ++ outL ts xs
  | _, _ => []
end

mutual
/-- The elements of the output are those of the theorems. -/
theorem outN_hosts : ∀ (t : TNode) (x : TInst TV), (outN t x).map (·.2) = hostsN t x
  | .el _ _ hash items kids, .el st ks => by simp [outN, hostsN, outL_hosts kids ks]
  | .dyn _ _ hash items kids, .dyn _ st ks => by simp [outN, hostsN, outL_hosts kids ks]
  | .el .., .none | .el .., .dyn .. | .dyn .., .none | .dyn .., .el .. => by simp [outN, hostsN]
/-- The elements of the output are those of the theorems. -/
theorem outL_hosts : ∀ (ts : List TNode) (xs : List (TInst TV)), (outL ts xs).map (·.2) = hostsL ts xs
  | [], _ => by simp [outL, hostsL]
  | _ :: _, [] => by simp [outL, hostsL]
  | t :: ts, x :: xs => by simp [outL, hostsL, outN_hosts t x, outL_hosts ts xs]
end

/-- One element of the output. -/
def hostJson (hash : String) (p : String × Host TV) : Json :=
  let cs := p.2.classList
  Json.mkObj [("tag", toJson p.1),
    ("ns", toJson (match p.2.st.cls.ns with | .html => "html" | .svg => "svg" | .mathml => "mathml")),
    ("classes", toJson (Cmd.sortBy (fun a b => decide (a < b)) ((cs.filter (· != hash)).eraseDups))),
    ("scoped", toJson (cs.contains hash)), ("attribute", toJson p.2.st.cls.attr.isSome)]

/-- The bindings and the stores of a step. -/
structure StepIn where
  vars : List (String × String)
  stores : List (String × String) := []
deriving Lean.FromJson

/-- The input of `class-directives`. -/
structure ClassInput where
  component : Component
  steps : List StepIn
  styled : List String := []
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

/-- The output of `class-directives` for one input: `run` for every prefix of the steps. -/
def runClasses (j : Json) : Except String Json := do
  let i : ClassInput ← fromJson? j
  let hash := "svelte-hash"
  let ts ← treeOf hash i.styled 64 .html i.component.fragment
  if !(tagsL ts).all tagOK then throw "a start tag is not TagOK"
  let scs ← i.steps.mapM scopeOf
  let outs ← (List.range scs.length).mapM (fun k => match run tinyX ctx ts (scs.take (k + 1)) with
    | .ok is => pure (toJson ((outL ts is).map (hostJson hash)))
    | .error (.js v) => throw s!"exception: {toStr v}"
    | .error (.model m) => throw m)
  return Json.mkObj [("steps", Json.arr outs.toArray)]

/-- The subcommand `class-directives`. -/
def classCommand : SvelteCore.Command where
  name := "class-directives"
  summary := "the classes of the elements of a template with class: directives, after mounting and " ++
    "after each update (input: {component, steps, styled} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runClasses x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runClasses j

end SvelteRender.Pkg14ElementDirectives03
