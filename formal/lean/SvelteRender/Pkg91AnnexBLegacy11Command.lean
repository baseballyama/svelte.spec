/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: the subcommand `slot-content` of `svelte-model`
  (sec-annex-d-core-executable): the document and the server output of components with slot elements and slot
  content.

  Input: an object, or an array of objects, `{"comps": [Component, ...], "preserve": false, "clicks": [n, ...]}`.
  A component is `{"runes": false, "props": [name, ...], "state": [[name, expression], ...], "fragment":
  [Node, ...], "uses": [[name, number], ...]}`: the names of its props, the state variables of its script with
  their initial values (expressions of the tiny language), its template, and the numbers of the components
  that its component names denote. The component 0 is the root. `preserve` is the option
  `preserveComments`. Each click is the position of a button in the document at that time.

  `compile` translates a template to `Src`: text, comments, expression tags, regular elements, slot elements,
  `svelte:fragment`, components, `svelte:component this={Name}`, `svelte:self`, if blocks and unkeyed each
  blocks, with text attributes, attributes that are one expression, spread attributes, `let:` directives with
  a name, and click handlers that only assign; it refuses everything else.

  Output: `server`, the HTML of the server output; and `steps`: for the mount and for each click, `html`, and
  `ids`, the identities of the elements in document order. An exception gives `{"error": string}` and ends
  the steps.
-/
import SvelteRender.Pkg91AnnexBLegacy11Server
import SvelteRender.Pkg10TemplateTags06Command

namespace SvelteRender.Pkg91AnnexBLegacy11.Cmd

open Lean SvelteCore SvelteRender.Tiny
open Pkg10TemplateTags06 (Rd)
open Pkg10TemplateTags06.Cmd (rdText handler identOf assignments errText)

/-- The values of the tiny language as values of the model. -/
def ops : Ops TV where
  toOps := Pkg10TemplateTags06.Cmd.ops
  ofText := .str
  prop? v n := match v with | .obj kvs => kvs.lookup n | _ => none

/-- `ops` satisfies the hypothesis of the theorems about text attributes. -/
theorem ops_lawful : ops.LawfulText := fun s => ⟨rfl, show toStr (.str s) = s by simp [toStr]⟩

/-- An attribute value: a text, or one expression. -/
def value : AttrValue → Except String (AV TV)
  | .boolean => .error "unsupported attribute without a value"
  | v => match v.singleExpression? with
    | some js => do pure (.expr (← rdText js.text))
    | none => match v.chunkList with
      | [] => .ok (.text "")
      | [.text _ d _] => .ok (.text d)
      | _ => .error "unsupported attribute value"

/-- The attributes, the `let:` directives and the click handler of a start tag. -/
def startTag : List AttrItem → Except String (List (Attr TV) × List Let × List (String × Rd TV TV))
  | [] => .ok ([], [], [])
  | .attribute a :: r => do
    let (as, ls, h) ← startTag r
    match a.name, a.value.singleExpression? with
    | "onclick", some js => pure (as, ls, (← handler js.text) ++ h)
    | n, _ => pure (.named n (← value a.value) :: as, ls, h)
  | .spread js _ :: r => do
    let (as, ls, h) ← startTag r
    pure (.spread (← rdText js.text) :: as, ls, h)
  | .directive d :: r => do
    let (as, ls, h) ← startTag r
    match d.kind, d.value.bind (·.singleExpression?) with
    | .on, some js =>
      if d.name == "click" then pure (as, ls, (← handler js.text) ++ h)
      else .error s!"unsupported event: {d.name}"
    | .let_, some js => pure (as, (d.name, ← identOf js.text) :: ls, h)
    | .let_, none => pure (as, (d.name, d.name) :: ls, h)
    | _, _ => .error "unsupported directive"
  | .attach _ _ :: _ => .error "unsupported attachment"

mutual
/-- Translate a node of the abstract syntax, where `uses` are the numbers of the components. -/
def node (uses : List (String × Nat)) : Nat → Node → Except String (List (Src TV))
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text t.data]
    | .comment c => .ok [.comment c.data]
    | .expressionTag t => do pure [.expr (← rdText t.expr.text)]
    | .element e => do
      let kids ← frag uses n e.children
      let comp (name : String) (items : List AttrItem) : Except String (List (Src TV)) := do
        let some c := uses.lookup name | .error s!"unknown component: {name}"
        let (as, ls, _) ← startTag items
        pure [.comp c as ls kids]
      match e.form with
      | .component | .special .self => comp e.name e.attributes
      | .special .component =>
        let (this, items) := e.attributes.partition fun | .attribute a => a.name == "this" | _ => false
        match this with
        | [.attribute a] => match a.value.singleExpression? with
          | some js => comp js.text items
          | none => .error "unsupported svelte:component"
        | _ => .error "unsupported svelte:component"
      | .regular | .special .fragment =>
        let (as, ls, h) ← startTag e.attributes
        pure [.el e.name as ls h kids]
      | _ => .error s!"unsupported element: {e.name}"
    | .ifBlock b => branches uses n b.branches b.alternate
    | .eachBlock b => do
      let coll ← rdText b.expression.text
      match b.context, b.key, b.fallback, b.index with
      | some c, none, none, none => pure [.each coll (← identOf c.text) (← frag uses n b.body)]
      | _, _, _, _ => .error "unsupported each block"
    | _ => .error "unsupported node"
/-- Translate a fragment. -/
def frag (uses : List (String × Nat)) : Nat → List Node → Except String (List (Src TV))
  | 0, _ => .error "the template is too deep"
  | _ + 1, [] => .ok []
  | n + 1, nd :: ns => do pure ((← node uses n nd) ++ (← frag uses n ns))
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches (uses : List (String × Nat)) : Nat → List IfBranch → Option (List Node) → Except String (List (Src TV))
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => frag uses n alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (← rdText test.text) (← frag uses n body) (← branches uses n bs alt)]
end

/-- A component of the input. -/
structure CompIn where
  runes : Bool := false
  props : List String := []
  state : List (String × String) := []
  fragment : Fragment
  uses : List (String × Nat) := []
deriving FromJson

/-- The input of `slot-content`. -/
structure Input where
  comps : List CompIn
  preserve : Bool := false
  clicks : List Nat := []
deriving FromJson

/-- The bound of the recursion. -/
def fuel : Nat := 400

/-- Translate a component: `classify` finds its slot elements and removes the comments. -/
def compile (preserve : Bool) (c : CompIn) : Except String (Comp TV) := do
  let state ← c.state.mapM (fun (x, s) => do pure (x, ← rdText s))
  pure ⟨c.runes, c.props, state, classify preserve false (← frag c.uses fuel c.fragment)⟩

mutual
/-- HTML serialization, for texts without `<`, `&` and `"`. -/
def html : Ht → String
  | .text s => s
  | .comment s => s!"<!--{s}-->"
  | .el tag as k => s!"<{tag}{String.join (as.map fun (n, v) => s!" {n}=\"{v}\"")}>{htmlL k}</{tag}>"
/-- `html` for a list. -/
def htmlL : List Ht → String
  | [] => ""
  | x :: xs => html x ++ htmlL xs
end

mutual
/-- The elements of an instance in document order: identity, tag, scope of the start tag, handler. -/
def elements : In TV → List (Nat × String × Pkg10TemplateTags06.Env TV × List (String × Rd TV TV))
  | .node id (.el tag _ env acts) _ ps => (id, tag, env, acts) :: elementsL ps
  | .node _ _ _ ps => elementsL ps
  | .fr ks => elementsL ks
/-- `elements` for a list. -/
def elementsL : List (In TV) → List (Nat × String × Pkg10TemplateTags06.Env TV × List (String × Rd TV TV))
  | [] => []
  | x :: xs => elements x ++ elementsL xs
end

/-- What a step shows. -/
def shows (xs : List (In TV)) : Json :=
  Json.mkObj [("html", Json.str (htmlL (viewL xs))), ("ids", toJson ((elementsL xs).map (·.1)))]

/-- Mount the program (`mL`), and for each click assign (`St.write`) and flush (`uL`); and the server output
    (`sL`). -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let P ← inp.comps.mapM (compile inp.preserve)
  let server := match sL ops P fuel Sc.top (root []) [] with
    | .ok (o, _) => Json.str (htmlL o)
    | .error e => Json.mkObj [("error", Json.str (errText e))]
  match mL ops P fuel Sc.top (root []) ⟨[], 0⟩ with
  | .error e => return Json.mkObj [("server", server), ("steps", Json.arr #[Json.mkObj [("error", Json.str (errText e))]])]
  | .ok (xs0, st0) =>
    let mut xs := xs0
    let mut st := st0
    let mut out := #[shows xs]
    for c in inp.clicks do
      let some (_, _, env, acts) := ((elementsL xs).filter (·.2.1 == "button"))[c]?
        | throw s!"there is no button {c}"
      let ws ← assignments env acts st.cells
      match uL ops P fuel Sc.top (root []) xs (st.write ws) with
      | .ok (xs', st') =>
        out := out.push (shows xs')
        xs := xs'
        st := st'
      | .error e =>
        out := out.push (Json.mkObj [("error", Json.str (errText e))])
        break
    return Json.mkObj [("server", server), ("steps", Json.arr out)]

/-- The subcommand `slot-content`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "slot-content"
  summary := "the document and the server output of components with slot elements and slot content " ++
    "(input: {comps, preserve, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg91AnnexBLegacy11.Cmd
