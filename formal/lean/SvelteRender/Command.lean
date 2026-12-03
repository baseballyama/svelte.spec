/-
  Annex D.6 (SvelteRender): the subcommand `render` of `svelte-model`
  (sec-annex-d-core-executable).

  Input (JSON):
    { "main": "Main",                                  -- the name of the root component
      "components": [{ "name": "Main",
                       "props": [{ "name": "a", "default": null }],   -- default: expression text
                       "fragment": <SvelteCore.Fragment> }, ...],
      "steps": [[["x", "1"], ["items", "[1, 2]"]],      -- the root scope at each step:
                                                         -- names and expression texts,
                {"event": {"bound": 0, "value": "w"}},  -- or a DOM event on a bound element
                ...],
      "fuel": 64 }                                     -- optional recursion bound

  The JavaScript of the fragments and of the steps is evaluated with the tiny oracle
  (`SvelteRender/Tiny.lean`). Step 0 is instantiated with `mount`, every later step is an
  `update` of the instance of the step before. An event step is an `input` event that sets the
  value (`value`) or a `change` event that sets the checked state (`checked`) of the bound element
  number `bound` of the main component, in document order: the binding does Set on the bound
  state, the root binding named by the binding expression (bind.runtime.update), and the step
  updates the instance in the resulting scope; its output has `set`, the name and the String of
  the value written.

  Output: { "steps": [{ "html": <canonical DOM of the instance, special elements removed>,
                        "rendered": <canonical DOM of `render` in the step's scope>,
                        "elements": [<identity of each element, in document order>],
                        "texts": [<for each element, the identity of its only text run or
                                   HTML tag, or null>],
                        "clicks": [<for each element, the labels of the handlers that a
                                    bubbling click on it runs, in order>],
                        "head": <canonical DOM of the content of svelte:head, titles removed>,
                        "title": <document.title as the title elements of svelte:head set it,
                                  or null when none has set it> }
                      | { "error": <the exception, or a model error> }, ...] }

  The canonical DOM (`canon`) merges adjacent text nodes, drops empty ones, sorts attributes by
  name and class tokens, and writes inline style declarations as sorted `name:value` pairs, so
  that what the spec leaves implementation-defined (attribute order, class order, style text,
  sec-class-directive-runtime, sec-style-directive-runtime) does not show.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Semantics
import SvelteRender.Tiny
import SvelteRender.Lower
import SvelteRender.Events
import SvelteRender.UnifyLower

namespace SvelteRender.Cmd

open SvelteCore SvelteRender.Tiny Lean

/-! ## Canonical serialization -/

/-- Insert into a sorted list (sec-annex-d-render-executable). -/
def insertSorted {α : Type} (lt : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if lt a b then a :: b :: bs else b :: insertSorted lt a bs

/-- Insertion sort, for the canonical order of attributes, classes and declarations (sec-annex-d-render-executable). -/
def sortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α :=
  l.foldr (insertSorted lt) []

/-- The escaping of text in the canonical DOM (sec-annex-d-render-executable). -/
def escText (s : String) : String :=
  s.foldl (fun acc c => acc ++ (if c == '&' then "&amp;" else if c == '<' then "&lt;"
    else if c == '>' then "&gt;" else String.singleton c)) ""

/-- The escaping of attribute values in the canonical DOM (sec-annex-d-render-executable). -/
def escAttr (s : String) : String :=
  s.foldl (fun acc c => acc ++ (if c == '&' then "&amp;" else if c == '"' then "&quot;"
    else String.singleton c)) ""

/-- The canonical attributes of an element: content attributes, `class` (sorted distinct tokens)
    and `style` (sorted declarations), sorted by name (sec-annex-d-render-executable). A `class`
    attribute without tokens is written `class=""` (attr.class.static-empty); the model creates
    one only for an element without `class:` directives (sec-classtokenset). An empty `style` is
    omitted, since whether it remains is implementation-defined (sec-styledeclarations). -/
def canonAttrs {V : Type} (d : EData V) : String :=
  let cls : List (String × String) := match d.classes with
    | some toks =>
      let t := (sortBy (fun a b => decide (a < b)) toks.eraseDups)
      [("class", " ".intercalate t)]
    | none => []
  let sty : List (String × String) := match d.style with
    | some decls =>
      let ds := sortBy (fun a b => decide (a < b))
        (decls.map (fun (n, v, imp) => n ++ ":" ++ v ++ (if imp then "!important" else "")))
      if ds.isEmpty then [] else [("style", ";".intercalate ds)]
    | none => []
  let all := sortBy (fun a b => decide (a.1 < b.1)) (d.attrs ++ cls ++ sty)
  String.join (all.map (fun (n, v) => s!" {n}=\"{escAttr v}\""))

/-- The prefix of the tag of an element of the SVG or MathML namespace in the canonical DOM (sec-namespaces, sec-annex-d-render-executable). -/
def nsPrefix : Ns → String
  | .html => ""
  | .svg => "svg:"
  | .mathml => "math:"

/-- The text of the nodes that the HTML parser creates for the markup of an HTML tag
    (html-tag.insert), when the markup is plain text: it contains no `<`, and each `&` starts one
    of the character references `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&apos;`, `&#39;`, or is
    followed by a character that cannot start a character reference (so it stands for itself).
    Other markup is not modelled: `none` (sec-annex-d-render-executable, Annex D.6
    simplifications). -/
def rawText? (s : String) : Option String :=
  let rec go : List Char → String → Option String
    | [], acc => some acc
    | '<' :: _, _ => none
    | '&' :: 'a' :: 'm' :: 'p' :: ';' :: cs, acc => go cs (acc.push '&')
    | '&' :: 'l' :: 't' :: ';' :: cs, acc => go cs (acc.push '<')
    | '&' :: 'g' :: 't' :: ';' :: cs, acc => go cs (acc.push '>')
    | '&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: cs, acc => go cs (acc.push '"')
    | '&' :: 'a' :: 'p' :: 'o' :: 's' :: ';' :: cs, acc => go cs (acc.push '\'')
    | '&' :: '#' :: '3' :: '9' :: ';' :: cs, acc => go cs (acc.push '\'')
    | '&' :: c :: cs, acc =>
      if c.isAlphanum || c == '#' then none else go (c :: cs) (acc.push '&')
    | c :: cs, acc => go cs (acc.push c)
  go s.toList ""

mutual
/-- The canonical DOM of a list of trees, with the pending text of a text run; the nodes of an
    HTML tag are its text (`rawText?`), and markup outside the model is written as it is
    (`runRender` reports it as an error) (sec-annex-d-render-executable). -/
def canonL {V : Type} : List (Tree V) → String → String
  | [], pending => escText pending
  | .text s :: ts, pending => canonL ts (pending ++ s)
  | .raw s :: ts, pending => match rawText? s with
    | some t => canonL ts (pending ++ t)
    | none => escText pending ++ s ++ canonL ts ""
  | .elem ns t d cs :: ts, pending =>
    escText pending ++ "<" ++ nsPrefix ns ++ t ++ canonAttrs d ++ ">" ++ canonL cs "" ++
      "</" ++ nsPrefix ns ++ t ++ ">" ++ canonL ts ""
end

mutual
/-- Whether every HTML tag of a DOM forest has markup that `rawText?` models
    (sec-annex-d-render-executable). -/
def rawOk {V : Type} : Tree V → Bool
  | .text _ => true
  | .raw s => (rawText? s).isSome
  | .elem _ _ _ cs => rawOkL cs
/-- `rawOk` for a list of trees (sec-annex-d-render-executable). -/
def rawOkL {V : Type} : List (Tree V) → Bool
  | [] => true
  | t :: ts => rawOk t && rawOkL ts
end

/-- The canonical HTML of a DOM forest (sec-annex-d-render-executable). -/
def canon {V : Type} (ts : List (Tree V)) : String := canonL ts ""

/-- The text form of a node identity (sec-annex-d-render-executable). -/
def idString (id : NodeId) : String :=
  s!"{id.1}:" ++ ".".intercalate ((id.2.reverse).map toString)

mutual
/-- The identities of the elements of an instance, in document order (sec-annex-d-render-executable). -/
def elemIds {V : Type} : Inst V → List String
  | .elem id _ t _ cs => if isSpecialTag t then [] else idString id :: elemIdsL cs
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .dyn _ c
  | .boundary _ c => elemIdsL c
  | .each items _ fb => elemIdsL items ++ elemIdsL fb
  | _ => []
/-- `elemIds` for a list of instances (sec-annex-d-render-executable). -/
def elemIdsL {V : Type} : List (Inst V) → List String
  | [] => []
  | x :: xs => elemIds x ++ elemIdsL xs
end

mutual
/-- For each element of an instance, in document order (as `elemIds`), the identity of its text
    content when its children are a single text run or a single HTML tag, or `none`
    (markup.expression-tag.update, html-tag.update; sec-annex-d-render-executable). -/
def textIds {V : Type} : Inst V → List (Option String)
  | .elem _ _ t _ cs =>
    let own := match cs with
      | [.text id _] => some (idString id)
      | [.raw id _ _] => some (idString id)
      | _ => none
    if isSpecialTag t then [] else own :: textIdsL cs
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .dyn _ c
  | .boundary _ c => textIdsL c
  | .each items _ fb => textIdsL items ++ textIdsL fb
  | _ => []
/-- `textIds` for a list of instances (sec-annex-d-render-executable). -/
def textIdsL {V : Type} : List (Inst V) → List (Option String)
  | [] => []
  | x :: xs => textIds x ++ textIdsL xs
end

mutual
/-- The paths of the elements of a tree, relative to it, in document order (`[]` is the tree
    itself) (sec-annex-d-render-events). -/
def treePaths {V : Type} : Tree V → List (List Nat)
  | .elem _ _ _ cs => [] :: forestPaths 0 cs
  | _ => []
/-- The paths of the elements of a forest whose first tree has index `i`, in document order
    (sec-annex-d-render-events). -/
def forestPaths {V : Type} : Nat → List (Tree V) → List (List Nat)
  | _, [] => []
  | i, t :: ts => (treePaths t).map (i :: ·) ++ forestPaths (i + 1) ts
end

/-- For each element of the DOM of an instance (special elements excluded), in document order,
    the labels of the handlers that a bubbling `click` dispatched on it runs, in order
    (event.delegate.path-order, event.delegate.stop, event.special.after-delegated,
    event.special.parent-first; sec-annex-d-render-events). -/
def clicks (is : List (Inst TV)) : List (List String) :=
  (forestPaths 0 (Tree.stripL (Inst.viewL is))).map fun path => match eventPath is path with
    | some ep => (dispatch Tiny.handlerStops "click" ep).map Tiny.handlerLabel
    | none => []

mutual
/-- The text of a tree (sec-svelte-head, svelte-head.title.client). -/
def textOf {V : Type} : Tree V → String
  | .text s => s
  | .raw s => s
  | .elem _ _ _ cs => textOfL cs
/-- The text of a forest (sec-svelte-head). -/
def textOfL {V : Type} : List (Tree V) → String
  | [] => ""
  | t :: ts => textOf t ++ textOfL ts
end

/-- Whether a tree is a `title` element (sec-svelte-head, svelte-head.title.client). -/
def isTitle {V : Type} : Tree V → Bool
  | .elem .html "title" _ _ => true
  | _ => false

mutual
/-- The title elements of the `svelte:head` elements of an instance, with their identities and
    title texts, in document order (sec-svelte-head-title-client); `inHead` is whether the
    instance is inside a `svelte:head` element. -/
def titlesOf {V : Type} (inHead : Bool) : Inst V → List (NodeId × String)
  | .elem id ns t _ cs =>
    if inHead && ns == .html && t == "title" then [(id, textOfL (Inst.viewL cs))]
    else titlesOfL (inHead || t == "svelte:head") cs
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .dyn _ c
  | .boundary _ c => titlesOfL inHead c
  | .each items _ fb => titlesOfL inHead items ++ titlesOfL inHead fb
  | _ => []
/-- `titlesOf` for a list of instances (sec-svelte-head-title-client). -/
def titlesOfL {V : Type} (inHead : Bool) : List (Inst V) → List (NodeId × String)
  | [] => []
  | x :: xs => titlesOf inHead x ++ titlesOfL inHead xs
end

/-- `document.title` after a mount or an update (svelte-head.title.client,
    svelte-head.title.client-several): the effects of the title elements first run in the order in
    which the elements are instantiated, so after the mount `document.title` is the title text of
    the title element instantiated last; afterwards a title element assigns it when it is created
    or when its title text changes, in the order of instantiation (`idLe`), and the title stays
    what it was when no title element assigns it. `prev` are the title elements before the update
    (empty for the mount) and `cur` the title before it. -/
def nextTitle (prev now : List (NodeId × String)) (cur : Option String) : Option String :=
  let sorted := now.mergeSort (fun a b => idLe a.1 b.1)
  let assigns := sorted.filter fun (id, t) => match prev.lookup id with
    | some t0 => t0 != t
    | none => true
  match assigns.getLast? with
  | some (_, t) => some t
  | none => cur

/-- The JSON of the head content of a DOM forest (sec-svelte-head): the canonical DOM of the
    content of `svelte:head` without title elements (svelte-head.client.insert), and
    `document.title` as `nextTitle` computes it, or null. -/
def headJson (ts : List (Tree TV)) (title : Option String) : List (String × Json) :=
  let h := headL ts
  [("head", Json.str (canon (h.filter (fun t => !isTitle t)))),
   ("title", match title with
     | some t => Json.str t
     | none => Json.null)]

/-! ## The command -/

/-- A prop of a component of the input of `render` (sec-annex-d-render-executable). -/
structure PropIn where
  name : String
  default : Option String
deriving FromJson

/-- A component of the input of `render` (sec-annex-d-render-executable). -/
structure CompIn where
  name : String
  props : List PropIn := []
  fragment : Fragment
deriving FromJson

/-- The input of `render` whose steps are root scopes only: names and expression texts
    (sec-annex-d-render-executable). -/
structure RenderIn where
  main : String
  components : List CompIn
  steps : List (List (String × String))
  fuel : Option Nat := none
deriving FromJson

/-- The input of `render` (sec-annex-d-render-executable). A step is a root scope (a list of
    names and expression texts) or an object with an `event`. -/
structure RenderInE where
  main : String
  components : List CompIn
  steps : List Json
  fuel : Option Nat := none
deriving FromJson

/-- A DOM event on a bound element (sec-annex-d-render-executable, bind.value.input-event,
    bind.checked.change-event): the position of the bound element in document order, and the
    value or the checked state that the event carries. -/
structure EventIn where
  bound : Nat
  value : Option String := none
  checked : Option Bool := none
deriving FromJson

mutual
/-- The bound elements of a fragment, in document order: the name of the binding and its
    expression, or `none` when a bound element is inside a block, a component or a
    `svelte:element`, whose position in the DOM the template does not give
    (sec-annex-d-render-executable). -/
def boundSites : List RNode → Option (List (String × Js))
  | [] => some []
  | n :: ns => do
    let a ← boundSite n
    let b ← boundSites ns
    pure (a ++ b)
/-- The bound elements of one node (sec-annex-d-render-executable). -/
def boundSite : RNode → Option (List (String × Js))
  | .element _ _ as cs => do
    let own := as.filterMap fun a => match a with
      | .attr name (.expr e) => if name.startsWith "bind:" then some (name, e) else none
      | _ => none
    let kids ← boundSites cs
    pure (own ++ kids)
  | .text _ | .html _ | .snippet _ _ | .constTag _ _ => some []
  | n => if hasBound n then none else some []
/-- Whether a node has a bound element (sec-annex-d-render-executable). -/
def hasBound : RNode → Bool
  | .element _ _ as cs => as.any (fun a => match a with
      | .attr name _ => name.startsWith "bind:"
      | _ => false) || hasBoundL cs
  | .dynamic _ _ as cs => as.any (fun a => match a with
      | .attr name _ => name.startsWith "bind:"
      | _ => false) || hasBoundL cs
  | .ifb _ c a => hasBoundL c || hasBoundL a
  | .each _ _ _ _ b f => hasBoundL b || hasBoundL f
  | .key _ b => hasBoundL b
  | .await _ p _ t _ c _ => hasBoundL p || hasBoundL t || hasBoundL c
  | .boundary _ cs => hasBoundL cs
  | .comp _ _ _ | .render _ _ _ => true
  | _ => false
/-- `hasBound` for a list of nodes (sec-annex-d-render-executable). -/
def hasBoundL : List RNode → Bool
  | [] => false
  | n :: ns => hasBound n || hasBoundL ns
end

/-- Whether a String is an identifier of the tiny language (sec-annex-d-render-tiny). -/
def isIdent (t : String) : Bool :=
  match t.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_' || c == '$') &&
      cs.all (fun c => c.isAlphanum || c == '_' || c == '$')

/-- The scope after a DOM event on a bound element (bind.runtime.update, bind.value.input-event,
    bind.checked.change-event): the binding does Set on the state that its expression names, a
    binding of the root scope, with the element's value (a String for `bind:value`) or checked
    state (a Boolean for `bind:checked`); a binding expression that is not an identifier of the
    root scope is outside the model. Returns the scope, the name and the value. -/
def eventScope (sites : List (String × Js)) (sc : Scope TV) (ev : EventIn) :
    Except String (Scope TV × String × TV) := do
  let (kind, e) ← match sites[ev.bound]? with
    | some s => pure s
    | none => throw s!"event on bound element {ev.bound}, which does not exist"
  let name := e.text.trimAscii.toString
  if !isIdent name then throw s!"binding expression {e.text} is not an identifier"
  let v : TV ← match kind, ev.value, ev.checked with
    | "bind:value", some t, _ => pure (.str t)
    | "bind:checked", _, some b => pure (.bool b)
    | _, _, _ => throw s!"event that does not match {kind}"
  if !(sc.any (fun b => b.1 == name)) then throw s!"{name} is not a state of the root scope"
  pure (sc.map (fun b => if b.1 == name then (name, Bind.val v) else b), name, v)

/-- The JSON form of an exception or a model error (sec-annex-d-render-executable). -/
def errJson : Err TV → Json
  | .js v => Json.mkObj [("error", Json.mkObj [("js", Json.str (Tiny.toStr v))])]
  | .model m => Json.mkObj [("error", Json.mkObj [("model", Json.str m)])]

/-- An expression fragment with the given text (sec-annex-d-render-executable). -/
def mkJs (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The root scope of a step: each name bound to the value of its expression (sec-annex-d-render-executable). -/
def stepScope (st : List (String × String)) : Except String (Scope TV) :=
  st.mapM fun (n, e) => match ctx.eval [] (mkJs e) with
    | .ok v => pure (n, Bind.val v)
    | .error _ => throw s!"cannot evaluate the value of {n}: {e}"

/-- The command `render` on one input (sec-annex-d-render-executable): lower, then `mount` and `update` for each step, and `render` for comparison. -/
def runRender (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String RenderInE)
  let names := inp.components.map (·.name)
  let lowerAll : Lower.LM (List (String × CompDef)) := inp.components.mapM fun c => do
    -- the lowering with the models of white space and namespaces (sec-annex-d-render-unify)
    let body ← Unify.lowerComponent names Tiny.renderCall c.fragment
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

/-- A single input object, or an array of them (a batch, answered by an array) (sec-annex-d-render-executable). -/
def runRenderBatch (j : Json) : Except String Json :=
  match j with
  | .arr items => do
    let outs := items.map fun i => match runRender i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.mkObj [("input", Json.str e)])]
    pure (Json.arr outs)
  | _ => runRender j

/-- The subcommand `render` (sec-annex-d-core-executable). -/
def renderCommand : SvelteCore.Command :=
  { name := "render"
    summary := "client rendering: mount, then update for each step; canonical DOM per step"
    run := runRenderBatch }

end SvelteRender.Cmd
