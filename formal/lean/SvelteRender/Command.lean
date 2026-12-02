/-
  Annex D.6 (SvelteRender): the subcommand `render` of `svelte-model`
  (sec-annex-d-core-executable).

  Input (JSON):
    { "main": "Main",                                  -- the name of the root component
      "components": [{ "name": "Main",
                       "props": [{ "name": "a", "default": null }],   -- default: expression text
                       "fragment": <SvelteCore.Fragment> }, ...],
      "steps": [[["x", "1"], ["items", "[1, 2]"]], ...],  -- the root scope at each step:
                                                         -- names and expression texts
      "fuel": 64 }                                     -- optional recursion bound

  The JavaScript of the fragments and of the steps is evaluated with the tiny oracle
  (`SvelteRender/Tiny.lean`). Step 0 is instantiated with `mount`, every later step is an
  `update` of the instance of the step before.

  Output: { "steps": [{ "html": <canonical DOM of the instance>,
                        "rendered": <canonical DOM of `render` in the step's scope>,
                        "elements": [<identity of each element, in document order>],
                        "texts": [<for each element, the identity of its only text run or
                                   HTML tag, or null>] }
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
  | .elem id _ _ _ cs => idString id :: elemIdsL cs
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
  | .elem _ _ _ _ cs =>
    let own := match cs with
      | [.text id _] => some (idString id)
      | [.raw id _ _] => some (idString id)
      | _ => none
    own :: textIdsL cs
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .dyn _ c
  | .boundary _ c => textIdsL c
  | .each items _ fb => textIdsL items ++ textIdsL fb
  | _ => []
/-- `textIds` for a list of instances (sec-annex-d-render-executable). -/
def textIdsL {V : Type} : List (Inst V) → List (Option String)
  | [] => []
  | x :: xs => textIds x ++ textIdsL xs
end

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

/-- The input of `render` (sec-annex-d-render-executable). -/
structure RenderIn where
  main : String
  components : List CompIn
  steps : List (List (String × String))
  fuel : Option Nat := none
deriving FromJson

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
  let inp ← (fromJson? j : Except String RenderIn)
  let names := inp.components.map (·.name)
  let lowerAll : Lower.LM (List (String × CompDef)) := inp.components.mapM fun c => do
    let body ← Lower.lowerComponent names Tiny.renderCall c.fragment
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
  for stp in inp.steps do
    let sc ← stepScope stp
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
        | .ok ts => Json.str (canon ts)
        | .error e => errJson e
      out := out.push (Json.mkObj [("html", Json.str (canon (Inst.viewL is))), ("rendered", rend),
        ("elements", toJson (elemIdsL is)), ("texts", toJson (textIdsL is))])
      cur := some is
    | .error e =>
      out := out.push (errJson e)
      cur := none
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
