/-
  Annex D.7 (SvelteSSR), work package 02-markup-10: the command `render-spread` of `svelte-model`, from which
  `tools/lean-packages/02-markup-10.js` makes tests.

  It creates the elements of a fragment, each with at least one spread attribute, with `itemsValue` and `spreadApply`,
  applies the merged object of each further step, and prints the attributes and the properties of every element, in
  tree order, in the form of `render-attributes`. The input is that of `render-attributes` without `active`:

    { "fragment": <Fragment>, "steps": [[["v", "1"]], [["v", "2"]]], "edits": [[[0, "value", "u"]], …] }

  Output: `{ "server": [[[name, text]]], "steps": [[E]] }`; the server output is that of the first step, without
  `class` and `style`.
-/
import SvelteSSR.Pkg02Markup09Command
import SvelteSSR.Pkg02Markup10
import SvelteRender.Pkg02Markup10Html

namespace SvelteSSR.Pkg02Markup10.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Pkg02Markup09 SvelteRender.Pkg02Markup10
open SvelteSSR.Pkg02Markup09.Cmd (El types scopeOf lift elJson editOf)

/-- An element of the fragment: `render-attributes` describes its tag, and `items` are its attributes. -/
structure SEl where
  E : El
  ns : Ns
  items : List SItem

/-- One element: only attributes and spread attributes, at least one of these. -/
def elOf (ns : Ns) (e : Element) : Except String SEl := do
  let items ← e.attributes.mapM fun a => match a with
    | .attribute a => pure (SItem.attr a.name (Lower.avalOf a.value))
    | .spread e _ => pure (SItem.spread e)
    | _ => throw "an attribute or a spread attribute is expected"
  if !items.any (fun i => i matches .spread _) then throw "a spread attribute is expected"
  let T := Tag.of ns e.name false []
  if T.custom then throw "custom elements are outside the model"
  pure ⟨⟨T, [], none, ""⟩, ns, items⟩

mutual
/-- The regular elements of a node, in tree order. -/
partial def elsOf (ns : Ns) : Node → Except String (List SEl)
  | .text _ => pure []
  | .element e => do
    if e.form != .regular then throw "a regular element is expected"
    let ns := Lower.elementNs ns e.name
    pure ((← elOf ns e) :: (← elsOfL (Lower.childNs ns e.name) e.children))
  | _ => throw "text and regular elements are expected"
/-- The regular elements of a fragment. -/
partial def elsOfL (ns : Ns) (l : List Node) : Except String (List SEl) := do
  pure (← l.mapM (elsOf ns)).flatten
end

/-- A state of an element: the `type` of an `input`, the previous merged object and the element. -/
structure St where
  type : String
  prev : BindEventsExt.Markup.Obj TV
  dom : Dom TV

/-- The `type` that the merged object gives an `input`. -/
def typeOf (E : SEl) (its : BindEventsExt.Markup.Obj TV) : Except String String := do
  if E.E.T.name ≠ "input" then return E.E.T.type
  let t ← match BindEventsExt.Markup.lastOf its "type" with
    | none => pure "text"
    | some (.str s) => pure s.toLower
    | _ => throw "a type that is no String"
  if !types.contains t then throw s!"the type {t}"
  pure t

/-- One application of ApplySpreadAttributes: at the creation (no state) or on an update. -/
def stepEl (E : SEl) (sc : Scope TV) (s : Option St) : Except String St := do
  let its ← lift (itemsValue tiny (spreadIn tiny sc) sc E.items)
  let type ← typeOf E its
  let s := s.getD ⟨type, [], {}⟩
  if s.type ≠ type then throw "the type of an input changes"
  let (prev, dom) ← lift (spreadApply tiny htmlIdl { E.E.T with type } s.prev its s.dom)
  pure ⟨type, prev, dom⟩

/-- The attributes of the server output. -/
def serverJson (E : SEl) (sc : Scope TV) : Except String Json := do
  let items := E.items.map fun i => match i with
    | .attr n v => Pkg19CustomElements08.Item.plain (.attr n v)
    | .spread e => .spread e
  let t ← lift (Pkg19CustomElements08.srvTag Pkg19CustomElements08.Cmd.host E.ns E.E.T.name items sc)
  pure (toJson ((t.d.attrs.filter fun a => a.1 != "class" && a.1 != "style").mergeSort fun a b => decide (a.1 ≤ b.1)))

/-- The input of `render-spread`. -/
structure In where
  fragment : Fragment
  steps : List (List (String × String))
  edits : Option (List (List Json)) := none
deriving FromJson

/-- `render-spread` on one input. -/
def run1 (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String In)
  let els ← elsOfL .html inp.fragment
  let scopes ← inp.steps.mapM scopeOf
  let server ← match scopes with
    | sc :: _ => els.mapM (serverJson · sc)
    | [] => throw "a step is expected"
  let mut sts : List (Option St) := els.map fun _ => none
  let mut out : Array Json := #[]
  for (sc, i) in scopes.zipIdx do
    let new ← (els.zip sts).mapM fun (E, s) => stepEl E sc s
    out := out.push (Json.arr ((els.zip new).map fun (E, s) => elJson { E.E with T := { E.E.T with type := s.type } } s.dom).toArray)
    let edits ← (((inp.edits.getD [])[i]?).getD []).mapM editOf
    sts := new.zipIdx.map fun (s, k) => some { s with
      dom := edits.foldl (fun d (k', x) => if k' = k then edit x d else d) s.dom }
  pure (Json.mkObj [("server", Json.arr server.toArray), ("steps", Json.arr out)])

/-- The command (sec-annex-d-core-executable). An array of inputs is answered by an array. -/
def spread : SvelteCore.Command where
  name := "render-spread"
  summary := "elements with spread attributes: the merged object applied to attributes and DOM properties, per step, and the server output (Annex D.7)"
  run
    | .arr items => pure (Json.arr (items.map fun i => match run1 i with
        | .ok o => o
        | .error e => Json.mkObj [("error", .str e)]))
    | j => run1 j

end SvelteSSR.Pkg02Markup10.Cmd
