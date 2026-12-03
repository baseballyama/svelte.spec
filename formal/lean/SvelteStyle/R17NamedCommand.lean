/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: the subcommand `css-named` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-style-executable). It runs
  PruneStyleSheet as specified (`pruneSlot`: step 2.a.i and step 4.b of
  sec-possibleelementsiblings as corrected for `slot` attributes) and renders the template with a
  child component that places its default slot content and its named slot contents anywhere in
  its own markup (legacy.slot.named, legacy.slot.default), as `RendN` allows
  (`R17Named.lean`, `R17NamedPrune.lean`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegCommand
import SvelteStyle.IntegExec

namespace SvelteStyle.Integ

open SvelteStyle
open Lean (Json ToJson FromJson toJson fromJson?)

/-- An item of the markup of the child component (legacy.slot.default, legacy.slot.named,
    css.analysis.child-component): its default slot, the named slot `name`, an element of its own
    with items inside, or an element of its own without children. -/
inductive LItem where
  | dflt
  | named (name : String)
  | wrap (tag : String) (kids : List LItem)
  | leaf (tag : String)
deriving FromJson, Inhabited, Repr

mutual

/-- The slot names that a markup of the child component renders, in order (legacy.slot.named). -/
def layNames : List LItem → List String
  | [] => []
  | i :: is => layNamesI i ++ layNames is

/-- `layNames` for one markup item (legacy.slot.named). -/
def layNamesI : LItem → List String
  | .dflt => []
  | .named n => [n]
  | .wrap _ ks => layNames ks
  | .leaf _ => []

end

mutual

/-- How many times a markup of the child component renders its default slot
    (legacy.slot.default). -/
def layDflt : List LItem → Nat
  | [] => 0
  | i :: is => layDfltI i + layDflt is

/-- `layDflt` for one markup item (legacy.slot.default). -/
def layDfltI : LItem → Nat
  | .dflt => 1
  | .named _ => 0
  | .wrap _ ks => layDflt ks
  | .leaf _ => 0

end

/-- A markup of the child component that renders each slot at most once (legacy.slot.named,
    legacy.slot.default: a legacy component renders each of its slots once, `RendN` places each
    piece at most once). -/
def layOK (lay : List LItem) : Bool := decide (layNames lay).Nodup && decide (layDflt lay ≤ 1)

/-- The value of the `slot` attribute of an element, when it is text (legacy.slot.attribute). -/
def slotName (as : List Attr) : Option String :=
  as.findSome? fun | .attr n (.text s) => if ciEq n "slot" then some s else none | _ => none

mutual

/-- The trees of the markup items of the child component, given its default slot content `dk`
    and its named slot contents `nm` (legacy.slot.default, legacy.slot.named). -/
def layItems (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) : List LItem → List (Tree TRef)
  | [] => []
  | i :: is => layItem dk nm i ++ layItems dk nm is

/-- The trees of one markup item of the child component (legacy.slot.default, legacy.slot.named). -/
def layItem (dk : List (Tree TRef)) (nm : String → List (Tree TRef)) : LItem → List (Tree TRef)
  | .dflt => dk
  | .named n => nm n
  | .wrap tag ks => [.mk { tag, attrs := [], src := none, bears := false } (layItems dk nm ks)]
  | .leaf tag => [leaf tag]

end

mutual

/-- The concrete render of `css-named` (sec-annex-d-style-executable): `renderNode`, except that a
    component renders the markup `lay`, in which `dflt` is its children without the elements with
    a `slot` attribute and `named n` the element instance of its child with `slot="n"`; an element
    with a `slot` attribute in the children of a component renders nothing in place; and
    `{@html ...}` renders the elements `html`. -/
def renderN (lay : List LItem) (html : List String) (c : List TFrame) : Node → List (Tree TRef)
  | n@(.el _ tag as k) =>
    if slotSkip c as then []
    else [.mk { tag, attrs := concreteAttrs as, src := some ⟨n, c⟩ } (renderFragN lay html n 0 c 0 k)]
  | n@(.dyn _ (some tag) as k) => [.mk { tag, attrs := concreteAttrs as, src := some ⟨n, c⟩ } (renderFragN lay html n 0 c 0 k)]
  | .dyn _ none _ _ => []
  | n@(.cond fs pick) => renderPickN lay html n c 0 pick fs
  | n@(.each b a count) =>
    if count = 0 then renderOptN lay html n c 1 a
    else (List.range count).flatMap fun _ => renderFragN lay html n 0 c 0 b
  | n@(.comp k) =>
    let dk := renderFragN lay html n 0 c 0 k
    let nm := namedOf lay html n c 0 k
    layItems dk nm lay
  | n@(.root k) => renderFragN lay html n 0 c 0 k
  | .html => html.map leaf
  | _ => []
  termination_by structural x => x

/-- The named slot content `name` of the children `ms` of the component `o`, from index `j`: the
    element instances of the children with `slot="name"` (legacy.slot.named). -/
def namedOf (lay : List LItem) (html : List String) (o : Node) (c : List TFrame) (j : Nat) :
    List Node → String → List (Tree TRef)
  | [], _ => []
  | m@(.el _ tag as kk) :: ms, name =>
    (if slotName as == some name then
      [.mk { tag, attrs := concreteAttrs as, src := some ⟨m, ⟨o, 0, j⟩ :: c⟩ }
        (renderFragN lay html m 0 (⟨o, 0, j⟩ :: c) 0 kk)]
    else []) ++ namedOf lay html o c (j + 1) ms name
  | _ :: ms, name => namedOf lay html o c (j + 1) ms name
  termination_by structural ms => ms

/-- `renderPick` for `renderN`. -/
def renderPickN (lay : List LItem) (html : List String) (n : Node) (c : List TFrame) (i pick : Nat) :
    List (Option (List Node)) → List (Tree TRef)
  | [] => []
  | f :: fs => if i = pick then renderOptN lay html n c i f else renderPickN lay html n c (i + 1) pick fs
  termination_by structural fs => fs

/-- `renderOpt` for `renderN`. -/
def renderOptN (lay : List LItem) (html : List String) (n : Node) (c : List TFrame) (fi : Nat) :
    Option (List Node) → List (Tree TRef)
  | none => []
  | some f => renderFragN lay html n fi c 0 f
  termination_by structural f => f

/-- `renderFrag` for `renderN`. -/
def renderFragN (lay : List LItem) (html : List String) (owner : Node) (fi : Nat) (c : List TFrame)
    (j : Nat) : List Node → List (Tree TRef)
  | [] => []
  | m :: ms => renderN lay html (⟨owner, fi, j⟩ :: c) m ++ renderFragN lay html owner fi c (j + 1) ms
  termination_by structural ms => ms

end

/-- The document of the concrete render of `css-named`: the render under `main`, inside `body`
    and `html`, with the element instances of scoped elements bearing the scope (css.scope.mark). -/
def documentN (lay : List LItem) (html : List String) (t : List Node) (m : Marks) : Tree TRef :=
  let rec mark : Tree TRef → Tree TRef
    | .mk i ks => .mk { i with bears := (i.src.map fun (s : TRef) => m.els.contains s.id).getD false } (ks.map mark)
  .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] }
    [.mk { tag := "main", attrs := [] } ((renderN lay html [] (.root t)).map mark)]]

/-- The input of `css-named` (sec-annex-d-style-executable): `css` with the markup of the child
    component (`layout`, default `[dflt]`) and the elements of `{@html ...}`. -/
structure CssNamedInput where
  template : List Node
  sheet : List Item
  scope : Option String := none
  staticMarks : Option Bool := none
  layout : Option (List LItem) := none
  html : Option (List String) := none
deriving FromJson

/-- The output of `css-named` (sec-annex-d-style-executable): the codes of the early errors, the
    used complex selectors, the scoped elements, the relative selectors marked for
    ScopeComplexSelector and the number of `css_unused_selector` warnings with the analysis as
    specified (`slotP`), the same with `slot0` (`used0`, `scopedElements0`, `rels0`, `warnings0`,
    step 4.b before its correction, as the reference implements it), whether the input meets the
    hypotheses of `documentN_rendersN` (`renderOK`: the blocks pick a fragment that exists or may
    be absent, and the layout renders each slot at most once), the effective selectors, and for
    every element below `main` in document order
    its element id (or null), whether it bears the scope and the properties of the effective rules
    that match it. -/
def cssNamedRun (inp : CssNamedInput) : Json :=
  let sx := inp.staticMarks.getD true
  let m := pruneP slotP inp.sheet inp.template defaultFuel sx
  let m0 := pruneP slot0 inp.sheet inp.template defaultFuel sx
  let rules := effectiveFix inp.sheet m
  let doc := documentN (inp.layout.getD [.dflt]) (inp.html.getD []) inp.template m
  let ap := ((treePos [] doc).drop 3).map fun p =>
    (p.info.src.map (·.id), p.info.bears,
      (rules.filter fun r => r.sel.any fun c => matchCx Opq.none c p).flatMap (·.props) |>.eraseDups)
  Json.mkObj [
    ("errors", toJson (sheetErrors inp.sheet)),
    ("used", toJson m.used.eraseDups),
    ("used0", toJson m0.used.eraseDups),
    ("scopedElements", toJson m.els.eraseDups),
    ("scopedElements0", toJson m0.els.eraseDups),
    ("rels", toJson m.rels.eraseDups),
    ("rels0", toJson m0.rels.eraseDups),
    ("warnings", toJson (warnItems m.used inp.sheet)),
    ("warnings0", toJson (warnItems m0.used inp.sheet)),
    ("renderOK", toJson (picksOKFrag inp.template && layOK (inp.layout.getD [.dflt]))),
    ("effective", toJson (rules.map fun r => listText (inp.scope.getD "S") r.sel)),
    ("applied", toJson (ap.map fun (s, b, ps) =>
      Json.mkObj [("id", toJson s), ("scoped", toJson b), ("props", toJson ps)]))]

/-- The subcommand `css-named`: `CssNamedInput` (an object or an array of objects), the output of
    `cssNamedRun` (sec-annex-d-style-executable). -/
def cssNamedCommand : SvelteCore.Command where
  name := "css-named"
  summary := "pruning with named slots anywhere in the markup of a component (sec-possibleelementsiblings, legacy.slot.named)"
  run j := do
    match j with
    | .arr xs => do
      let outs ← xs.toList.mapM fun x => do
        let inp ← (fromJson? x : Except String CssNamedInput)
        pure (cssNamedRun inp)
      pure (Json.arr outs.toArray)
    | _ =>
      let inp ← (fromJson? j : Except String CssNamedInput)
      pure (cssNamedRun inp)

end SvelteStyle.Integ
