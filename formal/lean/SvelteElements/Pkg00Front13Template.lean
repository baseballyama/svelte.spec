/-
  Annex D.12 (SvelteElements), work package 00-front-13: the template that the analysis of the style sheet works on
  (sec-css-analysis-template), computed from the abstract syntax of the component, and PruneStyleSheet on it
  (sec-prunestylesheet). The template is that of `Pkg17Styling06`, with snippets, render sites and `svelte:head`.

  What an identifier refers to is ResolveBinding of the model. The JavaScript oracle gives only the form of the
  expressions in attributes (`Forms`: literals, conditional and logical expressions, arrays, objects), which
  Gather reads (sec-possibleattributevalues).
-/
import SvelteStatic.Pkg00Front13Main
import SvelteStyle.Pkg17Styling06Analysis
import SvelteStyle.Pkg17Styling01
import SvelteStyle.FullFix

namespace SvelteElements.Pkg00Front13

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg00Front13
open SvelteStatic.Pkg02Markup05 (stOf)
open SvelteStyle (GExprJ gatherJ)
open SvelteStyle.Pkg17Styling06 (Callee At Search searchOf pathElements)

/-- A node of the template of the analysis (sec-css-analysis-template). -/
abbrev TNode := SvelteStyle.Pkg17Styling06.Node

/-! ## Attributes -/

/-- The forms of the expressions in attributes, by position (sec-possibleattributevalues); an expression without an
    entry is one of the forms that Gather gives unknown for. -/
abbrev Forms := List (Span × GExprJ)

/-- Gather(e, isClass, false) of the expression `j`, as a form that has these values as literals. -/
def valuesOf (fs : Forms) (isClass : Bool) (j : Js) : SvelteStyle.GExpr :=
  match fs.find? fun p => decide (p.1 = j.span) with
  | none => .other
  | some p => match gatherJ isClass false p.2 with
    | none => .other
    | some [] => .arr []
    | some (v :: vs) => vs.foldl (fun g v => .cond g (.lit v.toStr)) (.lit v.toStr)

/-- The value of an attribute (sec-possibleattributevalues). -/
def attrValue (fs : Forms) (isClass : Bool) : AttrValue → SvelteStyle.AVal
  | .boolean => .none
  | .expression e _ _ => .chunks [.expr (valuesOf fs isClass e) ""]
  | .chunks _ [] => .text ""
  | .chunks _ [.text _ d _] => .text d
  | .chunks _ cs => .chunks (cs.map fun
    | .text _ d _ => .text d
    | .expression e _ => .expr (valuesOf fs isClass e) "")

/-- An item of a start tag, as AttributeMightMatch reads it (sec-attributemightmatch). -/
def attrItem (fs : Forms) : AttrItem → List SvelteStyle.Attr
  | .attribute a => [.attr a.name (attrValue fs (SvelteStyle.ciEq a.name "class") a.value)]
  | .spread _ _ => [.spread []]
  | .directive d => match d.kind with
    | .class_ => [.classDir d.name true]
    | .style => [.styleDir d.name]
    | .bind => [.bind d.name]
    | _ => []
  | .attach _ _ => []

/-! ## Render sites -/

section
variable (u : UInput) (c : Component)

/-- The binding is a prop (sec-props-declarations, sec-legacy-props-declarations), also a rest prop. -/
def isPropBinding (b : Binding) : Bool :=
  bindingRune (u.ctx c).syn c b == some .props ||
    (!(u.ctx c).runes && (Pkg91AnnexBLegacy03.declaredProps (u.ctx c)).any (sameBinding b))

/-- What the identifier at `sp` refers to, for the render sites (sec-css-analysis-template): a snippet of the
    component, by the position of its name; a name that is not bound, an import or a prop; anything else, also a
    store subscription. -/
def identRef (sp : Span) : Callee :=
  match (u.ctx c).refs.find? fun r => decide (r.ref.span = sp) with
  | none => .ext
  | some r => match r.binding with
    | none => if r.isStoreSub (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c then .unknown else .ext
    | some b =>
      if b.form == .snippet then .snip b.span.start
      else if b.form == .import_ || b.form == .typeImport || isPropBinding u c b then .ext
      else .unknown

/-- The syntax tree of an expression without parentheses and TypeScript syntax. -/
def treeOf (j : Js) : Option Es :=
  ((treesAt u c j).map Pkg05DerivedEffects01.erase).head?

/-- What a render tag calls. -/
def renderRef (j : Js) : Callee :=
  match treeOf u c j with
  | some (.call (.ident _ sp) _ _ _) | some (.node "ChainExpression" [.call (.ident _ sp) _ _ _] _) => identRef u c sp
  | _ => .unknown

/-- What an item of the start tag of a component refers to: nothing for a literal, a text, a mixture of texts and
    expressions, and an attribute without a value; anything for a spread attribute and a `bind:` directive. -/
def itemRef (this : Option Span) : AttrItem → List Callee
  | .spread _ _ => [.unknown]
  | .directive d => if d.kind == .bind then [.unknown] else []
  | .attach _ _ => []
  | .attribute a =>
    if this = some a.span then [] else match a.value.singleExpression? with
    | none => []
    | some j => match treeOf u c j with
      | some (.lit _ _) => []
      | some (.ident _ sp) => [identRef u c sp]
      | _ => [.unknown]

/-- What the attributes `failed` and `pending` of a `svelte:boundary` refer to by an identifier. -/
def boundaryRef : AttrItem → List Callee
  | .attribute a => if a.name == "failed" || a.name == "pending" then
      match a.value.singleExpression?.bind (treeOf u c) with
      | some (.ident _ sp) => [identRef u c sp]
      | _ => []
    else []
  | _ => []

end

/-! ## The template -/

/-- What the template needs from the component. `slot`, `title`: the element at this position is a slot element or a
    title element (sec-classifyelement). -/
structure Conv where
  slot : Span → Bool
  title : Span → Bool
  attrs : AttrItem → List SvelteStyle.Attr
  render : Js → Callee
  item : Option Span → AttrItem → List Callee
  boundary : AttrItem → List Callee

mutual

/-- The nodes of a fragment (sec-css-analysis-template). -/
def tNodes (k : Conv) : List Node → List TNode
  | [] => []
  | n :: ns => tNode k n ++ tNodes k ns

/-- A node (sec-css-analysis-template). A comment, a const tag, a debug tag and a declaration tag are nothing. -/
def tNode (k : Conv) : Node → List TNode
  | .text _ | .expressionTag _ => [.text]
  | .element e => tElement k e
  | .ifBlock b => tIf k b
  | .eachBlock b => tEach k b
  | .awaitBlock b => tAwait k b
  | .keyBlock b => tKey k b
  | .snippetBlock b => tSnippet k b
  | .htmlTag t => [.wrap t.span.start .html [] []]
  | .renderTag t => [.wrap t.span.start .render [] [k.render t.expr]]
  | .comment _ | .constTag _ | .debugTag _ | .declarationTag _ => []

/-- An element. A title element and the special elements that are neither elements, components nor blocks for the
    analysis (`svelte:fragment`) only have their content. -/
def tElement (k : Conv) : Element → List TNode
  | ⟨form, name, nameSpan, as, kids, ending, sp⟩ =>
    let this := (Ctx.thisAttribute? ⟨form, name, nameSpan, as, [], ending, sp⟩).map (·.span)
    match form with
    | .regular =>
      if k.slot sp then [.wrap sp.start .slot (tNodes k kids) []]
      else if k.title sp then [.root (tNodes k kids)]
      else [.el sp.start name (as.flatMap k.attrs) (tNodes k kids)]
    | .component | .special .component | .special .self =>
      [.wrap sp.start .comp (tNodes k kids) (as.flatMap (k.item this))]
    | .special .element =>
      [.dyn sp.start ((as.filter fun | .attribute a => !decide (this = some a.span) | _ => true).flatMap k.attrs)
        (tNodes k kids)]
    | .special .boundary => [.wrap sp.start .boundary (tNodes k kids) (as.flatMap k.boundary)]
    | .special .head => [.head (tNodes k kids)]
    | _ => [.root (tNodes k kids)]

/-- An if block: its branches and its `{:else}` fragment, which may be absent. -/
def tIf (k : Conv) : IfBlock → List TNode
  | ⟨branches, alternate, sp⟩ => [.cond sp.start (tBranches k branches ++ [tOpt k alternate])]

def tBranches (k : Conv) : List IfBranch → List (Option (List TNode))
  | [] => []
  | b :: bs => tBranch k b :: tBranches k bs

def tBranch (k : Conv) : IfBranch → Option (List TNode)
  | ⟨_, body, _⟩ => some (tNodes k body)

def tOpt (k : Conv) : Option (List Node) → Option (List TNode)
  | none => none
  | some ns => some (tNodes k ns)

def tEach (k : Conv) : EachBlock → List TNode
  | ⟨_, _, _, _, body, fallback, sp⟩ => [.each sp.start (tNodes k body) (tOpt k fallback)]

def tAwait (k : Conv) : AwaitBlock → List TNode
  | ⟨_, pending, t, e, sp⟩ => [.cond sp.start [tOpt k pending, tClause k t, tClause k e]]

def tClause (k : Conv) : Option AwaitClause → Option (List TNode)
  | none => none
  | some ⟨_, body, _, _⟩ => some (tNodes k body)

def tKey (k : Conv) : KeyBlock → List TNode
  | ⟨_, body, sp⟩ => [.cond sp.start [some (tNodes k body)]]

/-- A snippet block; its number is the position of its name, that of its binding. -/
def tSnippet (k : Conv) : SnippetBlock → List TNode
  | ⟨name, _, _, body, _⟩ => [.snippet name.span.start name.name (tNodes k body)]

end

/-- **The analyzed template of a component** (sec-css-analysis-template). -/
def template (u : UInput) (c : Component) (fs : Forms) : List TNode :=
  let es := elems (stOf u) c
  let slots := (es.filter fun s => Ctx.isSlotElement s.v.ancestors s.e).map (·.e.span)
  let titles := (es.filter fun s => Ctx.isTitleElement s.v.ancestors s.e).map (·.e.span)
  tNodes { slot := slots.contains, title := titles.contains, attrs := attrItem fs, render := renderRef u c,
           item := itemRef u c, boundary := boundaryRef u c } c.fragment

/-! ## The analysis -/

/-- The `select` element around the element `a`. -/
def selectOf (a : At) : Option At := (pathElements a.ctx).find? (·.tagIs "select")

/-- `a` is inside the element `s`. -/
def insideOf (s a : At) : Bool := (pathElements a.ctx).any fun x => x.id == s.id

/-- Step 2.b.i of AncestorElements (sec-ancestorelements): the `selectedcontent` element that shows a clone of the
    `option` element `a`. -/
def cloneOf (t : List TNode) (a : At) : Option At :=
  if a.tagIs "option" then
    (selectOf a).bind fun s => (SvelteStyle.Pkg17Styling06.elements t).find? fun x => x.tagIs "selectedcontent" && insideOf s x
  else none

/-- Step 4 of DescendantElements (sec-descendantelements): the `option` elements whose content the
    `selectedcontent` element `a` can show. -/
def clonedOptions (t : List TNode) (a : At) : List At :=
  if a.tagIs "selectedcontent" then
    match selectOf a with
    | some s => (SvelteStyle.Pkg17Styling06.elements t).filter fun x => x.tagIs "option" && insideOf s x
    | none => []
  else []

/-- The searches of `Pkg17Styling06` with the clones of `selectedcontent` elements. -/
def search (t : List TNode) : Search :=
  let S := searchOf t
  { S with
    anc := fun ctx adj => (S.anc ctx adj).flatMap fun a => (cloneOf t a).toList ++ [a]
    desc := fun a adj => S.desc a adj ++ (clonedOptions t a).flatMap (S.desc · adj) }

/-- The complex selectors that PruneStyleSheet marks as used (sec-prunestylesheet), as
    `Pkg17Styling06.prune`. -/
def usedSelectors (sheet : List SvelteStyle.Item) (t : List TNode) : List Nat :=
  (SvelteStyle.Pkg17Styling06.pruneItems (search t) (SvelteStyle.envOf sheet false)
    (SvelteStyle.Pkg17Styling05.itemsCost [] sheet) (SvelteStyle.Pkg17Styling06.subjects t) [] sheet).used ++
  SvelteStyle.Pkg17Styling05.stepOne (SvelteStyle.envOf sheet false) sheet

end SvelteElements.Pkg00Front13
