/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: the static semantics that the HTML tag depends on, from the
  abstract syntax (`SvelteCore.Node`) to the templates of `Pkg10TemplateTags13.lean`:

  * the namespace of the fragment of the tag (sec-fragment-namespace: `Unify.fragNs`) gives the container in which
    the markup is parsed (`container`, sec-renderhtmltag step 2.g);
  * white space processing (sec-cleanfragmentnodes: `Unify.cleanN`) and the asynchronous expressions decide whether
    the tag is **sole** (`soleTag`, sec-html-tag-runtime);
  * the `svelte-ignore` comments decide whether it is covered (`covered`, sec-svelte-ignore-scope).

  `lowerF` is the lowering of one fragment, with a bound on the nesting. The theorems are about every call of it, so
  about every fragment of a component.
-/
import SvelteSSR.Pkg10TemplateTags13View
import SvelteStatic.Pkg02Markup05Scope

namespace SvelteSSR.Pkg10TemplateTags13

open SvelteCore SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender (Ns normTag creationNs)
open SvelteStatic (isIgnoreComment nodeSpan)
open SvelteStatic.Pkg91AnnexBLegacy02 (IgnoreData Trivia own_ignores)
open SvelteStatic.Pkg02Markup05 (Ignoring namesB namesB_iff)

set_option autoImplicit false

/-! ## Asynchronous expressions -/

/-- What the analysis of the scripts and the expressions answers about an expression: whether it contains a
    suspending `await` expression (sec-issuspendingawait), and the bindings that it references, directly or inside a
    function in it; and which bindings have an asynchronous initialization: those of the instance script that depend
    on a script step (sec-async-script-steps), and those of a const tag or a declaration tag that is evaluated
    asynchronously. -/
structure Facts where
  suspends : Js → Bool := fun _ => false
  refs : Js → List String := fun _ => []
  asyncBinding : String → Bool := fun _ => false

/-- Whether the expression of an HTML tag is asynchronous (sec-html-tag-runtime). -/
def Facts.async (A : Facts) (e : Js) : Bool := A.suspends e || (A.refs e).any A.asyncBinding

theorem async_iff (A : Facts) (e : Js) :
    A.async e = true ↔ A.suspends e = true ∨ ∃ x ∈ A.refs e, A.asyncBinding x = true := by
  simp [Facts.async]

/-! ## Comments -/

/-- The nodes of the fragment `src` before the node at `sp`. -/
def before (src : List Node) (sp : Span) : List Node := src.takeWhile fun n => nodeSpan n != sp

/-- The data of the `svelte-ignore` comments that apply to a node after the siblings `l`. -/
def ownIgnores (l : List Node) : List String :=
  (l.reverse.takeWhile (fun | .comment _ | .text _ => true | _ => false)).filterMap
    (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none
         | _ => none)

/-- Whether a `svelte-ignore hydration_html_changed` comment covers the node at `sp` of the fragment `src`
    (sec-svelte-ignore-scope); `ign` says it for the node that has the fragment. -/
def covered (runes ign : Bool) (src : List Node) (sp : Span) : Bool :=
  ign || (ownIgnores (before src sp)).any fun d => namesB runes changedCode d

theorem before_eq (l r : List Node) (n : Node) (h : ∀ m ∈ l, nodeSpan m ≠ nodeSpan n) :
    before (l ++ n :: r) (nodeSpan n) = l := by
  unfold before
  induction l with
  | nil => simp
  | cons m l ih =>
    have : (nodeSpan m != nodeSpan n) = true := by simpa using h m List.mem_cons_self
    rw [List.cons_append, List.takeWhile_cons, ite_eq_left this, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- **The comments that cover a node** (html-tag.hydrate.warning, sec-svelte-ignore-scope): one that covers the node
    that has the fragment, or a `svelte-ignore` comment before the node, with only comments and text between, whose
    codes contain `hydration_html_changed`. The nodes before it are at other places of the source text. -/
theorem covered_iff (runes ign : Bool) (l r : List Node) (n : Node)
    (h : ∀ m ∈ l, nodeSpan m ≠ nodeSpan n) :
    covered runes ign (l ++ n :: r) (nodeSpan n) = true ↔
      ign = true ∨ ∃ d, IgnoreData l d ∧ Ignoring runes d changedCode := by
  unfold covered
  rw [before_eq l r n h, Bool.or_eq_true, List.any_eq_true]
  refine or_congr Iff.rfl (exists_congr fun d => and_congr (own_ignores l d) ?_)
  exact namesB_iff runes (by simp [changedCode, SvelteStatic.warningCodes]) d

/-! ## The lowering -/

/-- The container in which the markup of an HTML tag that is not sole is parsed, for the namespace of its fragment
    (sec-renderhtmltag step 2.g). -/
def container : Ns → Ctx
  | .svg => ⟨.svg, "svg"⟩
  | .mathml => ⟨.mathml, "math"⟩
  | .html => ⟨.html, "template"⟩

/-- The sole HTML tag of the content of a regular element, after white space processing (sec-html-tag-runtime). -/
def soleTag (async : Js → Bool) : List Node → Option HtmlTag
  | [.htmlTag t] => if async t.expr then none else some t
  | _ => none

/-- An item of a fragment: a text run, or another node. -/
inductive Item where
  | run (ps : List Part)
  | node (n : Node)

/-- Put a part in front of the text run at the start of the items. -/
def push (p : Part) : List Item → List Item
  | .run ps :: r => .run (p :: ps) :: r
  | r => .run [p] :: r

/-- The text runs and the other nodes of a fragment, in order (sec-expression-tag-runtime). -/
def items : List Node → List Item
  | [] => []
  | .text t :: r => push (.text t.data) (items r)
  | .expressionTag t :: r => push (.expr t.expr) (items r)
  | n :: r => .node n :: items r

/-- A component: its template and its `namespace` option. -/
structure Comp where
  nodes : List Node
  ns : Ns := .html

/-- What the lowering of a component reads: the answers about its expressions, the components, and the mode. -/
structure Cfg where
  facts : Facts
  comps : List (String × Comp)
  runes : Bool := true

/-- The static attributes of an element. -/
def attrsOf : List AttrItem → Except String (List (String × String))
  | [] => pure []
  | .attribute a :: r => do
    let rest ← attrsOf r
    match a.value with
    | .boolean => pure ((a.name, "") :: rest)
    | .chunks _ [.text _ d _] => pure ((a.name, d) :: rest)
    | _ => throw s!"unsupported attribute: {a.name}"
  | _ :: _ => throw "unsupported attribute"

/-- The context of the root fragment of a component (sec-compile-options-semantics). -/
def rootCtx (ns : Ns) : FCtx := { inh := ns, cls := { seCls := clsOfNs ns }, seNs := ns, optNs := ns }

/-- The lowering of a fragment: its context, whether a comment covers the node that has it, its parent, its nodes. -/
abbrev LowerF := FCtx → Bool → PKind → List Node → Except String (List T)

/-- The namespace that a text `xmlns` attribute gives a `svelte:element` (sec-svelteelementnamespace step 1). -/
def xmlnsOf (as : List (String × String)) (d : Ns) : Ns :=
  match as.lookup "xmlns" with
  | some "http://www.w3.org/2000/svg" => .svg
  | some "http://www.w3.org/1998/Math/MathML" => .mathml
  | some _ => .html
  | none => d

section
variable (K : Cfg)

/-- The context of the content of the regular element `e` in a fragment with the namespace `fns`. -/
def insideOf (f : FCtx) (fns : Ns) (e : Element) : FCtx :=
  f.inside e.name (elemNs e.name fns f.encl) (ofM (Markup.childNs e.name (clsU f.cls e.name e.children)))

/-- The content of a regular element after white space processing. -/
def contentOf (f : FCtx) (fns : Ns) (e : Element) : List Node :=
  let fi := insideOf f fns e
  cleanN (wctx fi (fragNs fi.cls fi.inh (.regular e.name (clsU f.cls e.name e.children)) e.children)) e.children

/-- The branches of an if block as nested if blocks (sec-if-block-syntax). -/
def lowerIf (rec : List Node → Except String (List T)) (alt : List T) : List IfBranch → Except String (List T)
  | [] => pure alt
  | br :: brs => do
    let a ← rec br.body
    let b ← lowerIf rec alt brs
    pure [.ifb br.test a b]

/-- Lower one item of a fragment with the namespace `fns` and the source nodes `src`; `rec` lowers the fragments
    of the item. -/
def lowerItem (rec : LowerF) (f : FCtx) (fns : Ns) (ign : Bool) (src : List Node) : Item → Except String (List T)
  | .run ps => pure [.text ps]
  | .node n =>
    let ign' := covered K.runes ign src (nodeSpan n)
    match n with
    | .htmlTag t => pure [.html ⟨t.expr, ign'⟩ (container fns)]
    | .ifBlock b => do
      let alt ← match b.alternate with
        | some a => rec (f.below fns) ign' .block a
        | none => pure []
      lowerIf (rec (f.below fns) ign' .block) alt b.branches
    | .element e => match e.form with
      | .regular =>
        if ["script", "style", "textarea", "title", "select", "option", "noscript"].contains e.name then
          throw s!"unsupported element: {e.name}"
        else do
        let ens := elemNs e.name fns f.encl
        let tag := normTag ens e.name
        let attrs ← attrsOf e.attributes
        match soleTag K.facts.async (contentOf f fns e) with
        | some t => pure [.sole ens tag attrs ⟨t.expr, covered K.runes ign' e.children t.span⟩]
        | none => do
          let kids ← rec (insideOf f fns e) ign' (.regular e.name (clsU f.cls e.name e.children)) e.children
          pure [.elem ens tag attrs kids]
      | .component => do
        if !e.attributes.isEmpty || !e.children.isEmpty then throw "unsupported: props and content of a component"
        match K.comps.lookup e.name with
        | some c => rec (rootCtx c.ns) false .rootLike c.nodes
        | none => throw s!"unknown component: {e.name}"
      | .special .element => do
        let isThis : AttrItem → Bool := fun
          | .attribute a => a.name == "this"
          | _ => false
        let some this := (e.attributes.filter isThis).findSome? (fun
          | .attribute a => a.value.singleExpression?
          | _ => none) | throw "svelte:element: the tag must be an expression"
        let attrs ← attrsOf (e.attributes.filter fun a => !isThis a)
        let sns := xmlnsOf attrs f.seNs
        let kids ← rec { f.resetC sns with seNs := sns } ign' (.fixed sns) e.children
        pure [.dyn sns this attrs kids]
      | _ => throw s!"unsupported element: {e.name}"
    | _ => throw "unsupported node"

/-- Lower the items of a fragment, in order. -/
def lowerItems (g : Item → Except String (List T)) : List Item → Except String (List T)
  | [] => pure []
  | i :: is => do
    let a ← g i
    let r ← lowerItems g is
    pure (a ++ r)

/-- **The lowering of a fragment**: its namespace, white space processing, then its items; the first argument bounds
    the nesting. -/
def lowerF : Nat → LowerF
  | 0, _, _, _, _ => throw "the template is too deep"
  | n + 1, f, ign, parent, nodes =>
    let fns := fragNs f.cls f.inh parent nodes
    lowerItems (lowerItem K (lowerF n) f fns ign nodes) (items (cleanN (wctx f fns) nodes))

/-! ## Theorems about every fragment -/

theorem push_node (p : Part) (X Y : List Item) (n : Node) :
    push p (X ++ .node n :: Y) = push p X ++ .node n :: Y := by
  cases X with
  | nil => rfl
  | cons x X => cases x <;> rfl

theorem items_tag (a b : List Node) (t : HtmlTag) :
    items (a ++ .htmlTag t :: b) = items a ++ .node (.htmlTag t) :: items b := by
  induction a with
  | nil => rfl
  | cons n a ih => cases n <;> simp [items, ih, push_node]

theorem lowerItems_append (g : Item → Except String (List T)) (a b : List Item) {ts : List T}
    (h : lowerItems g (a ++ b) = .ok ts) :
    ∃ ta tb, lowerItems g a = .ok ta ∧ lowerItems g b = .ok tb ∧ ts = ta ++ tb := by
  induction a generalizing ts with
  | nil => exact ⟨[], ts, rfl, h, rfl⟩
  | cons i a ih =>
    obtain ⟨x, h1, h⟩ := bind_ok.mp h
    obtain ⟨r, h2, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨ta, tb, g1, g2, rfl⟩ := ih h2
    exact ⟨x ++ ta, tb, by simp only [lowerItems, h1, g1, bind, Except.bind, pure, Except.pure], g2,
      by simp⟩

/-- **The place and the context of an HTML tag in any fragment** (html-tag.siblings, html-tag.namespace,
    html-tag.only-child): the tag is a node of the fragment between the nodes before and after it; its markup is
    parsed in the container of the namespace of the fragment, whatever the parent of the fragment is; and it is
    covered by the comments of `covered`. -/
theorem lower_tag (n : Nat) (f : FCtx) (ign : Bool) (parent : PKind) (nodes : List Node) {ts : List T}
    (h : lowerF K (n + 1) f ign parent nodes = .ok ts) {a b : List Node} {t : HtmlTag}
    (hc : cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes = a ++ .htmlTag t :: b) :
    ∃ ta tb, ts = ta ++ .html ⟨t.expr, covered K.runes ign nodes t.span⟩
      (container (fragNs f.cls f.inh parent nodes)) :: tb := by
  simp only [lowerF] at h
  rw [hc, items_tag] at h
  obtain ⟨ta, tb, -, h2, rfl⟩ := lowerItems_append _ _ _ h
  obtain ⟨x, h3, h2⟩ := bind_ok.mp h2
  obtain ⟨r, -, h2⟩ := bind_ok.mp h2
  cases h2
  cases h3
  exact ⟨ta, r, rfl⟩

theorem soleTag_iff (async : Js → Bool) (l : List Node) (t : HtmlTag) :
    soleTag async l = some t ↔ l = [.htmlTag t] ∧ async t.expr = false := by
  unfold soleTag
  split
  · split <;> simp_all <;> rintro rfl <;> assumption
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl; exact absurd rfl (h t)

/-- **When an HTML tag is sole** (html-tag.only-child): a regular element becomes an element with a sole tag exactly if
    white space processing leaves the tag as the only node of its content and the expression is not
    asynchronous. The parsing context of the tag is then the element. Otherwise the content is a fragment, to
    which `lower_tag` applies. -/
theorem lower_element (rec : LowerF) (f : FCtx) (fns : Ns) (ign : Bool) (src : List Node) (e : Element)
    (hf : e.form = .regular) {ts : List T} (h : lowerItem K rec f fns ign src (.node (.element e)) = .ok ts) :
    ∃ ens tag as, ens = elemNs e.name fns f.encl ∧ tag = normTag ens e.name ∧
      ((∃ t, contentOf f fns e = [.htmlTag t] ∧ K.facts.async t.expr = false ∧
          ts = [.sole ens tag as ⟨t.expr, covered K.runes (covered K.runes ign src e.span) e.children t.span⟩]) ∨
        (¬ (∃ t, contentOf f fns e = [.htmlTag t] ∧ K.facts.async t.expr = false) ∧ ∃ kids,
          rec (insideOf f fns e) (covered K.runes ign src e.span)
            (.regular e.name (clsU f.cls e.name e.children)) e.children = .ok kids ∧ ts = [.elem ens tag as kids])) := by
  simp only [lowerItem, hf] at h
  split at h
  · cases h
  obtain ⟨as, -, h⟩ := bind_ok.mp h
  refine ⟨_, _, as, rfl, rfl, ?_⟩
  split at h
  · rename_i t ht
    obtain ⟨h1, h2⟩ := (soleTag_iff _ _ _).mp ht
    cases h
    exact .inl ⟨t, h1, h2, rfl⟩
  · rename_i ht
    obtain ⟨kids, h1, h⟩ := bind_ok.mp h
    cases h
    refine .inr ⟨?_, kids, h1, rfl⟩
    rintro ⟨t, h2, h3⟩
    rw [(soleTag_iff _ _ _).mpr ⟨h2, h3⟩] at ht
    cases ht

/-! ## Namespaces -/

/-- **The content of an SVG element is in the SVG namespace** (html-tag.namespace), and that of a `foreignObject`
    element in the HTML namespace. -/
theorem svg_content (c : ClsCtx) (inh : Ns) (name : String) (nodes : List Node) :
    fragNs c inh (.regular name .svg) nodes = if name = "foreignObject" then .html else .svg := by
  by_cases h : name = "foreignObject" <;> simp [fragNs, Markup.childNs, h, ofM]

/-- **The content of a MathML element is in the MathML namespace** (html-tag.namespace). -/
theorem mathml_content (c : ClsCtx) (inh : Ns) (name : String) (nodes : List Node) (h : name ≠ "foreignObject") :
    fragNs c inh (.regular name .mathml) nodes = .mathml := by simp [fragNs, Markup.childNs, h, ofM]

theorem inferTop_keep (inh : Markup.Ns) (r : Option Markup.Ns) (c : Markup.Cls) (n : Markup.Ns)
    (hc : (c = .svg ∧ n = .svg) ∨ (c = .mathml ∧ n = .mathml)) (hi : inh = n) (l : List Markup.NNode)
    (hr : r = none ∨ r = some n) (h : ∀ m ∈ l, ∀ name k, m = .elem name k → k = c) :
    Markup.inferTop inh r l = n := by
  induction l generalizing r with
  | nil => rcases hr with rfl | rfl <;> simp [Markup.inferTop, hi]
  | cons m l ih =>
    have hl := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases m with
    | elem name k =>
      have hk := h _ List.mem_cons_self name k rfl
      subst hk
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl <;>
        exact ih _ (.inr rfl) hl
    | block ls => rcases hr with rfl | rfl <;> exact ih _ (by simp) hl
    | text s => rcases hr with rfl | rfl <;> exact ih _ (by simp) hl
    | other => rcases hr with rfl | rfl <;> exact ih _ (by simp) hl

/-- **A block in SVG or MathML content is in the same namespace** (html-tag.namespace), if every regular element
    directly in its branch is an element of this namespace; in particular a branch without elements. -/
theorem block_content (c : ClsCtx) (n : Ns) (hn : n ≠ .html) (nodes : List Node)
    (h : ∀ e, Node.element e ∈ nodes → e.form = .regular → clsU c e.name e.children = clsOfNs n) :
    fragNs c n .block nodes = n := by
  have key : Markup.inferTop (toM n) none (nodes.map (nnodeOf c 100000)) = toM n := by
    refine inferTop_keep (toM n) none (clsOfNs n) (toM n) ?_ rfl _ (.inl rfl) ?_
    · cases n <;> simp_all [clsOfNs, toM]
    · intro m hm name k hk
      obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp hm
      cases nd with
      | element e =>
        simp only [nnodeOf] at hk
        split at hk
        · rename_i hf; cases hk; exact h e hnd hf
        · cases hk
        · cases hk
      | _ => simp [nnodeOf] at hk
  simp only [fragNs, Markup.inferNs]
  rw [key]
  cases n <;> rfl

/-- The names of the start tags that the HTML parser does not keep in foreign content (HTML, the rules for parsing
    tokens in foreign content; for `font` only with some attributes). -/
def breakout : List String :=
  ["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em", "embed", "font", "h1", "h2",
   "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre", "ruby",
   "s", "small", "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"]

/-- The elements whose content the HTML parser reads as HTML: the HTML integration points and the MathML text
    integration points. -/
def integration : List String :=
  ["foreignObject", "desc", "title", "annotation-xml", "mi", "mo", "mn", "ms", "mtext"]

/-- What the HTML standard says of a fragment whose context element is an SVG or MathML element and no integration
    point: a start tag at the top level that is not one of `breakout` creates an element of the namespace of the
    context (HTML, any other start tag in foreign content, with the context as the adjusted current node). -/
def Foreign (P : Parser) : Prop :=
  ∀ c s, c.ns ≠ .html → c.name ∉ integration → ∀ ns n as ks, F.elem ns n as ks ∈ P c s → n ∉ breakout → ns = c.ns

/-- **The elements that an HTML tag inserts in SVG or MathML content are SVG or MathML elements**
    (html-tag.namespace): for any fragment in the namespace `n`, the context of the tag gives elements of `n`. -/
theorem namespace_elements (P : Parser) (hP : Foreign P) (m : Nat) (f : FCtx) (ign : Bool) (parent : PKind)
    (nodes : List Node) {ts : List T} (h : lowerF K (m + 1) f ign parent nodes = .ok ts) {n : Ns} (hn : n ≠ .html)
    (hns : fragNs f.cls f.inh parent nodes = n) {a b : List Node} {t : HtmlTag}
    (hc : cleanN (wctx f n) nodes = a ++ .htmlTag t :: b) :
    ∃ ta h' c tb, ts = ta ++ .html h' c :: tb ∧ h'.expr = t.expr ∧ c.ns = n ∧
      ∀ s ns nm as ks, F.elem ns nm as ks ∈ P c s → nm ∉ breakout → ns = n := by
  obtain ⟨ta, tb, e⟩ := lower_tag K m f ign parent nodes h (by rw [hns]; exact hc)
  refine ⟨ta, _, _, tb, e, rfl, by rw [hns]; cases n <;> rfl, ?_⟩
  intro s ns nm as ks hm hb
  rw [hns] at hm
  have := hP _ s (by cases n <;> simp_all [container]) (by cases n <;> simp_all [container, integration]) _ _ _ _ hm hb
  rw [this]; cases n <;> rfl

/-- **The elements of a sole HTML tag in an SVG or MathML element** (html-tag.namespace, html-tag.only-child): they are
    parsed with the parent as the context, so they have its namespace, unless the parent is an integration point. -/
theorem namespace_sole (P : Parser) (hP : Foreign P) (ns : Ns) (name s : String) (hn : ns ≠ .html)
    (hi : name ∉ integration) {ns' : Ns} {nm : String} {as : List (String × String)} {ks : List F}
    (hm : F.elem ns' nm as ks ∈ P ⟨ns, name⟩ s) (hb : nm ∉ breakout) : ns' = ns := hP _ s hn hi _ _ _ _ hm hb

end

end SvelteSSR.Pkg10TemplateTags13
