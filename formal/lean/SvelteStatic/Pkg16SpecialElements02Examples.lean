/-
  Annex D.3 (SvelteStatic), package 16-special-elements-02: the hypotheses of the theorems of the
  package can be satisfied. Every example applies theorems of the package.

  * a component with every error of the package and with the accepted neighbours (`bad`): window,
    title elements inside and outside `svelte:head`, `svelte:element` and boundaries;
  * `<svelte:window onkeydown={h} {@attach h} use:a={h} on:e|once={h} bind:innerWidth={o.w} />`,
    `<svelte:boundary onerror={h} failed="{h}" />` and
    `<svelte:element this="div" bind:this={h} />` for the acceptance by the whole of `check`.
-/
import SvelteStatic.Pkg16SpecialElements02Names

namespace SvelteStatic.Pkg16SpecialElements02.Examples

open SvelteCore
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression)
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainName PlainExpr HostElement ContainsText Site)

def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- The expression `o.w` is a member expression of `o`; every other expression is an identifier. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape f := if f.text = "o.w" then .member (js 0 1 "o") (.name "w") false else .identifier f.text
  declarations _ := []
  references f := [⟨if f.text = "o.w" then "o" else f.text, f.span, .read, 0, false⟩]
  topLevelAwait _ := false
  topLevel _ := []

def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

/-- An attribute with the name `n`, the value `v` and a span that starts at `a`. -/
def attr (n : String) (v : AttrValue) (a : Nat) : Attribute := ⟨n, ⟨a, a + 1⟩, v, ⟨a, a + 9⟩⟩
/-- The value `{h}`. -/
def exprH : AttrValue := .expression (js 0 1 "h") false ⟨0, 3⟩
/-- The value `"div"`. -/
def textV : AttrValue := .chunks .double [.text "div" "div" ⟨0, 3⟩]

/-- An element of the examples. -/
def el (f : ElementForm) (n : String) (as : List AttrItem) (ch : List Node) (a b : Nat) : Element :=
  { form := f, name := n, nameSpan := ⟨a, a⟩, attributes := as, children := ch, ending := .endTag
    span := ⟨a, b⟩ }

/-! ## One component with the errors and their neighbours -/

/-- `<svelte:window onkeydown={h} title="div">` -/
def window : Element := el (.special .window) "svelte:window"
  [.attribute (attr "onkeydown" exprH 1), .attribute (attr "title" textV 11)] [] 0 30
/-- `<title x="div"><!-- --></title>` in `svelte:head`: a title element. -/
def title1 : Element := el .regular "title" [.attribute (attr "x" textV 41)]
  [.comment ⟨"", ⟨51, 55⟩⟩] 40 60
/-- The same inside an `svg` element in `svelte:head`: a regular element. -/
def title2 : Element := el .regular "title" [.attribute (attr "x" textV 71)]
  [.comment ⟨"", ⟨81, 85⟩⟩] 70 90
def svg : Element := el .regular "svg" [] [.element title2] 65 95
def head : Element := el (.special .head) "svelte:head" [] [.element title1, .element svg] 35 100
/-- `<svelte:element this="div">` -/
def dynamic : Element := el (.special .element) "svelte:element" [.attribute (attr "this" textV 101)]
  [] 100 120
/-- `<svelte:element>` -/
def missing : Element := el (.special .element) "svelte:element" [] [] 120 140
/-- `<svelte:boundary onerror="div">` -/
def boundary : Element := el (.special .boundary) "svelte:boundary"
  [.attribute (attr "onerror" textV 141)] [] 140 160

def bad : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := []
    fragment := [.element window, .element head, .element dynamic, .element missing,
      .element boundary] }

/-- The ancestors of the children of `svelte:head`. -/
def inHead : List Anc := [.element (.special .head) "svelte:head" []]
/-- The ancestors of the children of the `svg` element. -/
def inSvg : List Anc := .element .regular "svg" [] :: inHead

/-- The elements of the component, with their ancestors. -/
theorem places {e : Element} {a : List Anc} : Placed bad e a ↔
    (e, a) ∈ [(window, []), (head, []), (dynamic, []), (missing, []), (boundary, []),
      (title1, inHead), (svg, inHead), (title2, inSvg)] := by
  rw [← mem_fragVisits_iff st]
  have hv : (fragVisits st bad).map (fun v => (v.nodes, v.ancestors)) =
      [(bad.fragment, []), ([], [.element window.form window.name (attrNames window.attributes)]),
        (head.children, inHead), (title1.children, .element .regular "title" ["x"] :: inHead),
        (svg.children, inSvg), (title2.children, .element .regular "title" ["x"] :: inSvg),
        ([], [.element dynamic.form dynamic.name (attrNames dynamic.attributes)]),
        ([], [.element missing.form missing.name []]),
        ([], [.element boundary.form boundary.name (attrNames boundary.attributes)])] := rfl
  have h1 : (∃ v ∈ fragVisits st bad, Holds v e a) ↔
      ∃ q ∈ (fragVisits st bad).map (fun v => (v.nodes, v.ancestors)),
        Node.element e ∈ q.1 ∧ q.2 = a := by
    simp only [List.mem_map, Holds]
    constructor
    · rintro ⟨v, hv, h⟩; exact ⟨_, ⟨v, hv, rfl⟩, h⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩; exact ⟨v, hv, h⟩
  rw [h1, hv]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    bad, head, svg, title1, title2, el, Node.element.injEq, false_and, reduceCtorEq, Prod.mk.injEq,
    false_or]
  constructor
  · rintro (⟨h | h | h | h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;>
      simp [h]

/-- `DistinctPlaces` can be satisfied. -/
theorem distinct : DistinctPlaces bad := by
  intro e a e' a' h h' hs
  rw [places] at h h'
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hs (by decide)

theorem not_single : ¬ SingleExpression textV := by rintro ⟨_, _, h⟩; cases h

theorem title1_is : TitleElement inHead title1 :=
  ⟨rfl, rfl, [], _, _, [], rfl, passedThrough_nil _ _⟩

theorem title2_is_not : ¬ TitleElement inSvg title2 :=
  (not_titleElement_iff rfl rfl).mpr (.inr ⟨[], _, inHead, rfl,
    .inl ⟨_, _, rfl, fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩,
    passedThrough_nil _ _⟩)

/-- In a slot element in `svelte:head`, a `title` is a title element; in a regular `slot` element
    (inside an element with `shadowrootmode`) it is not (sec-svelte-head-title,
    sec-classifyelement). -/
example : TitleElement (.element .regular "slot" [] :: inHead) title1 ∧
    ¬ TitleElement (.element .regular "slot" [] :: .element .regular "template" ["shadowrootmode"] ::
      inHead) title1 := by
  rw [← isTitleElement_iff, ← isTitleElement_iff]
  constructor <;> decide +kernel

/-- svelte-window.attributes, svelte-head.attributes, svelte-head.title.attributes,
    svelte-head.title.content, svelte-head.title.regular-elsewhere, svelte-element.missing-this,
    svelte-element.invalid-this-warning, svelte-boundary.invalid-attribute and
    svelte-boundary.invalid-attribute-value, on the elements of one component: which elements have
    the codes and which do not. -/
example (o : CheckOptions) :
    diag .illegal_element_attribute window.span ∈ check syn st o bad ∧
    diag .svelte_head_illegal_attribute head.span ∉ check syn st o bad ∧
    diag .title_illegal_attribute title1.span ∈ check syn st o bad ∧
    diag .title_invalid_content title1.span ∈ check syn st o bad ∧
    (diag .title_illegal_attribute title2.span ∉ check syn st o bad ∧
      diag .title_invalid_content title2.span ∉ check syn st o bad) ∧
    diag .svelte_element_missing_this missing.span ∈ check syn st o bad ∧
    diag .svelte_element_missing_this dynamic.span ∉ check syn st o bad ∧
    diag .svelte_element_invalid_this dynamic.span ∈ warnings (check syn st o bad) ∧
    diag .svelte_boundary_invalid_attribute boundary.span ∉ check syn st o bad ∧
    diag .svelte_boundary_invalid_attribute_value boundary.span ∈ check syn st o bad := by
  have p1 : Placed bad window [] := places.mpr (by simp)
  have p2 : Placed bad head [] := places.mpr (by simp)
  have p3 : Placed bad dynamic [] := places.mpr (by simp)
  have p4 : Placed bad missing [] := places.mpr (by simp)
  have p5 : Placed bad boundary [] := places.mpr (by simp)
  have p6 : Placed bad title1 inHead := places.mpr (by simp)
  have p7 : Placed bad title2 inSvg := places.mpr (by simp)
  have ht : ThisAttribute dynamic (attr "this" textV 101) := ⟨[], [], rfl, rfl, by simp⟩
  refine ⟨(window_document_attributes_at_iff syn st o bad distinct p1 (.inl rfl)).mpr
      (.inr ⟨attr "title" textV 11, by simp [window, el], fun h => not_single h.2⟩),
    fun h => (head_attributes_at_iff syn st o bad distinct p2 rfl).mp h rfl,
    (title_attributes_at_iff syn st o bad distinct p6).mpr ⟨title1_is, by simp [title1, el]⟩,
    (title_content_at_iff syn st o bad distinct p6).mpr ⟨title1_is, .comment ⟨"", ⟨51, 55⟩⟩,
      by simp [title1, el], by simp [TitleNode]⟩,
    title_elsewhere syn st o bad distinct p7 title2_is_not,
    (missing_this_at_iff syn st o bad distinct p4 rfl).mpr (.inl (by simp [missing, el])),
    fun h => ?_,
    invalid_this_forms syn st o bad distinct p3 rfl ht rfl (.inl ⟨_, _, _, rfl⟩),
    fun h => ?_,
    (boundary_value_at_iff syn st o bad distinct p5 rfl).mpr
      ⟨attr "onerror" textV 141, by simp [boundary, el], not_single⟩⟩
  · rcases (missing_this_at_iff syn st o bad distinct p3 rfl).mp h with h | ⟨a, ha, hb⟩
    · exact h (attr "this" textV 101) (by simp [dynamic, el]) rfl
    · cases ht.unique ha; cases hb
  · rcases (boundary_attribute_at_iff syn st o bad distinct p5 rfl).mp h with
      ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨a, h, hn⟩ <;> simp [boundary, el] at h
    subst h; exact hn (.inl rfl)

/-! ## Acceptance -/

theorem plain (a b : Nat) (t : String) (h : t = "h" ∨ t = "o.w") : PlainExpr syn st (js a b t) where
  names r hr := by
    cases List.mem_singleton.mp hr
    rcases h with rfl | rfl
    · constructor <;> (change _; first | decide +kernel | simp [js])
    · constructor <;> (change _; first | decide +kernel | simp [js])
  declared b hb := by cases hb
  once := rfl
  await := rfl
  classes i hi := by cases hi
  labels := rfl

def useA : Directive := ⟨.use, "a", [], some exprH, ⟨20, 21⟩, ⟨20, 29⟩⟩
def onE : Directive := ⟨.on, "e", ["once"], some exprH, ⟨30, 31⟩, ⟨30, 39⟩⟩
def bindW : Directive := ⟨.bind, "innerWidth", [], some (.expression (js 0 3 "o.w") false ⟨0, 5⟩),
  ⟨40, 41⟩, ⟨40, 49⟩⟩
def bindThis : Directive := ⟨.bind, "this", [], some exprH, ⟨40, 41⟩, ⟨40, 49⟩⟩

/-- `<svelte:window onkeydown={h} {@attach h} use:a={h} on:e|once={h} bind:innerWidth={o.w} />` and the
    same for the other host elements. -/
def host (k : SpecialKind) : Element := el (.special k) ""
  [.attribute (attr "onkeydown" exprH 1), .attach (js 0 1 "h") ⟨10, 19⟩, .directive useA,
    .directive onE, .directive bindW] [] 0 60

/-- The hypothesis of `host_bindings_accepted` holds for a component with
    `<svelte:window ... bind:innerWidth={o.w} />`, so `check-codes` reports neither of the codes for
    binding names (svelte-window.directives-allowed). -/
example (jc : JsCodes) (co : OptValue) :
    ∀ x ∈ checkAll syn st jc co [] { source := "", ts := false, scripts := [], styles := []
                                     options := [], fragment := [.element (host .window)] },
      x.code ≠ .ext .bind_invalid_name ∧ x.code ≠ .ext .bind_invalid_target := by
  refine host_bindings_accepted syn st jc co [] _ fun e a hp d hd hk => ?_
  have he : e = host .window := by
    unfold Placed at hp
    cases hp with
    | here h => simpa using h
    | inElement h h' =>
      cases (by simpa using h : _ = host .window)
      cases h' with
      | here h => cases h
      | inElement h | inIf h | inElse h | inEach h | inEachElse h | inPending h | inThen h
      | inCatch h | inKey h | inSnippet h => cases h
    | inIf h | inElse h | inEach h | inEachElse h | inPending h | inThen h | inCatch h | inKey h
    | inSnippet h => simp at h
  subst he
  simp only [host, el, List.mem_cons, reduceCtorEq, AttrItem.directive.injEq, List.not_mem_nil,
    false_or, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · cases hk
  · cases hk
  · exact .inr (.inl ⟨rfl, by decide⟩)

theorem single_h : SingleExpression exprH := ⟨_, _, rfl⟩
theorem no_text (v : AttrValue) (h : ∃ ex s sp, v = .expression ex s sp) : ¬ ContainsText v := by
  obtain ⟨ex, s, sp, rfl⟩ := h
  rintro ⟨_, _, h, _⟩; cases h

theorem erase (t : String) (a b : Nat) : eraseTs syn (js a b t) = js a b t := by
  unfold eraseTs
  have : ∀ e, syn.shape (js a b t) ≠ .tsWrapper e := by
    intro e; simp only [syn]; split <;> simp
  split
  · rename_i h; exact absurd h (this _)
  · rfl

theorem targetW : TargetOk syn st bindW := by
  refine ⟨js 0 3 "o.w", rfl, .inr (.inl ⟨js 0 1 "o", .name "w", false, ?_, ?_⟩)⟩
  · rw [erase]; rfl
  · rw [erase]
    unfold Ctx.memberRoot
    simp only [show syn.shape (js 0 3 "o.w") = .member (js 0 1 "o") (.name "w") false from rfl]
    rw [ite_eq_left (by decide)]
    unfold Ctx.memberRoot
    simp [syn, js]

theorem targetThis : TargetOk syn st bindThis :=
  ⟨js 0 1 "h", rfl, .inl ⟨rfl, "h", by rw [erase]; rfl⟩⟩

theorem no_arrow (d : Directive) : NoArrowAwait syn st d := fun _ _ _ _ _ _ h => by cases h

theorem first_a : firstSegment "a" = "a" := by decide +kernel

theorem host_plain (k : SpecialKind) : PlainTag syn st (host k) where
  children := rfl
  exprs i hi f hf := by
    simp only [host, el, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> cases List.mem_singleton.mp hf
    · exact plain _ _ _ (.inl rfl)
    · exact plain _ _ _ (.inl rfl)
    · exact plain _ _ _ (.inl rfl)
    · exact plain _ _ _ (.inl rfl)
    · exact plain _ _ _ (.inr rfl)
  names d hd n hn := by
    simp only [host, el, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      AttrItem.directive.injEq] at hd
    rcases hd with rfl | rfl | rfl
    · rcases hn with ⟨-, rfl⟩ | ⟨h, -⟩
      · rw [show useA.name = "a" from rfl, first_a]; constructor <;> decide +kernel
      · rcases h with h | h | h <;> cases h
    · rcases hn with ⟨h, -⟩ | ⟨h, -⟩
      · rcases h with h | h | h | h | h <;> cases h
      · rcases h with h | h | h <;> cases h
    · rcases hn with ⟨h, -⟩ | ⟨-, h, -⟩
      · rcases h with h | h | h | h | h <;> cases h
      · cases h
  arrows d _ _ := no_arrow d
  tag h := by cases h
  lets := by cases k <;> rfl
  attrs := rfl

/-- svelte-window.event-attributes-allowed, svelte-window.directives-allowed,
    svelte-document.directives-allowed and svelte-body.directives-allowed: the element is accepted
    in every mode. -/
example (o : CheckOptions) {k : SpecialKind} (hk : k = .window ∨ k = .document ∨ k = .body) :
    errors (check syn st o (Site.top.component "" false (host k))) = [] := by
  refine host_accepted syn st o (host_plain k) (by rcases hk with rfl | rfl | rfl <;> simp [host, el, HostElement])
    (fun i hi => ?_) (fun d hd hk => ?_)
  · simp only [host, el, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact .event ⟨⟨"keydown".toList, by decide +kernel⟩, single_h⟩
    · exact .attach
    · exact .use rfl (by decide) (fun v h => by cases h; exact single_h)
    · exact .on rfl (by decide) (fun v h => by cases h; exact no_text _ ⟨_, _, _, rfl⟩)
    · exact .bind rfl (by decide) (fun v h => by cases h; exact no_text _ ⟨_, _, _, rfl⟩)
  · simp only [host, el, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      AttrItem.directive.injEq] at hd
    rcases hd with rfl | rfl | rfl
    · cases hk
    · cases hk
    · exact targetW

/-- `<svelte:boundary onerror={h} failed="{h}">` -/
def goodBoundary : Element := el (.special .boundary) "svelte:boundary"
  [.attribute (attr "onerror" exprH 1),
    .attribute (attr "failed" (.chunks .double [.expression (js 0 1 "h") ⟨0, 3⟩]) 11)] [] 0 60

/-- svelte-boundary.attributes-ok: the boundary is accepted in every mode. -/
example (o : CheckOptions) : errors (check syn st o (Site.top.component "" false goodBoundary)) = [] := by
  refine boundary_accepted syn st o (p := .top) ?_ trivial rfl ?_
  · constructor
    · rfl
    · intro i hi f hf
      simp only [goodBoundary, el, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> cases List.mem_singleton.mp hf <;> exact plain _ _ _ (.inl rfl)
    · intro d hd; simp [goodBoundary, el] at hd
    · intro d hd; simp [goodBoundary, el] at hd
    · intro h; cases h
    · rfl
    · rfl
  · intro i hi
    simp only [goodBoundary, el, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, rfl, .inl rfl, single_h⟩
    · exact ⟨_, rfl, .inr (.inl rfl), _, _, rfl⟩

/-- svelte-element.bind-this-ok: `this="div"` and `bind:this={h}`, in both orders. -/
example (o : CheckOptions) (items : List AttrItem)
    (hi : items = [.attribute (attr "this" textV 1), .directive bindThis] ∨
      items = [.directive bindThis, .attribute (attr "this" textV 1)]) :
    errors (check syn st o (Site.top.component "" false
      (Pkg91AnnexBLegacy01.withItems dynamic items))) = [] := by
  refine bind_this_next_to_this syn st o (p := .top) rfl rfl (by simp [attr, textV]) rfl rfl targetThis
    trivial hi ?_
  constructor
  · rfl
  · intro i h f hf
    have : i = .attribute (attr "this" textV 1) ∨ i = .directive bindThis := by
      rcases hi with rfl | rfl <;> simp [Pkg91AnnexBLegacy01.withItems] at h
      · exact h
      · exact h.symm
    rcases this with rfl | rfl
    · cases hf
    · cases List.mem_singleton.mp hf; exact plain _ _ _ (.inl rfl)
  · intro d h n hn
    have : d = bindThis := by
      rcases hi with rfl | rfl <;> simpa [Pkg91AnnexBLegacy01.withItems] using h
    subst this
    rcases hn with ⟨h, -⟩ | ⟨-, h, -⟩
    · rcases h with h | h | h | h | h <;> cases h
    · cases h
  · intro d _ _; exact no_arrow d
  · intro h; cases h
  · rcases hi with rfl | rfl <;> rfl
  · rcases hi with rfl | rfl <;> rfl

end SvelteStatic.Pkg16SpecialElements02.Examples
