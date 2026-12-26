/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: which elements bear the scope, on pages of any shape
  (css.scope.own-elements, css.scope.only-own-elements, css.analysis.child-component, css.analysis.html-tag,
  css.nested-style.element).

  `Page` (Pkg17Styling06Page.lean) leaves out pages on which the analysis of combinators is not exact: two
  instances of the component side by side or inside each other, and two contents of a component among the
  children of one element. Which elements bear the scope does not depend on that. `Shows` lists the renders
  without these restrictions, and also what `svelte:head` puts into the head of the document, and elements
  with any attributes (spread attributes and directives); `rend_shows`: every render of `Rend` is one.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Unfit

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle
open SvelteStyle.Pkg17Styling05 (Distinct isGlobalish)
open SvelteStyle.Pkg17Styling08 (RuleAt effectiveU propsOf)

/-- **The renders of a template, without restrictions on the places** (sec-css-analysis-template,
    sec-styling-terms). As `Rend`, but a component, `slot` element, `svelte:boundary`, render tag,
    `{@html ...}` tag and the page show any sequence (`lay`) of elements that are not element instances
    (`fr`) and of groups (`grp`): the children that the template gives to the node, one of these children, a
    snippet that the node may render, another instance of the component, and the content of a
    `svelte:head`. The attributes of an element instance are any. The places `deco` are not used. -/
inductive Shows (t : List Node) (mk : At → Bool) (fr : Info At → Prop) : RTg → List (Tree At) → Prop where
  | el {c : List Fr} {id : Nat} {tag : String} {as : List Attr} {k : List Node} {d : List (String × String)}
      {ts : List (Tree At)} : Shows t mk fr (.list (.el id tag as k) 0 c 0 k) ts →
      Shows t mk fr (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := mk ⟨.el id tag as k, c⟩ } ts]
  | dyn {c : List Fr} {id : Nat} {as : List Attr} {k : List Node} {d : List (String × String)} {ts : List (Tree At)}
      (tag : String) : Shows t mk fr (.list (.dyn id as k) 0 c 0 k) ts →
      Shows t mk fr (.node c (.dyn id as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id as k, c⟩, bears := mk ⟨.dyn id as k, c⟩ } ts]
  | gone {c : List Fr} {n : Node} : Shows t mk fr (.node c n) []
  | around {c : List Fr} {n : Node} {w : Info At} {P ts Q : List (Tree At)} : fr w → Shows t mk fr (.lay [] .text) P →
      Shows t mk fr (.node c n) ts → Shows t mk fr (.lay [] .text) Q → Shows t mk fr (.node c n) [.mk w (P ++ (ts ++ Q))]
  | cond {c : List Fr} {id i : Nat} {fs : List (Option (List Node))} {f : List Node} {ts : List (Tree At)} :
      fs[i]? = some (some f) → Shows t mk fr (.list (.cond id fs) i c 0 f) ts → Shows t mk fr (.node c (.cond id fs)) ts
  | eachAlt {c : List Fr} {i : Nat} {b a : List Node} {ts : List (Tree At)} :
      Shows t mk fr (.list (.each i b (some a)) 1 c 0 a) ts → Shows t mk fr (.node c (.each i b (some a))) ts
  | eachIter {c : List Fr} {i : Nat} {b : List Node} {a : Option (List Node)} {ts : List (Tree At)} :
      Shows t mk fr (.iter c (.each i b a) b) ts → Shows t mk fr (.node c (.each i b a)) ts
  | wrap {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {ts : List (Tree At)} :
      Shows t mk fr (.lay c (.wrap i k ks r)) ts → Shows t mk fr (.node c (.wrap i k ks r)) ts
  | nil {o : Node} {fi : Nat} {c : List Fr} {j : Nat} : Shows t mk fr (.list o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List Fr} {j : Nat} {m : Node} {ms : List Node} {ts1 ts2 : List (Tree At)} :
      Shows t mk fr (.node (⟨o, fi, j⟩ :: c) m) ts1 → Shows t mk fr (.list o fi c (j + 1) ms) ts2 →
      Shows t mk fr (.list o fi c j (m :: ms)) (ts1 ++ ts2)
  | iterOne {c : List Fr} {i : Nat} {b : List Node} {a : Option (List Node)} {ts : List (Tree At)} :
      Shows t mk fr (.list (.each i b a) 0 c 0 b) ts → Shows t mk fr (.iter c (.each i b a) b) ts
  | iterMore {c : List Fr} {i : Nat} {b : List Node} {a : Option (List Node)} {ts ts' : List (Tree At)} :
      Shows t mk fr (.list (.each i b a) 0 c 0 b) ts → Shows t mk fr (.iter c (.each i b a) b) ts' →
      Shows t mk fr (.iter c (.each i b a) b) (ts ++ ts')
  | layNil {c : List Fr} {n : Node} : Shows t mk fr (.lay c n) []
  | layOwn {c : List Fr} {n : Node} {w : Info At} {ts ds : List (Tree At)} : fr w → Shows t mk fr (.lay c n) ts →
      Shows t mk fr (.lay c n) ds → Shows t mk fr (.lay c n) (.mk w ts :: ds)
  | layGrp {c : List Fr} {n : Node} {ts ds : List (Tree At)} : Shows t mk fr (.grp c n) ts →
      Shows t mk fr (.lay c n) ds → Shows t mk fr (.lay c n) (ts ++ ds)
  | grpKids {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {ts : List (Tree At)} :
      Shows t mk fr (.list (.wrap i k ks r) 0 c 0 ks) ts → Shows t mk fr (.grp c (.wrap i k ks r)) ts
  | grpKid {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {j : Nat} {m : Node} {ts : List (Tree At)} :
      ks[j]? = some m → Shows t mk fr (.node (⟨.wrap i k ks r, 0, j⟩ :: c) m) ts → Shows t mk fr (.grp c (.wrap i k ks r)) ts
  | grpSnip {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {s : Nat} {a : At} {ts : List (Tree At)} :
      s ∈ mayRender t (.wrap i k ks r) → a ∈ decls t s → Shows t mk fr (.list a.node 0 a.ctx 0 (a.node.frag 0)) ts →
      Shows t mk fr (.grp c (.wrap i k ks r)) ts
  | grpInst {c : List Fr} {n : Node} {ts : List (Tree At)} : Shows t mk fr (.list (.root t) 0 [] 0 t) ts → Shows t mk fr (.grp c n) ts
  | grpHead {c c' : List Fr} {n : Node} {k : List Node} {ts : List (Tree At)} : InT t ⟨.head k, c'⟩ →
      Shows t mk fr (.list (.head k) 0 c' 0 k) ts → Shows t mk fr (.grp c n) ts

/-- A document with any number of instances of the component at any places, also side by side and inside each
    other, and with the content of `svelte:head` (sec-styling-terms). -/
def AnyPage (t : List Node) (mk : At → Bool) (fr : Info At → Prop) (D : Tree At) : Prop := Shows t mk fr (.lay [] (.root t)) [D]

variable {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop}

/-! ## The renders of `Rend` -/

/-- The place without the distinction of `deco` (sec-css-analysis-template). -/
def RTg.wide : RTg → RTg
  | .deco c n => .lay c n
  | g => g

/-- The iterations of a place are those of an each block (sec-css-analysis-template). -/
def RTg.EachOK : RTg → Prop
  | .iter _ n b => ∃ i a, n = .each i b a
  | _ => True

theorem lay_append {c : List Fr} {n : Node} {g : RTg} {P Q : List (Tree At)} (h : Shows t mk fr g P) (hg : g = .lay c n)
    (hQ : Shows t mk fr (.lay c n) Q) : Shows t mk fr (.lay c n) (P ++ Q) := by
  induction h with
  | layNil => exact hQ
  | layOwn hw h1 _ _ ih2 => cases hg; exact .layOwn hw h1 (ih2 rfl)
  | layGrp h1 _ _ ih2 => cases hg; rw [List.append_assoc]; exact .layGrp h1 (ih2 rfl)
  | _ => cases hg

/-- **Every possible render of `Rend` is one of `Shows`** (sec-css-analysis-template). -/
theorem rend_shows {g : RTg} {F : List (Tree At)} (h : Rend t O mk fr g F) : g.EachOK → Shows t mk fr g.wide F := by
  induction h with
  | el _ _ _ ih => exact fun _ => .el (ih trivial)
  | slotNone _ => exact fun _ => .gone
  | @slotIn c id tag as k d ts P Q w _ _ hw _ _ _ ih ihP ihQ =>
    intro _
    have := Shows.around (c := c) (n := .el id tag as k) hw (ihP trivial) (.el (d := d) (ih trivial)) (ihQ trivial)
    exact this
  | dynNone => exact fun _ => .gone
  | dyn tag _ _ ih => exact fun _ => .dyn tag (ih trivial)
  | condNone _ => exact fun _ => .gone
  | cond h _ ih => exact fun _ => .cond h (ih trivial)
  | eachNone => exact fun _ => .gone
  | eachAlt _ ih => exact fun _ => .eachAlt (ih trivial)
  | eachIter _ ih => exact fun _ => .eachIter (ih ⟨_, _, rfl⟩)
  | wrap _ ih => exact fun _ => .wrap (ih trivial)
  | snippet => exact fun _ => .gone
  | head => exact fun _ => .gone
  | text => exact fun _ => .gone
  | nil => exact fun _ => .nil
  | cons _ _ ih1 ih2 => exact fun _ => .cons (ih1 trivial) (ih2 trivial)
  | iterOne _ ih => rintro ⟨i, a, rfl⟩; exact .iterOne (ih trivial)
  | iterMore _ _ ih1 ih2 => rintro ⟨i, a, rfl⟩; exact .iterMore (ih1 trivial) (ih2 ⟨_, _, rfl⟩)
  | layDeco _ ih => exact fun _ => ih trivial
  | layGrp _ _ _ ih1 ih2 ih3 => exact fun _ => lay_append (ih1 trivial) rfl (.layGrp (ih2 trivial) (ih3 trivial))
  | decoNil => exact fun _ => .layNil
  | decoCons hw _ _ ih1 ih2 => exact fun _ => .layOwn hw (ih1 trivial) (ih2 trivial)
  | grpKids _ ih => exact fun _ => .grpKids (ih trivial)
  | grpSnip h1 h2 _ ih => exact fun _ => .grpSnip h1 h2 (ih trivial)
  | grpRoot _ ih => exact fun _ => .grpInst (ih trivial)

/-- Every page of `Page` is one of `AnyPage` (sec-styling-terms). -/
theorem page_any {D : Tree At} (h : Page t O mk fr D) : AnyPage t mk fr D := rend_shows h trivial

/-! ## The elements of such a page -/

/-- What is known about an element of a page (sec-styling-terms): it is an instance of an analyzed element and bears
    the scope exactly if `mk` says so for the element, or it is not an element instance. -/
def Known (t : List Node) (mk : At → Bool) (fr : Info At → Prop) (i : Info At) : Prop :=
  (∃ e ∈ elements t, i.src = some e ∧ i.bears = mk e) ∨ fr i

/-- Every element of the tree is `Known` (sec-styling-terms). -/
inductive AllKnown (t : List Node) (mk : At → Bool) (fr : Info At → Prop) : Tree At → Prop where
  | mk {i : Info At} {ks : List (Tree At)} : Known t mk fr i → (∀ k ∈ ks, AllKnown t mk fr k) → AllKnown t mk fr (.mk i ks)

/-- The place is one of the template (sec-css-analysis-template). -/
def RTg.In (t : List Node) : RTg → Prop
  | .node c n => InT t ⟨n, c⟩
  | .list o fi c j ms => ∀ i m, ms[i]? = some m → InT t ⟨m, ⟨o, fi, j + i⟩ :: c⟩
  | .iter c n _ => InT t ⟨n, c⟩
  | .lay c n | .deco c n | .grp c n => Wr n → InT t ⟨n, c⟩

theorem frag_in {o : Node} {fi : Nat} {c : List Fr} {ns : List Node} (h : InT t ⟨o, c⟩) (hf : o.frags[fi]? = some (some ns)) :
    (RTg.list o fi c 0 ns).In t := fun i m hm => by rw [Nat.zero_add]; exact .kid h hf hm

theorem shows_known {g : RTg} {F : List (Tree At)} (h : Shows t mk fr g F) : g.In t → ∀ x ∈ F, AllKnown t mk fr x := by
  have app : ∀ {A B : List (Tree At)}, (∀ x ∈ A, AllKnown t mk fr x) → (∀ x ∈ B, AllKnown t mk fr x) → ∀ x ∈ A ++ B, AllKnown t mk fr x :=
    fun h1 h2 x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x)
  have text : (RTg.lay [] .text).In t := fun h => by obtain ⟨_, _, _, _, h⟩ := h; simp at h
  induction h with
  | el _ ih | dyn _ _ ih =>
    intro hw x hx
    rw [List.mem_singleton] at hx; subst hx
    exact .mk (.inl ⟨_, (elements_iff t _).mpr ⟨hw, rfl⟩, rfl, rfl⟩) (ih (frag_in hw rfl))
  | gone => intro _ x hx; simp at hx
  | around hw _ _ _ ih1 ih2 ih3 =>
    intro hi x hx
    rw [List.mem_singleton] at hx; subst hx
    exact .mk (.inr hw) (app (ih1 text) (app (ih2 hi) (ih3 text)))
  | cond hf _ ih => exact fun hw => ih (frag_in hw hf)
  | eachAlt _ ih => exact fun hw => ih (frag_in hw rfl)
  | eachIter _ ih => exact fun hw => ih hw
  | wrap _ ih => exact fun hw => ih fun _ => hw
  | nil => intro _ x hx; simp at hx
  | cons _ _ ih1 ih2 =>
    intro hw
    refine app (ih1 (hw 0 _ rfl)) (ih2 fun i m hm => ?_)
    have := hw (i + 1) m (by simpa using hm)
    rwa [show ∀ j, j + (i + 1) = j + 1 + i by omega] at this
  | iterOne _ ih => exact fun hw => ih (frag_in hw rfl)
  | iterMore _ _ ih1 ih2 => exact fun hw => app (ih1 (frag_in hw rfl)) (ih2 hw)
  | layNil => intro _ x hx; simp at hx
  | layOwn hw _ _ ih1 ih2 =>
    intro hi x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .mk (.inr hw) (ih1 hi)
    · exact ih2 hi x hx
  | layGrp _ _ ih1 ih2 => exact fun hi => app (ih1 hi) (ih2 hi)
  | grpKids _ ih => exact fun hi => ih (frag_in (hi ⟨_, _, _, _, rfl⟩) rfl)
  | grpKid hj _ ih => exact fun hi => ih (.kid (hi ⟨_, _, _, _, rfl⟩) rfl hj)
  | grpSnip _ ha _ ih =>
    intro _
    obtain ⟨h1, nm, k, h2⟩ := (mem_decls t _ _).mp ha
    refine ih (frag_in h1 ?_)
    rw [h2]; rfl
  | grpInst _ ih => exact fun _ => ih (frag_in .self rfl)
  | grpHead hk _ ih => exact fun _ => ih (frag_in hk rfl)

mutual

theorem known_tree : ∀ (T : Tree At) (ctx : List (Frame At)), AllKnown t mk fr T → ∀ q ∈ treePos ctx T, Known t mk fr q.info
  | .mk i kids, ctx, h, q, hq => by
    cases h with
    | mk h1 h2 =>
      rw [treePos, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h1
      · exact known_kids kids i ctx [] h2 q hq

theorem known_kids : ∀ (ks : List (Tree At)) (i : Info At) (ctx : List (Frame At)) (before : List (Tree At)),
    (∀ k ∈ ks, AllKnown t mk fr k) → ∀ q ∈ kidsPos i ctx before ks, Known t mk fr q.info
  | [], _, _, _, _, q, hq => by simp [kidsPos] at hq
  | k :: ks, i, ctx, before, h, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · exact known_tree k _ (h k List.mem_cons_self) q hq
    · exact known_kids ks i ctx _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) q hq

end

/-- **css.scope.own-elements, css.scope.only-own-elements, css.analysis.child-component, css.analysis.html-tag**: on
    any page (`AnyPage`), every element is an instance of an analyzed element, or not an element instance. If the
    others do not bear the scope (css.scope.per-component), an element bears the scope exactly if it is an
    instance of a marked element: in every instance of the component, wherever blocks, snippets and other
    components put it, and never an element of another component or of an `{@html ...}` tag. -/
theorem any_page_bears {sheet : List Item} (hfr : ∀ i, fr i → i.src = none ∧ i.bears = false) {D : Tree At}
    (h : AnyPage t (marked sheet t) fr D) {p : Pos At} (hp : p ∈ treePos [] D) :
    (p.info.bears = true ↔ ∃ e ∈ elements t, p.info.src = some e ∧ marked sheet t e = true) ∧
    (∀ e, p.info.src = some e → e ∈ elements t ∧ p.info.bears = marked sheet t e) := by
  have hk : AllKnown t (marked sheet t) fr D :=
    shows_known h (fun h => by obtain ⟨_, _, _, _, h⟩ := h; simp at h) D List.mem_cons_self
  rcases known_tree D [] hk p hp with ⟨e, he, hs, hb⟩ | hw
  · refine ⟨⟨fun h => ⟨e, he, hs, by rw [← hb]; exact h⟩, fun ⟨e', _, hs', hm⟩ => ?_⟩, fun e' hs' => ?_⟩
    · rw [hs] at hs'; cases hs'; rw [hb]; exact hm
    · rw [hs] at hs'; cases hs'; exact ⟨he, hb⟩
  · obtain ⟨h1, h2⟩ := hfr _ hw
    refine ⟨⟨fun h => by rw [h2] at h; simp at h, fun ⟨e', _, hs', _⟩ => ?_⟩, fun e' hs' => ?_⟩ <;> rw [h1] at hs' <;> simp at hs'

/-- **css.scope.only-own-elements** on any page, for any selector with the scope requirement in its subject
    compound selector: it matches only instances of marked elements of the component. -/
theorem any_page_only_own {sheet : List Item} (hfr : ∀ i, fr i → i.src = none ∧ i.bears = false) {D : Tree At}
    (h : AnyPage t (marked sheet t) fr D) (o : Opq At) {p : Pos At} (hp : p ∈ treePos [] D) {k : Cx} (hk : needsR k.rels = true)
    (hm : matchCx o k p = true) : ∃ e ∈ elements t, p.info.src = some e ∧ marked sheet t e = true := by
  obtain ⟨r, h1, h2⟩ := needsR_last o p k.rels hk
  exact (any_page_bears hfr h hp).1.mp (h2 (mRels_last h1 hm).1)

/-- **css.scope.own-elements** on any page, for a rule with one compound selector: it applies to every element
    instance, outside `svelte:head`, that the compound selector matches, in every instance of the component,
    also if instances are side by side or inside each other. (For combinators see `own_elements`: the analysis does
    not look from one instance of the component into another.) `hA`: the attributes of the instance are those of
    its element. -/
theorem any_page_own {sheet : List Item} {sel : List Cx} {bl : List Item} {i : Nat} {r : Rel} (hT : Top sheet sel bl ⟨i, [r]⟩) (ha : NoArgs sel)
    (hS : AttrsHypG possibleValuesFix O (elements t)) (hfr : ∀ i, fr i → i.src = none ∧ i.bears = false) {D : Tree At}
    (h : AnyPage t (marked sheet t) fr D) (o : Opq At) {p : Pos At} (hp : p ∈ treePos [] D) {e : At} (he : p.info.src = some e)
    (hA : LocS O (elements t) p.info) (hh : inHead e.ctx = false) (hm : mCmp o p r.sels = true) :
    i ∈ (prune sheet t).used ∧ p.info.bears = true ∧
      ∃ q ∈ effectiveU sheet (prune sheet t), q.props = propsOf bl ∧ q.sel.any (fun k => matchCx o k p) = true := by
  obtain ⟨hmem, hb⟩ := (any_page_bears hfr h hp).2 e he
  have hin := (elements_iff t e).mp hmem
  have hsub : e ∈ subjects t := (subjects_iff t e).mpr ⟨hin.1, hin.2, hh⟩
  have hrel := hT.plain.rel (r := r) (by simp)
  have hf : r.sels.all (fits possibleValuesFix e) = true := by
    have h1 := mightApply_sound (searchOf t) hS o (envOf sheet false) [sel] e p he hA 0 r (plain_okD hrel.1 hrel.2) hm (r.sels.length + 2)
    rwa [mightApply, simples_fits _ _ _ _ _ _ _ _ hrel.2 (by omega)] at h1
  obtain ⟨hu, hel⟩ := fit_marked hT hsub hf
  have hbe : p.info.bears = true := by rw [hb]; exact List.contains_iff_mem.mpr hel
  refine ⟨hu, hbe, ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := eff_rule hT hu
  refine ⟨q, h1, h2, List.any_eq_true.mpr ⟨_, h3, ?_⟩⟩
  rw [eff_matches hT ha]
  unfold matchesWith
  have hc : r.comb = none := by have := (hT.plain.2 0 r rfl).2.2; simpa using this
  simp only [List.length_singleton]
  rw [mRels_succ]
  simp only [List.getElem?_cons_zero, hm, Bool.true_and, ↓reduceIte, Bool.and_true]
  unfold scopeReqFix
  rw [hbe, Bool.or_true]

/-! ## css.analysis.child-component, css.analysis.html-tag, css.analysis.svelte-head -/

theorem Unfit.mono {env : Env} {E E' : At → Prop} {rc : RCtx} {c : Cx} (h : Unfit env E rc c) (hs : ∀ e, E' e → E e) : Unfit env E' rc c := by
  obtain ⟨⟨r, hr, a, b, s, h1, h2, h3⟩, hl⟩ := h
  exact ⟨⟨r, hr, a, b, s, h1, h2, fun e he => h3 e (hs e he)⟩, hl⟩

/-- **css.analysis.child-component, css.analysis.html-tag**: a selector of any shape, in any rule, one of whose
    compound selectors fits no element of the template is unused and reported (`unfit_unused`). -/
theorem absent_unused {sheet : List Item} (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {bl : List Item} {c : Cx}
    (h : RuleAt [] sheet rc sel bl) (hc : c ∈ sel) (hu : Unfit (envOf sheet false) (fun e => e ∈ elements t) (sel :: rc) c)
    (hg : isNestedInGlobalParent c (sel :: rc) = false) : c.id ∉ (prune sheet t).used ∧ c.id ∈ warnings sheet t :=
  unfit_unused hd h hc (hu.mono fun _ he => (elements_iff t _).mpr ⟨he.1, he.2.1⟩) hg

/-- **css.analysis.svelte-head**, for a selector of any shape, in any rule: if the content of `svelte:head` stands
    apart, a selector one of whose compound selectors fits only elements inside `svelte:head` is unused and
    reported. -/
theorem head_unused {sheet : List Item} (ha : HeadApart t) (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {bl : List Item} {c : Cx}
    (h : RuleAt [] sheet rc sel bl) (hc : c ∈ sel) (hu : Unfit (envOf sheet false) (fun e => e ∈ subjects t) (sel :: rc) c)
    (hg : isNestedInGlobalParent c (sel :: rc) = false) : c.id ∉ (prune sheet t).used ∧ c.id ∈ warnings sheet t :=
  unfit_unused hd h hc (hu.mono fun _ he => (subjects_iff t _).mpr ⟨he.1, he.2.1, he.2.2 ha⟩) hg

/-- **css.analysis.svelte-head** on any page, the head of the document included: if the content of `svelte:head`
    stands apart, no selector with the scope requirement in its subject compound selector matches an instance of
    an element inside `svelte:head`. -/
theorem head_never {sheet : List Item} (ha : HeadApart t) (hde : DistinctEls t) (hfr : ∀ i, fr i → i.src = none ∧ i.bears = false) {D : Tree At}
    (h : AnyPage t (marked sheet t) fr D) (o : Opq At) {p : Pos At} (hp : p ∈ treePos [] D) {e : At} (he : p.info.src = some e)
    (hh : inHead e.ctx = true) {k : Cx} (hk : needsR k.rels = true) : matchCx o k p = false := by
  refine Bool.eq_false_iff.mpr fun hm => ?_
  obtain ⟨e', h1, h2, h3⟩ := any_page_only_own hfr h o hp hk hm
  rw [he] at h2; cases h2
  rw [head_unmarked ha hde h1 hh] at h3; simp at h3

/-! ## css.nested-style.element, css.analysis.snippet -/

/-- **css.nested-style.element, css.analysis.snippet**, for a selector of any shape, in any rule: if ApplySelector
    succeeds at an element of the template outside `svelte:head`, such as a nested `style` element or an element
    of a snippet, the selector is used and each instance of the element on any page bears the scope. -/
theorem applied_bears {sheet : List Item} {rc : RCtx} {sel : List Cx} {bl : List Item} {c : Cx} (h : RuleAt [] sheet rc sel bl) (hc : c ∈ sel)
    {e : At} (he : e ∈ subjects t)
    (hx : (applySelector (searchOf t) (envOf sheet false) (fuelOf sheet) (matchingSelectors (envOf sheet false) (sel :: rc) c) (sel :: rc) e .bwd 0
      (matchingSelectors (envOf sheet false) (sel :: rc) c).length).1 = true) :
    c.id ∈ (prune sheet t).used ∧ marked sheet t e = true ∧
    ∀ (fr : Info At → Prop), (∀ i, fr i → i.src = none ∧ i.bears = false) → ∀ D, AnyPage t (marked sheet t) fr D → ∀ p ∈ treePos [] D,
      p.info.src = some e → p.info.bears = true := by
  obtain ⟨h1, h2⟩ := applied_marked h hc he hx
  have hm : marked sheet t e = true := List.contains_iff_mem.mpr h2
  exact ⟨h1, hm, fun fr hfr D hD p hp hs => by rw [((any_page_bears hfr hD hp).2 e hs).2]; exact hm⟩

end SvelteStyle.Pkg17Styling06
