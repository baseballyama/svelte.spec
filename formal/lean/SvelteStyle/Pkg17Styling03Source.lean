/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: the early errors of the style sheets of a
  component read from its source text (sec-style-early-errors-list).

  `sheetDiags` tells the nesting selectors of a rule apart by their spans. The first part proves that
  the style sheet of every accepted source text satisfies `distinctNesting`, the hypothesis of
  `reports_nesting`: the nodes of a parse tree follow each other and lie inside their parent (`Fit`),
  and a nesting selector is not empty. The second part states the errors for the whole component:
  `checkAll`, the diagnostics that `check-codes` gives, has the error of a style sheet for every script,
  template and compile options.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling03Static
import SvelteStatic.CodesRules

namespace SvelteStyle.Pkg17Styling03

open SvelteStyle SvelteCore SvelteStatic SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteStyle.Pkg17Styling01 (ofSheet)
open SvelteSyntax.Full (OkC child_okC needC simpleAlts simpleOf simpleAltOf compoundOf complexOf selectorListOf
  itemOf blockOf blockItemOf sheetOf picks_val constructFull ComplexItem assemble typeOf attributeOf)

/-! ## The ranges of the nodes of a parse tree -/

/-- `Fit a b ts`: the nodes `ts` lie in the range from `a` to `b`, one after the other, the children of
    each lie in the range of their node in the same way, and a node of `CssNestingSelector` is not
    empty (sec-grammar-notation-goal). -/
inductive Fit : Nat → Nat → Forest → Prop
  | nil {a b} : a ≤ b → Fit a b []
  | node {a b n i j cs ts} : a ≤ i → i ≤ j → (n = NT.CssNestingSelector → i < j) → Fit i j cs → Fit j b ts →
      Fit a b (.node n i j cs :: ts)
  | ext {a b x i j ts} : a ≤ i → i ≤ j → Fit j b ts → Fit a b (.ext x i j :: ts)

/-- `Fit` for one node (sec-grammar-notation-goal). -/
def FitN (t : PNode) : Prop :=
  t.start ≤ t.stop ∧ (t.label = .nt NT.CssNestingSelector → t.start < t.stop) ∧ Fit t.start t.stop t.children

theorem Fit.le {a b : Nat} {ts : Forest} (h : Fit a b ts) : a ≤ b := by
  induction h with
  | nil h => exact h
  | node h1 h2 _ _ _ _ ih => omega
  | ext h1 h2 _ ih => omega

theorem Fit.append {a m b : Nat} {t₁ t₂ : Forest} (h : Fit a m t₁) (h' : Fit m b t₂) : Fit a b (t₁ ++ t₂) := by
  induction h with
  | nil h =>
    cases h' with
    | nil h1 => exact .nil (by omega)
    | node h1 h2 h3 h4 h5 => exact .node (by omega) h2 h3 h4 h5
    | ext h1 h2 h3 => exact .ext (by omega) h2 h3
  | node h1 h2 h3 h4 _ _ ih => exact .node h1 h2 h3 h4 (ih h')
  | ext h1 h2 _ ih => exact .ext h1 h2 (ih h')

theorem Fit.items {a b : Nat} {ts : Forest} (h : Fit a b ts) :
    (∀ c ∈ ts, a ≤ c.start ∧ c.stop ≤ b ∧ FitN c) ∧ ts.Pairwise (fun c d => c.stop ≤ d.start) := by
  induction h with
  | nil => simp
  | @node a b n i j cs ts h1 h2 h3 h4 h5 _ ih =>
    have hb := h5.le
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun d hd => (ih.1 d hd).1, ih.2⟩⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h1, hb, h2, fun e => h3 (by simpa [PNode.label] using e), h4⟩
    · obtain ⟨p, q, r⟩ := ih.1 c hc
      exact ⟨by omega, q, r⟩
  | @ext a b x i j ts h1 h2 h5 ih =>
    have hb := h5.le
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun d hd => (ih.1 d hd).1, ih.2⟩⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h1, hb, h2, fun e => by simp [PNode.label] at e, .nil h2⟩
    · obtain ⟨p, q, r⟩ := ih.1 c hc
      exact ⟨by omega, q, r⟩

theorem litStep_le {S : Array Nat} {cps : List Nat} {ci : Bool} {i j : Nat} (h : litStep S cps ci i = some j) :
    j = i + cps.length := by
  unfold litStep at h
  split at h <;> cases h
  rfl

/-- **The nodes of a match follow each other and lie in its range** (sec-match), when the answers of the
    external nonterminals do (sec-external-nonterminals-conventions). -/
theorem match_fit {S : Array Nat} {X : Ext} {ν : External → Bool} (hX : ExtSound ν S X) {e i Γ r}
    (h : MatchT grammar S X e i Γ r) : ∀ j Γ' ts, r = some (j, Γ', ts) → Fit i j ts := by
  induction h with
  | lit =>
    intro j Γ' ts hr
    obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp hr; cases h
    have := litStep_le h1; exact .nil (by omega)
  | @cls neg rs i Γ =>
    intro j Γ' ts hr
    obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp hr; cases h
    unfold clsStep at h1
    split at h1
    · split at h1 <;> cases h1; exact .nil (by omega)
    · cases h1
  | any =>
    intro j Γ' ts hr
    obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp hr; cases h
    unfold anyStep at h1
    split at h1 <;> cases h1; exact .nil (by omega)
  | backref =>
    intro j Γ' ts hr
    obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp hr; cases h
    unfold backrefStep at h1
    split at h1
    · cases h1
    · have := litStep_le h1; exact .nil (by omega)
  | ext =>
    intro j Γ' ts hr
    obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp hr; cases h
    exact .ext (Nat.le_refl _) (hX _ _ _ h1).1 (.nil (Nat.le_refl _))
  | seqFail => intro j Γ' ts hr; cases hr
  | optNone | starDone => intro j Γ' ts hr; cases hr; exact .nil (Nat.le_refl _)
  | and =>
    intro j Γ' ts hr
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hr; cases h; exact .nil (Nat.le_refl _)
  | not =>
    intro j Γ' ts hr
    split at hr
    · cases hr
    · cases hr; exact .nil (Nat.le_refl _)
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := Option.map_eq_some_iff.mp hr
    cases h
    have hf := ih _ _ _ rfl
    unfold Grammar.node
    split
    · exact hf
    · refine .node (Nat.le_refl _) hf.le ?_ hf (.nil (Nat.le_refl _))
      intro hn
      subst hn
      have h160 : grammar.rules[NT.CssNestingSelector]? = some rule160 := by decide +kernel
      rw [h160] at hb; cases hb
      unfold rule160 at hm
      generalize hr : some (p1, p2, p3) = r at hm
      cases hm
      obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp hr.symm; cases h
      have := litStep_le h1
      simp at this; omega
  | capture _ ih =>
    intro j Γ' ts hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := Option.map_eq_some_iff.mp hr
    cases h; exact ih _ _ _ rfl
  | seqOk _ _ ih₁ ih₂ | starStep _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := Option.map_eq_some_iff.mp hr
    cases h
    exact (ih₁ _ _ _ rfl).append (ih₂ _ _ _ rfl)
  | choiceOk _ ih | choiceNext _ _ _ ih | optOk _ ih | plus _ ih => exact ih

/-! ## Spans in a range -/

/-- The spans `l` are different, not empty, and lie in the range from `a` to `b`. -/
def Within (a b : Nat) (l : List Span) : Prop :=
  l.Nodup ∧ ∀ s ∈ l, a ≤ s.start ∧ s.start < s.stop ∧ s.stop ≤ b

theorem Within.nil (a b : Nat) : Within a b [] := ⟨List.nodup_nil, by simp⟩

theorem Within.mono {a b a' b' : Nat} {l : List Span} (h : Within a b l) (h1 : a' ≤ a) (h2 : b ≤ b') :
    Within a' b' l :=
  ⟨h.1, fun s hs => by have := h.2 s hs; omega⟩

theorem Within.perm {a b : Nat} {l l' : List Span} (h : Within a b l) (hp : l'.Perm l) : Within a b l' :=
  ⟨hp.nodup_iff.mpr h.1, fun s hs => h.2 s (hp.mem_iff.mp hs)⟩

/-- The spans of consecutive nodes are different when those of each node are. -/
theorem Within.flatMap {α : Type} (key : α → PNode) (F : α → List Span) (a b : Nat) (l : List α)
    (hp : l.Pairwise (fun x y => (key x).stop ≤ (key y).start))
    (hl : ∀ x ∈ l, a ≤ (key x).start ∧ (key x).stop ≤ b ∧ Within (key x).start (key x).stop (F x)) :
    Within a b (l.flatMap F) := by
  induction l with
  | nil => exact .nil a b
  | cons x l ih =>
    obtain ⟨hx, hp⟩ := List.pairwise_cons.mp hp
    have ih := ih hp fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2, h3⟩ := hl x List.mem_cons_self
    rw [List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨h3.1, ih.1, ?_⟩, ?_⟩
    · rintro s hs t ht rfl
      obtain ⟨y, hy, ht⟩ := List.mem_flatMap.mp ht
      have q1 := h3.2 s hs
      have q2 := (hl y (List.mem_cons_of_mem _ hy)).2.2.2 s ht
      have q3 := hx y hy
      omega
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · have := h3.2 s hs; omega
      · exact ih.2 s hs

/-- `Within.flatMap` for the children that a construction picks (sec-grammar-notation-abstract-syntax). -/
theorem Within.ofPicks {a b : Nat} {cs : Forest} (hf : Fit a b cs) (ls : List Label)
    (F : {x // x ∈ picks ls cs} → List Span)
    (h : ∀ x : {x // x ∈ picks ls cs}, FitN x.1.1 → Within x.1.1.start x.1.1.stop (F x)) :
    Within a b ((picks ls cs).attach.flatMap F) := by
  obtain ⟨h1, h2⟩ := hf.items
  refine Within.flatMap (fun x => x.1.1) F a b _ ?_ ?_
  · have q : ((picks ls cs).map (·.1)).Pairwise (fun c d => c.stop ≤ d.start) := by
      rw [picks_val]; exact h2.sublist List.filter_sublist
    rw [← List.attach_map_subtype_val (picks ls cs), List.map_map, List.pairwise_map] at q
    exact q
  · intro x _
    obtain ⟨p, q, r⟩ := h1 x.1.1 x.1.2.1
    exact ⟨p, q, h x r⟩

/-! ## The nesting selectors in the order of the source text -/

/-- The nesting selectors of a compound selector, with those in arguments (css.nesting.placement). -/
def simplesNest (ss : List CssSimpleSelector) : List Span := ownNest ss ++ nestOf (Css.complexesOfSimples ss)

/-- The nesting selectors of relative selectors, with those in arguments (css.nesting.placement). -/
def relsNest (rs : List CssRelativeSelector) : List Span :=
  rs.flatMap (fun r => ownNest r.selectors) ++ nestOf (Css.complexesOfRelatives rs)

theorem perm_swap {a b c d : List Span} : (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right d List.perm_append_comm

theorem simplesNest_cons (s : CssSimpleSelector) (ss : List CssSimpleSelector) :
    (simplesNest (s :: ss)).Perm (simplesNest [s] ++ simplesNest ss) := by
  have h1 : ownNest (s :: ss) = ownNest [s] ++ ownNest ss := by
    show List.filterMap _ ([s] ++ ss) = _
    rw [List.filterMap_append]; rfl
  have h2 : Css.complexesOfSimples (s :: ss) = Css.complexesOfSimples [s] ++ Css.complexesOfSimples ss := by
    cases s with
    | pseudoClass n a sp => cases a <;> simp [Css.complexesOfSimples]
    | _ => simp [Css.complexesOfSimples]
  unfold simplesNest
  rw [h1, h2, nestOf_append]
  exact perm_swap

theorem simplesNest_perm (ss : List CssSimpleSelector) :
    (simplesNest ss).Perm (ss.flatMap fun s => simplesNest [s]) := by
  induction ss with
  | nil => exact .refl _
  | cons s ss ih => exact (simplesNest_cons s ss).trans (ih.append_left _)

theorem relsNest_perm (rs : List CssRelativeSelector) :
    (relsNest rs).Perm (rs.flatMap fun r => simplesNest r.selectors) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    obtain ⟨c, ss, sp⟩ := r
    simp only [relsNest, List.flatMap_cons, Css.complexesOfRelatives, nestOf_append]
    exact perm_swap.trans (ih.append_left _)

theorem complexesNest (ia : Bool) (cs : List CssComplexSelector) :
    nestOf (Css.complexesOfList ia cs) = cs.flatMap fun c => relsNest c.relatives := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨rs, sp⟩ := c
    simp only [Css.complexesOfList, nestOf_append, ih, List.flatMap_cons]
    rfl

theorem complexesOf_eq (ia : Bool) (l : CssSelectorList) :
    Css.complexesOf ia l = Css.complexesOfList ia l.selectors := by
  obtain ⟨cs, sp⟩ := l; rfl

theorem nestingSpans_eq (l : CssSelectorList) :
    Css.nestingSpans l = l.selectors.flatMap fun c => relsNest c.relatives := by
  obtain ⟨cs, sp⟩ := l
  exact complexesNest false cs

/-- The nesting selectors of an item of a complex selector. -/
def itemNest : ComplexItem → List Span
  | .comb _ => []
  | .compound ss _ => simplesNest ss

theorem assemble_nest (p : Option CssCombinator) (items : List ComplexItem) :
    ((assemble p items).flatMap fun r => simplesNest r.selectors) = items.flatMap itemNest := by
  induction items generalizing p with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [assemble, itemNest, ih]

/-! ## The style sheets of a source text -/

section
variable (C : Build.Ctx)

theorem typeOf_nest (t : PNode) (h : OkC t) : simplesNest [typeOf C t h] = [] := by
  have : ∃ n ns sp, typeOf C t h = .type n ns sp := by
    unfold typeOf
    split
    · dsimp only
      split
      · split <;> exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  obtain ⟨_, _, _, h⟩ := this
  rw [h]; rfl

theorem attributeOf_nest (t : PNode) (h : OkC t) : simplesNest [attributeOf C t h] = [] := by
  have : ∃ n m v f sp, attributeOf C t h = .attribute n m v f sp := by
    unfold attributeOf
    split
    · split <;> exact ⟨_, _, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, _, h⟩ := this
  rw [h]; rfl

/-- The nesting selectors that the construction of a selector list gives have different spans, in the
    range of the node (sec-style-sheet-abstract-syntax). -/
theorem selector_within : ∀ (n : Nat) (t : PNode) (h : OkC t), sizeOf t < n → FitN t →
    Within t.start t.stop ((selectorListOf C t h).selectors.flatMap fun c => relsNest c.relatives) ∧
    Within t.start t.stop (relsNest (complexOf C t h).relatives) ∧
    Within t.start t.stop (simplesNest (compoundOf C t h)) ∧
    (t.label = .nt NT.CssSimpleSelector → Within t.start t.stop (simplesNest [simpleOf C t h])) ∧
    (simpleAlts.contains t.label = true → Within t.start t.stop (simplesNest [simpleAltOf C t h])) := by
  intro n
  induction n with
  | zero => intro t _ h; omega
  | succ n ih =>
    intro t h hs hf
    match t, h, hs, hf with
    | .ext x i j, h, _, _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [selectorListOf]; exact .nil _ _
      · rw [complexOf]; exact .nil _ _
      · rw [compoundOf]; exact .nil _ _
      · intro hl; simp [PNode.label] at hl
      · intro hl; simp [PNode.label, simpleAlts] at hl
    | .node m i j cs, h, hs, ⟨h1, h2, h3⟩ =>
      have hc : ∀ c ∈ cs, sizeOf c < n := fun c hc => by
        have := size_child (n := m) (i := i) (j := j) hc; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [selectorListOf]
        simp only [List.flatMap_map]
        exact Within.ofPicks h3 _ _ fun x hx => (ih x.1.1 _ (hc _ x.1.2.1) hx).2.1
      · rw [complexOf]
        refine Within.perm ?_ (relsNest_perm _)
        simp only [assemble_nest, List.flatMap_map]
        refine Within.ofPicks h3 _ _ fun x hx => ?_
        split
        · exact .nil _ _
        · split
          · exact .nil _ _
          · exact (ih x.1.1 _ (hc _ x.1.2.1) hx).2.2.1
      · rw [compoundOf]
        refine Within.perm ?_ (simplesNest_perm _)
        simp only [List.flatMap_map]
        refine Within.ofPicks h3 _ _ fun x hx => ?_
        split
        · exact .nil _ _
        · rename_i hne
          refine (ih x.1.1 _ (hc _ x.1.2.1) hx).2.2.2.1 ?_
          have := x.1.2.2
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at this
          simp only [beq_iff_eq] at hne
          exact this.resolve_right hne
      · intro hl
        have hm : m = NT.CssSimpleSelector := by simpa [PNode.label] using hl
        rw [simpleOf]
        simp only [hm, dite_true]
        have hx := (needC (hm ▸ h : OkC (.node NT.CssSimpleSelector i j cs)) simpleAlts (by decide)).2
        obtain ⟨a, b, c⟩ := h3.items.1 _ hx.1
        exact ((ih _ (child_okC h hx.1) (hc _ hx.1) c).2.2.2.2 hx.2).mono a b
      · intro hl
        rw [simpleAltOf]
        split
        · rename_i hk
          refine ⟨by simp [simplesNest, ownNest, Css.complexesOfSimples, nestOf], ?_⟩
          have := h2 (by simp [PNode.label, hk])
          simp only [PNode.start, PNode.stop] at this ⊢
          simp [simplesNest, ownNest, Css.complexesOfSimples, nestOf, this]
        · split
          · rw [typeOf_nest]; exact .nil _ _
          · split
            · rw [attributeOf_nest]; exact .nil _ _
            · split
              · exact .nil _ _
              · split
                · split
                  · exact .nil _ _
                  · split
                    · exact .nil _ _
                    · dsimp only
                      split
                      · exact .nil _ _
                      · split
                        · rename_i p hpm _ _
                          obtain ⟨a, b, c⟩ := h3.items.1 _ hpm
                          have := ((ih p (child_okC h hpm) (hc _ hpm) c).1).mono a b
                          rw [← complexesNest true] at this
                          simpa [simplesNest, ownNest, Css.complexesOfSimples, complexesOf_eq] using this
                        · exact .nil _ _
                · rename_i a1 a2 a3 a4 a5
                  exfalso
                  simp only [PNode.label, simpleAlts, List.contains_cons, List.contains_nil, Bool.or_false,
                    Bool.or_eq_true, beq_iff_eq, Label.nt.injEq] at hl
                  simp only [Bool.or_eq_true] at a2
                  simp only [not_or] at a5 a2
                  obtain ⟨b1, b2, b3, b4⟩ := a5
                  rcases hl with h | h | h | h | h | h | h | h | h <;> simp_all

theorem list_distinct (t : PNode) (h : OkC t) (hf : FitN t) :
    (Css.nestingSpans (selectorListOf C t h)).Nodup := by
  rw [nestingSpans_eq]
  exact (selector_within C _ t h (Nat.lt_succ_self _) hf).1.1

theorem distinctNodes_iff (ns : List CssNode) : distinctNodes ns = true ↔ ∀ x ∈ ns, distinctNode x = true := by
  induction ns with
  | nil => simp [distinctNodes]
  | cons x ns ih => simp [distinctNodes, ih]

/-- The items that the construction gives have different nesting selectors in each rule
    (sec-style-sheet-abstract-syntax). -/
theorem item_distinct : ∀ (n : Nat) (t : PNode) (h : OkC t), sizeOf t < n → FitN t →
    distinctNodes (blockOf C t h) = true ∧ distinctNode (blockItemOf C t h) = true ∧
    distinctNode (itemOf C t h) = true := by
  intro n
  induction n with
  | zero => intro t _ h; omega
  | succ n ih =>
    intro t h hs hf
    match t, h, hs, hf with
    | .ext x i j, h, _, _ =>
      refine ⟨?_, ?_, ?_⟩
      · rw [blockOf]; rfl
      · rw [blockItemOf]; rfl
      · rw [itemOf]; rfl
    | .node m i j cs, h, hs, ⟨h1, h2, h3⟩ =>
      have hc : ∀ c ∈ cs, sizeOf c < n ∧ FitN c := fun c hc => by
        have := size_child (n := m) (i := i) (j := j) hc
        exact ⟨by omega, (h3.items.1 c hc).2.2⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [blockOf, distinctNodes_iff]
        intro y hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        exact (ih _ _ (hc _ x.1.2.1).1 (hc _ x.1.2.1).2).2.1
      · rw [blockItemOf]
        split
        · dsimp only
          exact (ih _ _ (hc _ (needC h _ _).2.1).1 (hc _ (needC h _ _).2.1).2).2.2
        · rfl
      · rw [itemOf]
        split
        · dsimp only
          simp only [distinctNode, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨list_distinct C _ _ (hc _ (needC h _ _).2.1).2,
            (ih _ _ (hc _ (needC h _ _).2.1).1 (hc _ (needC h _ _).2.1).2).1⟩
        · split
          · dsimp only
            split
            · rename_i b hbm _ _
              simp only [distinctNode]
              exact (ih _ _ (hc _ hbm).1 (hc _ hbm).2).1
            · rfl
          · rfl

/-- The style sheet that is constructed from a node whose nodes follow each other has different nesting
    selectors in each rule (css.nesting.placement). -/
theorem sheetOf_distinct (t : PNode) (h : OkC t) (hf : FitN t) : distinctNesting (sheetOf C t h) = true := by
  unfold distinctNesting
  rw [distinctNodes_iff]
  match t, h, hf with
  | .ext x i j, h, _ => intro y hy; simp [sheetOf] at hy
  | .node m i j cs, h, ⟨_, _, h3⟩ =>
    intro y hy
    simp only [sheetOf, List.mem_filterMap] at hy
    obtain ⟨⟨⟨c, hcm, hl⟩, hm⟩, _, hy⟩ := hy
    have hcf := (h3.items.1 c hcm).2.2
    match c, hcm, hl, hm, hcf, hy with
    | .ext _ _ _, _, _, _, _, hy => cases hy
    | .node k a b ccs, hcm, hl, hm, hcf, hy =>
      dsimp only at hy
      split at hy
      · cases hy
        exact (item_distinct C _ _ _ (Nat.lt_succ_self _) (hcf.2.2.items.1 _ (needC _ _ _).2.1).2.2).2.2
      · cases hy

end

/-- **The nesting selectors of each rule of a style sheet have different spans** (css.nesting.placement),
    in every component that is read from a source text, for all answers of the external nonterminals
    that follow sec-external-nonterminals-conventions. -/
theorem constructFull_distinct (C : Build.Ctx) (X : Ext) {ν : External → Bool} (hX : ExtSound ν C.S X) (c : Component)
    (h : constructFull C X = some c) : ∀ s ∈ c.styles, distinctNesting s.sheet = true := by
  unfold constructFull at h
  cases hp : parseForest C.S X with
  | none => rw [hp] at h; simp at h
  | some ts =>
    rw [hp] at h
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, hok, rfl, rfl⟩ := SvelteSyntax.Full.build_some C ts c₀ hc₀
    obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hp
    have hf := (match_fit hX (interp_sound hI) _ _ _ rfl).items.1 t (by simp)
    intro s hs
    obtain ⟨⟨s₀, sh⟩, hm, rfl⟩ := List.mem_map.mp hs
    have hsh : sh ∈ SvelteSyntax.Full.sheetsOf C t := (List.of_mem_zip hm).2
    simp only [SvelteSyntax.Full.sheetsOf, List.mem_map] at hsh
    obtain ⟨st, _, rfl⟩ := hsh
    have hst := (hf.2.2.2.2.items.1 _ st.2.1).2.2
    dsimp only
    split
    · rename_i css _
      split
      · exact sheetOf_distinct C _ _ (hst.2.2.items.1 _ css.2.1).2.2
      · rfl
    · rfl

/-- **css.nesting.placement for a source text**: the static semantics reports the error for a style sheet
    of a component read from a source text if and only if the condition holds. `reports_nesting`
    without its hypothesis. -/
theorem reports_nesting_source (C : Build.Ctx) (X : Ext) {ν : External → Bool} (hX : ExtSound ν C.S X) (c : Component)
    (h : constructFull C X = some c) (s : Style) (hs : s ∈ c.styles) :
    Reports s.sheet .css_nesting_selector_invalid_placement ↔ NestingPlacement (ofSheet s.sheet) :=
  reports_nesting s.sheet (constructFull_distinct C X hX c h s hs)

/-! ## The errors of the component -/

/-- **An early error of a style sheet is an error of the component** (sec-style-early-errors-list): when
    `sheetDiags` reports a code of a compile error for the style sheet of a `style` element, the
    diagnostics of the component have it, for every script, template, compile options object and
    answer of the `warningFilter` option. -/
theorem checkAll_reports (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) (s : Style) (hs : s ∈ c.styles) (x : XCode) (hx : text (.ext x) ≠ "")
    (h : Reports s.sheet x) :
    ∃ d ∈ checkAll syn st jc co filtered c, d.code = .ext x ∧ d.severity = .error := by
  obtain ⟨sp, h⟩ := h
  have hsev : (xdiag x sp).severity = .error := by
    cases x <;> first | rfl | exact absurd rfl hx
  have hex : XCtx.rendererExempt (xdiag x sp).code = false := by
    cases x <;> first | rfl | exact absurd rfl hx
  refine ⟨xdiag x sp, ?_, rfl, hsev⟩
  unfold checkAll
  have hw : ((xdiag x sp).severity == Severity.warning) = false := by rw [hsev]; rfl
  have hrules : xdiag x sp ∈
      (⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ : XCtx).rules := by
    unfold XCtx.rules
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, h⟩)
  dsimp only
  rw [List.mem_filter]
  refine ⟨?_, by simp [hw]⟩
  split
  · exact List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨hrules, by simp [hw]⟩), by simp [hex]⟩
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hrules, by simp [hw]⟩)

/-- The code `x` is the code of an early error of style sheets, and the style sheet `sheet` satisfies the
    condition of one of the requirements with this code (sec-style-early-errors-list). -/
inductive Violates (sheet : List Item) : XCode → Prop
  | modifierStart : ModifierStart sheet → Violates sheet .css_global_block_invalid_modifier_start
  | nestedStart : NestedStart sheet → Violates sheet .css_global_block_invalid_modifier_start
  | modifier : Modifier sheet → Violates sheet .css_global_block_invalid_modifier
  | combinator : BlockCombinator sheet → Violates sheet .css_global_block_invalid_combinator
  | list : LoneInList sheet → Violates sheet .css_global_block_invalid_list
  | listMixed : MixedList sheet → Violates sheet .css_global_block_invalid_list
  | declaration : LoneDeclaration sheet → Violates sheet .css_global_block_invalid_declaration
  | blockPlacement : BlockPlacement sheet → Violates sheet .css_global_block_invalid_placement
  | globalPlacement : GlobalPlacement sheet → Violates sheet .css_global_invalid_placement
  | selectorList : TypeNotFirst sheet → Violates sheet .css_global_invalid_selector_list
  | typeAfter : TypeAfter sheet → Violates sheet .css_type_selector_invalid_placement
  | selector : SeveralArguments sheet → Violates sheet .css_global_invalid_selector
  | nesting : NestingPlacement sheet → Violates sheet .css_nesting_selector_invalid_placement
  | leading : LeadingCombinator sheet → Violates sheet .css_selector_invalid

/-- **The early errors of style sheets, from the source text to the diagnostics of the component**
    (sec-style-early-errors-list): when a component is read from a source text and the style sheet of
    its `style` element satisfies the condition of a requirement, the component has a compile error
    with the code of the requirement. -/
theorem source_rejected (C : Build.Ctx) (X : Ext) {ν : External → Bool} (hX : ExtSound ν C.S X) (c : Component)
    (h : constructFull C X = some c) (s : Style) (hs : s ∈ c.styles) (x : XCode)
    (hv : Violates (ofSheet s.sheet) x)
    (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String) :
    ∃ d ∈ checkAll syn st jc co filtered c, d.code = .ext x ∧ d.severity = .error := by
  have key : text (.ext x) ≠ "" ∧ Reports s.sheet x := by
    cases hv with
    | modifierStart h => exact ⟨by decide, (reports_modifier_start _).mpr (.inl h)⟩
    | nestedStart h => exact ⟨by decide, (reports_modifier_start _).mpr (.inr h)⟩
    | modifier h => exact ⟨by decide, (reports_modifier _).mpr h⟩
    | combinator h => exact ⟨by decide, (reports_combinator _).mpr h⟩
    | list h => exact ⟨by decide, (reports_list _).mpr (.inl h)⟩
    | listMixed h => exact ⟨by decide, (reports_list _).mpr (.inr h)⟩
    | declaration h => exact ⟨by decide, (reports_declaration _).mpr h⟩
    | blockPlacement h => exact ⟨by decide, (reports_block_placement _).mpr h⟩
    | globalPlacement h => exact ⟨by decide, (reports_global_placement _).mpr h⟩
    | selectorList h => exact ⟨by decide, (reports_selector_list _).mpr h⟩
    | typeAfter h => exact ⟨by decide, (reports_type_after _).mpr h⟩
    | selector h => exact ⟨by decide, (reports_selector _).mpr h⟩
    | nesting hn => exact ⟨by decide, (reports_nesting_source C X hX c h s hs).mpr hn⟩
    | leading h => exact ⟨by decide, (reports_leading _).mpr h⟩
  exact checkAll_reports syn st jc co filtered c s hs x key.1 key.2

end SvelteStyle.Pkg17Styling03
