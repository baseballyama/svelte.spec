/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: the positions of the style sheets of two source
  texts with the same skeleton (sec-style-sheet-syntax, sec-style-sheet-abstract-syntax,
  notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Nodes
import SvelteSyntax.Pkg00Front16SheetMap

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03 Full

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm} {p : Nat}

/-- `needK` for the required children of a style sheet (sec-style-sheet-abstract-syntax). -/
theorem needCK {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest} (h₁ : OkC (.node n i₁ j₁ cs₁))
    (h₂ : OkC (.node n i₂ j₂ cs₂)) (ls : List Label) (hr : ls ∈ cssReqs n)
    (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) :
    K C₁.S X₁ C₂.S X₂ F₁ F₂ p (needC h₁ ls hr).1 (needC h₂ ls hr).1 := pickR K.lab ls _ _ h

/-- The last of corresponding lists (sec-grammar-notation-goal). -/
theorem lastR {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All₂ R l l') :
    (l.getLast? = none ∧ l'.getLast? = none) ∨
      ∃ a b, l.getLast? = some a ∧ l'.getLast? = some b ∧ R a b ∧ a ∈ l := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b as bs hab hs ih =>
    right
    rcases ih with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3, h4⟩
    · rw [List.getLast?_eq_none_iff] at h1 h2
      subst h1; subst h2
      exact ⟨a, b, rfl, rfl, hab, .head _⟩
    · refine ⟨x, y, ?_, ?_, h3, .tail _ h4⟩
      · rw [List.getLast?_cons, h1]; rfl
      · rw [List.getLast?_cons, h2]; rfl

/-- An item of a complex selector with other positions (sec-style-sheet-syntax-selectors). -/
def nItem (m : Pm) : ComplexItem → ComplexItem
  | .comb c => .comb c
  | .compound ss s => .compound (nSimples m ss) (gSpan m s)

/-- `assemble` with other positions (sec-style-sheet-abstract-syntax). -/
theorem assemble_g (m : Pm) : ∀ (q : Option CssCombinator) (l : List ComplexItem),
    nRelatives m (assemble q l) = assemble q (l.map (nItem m))
  | _, [] => rfl
  | q, .comb c :: l => by simp only [assemble, List.map_cons, nItem, assemble_g m _ l]
  | q, .compound ss s :: l => by
    simp only [assemble, List.map_cons, nItem, nRelatives, nRelative, assemble_g m _ l]

/-- The names of selectors (sec-style-sheet-syntax-identifiers). -/
theorem identOfC_eq {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) : identOfC C₁ t₁ = identOfC C₂ t₂ :=
  congrArg (fun l => cpsToString (identValue l)) h.text

/-- The combinator of a node (sec-style-sheet-abstract-syntax). -/
theorem combinatorOf_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : t₁.label = .nt NT.CssCombinator ∨ t₁.label = .nt NT.CssPseudoCombinator) :
    combinatorOf C₁ t₁ = combinatorOf C₂ t₂ := by
  obtain ⟨n, hk⟩ : ∃ n, All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ n) t₁.children t₂.children := by
    rcases hl with hl | hl <;> exact ⟨_, h.children E (by rw [hl]; exact List.contains_iff_mem.mpr (.head _))⟩
  have hf : All₂ (fun a b => K C₁.S X₁ C₂.S X₂ F₁ F₂ n a b ∧ a.label = .nt NT.CssCombinatorSymbol)
      (t₁.children.filter fun c => c.label == .nt NT.CssCombinatorSymbol)
      (t₂.children.filter fun c => c.label == .nt NT.CssCombinatorSymbol) := by
    generalize t₁.children = l at hk ⊢
    generalize t₂.children = l' at hk ⊢
    induction hk with
    | nil => exact .nil
    | @cons a b as bs hab _ ih =>
      simp only [List.filter_cons, ← hab.h.label_eq]
      by_cases hc : (a.label == .nt NT.CssCombinatorSymbol) = true
      · simp only [hc, ite_true]; exact .cons ⟨hab, by simpa using hc⟩ ih
      · simp only [hc, ite_false, Bool.false_eq_true]; exact ih
  unfold combinatorOf
  rcases lastR hf with ⟨h1, h2⟩ | ⟨a, b, h1, h2, ⟨h3, h4⟩, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only
    rw [(h3.h.text_of E.toInputs (ls := [.nt NT.CssCombinatorSymbol]) (by rw [h4]; decide)).textOf]

/-- The tables of the compound selectors (sec-style-sheet-syntax-selectors). -/
theorem compound_table : ∀ n ∈ [NT.CssCompoundSelector, NT.CssPseudoCompoundSelector],
    (fc (bodyOf n) false && enT n (.nt NT.CssSimpleSelector)) = true ∧
    treesE (fun l => l == .nt NT.CssSimpleSelector || l == .nt NT.CssNth) (bodyOf n) = true := by decide +kernel

theorem nth_table : pvT NT.CssNth (.nt NT.CssNthEnd) = true ∧
    mustHave visible [.nt NT.CssNthEnd] (bodyOf NT.CssNth) = true := by decide +kernel

/-- **The span of a compound selector** (sec-style-sheet-syntax-selectors). -/
theorem compoundSpan_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.CssCompoundSelector, .nt NT.CssPseudoCompoundSelector].contains t₁.label = true)
    (hc : t₁.children ≠ []) :
    gSpan m₁ (compoundSpan t₁) = gSpan m₂ (compoundSpan t₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  have hn : n ∈ [NT.CssCompoundSelector, NT.CssPseudoCompoundSelector] := by simpa using hn
  obtain ⟨tb, tr⟩ := compound_table n hn
  rw [Bool.and_eq_true] at tb
  refine E.agree.span (hN.s E tb.1) ?_
  show EAt F₁ F₂ (match (hideL c₁).getLast? with | some c => _ | none => _)
    (match (hideL c₂).getLast? with | some c => _ | none => _)
  rcases lastR hk with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3, h4⟩
  · exact absurd (List.getLast?_eq_none_iff.mp h1) hc
  rw [h1, h2]
  dsimp only
  have hlab : a.label = .nt NT.CssSimpleSelector ∨ a.label = .nt NT.CssNth := by
    obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, -⟩ := hN.n
    rw [show bodyOf n = b by
      simp only [bodyOf, show grammar.rules[n]? = some b from hb, Option.getD_some]] at tr
    rw [hideL_filter D₁] at h4
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h4
    have := trees_all m1 rfl tr v (List.mem_filter.mp hv).1
    rw [hid_label]
    simpa using this
  rcases hlab with hlab | hlab
  · have none₁ : ∀ {t : PNode} {m : Nat}, True → pick? [.nt NT.CssNthEnd] t.children = none →
        (match pick? [.nt NT.CssNthEnd] t.children with | some e => e.1.start | none => t.stop) = t.stop := by
      intro t m _ h; rw [h]
    have hkids := h3.children E (n := NT.CssSimpleSelector) (by rw [hlab]; decide)
    have hnone : pick? [.nt NT.CssNthEnd] a.children = none := by
      cases hp : pick? [.nt NT.CssNthEnd] a.children with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', -⟩ :=
          h3.node E (ls := [.nt NT.CssSimpleSelector]) (by rw [hlab]; decide) (by simp)
        have hn' : n' = NT.CssSimpleSelector := by simpa using hn'
        subst hn'
        obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, -⟩ := hQ.n
        have hb' : grammar.rules[NT.CssSimpleSelector]? = some rule159 := by decide +kernel
        rw [hb'] at hb; cases hb
        have key : ∀ c ∈ hideL d₁, c.label ≠ .nt NT.CssNthEnd := by
          rw [hideL_filter D₁]
          intro c hc
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
          have := trees_all (ok := fun l => decide (l ≠ .nt NT.CssNthEnd)) m1 rfl (by decide +kernel) v
            (List.mem_filter.mp hv).1
          rw [hid_label]
          simpa using this
        have hr := r.2.2
        simp only [List.contains_iff_mem, List.mem_singleton] at hr
        exact key r.1 r.2.1 hr
    have hnone₂ : pick? [.nt NT.CssNthEnd] b.children = none := by
      rcases pickqK [.nt NT.CssNthEnd] hkids with ⟨_, h⟩ | ⟨r, _, h, _, _⟩
      · exact h
      · rw [hnone] at h; cases h
    rw [hnone, hnone₂]
    exact h3.e E (by rw [hlab]; exact tb.2)
  · rcases pickqK [.nt NT.CssNthEnd] (h3.children E (n := NT.CssNth) (by rw [hlab]; decide)) with
      ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
    · exfalso
      obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', -⟩ :=
        h3.node E (ls := [.nt NT.CssNth]) (by rw [hlab]; decide) (by simp)
      have hn' : n' = NT.CssNth := by simpa using hn'
      subst hn'
      obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, -⟩ := hQ.n
      have hm := m1.mustHave rfl (ls := [.nt NT.CssNthEnd]) (by
        have := nth_table.2
        rwa [show bodyOf NT.CssNth = b by
          simp only [bodyOf, show grammar.rules[NT.CssNth]? = some b from hb, Option.getD_some]] at this)
      have g1' : pick? [.nt NT.CssNthEnd] (hideL d₁) = none := g1
      have : hasLabel [.nt NT.CssNthEnd] (hideL d₁) = true := by
        rw [hideL_filter D₁]
        simp only [hasLabel, List.any_eq_true, List.contains_iff_mem, List.mem_singleton] at hm ⊢
        obtain ⟨v, hv, hl⟩ := hm
        refine ⟨hid v, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, ?_⟩, rfl⟩, by rw [hid_label]; exact hl⟩
        cases v with
        | ext => rfl
        | node n i j cs => simp only [PNode.label, Label.nt.injEq] at hl; subst hl; rfl
      rw [pick_eq _ this] at g1'; cases g1'
    · rw [g1, g2]
      have hr := r₁.2.2
      simp only [List.contains_iff_mem, List.mem_singleton] at hr
      exact g3.pv (by rw [hr]; exact nth_table.1)

/-- `selectorListOf` for the trees smaller than `k` (sec-style-sheet-syntax-selectors): the hypothesis
    of the induction on the size of the parse tree. -/
def SBelow (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (F₁ F₂ : List Tk) (m₁ m₂ : Pm) (k : Nat) : Prop :=
  ∀ p t₁ t₂, sizeOf t₁ < k → K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂ →
    [Label.nt NT.CssSelectorList, .nt NT.CssPseudoArguments].contains t₁.label = true →
    ∀ (h₁ : OkC t₁) (h₂ : OkC t₂), nList m₁ (selectorListOf C₁ t₁ h₁) = nList m₂ (selectorListOf C₂ t₂ h₂)

theorem simple_table : ∀ n, .nt n ∈ simpleAlts → (fc (bodyOf n) false && lc (bodyOf n) false) = true := by
  intro n hn
  simp only [simpleAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with h | h | h | h | h | h | h | h | h <;> (subst h; decide +kernel)

/-- A type or universal selector (sec-style-sheet-abstract-syntax). -/
theorem typeOf_n (m : Pm) (C : Ctx) {n i j : Nat} {cs : Forest} (h : OkC (.node n i j cs)) :
    nSimple m (typeOf C (.node n i j cs) h) = .type "" none (gSpan m ⟨i, j⟩) := by
  unfold typeOf
  dsimp only
  split
  · split
    · rfl
    · rfl
  · rfl

/-- **A simple selector with its positions** (sec-style-sheet-syntax-selectors). -/
theorem simpleAlt_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : SBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : simpleAlts.contains t₁.label = true) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    nSimple m₁ (simpleAltOf C₁ t₁ h₁) = nSimple m₂ (simpleAltOf C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [simpleAlts])
  have hsp := hN.sp E (simple_table n hn)
  rw [simpleAltOf, simpleAltOf]
  simp only [simpleAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp (decide := true) only [ite_true, ite_false, dite_true, dite_false, nSimple, hsp, typeOf_n,
        Full.attributeOf]; done)
    | skip
  have hnm := identOfC_eq ((needCK h₁ h₂ [.nt NT.CssIdentifier] (by decide) hk).h.text_of E.toInputs
    (needC h₁ [.nt NT.CssIdentifier] (by decide)).2.2)
  simp (decide := true) only [ite_false, dite_true, nSimple, hsp, hnm]
  rcases pickqK [.nt NT.CssPseudoArguments] hk with ⟨h1, h2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
  · simp only [h1, h2, nOptList]
  · simp only [h1, h2, nOptList]
    rw [IH _ _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) h3 (by
      simp only [List.contains_iff_mem, List.mem_singleton] at l₁ ⊢; rw [l₁]; simp) _ _]

/-- A `CssSimpleSelector` node (sec-style-sheet-syntax-selectors). -/
theorem simple_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : SBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : t₁.label = .nt NT.CssSimpleSelector) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    nSimple m₁ (simpleOf C₁ t₁ h₁) = nSimple m₂ (simpleOf C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ :=
    h.node E (ls := [.nt NT.CssSimpleSelector]) (by rw [hl]; decide) (by simp)
  have hn : n = NT.CssSimpleSelector := by simpa using hn
  subst hn
  rw [simpleOf, simpleOf]
  simp only [dite_true]
  have hf := needCK h₁ h₂ simpleAlts (by decide) hk
  generalize needC h₁ simpleAlts _ = f₁ at hf ⊢
  generalize needC h₂ simpleAlts _ = f₂ at hf ⊢
  obtain ⟨f₁, u₁, l₁⟩ := f₁
  obtain ⟨f₂, u₂, l₂⟩ := f₂
  exact simpleAlt_g E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child u₁) hz)) hf l₁ _ _

/-- **A compound selector with its positions** (sec-style-sheet-syntax-selectors). -/
theorem compound_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : SBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    nSimples m₁ (compoundOf C₁ t₁ h₁) = nSimples m₂ (compoundOf C₂ t₂ h₂) := by
  rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
  · rw [compoundOf, compoundOf, nSimples_map, nSimples_map, List.map_map, List.map_map]
    refine (picksK [.nt NT.CssSimpleSelector, .nt NT.CssNth] hk).attach_map ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    simp only [Function.comp]
    dsimp only at hab
    have hlab := hab.h.label_eq
    by_cases hc : (a.label == .nt NT.CssNth) = true
    · rw [ite_eq_left hc, ite_eq_left (hlab ▸ hc)]; rfl
    · rw [ite_eq_right hc, ite_eq_right (hlab ▸ hc)]
      refine simple_g E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child ha) hz)) hab ?_ _ _
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hl
      exact hl.resolve_right (by simpa using hc)
  · rw [compoundOf, compoundOf]; rfl

/-- **A complex selector with its positions** (sec-style-sheet-syntax-selectors). -/
theorem complex_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : SBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    nComplex m₁ (complexOf C₁ t₁ h₁) = nComplex m₂ (complexOf C₂ t₂ h₂) := by
  rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
  · rw [complexOf, complexOf]
    simp only [nComplex, assemble_g, List.map_map]
    congr 2
    refine (picksK [.nt NT.CssCombinatorSymbol, .nt NT.CssCombinator, .nt NT.CssPseudoCombinator,
        .nt NT.CssCompoundSelector, .nt NT.CssPseudoCompoundSelector] hk).attach_map ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    simp only [Function.comp]
    dsimp only at hab
    have hlab := hab.h.label_eq
    by_cases hc : (a.label == .nt NT.CssCombinatorSymbol) = true
    · have hc' : (b.label == .nt NT.CssCombinatorSymbol) = true := hlab ▸ hc
      simp only [hc, hc', ite_true]
      rw [(hab.h.text_of E.toInputs (ls := [.nt NT.CssCombinatorSymbol])
        (by rw [show a.label = _ by simpa using hc]; decide)).textOf]
      rfl
    have hc' : ¬ (b.label == .nt NT.CssCombinatorSymbol) = true := hlab ▸ hc
    simp only [hc, hc', ite_false, Bool.false_eq_true]
    by_cases hd : (a.label == .nt NT.CssCombinator || a.label == .nt NT.CssPseudoCombinator) = true
    · have hd' : (b.label == .nt NT.CssCombinator || b.label == .nt NT.CssPseudoCombinator) = true := hlab ▸ hd
      simp only [hd, hd', ite_true, combinatorOf_g E hab (by simpa using hd)]
      rfl
    have hd' : ¬ (b.label == .nt NT.CssCombinator || b.label == .nt NT.CssPseudoCombinator) = true := hlab ▸ hd
    simp only [hd, hd', ite_false, Bool.false_eq_true]
    have hl3 : [Label.nt NT.CssCompoundSelector, .nt NT.CssPseudoCompoundSelector].contains a.label = true := by
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq,
        Bool.or_eq_true, not_or] at hl hc hd ⊢
      rcases hl with h | h | h | h
      · exact absurd h hc
      · exact absurd h hd.1
      · exact absurd h hd.2
      · exact h
    have hne : a.children ≠ [] := by
      have oa : OkC a := child_okC h₁ ha
      obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', -⟩ := hab.node E hl3 (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn'
      intro he
      replace he : hideL d₁ = [] := he
      rcases hn' with rfl | rfl
      · have := reqC_has oa (ls := [.nt NT.CssSimpleSelector]) (by decide)
        rw [he] at this; simp [hasLabel] at this
      · have := reqC_has oa (ls := [.nt NT.CssNth, .nt NT.CssSimpleSelector]) (by decide)
        rw [he] at this; simp [hasLabel] at this
    simp only [nItem, compoundSpan_g E hab hl3 hne,
      compound_g E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child ha) hz)) hab (child_okC h₁ ha) (child_okC h₂ hb)]
  · rw [complexOf, complexOf]; rfl

theorem list_table : ∀ n ∈ [NT.CssSelectorList, NT.CssPseudoArguments],
    (fc (bodyOf n) false && enT n (.nt NT.CssComplexSelector)) = true := by decide +kernel

/-- **A selector list with its positions** (sec-style-sheet-syntax-selectors), for every size. -/
theorem list_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) : ∀ k, SBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k := by
  intro k
  induction k with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro p t₁ t₂ hz h hl h₁ h₂
    obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
    have tb := list_table n (by simpa using hn)
    rw [Bool.and_eq_true] at tb
    rw [selectorListOf, selectorListOf]
    have hsp : gSpan m₁ ⟨i₁, listStop j₁ (hideL c₁)⟩ = gSpan m₂ ⟨i₂, listStop j₂ (hideL c₂)⟩ := by
      refine E.agree.span (hN.s E tb.1) ?_
      unfold listStop
      rcases lastR (picksK [.nt NT.CssComplexSelector] hk) with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3, h4⟩
      · rw [h1, h2]
        rcases hn with rfl | rfl
        · exfalso
          have hq := reqC_has h₁ (ls := [.nt NT.CssComplexSelector]) (by decide)
          have hp := picksR K.lab [.nt NT.CssComplexSelector] hk
          rw [List.getLast?_eq_none_iff] at h1
          have : ∀ {l : Forest}, hasLabel [.nt NT.CssComplexSelector] l = true →
              picks [.nt NT.CssComplexSelector] l ≠ [] := by
            intro l
            induction l with
            | nil => intro h; simp [hasLabel] at h
            | cons a l ih =>
              intro h
              unfold picks
              by_cases ha : [Label.nt NT.CssComplexSelector].contains a.label = true
              · rw [dite_eq_left ha]; exact List.cons_ne_nil _ _
              · rw [dite_eq_right ha]
                refine fun h' => ih ?_ (List.map_eq_nil_iff.mp h')
                simp only [hasLabel, List.any_cons, ha, Bool.false_or] at h ⊢
                exact h
          exact this hq h1
        · exact hN.e E (by decide +kernel)
      · rw [h1, h2]
        have hr := a.2.2
        simp only [List.contains_iff_mem, List.mem_singleton] at hr
        exact h3.e E (by rw [hr]; exact tb.2)
    simp only [nList, hsp, nComplexes_map, List.map_map]
    congr 1
    refine (picksK [.nt NT.CssComplexSelector, .nt NT.CssPseudoComplexSelector] hk).attach_map ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    exact complex_g E ih (show sizeOf a ≤ k by
      have := size_child (n := n) (i := i₁) (j := j₁) ha; omega) hab _ _

/-! ## Rules -/

/-- `itemOf` for the trees smaller than `k` (sec-style-sheet-syntax-rules). -/
def IBelow (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (F₁ F₂ : List Tk) (m₁ m₂ : Pm) (k : Nat) : Prop :=
  ∀ p t₁ t₂, sizeOf t₁ < k → K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂ →
    ∀ (h₁ : OkC t₁) (h₂ : OkC t₂), nNodes m₁ (blockOf C₁ t₁ h₁) = nNodes m₂ (blockOf C₂ t₂ h₂)

/-- A rule, an at-rule or a declaration with its positions (sec-style-sheet-syntax-rules). -/
theorem item_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : IBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    nNode m₁ (Full.itemOf C₁ t₁ h₁) = nNode m₂ (Full.itemOf C₂ t₂ h₂) := by
  rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
  · rw [Full.itemOf, Full.itemOf]
    by_cases e1 : n = NT.CssRule
    · subst e1
      simp only [dite_true]
      have hs := list_g E _ _ _ _ (Nat.lt_succ_self _) (needCK h₁ h₂ [.nt NT.CssSelectorList] (by decide) hk)
        (by
          have := (needC h₁ [.nt NT.CssSelectorList] (by decide)).2.2
          simp only [List.contains_iff_mem, List.mem_singleton] at this ⊢; rw [this]; simp)
        (child_okC h₁ (needC h₁ [.nt NT.CssSelectorList] (by decide)).2.1)
        (child_okC h₂ (needC h₂ [.nt NT.CssSelectorList] (by decide)).2.1)
      have hf := needCK h₁ h₂ [.nt NT.CssBlock] (by decide) hk
      generalize needC h₁ [.nt NT.CssBlock] _ = f₁ at hf ⊢
      generalize needC h₂ [.nt NT.CssBlock] _ = f₂ at hf ⊢
      obtain ⟨f₁, u₁, l₁⟩ := f₁
      obtain ⟨f₂, u₂, l₂⟩ := f₂
      dsimp only at hf ⊢
      simp only [nNode, hs, hN.sp E (by decide +kernel),
        IH _ _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) hf (child_okC h₁ u₁) (child_okC h₂ u₂)]
    by_cases e2 : n = NT.CssAtRule
    · subst e2
      have e1' : ¬ NT.CssAtRule = NT.CssRule := by decide
      simp only [e1', dite_false, dite_true]
      rcases pickqK [.nt NT.CssBlock] hk with ⟨h1, h2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
      · simp only [h1, h2, nNode, nOptNodes]
      · simp only [h1, h2, nNode, nOptNodes]
        rw [IH _ _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) h3 _ _]
    · simp only [e1, e2, dite_false, nNode]
  · rw [Full.itemOf, Full.itemOf]; rfl

/-- **The items of a block with their positions** (sec-style-sheet-syntax-rules), for every size. -/
theorem block_n (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) : ∀ k, IBelow C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k := by
  intro k
  induction k with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro p t₁ t₂ hz h h₁ h₂
    rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
      ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
    · rw [blockOf, blockOf, nNodes_map, nNodes_map, List.map_map, List.map_map]
      refine (picksK [.nt NT.CssBlockItem] hk).attach_map ?_
      rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
      simp only [Function.comp]
      dsimp only at hab
      have za : sizeOf a ≤ k := by have := size_child (n := n) (i := i₁) (j := j₁) ha; omega
      have oa : OkC a := child_okC h₁ ha
      have ob : OkC b := child_okC h₂ hb
      show nNode m₁ (blockItemOf C₁ a oa) = nNode m₂ (blockItemOf C₂ b ob)
      obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', hk'⟩ := hab.node E hl (by simp)
      have hn' : n' = NT.CssBlockItem := by simpa using hn'
      subst hn'
      rw [blockItemOf, blockItemOf]
      simp only [dite_true]
      have hf := needCK oa ob blockItemAlts (by decide) hk'
      generalize needC oa blockItemAlts _ = f₁ at hf ⊢
      generalize needC ob blockItemAlts _ = f₂ at hf ⊢
      obtain ⟨f₁, u₁, l₁⟩ := f₁
      obtain ⟨f₂, u₂, l₂⟩ := f₂
      exact item_g E ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child u₁) za)) hf _ _
    · rw [blockOf, blockOf]; rfl

/-- **The style sheet with its positions** (sec-style-sheet-abstract-syntax). -/
theorem sheet_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (h₁ : OkC t₁) (h₂ : OkC t₂) : nSheet m₁ (sheetOf C₁ t₁ h₁) = nSheet m₂ (sheetOf C₂ t₂ h₂) := by
  rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
  · simp only [sheetOf, nSheet, nNodes_map]
    congr 1
    rw [List.map_filterMap, List.map_filterMap]
    have go : ∀ {l : List {c // c ∈ hideL c₁ ∧ [Label.nt NT.CssTopLevelItem].contains c.label = true}}
        {l' : List {c // c ∈ hideL c₂ ∧ [Label.nt NT.CssTopLevelItem].contains c.label = true}},
        All₂ (fun a b => K C₁.S X₁ C₂.S X₂ F₁ F₂ n a.1 b.1) l l' →
        ∀ {f : {x // x ∈ l} → Option CssNode} {g : {x // x ∈ l'} → Option CssNode},
          (∀ a b, K C₁.S X₁ C₂.S X₂ F₁ F₂ n a.1.1 b.1.1 → f a = g b) →
          l.attach.filterMap f = l'.attach.filterMap g := by
      intro l l' h f g hf
      have := h.attach_map (f := f) (g := g) hf
      have e : ∀ {α : Type} (l : List α) (f : α → Option CssNode), l.filterMap f = (l.map f).filterMap id := by
        intro α l f; rw [List.filterMap_map]; rfl
      rw [e l.attach f, e l'.attach g, this]
    refine go (picksK [.nt NT.CssTopLevelItem] hk) ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    dsimp only at hab ⊢
    have oa : OkC a := child_okC h₁ ha
    have ob : OkC b := child_okC h₂ hb
    obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', hk'⟩ := hab.node E hl (by simp)
    have hn' : n' = NT.CssTopLevelItem := by simpa using hn'
    subst hn'
    simp only [dite_true, Option.map_some]
    exact congrArg some (item_g E (block_n E _) (Nat.le_refl _) (needCK oa ob _ _ hk') _ _)
  · simp only [sheetOf]; rfl

end

end SvelteSyntax.Pkg00Front16
