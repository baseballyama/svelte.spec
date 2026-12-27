/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: the positions of the fragments, elements and
  blocks of two source texts with the same skeleton (sec-fragments-syntax, sec-elements-syntax,
  sec-blocks-syntax, notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Raw

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm} {p : Nat}

/-- `H.cases` with the places (sec-grammar-notation-goal). -/
theorem K.cases (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) :
    (∃ n i₁ j₁ c₁ i₂ j₂ c₂, t₁ = .node n i₁ j₁ (hideL c₁) ∧ t₂ = .node n i₂ j₂ (hideL c₂) ∧
      Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂ ∧
      All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ n) (hideL c₁) (hideL c₂)) ∨
    ∃ x a₁ b₁ a₂ b₂, t₁ = .ext x a₁ b₁ ∧ t₂ = .ext x a₂ b₂ := by
  rcases h.h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, q1, q2, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, q1, q2, -⟩
  · obtain ⟨n', i₁, j₁, c₁, i₂, j₂, c₂, e1, e2, hQ, -, hk⟩ :=
      h.node E (ls := [.nt n]) (by rw [q1]; simp [PNode.label]) (by simp)
    exact .inl ⟨n', i₁, j₁, c₁, i₂, j₂, c₂, e1, e2, hQ, hk⟩
  · exact .inr ⟨x, a₁, b₁, a₂, b₂, q1, q2⟩

/-- The nodes of corresponding fragments whose tree is smaller than `k` have corresponding positions
    (sec-fragments-syntax): the hypothesis of the induction on the size of the parse tree. -/
def Below (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (F₁ F₂ : List Tk) (m₁ m₂ : Pm) (k : Nat) : Prop :=
  ∀ p t₁ t₂, sizeOf t₁ < k → K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂ → ∀ (h₁ : Ok t₁) (h₂ : Ok t₂),
    gNodes m₁ (nodes C₁ t₁ h₁) = gNodes m₂ (nodes C₂ t₂ h₂)

/-- The content of an element (sec-elements-syntax). -/
theorem content_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest} (hz : sizeOf (PNode.node n i₁ j₁ cs₁) ≤ k)
    (hk : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (h₁ : Ok (.node n i₁ j₁ cs₁))
    (h₂ : Ok (.node n i₂ j₂ cs₂)) :
    gNodes m₁ (content C₁ (.node n i₁ j₁ cs₁) h₁) = gNodes m₂ (content C₂ (.node n i₂ j₂ cs₂) h₂) := by
  rw [content, content]
  rcases pickqK contentAlts hk with ⟨h1, h2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
  · simp only [h1, h2]
    rcases pickqK [.nt NT.RegularElementTextareaContent] hk with ⟨h1, h2⟩ |
      ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
    · simp only [h1, h2, gNodes]
    · simp only [h1, h2]
      exact textarea_g E h3 l₁ _ _
  · simp only [h1, h2]
    exact IH _ _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) h3 _ _

/-- The name of an element has its place (sec-elements-syntax). -/
theorem name_table : ∀ n ∈ tagNts, (stT n (.nt NT.ElementName) && enT n (.nt NT.ElementName)) = true ∧
    (fc (bodyOf n) false && lc (bodyOf n) false) = true := by decide +kernel

theorem tag_table : ∀ n ∈ tagNts, n ∈ inTree := by decide

/-- An element written with a start tag (sec-elements-syntax, sec-component-elements-syntax,
    sec-special-elements-syntax-grammar). -/
theorem tagged_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest} (hz : sizeOf (PNode.node n i₁ j₁ (hideL c₁)) ≤ k)
    (hN : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hn : n ∈ tagNts)
    (hq : [Label.nt NT.ElementName] ∈ reqs n ∧ [Label.nt NT.StartTag] ∈ reqs n) (form : ElementForm)
    (hf : form = .regular → n = NT.RegularElement) (h₁ : Ok (.node n i₁ j₁ (hideL c₁)))
    (h₂ : Ok (.node n i₂ j₂ (hideL c₂))) :
    gElement m₁ (tagged C₁ (.node n i₁ j₁ (hideL c₁)) h₁ form) =
      gElement m₂ (tagged C₂ (.node n i₂ j₂ (hideL c₂)) h₂ form) := by
  have hk := hN.kids E.ext₁ E.ext₂
  have hc := content_g E IH hz hk h₁ h₂
  have hsp := hN.esp E (name_table n hn).2 (tag_table n hn)
  rw [tagged, tagged]
  rcases pickqK [.nt NT.ElementName] hk with ⟨h1, h2⟩ | ⟨u₁, u₂, h1, h2, h3⟩
  · rw [pick_eq _ (req_has h₁ hq.1)] at h1; cases h1
  rcases pickqK [.nt NT.StartTag] hk with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
  · rw [pick_eq _ (req_has h₁ hq.2)] at g1; cases g1
  have hs := selfClosing_rel E.toInputs hN.n hn g1 g2
  have hname := (h3.h.text_of E.toInputs u₁.2.2).textOf
  have hns := h3.span E u₁.2.2 (by simpa using (name_table n hn).1)
  have hattr := startTag_g E g3 r₁.2.2 (child_ok h₁ r₁.2.1) (child_ok h₂ r₂.2.1)
  have hend : (pick? [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] (hideL c₁)).isSome =
      (pick? [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] (hideL c₂)).isSome := by
    rcases pickqK [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] hk with ⟨e1, e2⟩ |
      ⟨_, _, e1, e2, _⟩ <;> rw [e1, e2] <;> rfl
  simp only [h1, h2, g1, g2, hs, hname, hend]
  split
  · simp only [gElement, hattr, gNodes, hns, hsp]
  split
  · simp only [gElement, hattr, gNodes, hns, hsp]
  split
  · rename_i hsc _ hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
    have hn' : n = NT.RegularElement := by
      apply hf
      cases form with
      | regular => rfl
      | _ => first | (exact absurd hr.1 (by decide)) | (cases hr.1)
    subst hn'
    have := raw_rel E.toInputs hN.n g1 g2 h1 (by rw [hname]; exact hr.2)
      ((C₂.textOf u₂.1).length + 3)
    have hsp' := raw_g E hN g1 g2 h1 h2 hname hr.2 (by simpa using hsc)
    simp only [gElement, hattr, gNodes, gNode, this, hns, hsp, hsp']
  · simp only [gElement, hattr, hc, hns, hsp]

/-- The places of the special elements (sec-special-elements-syntax-grammar). -/
theorem special_kids {n : Nat} (hmem : n ∈ [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody,
        NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf,
        NT.SvelteFragment, NT.SpecialElementUnknown]) : [Label.nt NT.SpecialElementTag] ∈ reqs n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)

/-- The alternatives of `Element`, and an element with an omitted end tag (sec-elements-syntax,
    sec-svelte-options-syntax, sec-implicitly-closed-elements). -/
theorem element_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : elementAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gElement m₁ (element C₁ t₁ h₁) = gElement m₂ (element C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [elementAlts])
  simp only [elementAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rw [element, element]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have g1 := pick_eq [.nt NT.StartTag] (req_has h₁ (ls := [.nt NT.StartTag]) (by decide))
    have g2 := pick_eq [.nt NT.StartTag] (req_has h₂ (ls := [.nt NT.StartTag]) (by decide))
    have hs := selfClosing_rel E.toInputs hN.n (by decide) g1 g2
    have hx := needK h₁ h₂ [.nt NT.StartTag] (by decide) hk
    have hattr := startTag_g E hx (need h₁ [.nt NT.StartTag] (by decide)).2.2
      (child_ok h₁ (need h₁ [.nt NT.StartTag] (by decide)).2.1)
      (child_ok h₂ (need h₂ [.nt NT.StartTag] (by decide)).2.1)
    have hc := content_g E IH hz hk h₁ h₂
    have hsp := hN.esp E (by decide +kernel) (by decide)
    have hns : gSpan m₁ ⟨i₁ + 1, i₁ + 15⟩ = gSpan m₂ ⟨i₂ + 1, i₂ + 15⟩ := by
      have hh : litHead (bodyOf NT.SvelteOptionsElement) = 15 := by decide +kernel
      exact E.agree.span ((hN.head E (k := 1) (by omega)).1 (by omega))
        ((hN.head E (k := 15) (by omega)).2 (by omega))
    simp only [dite_true, gElement, hattr, hc]
    have hs' : C₁.startsWith (need h₁ [.nt NT.StartTag] (by decide)).1.stop "/>" =
      C₂.startsWith (need h₂ [.nt NT.StartTag] (by decide)).1.stop "/>" := hs
    simp only [hs', hsp, hns]
  · have hne : ¬ (NT.SpecialElement = NT.SvelteOptionsElement) := by decide
    simp only [hne, dite_false, dite_true]
    have hx := needK h₁ h₂ specialAlts (by decide) hk
    generalize need h₁ specialAlts (by decide) = r₁ at hx ⊢
    generalize need h₂ specialAlts (by decide) = r₂ at hx ⊢
    obtain ⟨r₁, u₁, l₁⟩ := r₁
    obtain ⟨r₂, u₂, l₂⟩ := r₂
    dsimp only at hx ⊢
    obtain ⟨n, a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hN', hn', hk'⟩ :=
      hx.node E l₁ (by simp [specialAlts])
    have hmem : n ∈ [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody,
        NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf,
        NT.SvelteFragment, NT.SpecialElementUnknown] := by
      simpa [specialAlts] using hn'
    have hreq := special_kids hmem
    simp only [hmem, dite_true]
    have hx := needK (child_ok h₁ u₁) (child_ok h₂ u₂) [.nt NT.SpecialElementTag] hreq hk'
    generalize need (child_ok h₁ u₁) [.nt NT.SpecialElementTag] _ = r₁ at hx ⊢
    generalize need (child_ok h₂ u₂) [.nt NT.SpecialElementTag] _ = r₂ at hx ⊢
    obtain ⟨r₁, u₁', l₁'⟩ := r₁
    obtain ⟨r₂, u₂', l₂'⟩ := r₂
    dsimp only at hx ⊢
    obtain ⟨n', a₁', b₁', d₁', a₂', b₂', d₂', rfl, rfl, hN'', hn'', -⟩ :=
      hx.node E l₁' (by simp)
    have hn'' : n' = NT.SpecialElementTag := by simpa using hn''
    subst hn''
    exact tagged_g E IH (Nat.le_trans (Nat.le_of_lt (size_child u₁'))
      (Nat.le_trans (Nat.le_of_lt (size_child u₁)) hz)) hN'' (by decide) (by decide) _ (by simp) _ _
  · have e1 : ¬ (NT.ComponentElement = NT.SvelteOptionsElement) := by decide
    have e2 : ¬ (NT.ComponentElement = NT.SpecialElement) := by decide
    simp only [e1, e2, dite_false, ite_true]
    exact tagged_g E IH hz hN (by decide) (by decide) _ (by simp) _ _
  · have e1 : ¬ (NT.RegularElement = NT.SvelteOptionsElement) := by decide
    have e2 : ¬ (NT.RegularElement = NT.SpecialElement) := by decide
    have e3 : ¬ (NT.RegularElement = NT.ComponentElement) := by decide
    have e4 : ¬ (NT.RegularElement = NT.RegularElementOmittedEnd) := by decide
    simp only [e1, e2, e3, e4, dite_false, ite_false]
    exact tagged_g E IH hz hN (by decide) (by decide) _ (fun _ => rfl) _ _
  · have e1 : ¬ (NT.RegularElementOmittedEnd = NT.SvelteOptionsElement) := by decide
    have e2 : ¬ (NT.RegularElementOmittedEnd = NT.SpecialElement) := by decide
    have e3 : ¬ (NT.RegularElementOmittedEnd = NT.ComponentElement) := by decide
    simp only [e1, e2, e3, dite_false, ite_false, dite_true]
    have hx := needK h₁ h₂ [.nt NT.StartTag] (by decide) hk
    have hattr := startTag_g E hx (need h₁ [.nt NT.StartTag] (by decide)).2.2
      (child_ok h₁ (need h₁ [.nt NT.StartTag] (by decide)).2.1)
      (child_ok h₂ (need h₂ [.nt NT.StartTag] (by decide)).2.1)
    have hm := needK h₁ h₂ [.nt NT.ElementName] (by decide) hk
    have hname := (hm.h.text_of E.toInputs (need h₁ [.nt NT.ElementName] (by decide)).2.2).textOf
    have hns := hm.span E (need h₁ [.nt NT.ElementName] (by decide)).2.2 (by decide +kernel)
    have hc := content_g E IH hz hk h₁ h₂
    simp only [gElement, hattr, hc, hname, hns, hN.esp E (by decide +kernel) (by decide)]

/-! ## Blocks -/

/-- The fragment of an `{:else}` clause (sec-if-block-syntax, sec-each-block-syntax). -/
theorem elseFragment_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gNodes m₁ (elseFragment C₁ t₁ h₁) = gNodes m₂ (elseFragment C₂ t₂ h₂) := by
  rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
  · rw [elseFragment, elseFragment]
    rcases pickqK [.nt NT.Fragment] hk with ⟨h1, h2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
    · simp only [h1, h2, gNodes]
    · simp only [h1, h2]
      exact IH _ _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) h3 _ _
  · rw [elseFragment, elseFragment]; rfl

/-- The span of a branch or an opening tag: up to the end of its fragment (sec-if-block-syntax). -/
theorem Q.toEnd (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest} {f₁ f₂ : PNode}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hf : K C₁.S X₁ C₂.S X₂ F₁ F₂ n f₁ f₂)
    (hl : [Label.nt NT.Fragment].contains f₁.label = true)
    (hs : (fc (bodyOf n) false && enT n (.nt NT.Fragment)) = true) :
    gSpan m₁ ⟨i₁, f₁.stop⟩ = gSpan m₂ ⟨i₂, f₂.stop⟩ := by
  rw [Bool.and_eq_true] at hs
  exact E.agree.span (h.s E hs.1) (hf.e E (K.tab hl (by simpa using hs.2)))

/-- The branches of an if block after the first (sec-if-block-syntax). -/
theorem ifAlternate_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k) :
    ∀ (m : Nat) {p : Nat} {t₁ t₂ : PNode}, sizeOf t₁ ≤ m → sizeOf t₁ ≤ k → K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂ →
      ∀ (h₁ : Ok t₁) (h₂ : Ok t₂),
      gBranches m₁ (ifAlternate C₁ t₁ h₁).1 = gBranches m₂ (ifAlternate C₂ t₂ h₂).1 ∧
        gOptNodes m₁ (ifAlternate C₁ t₁ h₁).2 = gOptNodes m₂ (ifAlternate C₂ t₂ h₂).2 := by
  intro m
  induction m with
  | zero =>
    intro p t₁ t₂ h; exfalso; cases t₁ <;> simp at h
  | succ m ih =>
    intro p t₁ t₂ hm hz h h₁ h₂
    rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
      ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
    · rw [ifAlternate, ifAlternate]
      by_cases hn : n = NT.IfBlockAlternate
      · subst hn
        simp only [dite_true]
        have hx := needK h₁ h₂ [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide) hk
        generalize need h₁ [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide) = r₁ at hx ⊢
        generalize need h₂ [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide) = r₂ at hx ⊢
        obtain ⟨r₁, u₁, l₁⟩ := r₁
        obtain ⟨r₂, u₂, l₂⟩ := r₂
        dsimp only at hx ⊢
        obtain ⟨n, a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hN', hn', hk'⟩ := hx.node E l₁ (by simp)
        have z1 := size_child (n := NT.IfBlockAlternate) (i := i₁) (j := j₁) u₁
        simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn'
        rcases hn' with rfl | rfl
        · simp only [dite_true]
          have he := needJs E (child_ok h₁ u₁) (child_ok h₂ u₂) .expression (by decide) hk'
            .expression
          have hf := needK (child_ok h₁ u₁) (child_ok h₂ u₂) [.nt NT.Fragment] (by decide) hk'
          generalize need (child_ok h₁ u₁) [.nt NT.Fragment] _ = f₁ at hf ⊢
          generalize need (child_ok h₂ u₂) [.nt NT.Fragment] _ = f₂ at hf ⊢
          obtain ⟨f₁, u₁', l₁'⟩ := f₁
          obtain ⟨f₂, u₂', l₂'⟩ := f₂
          dsimp only at hf ⊢
          have hsp := hN'.toEnd E hf l₁' (by decide +kernel)
          have z2 := size_child (n := NT.IfBlockElseIf) (i := a₁) (j := b₁) u₁'
          have hb := IH _ f₁ f₂ (by omega) hf (child_ok (child_ok h₁ u₁) u₁')
            (child_ok (child_ok h₂ u₂) u₂')
          rcases pickqK [.nt NT.IfBlockAlternate] hk' with ⟨g1, g2⟩ |
            ⟨⟨r₁, u₁'', l₁''⟩, ⟨r₂, u₂'', l₂''⟩, g1, g2, g3⟩
          · simp only [g1, g2, gBranches, gBranch, he, hb, hsp, gOptNodes, and_self]
          · have z3 := size_child (n := NT.IfBlockElseIf) (i := a₁) (j := b₁) u₁''
            obtain ⟨i1, i2⟩ := ih (t₁ := r₁) (t₂ := r₂) (by omega) (by omega) g3
              (child_ok (child_ok h₁ u₁) u₁'') (child_ok (child_ok h₂ u₂) u₂'')
            simp only [g1, g2, gBranches, gBranch, he, hb, hsp, i1, i2, and_self]
        · have hne : ¬ (NT.IfBlockElse = NT.IfBlockElseIf) := by decide
          simp only [hne, dite_false, gBranches, gOptNodes, true_and]
          rw [elseFragment_g E IH (by omega) hx _ _]
      · simp only [hn, dite_false, gBranches, gOptNodes, and_self]
    · rw [ifAlternate, ifAlternate]
      exact ⟨rfl, rfl⟩

/-- An optional pattern in a node of its own (sec-await-block-syntax, sec-each-block-syntax). -/
theorem inner_ext_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {cs₁ cs₂ : Forest}
    (hk : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (n : Nat) (x : External) (k : JsKind)
    (hk' : k ≠ .program := by decide) (hx : x ≠ .program := by decide)
    (hx' : x ≠ .snippetParameters := by decide) :
    ((pick? [.nt n] cs₁).bind fun c => (pick? [.ext x] c.1.children).map (C₁.jsOf k ·.1)).map (gJs m₁) =
      ((pick? [.nt n] cs₂).bind fun c => (pick? [.ext x] c.1.children).map (C₂.jsOf k ·.1)).map (gJs m₂) := by
  rcases pickqK [.nt n] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.bind_some]
    rcases pickqK [.ext x] (h3.children E r₁.2.2) with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Option.map_some, h3.jsx E r₁.2.2 k hk' hx hx']

/-- A `{:then}` or `{:catch}` clause (sec-await-block-syntax). -/
theorem awaitClause_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.AwaitBlockThen, .nt NT.AwaitBlockCatch].contains t₁.label = true)
    (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gClause m₁ (awaitClause C₁ t₁ h₁) = gClause m₂ (awaitClause C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
    rcases hn with rfl | rfl <;> exact hN.sp E (by decide +kernel)
  have hp := inner_ext_g E hk NT.AwaitBlockClauseValue .pattern .pattern
  rw [awaitClause, awaitClause]
  rcases pickqK [.nt NT.Fragment] hk with ⟨h1, h2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
  · simp only [h1, h2, gClause, hp, hsp, gNodes]
  · simp only [h1, h2, gClause, hp, hsp]
    rw [IH _ _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) h3 _ _]

/-- The rest of an await block (sec-await-block-syntax). -/
theorem awaitRest_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.AwaitBlockRest].contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂)
    {e₁ e₂ : Js} (he : gJs m₁ e₁ = gJs m₂ e₂) {i₁ j₁ i₂ j₂ : Nat}
    (hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩) :
    gNode m₁ (awaitRest C₁ e₁ i₁ j₁ t₁ h₁) = gNode m₂ (awaitRest C₂ e₂ i₂ j₂ t₂ h₂) := by
  obtain ⟨n, a₁, b₁, c₁, a₂, b₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.AwaitBlockRest := by simpa using hn
  subst hn
  rw [awaitRest, awaitRest]
  simp only [dite_true]
  obtain ⟨s1, s2⟩ := await_rel E.toInputs hN.n
  have hp := inner_ext_g E hk NT.AwaitBlockInlineValue .pattern .pattern
  have hf := needK h₁ h₂ [.nt NT.Fragment] (by decide) hk
  generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
  generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
  obtain ⟨f₁, u₁, l₁⟩ := f₁
  obtain ⟨f₂, u₂, l₂⟩ := f₂
  dsimp only at hf ⊢
  have ho := hN.toEnd E hf l₁ (by decide +kernel)
  have hb := IH _ f₁ f₂ (Nat.lt_of_lt_of_le (size_child u₁) hz) hf (child_ok h₁ u₁) (child_ok h₂ u₂)
  have clause : ∀ {r₁ r₂ : PNode} (u₁ : r₁ ∈ hideL c₁) (u₂ : r₂ ∈ hideL c₂),
      K C₁.S X₁ C₂.S X₂ F₁ F₂ NT.AwaitBlockRest r₁ r₂ →
      [Label.nt NT.AwaitBlockThen, .nt NT.AwaitBlockCatch].contains r₁.label = true →
        gClause m₁ (awaitClause C₁ r₁ (child_ok h₁ u₁)) =
        gClause m₂ (awaitClause C₂ r₂ (child_ok h₂ u₂)) := fun u₁ u₂ h3 hl =>
    awaitClause_g E IH (Nat.le_trans (Nat.le_of_lt (size_child u₁)) hz) h3 hl _ _
  rw [s1, s2]
  rcases pickqK [.nt NT.AwaitBlockThen] hk with ⟨h1, h2⟩ | ⟨⟨r₁, n₁, l₁⟩, ⟨r₂, n₂, l₂⟩, h1, h2, h3⟩
    <;> rcases pickqK [.nt NT.AwaitBlockCatch] hk with ⟨g1, g2⟩ |
      ⟨⟨q₁, o₁, k₁⟩, ⟨q₂, o₂, k₂⟩, g1, g2, g3⟩
  · simp only [h1, h2, g1, g2]
    split
    · simp only [gNode, gAwait, he, gOptClause, gClause, gOptNodes, hp, hb, ho, hsp]
    split <;> simp only [gNode, gAwait, he, gOptClause, gClause, gOptNodes, hp, hb, ho, hsp]
  · have hc := clause o₁ o₂ g3 (by simp only [List.contains_iff_mem] at k₁ ⊢; exact .tail _ k₁)
    simp only [h1, h2, g1, g2]
    split
    · simp only [gNode, gAwait, he, gOptClause, hc, gOptNodes, hsp]
      simp only [gClause, hp, hb, ho]
    split
    · simp only [gNode, gAwait, he, gOptClause, gClause, gOptNodes, hp, hb, ho, hsp]
    · simp only [gNode, gAwait, he, gOptClause, hc, gOptNodes, hb, hsp]
  · have ht := clause n₁ n₂ h3 (by simp only [List.contains_iff_mem, List.mem_singleton] at l₁ ⊢; rw [l₁]; simp)
    simp only [h1, h2, g1, g2]
    split
    · simp only [gNode, gAwait, he, gOptClause, gClause, gOptNodes, hp, hb, ho, hsp]
    split
    · simp only [gNode, gAwait, he, gOptClause, ht, gOptNodes, hsp]
      simp only [gClause, hp, hb, ho]
    · simp only [gNode, gAwait, he, gOptClause, ht, gOptNodes, hb, hsp]
  · have ht := clause n₁ n₂ h3 (by simp only [List.contains_iff_mem, List.mem_singleton] at l₁ ⊢; rw [l₁]; simp)
    have hc := clause o₁ o₂ g3 (by simp only [List.contains_iff_mem] at k₁ ⊢; exact .tail _ k₁)
    simp only [h1, h2, g1, g2]
    split
    · simp only [gNode, gAwait, he, gOptClause, hc, gOptNodes, hsp]
      simp only [gClause, hp, hb, ho]
    split
    · simp only [gNode, gAwait, he, gOptClause, ht, gOptNodes, hsp]
      simp only [gClause, hp, hb, ho]
    · simp only [gNode, gAwait, he, gOptClause, ht, hc, gOptNodes, hb, hsp]

/-- **The blocks have corresponding positions** (sec-blocks-syntax). -/
theorem block_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : blockAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gNode m₁ (block C₁ t₁ h₁) = gNode m₂ (block C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [blockAlts])
  simp only [blockAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have size₁ : ∀ {c}, c ∈ hideL c₁ → sizeOf c < k := fun hm =>
    Nat.lt_of_lt_of_le (size_child hm) hz
  have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> exact hN.sp E (by decide +kernel)
  rw [block, block]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · simp only [dite_true]
    have he := needJs E h₁ h₂ .expression (by decide) hk .expression
    have hf := needK h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have ho := hN.toEnd E hf l₁ (by decide +kernel)
    have hb := IH _ f₁ f₂ (size₁ u₁) hf (child_ok h₁ u₁) (child_ok h₂ u₂)
    rcases pickqK [.nt NT.IfBlockAlternate] hk with ⟨g1, g2⟩ |
      ⟨⟨r₁, u₁', l₁'⟩, ⟨r₂, u₂', l₂'⟩, g1, g2, g3⟩
    · simp only [g1, g2, gNode, gIf, gBranches, gBranch, he, hb, ho, hsp, gOptNodes]
    · obtain ⟨a1, a2⟩ := ifAlternate_g E IH k (Nat.le_of_lt (size₁ u₁')) (Nat.le_of_lt (size₁ u₁'))
        g3 (child_ok h₁ u₁') (child_ok h₂ u₂')
      simp only [g1, g2, gNode, gIf, gBranches, gBranch, he, hb, ho, hsp, a1, a2]
  · have hne : ¬ (NT.EachBlock = NT.IfBlock) := by decide
    simp only [hne, dite_false, dite_true]
    have he := needJs E h₁ h₂ .eachBlockExpression (by decide) hk .expression
    have hf := needK h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH _ f₁ f₂ (size₁ u₁) hf (child_ok h₁ u₁) (child_ok h₂ u₂)
    have hc := inner_ext_g E hk NT.EachBlockContext .pattern .pattern
    have hkey := inner_ext_g E hk NT.EachBlockKey .expression .expression
    have hi : ((pick? [.nt NT.EachBlockIndex] (hideL c₁)).bind fun c =>
          (pick? [.nt NT.Identifier] c.1.children).map (C₁.identOf ·.1)).map (gIdent m₁) =
        ((pick? [.nt NT.EachBlockIndex] (hideL c₂)).bind fun c =>
          (pick? [.nt NT.Identifier] c.1.children).map (C₂.identOf ·.1)).map (gIdent m₂) := by
      rcases pickqK [.nt NT.EachBlockIndex] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [Option.bind_some]
        rcases pickqK [.nt NT.Identifier] (h3.children E r₁.2.2) with ⟨h1, h2⟩ |
          ⟨r₁, r₂, h1, h2, h3⟩
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          simp only [Option.map_some, h3.ident E r₁.2.2]
    rcases pickqK [.nt NT.EachBlockElse] hk with ⟨g1, g2⟩ |
      ⟨⟨r₁, u₁', l₁'⟩, ⟨r₂, u₂', l₂'⟩, g1, g2, g3⟩
    · simp only [g1, g2, gNode, gEach, he, hb, hc, hkey, hi, hsp, gOptNodes]
    · have hf := elseFragment_g E IH (Nat.le_of_lt (size₁ u₁')) g3 (child_ok h₁ u₁')
        (child_ok h₂ u₂')
      simp only [g1, g2, gNode, gEach, he, hb, hc, hkey, hi, hsp, gOptNodes, hf]
  · have e1 : ¬ (NT.AwaitBlock = NT.IfBlock) := by decide
    have e2 : ¬ (NT.AwaitBlock = NT.EachBlock) := by decide
    have e3 : ¬ (NT.AwaitBlock = NT.KeyBlock) := by decide
    have e4 : ¬ (NT.AwaitBlock = NT.SnippetBlock) := by decide
    simp only [e1, e2, e3, e4, dite_false, dite_true]
    have he := needJs E h₁ h₂ .expression (by decide) hk .expression
    have hf := needK h₁ h₂ [.nt NT.AwaitBlockRest] (by decide) hk
    generalize need h₁ [.nt NT.AwaitBlockRest] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.AwaitBlockRest] _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    exact awaitRest_g E IH (Nat.le_of_lt (size₁ u₁)) hf l₁ _ _ he hsp
  · have e1 : ¬ (NT.KeyBlock = NT.IfBlock) := by decide
    have e2 : ¬ (NT.KeyBlock = NT.EachBlock) := by decide
    simp only [e1, e2, dite_false, dite_true]
    have he := needJs E h₁ h₂ .expression (by decide) hk .expression
    have hf := needK h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH _ f₁ f₂ (size₁ u₁) hf (child_ok h₁ u₁) (child_ok h₂ u₂)
    simp only [gNode, gKey, he, hb, hsp]
  · have e1 : ¬ (NT.SnippetBlock = NT.IfBlock) := by decide
    have e2 : ¬ (NT.SnippetBlock = NT.EachBlock) := by decide
    have e3 : ¬ (NT.SnippetBlock = NT.KeyBlock) := by decide
    simp only [e1, e2, e3, dite_false, dite_true]
    have hnm := (needK h₁ h₂ [.nt NT.Identifier] (by decide) hk).ident E
      (need h₁ [.nt NT.Identifier] (by decide)).2.2
    have hp := params_g E (needK h₁ h₂ [.ext .snippetParameters] (by decide) hk)
      (need h₁ [.ext .snippetParameters] (by decide)).2.2 (by decide +kernel)
    have hf := needK h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH _ f₁ f₂ (size₁ u₁) hf (child_ok h₁ u₁) (child_ok h₂ u₂)
    simp only [gNode, gSnippet, hnm, hb, hsp]
    have := congrArg (fun x : Option String × Js => Node.snippetBlock
      { name := gIdent m₂ (C₂.identOf (need h₂ [.nt NT.Identifier] (by decide)).1),
        typeParameters := x.1, parameters := x.2,
        body := gNodes m₂ (nodes C₂ f₂ (child_ok h₂ u₂)), span := gSpan m₂ ⟨i₂, j₂⟩ })
      (Prod.ext (x := ((paramsOf C₁ (need h₁ [.ext .snippetParameters] (by decide)).1).1,
        gJs m₁ (paramsOf C₁ (need h₁ [.ext .snippetParameters] (by decide)).1).2))
        (y := ((paramsOf C₂ (need h₂ [.ext .snippetParameters] (by decide)).1).1,
        gJs m₂ (paramsOf C₂ (need h₂ [.ext .snippetParameters] (by decide)).1).2)) hp.1 hp.2)
    exact this

/-! ## Fragments -/

/-- A special tag (sec-special-tags-syntax). -/
theorem specialTag_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : specialTagAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gNode m₁ (specialTag C₁ t₁ h₁) = gNode m₂ (specialTag C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [specialTagAlts])
  simp only [specialTagAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> exact hN.sp E (by decide +kernel)
  unfold specialTag
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · simp only [dite_true, gNode, needJs E h₁ h₂ .expression (by decide) hk .expression, hsp]
  · have e1 : ¬ (NT.RenderTag = NT.HtmlTag) := by decide
    simp only [e1, dite_false, dite_true, gNode, needJs E h₁ h₂ .expression (by decide) hk .expression, hsp]
  · have e1 : ¬ (NT.ConstTag = NT.HtmlTag) := by decide
    have e2 : ¬ (NT.ConstTag = NT.RenderTag) := by decide
    simp only [e1, e2, dite_false, dite_true, gNode, hsp,
      needJs E h₁ h₂ .expression (by decide) hk .expression, needJs E h₁ h₂ .pattern (by decide) hk .pattern]
  · have e1 : ¬ (NT.DebugTag = NT.HtmlTag) := by decide
    have e2 : ¬ (NT.DebugTag = NT.RenderTag) := by decide
    have e3 : ¬ (NT.DebugTag = NT.ConstTag) := by decide
    have e4 : ¬ (NT.DebugTag = NT.DeclarationTag) := by decide
    simp only [e1, e2, e3, e4, dite_false, gNode, hsp]
    rcases pickqK [.ext .expression] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Option.map_some, h3.jsx E r₁.2.2 .expression]
  · have e1 : ¬ (NT.DeclarationTag = NT.HtmlTag) := by decide
    have e2 : ¬ (NT.DeclarationTag = NT.RenderTag) := by decide
    have e3 : ¬ (NT.DeclarationTag = NT.ConstTag) := by decide
    simp only [e1, e2, e3, dite_false, dite_true, gNode, hsp,
      needJs E h₁ h₂ .lexicalDeclaration (by decide) hk .declaration]

/-- The alternatives of `Node` (sec-fragments-syntax). -/
theorem inner_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : nodeAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gNode m₁ (inner C₁ t₁ h₁) = gNode m₂ (inner C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [nodeAlts])
  simp only [nodeAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have size₁ : ∀ {c}, c ∈ hideL c₁ → sizeOf c ≤ k := fun hm =>
    Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child hm) hz)
  rw [inner, inner]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht := h.h.text E.toInputs (by intro n hn; cases hn; decide)
    have hs : C₁.str i₁ j₁ = C₂.str i₂ j₂ := ht.textOf
    have hd : C₁.decoded false i₁ j₁ = C₂.decoded false i₂ j₂ := by
      show cpsToString (decodeCharRefs C₁.refs false (slice C₁.S i₁ j₁)) =
        cpsToString (decodeCharRefs C₂.refs false (slice C₂.S i₂ j₂))
      rw [E.refs, show slice C₁.S i₁ j₁ = slice C₂.S i₂ j₂ from ht.text]
    simp only [ite_true, gNode, hs, hd, hN.sp E (by decide +kernel)]
  · have ht := h.h.text E.toInputs (by intro n hn; cases hn; decide)
    have hs : C₁.str (i₁ + 4) (j₁ - 3) = C₂.str (i₂ + 4) (j₂ - 3) := congrArg cpsToString (ht.part 4 3)
    have e1 : ¬ (NT.Comment = NT.Text) := by decide
    simp only [e1, ite_false, ite_true, gNode, hs, hN.sp E (by decide +kernel)]
  · have e1 : ¬ (NT.Element = NT.Text) := by decide
    have e2 : ¬ (NT.Element = NT.Comment) := by decide
    have e3 : ¬ (NT.Element = NT.ExpressionTag) := by decide
    simp only [e1, e2, e3, ite_false, dite_false, dite_true]
    have hf := needK h₁ h₂ (elementAlts.take 4) (by decide) hk
    generalize need h₁ (elementAlts.take 4) _ = f₁ at hf ⊢
    generalize need h₂ (elementAlts.take 4) _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have l₁' : elementAlts.contains f₁.label = true := by
      rw [List.contains_iff_mem] at l₁ ⊢; exact List.mem_of_mem_take l₁
    simp only [gNode, element_g E IH (size₁ u₁) hf l₁' (child_ok h₁ u₁) (child_ok h₂ u₂)]
  · have e1 : ¬ (NT.Block = NT.Text) := by decide
    have e2 : ¬ (NT.Block = NT.Comment) := by decide
    have e3 : ¬ (NT.Block = NT.ExpressionTag) := by decide
    have e4 : ¬ (NT.Block = NT.Element) := by decide
    have e5 : ¬ (NT.Block = NT.SpecialTag) := by decide
    simp only [e1, e2, e3, e4, e5, ite_false, dite_false, dite_true]
    have hf := needK h₁ h₂ blockAlts (by decide) hk
    generalize need h₁ blockAlts _ = f₁ at hf ⊢
    generalize need h₂ blockAlts _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    exact block_g E IH (size₁ u₁) hf l₁ (child_ok h₁ u₁) (child_ok h₂ u₂)
  · have e1 : ¬ (NT.SpecialTag = NT.Text) := by decide
    have e2 : ¬ (NT.SpecialTag = NT.Comment) := by decide
    have e3 : ¬ (NT.SpecialTag = NT.ExpressionTag) := by decide
    have e4 : ¬ (NT.SpecialTag = NT.Element) := by decide
    simp only [e1, e2, e3, e4, ite_false, dite_false, dite_true]
    have hf := needK h₁ h₂ specialTagAlts (by decide) hk
    generalize need h₁ specialTagAlts _ = f₁ at hf ⊢
    generalize need h₂ specialTagAlts _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    exact specialTag_g E hf l₁ (child_ok h₁ u₁) (child_ok h₂ u₂)
  · have e1 : ¬ (NT.ExpressionTag = NT.Text) := by decide
    have e2 : ¬ (NT.ExpressionTag = NT.Comment) := by decide
    simp only [e1, e2, ite_false, dite_true, gNode, needJs E h₁ h₂ .expression (by decide) hk .expression,
      hN.sp E (by decide +kernel)]

/-- **A node of a fragment has corresponding positions** (sec-fragments-syntax). -/
theorem node_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {k : Nat} (IH : Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.Node, .nt NT.RegularElementOmittedEnd].contains t₁.label = true)
    (h₁ : Ok t₁) (h₂ : Ok t₂) : gNode m₁ (node C₁ t₁ h₁) = gNode m₂ (node C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rw [node, node]
  rcases hn with rfl | rfl
  · simp only [dite_true]
    have hf := needK h₁ h₂ nodeAlts (by decide) hk
    generalize need h₁ nodeAlts _ = f₁ at hf ⊢
    generalize need h₂ nodeAlts _ = f₂ at hf ⊢
    obtain ⟨f₁, u₁, l₁⟩ := f₁
    obtain ⟨f₂, u₂, l₂⟩ := f₂
    exact inner_g E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child u₁) hz)) hf l₁
      (child_ok h₁ u₁) (child_ok h₂ u₂)
  · have e1 : ¬ (NT.RegularElementOmittedEnd = NT.Node) := by decide
    have hl' : elementAlts.contains (.nt NT.RegularElementOmittedEnd) = true := by decide
    simp only [e1, dite_false, gNode, element_g E IH hz h hl' h₁ h₂]

/-- **The nodes of a fragment have corresponding positions** (sec-fragments-syntax), for every
    size of the parse tree. -/
theorem nodes_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) : ∀ k, Below C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ k := by
  intro k
  induction k with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro p t₁ t₂ hz h h₁ h₂
    rcases h.cases E with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hk⟩ |
      ⟨x, a₁, b₁, a₂, b₂, rfl, rfl⟩
    · rw [nodes, nodes, gNodes_map, gNodes_map, List.map_map, List.map_map]
      refine (picksK [.nt NT.Node, .nt NT.RegularElementOmittedEnd] hk).attach_map ?_
      rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
      exact node_g E ih (show sizeOf a ≤ k by
        have := size_child (n := n) (i := i₁) (j := j₁) ha; omega) hab hl _ _
    · rw [nodes, nodes]; rfl

end

end SvelteSyntax.Pkg00Front16
