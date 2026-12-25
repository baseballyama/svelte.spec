/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the fragments, elements and blocks of two
  source texts with the same skeleton are the same up to positions (notation.ws.in-tags,
  notation.ws.optional, notation.ws.line-terminators-in-tags).
-/
import SvelteSyntax.Pkg00Front03Tags

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- The nodes of corresponding fragments whose tree is smaller than `k` are the same up to
    positions (sec-fragments-syntax): the hypothesis of the induction on the size of the parse
    tree. -/
def NodesBelow (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (k : Nat) : Prop :=
  ∀ t₁ t₂, sizeOf t₁ < k → H C₁.S X₁ C₂.S X₂ t₁ t₂ → ∀ (h₁ : Ok t₁) (h₂ : Ok t₂),
    eNodes (nodes C₁ t₁ h₁) = eNodes (nodes C₂ t₂ h₂)

/-- The content of an element (sec-elements-syntax). -/
theorem content_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest} (hz : sizeOf (PNode.node n i₁ j₁ cs₁) ≤ k)
    (hk : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (h₁ : Ok (.node n i₁ j₁ cs₁))
    (h₂ : Ok (.node n i₂ j₂ cs₂)) :
    eNodes (content C₁ (.node n i₁ j₁ cs₁) h₁) = eNodes (content C₂ (.node n i₂ j₂ cs₂) h₂) := by
  rw [content, content]
  rcases pickq_rel contentAlts hk with ⟨h1, h2⟩ | ⟨⟨r₁, m₁, l₁⟩, ⟨r₂, m₂, l₂⟩, h1, h2, h3⟩
  · simp only [h1, h2]
    rcases pickq_rel [.nt NT.RegularElementTextareaContent] hk with ⟨h1, h2⟩ |
      ⟨⟨r₁, m₁, l₁⟩, ⟨r₂, m₂, l₂⟩, h1, h2, h3⟩
    · simp only [h1, h2]
    · simp only [h1, h2]
      exact textarea_rel E h3 l₁ _ _
  · simp only [h1, h2]
    exact IH _ _ (Nat.lt_of_lt_of_le (size_child m₁) hz) h3 _ _

/-- An element written with a start tag (sec-elements-syntax, sec-component-elements-syntax,
    sec-special-elements-syntax-grammar). -/
theorem tagged_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest} (hz : sizeOf (PNode.node n i₁ j₁ (hideL c₁)) ≤ k)
    (hN : N C₁.S X₁ C₂.S X₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hn : n ∈ tagNts) (form : ElementForm)
    (hf : form = .regular → n = NT.RegularElement) (h₁ : Ok (.node n i₁ j₁ (hideL c₁)))
    (h₂ : Ok (.node n i₂ j₂ (hideL c₂))) :
    eElement (tagged C₁ (.node n i₁ j₁ (hideL c₁)) h₁ form) =
      eElement (tagged C₂ (.node n i₂ j₂ (hideL c₂)) h₂ form) := by
  have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
  have hc := content_rel E IH hz hk h₁ h₂
  rw [tagged, tagged]
  rcases pickq_rel [.nt NT.ElementName] hk with ⟨h1, h2⟩ | ⟨m₁, m₂, h1, h2, h3⟩
  · simp only [h1, h2]; rfl
  rcases pickq_rel [.nt NT.StartTag] hk with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
  · simp only [h1, h2, g1, g2]; rfl
  have hs := selfClosing_rel E hN hn g1 g2
  have hname := (h3.text_of E m₁.2.2).textOf
  have hattr := startTag_rel E g3 (child_ok h₁ r₁.2.1) (child_ok h₂ r₂.2.1)
  have hend : (pick? [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] (hideL c₁)).isSome =
      (pick? [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] (hideL c₂)).isSome := by
    rcases pickq_rel [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] hk with ⟨e1, e2⟩ |
      ⟨_, _, e1, e2, _⟩ <;> rw [e1, e2] <;> rfl
  simp only [h1, h2, g1, g2, hs, hname, hend]
  split
  · simp only [eElement, hattr, eNodes]
  split
  · simp only [eElement, hattr, eNodes]
  split
  · rename_i hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
    have hn' : n = NT.RegularElement := by
      apply hf
      cases form with
      | regular => rfl
      | _ => first | (exact absurd hr.1 (by decide)) | (cases hr.1)
    subst hn'
    have := raw_rel E hN g1 g2 h1 (by rw [hname]; exact hr.2)
      ((C₂.textOf m₂.1).length + 3)
    simp only [eElement, hattr, eNodes, eNode, this]
  · simp only [eElement, hattr, hc]

/-- The alternatives of `Element`, and an element with an omitted end tag (sec-elements-syntax,
    sec-svelte-options-syntax, sec-implicitly-closed-elements). -/
theorem element_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : elementAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eElement (element C₁ t₁ h₁) = eElement (element C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [elementAlts])
  simp only [elementAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rw [element, element]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have g1 := pick_eq [.nt NT.StartTag] (req_has h₁ (ls := [.nt NT.StartTag]) (by decide))
    have g2 := pick_eq [.nt NT.StartTag] (req_has h₂ (ls := [.nt NT.StartTag]) (by decide))
    have hs := selfClosing_rel E hN (by decide) g1 g2
    have hx := need_rel h₁ h₂ [.nt NT.StartTag] (by decide) hk
    have hattr := startTag_rel E hx (child_ok h₁ (need h₁ [.nt NT.StartTag] (by decide)).2.1)
      (child_ok h₂ (need h₂ [.nt NT.StartTag] (by decide)).2.1)
    have hc := content_rel E IH hz hk h₁ h₂
    simp only [dite_true, eElement, hattr, hc]
    have hs' : C₁.startsWith (need h₁ [.nt NT.StartTag] (by decide)).1.stop "/>" =
      C₂.startsWith (need h₂ [.nt NT.StartTag] (by decide)).1.stop "/>" := hs
    simp only [hs']
  · have hne : ¬ (NT.SpecialElement = NT.SvelteOptionsElement) := by decide
    simp only [hne, dite_false, dite_true]
    have hx := need_rel h₁ h₂ specialAlts (by decide) hk
    generalize need h₁ specialAlts (by decide) = r₁ at hx ⊢
    generalize need h₂ specialAlts (by decide) = r₂ at hx ⊢
    obtain ⟨r₁, m₁, l₁⟩ := r₁
    obtain ⟨r₂, m₂, l₂⟩ := r₂
    dsimp only at hx ⊢
    obtain ⟨n, a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hN', hn', hk'⟩ :=
      hx.node E l₁ (by simp [specialAlts])
    have hmem : n ∈ [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody,
        NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf,
        NT.SvelteFragment, NT.SpecialElementUnknown] := by
      simpa [specialAlts] using hn'
    have hreq : [Label.nt NT.SpecialElementTag] ∈ reqs n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)
    simp only [hmem, dite_true]
    have hx := need_rel (child_ok h₁ m₁) (child_ok h₂ m₂) [.nt NT.SpecialElementTag] hreq hk'
    generalize need (child_ok h₁ m₁) [.nt NT.SpecialElementTag] _ = r₁ at hx ⊢
    generalize need (child_ok h₂ m₂) [.nt NT.SpecialElementTag] _ = r₂ at hx ⊢
    obtain ⟨r₁, m₁', l₁'⟩ := r₁
    obtain ⟨r₂, m₂', l₂'⟩ := r₂
    dsimp only at hx ⊢
    obtain ⟨n', a₁', b₁', d₁', a₂', b₂', d₂', rfl, rfl, hN'', hn'', -⟩ :=
      hx.node E l₁' (by simp)
    have hn'' : n' = NT.SpecialElementTag := by simpa using hn''
    subst hn''
    exact tagged_rel E IH (Nat.le_trans (Nat.le_of_lt (size_child m₁'))
      (Nat.le_trans (Nat.le_of_lt (size_child m₁)) hz)) hN'' (by decide) _ (by simp) _ _
  · have e1 : ¬ (NT.ComponentElement = NT.SvelteOptionsElement) := by decide
    have e2 : ¬ (NT.ComponentElement = NT.SpecialElement) := by decide
    simp only [e1, e2, dite_false, ite_true]
    exact tagged_rel E IH hz hN (by decide) _ (by simp) _ _
  · have e1 : ¬ (NT.RegularElement = NT.SvelteOptionsElement) := by decide
    have e2 : ¬ (NT.RegularElement = NT.SpecialElement) := by decide
    have e3 : ¬ (NT.RegularElement = NT.ComponentElement) := by decide
    have e4 : ¬ (NT.RegularElement = NT.RegularElementOmittedEnd) := by decide
    simp only [e1, e2, e3, e4, dite_false, ite_false]
    exact tagged_rel E IH hz hN (by decide) _ (fun _ => rfl) _ _
  · have e1 : ¬ (NT.RegularElementOmittedEnd = NT.SvelteOptionsElement) := by decide
    have e2 : ¬ (NT.RegularElementOmittedEnd = NT.SpecialElement) := by decide
    have e3 : ¬ (NT.RegularElementOmittedEnd = NT.ComponentElement) := by decide
    simp only [e1, e2, e3, dite_false, ite_false, dite_true]
    have hx := need_rel h₁ h₂ [.nt NT.StartTag] (by decide) hk
    have hattr := startTag_rel E hx (child_ok h₁ (need h₁ [.nt NT.StartTag] (by decide)).2.1)
      (child_ok h₂ (need h₂ [.nt NT.StartTag] (by decide)).2.1)
    have hm := need_rel h₁ h₂ [.nt NT.ElementName] (by decide) hk
    have hname := (hm.text_of E (need h₁ [.nt NT.ElementName] (by decide)).2.2).textOf
    have hc := content_rel E IH hz hk h₁ h₂
    simp only [eElement, hattr, hc, hname]

/-! ## Blocks -/

/-- The fragment of an `{:else}` clause (sec-if-block-syntax, sec-each-block-syntax). -/
theorem elseFragment_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eNodes (elseFragment C₁ t₁ h₁) = eNodes (elseFragment C₂ t₂ h₂) := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
    rw [elseFragment, elseFragment]
    rcases pickq_rel [.nt NT.Fragment] hk with ⟨h1, h2⟩ | ⟨⟨r₁, m₁, l₁⟩, ⟨r₂, m₂, l₂⟩, h1, h2, h3⟩
    · simp only [h1, h2]
    · simp only [h1, h2]
      exact IH _ _ (Nat.lt_of_lt_of_le (size_child m₁) hz) h3 _ _
  · rw [elseFragment, elseFragment]

/-- The expression that a production requires is the same up to its position
    (sec-grammar-notation-abstract-syntax). -/
theorem needExt_rel (E : Inputs C₁ X₁ C₂ X₂) {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest}
    (h₁ : Ok (.node n i₁ j₁ cs₁)) (h₂ : Ok (.node n i₂ j₂ cs₂)) (x : External)
    (hr : [Label.ext x] ∈ reqs n) (hk : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (k : JsKind) :
    eJs (C₁.jsOf k (need h₁ [.ext x] hr).1) = eJs (C₂.jsOf k (need h₂ [.ext x] hr).1) :=
  ((need_rel h₁ h₂ [.ext x] hr hk).text_of E (need h₁ [.ext x] hr).2.2 rfl).js k

/-- The branches of an if block after the first (sec-if-block-syntax). -/
theorem ifAlternate_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k) :
    ∀ (m : Nat) {t₁ t₂ : PNode}, sizeOf t₁ ≤ m → sizeOf t₁ ≤ k → H C₁.S X₁ C₂.S X₂ t₁ t₂ →
      ∀ (h₁ : Ok t₁) (h₂ : Ok t₂),
      eBranches (ifAlternate C₁ t₁ h₁).1 = eBranches (ifAlternate C₂ t₂ h₂).1 ∧
        eOptNodes (ifAlternate C₁ t₁ h₁).2 = eOptNodes (ifAlternate C₂ t₂ h₂).2 := by
  intro m
  induction m with
  | zero =>
    intro t₁ t₂ h; exfalso; cases t₁ <;> simp at h
  | succ m ih =>
    intro t₁ t₂ hm hz h h₁ h₂
    rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
      ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
    · have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
      rw [ifAlternate, ifAlternate]
      by_cases hn : n = NT.IfBlockAlternate
      · subst hn
        simp only [dite_true]
        have hx := need_rel h₁ h₂ [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide) hk
        generalize need h₁ [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide) = r₁ at hx ⊢
        generalize need h₂ [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide) = r₂ at hx ⊢
        obtain ⟨r₁, m₁, l₁⟩ := r₁
        obtain ⟨r₂, m₂, l₂⟩ := r₂
        dsimp only at hx ⊢
        obtain ⟨n, a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hN', hn', hk'⟩ := hx.node E l₁ (by simp)
        have z1 := size_child (n := NT.IfBlockAlternate) (i := i₁) (j := j₁) m₁
        simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn'
        rcases hn' with rfl | rfl
        · simp only [dite_true]
          have he := needExt_rel E (child_ok h₁ m₁) (child_ok h₂ m₂) .expression (by decide) hk'
            .expression
          have hf := need_rel (child_ok h₁ m₁) (child_ok h₂ m₂) [.nt NT.Fragment] (by decide) hk'
          generalize need (child_ok h₁ m₁) [.nt NT.Fragment] _ = f₁ at hf ⊢
          generalize need (child_ok h₂ m₂) [.nt NT.Fragment] _ = f₂ at hf ⊢
          obtain ⟨f₁, m₁', l₁'⟩ := f₁
          obtain ⟨f₂, m₂', l₂'⟩ := f₂
          dsimp only at hf ⊢
          have z2 := size_child (n := NT.IfBlockElseIf) (i := a₁) (j := b₁) m₁'
          have hb := IH f₁ f₂ (by omega) hf (child_ok (child_ok h₁ m₁) m₁')
            (child_ok (child_ok h₂ m₂) m₂')
          rcases pickq_rel [.nt NT.IfBlockAlternate] hk' with ⟨g1, g2⟩ |
            ⟨⟨r₁, m₁'', l₁''⟩, ⟨r₂, m₂'', l₂''⟩, g1, g2, g3⟩
          · simp only [g1, g2, eBranches, eBranch, he, hb, and_self]
          · have z3 := size_child (n := NT.IfBlockElseIf) (i := a₁) (j := b₁) m₁''
            obtain ⟨i1, i2⟩ := ih (t₁ := r₁) (t₂ := r₂) (by omega) (by omega) g3
              (child_ok (child_ok h₁ m₁) m₁'') (child_ok (child_ok h₂ m₂) m₂'')
            simp only [g1, g2, eBranches, eBranch, he, hb, i1, i2, and_self]
        · have hne : ¬ (NT.IfBlockElse = NT.IfBlockElseIf) := by decide
          simp only [hne, dite_false, eBranches, eOptNodes, true_and]
          rw [elseFragment_rel E IH (by omega) hx _ _]
      · simp only [hn, dite_false, eBranches, eOptNodes, and_self]
    · rw [ifAlternate, ifAlternate]
      exact ⟨rfl, rfl⟩

/-- An optional pattern in a node of its own (sec-await-block-syntax, sec-each-block-syntax). -/
theorem inner_ext_rel (E : Inputs C₁ X₁ C₂ X₂) {cs₁ cs₂ : Forest}
    (hk : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (l : Label) (x : External) (k : JsKind) :
    ((pick? [l] cs₁).bind fun c => (pick? [.ext x] c.1.children).map (C₁.jsOf k ·.1)).map eJs =
      ((pick? [l] cs₂).bind fun c => (pick? [.ext x] c.1.children).map (C₂.jsOf k ·.1)).map eJs := by
  rcases pickq_rel [l] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.bind_some]
    rcases pickq_rel [.ext x] (h3.children E) with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Option.map_some, (h3.text_of E r₁.2.2 rfl).js]

/-- A `{:then}` or `{:catch}` clause (sec-await-block-syntax). -/
theorem awaitClause_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eClause (awaitClause C₁ t₁ h₁) = eClause (awaitClause C₂ t₂ h₂) := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
    have hp := inner_ext_rel E hk (.nt NT.AwaitBlockClauseValue) .pattern .pattern
    rw [awaitClause, awaitClause]
    rcases pickq_rel [.nt NT.Fragment] hk with ⟨h1, h2⟩ | ⟨⟨r₁, m₁, l₁⟩, ⟨r₂, m₂, l₂⟩, h1, h2, h3⟩
    · simp only [h1, h2, eClause, hp]
    · simp only [h1, h2, eClause, hp]
      rw [IH _ _ (Nat.lt_of_lt_of_le (size_child m₁) hz) h3 _ _]
  · rw [awaitClause, awaitClause]; rfl

/-- The rest of an await block (sec-await-block-syntax). -/
theorem awaitRest_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : [Label.nt NT.AwaitBlockRest].contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂)
    {e₁ e₂ : Js} (he : eJs e₁ = eJs e₂) {i₁ j₁ i₂ j₂ : Nat} :
    eNode (awaitRest C₁ e₁ i₁ j₁ t₁ h₁) = eNode (awaitRest C₂ e₂ i₂ j₂ t₂ h₂) := by
  obtain ⟨n, a₁, b₁, c₁, a₂, b₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.AwaitBlockRest := by simpa using hn
  subst hn
  rw [awaitRest, awaitRest]
  simp only [dite_true]
  obtain ⟨s1, s2⟩ := await_rel E hN
  have hp := inner_ext_rel E hk (.nt NT.AwaitBlockInlineValue) .pattern .pattern
  have hf := need_rel h₁ h₂ [.nt NT.Fragment] (by decide) hk
  generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
  generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
  obtain ⟨f₁, m₁, l₁⟩ := f₁
  obtain ⟨f₂, m₂, l₂⟩ := f₂
  dsimp only at hf ⊢
  have hb := IH f₁ f₂ (Nat.lt_of_lt_of_le (size_child m₁) hz) hf (child_ok h₁ m₁) (child_ok h₂ m₂)
  have clause : ∀ {r₁ r₂ : PNode} (m₁ : r₁ ∈ hideL c₁) (m₂ : r₂ ∈ hideL c₂),
      H C₁.S X₁ C₂.S X₂ r₁ r₂ → eClause (awaitClause C₁ r₁ (child_ok h₁ m₁)) =
        eClause (awaitClause C₂ r₂ (child_ok h₂ m₂)) := fun m₁ m₂ h3 =>
    awaitClause_rel E IH (Nat.le_trans (Nat.le_of_lt (size_child m₁)) hz) h3 _ _
  rw [s1, s2]
  rcases pickq_rel [.nt NT.AwaitBlockThen] hk with ⟨h1, h2⟩ | ⟨⟨r₁, n₁, l₁⟩, ⟨r₂, n₂, l₂⟩, h1, h2, h3⟩
    <;> rcases pickq_rel [.nt NT.AwaitBlockCatch] hk with ⟨g1, g2⟩ |
      ⟨⟨q₁, o₁, l₁⟩, ⟨q₂, o₂, l₂⟩, g1, g2, g3⟩
  · simp only [h1, h2, g1, g2]
    split
    · simp only [eNode, eAwait, he, eOptClause, eClause, eOptNodes, hp, hb]
    split <;> simp only [eNode, eAwait, he, eOptClause, eClause, eOptNodes, hp, hb]
  · have hc := clause o₁ o₂ g3
    simp only [h1, h2, g1, g2]
    split
    · simp only [eNode, eAwait, he, eOptClause, hc, eOptNodes]
      simp only [eClause, hp, hb]
    split
    · simp only [eNode, eAwait, he, eOptClause, eClause, eOptNodes, hp, hb]
    · simp only [eNode, eAwait, he, eOptClause, hc, eOptNodes, hb]
  · have ht := clause n₁ n₂ h3
    simp only [h1, h2, g1, g2]
    split
    · simp only [eNode, eAwait, he, eOptClause, eClause, eOptNodes, hp, hb]
    split
    · simp only [eNode, eAwait, he, eOptClause, ht, eOptNodes]
      simp only [eClause, hp, hb]
    · simp only [eNode, eAwait, he, eOptClause, ht, eOptNodes, hb]
  · have ht := clause n₁ n₂ h3
    have hc := clause o₁ o₂ g3
    simp only [h1, h2, g1, g2]
    split
    · simp only [eNode, eAwait, he, eOptClause, hc, eOptNodes]
      simp only [eClause, hp, hb]
    split
    · simp only [eNode, eAwait, he, eOptClause, ht, eOptNodes]
      simp only [eClause, hp, hb]
    · simp only [eNode, eAwait, he, eOptClause, ht, hc, eOptNodes, hb]

/-- **Blocks are the same up to positions** (sec-blocks-syntax). -/
theorem block_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : blockAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eNode (block C₁ t₁ h₁) = eNode (block C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [blockAlts])
  simp only [blockAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have size₁ : ∀ {c}, c ∈ hideL c₁ → sizeOf c < k := fun hm =>
    Nat.lt_of_lt_of_le (size_child hm) hz
  rw [block, block]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · simp only [dite_true]
    have he := needExt_rel E h₁ h₂ .expression (by decide) hk .expression
    have hf := need_rel h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH f₁ f₂ (size₁ m₁) hf (child_ok h₁ m₁) (child_ok h₂ m₂)
    rcases pickq_rel [.nt NT.IfBlockAlternate] hk with ⟨g1, g2⟩ |
      ⟨⟨r₁, m₁', l₁'⟩, ⟨r₂, m₂', l₂'⟩, g1, g2, g3⟩
    · simp only [g1, g2, eNode, eIf, eBranches, eBranch, he, hb, eOptNodes]
    · obtain ⟨a1, a2⟩ := ifAlternate_rel E IH k (Nat.le_of_lt (size₁ m₁')) (Nat.le_of_lt (size₁ m₁'))
        g3 (child_ok h₁ m₁') (child_ok h₂ m₂')
      simp only [g1, g2, eNode, eIf, eBranches, eBranch, he, hb, a1, a2]
  · have hne : ¬ (NT.EachBlock = NT.IfBlock) := by decide
    simp only [hne, dite_false, dite_true]
    have he := needExt_rel E h₁ h₂ .eachBlockExpression (by decide) hk .expression
    have hf := need_rel h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH f₁ f₂ (size₁ m₁) hf (child_ok h₁ m₁) (child_ok h₂ m₂)
    have hc := inner_ext_rel E hk (.nt NT.EachBlockContext) .pattern .pattern
    have hkey := inner_ext_rel E hk (.nt NT.EachBlockKey) .expression .expression
    have hi : ((pick? [.nt NT.EachBlockIndex] (hideL c₁)).bind fun c =>
          (pick? [.nt NT.Identifier] c.1.children).map (C₁.identOf ·.1)).map eIdent =
        ((pick? [.nt NT.EachBlockIndex] (hideL c₂)).bind fun c =>
          (pick? [.nt NT.Identifier] c.1.children).map (C₂.identOf ·.1)).map eIdent := by
      rcases pickq_rel [.nt NT.EachBlockIndex] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [Option.bind_some]
        rcases pickq_rel [.nt NT.Identifier] (h3.children E) with ⟨h1, h2⟩ |
          ⟨r₁, r₂, h1, h2, h3⟩
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          simp only [Option.map_some, (h3.text_of E r₁.2.2).ident]
    rcases pickq_rel [.nt NT.EachBlockElse] hk with ⟨g1, g2⟩ |
      ⟨⟨r₁, m₁', l₁'⟩, ⟨r₂, m₂', l₂'⟩, g1, g2, g3⟩
    · simp only [g1, g2, eNode, eEach, he, hb, hc, hkey, hi, eOptNodes]
    · have hf := elseFragment_rel E IH (Nat.le_of_lt (size₁ m₁')) g3 (child_ok h₁ m₁')
        (child_ok h₂ m₂')
      simp only [g1, g2, eNode, eEach, he, hb, hc, hkey, hi, eOptNodes, hf]
  · have e1 : ¬ (NT.AwaitBlock = NT.IfBlock) := by decide
    have e2 : ¬ (NT.AwaitBlock = NT.EachBlock) := by decide
    have e3 : ¬ (NT.AwaitBlock = NT.KeyBlock) := by decide
    have e4 : ¬ (NT.AwaitBlock = NT.SnippetBlock) := by decide
    simp only [e1, e2, e3, e4, dite_false, dite_true]
    have he := needExt_rel E h₁ h₂ .expression (by decide) hk .expression
    have hf := need_rel h₁ h₂ [.nt NT.AwaitBlockRest] (by decide) hk
    generalize need h₁ [.nt NT.AwaitBlockRest] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.AwaitBlockRest] _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    exact awaitRest_rel E IH (Nat.le_of_lt (size₁ m₁)) hf l₁ _ _ he
  · have e1 : ¬ (NT.KeyBlock = NT.IfBlock) := by decide
    have e2 : ¬ (NT.KeyBlock = NT.EachBlock) := by decide
    simp only [e1, e2, dite_false, dite_true]
    have he := needExt_rel E h₁ h₂ .expression (by decide) hk .expression
    have hf := need_rel h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH f₁ f₂ (size₁ m₁) hf (child_ok h₁ m₁) (child_ok h₂ m₂)
    simp only [eNode, eKey, he, hb]
  · have e1 : ¬ (NT.SnippetBlock = NT.IfBlock) := by decide
    have e2 : ¬ (NT.SnippetBlock = NT.EachBlock) := by decide
    have e3 : ¬ (NT.SnippetBlock = NT.KeyBlock) := by decide
    simp only [e1, e2, e3, dite_false, dite_true]
    have hnm := need_rel h₁ h₂ [.nt NT.Identifier] (by decide) hk
    have hnm := (hnm.text_of E (need h₁ [.nt NT.Identifier] (by decide)).2.2).ident
    have hp := need_rel h₁ h₂ [.ext .snippetParameters] (by decide) hk
    have hp' : (paramsOf C₁ (need h₁ [.ext .snippetParameters] (by decide)).1).1 =
          (paramsOf C₂ (need h₂ [.ext .snippetParameters] (by decide)).1).1 ∧
        eJs (paramsOf C₁ (need h₁ [.ext .snippetParameters] (by decide)).1).2 =
          eJs (paramsOf C₂ (need h₂ [.ext .snippetParameters] (by decide)).1).2 := by
      have hl := (need h₁ [.ext .snippetParameters] (by decide)).2.2
      rcases hp.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, q1, q2, hN⟩ |
        ⟨x, a₁, b₁, a₂, b₂, q1, q2, q3, q4, q5, -⟩
      · rw [q1] at hl; cases hl
      · rw [q1] at hl
        have hx : x = .snippetParameters := by simpa [PNode.label] using hl
        subst hx
        rw [q1, q2]
        exact params_rel E q3 q4 q5
    have hf := need_rel h₁ h₂ [.nt NT.Fragment] (by decide) hk
    generalize need h₁ [.nt NT.Fragment] _ = f₁ at hf ⊢
    generalize need h₂ [.nt NT.Fragment] _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have hb := IH f₁ f₂ (size₁ m₁) hf (child_ok h₁ m₁) (child_ok h₂ m₂)
    simp only [eNode, eSnippet, hnm, hb]
    have := congrArg (fun x : Option String × Js => Node.snippetBlock
      { name := eIdent (C₂.identOf (need h₂ [.nt NT.Identifier] (by decide)).1),
        typeParameters := x.1, parameters := x.2,
        body := eNodes (nodes C₂ f₂ (child_ok h₂ m₂)), span := noSpan })
      (Prod.ext (x := ((paramsOf C₁ (need h₁ [.ext .snippetParameters] (by decide)).1).1,
        eJs (paramsOf C₁ (need h₁ [.ext .snippetParameters] (by decide)).1).2))
        (y := ((paramsOf C₂ (need h₂ [.ext .snippetParameters] (by decide)).1).1,
        eJs (paramsOf C₂ (need h₂ [.ext .snippetParameters] (by decide)).1).2)) hp'.1 hp'.2)
    exact this

/-! ## Fragments -/

/-- A special tag (sec-special-tags-syntax). -/
theorem specialTag_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : specialTagAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eNode (specialTag C₁ t₁ h₁) = eNode (specialTag C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [specialTagAlts])
  simp only [specialTagAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  unfold specialTag
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · simp only [dite_true, eNode, needExt_rel E h₁ h₂ .expression (by decide) hk]
  · have e1 : ¬ (NT.RenderTag = NT.HtmlTag) := by decide
    simp only [e1, dite_false, dite_true, eNode, needExt_rel E h₁ h₂ .expression (by decide) hk]
  · have e1 : ¬ (NT.ConstTag = NT.HtmlTag) := by decide
    have e2 : ¬ (NT.ConstTag = NT.RenderTag) := by decide
    simp only [e1, e2, dite_false, dite_true, eNode,
      needExt_rel E h₁ h₂ .expression (by decide) hk, needExt_rel E h₁ h₂ .pattern (by decide) hk]
  · have e1 : ¬ (NT.DebugTag = NT.HtmlTag) := by decide
    have e2 : ¬ (NT.DebugTag = NT.RenderTag) := by decide
    have e3 : ¬ (NT.DebugTag = NT.ConstTag) := by decide
    have e4 : ¬ (NT.DebugTag = NT.DeclarationTag) := by decide
    simp only [e1, e2, e3, e4, dite_false, eNode]
    rcases pickq_rel [.ext .expression] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Option.map_some, (h3.text_of E r₁.2.2 rfl).js]
  · have e1 : ¬ (NT.DeclarationTag = NT.HtmlTag) := by decide
    have e2 : ¬ (NT.DeclarationTag = NT.RenderTag) := by decide
    have e3 : ¬ (NT.DeclarationTag = NT.ConstTag) := by decide
    simp only [e1, e2, e3, dite_false, dite_true, eNode,
      needExt_rel E h₁ h₂ .lexicalDeclaration (by decide) hk]

/-- The alternatives of `Node` (sec-fragments-syntax). -/
theorem inner_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : nodeAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eNode (inner C₁ t₁ h₁) = eNode (inner C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [nodeAlts])
  simp only [nodeAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have size₁ : ∀ {c}, c ∈ hideL c₁ → sizeOf c ≤ k := fun hm =>
    Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child hm) hz)
  rw [inner, inner]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht := h.text E (by intro n hn; cases hn; decide)
    have hs : C₁.str i₁ j₁ = C₂.str i₂ j₂ := ht.textOf
    have hd : C₁.decoded false i₁ j₁ = C₂.decoded false i₂ j₂ := by
      show cpsToString (decodeCharRefs C₁.refs false (slice C₁.S i₁ j₁)) =
        cpsToString (decodeCharRefs C₂.refs false (slice C₂.S i₂ j₂))
      rw [E.refs, show slice C₁.S i₁ j₁ = slice C₂.S i₂ j₂ from ht.text]
    simp only [ite_true, eNode, hs, hd]
  · have ht := h.text E (by intro n hn; cases hn; decide)
    have hs : C₁.str (i₁ + 4) (j₁ - 3) = C₂.str (i₂ + 4) (j₂ - 3) := congrArg cpsToString (ht.part 4 3)
    have e1 : ¬ (NT.Comment = NT.Text) := by decide
    simp only [e1, ite_false, ite_true, eNode, hs]
  · have e1 : ¬ (NT.Element = NT.Text) := by decide
    have e2 : ¬ (NT.Element = NT.Comment) := by decide
    have e3 : ¬ (NT.Element = NT.ExpressionTag) := by decide
    simp only [e1, e2, e3, ite_false, dite_false, dite_true]
    have hf := need_rel h₁ h₂ (elementAlts.take 4) (by decide) hk
    generalize need h₁ (elementAlts.take 4) _ = f₁ at hf ⊢
    generalize need h₂ (elementAlts.take 4) _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    dsimp only at hf ⊢
    have l₁' : elementAlts.contains f₁.label = true := by
      rw [List.contains_iff_mem] at l₁ ⊢; exact List.mem_of_mem_take l₁
    simp only [eNode, element_rel E IH (size₁ m₁) hf l₁' (child_ok h₁ m₁) (child_ok h₂ m₂)]
  · have e1 : ¬ (NT.Block = NT.Text) := by decide
    have e2 : ¬ (NT.Block = NT.Comment) := by decide
    have e3 : ¬ (NT.Block = NT.ExpressionTag) := by decide
    have e4 : ¬ (NT.Block = NT.Element) := by decide
    have e5 : ¬ (NT.Block = NT.SpecialTag) := by decide
    simp only [e1, e2, e3, e4, e5, ite_false, dite_false, dite_true]
    have hf := need_rel h₁ h₂ blockAlts (by decide) hk
    generalize need h₁ blockAlts _ = f₁ at hf ⊢
    generalize need h₂ blockAlts _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    exact block_rel E IH (size₁ m₁) hf l₁ (child_ok h₁ m₁) (child_ok h₂ m₂)
  · have e1 : ¬ (NT.SpecialTag = NT.Text) := by decide
    have e2 : ¬ (NT.SpecialTag = NT.Comment) := by decide
    have e3 : ¬ (NT.SpecialTag = NT.ExpressionTag) := by decide
    have e4 : ¬ (NT.SpecialTag = NT.Element) := by decide
    simp only [e1, e2, e3, e4, ite_false, dite_false, dite_true]
    have hf := need_rel h₁ h₂ specialTagAlts (by decide) hk
    generalize need h₁ specialTagAlts _ = f₁ at hf ⊢
    generalize need h₂ specialTagAlts _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    exact specialTag_rel E hf l₁ (child_ok h₁ m₁) (child_ok h₂ m₂)
  · have e1 : ¬ (NT.ExpressionTag = NT.Text) := by decide
    have e2 : ¬ (NT.ExpressionTag = NT.Comment) := by decide
    simp only [e1, e2, ite_false, dite_true, eNode, needExt_rel E h₁ h₂ .expression (by decide) hk]

/-- **A node of a fragment is the same up to positions** (sec-fragments-syntax). -/
theorem node_rel (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : NodesBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : [Label.nt NT.Node, .nt NT.RegularElementOmittedEnd].contains t₁.label = true)
    (h₁ : Ok t₁) (h₂ : Ok t₂) : eNode (node C₁ t₁ h₁) = eNode (node C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rw [node, node]
  rcases hn with rfl | rfl
  · simp only [dite_true]
    have hf := need_rel h₁ h₂ nodeAlts (by decide) hk
    generalize need h₁ nodeAlts _ = f₁ at hf ⊢
    generalize need h₂ nodeAlts _ = f₂ at hf ⊢
    obtain ⟨f₁, m₁, l₁⟩ := f₁
    obtain ⟨f₂, m₂, l₂⟩ := f₂
    exact inner_rel E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child m₁) hz)) hf l₁
      (child_ok h₁ m₁) (child_ok h₂ m₂)
  · have e1 : ¬ (NT.RegularElementOmittedEnd = NT.Node) := by decide
    have hl' : elementAlts.contains (.nt NT.RegularElementOmittedEnd) = true := by decide
    simp only [e1, dite_false, eNode, element_rel E IH hz h hl' h₁ h₂]

/-- Corresponding lists with the proofs of membership (sec-grammar-notation-goal). -/
theorem All₂.attach_map {α β γ : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : All₂ R l l') {f : {x // x ∈ l} → γ} {g : {x // x ∈ l'} → γ}
    (hf : ∀ a b, R a.1 b.1 → f a = g b) : l.attach.map f = l'.attach.map g := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    rw [hf ⟨a, .head _⟩ ⟨b, .head _⟩ hab]
    congr 1
    exact ih fun a b h => hf ⟨a.1, .tail _ a.2⟩ ⟨b.1, .tail _ b.2⟩ h

/-- **The nodes of a fragment are the same up to positions** (sec-fragments-syntax), for every
    size of the parse tree. -/
theorem nodes_rel (E : Inputs C₁ X₁ C₂ X₂) : ∀ k, NodesBelow C₁ X₁ C₂ X₂ k := by
  intro k
  induction k with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro t₁ t₂ hz h h₁ h₂
    rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
      ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
    · have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
      rw [nodes, nodes, eNodes_map, eNodes_map, List.map_map, List.map_map]
      refine (picks_rel [.nt NT.Node, .nt NT.RegularElementOmittedEnd] hk).attach_map ?_
      rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
      exact node_rel E ih (show sizeOf a ≤ k by
        have := size_child (n := n) (i := i₁) (j := j₁) ha; omega) hab hl _ _
    · rw [nodes, nodes]

end

end SvelteSyntax.Pkg00Front03
