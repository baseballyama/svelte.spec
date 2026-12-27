/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: the positions of the attribute values of two
  source texts with the same skeleton (sec-attribute-values, notation.ws.in-tags,
  notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Attr

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm} {p : Nat}

/-- Corresponding nodes, their places and their children (sec-grammar-notation-goal). -/
theorem K.node (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    {ls : List Label} (hl : ls.contains t₁.label = true) (hs : ∀ l ∈ ls, ∃ n, l = .nt n) :
    ∃ n i₁ j₁ c₁ i₂ j₂ c₂, t₁ = .node n i₁ j₁ (hideL c₁) ∧ t₂ = .node n i₂ j₂ (hideL c₂) ∧
      Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂ ∧ .nt n ∈ ls ∧
      All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ n) (hideL c₁) (hideL c₂) := by
  have hlab := h.h.label_eq
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, -, -, -, -, B, hB, hR⟩ := h
  rw [hid_label] at hl
  obtain ⟨n, hn⟩ := hs _ (List.contains_iff_mem.mp hl)
  cases v₁ with
  | ext => cases hn
  | node n' i₁ j₁ c₁ =>
    cases v₂ with
    | ext => cases hlab
    | node n'' i₂ j₂ c₂ =>
      have : n' = n'' := by simpa [hid, PNode.label] using hlab
      subst this
      have hw' : ¬ (n' = NT.OptionalWhiteSpace ∨ n' = NT.RequiredWhiteSpace) := by
        intro h; simp only [itemT, ite_eq_left h] at hw; exact hw rfl
      simp only [itemT, ite_eq_right hw', Item.node.injEq, true_and] at hi
      simp only [flatT, ite_eq_right hw'] at P
      have hQ : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n' i₁ j₁ c₁ i₂ j₂ c₂ :=
        ⟨⟨B, fun h => hB ⟨_, h, rfl⟩, hR⟩, ⟨d₁, d₂, hi⟩, _, _, _, _, P⟩
      exact ⟨n', i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, List.contains_iff_mem.mp hl, hQ.kids E.ext₁ E.ext₂⟩

/-- The match of an expression, a pattern or a declaration has a token (sec-external-nonterminals). -/
theorem K.vis (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    {x : External} (hl : [Label.ext x].contains t₁.label = true) (h1 : x ≠ .program)
    (h2 : x ≠ .snippetParameters) : ∃ c ∈ slice C₁.S t₁.start t₁.stop, isWs c = false := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, -⟩ := h
  rw [hid_label] at hl
  cases v₁ with
  | node => simp [PNode.label] at hl
  | ext y a b =>
    have : y = x := by simpa [PNode.label] using hl
    subst this
    exact E.vis₁ _ _ _ h1 h2 d₁

/-- `K.js` for a match of an external nonterminal (sec-external-nonterminals). -/
theorem K.jsx (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    {x : External} (hl : [Label.ext x].contains t₁.label = true) (k : JsKind) (hk : k ≠ .program := by decide)
    (h1 : x ≠ .program := by decide) (h2 : x ≠ .snippetParameters := by decide) :
    gJs m₁ (C₁.jsOf k t₁) = gJs m₂ (C₂.jsOf k t₂) :=
  h.js E hk hl (by simp [solidLabel]) (h.vis E hl h1 h2)

/-! ## Taking corresponding children -/

/-- `pick_rel` of package 00-front-03 for any relation that keeps the labels. -/
theorem pickR {R : PNode → PNode → Prop} (hR : ∀ a b, R a b → a.label = b.label) (ls : List Label) :
    ∀ {cs₁ cs₂ : Forest} (h₁ : hasLabel ls cs₁ = true) (h₂ : hasLabel ls cs₂ = true),
      All₂ R cs₁ cs₂ → R (pick ls cs₁ h₁).1 (pick ls cs₂ h₂).1
  | _, _, h₁, _, .nil => absurd h₁ (by simp [hasLabel])
  | a :: _, b :: _, h₁, h₂, .cons h hs => by
    have hl := hR _ _ h
    unfold pick
    by_cases hc : ls.contains a.label = true
    · rw [dite_eq_left hc, dite_eq_left (hl ▸ hc)]; exact h
    · rw [dite_eq_right hc, dite_eq_right (hl ▸ hc)]; exact pickR hR ls _ _ hs

/-- The optional children correspond (sec-grammar-notation-abstract-syntax). -/
theorem pickqR {R : PNode → PNode → Prop} (hR : ∀ a b, R a b → a.label = b.label) (ls : List Label) :
    ∀ {cs₁ cs₂ : Forest}, All₂ R cs₁ cs₂ →
    (pick? ls cs₁ = none ∧ pick? ls cs₂ = none) ∨
      ∃ r₁ r₂, pick? ls cs₁ = some r₁ ∧ pick? ls cs₂ = some r₂ ∧ R r₁.1 r₂.1
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | a :: _, b :: _, .cons h hs => by
    have hl := hR _ _ h
    unfold pick?
    by_cases hc : ls.contains a.label = true
    · rw [dite_eq_left hc, dite_eq_left (hl ▸ hc)]; exact .inr ⟨_, _, rfl, rfl, h⟩
    · rw [dite_eq_right hc, dite_eq_right (hl ▸ hc)]
      rcases pickqR hR ls hs with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
      · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
      · exact .inr ⟨_, _, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩

/-- The children with a label correspond (sec-grammar-notation-abstract-syntax). -/
theorem picksR {R : PNode → PNode → Prop} (hR : ∀ a b, R a b → a.label = b.label) (ls : List Label) :
    ∀ {cs₁ cs₂ : Forest}, All₂ R cs₁ cs₂ → All₂ (fun a b => R a.1 b.1) (picks ls cs₁) (picks ls cs₂)
  | _, _, .nil => .nil
  | a :: _, b :: _, .cons h hs => by
    have hl := hR _ _ h
    have ih := (picksR hR ls hs)
    unfold picks
    by_cases hc : ls.contains a.label = true
    · rw [dite_eq_left hc, dite_eq_left (hl ▸ hc)]
      refine .cons h (All₂.map ?_ ih); intro _ _ h; exact h
    · rw [dite_eq_right hc, dite_eq_right (hl ▸ hc)]
      refine All₂.map ?_ ih; intro _ _ h; exact h

theorem K.lab (a b : PNode) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p a b) : a.label = b.label := h.h.label_eq

theorem needK {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest} (h₁ : Ok (.node n i₁ j₁ cs₁))
    (h₂ : Ok (.node n i₂ j₂ cs₂)) (ls : List Label) (hr : ls ∈ reqs n)
    (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) :
    K C₁.S X₁ C₂.S X₂ F₁ F₂ p (need h₁ ls hr).1 (need h₂ ls hr).1 := pickR K.lab ls _ _ h

theorem pickqK (ls : List Label) {cs₁ cs₂ : Forest} (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) :
    (pick? ls cs₁ = none ∧ pick? ls cs₂ = none) ∨ ∃ r₁ r₂, pick? ls cs₁ = some r₁ ∧
      pick? ls cs₂ = some r₂ ∧ K C₁.S X₁ C₂.S X₂ F₁ F₂ p r₁.1 r₂.1 :=
  pickqR K.lab ls h

theorem picksK (ls : List Label) {cs₁ cs₂ : Forest} (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) :
    All₂ (fun a b => K C₁.S X₁ C₂.S X₂ F₁ F₂ p a.1 b.1) (picks ls cs₁) (picks ls cs₂) :=
  picksR K.lab ls h

theorem kidsH {cs₁ cs₂ : Forest} (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) :
    All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂ := by
  have := h.map (R' := H C₁.S X₁ C₂.S X₂) (f := id) (g := id) (fun _ _ h => h.h)
  simpa using this

/-- `needK` for the required child that is a match of an external nonterminal. -/
theorem needJs (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest}
    (h₁ : Ok (.node n i₁ j₁ cs₁)) (h₂ : Ok (.node n i₂ j₂ cs₂)) (x : External)
    (hr : [Label.ext x] ∈ reqs n) (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (k : JsKind)
    (hk : k ≠ .program := by decide) (h1 : x ≠ .program := by decide)
    (h2 : x ≠ .snippetParameters := by decide) :
    gJs m₁ (C₁.jsOf k (need h₁ [.ext x] hr).1) = gJs m₂ (C₂.jsOf k (need h₂ [.ext x] hr).1) :=
  (needK h₁ h₂ _ hr h).jsx E (need h₁ [.ext x] hr).2.2 k hk h1 h2

/-! ## Attribute values -/

/-- A chunk of text (sec-attribute-values) of two equal ranges. -/
theorem text_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (q : Bool) {a₁ b₁ a₂ b₂ : Nat}
    (h : slice C₁.S a₁ b₁ = slice C₂.S a₂ b₂) (h1 : b₁ ≤ C₁.S.size) (h2 : b₂ ≤ C₂.S.size)
    (hp : a₁ < b₁ → SAt F₁ F₂ a₁ a₂ ∧ EAt F₁ F₂ b₁ b₂) :
    (if a₁ < b₁ then [Chunk.text (C₁.str a₁ b₁) (C₁.decoded q a₁ b₁) ⟨a₁, b₁⟩] else []).map (gChunk m₁) =
      (if a₂ < b₂ then [Chunk.text (C₂.str a₂ b₂) (C₂.decoded q a₂ b₂) ⟨a₂, b₂⟩] else []).map
        (gChunk m₂) := by
  have hl := len_eq h h1 h2
  have e1 : C₁.str a₁ b₁ = C₂.str a₂ b₂ := congrArg cpsToString h
  have e2 : C₁.decoded q a₁ b₁ = C₂.decoded q a₂ b₂ := by
    show cpsToString (decodeCharRefs C₁.refs q (slice C₁.S a₁ b₁)) =
      cpsToString (decodeCharRefs C₂.refs q (slice C₂.S a₂ b₂))
    rw [E.refs, h]
  by_cases h3 : a₁ < b₁
  · rw [ite_eq_left h3, ite_eq_left (by omega)]
    simp only [List.map, gChunk, e1, e2, E.agree.span (hp h3).1 (hp h3).2]
  · rw [ite_eq_right h3, ite_eq_right (by omega)]; rfl

/-- The label of the trees in an attribute value (sec-attribute-values). -/
def AllAve (c : Forest) : Prop := ∀ t ∈ c, t.label = .nt NT.AttributeValueExpression

/-- **The chunks of an attribute value** (sec-attribute-values) with their positions. -/
theorem chunks_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (q : Bool) : ∀ {c₁ c₂ : Forest} {i₁ j₁ i₂ j₂ : Nat}
    {e₁ e₂ : List (Js × Span)}, items C₁.S i₁ j₁ c₁ = items C₂.S i₂ j₂ c₂ → Tiled i₁ c₁ j₁ →
      Tiled i₂ c₂ j₂ → j₁ ≤ C₁.S.size → j₂ ≤ C₂.S.size → e₁.map (·.2) = c₁.map spanOf →
      e₂.map (·.2) = c₂.map spanOf → e₁.map (gJs m₁ ·.1) = e₂.map (gJs m₂ ·.1) →
      DerL C₁.S X₁ c₁ → DerL C₂.S X₂ c₂ → AllAve c₁ → AllAve c₂ →
      ∀ {a₁ a₂ z₁ z₂ : List Tk}, Place F₁ F₂ i₁ i₂ (flatL i₁ j₁ c₁) (flatL i₂ j₂ c₂) a₁ a₂ z₁ z₂ →
      (chunksIn C₁ q i₁ j₁ e₁).map (gChunk m₁) = (chunksIn C₂ q i₂ j₂ e₂).map (gChunk m₂) := by
  intro c₁
  induction c₁ with
  | nil =>
    intro c₂ i₁ j₁ i₂ j₂ e₁ e₂ h t₁ t₂ h₁ h₂ s₁ s₂ he D₁ D₂ L₁ L₂ a₁ a₂ z₁ z₂ P
    cases c₂ with
    | cons => exact absurd h items_nil_cons
    | nil =>
      have e1 : e₁ = [] := by simpa using s₁
      have e2 : e₂ = [] := by simpa using s₂
      subst e1 e2
      have hs := (items_chars (l := slice C₂.S i₂ j₂) h).2
      have hl := len_eq hs h₁ h₂
      have : i₁ ≤ j₁ := t₁
      have : i₂ ≤ j₂ := t₂
      simp only [chunksIn, chunksIn.go]
      refine text_g E q hs h₁ h₂ fun hlt => ?_
      have P1 := P.f₁
      have P2 := P.f₂
      simp only [flatL, ← hl] at P1 P2
      have s := sat_ch (m := j₁ - i₁) (k := 0) P.a P.z (.inl (by omega))
      have e := eat_ch (z₁ := z₁) (z₂ := z₂) (m := j₁ - i₁) (k := j₁ - i₁) P.a (Nat.le_refl _) (.inl (by omega))
      rw [← P1, ← P2, P.l₁, P.l₂] at s e
      rw [show i₁ + (j₁ - i₁) = j₁ by omega, show i₂ + (j₁ - i₁) = j₂ by omega] at e
      exact ⟨s, e⟩
  | cons a c₁ ih =>
    intro c₂ i₁ j₁ i₂ j₂ e₁ e₂ h t₁ t₂ h₁ h₂ s₁ s₂ he D₁ D₂ L₁ L₂ a₁ a₂ z₁ z₂ P
    cases c₂ with
    | nil => exact absurd h.symm items_nil_cons
    | cons b c₂ =>
      cases e₁ with
      | nil => cases s₁
      | cons x e₁ => cases e₂ with
        | nil => cases s₂
        | cons y e₂ =>
          obtain ⟨x, sx⟩ := x
          obtain ⟨y, sy⟩ := y
          simp only [List.map_cons, List.cons.injEq] at s₁ s₂ he
          obtain ⟨h1, h2, h3⟩ := items_cons_inj h
          have l1 := t₁.2.2.le
          have l2 := t₂.2.2.le
          have l3 := t₁.2.1
          have l4 := t₂.2.1
          have l5 := t₁.1
          have l6 := t₂.1
          have hg := len_eq h1 (by omega) (by omega)
          have hab : sh (flatT a) = sh (flatT b) := by rw [sh_flatT E.ext₁ D₁.1, sh_flatT E.ext₂ D₂.1, h2]
          have hrest : sh (flatL a.stop j₁ c₁) = sh (flatL b.stop j₂ c₂) := by
            rw [sh_flatL E.ext₁ D₁.2 t₁.2.2 h₁, sh_flatL E.ext₂ D₂.2 t₂.2.2 h₂, h3]
          have P1 := P.f₁
          have P2 := P.f₂
          simp only [flatL, ← hg, List.append_assoc] at P1 P2
          have na := len_flatT E.ext₁ D₁.1
          have nb := len_flatT E.ext₂ D₂.1
          have P' : Place F₁ F₂ a.stop b.stop (flatL a.stop j₁ c₁) (flatL b.stop j₂ c₂)
              (a₁ ++ ch (a.start - i₁) ++ flatT a) (a₂ ++ ch (a.start - i₁) ++ flatT b) z₁ z₂ := by
            refine ⟨by rw [P1]; simp only [List.append_assoc], by rw [P2]; simp only [List.append_assoc], ?_,
              hrest, P.z, ?_, ?_⟩
            · simp only [sh_append, P.a, hab]
            · simp only [len_append, len_ch, P.l₁]; omega
            · simp only [len_append, len_ch, P.l₂]; omega
          have ih := ih h3 t₁.2.2 t₂.2.2 h₁ h₂ s₁.2 s₂.2 he.2 D₁.2 D₂.2 (fun t h => L₁ t (.tail _ h))
            (fun t h => L₂ t (.tail _ h)) P'
          simp only [chunksIn] at ih
          obtain ⟨rfl, s₁⟩ := s₁
          obtain ⟨rfl, s₂⟩ := s₂
          have hz : sh (flatT a ++ (flatL a.stop j₁ c₁ ++ z₁)) = sh (flatT b ++ (flatL b.stop j₂ c₂ ++ z₂)) := by
            simp only [sh_append, hab, hrest, P.z]
          have hla := L₁ a (.head _)
          have hlb := L₂ b (.head _)
          have fa : First (flatT a ++ (flatL a.stop j₁ c₁ ++ z₁)) :=
            fc_tree E.ext₁ D₁.1 (b := false) (by rw [hla]; decide) (by simp)
          have la : Last (a₁ ++ ch (a.start - i₁) ++ flatT a) :=
            lc_tree E.ext₁ D₁.1 (b := false) (by rw [hla]; decide) (by simp)
          have hspan : gSpan m₁ (spanOf a) = gSpan m₂ (spanOf b) := by
            refine E.agree.span ?_ ⟨_, _, _, _, P'.f₁, P'.f₂, P'.a, P'.l₁, P'.l₂, la, la.of_sh P'.a⟩
            have s := sat_ch (m := a.start - i₁) (k := a.start - i₁) P.a hz (.inr ⟨rfl, fa⟩)
            rw [← P1, ← P2, P.l₁, P.l₂] at s
            rwa [show i₁ + (a.start - i₁) = a.start by omega, show i₂ + (a.start - i₁) = b.start by omega] at s
          have := text_g E q h1 (by omega : a.start ≤ _) (by omega : b.start ≤ _) fun hlt => by
            have s := sat_ch (m := a.start - i₁) (k := 0) P.a hz (.inl (by omega))
            have e := eat_ch (z₁ := flatT a ++ (flatL a.stop j₁ c₁ ++ z₁))
              (z₂ := flatT b ++ (flatL b.stop j₂ c₂ ++ z₂)) (m := a.start - i₁) (k := a.start - i₁)
              P.a (Nat.le_refl _) (.inl (by omega))
            rw [← P1, ← P2, P.l₁, P.l₂] at s e
            rw [show i₁ + (a.start - i₁) = a.start by omega,
              show i₂ + (a.start - i₁) = b.start by omega] at e
            exact ⟨s, e⟩
          simp only [chunksIn, chunksIn.go, List.map_append]
          rw [show (spanOf a).stop = a.stop from rfl, show (spanOf b).stop = b.stop from rfl, ih]
          rw [show (spanOf a).start = a.start from rfl, show (spanOf b).start = b.start from rfl,
            this]
          simp only [List.map_cons, List.map_nil, gChunk, he.1, hspan]

/-- The expressions of a value (sec-attribute-values) with their positions. -/
theorem exprs_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂)
    (hn : n = NT.AttributeValue ∨ n = NT.RegularElementTextareaContent)
    (h₁ : ∀ c ∈ hideL c₁, Ok c) (h₂ : ∀ c ∈ hideL c₂, Ok c) :
    (exprsOf C₁ (hideL c₁) h₁).map (·.2) = c₁.map spanOf ∧
      (exprsOf C₂ (hideL c₂) h₂).map (·.2) = c₂.map spanOf ∧
      (exprsOf C₁ (hideL c₁) h₁).map (gJs m₁ ·.1) = (exprsOf C₂ (hideL c₂) h₂).map (gJs m₂ ·.1) ∧
      AllAve c₁ ∧ AllAve c₂ := by
  obtain ⟨s₁, s₂, -⟩ := exprs_rel E.toInputs h.n hn h₁ h₂
  have all : ∀ {S : Array Nat} {X : Ext} {i j : Nat} {c : Forest}, DerT S X (.node n i j c) → AllAve c := by
    intro S X i j c d
    obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, -⟩ := d
    have h1 := List.all_eq_true.mp value_table n (by rcases hn with rfl | rfl <;> decide)
    rw [hb] at h1
    intro t ht
    simpa using trees_all hm rfl h1 t ht
  refine ⟨s₁, s₂, ?_, all h.n.d₁, all h.n.d₂⟩
  simp only [exprsOf, List.map_map]
  refine (picksK _ (h.kids E.ext₁ E.ext₂)).map_eq ?_
  rintro ⟨a, ha, hl⟩ ⟨b, hb, hl'⟩ hab
  dsimp only at hab
  obtain ⟨m, a₁, b₁, x₁, a₂, b₂, x₂, rfl, rfl, hQ, hm, hk⟩ := hab.node E hl (by simp)
  have hm : m = NT.AttributeValueExpression := by simpa using hm
  subst hm
  simp only [Function.comp, aveExpr, dite_true]
  exact needJs E _ _ _ _ hk _

/-- The tokens between the quotes of a value (sec-attribute-values). -/
theorem flat_quoted {i j : Nat} {c : Forest} (h : Tiled (i + 1) c (j - 1)) (hj : i + 2 ≤ j) :
    flatL i j c = ch 1 ++ (flatL (i + 1) (j - 1) c ++ ch 1) := by
  have h1 : flatL i j ([] ++ (c ++ [])) = _ := flatL_append (k := i + 1) (show i ≤ i + 1 by omega)
    (Tiled_append h (show j - 1 ≤ j by omega))
  rw [flatL_append h (show Tiled (j - 1) [] j from by show j - 1 ≤ j; omega)] at h1
  simp only [List.nil_append, List.append_nil, flatL] at h1
  rw [h1, show i + 1 - i = 1 by omega, show j - (j - 1) = 1 by omega]

/-- **Attribute values with their positions** (sec-attributes-syntax, sec-attribute-values). -/
theorem attrValue_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.AttributeValue].contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gValue m₁ (attrValue C₁ t₁ h₁) = gValue m₂ (attrValue C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.AttributeValue := by simpa using hn
  subst hn
  obtain ⟨s₁, s₂, he, L₁, L₂⟩ := exprs_g E hQ (.inl rfl) (fun c hc => child_ok h₁ hc)
    (fun c hc => child_ok h₂ hc)
  obtain ⟨-, ⟨⟨⟨l1, z1, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨l2, z2, b', Γ', Δ', hb', m2⟩, D₂⟩, hi⟩, a₁, a₂, w₁, w₂, P⟩ := hQ
  rw [hb] at hb'; cases hb'
  have v1 := value_shape E.ext₁ hb m1
  have v2 := value_shape E.ext₂ hb m2
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  have hq : ∀ q, q = 34 ∨ q = 39 → (C₁.S[i₁]? = some q ↔ C₂.S[i₂]? = some q) := by
    intro q hq
    constructor
    · intro h
      obtain ⟨-, -, h4⟩ := v1 q hq h
      exact (items_uncons (hi ▸ h4) t2).1
    · intro h
      obtain ⟨-, -, h4⟩ := v2 q hq h
      exact (items_uncons (hi.symm ▸ h4) t1).1
  rw [attrValue_eq, attrValue_eq]
  generalize exprsOf C₁ (hideL c₁) _ = e₁ at s₁ he ⊢
  generalize exprsOf C₂ (hideL c₂) _ = e₂ at s₂ he ⊢
  have quot : ∀ (q : Nat) (Q : Quote), q = 34 ∨ q = 39 → C₁.S[i₁]? = some q →
      gValue m₁ (.chunks Q (if (chunksIn C₁ true (i₁ + 1) (j₁ - 1) e₁).isEmpty then
          [.text "" "" ⟨i₁ + 1, i₁ + 1⟩] else chunksIn C₁ true (i₁ + 1) (j₁ - 1) e₁)) =
      gValue m₂ (.chunks Q (if (chunksIn C₂ true (i₂ + 1) (j₂ - 1) e₂).isEmpty then
          [.text "" "" ⟨i₂ + 1, i₂ + 1⟩] else chunksIn C₂ true (i₂ + 1) (j₂ - 1) e₂)) ∧
      ¬ (i₁ + 1 + 1 ≥ j₁ + 1) ∧ ¬ (i₂ + 1 + 1 ≥ j₂ + 1) := by
    intro q Q hq' h
    obtain ⟨k1, k2, k3⟩ := v1 q hq' h
    obtain ⟨k4, k5, k6⟩ := v2 q hq' ((hq q hq').mp h)
    refine ⟨?_, by omega, by omega⟩
    rw [k3, k6] at hi
    have hi := List.append_cancel_right (List.cons.inj hi).2
    have r1 := flat_quoted k2 k1
    have r2 := flat_quoted k5 k4
    have hm : sh (flatL (i₁ + 1) (j₁ - 1) c₁) = sh (flatL (i₂ + 1) (j₂ - 1) c₂) := by
      rw [sh_flatL E.ext₁ D₁ k2 (by omega), sh_flatL E.ext₂ D₂ k5 (by omega), hi]
    have P' : Place F₁ F₂ (i₁ + 1) (i₂ + 1) (flatL (i₁ + 1) (j₁ - 1) c₁) (flatL (i₂ + 1) (j₂ - 1) c₂)
        (a₁ ++ ch 1) (a₂ ++ ch 1) (ch 1 ++ w₁) (ch 1 ++ w₂) := by
      refine ⟨by rw [P.f₁, r1]; simp only [List.append_assoc], by rw [P.f₂, r2]; simp only [List.append_assoc],
        by simp only [sh_append, P.a], hm, by simp only [sh_append, P.z],
        by rw [len_append, len_ch, P.l₁], by rw [len_append, len_ch, P.l₂]⟩
    have := chunks_g E true hi k2 k5 (by omega) (by omega) s₁ s₂ he D₁ D₂ L₁ L₂ P'
    have hem : (chunksIn C₁ true (i₁ + 1) (j₁ - 1) e₁).isEmpty =
        (chunksIn C₂ true (i₂ + 1) (j₂ - 1) e₂).isEmpty := by
      rw [← List.isEmpty_map (f := gChunk m₁), this, List.isEmpty_map]
    simp only [gValue, hem]
    split
    · rename_i hnil
      -- nothing between the quotes
      rw [← hem, List.isEmpty_iff] at hnil
      have hlast : Last (a₁ ++ ch 1) := last_ch (.inl (by omega))
      have hfirst : First (flatL (i₁ + 1) (j₁ - 1) c₁ ++ (ch 1 ++ w₁)) := by
        cases c₁ with
        | nil => exact first_ch (.inr (first_ch (.inl (by omega))))
        | cons t c₁ =>
          cases e₁ with
          | nil => cases s₁
          | cons x e₁ => simp [chunksIn, chunksIn.go] at hnil
      have hfl : sh (flatL (i₁ + 1) (j₁ - 1) c₁ ++ (ch 1 ++ w₁)) =
          sh (flatL (i₂ + 1) (j₂ - 1) c₂ ++ (ch 1 ++ w₂)) := 
        (sh_append _ _).trans ((congr (congrArg _ hm) P'.z).trans (sh_append _ _).symm)
      have hs := E.agree.span (a₁ := i₁ + 1) (a₂ := i₂ + 1) (b₁ := i₁ + 1) (b₂ := i₂ + 1)
        ⟨_, _, _, _, P'.f₁, P'.f₂, P'.a, P'.l₁, P'.l₂, hfirst, hfirst.of_sh hfl⟩
        ⟨_, _, _, _, P'.f₁, P'.f₂, P'.a, P'.l₁, P'.l₂, hlast, hlast.of_sh P'.a⟩
      simp only [List.map_cons, List.map_nil, gChunk, hs]
    · rw [this]
  by_cases h34 : C₁.S[i₁]? = some 34
  · obtain ⟨g, n1, n2⟩ := quot 34 .double (.inl rfl) h34
    have h34' := (hq 34 (.inl rfl)).mp h34
    simpa only [valueOf, Ctx.at?, h34, h34', n1, n2, decide_false, Bool.false_and,
      Bool.false_eq_true, ite_false, BEq.rfl, ite_true] using g
  by_cases h39 : C₁.S[i₁]? = some 39
  · obtain ⟨g, n1, n2⟩ := quot 39 .single (.inr rfl) h39
    have h39' := (hq 39 (.inr rfl)).mp h39
    have hne : ((some 39 : Option Nat) == some 34) = false := rfl
    simpa only [valueOf, Ctx.at?, h39, h39', n1, n2, decide_false, Bool.false_and,
      Bool.false_eq_true, ite_false, hne] using g
  have h34' : C₂.S[i₂]? ≠ some 34 := fun h => h34 ((hq 34 (.inl rfl)).mpr h)
  have h39' : C₂.S[i₂]? ≠ some 39 := fun h => h39 ((hq 39 (.inr rfl)).mpr h)
  have all := chunks_g E true hi t1 t2 z1 z2 s₁ s₂ he D₁ D₂ L₁ L₂ P
  have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := by
    have hla : lc (.ref NT.AttributeValue) false = true := by decide
    have hfa : fc (.ref NT.AttributeValue) false = true := by decide
    have f := fc_tree E.ext₁ (t := .node NT.AttributeValue i₁ j₁ c₁) ⟨⟨l1, z1, b, Γ, Δ, hb, m1⟩, D₁⟩ hfa
      (u := w₁) (by simp)
    have l := lc_tree E.ext₁ (t := .node NT.AttributeValue i₁ j₁ c₁) ⟨⟨l1, z1, b, Γ, Δ, hb, m1⟩, D₁⟩ hla
      (u := a₁) (by simp)
    have hw : ¬ (NT.AttributeValue = NT.OptionalWhiteSpace ∨ NT.AttributeValue = NT.RequiredWhiteSpace) := by
      decide
    simp only [flatT, ite_eq_right hw] at f l
    have ea : sh (a₁ ++ flatL i₁ j₁ c₁) = sh (a₂ ++ flatL i₂ j₂ c₂) := by rw [sh_append, sh_append, P.a, P.m]
    have ez : sh (flatL i₁ j₁ c₁ ++ w₁) = sh (flatL i₂ j₂ c₂ ++ w₂) := by rw [sh_append, sh_append, P.z, P.m]
    refine E.agree.span ⟨_, _, _, _, P.f₁, P.f₂, P.a, P.l₁, P.l₂, f, f.of_sh ez⟩
      ⟨_, _, w₁, w₂, by rw [P.f₁]; simp only [List.append_assoc], by rw [P.f₂]; simp only [List.append_assoc], ea,
        ?_, ?_, l, l.of_sh ea⟩
    · rw [len_append, P.l₁, len_flatL E.ext₁ D₁ t1]; omega
    · rw [len_append, P.l₂, len_flatL E.ext₂ D₂ t2]; omega
  have norm : ∀ (C : Ctx) (i j : Nat) (e : List (Js × Span)), C.S[i]? ≠ some 34 →
      C.S[i]? ≠ some 39 → valueOf C i j e = match e with
        | [(e', sp)] => if sp.start == i && sp.stop == j then .expression e' false sp
                       else .chunks .unquoted (chunksIn C true i j e)
        | _ => .chunks .unquoted (chunksIn C true i j e) := by
    intro C i j e h1 h2
    unfold valueOf
    split
    · rename_i h; exact absurd h h1
    · rename_i h; exact absurd h h2
    · rfl
  rw [norm C₁ _ _ _ h34 h39, norm C₂ _ _ _ h34' h39']
  have he' := congrArg List.length he
  rw [List.length_map, List.length_map] at he'
  rcases e₁ with _ | ⟨⟨x, sx⟩, _ | ⟨x', e₁⟩⟩
  · rcases e₂ with _ | ⟨y, e₂⟩
    · simp only [gValue, all]
    · cases he'
  · rcases e₂ with _ | ⟨⟨y, sy⟩, _ | ⟨y', e₂⟩⟩
    · cases he'
    rotate_left
    · cases he'
    have s₁' := congrArg List.length s₁
    have s₂' := congrArg List.length s₂
    rw [List.length_map, List.length_map] at s₁' s₂'
    rcases c₁ with _ | ⟨a, _ | ⟨a', c₁⟩⟩
    · cases s₁'
    rotate_left
    · cases s₁'
    rcases c₂ with _ | ⟨b, _ | ⟨b', c₂⟩⟩
    · cases s₂'
    rotate_left
    · cases s₂'
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at s₁ s₂ he
    subst s₁ s₂
    obtain ⟨h1, -, h3⟩ := items_cons_inj hi
    have h3 := (items_chars (l := slice C₂.S b.stop j₂) h3).2
    have la := t1.1
    have lb := t2.1
    have la' : a.stop ≤ j₁ := t1.2.2
    have lb' : b.stop ≤ j₂ := t2.2.2
    have l1' := t1.2.1
    have l2' := t2.2.1
    have r1 := len_eq h1 (by omega) (by omega)
    have r2 := len_eq h3 z1 z2
    have e1 : ((spanOf a).start == i₁ && (spanOf a).stop == j₁) =
        ((spanOf b).start == i₂ && (spanOf b).stop == j₂) := by
      rw [Bool.eq_iff_iff]
      simp only [spanOf, Bool.and_eq_true, beq_iff_eq]
      omega
    simp only [e1]
    split
    · rename_i hc
      have hc' := e1.trans hc
      simp only [spanOf, Bool.and_eq_true, beq_iff_eq] at hc hc'
      simp only [gValue, he, spanOf, hc.1, hc.2, hc'.1, hc'.2, hsp]
    · simp only [gValue, all]
  · rcases e₂ with _ | ⟨y, _ | ⟨y', e₂⟩⟩
    · cases he'
    · cases he'
    · simp only [gValue, all]

end

end SvelteSyntax.Pkg00Front16
