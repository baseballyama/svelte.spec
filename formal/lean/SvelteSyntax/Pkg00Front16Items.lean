/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: the positions of the items of the start tags of
  two source texts with the same skeleton (notation.ws.in-tags,
  notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Value

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-! ## The parts of a text -/

/-- A part of a text is not longer (`String.extract` of the core library). -/
theorem go2_len (e : String.Pos.Raw) : ∀ (l : List Char) (i : String.Pos.Raw), (String.Pos.Raw.extract.go₂ l i e).length ≤ l.length := by
  intro l
  induction l with
  | nil => intro i; simp [String.Pos.Raw.extract.go₂]
  | cons c l ih => intro i; unfold String.Pos.Raw.extract.go₂; split <;> simp [ih]
theorem go1_len (b e : String.Pos.Raw) : ∀ (l : List Char) (i : String.Pos.Raw), (String.Pos.Raw.extract.go₁ l i b e).length ≤ l.length := by
  intro l
  induction l with
  | nil => intro i; simp [String.Pos.Raw.extract.go₁]
  | cons c l ih =>
    intro i; unfold String.Pos.Raw.extract.go₁; split
    · exact go2_len _ _ _
    · have := ih (i + c); simp only [List.length_cons]; omega
theorem extract_len (s : String) (b e : String.Pos.Raw) : (String.Pos.Raw.extract s b e).length ≤ s.length := by
  unfold String.Pos.Raw.extract
  split
  split
  · simp
  · rw [String.length_ofList]; exact go1_len _ _ _ _
theorem splitOnAux_len (s sep : String) : ∀ (b i j : String.Pos.Raw) (r : List String),
    (∀ x ∈ r, x.length ≤ s.length) → ∀ x ∈ s.splitOnAux sep b i j r, x.length ≤ s.length := by
  intro b i j r
  have ext : ∀ b e r, (∀ x ∈ r, x.length ≤ s.length) →
      ∀ x ∈ String.Pos.Raw.extract s b e :: r, x.length ≤ s.length := by
    intro b e r hr x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact extract_len _ _ _
    · exact hr x hx
  induction b, i, j, r using String.splitOnAux.induct s sep with
  | case1 b i j r h =>
    intro hr x hx
    rw [String.splitOnAux, ite_eq_left h] at hx
    exact ext _ _ _ hr x (by simpa [or_comm] using hx)
  | case2 b i j r h h2 i' j' h3 ih =>
    intro hr
    rw [String.splitOnAux, ite_eq_right h, ite_eq_left h2]
    dsimp only
    rw [ite_eq_left h3]
    exact ih (ext _ _ _ hr)
  | case3 b i j r h h2 i' j' h3 ih =>
    intro hr
    rw [String.splitOnAux, ite_eq_right h, ite_eq_left h2]
    dsimp only
    rw [ite_eq_right h3]
    exact ih hr
  | case4 b i j r h h2 ih =>
    intro hr
    rw [String.splitOnAux, ite_eq_right h, ite_eq_right h2]
    exact ih hr
theorem splitOn_len (s sep : String) : ∀ x ∈ s.splitOn sep, x.length ≤ s.length := by
  unfold String.splitOn
  split
  · simp
  · exact splitOnAux_len s sep 0 0 0 [] (by simp)

/-- The name of a directive is not longer than its text (sec-bind-directive-syntax). -/
theorem name_len (s : String) : ((splitBar s).headD "").length ≤ s.length := by
  have := splitOn_len s "|"
  unfold splitBar
  cases h : s.splitOn "|" with
  | nil => simp
  | cons x l => rw [h] at this; exact this x (.head _)

theorem str_len (C : Ctx) {a b : Nat} (h : b ≤ C.S.size) : (C.str a b).length = b - a := by
  show (cpsToString (slice C.S a b)).length = _
  rw [cpsToString, String.length_ofList, List.length_map, slice_length C.S h]

/-! ## The text at the start of a construct -/

/-- The length of the text that a match of the expression starts with (sec-grammar-notation-semantics). -/
def litHead : Expr → Nat
  | .lit cps _ => cps.length
  | .seq a _ => litHead a
  | _ => 0

/-- **The code points that a construct starts with** (sec-white-space-syntax). -/
theorem litHead_flat {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) : ∀ {e : Expr}
    {i j : Nat} {Γ Γ' : Env} {ts : Forest}, MatchT visible S X e i Γ (some (j, Γ', ts)) →
    ∃ r, flatL i j ts = ch (litHead e) ++ r := by
  intro e
  induction e with
  | lit cps ci =>
    intro i j Γ Γ' ts h
    generalize ho : some (j, Γ', ts) = o at h
    cases h with
    | lit =>
      cases hs : litStep S cps ci i with
      | none => rw [hs] at ho; cases ho
      | some k =>
        rw [hs] at ho; cases ho
        rw [lit_len hs]
        exact ⟨[], by simp [flatL, litHead]⟩
  | seq a c iha _ =>
    intro i j Γ Γ' ts h
    obtain ⟨m, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
    obtain ⟨r, hr⟩ := iha h1
    rw [flatL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl), hr]
    exact ⟨r ++ flatL m j v, by simp only [litHead, List.append_assoc]⟩
  | _ => intros; exact ⟨_, rfl⟩

/-- A label that `pick?` does not find (sec-grammar-notation-abstract-syntax). -/
theorem pick?_none {ls : List Label} : ∀ {cs : Forest}, pick? ls cs = none → ∀ c ∈ cs,
    ¬ ls.contains c.label = true
  | c :: cs, h, d, hd => by
    unfold pick? at h
    by_cases hc : ls.contains c.label = true
    · rw [dite_eq_left hc] at h; cases h
    · rw [dite_eq_right hc, Option.map_eq_none_iff] at h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact pick?_none h d hd

/-- The options that a partial map gives (sec-grammar-notation-goal). -/
theorem filterMap_g {α β γ δ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    {e e' : γ → δ} (hf : ∀ a b, R a b → (f a).map e = (g b).map e') :
    ∀ {l : List α} {l' : List β}, All₂ R l l' → (l.filterMap f).map e = (l'.filterMap g).map e'
  | _, _, .nil => rfl
  | _, _, .cons (a := a) (b := b) h hs => by
    have h1 := hf _ _ h
    simp only [List.filterMap_cons]
    cases ha : f a <;> cases hb : g b <;> rw [ha, hb] at h1
    · exact filterMap_g hf hs
    · cases h1
    · cases h1
    · simp only [Option.map_some, Option.some.injEq] at h1
      simp only [List.map_cons, h1, filterMap_g hf hs]

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm} {p : Nat}

/-- Positions in the text that a construct starts with (sec-white-space-syntax). -/
theorem Q.head (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂) {k : Nat} (hk : k ≤ litHead (bodyOf n)) :
    (k < litHead (bodyOf n) → SAt F₁ F₂ (i₁ + k) (i₂ + k)) ∧ (0 < k → EAt F₁ F₂ (i₁ + k) (i₂ + k)) := by
  obtain ⟨-, ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, D₂⟩, hi⟩, a₁, a₂, w₁, w₂, P⟩ := h
  rw [hb] at hb'; cases hb'
  have hbody : bodyOf n = b := by
    simp only [bodyOf, show grammar.rules[n]? = some b from hb, Option.getD_some]
  rw [hbody] at hk ⊢
  obtain ⟨r₁, e₁⟩ := litHead_flat E.ext₁ m1
  obtain ⟨r₂, e₂⟩ := litHead_flat E.ext₂ m2
  have hr : sh r₁ = sh r₂ := by
    have := P.m
    rw [e₁, e₂, sh_append, sh_append] at this
    exact List.append_cancel_left this
  have hz : sh (r₁ ++ w₁) = sh (r₂ ++ w₂) := by rw [sh_append, sh_append, hr, P.z]
  rw [P.f₁, P.f₂, e₁, e₂, List.append_assoc, List.append_assoc, ← P.l₁, ← P.l₂]
  exact ⟨fun h => sat_ch P.a hz (.inl h), fun h => eat_ch P.a hk (.inl h)⟩

/-- The children of corresponding trees correspond (sec-grammar-notation-goal). -/
theorem K.children (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} {n : Nat}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (hl : [Label.nt n].contains t₁.label = true) :
    All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ n) t₁.children t₂.children := by
  obtain ⟨n', i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp)
  have hn : n' = n := by simpa using hn
  subst hn; exact hk

/-- The optional value of a directive (sec-directives) with its positions. -/
theorem optValue_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {cs₁ cs₂ : Forest}
    (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c) :
    (optValue C₁ cs₁ h₁).map (gValue m₁) = (optValue C₂ cs₂ h₂).map (gValue m₂) := by
  unfold optValue
  rcases pickqK [.nt NT.AttributeValue] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.map_some, attrValue_g E h3 r₁.2.2 (h₁ r₁.1 r₁.2.1) (h₂ r₂.1 r₂.2.1)]

/-- `innerValue` (sec-directives) with its positions. -/
theorem innerValue_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (value : Nat) {cs₁ cs₂ : Forest}
    (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c) :
    (innerValue C₁ value cs₁ h₁).map (gValue m₁) = (innerValue C₂ value cs₂ h₂).map (gValue m₂) := by
  unfold innerValue
  rcases pickqK [.nt value] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.bind_some]
    exact optValue_g E (h3.children E r₁.2.2) _ _

/-- `simpleD` (sec-bind-directive-syntax) with its positions. -/
theorem simpleD_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (hQ : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂)
    (h₁ : ∀ c ∈ hideL c₁, Ok c) (h₂ : ∀ c ∈ hideL c₂, Ok c) (kind : DirectiveKind) (l : Nat)
    (hl : litHead (bodyOf n) = l ∧ 0 < l)
    (ht : (stT n (.nt NT.AttributeName) && enT n (.nt NT.AttributeName) && pvT n (.nt NT.AttributeName) &&
      enT n (.nt NT.AttributeValue)) = true) :
    gDirective m₁ (simpleD C₁ i₁ (hideL c₁) h₁ kind l) =
      gDirective m₂ (simpleD C₂ i₂ (hideL c₂) h₂ kind l) := by
  have h := hQ.kids E.ext₁ E.ext₂
  have hv := optValue_g E h h₁ h₂
  simp only [Bool.and_eq_true] at ht
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := ht
  have hs : SAt F₁ F₂ i₁ i₂ := (hQ.head E (k := 0) (by omega)).1 (by omega)
  have he : EAt F₁ F₂ (i₁ + l) (i₂ + l) := (hQ.head E (k := l) (by omega)).2 (by omega)
  have lab : ∀ {t : PNode} {n : Nat}, [Label.nt n].contains t.label = true → t.label = .nt n := by
    intro t n h; simpa using h
  unfold simpleD
  rcases pickqK [.nt NT.AttributeName] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩ <;>
    rcases pickqK [.nt NT.AttributeValue] h with ⟨g1, g2⟩ | ⟨s₁, s₂, g1, g2, g3⟩
  · rw [h1, h2, g1, g2]
    simp only [gDirective, hv, Option.isSome_none, Bool.false_eq_true, ite_false, E.agree.span hs he]
  · rw [h1, h2, g1, g2]
    have := g3.e E (by rw [lab s₁.2.2]; exact t4)
    simp only [gDirective, hv, Option.isSome_none, Bool.false_eq_true, ite_false, E.agree.span hs he,
      E.agree.span hs this]
  all_goals
    rw [h1, h2, g1, g2]
    have hT := h3.h.text_of E.toInputs r₁.2.2
    have hlab := lab r₁.2.2
    have e1 := h3.s (by rw [hlab]; exact t1)
    have hle : ((splitBar (C₁.textOf r₁.1)).headD "").length ≤ r₁.1.stop - r₁.1.start := by
      have := name_len (C₁.textOf r₁.1)
      rwa [show (C₁.textOf r₁.1).length = _ from str_len C₁ hT.in₁] at this
    have := hT.le₁
    have e2 := h3.char_e E (by rw [hlab]; decide) (k := ((splitBar (C₁.textOf r₁.1)).headD "").length)
      (by omega) (.inr (by rw [hlab]; exact t3))
    rw [hT.textOf] at e2
    have e3 := h3.e E (by rw [hlab]; exact t2)
  · simp only [gDirective, hv, Option.isSome_some, ite_true, hT.textOf, E.agree.span e1 e2,
      E.agree.span hs e3]
  · have := g3.e E (by rw [lab s₁.2.2]; exact t4)
    simp only [gDirective, hv, Option.isSome_some, ite_true, hT.textOf, E.agree.span e1 e2,
      E.agree.span hs this]

/-- The span of the name of a directive (sec-directives). -/
theorem nameSpan_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} {i₁ i₂ : Nat}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (hs : solidLabel t₁.label = true)
    (hp : pvT p t₁.label = true) (hi : SAt F₁ F₂ i₁ i₂) :
    gSpan m₁ (nameSpanOf i₁ t₁) = gSpan m₂ (nameSpanOf i₂ t₂) := by
  have hT := h.h.text E.toInputs (fun n hn => by rw [hn] at hs; exact hs)
  have hl := len_eq hT.text hT.in₁ hT.in₂
  have l₁ := hT.le₁
  have l₂ := hT.le₂
  unfold nameSpanOf
  by_cases hlt : t₁.start < t₁.stop
  · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    have e1 := h.char_s E hs (k := 0) (.inl hlt)
    have e2 := h.char_e E hs (k := t₁.stop - t₁.start) (by omega) (.inl (by omega))
    rw [show t₁.start + (t₁.stop - t₁.start) = t₁.stop by omega,
      show t₂.start + (t₁.stop - t₁.start) = t₂.stop by omega] at e2
    exact E.agree.span e1 e2
  · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    exact E.agree.span hi (h.pv hp)

/-- `partsD` (sec-use-directive-syntax) with its positions. -/
theorem partsD_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest}
    (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c)
    (part value : Nat) (hp : solidNts.contains part = true) (kind : DirectiveKind)
    (hne : hasLabel [.nt part] cs₁ = true) (hpv : pvT p (.nt part) = true)
    (hs : SAt F₁ F₂ i₁ i₂) (he : EAt F₁ F₂ j₁ j₂) :
    gDirective m₁ (partsD C₁ i₁ j₁ cs₁ h₁ part value kind) =
      gDirective m₂ (partsD C₂ i₂ j₂ cs₂ h₂ part value kind) := by
  have hv := innerValue_g E value h h₁ h₂
  have hs' : [Label.nt part].all solidLabel = true := by simpa [solidLabel] using hp
  have key : (picks [.nt part] cs₁).map (C₁.textOf ·.1) =
      (picks [.nt part] cs₂).map (C₂.textOf ·.1) :=
    (picks_rel _ (kidsH h)).map_eq fun a b h => (h.text_of E.toInputs a.2.2 hs').textOf
  have name : ∀ (C : Ctx) (cs : Forest),
      (((picks [.nt part] cs).head?.map (·.1)).map C.textOf).getD "" =
        ((picks [.nt part] cs).map (C.textOf ·.1)).head?.getD "" := by
    intro C cs; rw [List.head?_map, Option.map_map]; rfl
  have hns : gSpan m₁ ((((picks [.nt part] cs₁).head?.map (·.1)).map (nameSpanOf i₁)).getD ⟨i₁, i₁⟩) =
      gSpan m₂ ((((picks [.nt part] cs₂).head?.map (·.1)).map (nameSpanOf i₂)).getD ⟨i₂, i₂⟩) := by
    have hh := picksK [.nt part] h
    have hne' : picks [.nt part] cs₁ ≠ [] := by
      intro h0
      have := congrArg (List.map (·.1)) h0
      rw [picks_val] at this
      obtain ⟨c, hc, hl⟩ := List.any_eq_true.mp hne
      have : c ∈ cs₁.filter ([Label.nt part].contains ·.label) := List.mem_filter.mpr ⟨hc, hl⟩
      simp_all
    revert hne' hh
    generalize picks [.nt part] cs₁ = l₁
    generalize picks [.nt part] cs₂ = l₂
    intro hh hne'
    cases hh with
    | nil => exact absurd rfl hne'
    | @cons a b _ _ hab _ =>
      have hl : a.1.label = .nt part := by simpa using a.2.2
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      exact nameSpan_g E hab (by rw [hl]; exact hp) (by rw [hl]; exact hpv) hs
  simp only [partsD, gDirective, hv, name, List.map_drop, key, hns, E.agree.span hs he]

/-- `namedD` (sec-transition-directive-syntax) with its positions. -/
theorem namedD_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest}
    (h : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c)
    (nameNt modNt value : Nat) (hp : solidNts.contains nameNt = true)
    (hm : solidNts.contains modNt = true) (kind : DirectiveKind)
    (hne : hasLabel [.nt nameNt] cs₁ = true) (hpv : pvT p (.nt nameNt) = true)
    (hs : SAt F₁ F₂ i₁ i₂) (he : EAt F₁ F₂ j₁ j₂) :
    gDirective m₁ (namedD C₁ i₁ j₁ cs₁ h₁ nameNt modNt value kind) =
      gDirective m₂ (namedD C₂ i₂ j₂ cs₂ h₂ nameNt modNt value kind) := by
  have hv := innerValue_g E value h h₁ h₂
  have hs1 : [Label.nt nameNt].all solidLabel = true := by simpa [solidLabel] using hp
  have hs' : [Label.nt modNt].all solidLabel = true := by simpa [solidLabel] using hm
  have key : (picks [.nt modNt] cs₁).map (fun c => C₁.str (c.1.start + 1) c.1.stop) =
      (picks [.nt modNt] cs₂).map (fun c => C₂.str (c.1.start + 1) c.1.stop) :=
    (picks_rel _ (kidsH h)).map_eq fun a b h =>
      congrArg cpsToString ((h.text_of E.toInputs a.2.2 hs').part 1 0)
  unfold namedD
  rcases pickqK [.nt nameNt] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · exfalso
    obtain ⟨c, hc, hl⟩ := List.any_eq_true.mp hne
    exact (pick?_none h1 c hc) hl
  · have hl : r₁.1.label = .nt nameNt := by simpa using r₁.2.2
    have := nameSpan_g E h3 (by rw [hl]; exact hp) (by rw [hl]; exact hpv) hs
    rw [h1, h2]
    simp only [gDirective, hv, key, Option.map_some, Option.getD_some,
      (h3.h.text_of E.toInputs r₁.2.2 hs1).textOf, this, E.agree.span hs he]

/-- **Directives with their positions** (sec-directives). -/
theorem directive_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : directiveAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂)
    (hs : SAt F₁ F₂ t₁.start t₂.start)
    (he : t₁.label ∉ [Label.nt NT.BindDirective, .nt NT.OnDirective, .nt NT.LetDirective] →
      EAt F₁ F₂ t₁.stop t₂.stop) :
    (directive C₁ t₁ h₁).map (gDirective m₁) = (directive C₂ t₂ h₂).map (gDirective m₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp [directiveAlts])
  have o₁ := fun c hc => child_ok (c := c) h₁ hc
  have o₂ := fun c hc => child_ok (c := c) h₂ hc
  simp only [directiveAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg some (simpleD_g E hQ o₁ o₂ .bind 5 (by decide +kernel) (by decide +kernel))
  · exact congrArg some (simpleD_g E hQ o₁ o₂ .on 3 (by decide +kernel) (by decide +kernel))
  · exact congrArg some (partsD_g E hk o₁ o₂ _ _ (by decide) .class_ (req_has h₁ (by decide))
      (by decide +kernel) hs (he (by simp only [PNode.label]; decide)))
  · exact congrArg some (partsD_g E hk o₁ o₂ _ _ (by decide) .style (req_has h₁ (by decide))
      (by decide +kernel) hs (he (by simp only [PNode.label]; decide)))
  · exact congrArg some (partsD_g E hk o₁ o₂ _ _ (by decide) .use (req_has h₁ (by decide))
      (by decide +kernel) hs (he (by simp only [PNode.label]; decide)))
  · obtain ⟨k1, k2⟩ := kind_rel E.toInputs hQ.n
    have := namedD_g E hk o₁ o₂
      NT.TransitionDirectiveName NT.TransitionDirectiveModifier NT.TransitionDirectiveValue
      (by decide) (by decide) (if C₁.startsWith i₁ "transition" then .transition
        else if C₁.startsWith i₁ "in" then .in_ else .out) (req_has h₁ (by decide))
      (by decide +kernel) hs (he (by simp only [PNode.label]; decide))
    refine congrArg some (this.trans ?_)
    rw [k1, k2]; rfl
  · exact congrArg some (namedD_g E hk o₁ o₂ _ _ _ (by decide) (by decide) .animate
      (req_has h₁ (by decide)) (by decide +kernel) hs (he (by simp only [PNode.label]; decide)))
  · exact congrArg some (simpleD_g E hQ o₁ o₂ .let_ 4 (by decide +kernel) (by decide +kernel))

/-- A part of a slice (sec-source-text-encoding). -/
theorem slice_part {S : Array Nat} {i j a k : Nat} (ha : i ≤ a) (hk : k ≤ j) :
    ∀ c ∈ slice S a k, c ∈ slice S i j := by
  intro c hc
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hc
  rw [slice_get] at hq
  split at hq
  · refine List.mem_iff_getElem?.mpr ⟨a - i + q, ?_⟩
    rw [slice_get, ite_eq_left (by omega), ← hq]; congr 1; omega
  · cases hq

/-- An identifier has a code point that is not white space (sec-identifier-syntax). -/
theorem ident_vis (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.Identifier].contains t₁.label = true) :
    ∃ c ∈ slice C₁.S t₁.start t₁.stop, isWs c = false := by
  obtain ⟨n, i, j, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, -⟩ := h.node E hl (by simp)
  have hn : n = NT.Identifier := by simpa using hn
  subst hn
  obtain ⟨⟨-, hj, b, Γ, Δ, hb, m1⟩, -⟩ := hQ.n.d₁
  have hb' : grammar.rules[NT.Identifier]? = some rule2 := by decide +kernel
  rw [hb'] at hb; cases hb
  unfold rule2 at m1
  obtain ⟨k, Γ₁, u, v, h1, h2, -⟩ := seq_inv m1
  obtain ⟨rfl, -⟩ := not_inv h1
  obtain ⟨k', Γ₂, u', v', h3, h4, -⟩ := seq_inv h2
  have le2 := (tiled_of_match visible_hidden E.ext₁ h4 rfl).le
  generalize ho : some (k', Γ₂, u') = o at h3
  cases h3 with
  | @ref _ b _ _ r hb hm =>
    have hb3 : grammar.rules[3]? = some rule3 := by decide +kernel
    have hb : grammar.rules[3]? = some b := hb
    rw [hb3] at hb; cases hb
    cases r with
    | none => cases ho
    | some r =>
      obtain ⟨k₃, Γ₃, w⟩ := r
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, -, -⟩ := ho
      have lit : ∀ {q : Nat} {Γ Γ' : Env} {w : Forest}, isWs q = false →
          MatchT visible C₁.S X₁ (.lit [q] false) k Γ (some (k', Γ', w)) →
          ∃ c ∈ slice C₁.S k j, isWs c = false := by
        intro q Γ Γ' w hq h
        obtain ⟨h5, h6, -⟩ := lit_inv h
        refine ⟨q, List.mem_iff_getElem?.mpr ⟨0, ?_⟩, hq⟩
        simp only [List.length_cons, List.length_nil] at h6
        rw [slice_get, ite_eq_left (by omega), Nat.add_zero]
        simp only [litAt] at h5
        cases hS : C₁.S[k]? with
        | none => simp [hS] at h5
        | some c => simpa [hS] using h5
      unfold rule3 at hm
      rcases choice_inv hm with hm | ⟨-, hm⟩
      · generalize ho : some (k', Γ₃, w) = o at hm
        cases hm with
        | ext =>
          simp only [eq_comm (a := some (k', Γ₃, w)), Option.map_eq_some_iff] at ho
          obtain ⟨q, hq, h5⟩ := ho
          cases h5
          obtain ⟨c, hc, hw⟩ := E.vis₁ _ _ _ (by decide) (by decide) hq
          exact ⟨c, slice_part (Nat.le_refl _) le2 c hc, hw⟩
      · rcases choice_inv hm with hm | ⟨-, hm⟩
        · exact lit (by decide) hm
        · exact lit (by decide) hm

/-- A shorthand is the whole attribute (attr.syntax.shorthand). -/
theorem shorthand_stop (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ NT.Attribute i₁ j₁ c₁ i₂ j₂ c₂) {x : PNode} (hx : x ∈ hideL c₁)
    (hl : x.label = .nt NT.AttributeShorthand) : EAt F₁ F₂ j₁ j₂ := by
  obtain ⟨-, ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, D₂⟩, hi⟩, a₁, a₂, w₁, w₂, P⟩ := h
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  have hb0 : grammar.rules[NT.Attribute]? = some rule58 := by decide +kernel
  rw [hb0] at hb; cases hb
  unfold rule58 at m1
  rcases choice_inv m1 with m1 | ⟨-, m1⟩
  · have l := lc_sound E.ext₁ m1 rfl (b := false) (u := a₁) (by decide) (by simp)
    have ea : sh (a₁ ++ flatL i₁ j₁ c₁) = sh (a₂ ++ flatL i₂ j₂ c₂) := by rw [sh_append, sh_append, P.a, P.m]
    refine ⟨_, _, w₁, w₂, by rw [P.f₁]; simp only [List.append_assoc],
      by rw [P.f₂]; simp only [List.append_assoc], ea, ?_, ?_, l, l.of_sh ea⟩
    · rw [len_append, P.l₁, len_flatL E.ext₁ D₁ t1]; have := t1.le; omega
    · rw [len_append, P.l₂, len_flatL E.ext₂ D₂ t2]; have := t2.le; omega
  · exfalso
    rw [hideL_filter D₁] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have := trees_all (ok := fun l => decide (l ≠ .nt NT.AttributeShorthand)) m1 rfl (by decide +kernel) v
      (List.mem_filter.mp hv).1
    rw [hid_label] at hl
    simp [hl] at this

/-! ## Items of start tags -/

/-- **An attribute with its positions** (sec-attributes-syntax, attr.syntax.shorthand). -/
theorem attributeOf_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {a₁ b₁ a₂ b₂ : Nat} {cs₁ cs₂ : Forest}
    (hk : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ NT.Attribute) cs₁ cs₂) (o₁ : ∀ c ∈ cs₁, Ok c) (o₂ : ∀ c ∈ cs₂, Ok c)
    {x₁ x₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ NT.Attribute x₁ x₂)
    (hl : [Label.nt NT.AttributeShorthand, .nt NT.AttributeName].contains x₁.label = true)
    (h₁ : Ok x₁) (h₂ : Ok x₂) (hs : SAt F₁ F₂ a₁ a₂)
    (he : x₁.label = .nt NT.AttributeShorthand → EAt F₁ F₂ b₁ b₂) :
    (attributeOf C₁ a₁ b₁ cs₁ o₁ x₁ h₁).map (gItem m₁) =
      (attributeOf C₂ a₂ b₂ cs₂ o₂ x₂ h₂).map (gItem m₂) := by
  have hsp := h.span E hl (by decide +kernel)
  have hse := h.e E (K.tab hl (by decide +kernel))
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk'⟩ := h.node E hl (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with rfl | rfl
  · simp only [attributeOf, dite_true, Option.map_some, gItem]
    have hx := needK h₁ h₂ [.nt NT.Identifier] (by decide) hk'
    have hl' := (need h₁ [.nt NT.Identifier] (by decide)).2.2
    have hi := hx.ident E hl'
    have hv : ∃ c ∈ slice C₁.S (need h₁ [.nt NT.Identifier] (by decide)).1.start
        (need h₁ [.nt NT.Identifier] (by decide)).1.stop, isWs c = false := ident_vis E hx hl'
    have hj := hx.js E (k := .expression) (by decide) hl' (by decide) hv
    simp only [gIdent, Ident.mk.injEq] at hi
    have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := hsp
    simp only [hi.1, hi.2, gValue, hj, hsp, E.agree.span hs (he rfl)]
  · have hne : ¬ (NT.AttributeName = NT.AttributeShorthand) := by decide
    have ht := h.h.text E.toInputs (by intro n hn; cases hn; decide)
    have hs' : C₁.str i₁ j₁ = C₂.str i₂ j₂ := ht.textOf
    have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := hsp
    simp only [attributeOf, hne, dite_false, Option.map_some, gItem, hs', hsp]
    rcases pickqK [.nt NT.AttributeValue] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
    · rw [h1, h2]
      have hse : EAt F₁ F₂ j₁ j₂ := hse
      simp only [gValue, E.agree.span hs hse]
    · rw [h1, h2]
      have := h3.e E (K.tab r₁.2.2 (by decide +kernel))
      simp only [attrValue_g E h3 r₁.2.2 (o₁ r₁.1 r₁.2.1) (o₂ r₂.1 r₂.2.1), E.agree.span hs this]

/-- **An item of a start tag with its positions** (sec-attributes-syntax). -/
theorem itemOf_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ NT.StartTagItem t₁ t₂)
    (hl : itemAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (itemOf C₁ t₁ h₁).map (gItem m₁) = (itemOf C₂ t₂ h₂).map (gItem m₂) := by
  have hs := h.s (K.tab hl (by decide +kernel))
  have he : t₁.label ∈ [Label.nt NT.AttachTag, .nt NT.SpreadAttribute] → EAt F₁ F₂ t₁.stop t₂.stop :=
    fun hm => h.e E (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm <;> rw [hm] <;> decide +kernel)
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp [itemAlts])
  simp only [itemAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rfl
  · have hj := needJs E h₁ h₂ .expression (by decide) hk .expression
    have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := E.agree.span hs (he (by simp only [PNode.label]; decide))
    have := congr (congrArg (fun x y => some (AttrItem.attach x y)) hj) hsp
    exact this
  · have hj := needJs E h₁ h₂ .expression (by decide) hk .expression
    have hsp : gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := E.agree.span hs (he (by simp only [PNode.label]; decide))
    have := congr (congrArg (fun x y => some (AttrItem.spread x y)) hj) hsp
    exact this
  · have hd := needK h₁ h₂ directiveAlts (by decide) hk
    have hdl := (need h₁ directiveAlts (by decide)).2.2
    have := directive_g E hd hdl
      (child_ok h₁ (need h₁ directiveAlts (by decide)).2.1)
      (child_ok h₂ (need h₂ directiveAlts (by decide)).2.1) (hd.s (K.tab hdl (by decide +kernel)))
      (fun hn => hd.e E (by
        have := K.tab (f := fun l => [Label.nt NT.BindDirective, .nt NT.OnDirective, .nt NT.LetDirective].contains l ||
          enT NT.Directive l) hdl (by decide +kernel)
        rw [Bool.or_eq_true] at this
        exact this.resolve_left (fun h => hn (List.contains_iff_mem.mp h))))
    have := congrArg (Option.map AttrItem.directive) this
    simp only [Option.map_map] at this
    show Option.map (gItem m₁) (Option.map AttrItem.directive _) =
      Option.map (gItem m₂) (Option.map AttrItem.directive _)
    simp only [Option.map_map]
    exact this
  · have hx := needK h₁ h₂ [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by decide) hk
    refine attributeOf_g E hk (fun _ hc => child_ok h₁ hc) (fun _ hc => child_ok h₂ hc) hx
      (need h₁ [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by decide)).2.2 _ _ hs ?_
    intro hsh
    exact shorthand_stop E hQ (need h₁ [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by decide)).2.1 hsh

/-- **The items of a start tag with their positions** (sec-attributes-syntax). -/
theorem startTag_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (hl : [Label.nt NT.StartTag].contains t₁.label = true)
    (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (startTag C₁ t₁ h₁).map (gItem m₁) = (startTag C₂ t₂ h₂).map (gItem m₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.StartTag := by simpa using hn
  subst hn
  refine filterMap_g ?_ (picksK [.nt NT.StartTagItem] hk)
  rintro ⟨a, ha, hl⟩ ⟨b, hb, hl'⟩ hab
  dsimp only at hab
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := hab.node E hl (by simp)
  have hn : n = NT.StartTagItem := by simpa using hn
  subst hn
  dsimp only
  rw [attrItem_eq, attrItem_eq]
  exact itemOf_g E (needK _ _ _ _ hk) (need _ _ _).2.2 _ _

/-- **A static attribute with its position** (sec-script-element). -/
theorem staticAttr_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (hl : [Label.nt NT.ComponentStaticAttribute].contains t₁.label = true)
    (hp : (stT p (.nt NT.ComponentStaticAttribute) && enT p (.nt NT.ComponentStaticAttribute)) = true)
    (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (staticAttr C₁ t₁ h₁).map (gStatic m₁) = (staticAttr C₂ t₂ h₂).map (gStatic m₂) := by
  have he := staticAttr_rel E.toInputs h.h h₁ h₂
  have hsp := h.span E hl (by simpa using hp)
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.ComponentStaticAttribute := by simpa using hn
  subst hn
  simp only [staticAttr, dite_true, Option.map_some, eStatic, gStatic, Option.some.injEq,
    StaticAttribute.mk.injEq, and_true] at he ⊢
  exact ⟨he.1, he.2, hsp⟩

/-- **The content of a `textarea` element with its positions** (sec-raw-text-elements). -/
theorem textarea_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.nt NT.RegularElementTextareaContent].contains t₁.label = true) (h₁ : Ok t₁)
    (h₂ : Ok t₂) :
    gNodes m₁ (textareaContent C₁ t₁ h₁) = gNodes m₂ (textareaContent C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hQ, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.RegularElementTextareaContent := by simpa using hn
  subst hn
  have o₁ : ∀ c ∈ hideL c₁, Ok c := fun c hc => child_ok h₁ hc
  have o₂ : ∀ c ∈ hideL c₂, Ok c := fun c hc => child_ok h₂ hc
  obtain ⟨s₁, s₂, he, L₁, L₂⟩ := exprs_g E hQ (.inr rfl) o₁ o₂
  obtain ⟨-, ⟨⟨⟨l1, z1, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨l2, z2, b', Γ', Δ', hb', m2⟩, D₂⟩, hi⟩, a₁, a₂, w₁, w₂, P⟩ := hQ
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  let f : Chunk → Node := fun
    | .text raw data sp => .text { raw, data, span := sp }
    | .expression e sp => .expressionTag { expr := e, span := sp }
  show gNodes m₁ ((chunksIn C₁ (!(exprsOf C₁ (hideL c₁) o₁).isEmpty) i₁ j₁
      (exprsOf C₁ (hideL c₁) o₁)).map f) =
    gNodes m₂ ((chunksIn C₂ (!(exprsOf C₂ (hideL c₂) o₂).isEmpty) i₂ j₂
      (exprsOf C₂ (hideL c₂) o₂)).map f)
  generalize exprsOf C₁ (hideL c₁) o₁ = e₁ at s₁ he ⊢
  generalize exprsOf C₂ (hideL c₂) o₂ = e₂ at s₂ he ⊢
  have hem : e₁.isEmpty = e₂.isEmpty := by
    rw [← List.isEmpty_map (f := fun x : Js × Span => gJs m₁ x.1), he, List.isEmpty_map]
  have := chunks_g E (!e₂.isEmpty) hi t1 t2 z1 z2 s₁ s₂ he D₁ D₂ L₁ L₂ P
  have hf : ∀ m, (gNode m ∘ f) = (f ∘ gChunk m) := by
    intro m; funext c; cases c <;> simp [f, gNode, gChunk]
  rw [hem, gNodes_map, gNodes_map, List.map_map, List.map_map, hf, hf, ← List.map_map, ← List.map_map, this]

end

end SvelteSyntax.Pkg00Front16
