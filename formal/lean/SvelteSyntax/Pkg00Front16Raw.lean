/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: the place of the raw text of a `script` or
  `style` element, and of the parameters of a snippet (sec-raw-text-elements,
  sec-snippet-block-syntax, notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Items

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-- An expression without a capture, up to nonterminals (sec-match). -/
def noCap : Expr → Bool
  | .capture _ _ => false
  | .opt e | .star e | .plus e => noCap e
  | .seq a b | .choice a b => noCap a && noCap b
  | _ => true

/-- A match of an expression without a capture keeps the captured texts (sec-match). -/
theorem noCap_env {g : Grammar} {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) :
    noCap e = true → ∀ j Δ ts, r = some (j, Δ, ts) → Δ = Γ := by
  induction h with
  | lit | cls | any | ext | backref =>
    intro _ j Δ ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; rfl
  | @ref _ _ _ _ r _ _ _ | @and _ _ _ r _ _ =>
    intro _ j Δ ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; rfl
  | capture => intro h; cases h
  | seqFail => intro _ _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro hs j Δ ts hr
    simp only [noCap, Bool.and_eq_true] at hs
    cases r with
    | none => cases hr
    | some p => cases hr; rw [ih₂ hs.2 _ _ _ rfl, ih₁ hs.1 _ _ _ rfl]
  | choiceOk _ ih =>
    intro hs j Δ ts hr; simp only [noCap, Bool.and_eq_true] at hs; exact ih hs.1 _ _ _ hr
  | choiceNext _ _ _ ih₂ =>
    intro hs j Δ ts hr; simp only [noCap, Bool.and_eq_true] at hs; exact ih₂ hs.2 _ _ _ hr
  | optOk _ ih => exact ih
  | optNone | starDone => intro _ _ _ _ hr; cases hr; rfl
  | @starStep _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro hs j Δ ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; rw [ih₂ hs _ _ _ rfl, ih₁ hs _ _ _ rfl]
  | plus _ ih =>
    intro hs j Δ ts hr
    exact ih (by simp only [noCap, Bool.and_eq_true] at hs ⊢; exact ⟨hs, hs⟩) _ _ _ hr
  | @not _ _ _ r _ _ =>
    intro _ j Δ ts hr
    cases r with
    | none => cases hr; rfl
    | some p => cases hr

/-- Whether no match begins with the first two code points of `script` or `style`
    (sec-void-elements). -/
def headNotRaw : Expr → Bool
  | .lit (c :: d :: _) false => !(c == 115 && (d == 99 || d == 116))
  | .lit [c] false => c != 115
  | .lit (c :: _) true => c == 33
  | .choice a b => headNotRaw a && headNotRaw b
  | .seq a _ => headNotRaw a
  | _ => false

theorem headNotRaw_get {S : Array Nat} {X : Ext} : ∀ {e : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest},
    headNotRaw e = true → MatchT visible S X e i Γ (some (j, Γ', ts)) →
    ¬ (S[i]? = some 115 ∧ (S[i + 1]? = some 99 ∨ S[i + 1]? = some 116)) := by
  intro e
  fun_induction headNotRaw e with
  | case1 c d cs =>
    intro i j Γ Γ' ts hs h ⟨h1, h2⟩
    have h3 := (lit_inv h).1
    have g0 : S[i]? = some c := by simpa using litAt_get h3 0 (by simp)
    have g1 : S[i + 1]? = some d := by simpa using litAt_get h3 1 (by simp)
    rw [h1] at g0; cases g0
    rcases h2 with h2 | h2 <;> (rw [h2] at g1; cases g1; simp at hs)
  | case2 c =>
    intro i j Γ Γ' ts hs h ⟨h1, _⟩
    have h3 := (lit_inv h).1
    simp only [litAt, h1, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h3
    rw [← h3.1] at hs; cases hs
  | case3 c cs =>
    intro i j Γ Γ' ts hs h ⟨h1, _⟩
    have h3 := (lit_inv h).1
    simp only [beq_iff_eq] at hs; subst hs
    simp [litAt, h1] at h3
    exact absurd h3.1 (by decide)
  | case4 a b ih1 ih2 =>
    intro i j Γ Γ' ts hs h
    rw [Bool.and_eq_true] at hs
    rcases choice_inv h with h | ⟨-, h⟩
    · exact ih1 hs.1 h
    · exact ih2 hs.2 h
  | case5 a b ih =>
    intro i j Γ Γ' ts hs h
    obtain ⟨m, Γ₁, u, v, h1, h2, -⟩ := seq_inv h
    exact ih hs h1
  | case6 => intro _ _ _ _ _ hs; cases hs

/-- What follows the start tag of an element with raw text (sec-raw-text-elements). -/
def rawTail : Expr :=
  .choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.star (.seq (.not (.seq (.lit [60, 47] false)
    (.seq (.backref 0) (.lit [62] false)))) (.any))) (.seq (.lit [60, 47] false)
      (.seq (.backref 0) (.lit [62] false)))))

/-- Whether an expression is `rawTail` (sec-raw-text-elements). -/
def isTail : Expr → Bool
  | .choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.star (.seq (.not (.seq (.lit [60, 47] false)
    (.seq (.backref 0) (.lit [62] false)))) (.any))) (.seq (.lit [60, 47] false)
      (.seq (.backref 0) (.lit [62] false))))) => true
  | _ => false
theorem isTail_eq {e : Expr} (h : isTail e = true) : e = rawTail := by
  unfold isTail at h
  split at h
  · rfl
  · cases h
/-- Whether an expression is the nonterminal 26, a void name (sec-void-elements). -/
def isVoid : Expr → Bool
  | .ref 26 => true
  | _ => false
theorem isVoid_eq {e : Expr} (h : isVoid e = true) : e = .ref 26 := by
  unfold isVoid at h
  split at h
  · rfl
  · cases h

/-- An alternative of `RegularElement` (sec-elements-syntax) that is not an element with raw text:
    its name does not begin like `script` and `style`, or is not one of the two; or it is the
    alternative of the elements with raw text. -/
def altRaw : Expr → Bool
  | .seq (.and (.seq (.lit [60] false) l)) (.seq (.lit [60] false) (.seq (.capture 0 (.ref n)) (.seq (.ref m) r))) =>
    n == NT.ElementName && noName (.seq (.ref m) r) && (headNotRaw l || isVoid l || (m == NT.StartTag && isTail r))
  | .seq (.lit [60] false) (.seq (.not (.ref 28)) (.seq (.capture 0 (.ref n)) r)) =>
    n == NT.ElementName && noName r
  | _ => false

/-- `altRaw` for every alternative of a choice (sec-elements-syntax). -/
def altsRaw : Expr → Bool
  | .choice a b => altRaw a && altsRaw b
  | e => altRaw e

theorem altsRaw_table : altsRaw ((grammar.rules[NT.RegularElement]?).getD .any) = true := by
  decide +kernel

/-- **The shape of an element with raw text** (sec-raw-text-elements): its name, its start tag, and
    then `/>`, or a `>`, the raw text and an end tag with the same name. -/
theorem raw_shape {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env}
    {ts : Forest} {b : Expr} (hb : grammar.rules[NT.RegularElement]? = some b) (hi : i ≤ S.size)
    (h : MatchT visible S X b i Γ (some (j, Γ', ts))) {t : PNode} (ht : t ∈ ts)
    (hl : t.label = .nt NT.ElementName) (hn : slice S t.start t.stop ∈ rawNames) :
    ∃ q : PNode, ts = [t, q] ∧ q.label = .nt NT.StartTag ∧ (litAt S false [47, 62] q.stop = true ∨
      q.stop + 1 + ((t.stop - t.start) + 3) ≤ j) := by
  have ha := altsRaw_table
  rw [hb] at ha
  simp only [Option.getD_some] at ha
  have start : ∀ {i m n : Nat} {cs : Forest}, t = .node n i m cs →
      S[i]? = some 115 ∧ (S[i + 1]? = some 99 ∨ S[i + 1]? = some 116) := by
    intro i m n cs ht
    have h0 := slice_get S i m 0
    have h1 := slice_get S i m 1
    have hn' : slice S i m ∈ rawNames := by rw [ht] at hn; exact hn
    simp only [rawNames, List.mem_cons, List.not_mem_nil, or_false] at hn'
    rcases hn' with hn' | hn' <;> rw [hn'] at h0 h1 <;> simp only [Nat.add_zero] at h0 h1 <;>
      split at h0 <;> split at h1 <;> first | (exact ⟨h0.symm, by first | exact .inl h1.symm | exact .inr h1.symm⟩) | (cases h0; done) | (cases h1; done)
  have alt : ∀ {e : Expr}, altRaw e = true → MatchT visible S X e i Γ (some (j, Γ', ts)) →
      ∃ q : PNode, ts = [t, q] ∧ q.label = .nt NT.StartTag ∧ (litAt S false [47, 62] q.stop = true ∨
        q.stop + 1 + ((t.stop - t.start) + 3) ≤ j) := by
    intro e hs h
    unfold altRaw at hs
    split at hs
    · rename_i l n k r
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨hn', hr⟩, hs⟩ := hs
      obtain ⟨m, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
      obtain ⟨rfl, rfl, rfl, ⟨pj, pΓ, pt⟩, hl1⟩ := and_inv h1
      obtain ⟨m, Γ₁, u, v, h2', h3, rfl⟩ := seq_inv h2
      obtain ⟨-, rfl, rfl, rfl⟩ := lit_inv h2'
      obtain ⟨m, Γ₂, Γ₃, cs', w, h4, h5, hts, h6⟩ := named_inv h3 hn' hr
      have h6 := h6 t (by simpa using ht) hl
      obtain ⟨m', Δ₁, u₁, v₁, h7, h8, -⟩ := seq_inv hl1
      obtain ⟨-, rfl, -, -⟩ := lit_inv h7
      rcases hs with (hs | hs) | ⟨hk, hs⟩
      · exact absurd (start h6) (headNotRaw_get hs h8)
      · cases isVoid_eq hs
        obtain ⟨b, _, _, hb, -, -, h9⟩ := visible_ref h8
        have hb' : grammar.rules[26]? = some rule26 := by decide +kernel
        rw [hb'] at hb; cases hb
        exact absurd (start h6) (headNotRaw_get (by decide +kernel) h9)
      · subst hk; cases isTail_eq hs; subst hn'
        obtain ⟨m₂, Γ₄, u₂, v₂, g1, g2, hts'⟩ := seq_inv h3
        have hg1 : m₂ = m ∧ Γ₄ = (0, slice S t.start t.stop) :: Γ₁ ∧ u₂ = [t] := by
          generalize ho : some (m₂, Γ₄, u₂) = o at g1
          cases g1 with
          | @capture _ _ _ _ r g1 =>
            cases r with
            | none => cases ho
            | some p =>
              cases ho
              have := g1.det h4
              cases this
              obtain ⟨_, _, _, _, _, hΓ, _⟩ := visible_ref h4
              rw [h6, hΓ]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, rfl⟩ := hg1
        obtain ⟨m₃, Γ₅, u₃, v₃, g3, g4, rfl⟩ := seq_inv g2
        obtain ⟨_, _, cs₃, _, rfl, rfl, _⟩ := visible_ref g3
        refine ⟨.node NT.StartTag m₂ m₃ cs₃, ?_, rfl, ?_⟩
        · have : v₃ = [] := forest_nil g4 (by decide) rfl
          rw [hts', this]; rfl
        · show litAt S false [47, 62] m₃ = true ∨ m₃ + 1 + _ ≤ j
          unfold rawTail at g4
          rcases choice_inv g4 with g4 | ⟨-, g4⟩
          · exact .inl (lit_inv g4).1
          · right
            obtain ⟨k₁, Δ, _, _, f1, f2, -⟩ := seq_inv g4
            obtain ⟨-, rfl, rfl, -⟩ := lit_inv f1
            obtain ⟨k₂, Δ, _, _, f3, f4, -⟩ := seq_inv f2
            have e1 := noCap_env f3 (by decide) _ _ _ rfl
            have le1 := (tiled_of_match visible_hidden hX f3 rfl).le
            obtain ⟨k₃, Δ', _, _, f5, f6, -⟩ := seq_inv f4
            obtain ⟨-, rfl, rfl, -⟩ := lit_inv f5
            obtain ⟨k₄, Δ', _, _, f7, f8, -⟩ := seq_inv f6
            obtain ⟨-, rfl, -, -⟩ := lit_inv f8
            subst e1
            generalize ho : some (k₄, Δ', _) = o at f7
            cases f7 with
            | backref =>
              simp only [eq_comm (a := some (k₄, Δ', _)), Option.map_eq_some_iff] at ho
              obtain ⟨q, hq, h9⟩ := ho
              cases h9
              simp only [backrefStep, List.lookup, beq_self_eq_true, litStep] at hq
              split at hq
              · cases hq
                have hsz : t.stop ≤ S.size := by
                  rw [h6]
                  exact h4.toMatch.bound hX (h2'.toMatch.bound hX hi rfl) rfl
                have := slice_length S (i := t.start) hsz
                simp only [List.length_cons, List.length_nil] at le1 ⊢
                omega
              · cases hq
    · rename_i n r
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨m, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
      obtain ⟨-, rfl, rfl, rfl⟩ := lit_inv h1
      obtain ⟨m, Γ₁, u, v, h2', h3, rfl⟩ := seq_inv h2
      obtain ⟨rfl, rfl, rfl, h2''⟩ := not_inv h2'
      obtain ⟨m, Γ₂, Γ₃, cs', w, h4, h5, rfl, h6⟩ := named_inv h3 hs.1 hs.2
      have h6 := h6 t (by simpa using ht) hl
      rw [h6] at hn
      have hb1 : _ ≤ S.size := h1.toMatch.bound hX hi rfl
      exact absurd h2'' (excluded h4 (h4.toMatch.bound hX hb1 rfl) hn)
    · cases hs
  clear hb
  revert ha h
  fun_induction altsRaw b with
  | case1 a b ih =>
    intro h hs
    rw [Bool.and_eq_true] at hs
    rcases choice_inv h with h | ⟨-, h⟩
    · exact alt hs.1 h
    · exact ih h hs.2
  | case2 e _ => intro h hs; exact alt hs h

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm}

/-- A construct that begins with a code point starts at corresponding positions
    (sec-white-space-syntax). -/
theorem Q.s (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hs : fc (bodyOf n) false = true) :
    SAt F₁ F₂ i₁ i₂ := by
  obtain ⟨-, ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, -, hi⟩, a₁, a₂, w₁, w₂, P⟩ := h
  rw [show bodyOf n = b by
    simp only [bodyOf, show grammar.rules[n]? = some b from hb, Option.getD_some]] at hs
  have f := fc_sound E.ext₁ m1 rfl (b := false) (u := w₁) hs (by simp)
  exact ⟨a₁, a₂, _, _, P.f₁, P.f₂, P.a, P.l₁, P.l₂, f, f.of_sh (by rw [sh_append, sh_append, P.m, P.z])⟩

/-- A construct that ends with a code point ends at corresponding positions
    (sec-white-space-syntax). -/
theorem Q.e (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hs : lc (bodyOf n) false = true) :
    EAt F₁ F₂ j₁ j₂ := by
  obtain ⟨-, ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, D₂⟩, hi⟩, a₁, a₂, w₁, w₂, P⟩ := h
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  rw [show bodyOf n = b by
    simp only [bodyOf, show grammar.rules[n]? = some b from hb, Option.getD_some]] at hs
  have l := lc_sound E.ext₁ m1 rfl (b := false) (u := a₁) hs (by simp)
  have ea : sh (a₁ ++ flatL i₁ j₁ c₁) = sh (a₂ ++ flatL i₂ j₂ c₂) := by rw [sh_append, sh_append, P.a, P.m]
  refine ⟨_, _, w₁, w₂, by rw [P.f₁]; simp only [List.append_assoc],
    by rw [P.f₂]; simp only [List.append_assoc], ea, ?_, ?_, l, l.of_sh ea⟩
  · rw [len_append, P.l₁, len_flatL E.ext₁ D₁ t1]; have := t1.le; omega
  · rw [len_append, P.l₂, len_flatL E.ext₂ D₂ t2]; have := t2.le; omega

/-- **The span of a construct** that begins and ends with a code point (sec-white-space-syntax). -/
theorem Q.sp (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂)
    (hs : (fc (bodyOf n) false && lc (bodyOf n) false) = true) :
    gSpan m₁ ⟨i₁, j₁⟩ = gSpan m₂ ⟨i₂, j₂⟩ := by
  rw [Bool.and_eq_true] at hs
  exact E.agree.span (h.s E hs.1) (h.e E hs.2)

/-- **The span of an element** (sec-regular-elements-syntax, sec-closed-by-end-tag). -/
theorem Q.esp (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂)
    (hs : (fc (bodyOf n) false && lc (bodyOf n) false) = true) (hn : n ∈ inTree) (e : ElementEnd) :
    gESpan m₁ e ⟨i₁, j₁⟩ = gESpan m₂ e ⟨i₂, j₂⟩ := by
  rw [Bool.and_eq_true] at hs
  obtain ⟨B, hB, hR⟩ := h.r
  simp only [gESpan, E.agree.st _ _ (h.s E hs.1), E.agree.en _ _ (h.e E hs.2),
    E.imp _ _ (h.e E hs.2) ⟨B, fun _ => hB hn, hR⟩]

/-- The code points of a raw name (sec-raw-text-elements). -/
theorem raw_name {C : Ctx} {v : PNode}
    (hn : C.textOf (hid v) = "script" ∨ C.textOf (hid v) = "style") :
    slice C.S v.start v.stop ∈ rawNames := by
  have e' : C.textOf (hid v) = cpsToString (slice C.S v.start v.stop) := by cases v <;> rfl
  rw [e'] at hn
  rcases hn with hn | hn
  · rw [cpsToString_inv hn (by decide)]; decide
  · rw [cpsToString_inv hn (by decide)]; decide

/-- `pick_split` for the visible children (sec-grammar-notation-abstract-syntax). -/
theorem pick_splitH {S : Array Nat} {X : Ext} {n : Nat}
    (hn : ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace)) {c : Forest} (D : DerL S X c) {r}
    (h : pick? [.nt n] (hideL c) = some r) :
    ∃ u v w, c = u ++ v :: w ∧ r.1 = hid v ∧ v.label = .nt n := by
  revert r
  rw [hideL_filter D]
  intro r h
  obtain ⟨u, v, w, h1, h2, h3, -⟩ := pick_split hn h
  exact ⟨u, v, w, h1, h2, h3⟩

/-- **The place of the content of a `script` or `style` element** (sec-raw-text-elements). -/
theorem raw_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : Q C₁.S X₁ C₂.S X₂ F₁ F₂ NT.RegularElement i₁ j₁ c₁ i₂ j₂ c₂) {r₁ r₂ q₁ q₂ : _}
    (h₁ : pick? [.nt NT.StartTag] (hideL c₁) = some r₁)
    (h₂ : pick? [.nt NT.StartTag] (hideL c₂) = some r₂)
    (g₁ : pick? [.nt NT.ElementName] (hideL c₁) = some q₁)
    (g₂ : pick? [.nt NT.ElementName] (hideL c₂) = some q₂)
    (hq : C₁.textOf q₁.1 = C₂.textOf q₂.1)
    (hn : C₂.textOf q₂.1 = "script" ∨ C₂.textOf q₂.1 = "style")
    (hs : C₂.startsWith r₂.1.stop "/>" = false) :
    gSpan m₁ ⟨r₁.1.stop + 1, j₁ - ((C₂.textOf q₂.1).length + 3)⟩ =
      gSpan m₂ ⟨r₂.1.stop + 1, j₂ - ((C₂.textOf q₂.1).length + 3)⟩ := by
  have hs₁ := (selfClosing_rel E.toInputs h.n (by decide) h₁ h₂).trans hs
  obtain ⟨w₁, w₂, p₁, a₁, hi, t1, t2, -, hp⟩ := tag_rel E.toInputs h.n (by decide) h₁ h₂
  have e : stringToCps "/>" = [47, 62] := by decide
  have hs' : litAt C₂.S false [47, 62] r₂.1.stop = false := by rw [← e]; exact hs
  have hs₁' : litAt C₁.S false [47, 62] r₁.1.stop = false := by rw [← e]; exact hs₁
  have hns : ¬ (NT.ElementName = NT.OptionalWhiteSpace ∨ NT.ElementName = NT.RequiredWhiteSpace) := by
    decide
  have hns' : ¬ (NT.StartTag = NT.OptionalWhiteSpace ∨ NT.StartTag = NT.RequiredWhiteSpace) := by decide
  obtain ⟨-, ⟨⟨⟨-, z1, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨-, z2, b', Γ', Δ', hb', m2⟩, D₂⟩, -⟩, x₁, x₂, y₁, y₂, P⟩ := h
  have shape : ∀ {C : Ctx} {X : Ext} (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {c : Forest}
      {b : Expr} {Γ Δ : Env} {r q}, grammar.rules[NT.RegularElement]? = some b →
      MatchT visible C.S X b i Γ (some (j, Δ, c)) → j ≤ C.S.size →
      pick? [.nt NT.StartTag] (hideL c) = some r → pick? [.nt NT.ElementName] (hideL c) = some q →
      (C.textOf q.1 = "script" ∨ C.textOf q.1 = "style") → litAt C.S false [47, 62] r.1.stop = false →
      DerL C.S X c → ∃ t v, c = [t, v] ∧ r.1.stop = v.stop ∧
        v.stop + 1 + ((C.textOf q.1).length + 3) ≤ j ∧
        ∃ l, slice C.S t.start t.stop = l ∧ l ∈ rawNames := by
    intro C X hX i j c b Γ Δ r q hb hm hj hr hq hn hs D
    have T := tiled_of_match visible_hidden hX hm rfl
    obtain ⟨u, v, w, hc, e1, l1⟩ := pick_splitH hns' D hr
    obtain ⟨u', v', w', hc', e2, l2⟩ := pick_splitH hns D hq
    rw [e2] at hn
    have hraw := raw_name hn
    have hv' : v' ∈ c := by rw [hc']; simp
    obtain ⟨o, ho, lo, hs2⟩ := raw_shape hX hb (Nat.le_trans T.le hj) hm hv' l2 hraw
    have hv : v = o := by
      have : v ∈ [v', o] := by rw [← ho, hc]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h
      · rw [h, l2] at l1; cases l1
      · exact h
    subst hv
    have st : r.1.stop = v.stop := by rw [e1]; cases v <;> rfl
    rw [st] at hs
    have hv2 : v'.stop ≤ C.S.size := by
      rw [ho] at T
      have := T.2; have := T.2.2.le; have := T.2.1; omega
    have hlen : (C.textOf q.1).length = v'.stop - v'.start := by
      rw [e2, show C.textOf (hid v') = cpsToString (slice C.S v'.start v'.stop) by cases v' <;> rfl]
      simp only [cpsToString, String.length_ofList, List.length_map, slice_length C.S hv2]
    refine ⟨v', v, ho, st, ?_, _, rfl, hraw⟩
    rw [hlen]
    exact hs2.resolve_left (by rw [hs]; simp)
  obtain ⟨t₁, v₁, rfl, s₁, k₁, _, _, -⟩ := shape E.ext₁ hb m1 z1 h₁ g₁ (hq ▸ hn) hs₁' D₁
  obtain ⟨t₂, v₂, rfl, s₂, k₂, l, hl₂, hl₃⟩ := shape E.ext₂ hb' m2 z2 h₂ g₂ hn hs' D₂
  rw [hq] at k₁
  have hsl : slice C₁.S r₁.1.stop j₁ = slice C₂.S r₂.1.stop j₂ := by
    have hle : i₁ ≤ C₁.S.size := Nat.le_trans (tiled_of_match visible_hidden E.ext₁ m1 rfl).le z1
    have hm' : ∃ t ∈ [t₁, v₁], t.label = .nt NT.ElementName ∧ slice C₁.S t.start t.stop ∈ rawNames := by
      obtain ⟨u, v, w, h1, e, l⟩ := pick_splitH hns D₁ g₁
      refine ⟨v, by rw [h1]; simp, l, raw_name ?_⟩
      rw [← e, hq]; exact hn
    obtain ⟨t, ht, hl, hr⟩ := hm'
    obtain ⟨l, hl⟩ := raw_items E.ext₁ hb hle m1 ht hl hr hp
    exact (items_chars hl).2.trans (items_chars (hi ▸ hl)).2.symm
  have hlen := len_eq hsl z1 z2
  have T1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have T2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  rw [s₁, s₂] at hlen ⊢
  let L₁ := ch (t₁.start - i₁) ++ (flatT t₁ ++ (ch (v₁.start - t₁.stop) ++ flatT v₁))
  let L₂ := ch (t₂.start - i₂) ++ (flatT t₂ ++ (ch (v₂.start - t₂.stop) ++ flatT v₂))
  have f₁ : flatL i₁ j₁ [t₁, v₁] = L₁ ++ ch (j₁ - v₁.stop) := by simp [flatL, L₁]
  have f₂ : flatL i₂ j₂ [t₂, v₂] = L₂ ++ ch (j₁ - v₁.stop) := by rw [hlen]; simp [flatL, L₂]
  have hL : sh (x₁ ++ L₁) = sh (x₂ ++ L₂) := by
    have := P.m
    rw [f₁, f₂, sh_append L₁, sh_append L₂] at this
    rw [sh_append x₁ L₁, sh_append x₂ L₂, P.a, List.append_cancel_right this]
  have n₁ : len (x₁ ++ L₁) = v₁.stop := by
    have := len_flatL E.ext₁ D₁ T1
    rw [f₁, len_append, len_ch] at this
    have := T1.le
    rw [len_append, P.l₁]; omega
  have n₂ : len (x₂ ++ L₂) = v₂.stop := by
    have := len_flatL E.ext₂ D₂ T2
    rw [f₂, len_append, len_ch] at this
    have := T2.le
    rw [len_append, P.l₂]; omega
  have F1 : F₁ = (x₁ ++ L₁) ++ (ch (j₁ - v₁.stop) ++ y₁) := by rw [P.f₁, f₁]; simp only [List.append_assoc]
  have F2 : F₂ = (x₂ ++ L₂) ++ (ch (j₁ - v₁.stop) ++ y₂) := by rw [P.f₂, f₂]; simp only [List.append_assoc]
  generalize (C₂.textOf q₂.1).length = len at k₁ k₂ ⊢
  have S := sat_ch (m := j₁ - v₁.stop) (k := 1) hL P.z (.inl (by omega))
  have A := eat_ch (z₁ := y₁) (z₂ := y₂) (m := j₁ - v₁.stop) (k := j₁ - v₁.stop - (len + 3)) hL (by omega)
    (.inl (by omega))
  rw [← F1, ← F2, n₁, n₂] at S A
  rw [show v₁.stop + (j₁ - v₁.stop - (len + 3)) = j₁ - (len + 3) by omega,
    show v₂.stop + (j₁ - v₁.stop - (len + 3)) = j₂ - (len + 3) by omega] at A
  exact E.agree.span S A

/-- **The type parameters and the parameters of a snippet with their positions**
    (sec-snippet-block-syntax). -/
theorem params_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {p : Nat} {t₁ t₂ : PNode}
    (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.ext .snippetParameters].contains t₁.label = true)
    (he : enT p (.ext .snippetParameters) = true) :
    (paramsOf C₁ t₁).1 = (paramsOf C₂ t₂).1 ∧ gJs m₁ (paramsOf C₁ t₁).2 = gJs m₂ (paramsOf C₂ t₂).2 := by
  have hlab : t₁.label = .ext .snippetParameters := by simpa using hl
  have hso : solidLabel t₁.label = true := by rw [hlab]; rfl
  have hend := h.e E (by rw [hlab]; exact he)
  have hT := h.h.text E.toInputs (fun n hn => by rw [hlab] at hn; cases hn)
  have hlen := len_eq hT.text hT.in₁ hT.in₂
  rcases h.h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, q1, q2, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, q1, q2, q3, q4, q5, -⟩
  · rw [q1] at hlab; cases hlab
  rw [q1] at hlab
  cases hlab
  obtain ⟨r1, r2⟩ := params_rel E.toInputs q3 q4 q5
  have hpar := E.par₁ _ _ q3
  have ha := fun k hk => h.char_s E hso (k := k) hk
  rw [q1, q2] at ha hend hlen ⊢
  refine ⟨r1, ?_⟩
  simp only [eJs, Js.mk.injEq] at r2
  simp only [PNode.start, PNode.stop] at ha hend hlen
  have key : ∃ k, a₁ + k < b₁ ∧ (paramsOf C₁ (.ext .snippetParameters a₁ b₁)).2.span = ⟨a₁ + k, b₁⟩ ∧
      (paramsOf C₂ (.ext .snippetParameters a₂ b₂)).2.span = ⟨a₂ + k, b₂⟩ := by
    have hsz := (E.ext₂ _ _ _ q4).2.1
    have hle₂ := (E.ext₂ _ _ _ q4).1
    have hsz₁ := (E.ext₁ _ _ _ q3).2.1
    have htx := r2.2.2
    have L₁ : ∀ x, C₁.str x b₁ = cpsToString (slice C₁.S x b₁) := fun _ => rfl
    obtain ⟨x, hx, hx'⟩ : ∃ x, x < b₁ ∧ a₁ ≤ x ∧
        paramsOf C₁ (.ext .snippetParameters a₁ b₁) = ((paramsOf C₁ (.ext .snippetParameters a₁ b₁)).1, C₁.js .parameters x b₁) := by
      have hlt : a₁ < b₁ := by
        have k₁ := E.ext₁ _ _ _ q3
        rcases Nat.eq_or_lt_of_le k₁.1 with h | h
        · exact absurd (k₁.2.2 h.symm) (by decide)
        · exact h
      by_cases hc : (C₁.at? a₁ == some 60) = true
      · refine ⟨_, hpar (by simpa [Ctx.at?] using hc), ?_, ?_⟩
        · have h2 : angleClose C₁.S a₁ + 1 ≤ C₁.skipWs (angleClose C₁.S a₁ + 1) := Nat.le_add_right _ _
          have h3 : a₁ ≤ angleClose C₁.S a₁ := by
            unfold angleClose
            split
            · rename_i p hs; have := scan_ge hs; omega
            · omega
          omega
        · simp only [paramsOf, PNode.start, PNode.stop, hc, ite_true]
      · refine ⟨a₁, hlt, Nat.le_refl _, ?_⟩
        simp only [paramsOf, PNode.start, PNode.stop, hc, ite_false, Bool.false_eq_true]
    obtain ⟨y, hy⟩ : ∃ y, paramsOf C₂ (.ext .snippetParameters a₂ b₂) =
        ((paramsOf C₂ (.ext .snippetParameters a₂ b₂)).1, C₂.js .parameters y b₂) := by
      by_cases hc : (C₂.at? a₂ == some 60) = true
      · exact ⟨_, by simp only [paramsOf, PNode.start, PNode.stop, hc, ite_true]; rfl⟩
      · exact ⟨_, by simp only [paramsOf, PNode.start, PNode.stop, hc, ite_false, Bool.false_eq_true]; rfl⟩
    rw [hx'.2, hy] at htx ⊢
    have e := congrArg String.length htx
    have l1 : (C₁.js .parameters x b₁).text.length = b₁ - x := str_len C₁ hsz₁
    have l2 : (C₂.js .parameters y b₂).text.length = b₂ - y := str_len C₂ hsz
    rw [l1, l2] at e
    refine ⟨x - a₁, by omega, ?_, ?_⟩
    · simp only [Ctx.js, Span.mk.injEq, and_true]; omega
    · simp only [Ctx.js, Span.mk.injEq, and_true]; omega
  obtain ⟨k, hk, s1, s2⟩ := key
  simp only [gJs, r2.1, r2.2.2, s1, s2, E.agree.span (ha k (.inl hk)) hend]

end

end SvelteSyntax.Pkg00Front16
