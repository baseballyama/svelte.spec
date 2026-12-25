/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: the comparison of `Pkg17Styling01Cut.lean`
  for comments, escapes, strings, URLs and values (sec-style-sheet-syntax-top,
  sec-style-sheet-syntax-values). A comment, string or URL that the content does not finish makes
  every enclosing value fail when the content is read as a text of its own.
-/
import SvelteSyntax.Pkg17Styling01Cut

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- `j` is the end of the text, or the `\` at its end (`CssValueEscape` needs a code point after
    the `\`, sec-style-sheet-syntax-values). -/
def EndAt (U : Array Nat) (j : Nat) : Prop :=
  U[j]? = none ∨ (U[j]? = some 92 ∧ U[j + 1]? = none)

section
variable {U T : Array Nat} {m : Nat}

/-- `CssValueEscape` (sec-style-sheet-syntax-values). -/
theorem c144 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 144) i ∨
    (run U (.ref 144) i = none ∧ EndAt U i ∧ run T (.ref 144) i = some (m + 1)) := by
  unfold SAME
  rw [r144, r144]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · unfold ch
    rw [C.same i hlt]
    split
    · rename_i h
      rcases Nat.lt_or_eq_of_le (show i + 1 ≤ m from hlt) with h1 | h1
      · obtain ⟨c, hc⟩ : ∃ c, T[i + 1]? = some c := by
          have : i + 1 < T.size := by have := lt_of_getElem? C.lt; omega
          exact ⟨T[i + 1], by simp [this]⟩
        left
        simp only [Option.bind_some, any_eq hc, any_eq ((C.same _ h1).trans hc), Option.some.injEq, true_and]
        intro j hj; omega
      · right
        have e : U[i + 1]? = none := C.none (by omega)
        refine ⟨by simp [any_end e], .inr ⟨(C.same i hlt).trans h, e⟩, ?_⟩
        have : T[i + 1]? = some 60 := h1 ▸ C.lt
        rw [h1] at this ⊢
        exact any_eq this
    · left; simp
  · left
    simp [ch, C.none (Nat.le_refl _), C.lt]

/-- A negated class without `<` (sec-match step 2). -/
theorem cNeg (C : Cut U T m) {rs : List (Nat × Nat)} (h60 : inRanges 60 rs = false) {i : Nat}
    (hi : i ≤ m) : SAME U T m (.cls true rs) i ∨
    (i = m ∧ run U (.cls true rs) i = none ∧ run T (.cls true rs) i = some (m + 1)) := by
  unfold SAME
  rw [run_cls, run_cls]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · left
    unfold clsStep
    rw [C.same i hlt]
    refine ⟨rfl, fun j hj => ?_⟩
    split at hj
    · split at hj
      · cases hj; exact hlt
      · cases hj
    · cases hj
  · right
    simp [clsStep, C.none (Nat.le_refl _), C.lt, h60]

/-- An escape or a code point of a negated class: the items of a string, a URL or a quoted
    attribute value (sec-style-sheet-syntax-values). -/
theorem cItem (C : Cut U T m) {rs : List (Nat × Nat)} (h60 : inRanges 60 rs = false)
    (h92 : inRanges 92 rs = true) (ho : okE (.choice (.ref 144) (.cls true rs)) = true) {i : Nat}
    (hi : i ≤ m) : SAME U T m (.choice (.ref 144) (.cls true rs)) i ∨
    (run U (.choice (.ref 144) (.cls true rs)) i = none ∧ EndAt U i ∧
      run T (.choice (.ref 144) (.cls true rs)) i = some (m + 1)) := by
  rcases c144 C hi with h | ⟨h1, h2, h3⟩
  · rcases cNeg C h60 hi with h' | ⟨rfl, h1', h2'⟩
    · exact .inl (same_choice ho h fun _ => h')
    · have hU : U[i]? = none := C.none (Nat.le_refl _)
      have : run U (.ref 144) i = none := by rw [r144]; simp [ch, hU]
      right
      rw [run_choice ho, run_choice ho, ← h.1, this, h1', h2']
      exact ⟨rfl, .inl hU, rfl⟩
  · right
    rw [run_choice ho, run_choice ho, h1, h3, run_cls]
    refine ⟨?_, h2, rfl⟩
    rcases h2 with h2 | h2 <;> simp [clsStep, h2, h92]

theorem endAt_nil {j c : Nat} (h : EndAt U j) (hc : c ≠ 92) : ch U c j = none := by
  rcases h with h | h <;> simp [ch, h, Ne.symm hc]

theorem endAt_cls {j rs} (h : EndAt U j) (hc : inRanges 92 rs = false) : clsStep U false rs j = none := by
  rcases h with h | h <;> simp [clsStep, h, hc]

theorem endAt_lit {j : Nat} {c : Nat} {l : List Nat} {ci} (h : EndAt U j) (hc : c ≠ 92) (hc' : lowerAscii c ≠ 92) :
    litStep U (c :: l) ci j = none := by
  have h92 : lowerAscii 92 = 92 := rfl
  rcases h with h | h <;> cases ci <;> simp [litStep, litAt, h, h92, Ne.symm hc, Ne.symm hc']

theorem endAt_url {j : Nat} (h : EndAt U j) : run U (.ref 148) j = none := by
  rw [r148, endAt_lit h (by decide) (by decide)]
  rcases h with h | h
  · simp [ch, h]
  · simp [ch, h, litStep, litAt]

/-- `CssComment`: a comment that the content does not finish (sec-style-sheet-syntax-top). -/
theorem c134 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SREL U T m (.ref 134) i := by
  rw [srel_ref (b := rule134) (by decide +kernel) rfl]
  unfold rule134
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hi))) fun j hj _ _ => ?_
  refine srel_seq (by decide +kernel) ?_ fun k hk _ _ => (safe_same C (hi := hk)).srel
  refine star_dead (a := op134) (by decide +kernel) (fun k _ hk => ?_) j (Nat.zero_le _) hj
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · left
    refine same_seq (by decide +kernel) (safe_same C (hi := hk)) fun n hn h1 h2 => ?_
    have : n = k := by
      rw [run_not (by decide +kernel)] at h1; split at h1 <;> simp_all
    subst this
    unfold SAME
    have hT : ∃ c, T[n]? = some c := by
      have : n < T.size := by have := lt_of_getElem? C.lt; omega
      exact ⟨T[n], by simp [this]⟩
    obtain ⟨c, hc⟩ := hT
    rw [run_any, run_any, any_eq hc, any_eq ((C.same _ hlt).trans hc)]
    refine ⟨rfl, fun j hj => ?_⟩
    cases hj; exact hlt
  · right
    have hU : U[k]? = none := C.none (Nat.le_refl _)
    have hop : run U op134 k = none := by rw [op134_eq]; simp [any_end hU, litStep, litAt, hU]
    refine ⟨fun n hn => ?_, fun _ => ⟨k + 1, ?_, Nat.lt_succ_self _⟩⟩
    · rw [run_star (by decide +kernel), hop] at hn
      cases hn
      simp [run_lit, litStep, litAt, hU]
    · rw [op134_eq]; simp [any_eq C.lt, litStep, litAt, C.lt]

/-- A comment on which the two texts differ begins with `/*` (sec-style-sheet-syntax-top). -/
theorem c134_start (C : Cut U T m) {i : Nat} (hi : i ≤ m) (h : ¬ SAME U T m (.ref 134) i) :
    U[i]? = some 47 ∧ U[i + 1]? = some 42 ∧ run U (.ref 134) i = none := by
  have hs := safe_same C (e := .lit [47, 42] false) (hi := hi)
  have h1 : run U (.lit [47, 42] false) i ≠ none := by
    intro h1
    apply h
    have h2 := hs.1 ▸ h1
    rw [run_lit] at h1 h2
    unfold SAME
    rw [r134, r134, h1, h2]; simp
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h1
  rw [run_lit, lit2_some] at hj
  exact ⟨hj.1, hj.2.1, ((c134 C hi).resolve_left h).1⟩

/-- An alternative that begins with a literal code point: the texts differ on it only after that
    code point (sec-match steps 7 and 8). -/
theorem c_ch (C : Cut U T m) {c : Nat} {e : Expr} (hc : c ≠ 60)
    (ho : okE (.seq (.lit [c] false) e) = true) {i : Nat} (hi : i ≤ m)
    (h : U[i]? = some c → i + 1 ≤ m → SREL U T m e (i + 1)) :
    SREL U T m (.seq (.lit [c] false) e) i ∧
      (¬ SAME U T m (.seq (.lit [c] false) e) i → U[i]? = some c) := by
  have hs : SAME U T m (.lit [c] false) i := by
    have := litStep_same C (l := [c]) (ci := false) hi (by
      simp [safeE, safeLit, Ne.symm hc])
    unfold SAME; rw [run_lit, run_lit]; exact this
  refine ⟨srel_seq ho (.inl hs) fun j hj h1 _ => ?_, fun hn => ?_⟩
  · rw [run_lit1, ch_some] at h1
    obtain ⟨h1, rfl⟩ := h1
    exact h h1 hj
  · by_cases hU : U[i]? = some c
    · exact hU
    · exfalso; apply hn
      have h1 : run U (.lit [c] false) i = none := by rw [run_lit1, ch_none]; exact hU
      unfold SAME
      rw [run_seq ho, run_seq ho, h1, ← hs.1, h1]; simp

theorem run148_lt {S : Array Nat} {i j : Nat} (h : run S (.ref 148) i = some j) : i < j := by
  have ho : okE (.star (.ref 148)) = true := by decide +kernel
  exact run_lt ho h

/-- The five states of a string or URL (sec-style-sheet-syntax-values): each fails, read as a text
    of its own, when the content does not close it. -/
theorem cExc (C : Cut U T m) : ∀ n i, i ≤ m → m - i = n →
    SREL U T m (.ref 149) i ∧ SREL U T m (.ref 150) i ∧ SREL U T m (.ref 151) i ∧
    SREL U T m (.ref 152) i ∧ SREL U T m (.ref 153) i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hi hn
  have next : ∀ j, i < j → j ≤ m → SREL U T m (.ref 149) j ∧ SREL U T m (.ref 150) j ∧
      SREL U T m (.ref 151) j ∧ SREL U T m (.ref 152) j ∧ SREL U T m (.ref 153) j :=
    fun j h1 h2 => ih (m - j) (by omega) j h2 rfl
  -- a repetition of items ends in the short text where the continuation `k` fails
  have items : ∀ (rs : List (Nat × Nat)) (k : Expr), inRanges 60 rs = false → inRanges 92 rs = true →
      okE (.star (.choice (.ref 144) (.cls true rs))) = true →
      (∀ j, EndAt U j → run U k j = none) →
      SAME U T m (.star (.choice (.ref 144) (.cls true rs))) i ∨
        DEAD U T m k (.star (.choice (.ref 144) (.cls true rs))) i := by
    intro rs k h1 h2 ho hk
    refine star_dead ho (fun j _ hj => ?_) i (Nat.zero_le _) hi
    rcases cItem C h1 h2 (okE_star ho) hj with h | ⟨h3, h4, h5⟩
    · exact .inl h
    · refine .inr ⟨fun n hn => ?_, fun _ => ⟨_, h5, Nat.lt_succ_self _⟩⟩
      rw [run_star ho, h3] at hn; cases hn; exact hk _ h4
  have itemsU : ∀ (rs : List (Nat × Nat)) (k : Expr), inRanges 60 rs = false → inRanges 92 rs = true →
      okE (.star (.seq (.not (.ref 148)) (.choice (.ref 144) (.cls true rs)))) = true →
      okE (.seq (.not (.ref 148)) (.choice (.ref 144) (.cls true rs))) = true →
      okE (.choice (.ref 144) (.cls true rs)) = true →
      (∀ j, EndAt U j → run U k j = none) →
      SAME U T m (.star (.seq (.not (.ref 148)) (.choice (.ref 144) (.cls true rs)))) i ∨
        DEAD U T m k (.star (.seq (.not (.ref 148)) (.choice (.ref 144) (.cls true rs)))) i := by
    intro rs k h1 h2 ho ho1 ho2 hk
    refine star_dead ho (fun j _ hj => ?_) i (Nat.zero_le _) hi
    have hs := safe_same C (e := .not (.ref 148)) (hi := hj)
    have hnot : ∀ {S n}, run S (.not (.ref 148)) j = some n → n = j := by
      intro S n h; rw [run_not (by decide +kernel)] at h; split at h <;> simp_all
    rcases cItem C h1 h2 ho2 hj with h | ⟨h3, h4, h5⟩
    · refine .inl (same_seq ho1 hs fun n _ hn _ => ?_)
      rw [hnot hn]; exact h
    · have hu := endAt_url h4
      have e1 : run U (.not (.ref 148)) j = some j := by rw [run_not (by decide +kernel), hu]; rfl
      have e2 : run T (.not (.ref 148)) j = some j := hs.1 ▸ e1
      refine .inr ⟨fun n hn => ?_, fun _ => ⟨m + 1, ?_, Nat.lt_succ_self _⟩⟩
      · rw [run_star ho, run_seq ho1, e1] at hn
        simp only [Option.bind_some, h3, Option.some.injEq] at hn
        subst hn; exact hk _ h4
      · rw [run_seq ho1, e2]; exact h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [srel_ref (b := rule149) (by decide +kernel) rfl]
    unfold rule149
    refine srel_seq (by decide +kernel) (items _ _ (by decide) (by decide) (by decide +kernel) ?_) ?_
    · intro j hj
      simp (disch := decide +kernel) only [run_choice, run_seq', run_lit1, endAt_nil hj,
        Option.bind_none, Option.or_none]
    · intro j hj h1 _
      have hij := run_le (by decide +kernel) h1
      refine srel_choice (by decide +kernel) (safe_same C (hi := hj)).srel (fun _ => ?_)
        (fun h => absurd (safe_same C (hi := hj)) h)
      have a := c_ch C (c := 39) (e := .ref 150) (by decide) (by decide +kernel) hj
        fun _ h2 => (next (j + 1) (by omega) h2).2.1
      have b := c_ch C (c := 34) (e := .ref 151) (by decide) (by decide +kernel) hj
        fun _ h2 => (next (j + 1) (by omega) h2).2.2.1
      refine srel_choice (by decide +kernel) a.1 (fun _ => b.1) fun h => ?_
      rw [run_seq (by decide +kernel), run_lit1, ch_ne (a.2 h) (by decide)]; rfl
  · rw [srel_ref (b := rule150) (by decide +kernel) rfl]
    unfold rule150
    refine srel_seq (by decide +kernel) (items _ _ (by decide) (by decide) (by decide +kernel) ?_) ?_
    · intro j hj
      simp (disch := decide +kernel) only [run_choice, run_seq', run_lit1, endAt_nil hj,
        Option.bind_none, Option.or_none]
    · intro j hj h1 _
      have hij := run_le (by decide +kernel) h1
      have a := c_ch C (c := 39) (e := .ref 149) (by decide) (by decide +kernel) hj
        fun _ h2 => (next (j + 1) (by omega) h2).1
      have b := c_ch C (c := 41) (e := .ref 152) (by decide) (by decide +kernel) hj
        fun _ h2 => (next (j + 1) (by omega) h2).2.2.2.1
      refine srel_choice (by decide +kernel) a.1 (fun _ => b.1) fun h => ?_
      rw [run_seq (by decide +kernel), run_lit1, ch_ne (a.2 h) (by decide)]; rfl
  · rw [srel_ref (b := rule151) (by decide +kernel) rfl]
    unfold rule151
    refine srel_seq (by decide +kernel) (items _ _ (by decide) (by decide) (by decide +kernel) ?_) ?_
    · intro j hj
      simp (disch := decide +kernel) only [run_choice, run_seq', run_lit1, endAt_nil hj,
        Option.bind_none, Option.or_none]
    · intro j hj h1 _
      have hij := run_le (by decide +kernel) h1
      have a := c_ch C (c := 34) (e := .ref 149) (by decide) (by decide +kernel) hj
        fun _ h2 => (next (j + 1) (by omega) h2).1
      have b := c_ch C (c := 41) (e := .ref 153) (by decide) (by decide +kernel) hj
        fun _ h2 => (next (j + 1) (by omega) h2).2.2.2.2
      refine srel_choice (by decide +kernel) a.1 (fun _ => b.1) fun h => ?_
      rw [run_seq (by decide +kernel), run_lit1, ch_ne (a.2 h) (by decide)]; rfl
  · rw [srel_ref (b := rule152) (by decide +kernel) rfl]
    unfold rule152
    refine srel_seq (by decide +kernel) (itemsU _ _ (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_) ?_
    · intro j hj
      simp (disch := decide +kernel) only [run_choice, run_seq', run_lit1, endAt_nil hj,
        endAt_url hj, Option.bind_none, Option.or_none]
    · intro j hj h1 _
      have hij := run_le (by decide +kernel) h1
      refine srel_choice (by decide +kernel) (safe_same C (hi := hj)).srel (fun _ => ?_)
        (fun h => absurd (safe_same C (hi := hj)) h)
      refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun k hk h2 _ => ?_
      have := run148_lt h2
      exact (next k (by omega) hk).2.1
  · rw [srel_ref (b := rule153) (by decide +kernel) rfl]
    unfold rule153
    refine srel_seq (by decide +kernel) (itemsU _ _ (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_) ?_
    · intro j hj
      simp (disch := decide +kernel) only [run_choice, run_seq', run_lit1, endAt_nil hj,
        endAt_url hj, Option.bind_none, Option.or_none]
    · intro j hj h1 _
      have hij := run_le (by decide +kernel) h1
      refine srel_choice (by decide +kernel) (safe_same C (hi := hj)).srel (fun _ => ?_)
        (fun h => absurd (safe_same C (hi := hj)) h)
      refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun k hk h2 _ => ?_
      have := run148_lt h2
      exact (next k (by omega) hk).2.2.1

/-! ## Values -/

section items
variable {S : Array Nat}

theorem litci_some {c i j : Nat} : litStep S [c] true i = some j ↔
    ∃ d, S[i]? = some d ∧ lowerAscii d = lowerAscii c ∧ j = i + 1 := by
  unfold litStep
  cases h : S[i]? with
  | none => simp [litAt, h]
  | some d =>
    simp only [litAt, h]
    constructor
    · intro hh; simp at hh; exact ⟨d, rfl, hh.1, hh.2.symm⟩
    · rintro ⟨_, h0, h1, rfl⟩; cases h0; simp [h1]

/-- The letters of `url(` are ASCII case-insensitive (sec-grammar-notation-expressions). -/
theorem lower_letter {d c : Nat} (hc : 97 ≤ c) (hc' : c ≤ 122) (h : lowerAscii d = lowerAscii c) :
    d = c ∨ d + 32 = c := by
  unfold lowerAscii at h
  split at h <;> split at h <;> omega

/-- A URL opens at a `u` or at `\u` (`CssValueUrlOpen`, sec-style-sheet-syntax-values). -/
theorem url_start {i j : Nat} (h : run S (.ref 147) i = some j) :
    S[i]? = some 117 ∨ S[i]? = some 85 ∨ S[i]? = some 92 := by
  rw [r147] at h
  obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h
  rcases Option.or_eq_some_iff.mp hp with hp | ⟨_, hp⟩
  · obtain ⟨d, hd, hl, _⟩ := litci_some.mp hp
    rcases lower_letter (by decide) (by decide) hl with rfl | h
    · exact .inl hd
    · obtain rfl : d = 85 := by omega
      exact .inr (.inl hd)
  · obtain ⟨q, hq, _⟩ := Option.bind_eq_some_iff.mp hp
    exact .inr (.inr (ch_some.mp hq).1)

theorem url_none {i c : Nat} (h : S[i]? = some c) (h1 : c ≠ 117) (h2 : c ≠ 85) (h3 : c ≠ 92) :
    run S (.ref 147) i = none := by
  cases hr : run S (.ref 147) i with
  | none => rfl
  | some j => rcases url_start hr with h' | h' | h' <;> (rw [h] at h'; simp_all)

theorem url_none_end {i : Nat} (h : S[i]? = none) : run S (.ref 147) i = none := by
  cases hr : run S (.ref 147) i with
  | none => rfl
  | some j => rcases url_start hr with h' | h' | h' <;> simp [h] at h'

theorem cmt_start {i j : Nat} (h : run S (.ref 134) i = some j) : S[i]? = some 47 := by
  rw [r134] at h
  obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h
  exact (lit2_some.mp hp).1

theorem cmt_none {i : Nat} (h : S[i]? ≠ some 47) : run S (.ref 134) i = none := by
  cases hr : run S (.ref 134) i with
  | none => rfl
  | some j => exact absurd (cmt_start hr) h

/-- The items of a value do not change where it ends (`CssValue`, sec-style-sheet-syntax-values). -/
theorem v_step {i j : Nat} (h : run S (.ref 143) i = some j) :
    run S (.ref 142) i = run S (.ref 142) j := by
  rw [r142, r142, run_star (by decide +kernel), h]

theorem v_steps {i j : Nat} (h : Steps (run S (.ref 143)) i j) :
    run S (.ref 142) i = run S (.ref 142) j := by
  induction h with
  | refl => rfl
  | step h1 _ ih => rw [v_step h1, ih]

/-- A value ends where no item matches, if one of `;`, `{`, `}` is there
    (sec-style-sheet-syntax-values). -/
theorem v_stop {i : Nat} (h : run S (.ref 143) i = none) :
    run S (.ref 142) i = (clsStep S false [(59, 59), (123, 123), (125, 125)] i).map fun _ => i := by
  rw [r142, run_star (by decide +kernel), h]; rfl

/-- A comment outside strings and URLs is an item of the value (sec-style-sheet-syntax-values). -/
theorem item_cmt {i j : Nat} (h : run S (.ref 134) i = some j) : run S (.ref 143) i = some j := by
  have h47 := cmt_start h
  rw [r143, r146, r145, url_none h47 (by decide) (by decide) (by decide)]
  simp [r144, h, ch, h47, clsStep, inRanges]

/-- An ordinary code point is an item of the value (sec-style-sheet-syntax-values). -/
theorem item_plain {i c : Nat} (h : S[i]? = some c) (hc : c ∉ [34, 39, 59, 92, 123, 125, 47])
    (hu : run S (.ref 147) i = none) : run S (.ref 143) i = some (i + 1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  have hcm : run S (.ref 134) i = none := cmt_none (by rw [h]; simpa using h7)
  have hr : inRanges c [(34, 34), (39, 39), (59, 59), (92, 92), (123, 123), (125, 125)] = false := by
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hq : inRanges c [(34, 34), (39, 39)] = false := by
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [r143, r146, r145, hu]
  simp [r144, hcm, ch, h, h1, h2, h4, clsStep, hr, hq, litStep, litAt, h7]

/-- An escape is an item of the value (sec-style-sheet-syntax-values). -/
theorem item_esc {i d : Nat} (h : S[i]? = some 92) (h' : S[i + 1]? = some d)
    (hu : run S (.ref 147) i = none) : run S (.ref 143) i = some (i + 2) := by
  rw [r143, r146, r145, hu]
  simp [r144, ch, h, clsStep, inRanges, any_eq h']

end items

/-- In the content read as a text of its own, a value does not end if it reaches a comment that is
    not finished (sec-style-sheet-syntax-values). -/
theorem vn_cmt {j : Nat} (h1 : U[j]? = some 47) (h2 : U[j + 1]? = some 42)
    (h3 : run U (.ref 134) j = none) : run U (.ref 143) j = none ∧ run U (.ref 142) j = none := by
  have h : run U (.ref 143) j = none := by
    rw [r143, r146, r145, url_none h1 (by decide) (by decide) (by decide)]
    simp [r144, h3, ch, h1, h2, clsStep, inRanges, litStep, litAt]
  refine ⟨h, ?_⟩
  rw [v_stop h]; simp [clsStep, h1, inRanges]

theorem endAt_url' {j : Nat} (h : EndAt U j) : run U (.ref 147) j = none := by
  rw [r147, endAt_lit h (by decide) (by decide)]
  rcases h with h | h
  · simp [ch, h]
  · simp [ch, h, litStep, litAt]

theorem vn_end {j : Nat} (h : EndAt U j) : run U (.ref 143) j = none ∧ run U (.ref 142) j = none := by
  have h' : run U (.ref 143) j = none := by
    have hc : run U (.ref 134) j = none := cmt_none (by rcases h with h | h <;> simp [h])
    rw [r143, r146, r145, endAt_url' h]
    rcases h with h | h
    · simp [r144, hc, ch, h, clsStep]
    · simp [r144, hc, ch, h, clsStep, inRanges, any_end h.2]
  refine ⟨h', ?_⟩
  rw [v_stop h']
  rcases h with h | h <;> simp [clsStep, h, inRanges]

/-- Comments one after the other: the texts agree, or the content does not finish one of them. -/
theorem cCmts : ∀ n i, i ≤ m → m - i = n → SAME U T m (.star (.ref 134)) i ∨
    ∃ j, Steps (run U (.ref 134)) i j ∧ ¬ SAME U T m (.ref 134) j ∧ j ≤ m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hi hn
  have ho : okE (.star (.ref 134)) = true := by decide +kernel
  by_cases hs : SAME U T m (.ref 134) i
  · cases hr : run T (.ref 134) i with
    | none => left; unfold SAME; rw [run_star ho, run_star ho, hs.1, hr]; simp [hi]
    | some j =>
      have hlt := run_lt ho hr
      have hj := hs.2 j hr
      rcases ih (m - j) (by omega) j hj rfl with h | ⟨k, h1, h2⟩
      · left; unfold SAME; rw [run_star ho, run_star ho, hs.1, hr]; exact h
      · exact .inr ⟨k, .step (hs.1 ▸ hr) h1, h2⟩
  · exact .inr ⟨i, .refl, hs, hi⟩

theorem cStarCmt (C : Cut U T m) {k : Expr} {i : Nat} (hi : i ≤ m)
    (hk : ∀ j, U[j]? = some 47 → run U k j = none) :
    SAME U T m (.star (.ref 134)) i ∨ DEAD U T m k (.star (.ref 134)) i := by
  have ho : okE (.star (.ref 134)) = true := by decide +kernel
  refine star_dead ho (fun j _ hj => ?_) i (Nat.zero_le _) hi
  by_cases hs : SAME U T m (.ref 134) j
  · exact .inl hs
  · obtain ⟨h1, _, h3⟩ := c134_start C hj hs
    refine .inr ⟨fun n hn => ?_, fun hN => ?_⟩
    · rw [run_star ho, h3] at hn; cases hn; exact hk _ h1
    · cases ht : run T (.ref 134) j with
      | none => exact absurd (by unfold SAME; rw [h3, ht]; simp) hs
      | some n => exact ⟨n, rfl, ((c134 C hj).resolve_left hs).2 hN n ht⟩

theorem cmts_items {S : Array Nat} {i j : Nat} (h : Steps (run S (.ref 134)) i j) :
    Steps (run S (.ref 143)) i j := by
  induction h with
  | refl => exact .refl
  | step h1 _ ih => exact .step (item_cmt h1) ih

/-- `CssValueUrlOpen` (sec-style-sheet-syntax-values). -/
theorem c147 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SREL U T m (.ref 147) i := by
  rw [srel_ref (b := rule147) (by decide +kernel) rfl]
  unfold rule147
  have sl : ∀ {j c : Nat}, U[j]? = some 47 → lowerAscii c ≠ 47 → litStep U [c] true j = none := by
    intro j c h hc
    have : lowerAscii 47 = 47 := rfl
    simp [litStep, litAt, h, this, Ne.symm hc]
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hi))) fun j hj _ _ => ?_
  refine srel_seq (by decide +kernel) (cStarCmt C hj fun k h => ?_) fun j hj _ _ => ?_
  · rw [run_seq (by decide +kernel), run_litci, sl h (by decide)]; rfl
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
  refine srel_seq (by decide +kernel) (cStarCmt C hj fun k h => ?_) fun j hj _ _ => ?_
  · rw [run_seq (by decide +kernel), run_litci, sl h (by decide)]; rfl
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
  refine srel_seq (by decide +kernel) (cStarCmt C hj fun k h => ?_)
    fun j hj _ _ => (safe_same C (hi := hj)).srel
  rw [run_lit1, ch_ne h (by decide)]

/-- If the texts differ on the opening of a URL, a comment in it is not finished by the content,
    and the value of the content read as a text of its own does not end
    (sec-style-sheet-syntax-values). -/
theorem c147_vn (C : Cut U T m) {i : Nat} (hi : i ≤ m) (hs : ¬ SAME U T m (.ref 147) i) :
    run U (.ref 142) i = none ∧ (U[i]? = some 117 ∨ U[i]? = some 85 ∨ U[i]? = some 92) := by
  have hnone := ((c147 C hi).resolve_left hs).1
  have cm : ∀ p, p ≤ m → SAME U T m (.star (.ref 134)) p ∨ run U (.ref 142) p = none := by
    intro p hp
    rcases cCmts _ p hp rfl with h | ⟨j, h1, h2, h3⟩
    · exact .inl h
    · obtain ⟨a, b, c⟩ := c134_start C h3 h2
      right; rw [v_steps (cmts_items h1)]; exact (vn_cmt a b c).2
  have lt : ∀ c, 97 ≤ c → c ≤ 122 → c ≠ 117 → ∀ q j, litStep U [c] true q = some j →
      run U (.ref 143) q = some (q + 1) ∧ j = q + 1 := by
    intro c h1 h2 h3 q j h
    obtain ⟨d, hd, hl, rfl⟩ := litci_some.mp h
    have := lower_letter h1 h2 hl
    exact ⟨item_plain hd (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (url_none hd (by omega) (by omega) (by omega)), rfl⟩
  have lsame : ∀ c, 97 ≤ c → c ≤ 122 → ∀ q, q ≤ m → litStep U [c] true q = litStep T [c] true q ∧
      ∀ j, litStep T [c] true q = some j → j ≤ m := by
    intro c h1 h2 q hq
    refine litStep_same C hq ?_
    have : c ≠ 60 := by omega
    simp [safeE, safeLit, Ne.symm this]
  by_cases hv : run U (.ref 142) i = none
  · refine ⟨hv, ?_⟩
    cases hr : run T (.ref 147) i with
    | none => exact absurd (by unfold SAME; rw [hnone, hr]; simp) hs
    | some j =>
      have h := url_start hr
      have hlt : i < m := by
        rcases Nat.lt_or_eq_of_le hi with h' | rfl
        · exact h'
        · rw [C.lt] at h; simp at h
      rw [C.same i hlt]; exact h
  exfalso
  apply hs
  -- the first letter
  have h0 := safe_same C (e := .choice (.lit [117] true) (.seq (.lit [92] false) (.lit [117] true))) (hi := hi)
  have e0 : ∀ S : Array Nat, run S (.choice (.lit [117] true) (.seq (.lit [92] false) (.lit [117] true))) i =
      (litStep S [117] true i).or ((ch S 92 i).bind fun i => litStep S [117] true i) := by
    intro S
    simp (disch := decide +kernel) only [run_seq', run_choice, run_lit1, run_litci]
  have hsame := h0
  unfold SAME at h0
  rw [e0, e0] at h0
  have hfirst : ∀ p, (litStep U [117] true i).or ((ch U 92 i).bind fun i => litStep U [117] true i) = some p →
      run U (.ref 142) i = run U (.ref 142) p := by
    intro p hp
    apply v_step
    rcases Option.or_eq_some_iff.mp hp with hp | ⟨_, hp⟩
    · obtain ⟨d, hd, hl, rfl⟩ := litci_some.mp hp
      have := lower_letter (by decide) (by decide) hl
      exact item_plain hd (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hnone
    · obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨h3, rfl⟩ := ch_some.mp hq
      obtain ⟨d, hd, _, rfl⟩ := litci_some.mp h2
      exact item_esc h3 hd hnone
  -- the rest, letter by letter, with the value unchanged
  have cmS : ∀ p q, p ≤ m → run U (.ref 142) p ≠ none → run U (.star (.ref 134)) p = some q →
      run T (.star (.ref 134)) p = some q ∧ q ≤ m ∧ run U (.ref 142) q ≠ none := by
    intro p q hp hv hq
    have h := (cm p hp).resolve_right hv
    refine ⟨h.1 ▸ hq, h.2 q (h.1 ▸ hq), ?_⟩
    rw [← v_steps (cmts_items ((star_iff (by decide +kernel) _ _).mp hq).1)]; exact hv
  have ltS : ∀ c, 97 ≤ c → c ≤ 122 → c ≠ 117 → ∀ p q, p ≤ m → run U (.ref 142) p ≠ none →
      litStep U [c] true p = some q → litStep T [c] true p = some q ∧ q ≤ m ∧ run U (.ref 142) q ≠ none := by
    intro c h1 h2 h3 p q hp hv hq
    have h := lsame c h1 h2 p hp
    refine ⟨h.1 ▸ hq, h.2 q (h.1 ▸ hq), ?_⟩
    obtain ⟨h4, rfl⟩ := lt c h1 h2 h3 p q hq
    rw [← v_step h4]; exact hv
  have ltN : ∀ c, 97 ≤ c → c ≤ 122 → ∀ p, p ≤ m → litStep U [c] true p = none →
      litStep T [c] true p = none := fun c h1 h2 p hp h => (lsame c h1 h2 p hp).1 ▸ h
  unfold SAME
  rw [r147, r147]
  cases h1 : (litStep U [117] true i).or ((ch U 92 i).bind fun i => litStep U [117] true i) with
  | none => rw [← h0.1, h1]; simp
  | some p1 =>
  have hp1 := h0.2 p1 (h0.1 ▸ h1)
  rw [← h0.1, h1]
  have v1 : run U (.ref 142) p1 ≠ none := hfirst p1 h1 ▸ hv
  simp only [Option.bind_some]
  obtain ⟨p2, h2⟩ := star_some (S := U) (a := .ref 134) (by decide +kernel) p1
  obtain ⟨t2, hp2, v2⟩ := cmS _ _ hp1 v1 h2
  rw [h2, t2]; simp only [Option.bind_some]
  cases h3 : litStep U [114] true p2 with
  | none => rw [ltN _ (by decide) (by decide) _ hp2 h3]; simp
  | some p3 =>
  obtain ⟨t3, hp3, v3⟩ := ltS _ (by decide) (by decide) (by decide) _ _ hp2 v2 h3
  rw [t3]; simp only [Option.bind_some]
  obtain ⟨p4, h4⟩ := star_some (S := U) (a := .ref 134) (by decide +kernel) p3
  obtain ⟨t4, hp4, v4⟩ := cmS _ _ hp3 v3 h4
  rw [h4, t4]; simp only [Option.bind_some]
  cases h5 : litStep U [108] true p4 with
  | none => rw [ltN _ (by decide) (by decide) _ hp4 h5]; simp
  | some p5 =>
  obtain ⟨t5, hp5, v5⟩ := ltS _ (by decide) (by decide) (by decide) _ _ hp4 v4 h5
  rw [t5]; simp only [Option.bind_some]
  obtain ⟨p6, h6⟩ := star_some (S := U) (a := .ref 134) (by decide +kernel) p5
  obtain ⟨t6, hp6, _⟩ := cmS _ _ hp5 v5 h6
  rw [h6, t6]; simp only [Option.bind_some]
  have := safe_same C (e := .lit [40] false) (hi := hp6)
  unfold SAME at this
  rw [run_lit1, run_lit1] at this
  exact this

theorem far_item {i n : Nat} (h : run T (.ref 143) i = some n) (hn : m < n) : Far T m (.ref 142) i := by
  intro j hj
  rw [v_step h] at hj
  exact Nat.lt_of_lt_of_le hn (run_le (by decide +kernel) hj)

/-- `CssValueItem` (sec-style-sheet-syntax-values): the texts agree, or the value that contains
    the item does not end in the content read as a text of its own. -/
theorem c143 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 143) i ∨
    (run U (.ref 142) i = none ∧ (NoCross T m → Far T m (.ref 142) i)) := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  case inr =>
    have hU : U[i]? = none := C.none (Nat.le_refl _)
    have hT := C.lt
    right
    refine ⟨(vn_end (.inl hU)).2, fun _ => far_item (n := i + 1) ?_ (Nat.lt_succ_self _)⟩
    exact item_plain hT (by decide) (url_none hT (by decide) (by decide) (by decide))
  have hc := C.same i hlt
  have hSi : ∀ S : Array Nat, S = U ∨ S = T → S[i]? = U[i]? := by
    intro S hS; rcases hS with rfl | rfl
    · rfl
    · exact hc.symm
  -- an excursion
  have exc : ∀ (S : Array Nat) (o : Option Nat), run S (.ref 146) i = o →
      (run S (.ref 145) i).isSome → run S (.ref 143) i = o := by
    intro S o h1 h2
    rw [r143, h1]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
    simp [hk]
  have stopE : ∀ S : Array Nat, (S[i]? = some 117 ∨ S[i]? = some 85 ∨ S[i]? = some 92 ∨
      S[i]? = some 39 ∨ S[i]? = some 34) → run S (.ref 143) i = none → run S (.ref 142) i = none := by
    intro S h h'
    rw [v_stop h']
    rcases h with h | h | h | h | h <;> simp [clsStep, h, inRanges]
  have excR : ∀ (n p : Nat), p ≤ m → SREL U T m (.ref n) p →
      (∀ S : Array Nat, S = U ∨ S = T → run S (.ref 146) i = run S (.ref n) p ∧ (run S (.ref 145) i).isSome) →
      (U[i]? = some 117 ∨ U[i]? = some 85 ∨ U[i]? = some 92 ∨ U[i]? = some 39 ∨ U[i]? = some 34) →
      SAME U T m (.ref 143) i ∨
        (run U (.ref 142) i = none ∧ (NoCross T m → Far T m (.ref 142) i)) := by
    intro n p hp hr hS hu
    have eU := exc U _ (hS U (.inl rfl)).1 (hS U (.inl rfl)).2
    have eT := exc T _ (hS T (.inr rfl)).1 (hS T (.inr rfl)).2
    rcases hr with hr | ⟨h1, h2⟩
    · left; unfold SAME; rw [eU, eT]; exact hr
    · right
      refine ⟨stopE U hu (eU.trans h1), fun hN => ?_⟩
      cases ht : run T (.ref n) p with
      | some k => exact far_item (eT.trans ht) (h2 hN k ht)
      | none =>
        intro j hj
        rw [stopE T (hc ▸ hu) (eT.trans ht)] at hj; cases hj
  by_cases hu : SAME U T m (.ref 147) i
  case neg =>
    obtain ⟨hv, hu'⟩ := c147_vn C hi hu
    have hr := (c147 C hi).resolve_left hu
    refine .inr ⟨hv, fun hN => ?_⟩
    cases ht : run T (.ref 147) i with
    | none => exact absurd (by unfold SAME; rw [hr.1, ht]; simp) hu
    | some k =>
      have hk := hr.2 hN k ht
      have h34 : T[i]? = some 117 ∨ T[i]? = some 85 ∨ T[i]? = some 92 := hc ▸ hu'
      have q1 : ch T 39 i = none := by rcases h34 with h | h | h <;> simp [ch, h]
      have q2 : ch T 34 i = none := by rcases h34 with h | h | h <;> simp [ch, h]
      have e146 : run T (.ref 146) i = run T (.ref 149) k := by
        rw [r146, ht, q1, q2]; simp
      have e143 := exc T _ e146 (by rw [r145, ht]; rfl)
      cases h9 : run T (.ref 149) k with
      | some n => exact far_item (e143.trans h9) (Nat.lt_of_lt_of_le hk (run_le (by decide +kernel) h9))
      | none =>
        intro j hj
        rw [stopE T (by rcases h34 with h | h | h <;> simp [h]) (e143.trans h9)] at hj; cases hj
  case pos =>
  cases ht : run T (.ref 147) i with
  | some p =>
    have hp := hu.2 p ht
    have huU : run U (.ref 147) i = some p := hu.1 ▸ ht
    have h34 := url_start huU
    refine excR 149 p hp (cExc C _ p hp rfl).1 ?_ (by rcases h34 with h | h | h <;> simp [h])
    intro S hS
    have hSu : run S (.ref 147) i = some p := by rcases hS with rfl | rfl <;> assumption
    have h34' := url_start hSu
    have q1 : ch S 39 i = none := by rcases h34' with h | h | h <;> simp [ch, h]
    have q2 : ch S 34 i = none := by rcases h34' with h | h | h <;> simp [ch, h]
    exact ⟨by rw [r146, hSu, q1, q2]; simp, by rw [r145, hSu]; rfl⟩
  | none =>
    have huU : run U (.ref 147) i = none := hu.1 ▸ ht
    by_cases h39 : U[i]? = some 39
    · refine excR 152 (i + 1) hlt (cExc C _ (i + 1) hlt rfl).2.2.2.1 ?_ (by simp [h39])
      intro S hS
      have hSu : run S (.ref 147) i = none := by rcases hS with rfl | rfl <;> assumption
      have hSc : S[i]? = some 39 := (hSi S hS).symm ▸ h39
      exact ⟨by rw [r146, hSu]; simp [ch, hSc], by rw [r145, hSu]; simp [clsStep, hSc, inRanges]⟩
    by_cases h34 : U[i]? = some 34
    · refine excR 153 (i + 1) hlt (cExc C _ (i + 1) hlt rfl).2.2.2.2 ?_ (by simp [h34])
      intro S hS
      have hSu : run S (.ref 147) i = none := by rcases hS with rfl | rfl <;> assumption
      have hSc : S[i]? = some 34 := (hSi S hS).symm ▸ h34
      exact ⟨by rw [r146, hSu]; simp [ch, hSc], by rw [r145, hSu]; simp [clsStep, hSc, inRanges]⟩
    -- no excursion
    have base : ∀ S : Array Nat, S = U ∨ S = T → run S (.ref 143) i =
        (run S (.ref 144) i).or ((run S (.ref 134) i).or
          (run S (.seq (.not (.lit [47, 42] false)) (.cls true [(34, 34), (39, 39), (59, 59), (92, 92), (123, 123), (125, 125)])) i)) := by
      intro S hS
      have hSu : run S (.ref 147) i = none := by rcases hS with rfl | rfl <;> assumption
      have hS1 : S[i]? ≠ some 39 := (hSi S hS).symm ▸ h39
      have hS2 : S[i]? ≠ some 34 := (hSi S hS).symm ▸ h34
      have h45 : run S (.ref 145) i = none := by
        rw [r145, hSu]
        cases h : clsStep S false [(34, 34), (39, 39)] i with
        | none => rfl
        | some j =>
          obtain ⟨c, h1, h2, _⟩ := cls_some.mp h
          simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
            Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
          rcases (show c = 34 ∨ c = 39 by omega) with rfl | rfl <;> contradiction
      rw [r143, r146, hSu, ch_none.mpr hS1, ch_none.mpr hS2, h45]
      simp (disch := decide +kernel) only [run_seq', run_not, run_lit2, run_cls]
      rfl
    unfold SAME
    rw [base U (.inl rfl), base T (.inr rfl)]
    have bT := base T (.inr rfl)
    rcases c144 C hi with h | ⟨h1, h2, h3⟩
    case inr =>
      right
      exact ⟨(vn_end h2).2, fun _ => far_item (by rw [bT, h3]; rfl) (Nat.lt_succ_self _)⟩
    rw [h.1]
    cases h4 : run T (.ref 144) i with
    | some n => left; exact ⟨rfl, fun j hj => h.2 j (h4 ▸ hj)⟩
    | none =>
    by_cases hs : SAME U T m (.ref 134) i
    case neg =>
      obtain ⟨a, b, c⟩ := c134_start C hi hs
      refine .inr ⟨(vn_cmt a b c).2, fun hN => ?_⟩
      cases h5 : run T (.ref 134) i with
      | none => exact absurd (by unfold SAME; rw [c, h5]; simp) hs
      | some n => exact far_item (by rw [bT, h4, h5]; rfl) (((c134 C hi).resolve_left hs).2 hN n h5)
    rw [hs.1]
    cases h5 : run T (.ref 134) i with
    | some n => left; exact ⟨rfl, fun j hj => hs.2 j (h5 ▸ hj)⟩
    | none =>
      left
      simp only [Option.none_or]
      refine same_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj h6 _ => ?_
      have : j = i := by rw [run_not (by decide +kernel)] at h6; split at h6 <;> simp_all
      subst this
      exact (cNeg C (by decide) hj).resolve_right fun h => by omega

/-- **`CssValue`** (sec-style-sheet-syntax-values): the texts agree on where a value ends, or it
    does not end in the content read as a text of its own. -/
theorem c142 (C : Cut U T m) : ∀ n i, i ≤ m → m - i = n → SREL U T m (.ref 142) i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hi hn
  rcases c143 C hi with h | h
  · cases hr : run T (.ref 143) i with
    | some j =>
      have hlt : i < j := run_lt (a := .ref 143) (by decide +kernel) hr
      have hj := h.2 j hr
      have := ih (m - j) (by omega) j hj rfl
      unfold SREL SAME Far
      rw [v_step (h.1 ▸ hr), v_step hr]; exact this
    | none =>
      left
      have := safe_same C (e := .and (.cls false [(59, 59), (123, 123), (125, 125)])) (hi := hi)
      unfold SAME at this ⊢
      rw [run_and (by decide +kernel), run_and (by decide +kernel), run_cls, run_cls] at this
      rw [v_stop (h.1 ▸ hr), v_stop hr]; exact this
  · exact .inr h

theorem cVal (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SREL U T m (.ref 142) i := c142 C _ i hi rfl

/-- When no value of the content reaches over its end, the texts agree on every value
    (sec-style-sheet-syntax-values). -/
theorem cVal_same (C : Cut U T m) (hN : NoCross T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 142) i := by
  rcases cVal C hi with h | ⟨h1, h2⟩
  · exact h
  · unfold SAME
    cases h : run T (.ref 142) i with
    | none => exact ⟨h1, by simp⟩
    | some j => exact absurd (h2 hN j h) (Nat.not_lt.mpr (hN i j hi h))

end

end SvelteSyntax.Pkg17Styling01
