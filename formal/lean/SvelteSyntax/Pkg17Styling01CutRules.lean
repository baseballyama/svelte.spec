/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: the comparison of `Pkg17Styling01Cut.lean`
  for selectors, rules, at-rules, blocks and whole style sheets (sec-style-sheet-syntax-selectors,
  sec-style-sheet-syntax-rules, sec-style-sheet-syntax-top). `cut_iff` is the result: a style
  sheet read as a text of its own and read before an end tag `</style` has the same end.
-/
import SvelteSyntax.Pkg17Styling01CutValues

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

section
variable {U T : Array Nat} {m : Nat}

/-- Both texts give the same result; or the short text ends at a position with `B`, or fails
    (then `D` holds), and the long text ends after `m`. -/
def BR (U T : Array Nat) (m : Nat) (B : Nat → Prop) (D : Prop) (e : Expr) (i : Nat) : Prop :=
  SAME U T m e i ∨ ((∀ j, run U e i = some j → B j) ∧ (run U e i = none → D) ∧
    (NoCross T m → ∃ n, run T e i = some n ∧ m < n))

theorem BR.dead {B D k e i} (h : BR U T m B D e i) (hk : ∀ j, B j → run U k j = none) :
    SAME U T m e i ∨ DEAD U T m k e i := by
  rcases h with h | ⟨h1, _, h3⟩
  · exact .inl h
  · refine .inr ⟨fun j hj => hk j (h1 j hj), fun hN j hj => ?_⟩
    obtain ⟨n, hn, hm⟩ := h3 hN
    rw [hn] at hj; cases hj; exact hm

theorem SREL.br {B D e i} (h : SREL U T m e i) (hD : ¬ SAME U T m e i → D) : BR U T m B D e i := by
  by_cases hs : SAME U T m e i
  · exact .inl hs
  · obtain ⟨h1, h2⟩ := h.resolve_left hs
    refine .inr ⟨fun j hj => (by rw [h1] at hj; cases hj), fun _ => hD hs, fun hN => ?_⟩
    cases ht : run T e i with
    | none => exact absurd (by unfold SAME; rw [h1, ht]; simp) hs
    | some n => exact ⟨n, rfl, h2 hN n ht⟩

theorem BR.mono {B B' : Nat → Prop} {D D' : Prop} {e i} (h : BR U T m B D e i) (hB : ∀ j, B j → B' j)
    (hD : D → D') : BR U T m B' D' e i := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨fun j hj => hB j (h1 j hj), fun hn => hD (h2 hn), h3⟩

/-- A sequence after a part on which the texts agree. -/
theorem br_seq {B : Nat → Prop} {D : Prop} {a b i} (ho : okE (.seq a b) = true) (ha : SAME U T m a i)
    (hb : ∀ j, j ≤ m → run U a i = some j → BR U T m B D b j) : BR U T m B D (.seq a b) i := by
  unfold BR SAME
  rw [run_seq ho, run_seq ho, ha.1]
  cases h : run T a i with
  | none => left; simp
  | some j => exact hb j (ha.2 j h) (ha.1 ▸ h)

theorem br_choice {B : Nat → Prop} {D : Prop} {a b i} (ho : okE (.choice a b) = true)
    (ha : BR U T m B D a i) (hb : BR U T m B D b i) (hd : ¬ SAME U T m a i → run U b i = none) :
    BR U T m B D (.choice a b) i := by
  unfold BR SAME
  rw [run_choice ho, run_choice ho]
  by_cases hs : SAME U T m a i
  · rw [hs.1]
    cases h : run T a i with
    | none => simpa [BR, SAME] using hb
    | some j => left; simpa using hs.2 j h
  · obtain ⟨h1, h2, h3⟩ := ha.resolve_left hs
    have hd := hd hs
    right
    rw [hd]
    refine ⟨fun j hj => h1 j (by simpa using hj), fun hn => h2 (by simpa using hn), fun hN => ?_⟩
    obtain ⟨n, hn, hm⟩ := h3 hN
    exact ⟨n, by rw [hn]; rfl, hm⟩

theorem br_star {B : Nat → Prop} {a} (ho : okE (.star a) = true) {i0 : Nat}
    (h : ∀ j, i0 ≤ j → j ≤ m → BR U T m (fun k => B k ∧ run U a k = none) (B j) a j) :
    ∀ i, i0 ≤ i → i ≤ m → BR U T m B False (.star a) i := by
  intro i hi0 hi
  induction hn : m - i using Nat.strongRecOn generalizing i with
  | _ n ih =>
    rcases h i hi0 hi with hs | ⟨h1, h2, h3⟩
    · unfold BR SAME
      rw [run_star ho, run_star ho, hs.1]
      cases hr : run T a i with
      | none => left; simp [hi]
      | some j =>
        have hlt := run_lt ho hr
        have hj := hs.2 j hr
        exact ih (m - j) (by omega) j (by omega) hj rfl
    · right
      refine ⟨fun j hj => ?_, fun hn => ?_, fun hN => ?_⟩
      · rw [run_star ho] at hj
        cases hr : run U a i with
        | none => rw [hr] at hj; cases hj; exact h2 hr
        | some k =>
          have := h1 k hr
          rw [hr] at hj
          simp only at hj
          rw [run_star ho, this.2] at hj; cases hj; exact this.1
      · obtain ⟨j, hj⟩ := star_some (S := U) ho i
        rw [hj] at hn; cases hn
      · obtain ⟨n, hn, hm⟩ := h3 hN
        obtain ⟨j, hj⟩ := star_some (S := T) ho n
        refine ⟨j, by rw [run_star ho, hn]; exact hj, ?_⟩
        exact Nat.lt_of_lt_of_le hm (run_le ho hj)

/-! ## Escapes and identifiers -/

/-- An escape of the content is complete: the content does not end in `\`. -/
theorem s144 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 144) i := by
  rcases c144 C hi with h | ⟨_, h2, h3⟩
  · exact h
  · exfalso
    rw [r144] at h3
    obtain ⟨p, hp, h3⟩ := Option.bind_eq_some_iff.mp h3
    obtain ⟨h4, rfl⟩ := ch_some.mp hp
    have := (anyStep_eq h3).1
    exact C.nb i (by omega) h4

theorem s179 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 179) i := by
  rw [same_ref (b := rule179) (by decide +kernel) rfl]
  unfold rule179
  refine same_choice (by decide +kernel) (safe_same C (hi := hi)) fun _ => ?_
  have := s144 C hi
  rw [same_ref (b := rule144) (by decide +kernel) rfl] at this
  exact this

theorem s178 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 178) i := by
  rw [same_ref (b := rule178) (by decide +kernel) rfl]
  unfold rule178
  have hop : ∀ j, j ≤ m → SAME U T m op178 j := fun j hj =>
    same_choice (by decide +kernel) (s179 C hj) fun _ => safe_same C (hi := hj)
  refine same_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ _ => ?_
  have : ∀ S, run S (.plus op178) j = run S (.seq op178 (.star op178)) j := fun S => by
    rw [run_plus (by decide +kernel), run_seq (by decide +kernel)]
  unfold SAME
  rw [this, this]
  exact same_seq (by decide +kernel) (hop j hj) fun k hk _ _ => same_star (by decide +kernel) hop hk

theorem s163 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m (.ref 163) i := by
  rw [same_ref (b := rule163) (by decide +kernel) rfl]
  unfold rule163
  refine same_choice (by decide +kernel) ?_ fun _ => safe_same C (hi := hi)
  refine same_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ _ => ?_
  exact same_choice (by decide +kernel) (safe_same C (hi := hj)) fun _ => s178 C hj

/-! ## Separators -/

/-- `CssSeparator`: the texts agree, or the content read as a text of its own ends the separator
    before a comment that it does not finish (sec-style-sheet-syntax-top). -/
theorem c133 (C : Cut U T m) {i : Nat} (hi : i ≤ m) :
    BR U T m (fun q => U[q]? = some 47 ∧ U[q + 1]? = some 42 ∧ run U (.ref 134) q = none) False (.ref 133) i := by
  have e : ∀ B D, BR U T m B D (.ref 133) i ↔ BR U T m B D rule133 i := by
    intro B D; unfold BR SAME; rw [run_ref (b := rule133) (by decide +kernel) rfl, run_ref (b := rule133) (by decide +kernel) rfl]
  rw [e]
  unfold rule133
  refine br_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ => ?_
  refine br_star (by decide +kernel) (i0 := j) (fun k _ hk => ?_) j (Nat.le_refl _) hj
  have h := srel_seq (a := .ref 134) (b := .ref 0) (i := k) (by decide +kernel) (T := T) (U := U) (m := m)
    (by by_cases hs : SAME U T m (.ref 134) k
        · exact .inl hs
        · exact .inr ((c134 C hk).dead hs))
    fun n hn _ _ => (safe_same C (hi := hn)).srel
  refine h.br fun hs => ?_
  refine c134_start C hk fun hs' => hs ?_
  exact same_seq (by decide +kernel) hs' fun n hn _ _ => safe_same C (hi := hn)

/-! ## Selectors -/

/-- The first code point after the white space at `j` is none of `,`, `{`, `)` and `/`: neither a
    selector list nor an argument list can end or continue here (sec-style-sheet-syntax-selectors). -/
def SD (U : Array Nat) (j : Nat) : Prop :=
  ∃ k c, WsRun U j k ∧ U[k]? = some c ∧ c ∉ [44, 123, 41, 47]

/-- `(` or `[`: where the reading of a compound selector stops in the content read as a text of its
    own, when its arguments or an attribute selector are not finished. -/
def SD0 (U : Array Nat) (j : Nat) : Prop := U[j]? = some 40 ∨ U[j]? = some 91

theorem wsRun_self {S : Array Nat} {i : Nat} (h : ¬ WsAt S i) : WsRun S i i :=
  ⟨Nat.le_refl _, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩

theorem SD0.not_ws {j} (h : SD0 U j) : ¬ WsAt U j := by
  rcases h with h | h <;> exact Pkg17Styling01.not_ws h (by decide)

theorem SD0.sd {j} (h : SD0 U j) : SD U j := by
  rcases h with h' | h'
  · exact ⟨j, 40, wsRun_self (SD0.not_ws (.inl h')), h', by decide⟩
  · exact ⟨j, 91, wsRun_self (SD0.not_ws (.inr h')), h', by decide⟩

theorem r157_some {S : Array Nat} {i j : Nat} (h : run S (.ref 157) i = some j) :
    ∃ c, S[i]? = some c ∧ (c = 124 ∨ c = 43 ∨ c = 62 ∨ c = 126) := by
  rw [r157] at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact ⟨124, (lit2_some.mp h).1, .inl rfl⟩
  · obtain ⟨c, h1, h2, _⟩ := cls_some.mp h
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
      Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨c, h1, by omega⟩

/-- `CssCombinator` and `CssPseudoCombinator` begin with white space or a combinator
    (sec-style-sheet-syntax-selectors). -/
theorem comb_start {S : Array Nat} {n : Nat} (hn : n = 156 ∨ n = 174) {i j : Nat}
    (h : run S (.ref n) i = some j) :
    ∃ q, WsRun S i q ∧ ((∃ c, S[q]? = some c ∧ (c = 124 ∨ c = 43 ∨ c = 62 ∨ c = 126)) ∨ (q = j ∧ i < j)) := by
  have key : ∀ (o : Nat → Option Nat), (((run S (.ref 0) i).bind fun i => (run S (.ref 157) i).bind o).or
      (run S (.ref 1) i)) = some j →
      ∃ q, WsRun S i q ∧ ((∃ c, S[q]? = some c ∧ (c = 124 ∨ c = 43 ∨ c = 62 ∨ c = 126)) ∨ (q = j ∧ i < j)) := by
    intro o h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨q, (ws_iff _ _).mp hq, .inl (r157_some hp)⟩
    · obtain ⟨h1, h2⟩ := ws1_some.mp h
      exact ⟨j, h2, .inr ⟨rfl, h1⟩⟩
  rcases hn with rfl | rfl
  · rw [r156] at h; exact key _ h
  · rw [r174] at h; exact key _ h

theorem comb_none {n : Nat} (hn : n = 156 ∨ n = 174) {j : Nat} (h : SD0 U j) : run U (.ref n) j = none := by
  cases hr : run U (.ref n) j with
  | none => rfl
  | some k =>
    obtain ⟨q, h1, h2⟩ := comb_start hn hr
    have : q = j := h1.unique (wsRun_self h.not_ws)
    subst this
    rcases h2 with ⟨c, h2, h3⟩ | ⟨rfl, h4⟩
    · rcases h with h | h <;> (rw [h] at h2; cases h2; simp at h3)
    · omega

/-- A complex selector, or one of an argument list (sec-style-sheet-syntax-selectors), from what is
    known of its compound selectors. -/
theorem cComplex (C : Cut U T m) {pre : Expr} {n1 n2 : Nat} (h1 : n1 = 156 ∨ n1 = 174)
    (hsafe : safeE (.star pre) = true) (hopre : okE (.star pre) = true)
    (ho : okE (.seq (.star pre) (.seq (.ref n2) (.star (.seq (.ref n1) (.ref n2))))) = true)
    (ho2 : okE (.seq (.ref n2) (.star (.seq (.ref n1) (.ref n2)))) = true)
    (ho3 : okE (.star (.seq (.ref n1) (.ref n2))) = true)
    {i : Nat} (hi : i ≤ m) (h2 : ∀ j, i ≤ j → j ≤ m → BR U T m (SD0 U) (SD0 U j) (.ref n2) j) :
    BR U T m (SD U) True (.seq (.star pre) (.seq (.ref n2) (.star (.seq (.ref n1) (.ref n2))))) i := by
  have ho4 : okE (.seq (.ref n1) (.ref n2)) = true := okE_star ho3
  have hs1 : ∀ j, j ≤ m → SAME U T m (.ref n1) j := fun j hj => by
    rcases h1 with rfl | rfl <;> exact safe_same C (hi := hj)
  have hsd : ∀ j, SD0 U j → run U (.seq (.ref n1) (.ref n2)) j = none := fun j h => by
    rw [run_seq ho4, comb_none h1 h]; rfl
  refine br_seq ho (safe_same C hsafe hopre (hi := hi)) fun j hj hij => ?_
  have hij := run_le hopre hij
  have hstar : ∀ k, j ≤ k → k ≤ m → BR U T m (SD U) False (.star (.seq (.ref n1) (.ref n2))) k := by
    intro k hk hkm
    refine br_star ho3 (i0 := j) (fun p hp hpm => ?_) k hk hkm
    unfold BR SAME
    rw [run_seq ho4, run_seq ho4, (hs1 p hpm).1]
    cases hr : run T (.ref n1) p with
    | none => left; simp
    | some q =>
      have hq := (hs1 p hpm).2 q hr
      have hrU : run U (.ref n1) p = some q := (hs1 p hpm).1 ▸ hr
      have hpq := run_le (by rcases h1 with rfl | rfl <;> decide +kernel) hr
      rcases h2 q (by omega) hq with h | ⟨a, b, c⟩
      · exact .inl h
      · refine .inr ⟨fun r hr => ⟨(a r hr).sd, by simpa [run_seq ho4] using hsd r (a r hr)⟩, fun hr => ?_, c⟩
        have hq0 := b hr
        obtain ⟨w, h3, h4⟩ := comb_start h1 hrU
        rcases h4 with ⟨c, h4, h5⟩ | ⟨rfl, _⟩
        · exact ⟨w, c, h3, h4, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
        · rcases hq0 with h | h
          · exact ⟨w, 40, h3, h, by decide⟩
          · exact ⟨w, 91, h3, h, by decide⟩
  unfold BR SAME
  rw [run_seq ho2, run_seq ho2]
  rcases h2 j hij hj with h | ⟨a, b, c⟩
  · rw [h.1]
    cases hr : run T (.ref n2) j with
    | none => left; simp
    | some k =>
      have hok2 : okE (.ref n2) = true := by rw [okE_seq, Bool.and_eq_true] at ho2; exact ho2.1
      exact (hstar k (run_le hok2 hr) (h.2 k hr)).mono (fun _ h => h) (fun _ => trivial)
  · right
    refine ⟨fun r hr => ?_, fun _ => trivial, fun hN => ?_⟩
    · obtain ⟨k, hk, hr⟩ := Option.bind_eq_some_iff.mp hr
      have := a k hk
      rw [run_star ho3, hsd k this] at hr; cases hr; exact this.sd
    · obtain ⟨n, hn, hm⟩ := c hN
      obtain ⟨r, hr⟩ := star_some (S := T) ho3 n
      exact ⟨r, by rw [hn]; exact hr, Nat.lt_of_lt_of_le hm (run_le ho3 hr)⟩

theorem sd_sep {j : Nat} (h : SD U j) : ∃ q c, run U (.ref 133) j = some q ∧ U[q]? = some c ∧ c ∉ [44, 123, 41, 47] := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  refine ⟨k, c, ?_, h2, h3⟩
  rw [r133, (ws_iff _ _).mpr h1]
  simp only [Option.bind_some]
  rw [run_star (by decide +kernel), op133_eq, cmt_none (by rw [h2]; intro h; cases h; simp at h3)]
  rfl

/-- A stop of a complex selector (`SD`) ends neither the selector list nor the argument list that
    contains it (sec-style-sheet-syntax-selectors). -/
theorem tail_sd {n c : Nat} {e : Expr} (hc : c = 123 ∨ c = 41) (he : ∀ q, U[q]? ≠ some c → run U e q = none)
    (ho : okE (.seq (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) (.seq (.ref 133) e)) = true)
    (ho3 : okE (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) = true)
    (ho5 : okE (.seq (.ref 133) e) = true)
    (ho6 : okE (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))) = true)
    (ho7 : okE (.seq (.ref 133) (.ref n)) = true) {j : Nat} (h : SD U j) :
    run U (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j = none ∧
      run U (.seq (.ref 133) e) j = none ∧
      run U (.seq (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) (.seq (.ref 133) e)) j = none := by
  have ho4 := okE_star ho3
  have opeq : ∀ (S : Array Nat) j, run S (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j =
      (run S (.ref 133) j).bind fun q => (ch S 44 q).bind fun q => (run S (.ref 133) q).bind fun q => run S (.ref n) q := by
    intro S j
    simp (disch := assumption) only [run_seq', run_lit1]
  have endeq : ∀ (S : Array Nat) j, run S (.seq (.ref 133) e) j = (run S (.ref 133) j).bind fun q => run S e q :=
    fun S j => run_seq' ho5 j
  -- the operand and the end both fail at a stop
  have sdop : ∀ j, SD U j → run U (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j = none ∧
      run U (.seq (.ref 133) e) j = none := by
    intro j h
    obtain ⟨q, d, h1, h2, h3⟩ := sd_sep h
    rw [opeq, endeq, h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
    simp only [Option.bind_some]
    refine ⟨by rw [ch_ne h2 h3.1]; rfl, he q ?_⟩
    rw [h2]; intro h; cases h; omega
  refine ⟨(sdop j h).1, (sdop j h).2, ?_⟩
  rw [run_seq ho, run_star ho3, (sdop j h).1]
  exact (sdop j h).2

/-- The rest of a selector list or of an argument list after its first complex selector
    (sec-style-sheet-syntax-selectors); `e` is what ends it, at the code point `c`. -/
theorem cTail (C : Cut U T m) {n c : Nat} {e : Expr} (hc : c = 123 ∨ c = 41)
    (hsafe : safeE e = true) (hoe : okE e = true) (he : ∀ q, U[q]? ≠ some c → run U e q = none)
    (hon : okE (.ref n) = true)
    (ho : okE (.seq (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) (.seq (.ref 133) e)) = true)
    (ho3 : okE (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) = true)
    (ho5 : okE (.seq (.ref 133) e) = true)
    (ho6 : okE (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))) = true)
    (ho7 : okE (.seq (.ref 133) (.ref n)) = true)
    (hn47 : ∀ q, U[q]? = some 47 → run U (.ref n) q = none)
    {i0 : Nat} (hn : ∀ j, i0 < j → j ≤ m → BR U T m (SD U) True (.ref n) j) :
    ∀ i, i0 ≤ i → i ≤ m →
    SREL U T m (.seq (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) (.seq (.ref 133) e)) i := by
  have ho4 := okE_star ho3
  have opeq : ∀ (S : Array Nat) j, run S (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j =
      (run S (.ref 133) j).bind fun q => (ch S 44 q).bind fun q => (run S (.ref 133) q).bind fun q => run S (.ref n) q := by
    intro S j
    simp (disch := assumption) only [run_seq', run_lit1]
  have endeq : ∀ (S : Array Nat) j, run S (.seq (.ref 133) e) j = (run S (.ref 133) j).bind fun q => run S e q :=
    fun S j => run_seq' ho5 j
  -- the operand and the end both fail at a stop
  have sdop : ∀ j, SD U j → run U (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j = none ∧
      run U (.seq (.ref 133) e) j = none := by
    intro j h
    obtain ⟨q, d, h1, h2, h3⟩ := sd_sep h
    rw [opeq, endeq, h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
    simp only [Option.bind_some]
    refine ⟨by rw [ch_ne h2 h3.1]; rfl, he q ?_⟩
    rw [h2]; intro h; cases h; omega
  have endN : ∀ j q d, run U (.ref 133) j = some q → U[q]? = some d → d = 47 ∨ d = 44 →
      run U (.seq (.ref 133) e) j = none := by
    intro j q d h1 h2 h3
    rw [endeq, h1]
    refine he q ?_
    rw [h2]; intro h; cases h; omega
  intro i hi0 hi
  · refine srel_seq ho (star_dead ho3 (i0 := i0) (fun j hij hj => ?_) i hi0 hi) fun j hj _ _ => ?_
    · by_cases hs : SAME U T m (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j
      · exact .inl hs
      right
      have ok133 : okE (.ref 133) = true := okE_ref rfl
      -- a stop with a failure of the operand
      have stop : ∀ q d, run U (.ref 133) j = some q → U[q]? = some d → d = 47 ∨ d = 44 →
          run U (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j = none →
          (NoCross T m → ∀ k, run T (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j = some k → m < k) →
          (∀ k, run U (.star (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n))))) j = some k →
            run U (.seq (.ref 133) e) k = none) ∧
          (NoCross T m → ∃ k, run T (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j = some k ∧ m < k) := by
        intro q d h1 h2 h3 h4 h5
        refine ⟨fun k hk => ?_, fun hN => ?_⟩
        · rw [run_star ho3, h4] at hk; cases hk; exact endN _ q d h1 h2 h3
        · cases ht : run T (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j with
          | none => exact absurd (by unfold SAME; rw [h4, ht]; simp) hs
          | some k => exact ⟨k, rfl, h5 hN k ht⟩
      rcases c133 C hj with h | ⟨h1, h2, h3⟩
      case inr =>
        cases hq : run U (.ref 133) j with
        | none => exact absurd (h2 hq) id
        | some q =>
          have h47 := (h1 q hq).1
          refine stop q 47 hq h47 (.inl rfl) (by rw [opeq, hq]; simp [ch, h47]) fun hN k hk => ?_
          obtain ⟨p, hp, hm⟩ := h3 hN
          rw [run_seq ho4, hp] at hk
          exact Nat.lt_of_lt_of_le hm (run_le ho6 hk)
      cases hq : run T (.ref 133) j with
      | none => exact absurd (by unfold SAME; rw [opeq, opeq, h.1, hq]; simp) hs
      | some q =>
      have hqU : run U (.ref 133) j = some q := h.1 ▸ hq
      have hqm := h.2 q hq
      have hjq := run_le ok133 hq
      have hsl := safe_same C (e := .lit [44] false) (hi := hqm)
      unfold SAME at hsl
      rw [run_lit1, run_lit1] at hsl
      cases hcU : ch U 44 q with
      | none =>
        have hcT : ch T 44 q = none := hsl.1 ▸ hcU
        exact absurd (by unfold SAME; rw [opeq, opeq, hqU, hq]; simp [hcU, hcT]) hs
      | some q1 =>
      have hcT : ch T 44 q = some q1 := hsl.1 ▸ hcU
      have hq1m := hsl.2 q1 hcT
      obtain ⟨h44, rfl⟩ := ch_some.mp hcU
      have opU : run U (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j =
          (run U (.ref 133) (q + 1)).bind fun q => run U (.ref n) q := by
        rw [opeq, hqU]; simp only [Option.bind_some, hcU]
      have opT : run T (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref n)))) j =
          (run T (.ref 133) (q + 1)).bind fun q => run T (.ref n) q := by
        rw [opeq, hq]; simp only [Option.bind_some, hcT]
      rcases c133 C hq1m with h' | ⟨h1, h2, h3⟩
      case inr =>
        cases hr : run U (.ref 133) (q + 1) with
        | none => exact absurd (h2 hr) id
        | some r =>
          refine stop q 44 hqU h44 (.inr rfl) (by rw [opU, hr]; exact hn47 r (h1 r hr).1) fun hN k hk => ?_
          obtain ⟨p, hp, hm⟩ := h3 hN
          rw [opT, hp] at hk
          exact Nat.lt_of_lt_of_le hm (run_le hon hk)
      cases hr : run T (.ref 133) (q + 1) with
      | none => exact absurd (by unfold SAME; rw [opU, opT, h'.1, hr]; simp) hs
      | some r =>
      have hrU : run U (.ref 133) (q + 1) = some r := h'.1 ▸ hr
      have hqr := run_le ok133 hr
      rw [hrU] at opU; rw [hr] at opT
      simp only [Option.bind_some] at opU opT
      rcases hn r (by omega) (h'.2 r hr) with h2 | ⟨h1, _, h3⟩
      · exact absurd (by unfold SAME; rw [opU, opT]; exact h2) hs
      · cases hk : run U (.ref n) r with
        | none =>
          refine stop q 44 hqU h44 (.inr rfl) (opU.trans hk) fun hN k hk => ?_
          obtain ⟨p, hp, hm⟩ := h3 hN
          rw [opT, hp] at hk; cases hk; exact hm
        | some k =>
          have hsd := sdop k (h1 k hk)
          refine ⟨fun l hl => ?_, fun hN => ?_⟩
          · rw [run_star ho3, opU, hk] at hl
            simp only at hl
            rw [run_star ho3, hsd.1] at hl; cases hl; exact hsd.2
          · obtain ⟨p, hp, hm⟩ := h3 hN
            exact ⟨p, opT.trans hp, hm⟩
    · refine srel_seq ho5 ((c133 C hj).dead fun q hq => he q ?_) fun k hk _ _ => (safe_same C hsafe hoe (hi := hk)).srel
      rw [hq.1]; intro h; cases h; omega

/-! ### Attribute selectors -/

theorem same_lit1 (C : Cut U T m) {c i : Nat} (hc : c ≠ 60) (hi : i ≤ m) :
    ch U c i = ch T c i ∧ ∀ j, ch T c i = some j → j ≤ m := by
  have := litStep_same C (l := [c]) (ci := false) hi (by simp [safeE, safeLit, Ne.symm hc])
  rw [← run_lit, ← run_lit, run_lit1, run_lit1] at this
  exact this

theorem nws_end (C : Cut U T m) : ¬ WsAt U m := not_ws_none (C.none (Nat.le_refl _))
theorem nws_lt (C : Cut U T m) : ¬ WsAt T m := not_ws C.lt (by decide)

/-- `.` at a position that is not white space (sec-match step 2). -/
theorem cAny (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SAME U T m .any i ∨
    (i = m ∧ run U .any i = none ∧ run T .any i = some (m + 1)) := by
  unfold SAME
  rw [run_any, run_any]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · left
    have : i < T.size := by have := lt_of_getElem? C.lt; omega
    have hc : T[i]? = some T[i] := by simp [this]
    rw [any_eq hc, any_eq ((C.same _ hlt).trans hc)]
    exact ⟨rfl, fun j hj => by cases hj; exact hlt⟩
  · right
    exact ⟨rfl, any_end (C.none (Nat.le_refl _)), any_eq C.lt⟩

/-- The value of an attribute selector (`CssAttributeSelectorValue`,
    sec-style-sheet-syntax-selectors). -/
theorem c171 (C : Cut U T m) {i : Nat} (hi : i ≤ m) :
    BR U T m (fun j => U[j]? = none) True (.ref 171) i := by
  have e : BR U T m (fun j => U[j]? = none) True (.ref 171) i ↔
      BR U T m (fun j => U[j]? = none) True rule171 i := by
    unfold BR SAME; rw [run_ref (b := rule171) (by decide +kernel) rfl, run_ref (b := rule171) (by decide +kernel) rfl]
  rw [e]
  unfold rule171
  have quoted : ∀ (q : Nat) (hq : q ≠ 60) (hq' : q ≠ 92), inRanges 60 [(q, q), (92, 92)] = false →
      okE (.seq (.lit [q] false) (.seq (.star (.choice (.ref 144) (.cls true [(q, q), (92, 92)]))) (.lit [q] false))) = true →
      SREL U T m (.seq (.lit [q] false) (.seq (.star (.choice (.ref 144) (.cls true [(q, q), (92, 92)]))) (.lit [q] false))) i ∧
      (¬ SAME U T m (.seq (.lit [q] false) (.seq (.star (.choice (.ref 144) (.cls true [(q, q), (92, 92)]))) (.lit [q] false))) i →
        U[i]? = some q) := by
    intro q hq hq' h60 ho
    refine c_ch C hq ho hi fun _ hi1 => ?_
    have ho2 : okE (.seq (.star (.choice (.ref 144) (.cls true [(q, q), (92, 92)]))) (.lit [q] false)) = true := by
      rw [okE_seq, Bool.and_eq_true] at ho; exact ho.2
    have ho3 : okE (.star (.choice (.ref 144) (.cls true [(q, q), (92, 92)]))) = true := by
      rw [okE_seq, Bool.and_eq_true] at ho2; exact ho2.1
    refine srel_seq ho2 (star_dead ho3 (i0 := 0) (fun j _ hj => ?_) (i + 1) (Nat.zero_le _) hi1) fun j hj _ _ => ?_
    · rcases cItem C h60 (by simp [inRanges]) (okE_star ho3) hj with h | ⟨h3, h4, h5⟩
      · exact .inl h
      · refine .inr ⟨fun n hn => ?_, fun _ => ⟨_, h5, Nat.lt_succ_self _⟩⟩
        rw [run_star ho3, h3] at hn; cases hn; rw [run_lit1]; exact endAt_nil h4 hq'
    · left; unfold SAME; rw [run_lit1, run_lit1]; exact same_lit1 C hq hj
  have a := quoted 34 (by decide) (by decide) (by decide) (by decide +kernel)
  have b := quoted 39 (by decide) (by decide) (by decide) (by decide +kernel)
  refine br_choice (by decide +kernel) (a.1.br fun _ => trivial) ?_ fun h => ?_
  · refine br_choice (by decide +kernel) (b.1.br fun _ => trivial) ?_ fun h => ?_
    · refine br_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ => ?_
      refine (br_star (i0 := 0) (by decide +kernel) (fun k _ hk => ?_) j (Nat.zero_le _) hj).mono
        (fun _ h => h) (fun h => h.elim)
      refine br_choice (by decide +kernel) (.inl (s144 C hk)) ?_ fun h => absurd (s144 C hk) h
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · left
        refine same_seq (by decide +kernel) (safe_same C (hi := hk)) fun n hn h1 _ => ?_
        have h1' : n = k := by rw [run_not (by decide +kernel)] at h1; split at h1 <;> simp_all
        subst h1'
        refine same_seq (by decide +kernel) (safe_same C (hi := hk)) fun n' hn h1 _ => ?_
        have h1' : n' = n := by rw [run_not (by decide +kernel)] at h1; split at h1 <;> simp_all
        subst h1'
        exact (cAny C hk).resolve_right fun h => by omega
      · right
        have hU : U[k]? = none := C.none (Nat.le_refl _)
        have hopU : run U (.seq (.not (.cls false [(92, 92), (93, 93)])) (.seq (.not (.ref 1)) .any)) k = none := by
          simp (disch := decide +kernel) only [run_seq', run_not, run_cls, run_any]
          simp [clsStep, hU, any_end hU, ws1_none.mpr (nws_end C)]
        have hopT : run T (.seq (.not (.cls false [(92, 92), (93, 93)])) (.seq (.not (.ref 1)) .any)) k = some (k + 1) := by
          simp (disch := decide +kernel) only [run_seq', run_not, run_cls, run_any]
          simp [clsStep, C.lt, any_eq C.lt, inRanges, ws1_none.mpr (nws_lt C)]
        rw [hopU, hopT]
        exact ⟨fun j hj => (by cases hj), fun _ => hU, fun _ => ⟨k + 1, rfl, Nat.lt_succ_self _⟩⟩
    · have := b.2 h
      simp (disch := decide +kernel) only [run_seq', run_not, run_cls]
      simp [clsStep, this, inRanges]
  · have := a.2 h
    simp (disch := decide +kernel) only [run_choice, run_seq', run_not, run_cls, run_lit1]
    simp [clsStep, this, inRanges, ch]

/-- `CssAttributeSelector` (sec-style-sheet-syntax-selectors). -/
theorem c169 (C : Cut U T m) {i : Nat} (hi : i ≤ m) :
    SREL U T m (.ref 169) i ∧ (¬ SAME U T m (.ref 169) i → U[i]? = some 91) := by
  have e1 : SREL U T m (.ref 169) i ↔ SREL U T m rule169 i := srel_ref (by decide +kernel) rfl
  have e2 : SAME U T m (.ref 169) i ↔ SAME U T m rule169 i := same_ref (by decide +kernel) rfl
  rw [e1, e2]
  unfold rule169
  refine c_ch C (by decide) (by decide +kernel) hi fun _ hi1 => ?_
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hi1))) fun j hj _ _ => ?_
  refine srel_seq (by decide +kernel) (.inl (s178 C hj)) fun j hj _ _ => ?_
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
  -- the rest after the matcher and the value
  have rest : ∀ k, (U[k]? = none ∨ ∃ c, U[k]? = some c ∧ c ∈ [36, 42, 94, 124, 126, 61]) →
      run U (.seq (.ref 0) (.seq (.star (.cls false [(65, 90), (97, 122)])) (.seq (.ref 0) (.lit [93] false)))) k = none := by
    intro k hk
    have hw : ¬ WsAt U k := by
      rcases hk with h | ⟨c, h, hc⟩
      · exact not_ws_none h
      · refine Pkg17Styling01.not_ws h ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hf : run U (.star (.cls false [(65, 90), (97, 122)])) k = some k := by
      rw [run_star (by decide +kernel), run_cls]
      have : clsStep U false [(65, 90), (97, 122)] k = none := by
        rcases hk with h | ⟨c, h, hc⟩
        · exact cls_end h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [clsStep, h, inRanges]
      rw [this]
    simp (disch := decide +kernel) only [run_seq', run_lit1]
    rw [ws_self hw]; simp only [Option.bind_some]
    rw [hf]; simp only [Option.bind_some]
    rw [ws_self hw]; simp only [Option.bind_some]
    rcases hk with h | ⟨c, h, hc⟩
    · exact ch_end h
    · refine ch_ne h ?_
      intro hh; subst hh; simp at hc
  have hP : BR U T m (fun k => U[k]? = none) (∃ c, U[j]? = some c ∧ c ∈ [36, 42, 94, 124, 126, 61])
      (.seq (.ref 170) (.seq (.ref 0) (.ref 171))) j := by
    have hs := safe_same C (e := .ref 170) (hi := hj)
    cases h170 : run U (.ref 170) j with
    | none =>
      left; unfold SAME
      rw [run_seq (by decide +kernel), run_seq (by decide +kernel), ← hs.1, h170]; simp
    | some k =>
      refine br_seq (by decide +kernel) hs fun n hn _ => ?_
      refine br_seq (by decide +kernel) (safe_same C (hi := hn)) fun n hn _ => ?_
      refine (c171 C hn).mono (fun _ h => h) fun _ => ?_
      rw [r170] at h170
      obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.mp h170
      rcases Option.or_eq_some_iff.mp hp with hp | ⟨_, hp⟩
      · obtain ⟨c, h3, h4, _⟩ := cls_some.mp hp
        refine ⟨c, h3, ?_⟩
        simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
          Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h4
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · cases hp; exact ⟨61, (ch_some.mp h2).1, by decide⟩
  refine srel_seq (by decide +kernel) ?_ fun k hk _ _ => ?_
  · unfold SAME DEAD Far
    rw [run_opt (by decide +kernel), run_opt (by decide +kernel)]
    rcases hP with h | ⟨h1, h2, h3⟩
    · rw [h.1]
      cases hr : run T (.seq (.ref 170) (.seq (.ref 0) (.ref 171))) j with
      | none => left; simp [hj]
      | some k => left; simpa using h.2 k hr
    · right
      refine ⟨fun k hk => ?_, fun hN k hk => ?_⟩
      · rcases Option.or_eq_some_iff.mp hk with hk1 | ⟨hk1, hk'⟩
        · exact rest k (.inl (h1 k hk1))
        · cases hk'; exact rest j (.inr (h2 hk1))
      · obtain ⟨n, hn, hm⟩ := h3 hN
        rw [hn] at hk; cases hk; exact hm
  · refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hk))) fun k hk _ _ => ?_
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hk))) fun k hk _ _ => ?_
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hk))) fun k hk _ _ => ?_
    exact (safe_same C (hi := hk)).srel

/-! ### Compound selectors and arguments -/

theorem ident_none {S : Array Nat} {i c : Nat} (h : S[i]? = some c)
    (hc : c ≠ 92 ∧ inRanges c [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)] = false) :
    run S (.ref 178) i = none := by
  have : run S op178 i = none := by
    rw [op178_eq, r179]; simp [ch, h, hc.1, clsStep, hc.2]
  rw [r178]
  cases h1 : (if ((ch S 45 i).or (some i)).bind (fun i => clsStep S false [(48, 57)] i) = none then some i else none) with
  | none => rfl
  | some j =>
    split at h1
    · cases h1; simp [this]
    · cases h1

/-- No simple selector begins with one of these code points (sec-style-sheet-syntax-selectors). -/
theorem sel_none {S : Array Nat} {i c : Nat} (h : S[i]? = some c)
    (hc : c ∈ [40, 41, 44, 47, 60, 62, 64, 123, 125]) : run S (.ref 159) i = none := by
  have hid : run S (.ref 178) i = none := ident_none h (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [r159, r160, r161, r164, r165, r166, r167, r169, r168, r162, hid, run_cls]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ch, h, litStep, litAt, clsStep, inRanges]

/-- What is known of a simple selector (sec-style-sheet-syntax-selectors): read as a text of its
    own, the content stops before the `(` of arguments that it does not finish, or fails at the `[`
    of an attribute selector that it does not finish. -/
def P159 (U T : Array Nat) (m i : Nat) : Prop :=
  BR U T m (fun j => U[j]? = some 40) (U[i]? = some 91) (.ref 159) i

theorem nth_none {S : Array Nat} {i c : Nat} (h : S[i]? = some c) (hc : c ∈ [40, 47]) :
    run S (.ref 176) i = none := by
  have hst : run S (.star (.cls false [(48, 57)])) i = some i := by
    rw [run_star (by decide +kernel), run_cls]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [clsStep, h, inRanges]
  rw [r176]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have hl : lowerAscii 40 = 40 ∧ lowerAscii 47 = 47 ∧ lowerAscii 110 = 110 := ⟨rfl, rfl, rfl⟩
  rcases hc with rfl | rfl <;> simp [run_cls, clsStep, h, inRanges, litStep, litAt, hst, hl]

/-- A compound selector, in the selector list of a rule or in arguments
    (sec-style-sheet-syntax-selectors). -/
theorem cCompound (C : Cut U T m) {n : Nat} (hn : n = 158 ∨ n = 175) {i : Nat} (hi : i ≤ m)
    (h : ∀ j, i ≤ j → j ≤ m → P159 U T m j) : BR U T m (SD0 U) (SD0 U i) (.ref n) i := by
  have key : ∀ (a : Expr), okE (.star a) = true → okE (.seq a (.star a)) = true →
      (∀ S : Array Nat, run S (.ref n) i = run S (.seq a (.star a)) i) →
      (∀ j, i ≤ j → j ≤ m → BR U T m (fun j => U[j]? = some 40) (U[j]? = some 91) a j) →
      (∀ j, U[j]? = some 40 → run U a j = none) → BR U T m (SD0 U) (SD0 U i) (.ref n) i := by
    intro a ho1 ho2 e ha h40
    unfold BR SAME
    rw [e, e, run_seq ho2, run_seq ho2]
    rcases ha i (Nat.le_refl _) hi with h | ⟨h1, h2, h3⟩
    · rw [h.1]
      cases hr : run T a i with
      | none => left; simp
      | some j =>
        have := br_star (B := SD0 U) ho1 (i0 := i) (fun j hj hjm =>
          (ha j hj hjm).mono (fun k hk => ⟨.inl hk, h40 k hk⟩) (fun h => .inr h)) j
          (run_le (okE_star ho1) hr) (h.2 j hr)
        exact this.mono (fun _ h => h) (fun h => h.elim)
    · right
      refine ⟨fun j hj => ?_, fun hn => ?_, fun hN => ?_⟩
      · obtain ⟨k, hk, hj⟩ := Option.bind_eq_some_iff.mp hj
        have := h1 k hk
        rw [run_star ho1, h40 k this] at hj; cases hj; exact .inl this
      · cases hr : run U a i with
        | none => exact .inr (h2 hr)
        | some k =>
          rw [hr] at hn
          obtain ⟨l, hl⟩ := star_some (S := U) ho1 k
          simp [hl] at hn
      · obtain ⟨k, hk, hm⟩ := h3 hN
        obtain ⟨l, hl⟩ := star_some (S := T) ho1 k
        exact ⟨l, by rw [hk]; exact hl, Nat.lt_of_lt_of_le hm (run_le ho1 hl)⟩
  rcases hn with rfl | rfl
  · refine key (.ref 159) (by decide +kernel) (by decide +kernel) (fun S => ?_) h
      fun j hj => sel_none hj (by decide)
    rw [r158, run_seq' (by decide +kernel)]
  · refine key op175 (by decide +kernel) (by decide +kernel) (fun S => ?_) (fun j hj hjm => ?_)
      fun j hj => ?_
    · rw [r175, run_seq' (by decide +kernel)]
    · exact br_choice (by decide +kernel) (.inl (safe_same C (hi := hjm))) (h j hj hjm)
        fun h => absurd (safe_same C (hi := hjm)) h
    · rw [op175_eq, nth_none hj (by decide), sel_none hj (by decide)]; rfl

theorem cplx_none {S : Array Nat} {n q : Nat} (hn : n = 155 ∨ n = 173) {c : Nat} (h : S[q]? = some c)
    (hc : c = 47 ∨ c = 64) : run S (.ref n) q = none := by
  have h159 : run S (.ref 159) q = none := sel_none h (by rcases hc with rfl | rfl <;> decide)
  have h157 : run S (.ref 157) q = none := by
    cases hr : run S (.ref 157) q with
    | none => rfl
    | some j =>
      obtain ⟨d, h1, h2⟩ := r157_some hr
      rw [h] at h1; cases h1; omega
  have h176 : run S (.ref 176) q = none := by
    have hst : run S (.star (.cls false [(48, 57)])) q = some q := by
      rw [run_star (by decide +kernel), run_cls]
      rcases hc with rfl | rfl <;> simp [clsStep, h, inRanges]
    rw [r176]
    have hl : lowerAscii 64 = 64 ∧ lowerAscii 47 = 47 ∧ lowerAscii 110 = 110 := ⟨rfl, rfl, rfl⟩
    rcases hc with rfl | rfl <;> simp [run_cls, clsStep, h, inRanges, litStep, litAt, hst, hl]
  rcases hn with rfl | rfl
  · rw [r155, run_star (by decide +kernel), op155_eq, h157]
    simp [r158, h159]
  · rw [r173, run_star (by decide +kernel), op173_eq, h176]
    simp [r175, op175_eq, h157, h159, h176]

/-- `CssPseudoArguments` (sec-style-sheet-syntax-selectors). -/
theorem c172 (C : Cut U T m) {i : Nat} (hi : i ≤ m) (h : ∀ j, i < j → j ≤ m → P159 U T m j) :
    SREL U T m (.ref 172) i ∧ (¬ SAME U T m (.ref 172) i → U[i]? = some 40) := by
  have e1 : SREL U T m (.ref 172) i ↔ SREL U T m rule172 i := srel_ref (by decide +kernel) rfl
  have e2 : SAME U T m (.ref 172) i ↔ SAME U T m rule172 i := same_ref (by decide +kernel) rfl
  rw [e1, e2]
  unfold rule172
  refine c_ch C (by decide) (by decide +kernel) hi fun _ hi1 => ?_
  have h173 : ∀ j, i < j → j ≤ m → BR U T m (SD U) True (.ref 173) j := by
    intro j hj hjm
    have := cComplex C (pre := .seq (.not (.ref 176)) (.seq (.ref 157) (.ref 0))) (n1 := 174) (n2 := 175)
      (.inr rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hjm fun k hk hkm => cCompound C (.inr rfl) hkm fun l hl hlm => h l (by omega) hlm
    unfold BR SAME at this ⊢
    rw [run_ref (b := rule173) (by decide +kernel) rfl, run_ref (b := rule173) (by decide +kernel) rfl]
    exact this
  have tl := cTail C (n := 173) (c := 41) (e := .lit [41] false) (.inr rfl) (by decide +kernel) (by decide +kernel)
    (fun q hq => by rw [run_lit1, ch_none]; exact hq) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun q hq => cplx_none (.inr rfl) hq (.inl rfl)) (i0 := i) h173
  refine srel_seq (by decide +kernel) ((c133 C hi1).dead fun q hq => ?_) fun j hj h1 _ => ?_
  · rw [run_seq (by decide +kernel), cplx_none (.inr rfl) hq.1 (.inl rfl)]; rfl
  · have hij := run_le (by decide +kernel) h1
    refine srel_seq (by decide +kernel) ((h173 j (by omega) hj).dead fun q hq => ?_) fun k hk h2 _ => ?_
    · exact (tail_sd (c := 41) (.inr rfl) (fun q hq => by rw [run_lit1, ch_none]; exact hq) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hq).2.2
    · have hjk := run_le (by decide +kernel) h2
      exact tl k (by omega) hk

theorem BR_ref {B : Nat → Prop} {D : Prop} {n b i} (hb : grammar.rules[n]? = some b) (hn : cssNT n = true) :
    BR U T m B D (.ref n) i ↔ BR U T m B D b i := by
  unfold BR SAME; rw [run_ref hb hn, run_ref hb hn]

theorem c_lit2 (C : Cut U T m) {a b : Nat} (ha : a ≠ 60) (hb : b ≠ 60) {i : Nat} (hi : i ≤ m) :
    SAME U T m (.lit [a, b] false) i :=
  safe_same C (by simp [safeE, safeLit, Ne.symm ha, Ne.symm hb]) rfl hi

/-- A pseudo-class or pseudo-element selector (sec-style-sheet-syntax-selectors). -/
theorem cPseudo (C : Cut U T m) {l : List Nat} (hs : safeE (.lit l false) = true)
    (ho : okE (.seq (.lit l false) (.seq (.ref 178) (.opt (.ref 172)))) = true) {i : Nat} (hi : i ≤ m)
    (h : ∀ j, i < j → j ≤ m → P159 U T m j) :
    BR U T m (fun j => U[j]? = some 40) False (.seq (.lit l false) (.seq (.ref 178) (.opt (.ref 172)))) i := by
  refine br_seq ho (safe_same C hs rfl hi) fun j hj h1 => ?_
  have hij := run_le (e := .lit l false) rfl h1
  refine br_seq (by decide +kernel) (s178 C hj) fun k hk h2 => ?_
  have hjk := run_le (by decide +kernel) h2
  obtain ⟨h3, h4⟩ := c172 C hk fun q hq hqm => h q (by omega) hqm
  unfold BR SAME
  rw [run_opt (by decide +kernel), run_opt (by decide +kernel)]
  by_cases hs : SAME U T m (.ref 172) k
  · rw [hs.1]
    cases hr : run T (.ref 172) k with
    | none => left; simp [hk]
    | some n => left; simpa using hs.2 n hr
  · obtain ⟨h5, h6⟩ := h3.resolve_left hs
    right
    rw [h5]
    refine ⟨fun n hn => ?_, by simp, fun hN => ?_⟩
    · simp at hn; subst hn; exact h4 hs
    · cases hr : run T (.ref 172) k with
      | none => exact absurd (by unfold SAME; rw [h5, hr]; simp) hs
      | some n => exact ⟨n, rfl, h6 hN n hr⟩

/-- **`CssSimpleSelector`** (sec-style-sheet-syntax-selectors). -/
theorem c159 (C : Cut U T m) : ∀ n i, i ≤ m → m - i = n → P159 U T m i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hi hn
  have h : ∀ j, i < j → j ≤ m → P159 U T m j := fun j h1 h2 => ih (m - j) (by omega) j h2 rfl
  have pct : ∀ {S : Array Nat} {c : Nat}, S[i]? = some c → inRanges c [(48, 57)] = false →
      run S (.ref 168) i = none := by
    intro S c h1 h2
    rw [r168, run_cls]; simp [clsStep, h1, h2]
  have type : ∀ {S : Array Nat} {c : Nat}, S[i]? = some c →
      (c ≠ 92 ∧ inRanges c [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)] = false) →
      run S (.ref 162) i = none := by
    intro S c h1 h2
    rw [r162, ident_none h1 h2]; rfl
  unfold P159
  rw [BR_ref (b := rule159) (by decide +kernel) rfl]
  unfold rule159
  have s164 : SAME U T m (.ref 164) i := by
    rw [same_ref (b := rule164) (by decide +kernel) rfl]
    exact same_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ _ => s178 C hj
  have s165 : SAME U T m (.ref 165) i := by
    rw [same_ref (b := rule165) (by decide +kernel) rfl]
    exact same_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ _ => s178 C hj
  have s161 : SAME U T m (.ref 161) i := by
    rw [same_ref (b := rule161) (by decide +kernel) rfl]
    exact same_seq (by decide +kernel) (safe_same C (hi := hi)) fun j hj _ _ => s163 C hj
  have s162 : SAME U T m (.ref 162) i := by
    rw [same_ref (b := rule162) (by decide +kernel) rfl]
    exact same_seq (by decide +kernel) (s178 C hi) fun j hj _ _ => s163 C hj
  have start : ∀ (l : List Nat), safeE (.lit l false) = true →
      okE (.seq (.lit l false) (.seq (.ref 178) (.opt (.ref 172)))) = true →
      ¬ SAME U T m (.seq (.lit l false) (.seq (.ref 178) (.opt (.ref 172)))) i → run U (.lit l false) i ≠ none := by
    intro l hs ho hn h1
    apply hn
    have h2 := (safe_same C hs (e := .lit l false) rfl hi).1 ▸ h1
    unfold SAME; rw [run_seq ho, run_seq ho, h1, h2]; simp
  refine br_choice (by decide +kernel) (.inl (safe_same C (hi := hi))) ?_ fun h => absurd (safe_same C (hi := hi)) h
  refine br_choice (by decide +kernel) (.inl s161) ?_ fun h => absurd s161 h
  refine br_choice (by decide +kernel) (.inl s164) ?_ fun h => absurd s164 h
  refine br_choice (by decide +kernel) (.inl s165) ?_ fun h => absurd s165 h
  refine br_choice (by decide +kernel) ?_ ?_ fun hs => ?_
  · rw [BR_ref (b := rule166) (by decide +kernel) rfl]
    exact (cPseudo C (by decide) (by decide +kernel) hi h).mono (fun _ h => h) False.elim
  · refine br_choice (by decide +kernel) ?_ ?_ fun hs => ?_
    · rw [BR_ref (b := rule167) (by decide +kernel) rfl]
      exact (cPseudo C (by decide) (by decide +kernel) hi h).mono (fun _ h => h) False.elim
    · refine br_choice (by decide +kernel) ((c169 C hi).1.br (c169 C hi).2) ?_ fun hs => ?_
      · refine .inl (same_choice (by decide +kernel) (safe_same C (hi := hi)) fun _ => s162)
      · have h1 := (c169 C hi).2 hs
        rw [run_choice (by decide +kernel), pct h1 (by decide), type h1 (by decide)]; rfl
    · rw [same_ref (b := rule167) (by decide +kernel) rfl] at hs
      have h1 := start [58] (by decide) (by decide +kernel) hs
      rw [run_lit1, ne_eq, ch_none, ne_eq, Decidable.not_not] at h1
      simp (disch := decide +kernel) only [run_choice, pct h1 (by decide), type h1 (by decide)]
      rw [r169]; simp [ch, h1]
  · rw [same_ref (b := rule166) (by decide +kernel) rfl] at hs
    have h1 := start [58, 58] (by decide) (by decide +kernel) hs
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h1
    rw [run_lit, lit2_some] at hj
    obtain ⟨h1, h2, _⟩ := hj
    simp (disch := decide +kernel) only [run_choice, pct h1 (by decide), type h1 (by decide)]
    rw [r169, r167]
    simp [ch, h1, ident_none h2 (by decide)]

/-- **`CssSelectorList`** (sec-style-sheet-syntax-selectors). -/
theorem c154 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SREL U T m (.ref 154) i := by
  have h155 : ∀ j, j ≤ m → BR U T m (SD U) True (.ref 155) j := by
    intro j hjm
    rw [BR_ref (b := rule155) (by decide +kernel) rfl]
    exact cComplex C (n1 := 156) (n2 := 158) (.inl rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hjm
      fun k _ hkm => cCompound C (.inl rfl) hkm fun l _ hlm => c159 C _ l hlm rfl
  rw [srel_ref (b := rule154) (by decide +kernel) rfl]
  unfold rule154
  have he : ∀ q, U[q]? ≠ some 123 → run U (.and (.lit [123] false)) q = none := fun q hq => by
    rw [run_and (by decide +kernel), run_lit1, ch_none.mpr hq]; rfl
  refine srel_seq (by decide +kernel) ((h155 i hi).dead fun q hq => ?_) fun j hj h1 _ => ?_
  · exact (tail_sd (c := 123) (.inl rfl) he (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hq).2.2
  · exact cTail C (n := 155) (c := 123) (.inl rfl) (by decide +kernel) (by decide +kernel)
      he (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun q hq => cplx_none (.inl rfl) hq (.inl rfl)) (i0 := 0) (fun k _ h => h155 k h) j (Nat.zero_le _) hj

/-! ## Declarations -/

/-- `CssDeclarationProperty` (sec-style-sheet-syntax-rules): a property that the content does not
    end reaches the end of the content read as a text of its own. -/
theorem c140 (C : Cut U T m) {i : Nat} (hi : i ≤ m) :
    BR U T m (fun j => U[j]? = none) False (.ref 140) i := by
  rw [BR_ref (b := rule140) (by decide +kernel) rfl]
  unfold rule140
  refine br_star (i0 := 0) (by decide +kernel) (fun k _ hk => ?_) i (Nat.zero_le _) hi
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · left
    refine same_seq (by decide +kernel) (safe_same C (hi := hk)) fun n hn h1 _ => ?_
    have h1' : n = k := by rw [run_not (by decide +kernel)] at h1; split at h1 <;> simp_all
    subst h1'
    refine same_seq (by decide +kernel) (safe_same C (hi := hk)) fun n' hn h1 _ => ?_
    have h1' : n' = n := by rw [run_not (by decide +kernel)] at h1; split at h1 <;> simp_all
    subst h1'
    exact (cAny C hk).resolve_right fun h => by omega
  · right
    have hU : U[k]? = none := C.none (Nat.le_refl _)
    have eU : run U op140 k = none := by rw [op140_eq]; simp [ch, hU, any_end hU, ws1_none.mpr (nws_end C)]
    have eT : run T op140 k = some (k + 1) := by
      rw [op140_eq]; simp [ch, C.lt, any_eq C.lt, ws1_none.mpr (nws_lt C)]
    exact ⟨fun j hj => (by rw [eU] at hj; cases hj), fun _ => hU, fun _ => ⟨k + 1, eT, Nat.lt_succ_self _⟩⟩

/-- White space is made of items of a value (sec-style-sheet-syntax-values). -/
theorem ws_items {S : Array Nat} {i j : Nat} (h : WsRun S i j) : Steps (run S (.ref 143)) i j := by
  obtain ⟨h1, h2, _⟩ := h
  induction hn : j - i generalizing i with
  | zero => have : i = j := by omega
            subst this; exact .refl
  | succ n ih =>
    have hij : i < j := by omega
    obtain ⟨c, hc, hw⟩ := wsAt_iff.mp (h2 i (Nat.le_refl _) hij)
    have hne : ∀ d, d ∈ [34, 39, 59, 92, 123, 125, 47, 117, 85] → c ≠ d := by
      intro d hd hcd; subst hcd
      revert hw; revert hd; revert c; intro c _ hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine .step (item_plain hc (fun h => ?_) (url_none hc ?_ ?_ ?_)) (ih (by omega) (fun k h3 h4 => h2 k (by omega) h4) (by omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hne _ (by decide) rfl
    · exact hne _ (by decide)
    · exact hne _ (by decide)
    · exact hne _ (by decide)

/-- A separator is made of items of a value (sec-style-sheet-syntax-values). -/
theorem sep_items {S : Array Nat} {i j : Nat} (h : run S (.ref 133) i = some j) :
    Steps (run S (.ref 143)) i j := by
  rw [r133] at h
  obtain ⟨p, hp, h'⟩ := Option.bind_eq_some_iff.mp h
  refine (ws_items ((ws_iff _ _).mp hp)).trans ?_
  have hs := ((star_iff (by decide +kernel) _ _).mp h').1
  clear h h' hp
  induction hs with
  | refl => exact .refl
  | step h1 _ ih =>
    rw [op133_eq] at h1
    obtain ⟨q, hq, h1⟩ := Option.bind_eq_some_iff.mp h1
    exact (Steps.step (item_cmt hq) (ws_items ((ws_iff _ _).mp h1))).trans ih

theorem prop_skip {S : Array Nat} {i : Nat} (h : S[i]? = some 45) : run S (.ref 140) i = run S (.ref 140) (i + 1) := by
  rw [r140, r140, run_star (by decide +kernel), op140_eq]
  simp [ch, h, any_eq h, ws1_none.mpr (not_ws h (by decide))]

/-- `CssDeclaration` (sec-style-sheet-syntax-rules). -/
theorem c139 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SREL U T m (.ref 139) i := by
  rw [srel_ref (b := rule139) (by decide +kernel) rfl]
  unfold rule139
  have eof : ∀ q, U[q]? = none → run U (.ref 0) q = some q ∧ ch U 58 q = none ∧ run U (.ref 142) q = none ∧
      run U (.ref 133) q = some q ∧ run U (.ref 143) q = none := by
    intro q hq
    have h1 := ws_self (not_ws_none hq)
    refine ⟨h1, ch_end hq, (vn_end (.inl hq)).2, ?_, (vn_end (.inl hq)).1⟩
    rw [r133, h1]; simp only [Option.bind_some]
    rw [run_star (by decide +kernel), op133_eq, cmt_none (by simp [hq])]; rfl
  have hA : SREL U T m (.seq (.lit [45, 45] false) (.seq (.ref 140) (.seq (.ref 0) (.seq (.opt (.lit [58] false)) (.seq (.ref 142) (.ref 141)))))) i := by
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hi))) fun j hj _ _ => ?_
    refine srel_seq (by decide +kernel) ((c140 C hj).dead fun q hq => ?_) fun j hj _ _ => ?_
    · obtain ⟨h1, h2, h3, _⟩ := eof q hq
      simp (disch := decide +kernel) only [run_seq', run_opt, run_lit1, h1, h2, h3, Option.bind_some,
        Option.none_or, Option.bind_none]
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
    refine srel_seq (by decide +kernel) ?_ fun j hj _ _ => (safe_same C (hi := hj)).srel
    by_cases hs : SAME U T m (.ref 142) j
    · exact .inl hs
    · exact .inr ((cVal C hj).dead hs)
  refine srel_choice (by decide +kernel) hA (fun _ => ?_) fun hs => ?_
  · refine srel_seq (by decide +kernel) ((c140 C hi).dead fun q hq => ?_) fun j hj _ _ => ?_
    · obtain ⟨h1, h2, _, h4, h5⟩ := eof q hq
      simp (disch := decide +kernel) only [run_seq', run_opt, run_lit1, h1, h2, h4, h5, Option.bind_some,
        Option.none_or, Option.bind_none]
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
    refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hj))) fun j hj _ _ => ?_
    refine srel_seq (by decide +kernel) ((c133 C hj).dead fun q hq => ?_) fun j hj _ _ => ?_
    · rw [run_seq (by decide +kernel), (vn_cmt hq.1 hq.2.1 hq.2.2).1]; rfl
    -- the first item and the rest of the value
    rcases c143 C hj with h | ⟨h1, h2⟩
    · refine srel_seq (by decide +kernel) (.inl h) fun j hj _ _ => ?_
      refine srel_seq (by decide +kernel) ?_ fun j hj _ _ => (safe_same C (hi := hj)).srel
      by_cases hs : SAME U T m (.ref 142) j
      · exact .inl hs
      · exact .inr ((cVal C hj).dead hs)
    · right
      refine ⟨?_, fun hN k hk => ?_⟩
      · cases hr : run U (.ref 143) j with
        | none => rw [run_seq (by decide +kernel), hr]; rfl
        | some k =>
          rw [v_step hr] at h1
          rw [run_seq (by decide +kernel), hr]; simp only [Option.bind_some]
          rw [run_seq (by decide +kernel), h1]; rfl
      · rw [run_seq (by decide +kernel)] at hk
        obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.mp hk
        rw [run_seq (by decide +kernel)] at hk
        obtain ⟨q, hq, hk⟩ := Option.bind_eq_some_iff.mp hk
        exact Nat.lt_of_lt_of_le (h2 hN q (by rw [v_step hp]; exact hq)) (run_le (by decide +kernel) hk)
  · -- the first alternative fails only in the short text: then the second one does too
    have hn := (hA.resolve_left hs).1
    have h1 : run U (.lit [45, 45] false) i ≠ none := by
      intro h1; apply hs
      have h2 := (safe_same C (e := .lit [45, 45] false) (hi := hi)).1 ▸ h1
      unfold SAME; rw [run_seq (by decide +kernel), run_seq (by decide +kernel), h1, h2]; simp
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h1
    have hj2 := hj
    rw [run_lit, lit2_some] at hj2
    obtain ⟨h3, h4, rfl⟩ := hj2
    have hp : run U (.ref 140) (i + 2) = run U (.ref 140) i := by rw [prop_skip h3, prop_skip h4]
    cases hB : run U (.seq (.ref 140) (.seq (.ref 0) (.seq (.opt (.lit [58] false)) (.seq (.ref 133) (.seq (.ref 143) (.seq (.ref 142) (.ref 141))))))) i with
    | none => rfl
    | some k =>
      exfalso
      simp (disch := decide +kernel) only [run_seq'] at hB hn
      obtain ⟨p, hp', hB⟩ := Option.bind_eq_some_iff.mp hB
      obtain ⟨q, hq, hB⟩ := Option.bind_eq_some_iff.mp hB
      obtain ⟨r, hr, hB⟩ := Option.bind_eq_some_iff.mp hB
      obtain ⟨s, hs', hB⟩ := Option.bind_eq_some_iff.mp hB
      obtain ⟨t, ht, hB⟩ := Option.bind_eq_some_iff.mp hB
      have hv : run U (.ref 142) r = run U (.ref 142) t := (v_steps (sep_items hs')).trans (v_step ht)
      rw [hj] at hn
      simp only [Option.bind_some] at hn
      rw [hp, hp'] at hn
      simp only [Option.bind_some] at hn
      rw [hq] at hn
      simp only [Option.bind_some] at hn
      rw [hr] at hn
      simp only [Option.bind_some] at hn
      rw [hv, hB] at hn; cases hn

/-! ## Rules, at-rules, blocks -/

/-- `CssBlock`, from the items after its `{` (sec-style-sheet-syntax-rules). -/
theorem c137 (C : Cut U T m) {i : Nat} (hi : i ≤ m) (h : ∀ j, i < j → j ≤ m → SREL U T m (.ref 138) j) :
    SREL U T m (.ref 137) i ∧ (¬ SAME U T m (.ref 137) i → U[i]? = some 123) := by
  have e1 : SREL U T m (.ref 137) i ↔ SREL U T m rule137 i := srel_ref (by decide +kernel) rfl
  have e2 : SAME U T m (.ref 137) i ↔ SAME U T m rule137 i := same_ref (by decide +kernel) rfl
  rw [e1, e2]
  unfold rule137
  refine c_ch C (by decide) (by decide +kernel) hi fun _ hi1 => ?_
  have hop47 : ∀ q, U[q]? = some 47 → U[q + 1]? = some 42 → run U op137 q = none := by
    intro q h1 h2
    rw [op137_eq]; simp [ch, h1, litStep, litAt, h2]
  refine srel_seq (by decide +kernel) ((c133 C hi1).dead fun q hq => ?_) fun j hj h1 _ => ?_
  · rw [run_seq (by decide +kernel), run_star (a := op137) (by decide +kernel), hop47 q hq.1 hq.2.1]
    simp [run_lit1, ch, hq.1]
  have hij := run_le (by decide +kernel) h1
  refine srel_seq (by decide +kernel) (star_dead (a := op137) (by decide +kernel) (i0 := i + 1) (fun k hk hkm => ?_) j hij hj)
    fun k hk _ _ => (safe_same C (hi := hk)).srel
  by_cases hs : SAME U T m op137 k
  · exact .inl hs
  right
  -- the parts of an item
  have g : ∀ {S : Array Nat}, (ch S 125 k = none ∧ litStep S [47, 42] false k = none) →
      run S op137 k = (run S (.ref 138) k).bind fun q => run S (.ref 133) q := by
    intro S h; rw [op137_eq]; simp [h.1, h.2]
  have h125 := safe_same C (e := .lit [125] false) (hi := hkm)
  have hcm := safe_same C (e := .lit [47, 42] false) (hi := hkm)
  unfold SAME at h125 hcm
  rw [run_lit1, run_lit1] at h125
  rw [run_lit, run_lit] at hcm
  have hgU : ch U 125 k = none ∧ litStep U [47, 42] false k = none := by
    cases ha : ch U 125 k with
    | some n =>
      have hb : ch T 125 k = some n := h125.1 ▸ ha
      exact absurd (by unfold SAME; rw [op137_eq, op137_eq]; simp [ha, hb]) hs
    | none =>
      refine ⟨rfl, ?_⟩
      cases hc : litStep U [47, 42] false k with
      | none => rfl
      | some n =>
        have hb : ch T 125 k = none := h125.1 ▸ ha
        have hd : litStep T [47, 42] false k = some n := hcm.1 ▸ hc
        exact absurd (by unfold SAME; rw [op137_eq, op137_eq]; simp [ha, hb, hc, hd]) hs
  have hgT : ch T 125 k = none ∧ litStep T [47, 42] false k = none := by
    rw [← h125.1, ← hcm.1]; exact hgU
  have eU := g hgU
  have eT := g hgT
  have hend : run U (.lit [125] false) k = none := by rw [run_lit1]; exact hgU.1
  have fail : run U op137 k = none → (NoCross T m → Far T m op137 k) →
      (∀ n, run U (.star op137) k = some n → run U (.lit [125] false) n = none) ∧
        (NoCross T m → ∃ n, run T op137 k = some n ∧ m < n) := by
    intro h1 h2
    refine ⟨fun n hn => ?_, fun hN => ?_⟩
    · rw [run_star (by decide +kernel), h1] at hn; cases hn; exact hend
    · cases ht : run T op137 k with
      | none => exact absurd (by unfold SAME; rw [h1, ht]; simp) hs
      | some n => exact ⟨n, rfl, h2 hN n ht⟩
  rcases h k hk hkm with h1 | ⟨h1, h2⟩
  · cases hr : run T (.ref 138) k with
    | none => exact absurd (by unfold SAME; rw [eU, eT, h1.1, hr]; simp) hs
    | some p =>
      have hrU : run U (.ref 138) k = some p := h1.1 ▸ hr
      rw [hrU] at eU; rw [hr] at eT
      simp only [Option.bind_some] at eU eT
      rcases c133 C (h1.2 p hr) with h3 | ⟨h3, h4, h5⟩
      · exact absurd (by unfold SAME; rw [eU, eT]; exact h3) hs
      · refine ⟨fun n hn => ?_, fun hN => ?_⟩
        · cases hq : run U (.ref 133) p with
          | none => exact (h4 hq).elim
          | some q =>
            rw [run_star (by decide +kernel), eU, hq] at hn
            simp only at hn
            have h6 := h3 q hq
            rw [run_star (by decide +kernel), hop47 q h6.1 h6.2.1] at hn; cases hn
            simp [run_lit1, ch, h6.1]
        · obtain ⟨n, hn, hm⟩ := h5 hN
          exact ⟨n, eT.trans hn, hm⟩
  · refine fail (by rw [eU, h1]; rfl) fun hN n hn => ?_
    rw [eT] at hn
    obtain ⟨p, hp, hn⟩ := Option.bind_eq_some_iff.mp hn
    exact Nat.lt_of_lt_of_le (h2 hN p hp) (run_le (by decide +kernel) hn)

/-- `CssAtRule` (sec-style-sheet-syntax-rules). -/
theorem c135 (C : Cut U T m) {i : Nat} (hi : i ≤ m) (h : ∀ j, i < j → j ≤ m → SREL U T m (.ref 138) j) :
    SREL U T m (.ref 135) i ∧ (¬ SAME U T m (.ref 135) i → U[i]? = some 64) := by
  have e1 : SREL U T m (.ref 135) i ↔ SREL U T m rule135 i := srel_ref (by decide +kernel) rfl
  have e2 : SAME U T m (.ref 135) i ↔ SAME U T m rule135 i := same_ref (by decide +kernel) rfl
  rw [e1, e2]
  unfold rule135
  refine c_ch C (by decide) (by decide +kernel) hi fun _ hi1 => ?_
  refine srel_seq (by decide +kernel) (.inl (s178 C hi1)) fun j hj h1 _ => ?_
  have hij := run_le (by decide +kernel) h1
  refine srel_seq (by decide +kernel) ?_ fun k hk h2 _ => ?_
  · by_cases hs : SAME U T m (.ref 142) j
    · exact .inl hs
    · exact .inr ((cVal C hj).dead hs)
  · have hjk := run_le (by decide +kernel) h2
    have hb := c137 C hk fun l hl hlm => h l (by omega) hlm
    refine srel_choice (by decide +kernel) hb.1 (fun _ => (safe_same C (hi := hk)).srel) fun hs => ?_
    rw [run_lit1, ch_ne (hb.2 hs) (by decide)]

/-- `CssRule` (sec-style-sheet-syntax-rules). -/
theorem c136 (C : Cut U T m) {i : Nat} (hi : i ≤ m) (h : ∀ j, i < j → j ≤ m → SREL U T m (.ref 138) j) :
    SREL U T m (.ref 136) i := by
  rw [srel_ref (b := rule136) (by decide +kernel) rfl]
  unfold rule136
  refine srel_seq (by decide +kernel) ?_ fun j hj h1 _ => ?_
  · by_cases hs : SAME U T m (.ref 154) i
    · exact .inl hs
    · exact .inr ((c154 C hi).dead hs)
  · have hij := run_le (by decide +kernel) h1
    exact (c137 C hj fun l hl hlm => h l (by omega) hlm).1

theorem rule_at {S : Array Nat} {i : Nat} (h : S[i]? = some 64) : run S (.ref 136) i = none := by
  rw [r136, r154, cplx_none (.inl rfl) h (.inr rfl)]; rfl

/-- **`CssBlockItem`** (sec-style-sheet-syntax-rules). -/
theorem c138 (C : Cut U T m) : ∀ n i, i ≤ m → m - i = n → SREL U T m (.ref 138) i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hi hn
  have h : ∀ j, i < j → j ≤ m → SREL U T m (.ref 138) j := fun j h1 h2 => ih (m - j) (by omega) j h2 rfl
  rw [srel_ref (b := rule138) (by decide +kernel) rfl]
  unfold rule138
  have hat := c135 C hi h
  have nn : ∀ {S : Array Nat} {e : Expr} {j : Nat}, okE e = true → run S (.not e) i = some j → j = i ∧ run S e i = none := by
    intro S e j ho hj; rw [run_not ho] at hj; split at hj <;> simp_all
  refine srel_choice (by decide +kernel) hat.1 (fun _ => ?_) fun hs => ?_
  case refine_2 =>
    rw [run_seq (by decide +kernel), run_not (by decide +kernel), run_lit1, ch_eq (hat.2 hs)]; rfl
  refine srel_seq (by decide +kernel) (.inl (safe_same C (hi := hi))) fun j hj h1 _ => ?_
  obtain ⟨rfl, _⟩ := nn (by decide +kernel) h1
  by_cases hv : SAME U T m (.ref 142) j
  case neg =>
    have hv1 := ((cVal C hj).resolve_left hv).1
    right
    refine ⟨by rw [run_seq (by decide +kernel), run_and (by decide +kernel), hv1]; rfl, fun hN => ?_⟩
    exact absurd (cVal_same C hN hj) hv
  have hand : ∀ {e : Expr}, okE e = true → SAME U T m e j → SAME U T m (.and e) j := by
    intro e ho h; unfold SAME; rw [run_and ho, run_and ho, h.1]
    cases run T e j <;> simp [hj]
  have hnot : ∀ {e : Expr}, okE e = true → SAME U T m e j → SAME U T m (.not e) j := by
    intro e ho h; unfold SAME; rw [run_not ho, run_not ho, h.1]
    split <;> simp [hj]
  have hbr : SAME U T m (.seq (.ref 142) (.lit [123] false)) j :=
    same_seq (by decide +kernel) hv fun k hk _ _ => safe_same C (hi := hk)
  refine srel_seq (by decide +kernel) (.inl (hand (by decide +kernel) hv)) fun k hk h2 _ => ?_
  have h2' : k = j := by
    rw [run_and (by decide +kernel)] at h2
    obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.mp h2; exact h2.symm
  subst h2'
  have hrule : SREL U T m (.seq (.and (.seq (.ref 142) (.lit [123] false))) (.ref 136)) k := by
    refine srel_seq (by decide +kernel) (.inl (hand (by decide +kernel) hbr)) fun l hl h3 _ => ?_
    have h3' : l = k := by
      rw [run_and (by decide +kernel)] at h3
      obtain ⟨_, _, h3⟩ := Option.map_eq_some_iff.mp h3; exact h3.symm
    subst h3'
    exact c136 C hl h
  refine srel_choice (by decide +kernel) hrule (fun _ => ?_) fun hs => ?_
  · refine srel_seq (by decide +kernel) (.inl (hnot (by decide +kernel) hbr)) fun l hl _ _ => c139 C hl
  · have h4 : run U (.seq (.ref 142) (.lit [123] false)) k ≠ none := by
      intro h4; apply hs
      have h5 := hbr.1 ▸ h4
      unfold SAME
      rw [run_seq (by decide +kernel), run_seq (by decide +kernel), run_and (by decide +kernel),
        run_and (by decide +kernel), h4, h5]; simp
    rw [run_seq (by decide +kernel), run_not (by decide +kernel), ite_eq_right h4]; rfl

/-! ## The whole style sheet -/

/-- `CssTopLevelItem` (sec-style-sheet-syntax-top). -/
theorem c132 (C : Cut U T m) {i : Nat} (hi : i ≤ m) : SREL U T m (.ref 132) i := by
  have h : ∀ j, i < j → j ≤ m → SREL U T m (.ref 138) j := fun j _ h2 => c138 C _ j h2 rfl
  rw [srel_ref (b := rule132) (by decide +kernel) rfl]
  unfold rule132
  have hat := c135 C hi h
  exact srel_choice (by decide +kernel) hat.1 (fun _ => c136 C hi h) fun hs => rule_at (hat.2 hs)

/-- **`Css`** (sec-style-sheet-syntax-top): the texts agree, or the content read as a text of its
    own is not matched to its end, and in the long text the style sheet ends after the content. -/
theorem c130 (C : Cut U T m) {i : Nat} (hi : i ≤ m) :
    BR U T m (fun j => ∃ c, U[j]? = some c) False (.ref 130) i := by
  have top : ∀ j, j ≤ m → BR U T m (fun j => U[j]? = some 47 ∧ U[j + 1]? = some 42 ∧ run U (.ref 134) j = none) False (.ref 131) j := by
    intro j hj
    rw [BR_ref (b := rule131) (by decide +kernel) rfl]
    unfold rule131
    refine br_seq (by decide +kernel) (safe_same C (hi := hj)) fun k hk _ => ?_
    refine br_star (i0 := 0) (by decide +kernel) (fun l _ hl => ?_) k (Nat.zero_le _) hk
    have hin : ¬ SAME U T m (.ref 134) l → run U (.choice (.lit [60, 33, 45, 45] false) (.lit [45, 45, 62] false)) l = none := by
      intro hs
      have := (c134_start C hl hs).1
      simp (disch := decide +kernel) only [run_choice, run_lit2]
      simp [litStep, litAt, this]
    have h1 : SREL U T m (.choice (.ref 134) (.choice (.lit [60, 33, 45, 45] false) (.lit [45, 45, 62] false))) l :=
      srel_choice (by decide +kernel) (c134 C hl) (fun _ => (safe_same C (hi := hl)).srel) hin
    have h2 := srel_seq (a := .choice (.ref 134) (.choice (.lit [60, 33, 45, 45] false) (.lit [45, 45, 62] false)))
      (b := .ref 0) (i := l) (U := U) (T := T) (m := m) (by decide +kernel)
      (by by_cases hs : SAME U T m (.choice (.ref 134) (.choice (.lit [60, 33, 45, 45] false) (.lit [45, 45, 62] false))) l
          · exact .inl hs
          · exact .inr (h1.dead hs))
      fun n hn _ _ => (safe_same C (hi := hn)).srel
    refine h2.br fun hs => ?_
    refine c134_start C hl fun hs' => hs ?_
    exact same_seq (by decide +kernel) (same_choice (by decide +kernel) hs' fun _ => safe_same C (hi := hl))
      fun n hn _ _ => safe_same C (hi := hn)
  have item47 : ∀ j c, U[j]? = some c → c = 47 → run U op130 j = none := by
    intro j c hc h
    subst h
    rw [op130_eq, r132, r135, r136, r154, cplx_none (.inl rfl) hc (.inl rfl)]; simp [ch, hc]
  rw [BR_ref (b := rule130) (by decide +kernel) rfl]
  unfold rule130
  -- the repetition of items
  have hstar : ∀ j, j ≤ m → BR U T m (fun j => ∃ c, U[j]? = some c) False (.star op130) j := by
    intro j hj
    refine br_star (i0 := 0) (by decide +kernel) (fun k _ hk => ?_) j (Nat.zero_le _) hj
    rcases c132 C hk with h | ⟨h1, h2⟩
    · refine br_seq (by decide +kernel) h fun n hn _ => ?_
      exact (top n hn).mono (fun p hp => ⟨⟨47, hp.1⟩, item47 p 47 hp.1 rfl⟩) False.elim
    · by_cases hs : SAME U T m op130 k
      · exact .inl hs
      have hU : run U op130 k = none := by rw [op130_eq, h1]; rfl
      right
      refine ⟨fun j hj => (by rw [hU] at hj; cases hj), fun _ => ?_, fun hN => ?_⟩
      · cases hc : U[k]? with
        | some c => exact ⟨c, rfl⟩
        | none =>
          exfalso
          -- at the end of the content neither text has an item
          have hkm : k = m := by
            rcases Nat.lt_or_eq_of_le hk with h | h
            · have : k < U.size := by rw [C.size]; exact h
              simp [this] at hc
            · exact h
          subst hkm
          apply hs
          have h60 := C.lt
          have hT : run T op130 k = none := by
            have h155 : run T (.ref 155) k = none := by
              have h157 : run T (.ref 157) k = none := by
                cases hr : run T (.ref 157) k with
                | none => rfl
                | some j =>
                  obtain ⟨d, h1, h2⟩ := r157_some hr
                  rw [h60] at h1; cases h1; omega
              rw [r155, run_star (by decide +kernel), op155_eq, h157]
              simp [r158, sel_none h60 (by decide)]
            rw [op130_eq, r132, r135, r136, r154, h155]; simp [ch, h60]
          unfold SAME; rw [hU, hT]; simp
      · cases ht : run T op130 k with
        | none => exact absurd (by unfold SAME; rw [hU, ht]; simp) hs
        | some n =>
          refine ⟨n, rfl, ?_⟩
          rw [op130_eq] at ht
          obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp ht
          exact Nat.lt_of_lt_of_le (h2 hN p hp) (run_le (by decide +kernel) ht)
  rcases top i hi with h | ⟨h1, h2, h3⟩
  · refine br_seq (by decide +kernel) h fun n hn _ => hstar n hn
  · right
    refine ⟨fun j hj => ?_, fun hn => ?_, fun hN => ?_⟩
    · rw [run_seq (by decide +kernel)] at hj
      obtain ⟨p, hp, hj⟩ := Option.bind_eq_some_iff.mp hj
      have := (h1 p hp).1
      rw [run_star (by decide +kernel), item47 p 47 this rfl] at hj; cases hj; exact ⟨47, this⟩
    · rw [run_seq (by decide +kernel)] at hn
      cases hr : run U (.ref 131) i with
      | none => exact h2 hr
      | some p =>
        rw [hr] at hn
        obtain ⟨l, hl⟩ := star_some (S := U) (a := op130) (by decide +kernel) p
        simp [hl] at hn
    · obtain ⟨n, hn, hm⟩ := h3 hN
      obtain ⟨l, hl⟩ := star_some (S := T) (a := op130) (by decide +kernel) n
      exact ⟨l, by rw [run_seq (by decide +kernel), hn]; exact hl,
        Nat.lt_of_lt_of_le hm (run_le (by decide +kernel) hl)⟩

end

/-- **A well-formed style sheet stays one before an end tag, and only it is one**
    (css.syntax.accept, sec-style-sheet-syntax): if the text of `T` before `m` (`U`), read as a
    text of its own from `i`, is matched to its end, then `Css` in `T` matches exactly the same
    text; conversely, if `Css` in `T` ends at `m`, then the text is matched to its end when it is
    read as a text of its own, provided that no value of the content reaches over `m`. -/
theorem cut_iff {U T : Array Nat} {m : Nat} (C : Cut U T m) {i : Nat} (hi : i ≤ m) :
    (run U (.ref 130) i = some m → run T (.ref 130) i = some m) ∧
    (NoCross T m → run T (.ref 130) i = some m → run U (.ref 130) i = some m) := by
  rcases c130 C hi with h | ⟨h1, _, h3⟩
  · exact ⟨fun hu => h.1 ▸ hu, fun _ ht => h.1 ▸ ht⟩
  · refine ⟨fun hu => ?_, fun hN ht => ?_⟩
    · obtain ⟨c, hc⟩ := h1 m hu
      rw [C.none (Nat.le_refl _)] at hc; cases hc
    · obtain ⟨n, hn, hm⟩ := h3 hN
      rw [ht] at hn; cases hn; omega

end SvelteSyntax.Pkg17Styling01
