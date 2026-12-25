/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: facts about the text at a position
  for the calculus of `Pkg09ControlFlow01Run.lean`: literals (sec-match step 1), white space
  (sec-white-space-syntax), the names of elements (sec-elements-syntax) and the marker of a tag
  (sec-blocks-syntax).
-/
import SvelteSyntax.Pkg09ControlFlow01Run
import SvelteSyntax.Pkg09ControlFlow01Classify
import SvelteSyntax.Pkg00Front01
import SvelteSyntax.Pkg09ControlFlow01Rules

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {P T : FailProp} {stk : Stk} {i j : Nat} {Γ Γ₁ : Env}
  {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-! ## Literals -/

/-- A literal of several code points matches when its first one and the rest do (sec-match). -/
theorem litAt_cons {c : Nat} {cs : List Nat} :
    litAt S false (c :: cs) i = true ↔ S[i]? = some c ∧ litAt S false cs (i + 1) = true := by
  simp only [litAt]
  cases S[i]? with
  | none => simp
  | some d => simp

/-- A literal that matches begins with its first code point, so `!--` does not match where another
    one stands (sec-elements-syntax). -/
theorem no_bang {d : Nat} (h : S[i]? = some d) (hd : d ≠ 33) : litAt S false [33, 45, 45] i = false := by
  cases hl : litAt S false [33, 45, 45] i with
  | false => rfl
  | true => rw [(litAt_cons.mp hl).1] at h; exact absurd (Option.some.inj h).symm hd

/-- After a `<` that does not begin a comment, `!--` does not match (sec-elements-syntax,
    markup.comment.unterminated). -/
theorem bang_of_lt (hlt : S[i]? = some 60) (hcm : litAt S false [60, 33, 45, 45] i = false) :
    litAt S false [33, 45, 45] (i + 1) = false := by
  cases hl : litAt S false [33, 45, 45] (i + 1) with
  | false => rfl
  | true => rw [litAt_cons.mpr ⟨hlt, hl⟩] at hcm; cases hcm

/-- The code points of a literal that matches (sec-match step 1). -/
theorem litAt_get {cs : List Nat} : ∀ {i : Nat}, litAt S false cs i = true →
    ∀ k (hk : k < cs.length), S[i + k]? = some cs[k] := by
  induction cs with
  | nil => intro i _ k hk; simp at hk
  | cons c cs ih =>
    intro i h k hk
    rw [litAt_cons] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := ih h.2 k (by simpa using hk)
      rw [show i + (k + 1) = i + 1 + k by omega]
      simpa using this

theorem litStep_some {cs : List Nat} (hl : litAt S false cs i = true) :
    litStep S cs false i = some (i + cs.length) := by simp [litStep, hl]

theorem litStep_none {cs : List Nat} (hl : litAt S false cs i = false) :
    litStep S cs false i = none := by simp [litStep, hl]

theorem litStep_iff {cs : List Nat} : litStep S cs false i = some j ↔
    litAt S false cs i = true ∧ j = i + cs.length := by
  unfold litStep
  split
  · rename_i hl; simp [hl, eq_comm]
  · rename_i hl; simp [hl]

theorem litStep_none_iff {cs : List Nat} : litStep S cs false i = none ↔
    litAt S false cs i = false := by
  unfold litStep
  split
  · rename_i hl; simp [hl]
  · rename_i hl; simpa using hl

/-- A literal cannot match when its first code point differs (sec-match step 1). -/
theorem litAt_head {c : Nat} {cs : List Nat} (hc : S[i]? ≠ some c) :
    litAt S false (c :: cs) i = false := by
  cases hl : litAt S false (c :: cs) i with
  | false => rfl
  | true => exact absurd (litAt_cons.mp hl).1 hc

/-- A literal that fails at `i` fails at or before every position `q ≥ i` whose code point does
    not occur in it (sec-match step 1). -/
theorem litK_le' {cs : List Nat} (hl : litAt S false cs i = false) {q : Nat} (hq : i ≤ q)
    (hc : ∀ c ∈ cs, S[q]? ≠ some c) (stk : Stk) : i + litK S stk cs false i ≤ q := by
  unfold litK
  split
  · omega
  · obtain ⟨h1, h2, -⟩ := litFailAt_first (litStep_none hl)
    apply Classical.byContradiction
    intro hn
    have hk : q - i < (List.take (litFailAt S cs false i) cs).length := by
      rw [List.length_take]; omega
    have := litAt_get h2 (q - i) hk
    rw [show i + (q - i) = q by omega] at this
    refine hc _ ?_ this
    exact List.mem_of_mem_take (List.getElem_mem hk)

/-- A literal that fails is recorded before its end (sec-match step 1). -/
theorem litK_lt {cs : List Nat} (hl : litAt S false cs i = false) (stk : Stk) :
    litK S stk cs false i < cs.length := by
  obtain ⟨h1, -, -⟩ := litFailAt_first (litStep_none hl)
  unfold litK
  split
  · omega
  · exact h1

/-- A literal whose first code point differs fails where it begins (sec-match step 1). -/
theorem litK_zero {c : Nat} {cs : List Nat} (hc : S[i]? ≠ some c) (stk : Stk) :
    litK S stk (c :: cs) false i = 0 := by
  unfold litK
  split
  · rfl
  · obtain ⟨-, h2, -⟩ := litFailAt_first (litStep_none (litAt_head (cs := cs) hc))
    cases hk : litFailAt S (c :: cs) false i with
    | zero => rfl
    | succ k => rw [hk, List.take_succ_cons, litAt_cons] at h2; exact absurd h2.1 hc

/-! ## The low failures -/

/-- The declaration oracle gives no code for the failure, if it is one of `@LexicalDeclaration`
    (sec-externallexicaldeclaration steps 1 to 4). -/
def DeclOk (S : Array Nat) (X : Ext) (D : DeclOracle) (ex : Expected) : Prop :=
  ∀ d, ex = .ext .lexicalDeclaration d → Int.declFailCodeInt S X D d = none

/-- `P` holds for every failure before `pm` that has no code of the declaration oracle: such a
    failure is not at the farthest position (sec-grammar-notation-syntax-errors). -/
structure Low (S : Array Nat) (X : Ext) (D : DeclOracle) (pm : Nat) (P : FailProp) : Prop where
  low : ∀ fs p ex, p < pm → DeclOk S X D ex → P fs p ex

variable {D : DeclOracle} {pm : Nat}

theorem declOk_of {ex : Expected} (h : ∀ d, ex ≠ .ext .lexicalDeclaration d) : DeclOk S X D ex :=
  fun d hd => absurd hd (h d)

theorem Low.lit (hL : Low S X D pm P) {fs : Stk} {p : Nat} {cs : List Nat} {k : Nat} (h : p < pm) :
    P fs p (.lit cs k) := hL.low _ _ _ h (declOk_of fun _ h => by cases h)
theorem Low.cls (hL : Low S X D pm P) {fs : Stk} {p : Nat} (h : p < pm) : P fs p .cls :=
  hL.low _ _ _ h (declOk_of fun _ h => by cases h)
theorem Low.not (hL : Low S X D pm P) {fs : Stk} {p : Nat} (h : p < pm) : P fs p .notMatched :=
  hL.low _ _ _ h (declOk_of fun _ h => by cases h)

/-- Step 1 of Match for a literal of one or more code points that match. -/
theorem jlit {cs : List Nat} (hl : litAt S false cs i = true) :
    J S X P T stk (.lit cs false) i Γ (some (i + cs.length, Γ)) false := .lit (litStep_some hl)

/-- A literal of one code point that matches (sec-match step 1). -/
theorem jlit1 {c : Nat} (hc : S[i]? = some c) :
    J S X P T stk (.lit [c] false) i Γ (some (i + 1, Γ)) false :=
  jlit (cs := [c]) (by rw [litAt_cons]; exact ⟨hc, rfl⟩)

/-- A literal whose first code point differs fails where it begins, before `pm`. -/
theorem jlitHead (hL : Low S X D pm P) {c : Nat} {cs : List Nat} (hc : S[i]? ≠ some c) (hi : i < pm) :
    J S X P T stk (.lit (c :: cs) false) i Γ none false := by
  refine .litNo (litStep_none (litAt_head hc)) (hL.lit ?_) (by simp)
  rw [litK_zero hc]; exact hi

/-- A literal that fails, before `pm`, because a code point at `q` does not occur in it. -/
theorem jlitLow (hL : Low S X D pm P) {cs : List Nat} (hl : litAt S false cs i = false) {q : Nat}
    (hq : i ≤ q) (hc : ∀ c ∈ cs, S[q]? ≠ some c) (hp : q < pm) :
    J S X P T stk (.lit cs false) i Γ none false :=
  .litNo (litStep_none hl) (hL.lit (Nat.lt_of_le_of_lt (litK_le' hl hq hc stk) hp)) (by simp)

/-! ## White space -/

theorem ws_rule : rule0 = .star (.cls false wsRanges) := rfl
theorem req_rule : rule1 = .plus (.cls false wsRanges) := rfl

/-- `S[i]` is white space or not, as the class of `_` sees it (sec-white-space). -/
theorem clsStep_ws (h : WsAt S i) : clsStep S false wsRanges i = some (i + 1) := by
  obtain ⟨c, hc, hw⟩ := h
  simp [clsStep, hc, (inRanges_iff c).mpr hw]

theorem clsStep_nws (h : ¬ WsAt S i) : clsStep S false wsRanges i = none := by
  unfold clsStep
  split
  · rename_i c hc
    have hw : ¬ inRanges c wsRanges = true := fun hr => h ⟨c, hc, (inRanges_iff c).mp hr⟩
    simp [hw]
  · rfl

/-- The repetition of the white space class over a run (sec-match step 10). -/
theorem jstarWs {stk : Stk} (hP : P stk j .cls) (hT : h = true → T stk j .cls) (n : Nat) :
    ∀ {i : Nat}, j - i = n → WsRun S i j →
      J S X P T stk (.star (.cls false wsRanges)) i Γ (some (j, Γ)) h := by
  induction n with
  | zero =>
    intro i hn hw
    have : i = j := by have := hw.1; omega
    subst this
    exact .starEnd (.clsNo (clsStep_nws hw.2.2) hP hT)
  | succ n ih =>
    intro i hn hw
    have hi : i < j := by omega
    exact (J.starNext (.cls (clsStep_ws (hw.2.1 i (Nat.le_refl _) hi)))
      (ih (by omega) ⟨hi, fun k h1 h2 => hw.2.1 k (by omega) h2, hw.2.2⟩)).flag (by simp)

/-- `_` over a run of white space (sec-white-space-syntax): the run ends in one failure. -/
theorem jws (hw : WsRun S i j) (hP : P ((0, i) :: stk) j .cls)
    (hT : h = true → T ((0, i) :: stk) j .cls) :
    J S X P T stk (.ref 0) i Γ (some (j, Γ)) h :=
  .refS r0 (jstarWs hP hT _ rfl hw)

/-- `__` over a run of white space (sec-white-space-syntax). -/
theorem jreq (hw : WsRun S i j) (hlt : i < j) (hP : P ((1, i) :: stk) j .cls)
    (hT : h = true → T ((1, i) :: stk) j .cls) :
    J S X P T stk (.ref 1) i Γ (some (j, Γ)) h :=
  .refS r1 (.plus ((J.seq (.cls (clsStep_ws (hw.2.1 i (Nat.le_refl _) hlt)))
    (jstarWs hP hT _ rfl ⟨hlt, fun k h1 h2 => hw.2.1 k (by omega) h2, hw.2.2⟩)).flag (by simp)))

/-- `__` where no white space is (sec-white-space-syntax). -/
theorem jreqNo (hw : ¬ WsAt S i) (hP : P ((1, i) :: stk) i .cls)
    (hT : h = true → T ((1, i) :: stk) i .cls) :
    J S X P T stk (.ref 1) i Γ none h :=
  .refN r1 (.plus (.seqNo (.clsNo (clsStep_nws hw) hP hT)))

/-- A code point that is not white space (sec-white-space). -/
theorem not_ws {c : Nat} (hc : S[i]? = some c) (hn : isWs c = false) : ¬ WsAt S i := by
  rintro ⟨d, hd, hw⟩
  rw [hc] at hd; cases hd
  have h1 := (inRanges_iff c).mpr hw
  have h2 : inRanges c wsRanges = false := by
    simp only [isWs, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne,
      decide_eq_true_eq, decide_eq_false_iff_not] at hn
    simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
      Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [h1] at h2; cases h2

theorem isWs_iff {c : Nat} : isWs c = true ↔ WhiteSpace c := by
  constructor
  · intro h
    apply (inRanges_iff c).mp
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  · intro h
    have h := (inRanges_iff c).mpr h
    simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

theorem cpAt_some {c : Nat} (hc : S[i]? = some c) : cpAt S i = c := by simp [cpAt, hc]

theorem cpAt_iff {c : Nat} (hc : c < 0x110000) : cpAt S i = c ↔ S[i]? = some c := by
  unfold cpAt
  cases S[i]? with
  | none => simp; omega
  | some d => simp

theorem isWs_cpAt : isWs (cpAt S i) = true ↔ WsAt S i := by
  unfold cpAt WsAt
  cases h : S[i]? with
  | none => simp [isWs]
  | some d => simp [isWs_iff]

theorem ws_lt (hw : WsAt S i) : i < S.size := by
  obtain ⟨c, hc, -⟩ := hw
  exact (Array.getElem?_eq_some_iff.mp hc).1

/-- `skipWsFrom` finds the end of the run of white space (sec-white-space). -/
theorem skipWs_run : ∀ (n i j : Nat), WsRun S i j → j - i ≤ n → skipWsFrom S n i = j := by
  intro n
  induction n with
  | zero => intro i j hw hn; have := hw.1; simp only [skipWsFrom]; omega
  | succ n ih =>
    intro i j hw hn
    simp only [skipWsFrom]
    split
    · rename_i hi
      have hi := isWs_cpAt.mp hi
      have hlt := hw.lt_iff.mpr hi
      exact ih _ _ ⟨hlt, fun k h1 h2 => hw.2.1 k (by omega) h2, hw.2.2⟩ (by omega)
    · rename_i hi
      rcases Nat.lt_or_eq_of_le hw.1 with hlt | rfl
      · exact absurd (isWs_cpAt.mpr (hw.lt_iff.mp hlt)) hi
      · rfl

theorem run_le (hw : WsRun S i j) : j ≤ S.size ∨ i = j := by
  rcases Nat.lt_or_eq_of_le hw.1 with hlt | rfl
  · left
    have := ws_lt (hw.2.1 (j - 1) (by omega) (by omega))
    omega
  · exact .inr rfl

theorem skipWs_eq (hw : WsRun S i j) : skipWsFrom S S.size i = j := by
  apply skipWs_run _ _ _ hw
  rcases run_le hw with h | h <;> omega

theorem markerOf_eq {t u : Nat} (hw : WsRun S (t + 1) u) : markerOf S t = u := skipWs_eq hw

/-- There is a longest run of white space from every position (sec-white-space). -/
theorem exists_run (i : Nat) : ∃ j, WsRun S i j := by
  obtain ⟨j, hj, -⟩ := star_run (S := S) (X := fun _ _ => none) i []
  exact ⟨j, hj⟩

/-- `hasAt` for a word of ASCII letters and markers, as a literal (sec-match step 1). -/
theorem hasAt_litAt (w : String) (hw : (w.toList.map Char.toNat).all (· < 0x110000)) :
    hasAt S i w = litAt S false (w.toList.map Char.toNat) i := by
  have key : ∀ (cs : List Nat) (i m : Nat), cs.all (· < 0x110000) →
      ((cs.zipIdx m).all fun (c, k) => cpAt S (i + k) == c) = litAt S false cs (i + m) := by
    intro cs
    induction cs with
    | nil => intro i m _; rfl
    | cons c cs ih =>
      intro i m h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.zipIdx_cons, List.all_cons, ih i (m + 1) h.2, litAt]
      have := cpAt_iff (S := S) (i := i + m) h.1
      cases hs : S[i + m]? with
      | none =>
        rw [hs] at this
        have : (cpAt S (i + m) == c) = false := by simpa using fun h => absurd (this.mp h) (by simp)
        simp [this]
      | some d =>
        have h2 : cpAt S (i + m) = d := cpAt_some hs
        simp [h2, Nat.add_assoc]
  exact key _ i 0 hw

end SvelteSyntax.Pkg09ControlFlow01
