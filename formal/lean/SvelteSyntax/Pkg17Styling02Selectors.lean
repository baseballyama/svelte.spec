/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the rest of a selector list, of a complex
  selector and of a compound selector (sec-style-sheet-syntax-selectors), read one simple selector at a
  time. The equations of this file follow from the productions of the generated grammar (`r154` to
  `r175` of `Pkg17Styling01Rules.lean`), for the selector list of a rule and for that of arguments.
-/
import SvelteSyntax.Pkg17Styling02

namespace SvelteSyntax.Pkg17Styling02

open SvelteSyntax SvelteCore Generated Pkg00Front01 Pkg17Styling01

/-- Match of a nonterminal, as the reader takes it (sec-match). -/
noncomputable abbrev rn (S : Array Nat) (n i : Nat) : Option Nat := run S (.ref n) i

/-- The reader gives the same step for two functions that agree on the nonterminals of a style sheet
    (sec-style-sheet-syntax-errors). -/
theorem next_congr {S : Array Nat} {R R' : Nat → Nat → Option Nat}
    (h : ∀ n, cssNT n = true → ∀ i, R n i = R' n i) (P : Place) (p : Nat) : next S R P p = next S R' P p := by
  have h1 := h 130 (by decide)
  have h3 := h 134 (by decide)
  have h4 := h 138 (by decide)
  have h6 := h 142 (by decide)
  have h7 := h 143 (by decide)
  have h8 := h 154 (by decide)
  have h10 := h 157 (by decide)
  have h11 := h 159 (by decide)
  have h12 := h 170 (by decide)
  have h13 := h 171 (by decide)
  have h15 := h 176 (by decide)
  have h16 := h 178 (by decide)
  have hs : ∀ n, cssNT n = true → skip R n = skip R' n := fun n hn => by
    funext i; simp only [skip, h n hn]
  have ho : openComment S R = openComment S R' := by funext i; simp only [openComment, h3]
  have hv : afterValue S R = afterValue S R' := by funext i; simp only [afterValue, h6]
  have hp : pseudoName S R = pseudoName S R' := by funext i; simp only [pseudoName, h16]
  have ha : ∀ a, simpleAt R a = simpleAt R' a := by
    intro a; funext i; cases a <;> simp [simpleAt, h11, h15]
  have hl : ∀ a, leadAt R a = leadAt R' a := by
    intro a; funext i; cases a <;> simp [leadAt, hs 0 (by decide), h10, h15]
  have hc : ∀ a, skip R (comb a) = skip R' (comb a) := fun a => hs _ (by cases a <;> decide)
  have k0 := hs 0 (by decide)
  have k1 := hs 133 (by decide)
  have k2 := hs 140 (by decide)
  cases P <;> unfold next <;>
    simp only [k0, k1, k2, ho, hv, hp, ha, hl, hc, h1, h4, h6, h7, h8, h12, h13, h16]

/-- **`cssStop` reads the style sheet with Match** (sec-match, sec-style-sheet-syntax-errors). -/
theorem follow_run (S : Array Nat) (n : Nat) (P : Place) (p : Nat) :
    follow S (runB S) n P p = follow S (rn S) n P p := by
  induction n generalizing P p with
  | zero => simp only [follow]
  | succ n ih =>
    have h := next_congr (S := S) (R := runB S) (R' := rn S) (fun n hn i => runB_eq S hn i) P p
    unfold follow
    rw [h]
    cases next S (rn S) P p with
    | ok => rfl
    | stop => rfl
    | go P' p' => exact ih P' p'

section
variable {S : Array Nat}

/-- White space always matches (sec-white-space-syntax). -/
theorem ws_skip (i : Nat) : run S (.ref 0) i = some (skip (rn S) 0 i) := by
  obtain ⟨j, hj, _⟩ := ws_some (S := S) i
  simp [skip, hj]

/-- The separator of a block always matches (sec-style-sheet-syntax-top). -/
theorem sep_some (i : Nat) : ∃ j, run S (.ref 133) i = some j := by
  rw [r133, ws_skip]
  exact star_some (by decide +kernel) _

theorem sep_skip (i : Nat) : run S (.ref 133) i = some (skip (rn S) 133 i) := by
  obtain ⟨j, hj⟩ := sep_some (S := S) i
  simp [skip, hj]

/-- A property always matches (sec-style-sheet-syntax-rules). -/
theorem prop_skip140 (i : Nat) : run S (.ref 140) i = some (skip (rn S) 140 i) := by
  obtain ⟨j, hj⟩ : ∃ j, run S (.ref 140) i = some j := by rw [r140]; exact star_some (by decide +kernel) i
  simp [skip, hj]

/-- A simple selector, in arguments also an An+B expression (sec-style-sheet-syntax-selectors). -/
def simpleE (a : Bool) : Expr := if a then op175 else .ref 159
/-- `CssCompoundSelector`, `CssPseudoCompoundSelector` (sec-style-sheet-syntax-selectors). -/
def compE (a : Bool) : Expr := .ref (if a then 175 else 158)
/-- `CssComplexSelector`, `CssPseudoComplexSelector` (sec-style-sheet-syntax-selectors). -/
def cplxE (a : Bool) : Expr := .ref (if a then 173 else 155)
/-- A combinator and a compound selector (sec-style-sheet-syntax-selectors). -/
def stepE (a : Bool) : Expr := if a then op173a else op155a
/-- `,` and a complex selector (sec-style-sheet-syntax-selectors). -/
def listE (a : Bool) : Expr := if a then op172 else op154
/-- A combinator with which a complex selector begins (sec-style-sheet-syntax-selectors). -/
def leadE (a : Bool) : Expr := if a then op173 else op155

theorem simple_eq (a : Bool) (i : Nat) : run S (simpleE a) i = simpleAt (rn S) a i := by
  cases a
  · simp [simpleE, simpleAt]
  · simp only [simpleE, simpleAt, ite_true]; exact op175_eq i

theorem comp_eq (a : Bool) (i : Nat) :
    run S (compE a) i = (simpleAt (rn S) a i).bind (run S (.star (simpleE a))) := by
  rw [← simple_eq]
  cases a
  · simp only [compE, simpleE, Bool.false_eq_true, ite_false]; exact r158 i
  · simp only [compE, simpleE, ite_true]; exact r175 i

theorem step_eq (a : Bool) (i : Nat) :
    run S (stepE a) i = (rn S (comb a) i).bind (run S (compE a)) := by
  cases a
  · exact op155a_eq i
  · exact op173a_eq i

theorem list_eq (a : Bool) (i : Nat) :
    run S (listE a) i = (run S (.ref 133) i).bind fun i => (ch S 44 i).bind fun i =>
      (run S (.ref 133) i).bind (run S (cplxE a)) := by
  cases a
  · exact op154_eq i
  · exact op172_eq i

theorem lead_eq (a : Bool) (i : Nat) : run S (leadE a) i = leadAt (rn S) a i := by
  cases a
  · simp only [leadE, leadAt, Bool.false_eq_true, ite_false, Option.isSome_none, rn]
    rw [op155_eq]
    cases run S (.ref 157) i <;> simp [ws_skip]
  · simp only [leadE, leadAt, ite_true, rn]
    rw [op173_eq]
    cases h1 : run S (.ref 176) i <;> cases h2 : run S (.ref 157) i <;> simp [ws_skip, h2]

theorem okStar (a : Bool) : okE (.star (simpleE a)) = true ∧ okE (.star (stepE a)) = true ∧
    okE (.star (listE a)) = true ∧ okE (.star (leadE a)) = true := by
  cases a <;> decide +kernel

theorem cplx_eq (a : Bool) (i : Nat) : run S (cplxE a) i =
    (run S (.star (leadE a)) i).bind fun i => (run S (compE a) i).bind (run S (.star (stepE a))) := by
  cases a
  · exact r155 i
  · exact r173 i

/-- The rest of a selector list after a complex selector that ends at `j`, with the code point that
    ends the list (`CssSelectorList`, `CssPseudoArguments`, sec-style-sheet-syntax-selectors). -/
noncomputable def listRest (S : Array Nat) (a : Bool) (j : Nat) : Option Nat :=
  (run S (.star (listE a)) j).bind fun i => (run S (.ref 133) i).bind fun i => ch S (term a) i
/-- The same after a compound selector that ends at `j` (sec-style-sheet-syntax-selectors). -/
noncomputable def cplxRest (S : Array Nat) (a : Bool) (j : Nat) : Option Nat :=
  (run S (.star (stepE a)) j).bind (listRest S a)
/-- The same after a simple selector that ends at `j` (sec-style-sheet-syntax-selectors). -/
noncomputable def compRest (S : Array Nat) (a : Bool) (j : Nat) : Option Nat :=
  (run S (.star (simpleE a)) j).bind (cplxRest S a)
/-- A selector list from a complex selector at `j` on (sec-style-sheet-syntax-selectors). -/
noncomputable def listFrom (S : Array Nat) (a : Bool) (j : Nat) : Option Nat :=
  (run S (cplxE a) j).bind (listRest S a)

theorem compRest_some {a : Bool} {p r : Nat} (h : simpleAt (rn S) a p = some r) :
    compRest S a p = compRest S a r := by
  unfold compRest
  rw [run_star (okStar a).1, simple_eq, h]

theorem compRest_none {a : Bool} {p : Nat} (h : simpleAt (rn S) a p = none) :
    compRest S a p = cplxRest S a p := by
  unfold compRest
  rw [run_star (okStar a).1, simple_eq, h]; rfl

theorem cplxRest_some {a : Bool} {p q r : Nat} (h : rn S (comb a) p = some q)
    (h' : simpleAt (rn S) a q = some r) : cplxRest S a p = compRest S a r := by
  obtain ⟨t, ht⟩ := star_some (S := S) (okStar a).1 r
  have hs : run S (stepE a) p = some t := by rw [step_eq, h]; simp [comp_eq, h', ht]
  unfold cplxRest compRest
  rw [run_star (okStar a).2.1, hs, ht]; rfl

theorem cplxRest_none {a : Bool} {p : Nat}
    (h : ∀ q, rn S (comb a) p = some q → simpleAt (rn S) a q = none) : cplxRest S a p = listRest S a p := by
  have hs : run S (stepE a) p = none := by
    rw [step_eq]
    cases hc : rn S (comb a) p with
    | none => rfl
    | some q => simp [comp_eq, h q hc]
  unfold cplxRest
  rw [run_star (okStar a).2.1, hs]; rfl

/-- The separator ends where it can match nothing more (sec-style-sheet-syntax-top). -/
theorem sep_idem {i j : Nat} (h : run S (.ref 133) i = some j) : run S (.ref 133) j = some j :=
  sep_stop ((sep_ends false 133 rfl i j).mp h).2

theorem term_ne (a : Bool) : term a ≠ 44 := by cases a <;> decide

theorem listRest_comma {a : Bool} {p m : Nat} (h : run S (.ref 133) p = some m) (hc : S[m]? = some 44) :
    listRest S a p = listFrom S a (skip (rn S) 133 (m + 1)) := by
  unfold listFrom
  cases hx : run S (cplxE a) (skip (rn S) 133 (m + 1)) with
  | some j =>
    have hs : run S (listE a) p = some j := by
      rw [list_eq, h]; simp [ch_eq hc, sep_skip, hx]
    unfold listRest
    rw [run_star (okStar a).2.2.1, hs]; rfl
  | none =>
    have hs : run S (listE a) p = none := by
      rw [list_eq, h]; simp [ch_eq hc, sep_skip, hx]
    unfold listRest
    rw [run_star (okStar a).2.2.1, hs]
    simp [h, ch_ne hc (term_ne a).symm]

theorem listRest_other {a : Bool} {p m : Nat} (h : run S (.ref 133) p = some m) (hc : S[m]? ≠ some 44) :
    listRest S a p = ch S (term a) m := by
  have hs : run S (listE a) p = none := by
    rw [list_eq, h]; simp [ch_none.mpr hc]
  unfold listRest
  rw [run_star (okStar a).2.2.1, hs]; simp [h]

theorem listFrom_lead {a : Bool} {p s : Nat} (h : leadAt (rn S) a p = some s) :
    listFrom S a p = listFrom S a s := by
  unfold listFrom
  rw [cplx_eq, cplx_eq, run_star (okStar a).2.2.2, lead_eq, h]

theorem listFrom_simple {a : Bool} {p : Nat} (h : leadAt (rn S) a p = none) :
    listFrom S a p = (simpleAt (rn S) a p).bind (compRest S a) := by
  unfold listFrom compRest cplxRest
  rw [cplx_eq, run_star (okStar a).2.2.2, lead_eq, h]
  simp only [Option.bind_some, comp_eq]
  cases simpleAt (rn S) a p with
  | none => rfl
  | some r =>
    obtain ⟨t, ht⟩ := star_some (S := S) (okStar a).1 r
    simp [ht]

/-- The selector list of a rule (`CssSelectorList`, sec-style-sheet-syntax-selectors). -/
theorem list_none (p : Nat) : run S (.ref 154) p = none ↔ listFrom S false p = none := by
  have h : run S (.ref 154) p = (run S (cplxE false) p).bind fun i => (run S (.star (listE false)) i).bind
      fun i => (run S (.ref 133) i).bind fun i => (ch S 123 i).map fun _ => i := r154 p
  rw [h]
  unfold listFrom listRest
  simp only [term, Bool.false_eq_true, ite_false]
  cases run S (cplxE false) p with
  | none => simp
  | some i =>
    simp only [Option.bind_some]
    cases run S (.star (listE false)) i with
    | none => simp
    | some i =>
      simp only [Option.bind_some]
      cases run S (.ref 133) i <;> simp

/-- The arguments of a pseudo-class (`CssPseudoArguments`, sec-style-sheet-syntax-selectors). -/
theorem args_eq {p : Nat} (h : S[p]? = some 40) :
    run S (.ref 172) p = listFrom S true (skip (rn S) 133 (p + 1)) := by
  rw [r172, ch_eq h]
  unfold listFrom listRest
  simp only [Option.bind_some, sep_skip]
  rfl

end

end SvelteSyntax.Pkg17Styling02
