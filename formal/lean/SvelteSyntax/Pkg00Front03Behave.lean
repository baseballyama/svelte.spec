/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: how the parsing expressions of the grammar
  behave at white space (sec-white-space). `behave` classifies an expression by what Match does
  where a white space code point stands, whichever code point it is and however many follow; the
  table `behaveTable` gives the class of each nonterminal and is checked against its production
  by the kernel. `local_ws` proves the classification. It is the only property of the grammar on
  which notation.ws.in-tags rests: no production tells one white space code point from another,
  except inside style sheets, in a line comment and after a CSS escape
  (`SvelteSyntax/Pkg00Front03Swap.lean`).
-/
import SvelteSyntax.Pkg00Front03

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- What Match(e, i, Γ) does where `S[i]` is a white space code point (sec-match, sec-white-space):

* `fail`: it fails;
* `one`: it matches exactly this code point;
* `suc`: it matches the longest run of white space;
* `eps`: it matches the empty sequence;
* `rel`: its result does not depend on which white space code points stand there, as `sim` states;
* `bad`: none of these is known. -/
inductive Behave where
  | fail | one | suc | eps | rel | bad
deriving DecidableEq, Repr, Inhabited

open Behave

/-- The white space code points (sec-white-space-syntax); with `css`, only those before U+00A0,
    because the code points from U+00A0 on are identifier code points in style sheets
    (sec-style-sheet-syntax-identifiers). -/
def wsList (css : Bool) : List Nat :=
  if css then [9, 10, 11, 12, 13, 32] else
  [9, 10, 11, 12, 13, 32, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201,
   8202, 8232, 8233, 8239, 8287, 12288, 65279]

/-- `c` is a white space code point (sec-white-space) and, with `css`, one before U+00A0. -/
def WsIn (css : Bool) (c : Nat) : Prop := WhiteSpace c ∧ (css = true → c < 0xA0)

/-- `wsList` lists the code points of `WsIn` (sec-white-space). -/
theorem mem_wsList {css : Bool} {c : Nat} (h : WsIn css c) : c ∈ wsList css := by
  obtain ⟨h, h2⟩ := h
  cases css with
  | true =>
    have := h2 rfl
    cases h <;> first | (exfalso; omega) | decide
  | false =>
    cases h with
    | enQuadToHairSpace h1 h2 =>
      simp only [wsList, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false]
      omega
    | _ => decide

/-- `WsIn` without the restriction (sec-white-space). -/
theorem WsIn.mono {css css' : Bool} {c : Nat} (h : WsIn css c) (hc : css' = true → css = true) :
    WsIn css' c := ⟨h.1, fun h' => h.2 (hc h')⟩

/-- The class of a character class (sec-match step 2): it rejects every white space code point,
    accepts every one, or tells them apart. -/
def clsBehave (css neg : Bool) (rs : List (Nat × Nat)) : Behave :=
  if (wsList css).all fun c => (inRanges c rs != neg) == false then fail
  else if (wsList css).all fun c => (inRanges c rs != neg) == true then one else bad

/-- The nonterminals of style sheets (sec-style-sheet-syntax): `Css` to `CssIdentifierEscape`. -/
def isCss (n : Nat) : Bool := 130 ≤ n && n ≤ 179

/-- The class of each nonterminal, in the order of the grammar (sec-grammar-notation-productions):
    `behave_table` checks it against the productions. -/
def behaveTable : Array Behave := #[
  .suc, .suc, .rel, .rel, .rel, .fail, .rel, .fail, .fail, .fail, .fail, .fail, .fail, .fail,
  .fail, .rel, .rel, .rel, .fail, .fail, .fail, .fail, .fail, .suc, .fail, .fail, .fail, .fail,
  .rel, .rel, .rel, .fail, .rel, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail,
  .fail, .fail, .fail, .rel, .rel, .rel, .rel, .rel, .rel, .rel, .rel, .rel, .rel, .rel, .fail,
  .fail, .fail, .fail, .fail, .fail, .fail, .one, .fail, .fail, .fail, .fail, .fail, .fail,
  .fail, .fail, .fail, .rel, .rel, .fail, .fail, .fail, .fail, .fail, .fail, .rel, .fail, .fail,
  .rel, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail,
  .fail, .eps, .fail, .fail, .rel, .fail, .eps, .fail, .fail, .rel, .fail, .eps, .rel, .fail,
  .fail, .eps, .rel, .fail, .eps, .rel, .fail, .fail, .fail, .fail, .fail, .fail, .fail, .fail,
  .fail, .fail, .fail, .fail, .fail, .rel, .rel, .fail, .rel, .fail, .fail, .fail, .fail, .rel,
  .rel, .eps, .fail, .rel, .one, .fail, .fail, .fail, .fail, .fail, .rel, .rel, .rel, .rel,
  .rel, .fail, .fail, .rel, .fail, .fail, .fail, .fail, .fail, .fail, .eps, .fail, .fail, .fail,
  .fail, .fail, .fail, .fail, .eps, .fail, .fail, .rel, .fail, .fail, .rel, .fail, .fail, .fail,
  .fail]

mutual
/-- Whether every match of `e` ends where no white space code point stands (sec-white-space): it
    ends with `_` or `__`, or with parts that keep such a place (`keepsRun`). -/
def endsRun : Expr → Bool
  | .ref n => n == NT.OptionalWhiteSpace || n == NT.RequiredWhiteSpace || n == NT.CssSeparator
  | .seq a b => endsRun b || (endsRun a && keepsRun b)
  | _ => false
/-- Whether a match of `e` that begins where no varied white space stands ends at such a place
    (sec-white-space): it consumes nothing, or ends with `_` or `__`. -/
def keepsRun : Expr → Bool
  | .not _ | .and _ => true
  | .star e => endsRun e
  | .seq a b => endsRun b || (keepsRun a && keepsRun b)
  | .ref n => n == NT.OptionalWhiteSpace || n == NT.RequiredWhiteSpace || n == NT.CssSeparator
  | _ => false
end

/-- The class of an expression from the classes of its parts (sec-match). -/
def behave (css : Bool) : Expr → Behave
  | .lit [] _ => eps
  | .lit (x :: _) _ => if x ∈ wsList false ∨ lowerAscii x ∈ wsList false then bad else fail
  | .cls neg rs => clsBehave css neg rs
  | .any => one
  | .ref n => if isCss n && !css then bad else behaveTable[n]?.getD bad
  | .ext _ => rel
  | .backref _ => rel
  | .capture _ e => if behave css e = fail then fail else bad
  | .seq a b =>
    match behave css a with
    | fail => fail
    | eps => behave css b
    | one => if b = .star a then rel else bad
    | suc => rel
    | rel => if endsRun a || (behave css b != one && behave css b != bad) then rel else bad
    | bad => bad
  | .choice a b =>
    match behave css a with
    | fail => behave css b
    | rel => if behave css b != one && behave css b != bad then rel else bad
    | x => x
  | .opt e => if behave css e = fail then eps else behave css e
  | .star e =>
    match behave css e with
    | fail => eps
    | eps | bad => bad
    | _ => rel
  | .plus e =>
    match behave css e with
    | fail => fail
    | eps | bad => bad
    | _ => rel
  | .and e =>
    match behave css e with
    | fail => fail
    | rel => rel
    | bad => bad
    | _ => eps
  | .not e =>
    match behave css e with
    | fail => eps
    | rel => rel
    | bad => bad
    | _ => fail

/-- **The table is right for the grammar of the specification**: the class of each production,
    from the classes of the nonterminals that it uses, is the class of its nonterminal
    (sec-grammar-notation-productions); evaluated by the kernel. -/
theorem behave_table : ((List.range grammar.rules.size).all fun n =>
    n < 2 || (behave (isCss n) (grammar.rules[n]?.getD .any) == behaveTable[n]?.getD bad)) = true := by
  decide +kernel

/-- `behave_table` for one production (sec-grammar-notation-productions). -/
theorem behave_rule {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hn : ¬ n < 2) :
    behave (isCss n) b = behaveTable[n]?.getD bad := by
  have h := behave_table
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have := (h n (lt_of_getElem? hb)).resolve_left hn
  simpa [hb] using this

/-- What `Behave` claims (sec-match): `r` is the result of `e` at `i` in `S`, where a white space
    code point stands, and `e` has the corresponding result at every other place `i'` of every other
    text `S'` where one stands, whatever follows it. -/
def Claim (S' : Array Nat) (X' : Ext) (S : Array Nat) (e : Expr) (i : Nat) (Γ : Env)
    (r : Option (Nat × Env)) (i' : Nat) (Γ' : Env) : Behave → Prop
  | fail => r = none ∧ Match grammar S' X' e i' Γ' none
  | eps => r = some (i, Γ) ∧ Match grammar S' X' e i' Γ' (some (i', Γ'))
  | one => r = some (i + 1, Γ) ∧ Match grammar S' X' e i' Γ' (some (i' + 1, Γ'))
  | suc => (∃ j, r = some (j, Γ) ∧ WsRun S i j) ∧
      ∃ j', Match grammar S' X' e i' Γ' (some (j', Γ'))
  | rel | bad => True

/-- **The classification is right** (sec-match, notation.ws.in-tags): at white space, every
    expression of the grammar does what its class says, for every white space code point and
    whatever follows it. -/
theorem local_ws {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env)} (h : Match grammar S X e i Γ r) :
    ∀ {css : Bool} {c : Nat}, S[i]? = some c → WsIn css c →
    ∀ {S' : Array Nat} {X' : Ext} {i' : Nat} {Γ' : Env} {c' : Nat}, S'[i']? = some c' →
      WsIn css c' → Claim S' X' S e i Γ r i' Γ' (behave css e) := by
  induction h with
  | @lit cps ci i Γ =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    cases cps with
    | nil =>
      refine ⟨by simp [litStep, litAt], ?_⟩
      simpa [litStep, litAt] using
        Match.lit (g := grammar) (S := S') (X := X') (cps := []) (ci := ci) (i := i') (Γ := Γ')
    | cons x cs =>
      simp only [behave]
      split
      · trivial
      · rename_i hx
        simp only [not_or] at hx
        have key : ∀ {T : Array Nat} {k d : Nat}, T[k]? = some d → WsIn css d →
            litStep T (x :: cs) ci k = none := by
          intro T k d hd hwd
          have hm := mem_wsList (hwd.mono (css' := false) (by simp))
          have hl : lowerAscii d = d := by
            have : ∀ y ∈ wsList false, lowerAscii y = y := by decide
            exact this d hm
          have h1 : d ≠ x := fun he => hx.1 (he ▸ hm)
          have h2 : d ≠ lowerAscii x := fun he => hx.2 (he ▸ hm)
          cases ci <;> simp [litStep, litAt, hd, hl, h1, h2]
        refine ⟨by rw [key hc hw]; rfl, ?_⟩
        have := Match.lit (g := grammar) (S := S') (X := X') (cps := x :: cs) (ci := ci) (i := i')
          (Γ := Γ')
        rwa [key hc' hw'] at this
  | @cls neg rs i Γ =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have hm := Match.cls (g := grammar) (S := S') (X := X') (neg := neg) (rs := rs) (i := i')
      (Γ := Γ')
    simp only [behave, clsBehave]
    split
    · rename_i hall
      simp only [List.all_eq_true, beq_iff_eq] at hall
      have h1 := hall c (mem_wsList hw)
      have h2 := hall c' (mem_wsList hw')
      refine ⟨by simp [clsStep, hc, h1], ?_⟩
      simpa [clsStep, hc', h2] using hm
    · split
      · rename_i hall
        simp only [List.all_eq_true, beq_iff_eq] at hall
        have h1 := hall c (mem_wsList hw)
        have h2 := hall c' (mem_wsList hw')
        refine ⟨by simp [clsStep, hc, h1], ?_⟩
        simpa [clsStep, hc', h2] using hm
      · trivial
  | @any i Γ =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have hm := Match.any (g := grammar) (S := S') (X := X') (i := i') (Γ := Γ')
    exact ⟨by simp [anyStep, lt_of_getElem? hc], by simpa [anyStep, lt_of_getElem? hc'] using hm⟩
  | ext => intros; trivial
  | backref => intros; trivial
  | @ref n b i Γ r hb hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    by_cases h0 : n < 2
    · have hr : Match grammar S X (.ref n) i Γ (r.map fun p => (p.1, Γ)) := .ref hb hm
      have hsuc : behave css (.ref n) = suc := by
        have : ∀ css, behave css (.ref 0) = suc ∧ behave css (.ref 1) = suc := by decide +kernel
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · exact (this css).1
        · exact (this css).2
      rw [hsuc]
      have hwA : WsAt S i := ⟨c, hc, hw.1⟩
      have hwA' : WsAt S' i' := ⟨c', hc', hw'.1⟩
      obtain ⟨j', hj', -⟩ := star_run (S := S') (X := X') i' Γ'
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · obtain ⟨j, hj, hrun⟩ := (optional_iff _ _ _).mp hr
        exact ⟨⟨j, hj, hrun⟩, j', (optional_iff _ _ _).mpr ⟨j', rfl, hj'⟩⟩
      · rcases (required_iff _ _ _).mp hr with ⟨j, hj, _, hrun⟩ | ⟨_, hn⟩
        · exact ⟨⟨j, hj, hrun⟩, j',
            (required_iff _ _ _).mpr (.inl ⟨j', rfl, hj'.lt_iff.mpr hwA', hj'⟩)⟩
        · exact absurd hwA hn
    · simp only [behave]
      split
      · trivial
      · rename_i hcss
        have hcc : isCss n = true → css = true := by
          intro h1; cases css <;> simp_all
        have := ih hc (hw.mono hcc) (S' := S') (X' := X') (Γ' := Γ') hc' (hw'.mono hcc)
        rw [behave_rule hb h0] at this
        generalize behaveTable[n]?.getD bad = B at this
        cases B with
        | fail => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .ref hb h2⟩
        | one => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .ref hb h2⟩
        | eps => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .ref hb h2⟩
        | suc =>
          obtain ⟨⟨j, rfl, hj⟩, j', h2⟩ := this
          exact ⟨⟨j, rfl, hj⟩, j', .ref hb h2⟩
        | rel => trivial
        | bad => trivial
  | @capture x e i Γ r hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    simp only [behave]
    split
    · rename_i hf
      have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
      rw [hf] at this
      obtain ⟨rfl, h2⟩ := this
      exact ⟨rfl, .capture h2⟩
    · trivial
  | @seqFail a b i Γ hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css a = B at this
    cases B with
    | fail => exact ⟨rfl, .seqFail this.2⟩
    | one => cases this.1
    | eps => cases this.1
    | suc => obtain ⟨⟨_, h, _⟩, _⟩ := this; cases h
    | rel => dsimp only; split <;> trivial
    | bad => trivial
  | @seqOk a b i Γ j Γ₁ r hm hm2 ih ih2 =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css a = B at this
    cases B with
    | fail => cases this.1
    | one => dsimp only; split <;> trivial
    | eps =>
      obtain ⟨h1, h2⟩ := this
      cases h1
      have := ih2 hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
      dsimp only
      generalize behave css b = B at this
      cases B with
      | fail => exact ⟨this.1, .seqOk h2 this.2⟩
      | one => exact ⟨this.1, .seqOk h2 this.2⟩
      | eps => exact ⟨this.1, .seqOk h2 this.2⟩
      | suc => obtain ⟨h, j', h'⟩ := this; exact ⟨h, j', .seqOk h2 h'⟩
      | rel => trivial
      | bad => trivial
    | suc => trivial
    | rel => dsimp only; split <;> trivial
    | bad => trivial
  | @choiceOk a b i Γ p hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css a = B at this
    cases B with
    | fail => cases this.1
    | one => exact ⟨this.1, .choiceOk this.2⟩
    | eps => exact ⟨this.1, .choiceOk this.2⟩
    | suc => obtain ⟨h, j', h'⟩ := this; exact ⟨h, j', .choiceOk h'⟩
    | rel => dsimp only; split <;> trivial
    | bad => trivial
  | @choiceNext a b i Γ r hm hm2 ih ih2 =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css a = B at this
    cases B with
    | fail =>
      have h2 := this.2
      have := ih2 hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
      dsimp only
      generalize behave css b = B at this
      cases B with
      | fail => exact ⟨this.1, .choiceNext h2 this.2⟩
      | one => exact ⟨this.1, .choiceNext h2 this.2⟩
      | eps => exact ⟨this.1, .choiceNext h2 this.2⟩
      | suc => obtain ⟨h, j', h'⟩ := this; exact ⟨h, j', .choiceNext h2 h'⟩
      | rel => trivial
      | bad => trivial
    | one => cases this.1
    | eps => cases this.1
    | suc => obtain ⟨⟨_, h, _⟩, _⟩ := this; cases h
    | rel => dsimp only; split <;> trivial
    | bad => trivial
  | @optOk e i Γ p hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css e = B at this
    cases B with
    | fail => cases this.1
    | one => exact ⟨this.1, .optOk this.2⟩
    | eps => exact ⟨this.1, .optOk this.2⟩
    | suc => obtain ⟨h, j', h'⟩ := this; exact ⟨h, j', .optOk h'⟩
    | rel => trivial
    | bad => trivial
  | @optNone e i Γ hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css e = B at this
    cases B with
    | fail => exact ⟨rfl, .optNone this.2⟩
    | one => cases this.1
    | eps => cases this.1
    | suc => obtain ⟨⟨_, h, _⟩, _⟩ := this; cases h
    | rel => trivial
    | bad => trivial
  | @starDone e i Γ hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css e = B at this
    cases B with
    | fail => exact ⟨rfl, .starDone this.2⟩
    | _ => trivial
  | @starStep e i Γ j Γ₁ r hm hm2 ih ih2 =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css e = B at this
    cases B with
    | fail => cases this.1
    | _ => trivial
  | @plus e i Γ r hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    cases hB : behave css e with
    | fail =>
      simp only [behave, hB] at this ⊢
      exact ⟨this.1, .plus this.2⟩
    | _ => simp only [behave, hB]; trivial
  | @and e i Γ r hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css e = B at this
    cases B with
    | fail => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .and h2⟩
    | one => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .and h2⟩
    | eps => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .and h2⟩
    | suc => obtain ⟨⟨j, rfl, _⟩, j', h2⟩ := this; exact ⟨rfl, .and h2⟩
    | rel => trivial
    | bad => trivial
  | @not e i Γ r hm ih =>
    intro css c hc hw S' X' i' Γ' c' hc' hw'
    have := ih hc hw (S' := S') (X' := X') (Γ' := Γ') hc' hw'
    simp only [behave]
    generalize behave css e = B at this
    cases B with
    | fail => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .not h2⟩
    | one => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .not h2⟩
    | eps => obtain ⟨rfl, h2⟩ := this; exact ⟨rfl, .not h2⟩
    | suc => obtain ⟨⟨j, rfl, _⟩, j', h2⟩ := this; exact ⟨rfl, .not h2⟩
    | rel => trivial
    | bad => trivial

end SvelteSyntax.Pkg00Front03
