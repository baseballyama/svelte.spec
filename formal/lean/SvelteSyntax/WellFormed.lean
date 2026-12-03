/-
  Annex D.4 (SvelteSyntax): well-formedness of a grammar (sec-grammar-notation-well-formedness)
  as propositions, a decidable checker with certificates and its soundness, and the theorem that
  justifies the conditions: on a well-formed grammar, Match terminates on every input
  (sec-grammar-notation-well-formedness: "together guarantee that Match is defined (terminates)
  on every input"), so that, with `Match.det`, Match is a function.
-/
import SvelteSyntax.Interp

namespace SvelteSyntax

open SvelteCore

section defs
variable (g : Grammar) (ν : External → Bool)

/-- The expressions that can match the empty sequence (sec-grammar-notation-well-formedness
    condition 3), as the least set closed under the rules below. `ν x` says whether the external
    nonterminal `@x` may match the empty sequence (`External.mayBeEmpty`). As in the
    specification's check, a back-reference counts as nullable (the captured text may be empty). -/
inductive Nullable : Expr → Prop
  | lit {ci} : Nullable (.lit [] ci)
  | ext {x} : ν x = true → Nullable (.ext x)
  | backref {x} : Nullable (.backref x)
  | ref {n b} : g.rules[n]? = some b → Nullable b → Nullable (.ref n)
  | capture {x e} : Nullable e → Nullable (.capture x e)
  | seq {a b} : Nullable a → Nullable b → Nullable (.seq a b)
  | choiceL {a b} : Nullable a → Nullable (.choice a b)
  | choiceR {a b} : Nullable b → Nullable (.choice a b)
  | opt {e} : Nullable (.opt e)
  | star {e} : Nullable (.star e)
  | plus {e} : Nullable e → Nullable (.plus e)
  | and {e} : Nullable (.and e)
  | not {e} : Nullable (.not e)

/-- `FirstCall e m`: matching `e` at a position can invoke the nonterminal `m` at the same position
    (sec-grammar-notation-well-formedness condition 2: "directly or through other nonterminals,
    nullable prefixes or lookaheads"). -/
inductive FirstCall : Expr → Nat → Prop
  | ref {n} : FirstCall (.ref n) n
  | capture {x e m} : FirstCall e m → FirstCall (.capture x e) m
  | seqL {a b m} : FirstCall a m → FirstCall (.seq a b) m
  | seqR {a b m} : Nullable g ν a → FirstCall b m → FirstCall (.seq a b) m
  | choiceL {a b m} : FirstCall a m → FirstCall (.choice a b) m
  | choiceR {a b m} : FirstCall b m → FirstCall (.choice a b) m
  | opt {e m} : FirstCall e m → FirstCall (.opt e) m
  | star {e m} : FirstCall e m → FirstCall (.star e) m
  | plus {e m} : FirstCall e m → FirstCall (.plus e) m
  | and {e m} : FirstCall e m → FirstCall (.and e) m
  | not {e m} : FirstCall e m → FirstCall (.not e) m

/-- The nonterminal `n` can invoke `m` at the position where it was invoked (a left call,
    sec-grammar-notation-well-formedness condition 2). -/
def LeftCall (n m : Nat) : Prop :=
  ∃ b, g.rules[n]? = some b ∧ FirstCall g ν b m

/-- Every nonterminal that `e` uses is defined (sec-grammar-notation-well-formedness condition 1;
    that every external nonterminal is one of sec-external-nonterminals holds by the type
    `External`). -/
def RefsDefined : Expr → Prop
  | .ref n => n < g.rules.size
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => RefsDefined e
  | .seq a b | .choice a b => RefsDefined a ∧ RefsDefined b
  | _ => True

/-- No `e*` or `e+` in `e` has an operand that can match the empty sequence
    (sec-grammar-notation-well-formedness condition 3). -/
def NoNullableRep : Expr → Prop
  | .star e | .plus e => ¬ Nullable g ν e ∧ NoNullableRep e
  | .capture _ e | .opt e | .and e | .not e => NoNullableRep e
  | .seq a b | .choice a b => NoNullableRep a ∧ NoNullableRep b
  | _ => True

/-- Conditions 1 to 3 of sec-grammar-notation-well-formedness. Condition 2 (no left recursion) is
    stated as the existence of a ranking of the nonterminals that decreases along left calls,
    which for a finite grammar is the same as the absence of a cycle of left calls
    (`WellFormed.noLeftCycle` shows one direction). -/
structure WellFormed : Prop where
  refsDefined : ∀ (n : Nat) (b : Expr), g.rules[n]? = some b → RefsDefined g b
  noLeftRecursion : ∃ rank : Nat → Nat, ∀ n m, LeftCall g ν n m → rank m < rank n
  noNullableRepetition : ∀ (n : Nat) (b : Expr), g.rules[n]? = some b → NoNullableRep g ν b

/-- `Refers e m`: the nonterminal `m` occurs in `e` (sec-grammar-notation-well-formedness
    condition 4). -/
inductive Refers : Expr → Nat → Prop
  | ref {n} : Refers (.ref n) n
  | capture {x e m} : Refers e m → Refers (.capture x e) m
  | seqL {a b m} : Refers a m → Refers (.seq a b) m
  | seqR {a b m} : Refers b m → Refers (.seq a b) m
  | choiceL {a b m} : Refers a m → Refers (.choice a b) m
  | choiceR {a b m} : Refers b m → Refers (.choice a b) m
  | opt {e m} : Refers e m → Refers (.opt e) m
  | star {e m} : Refers e m → Refers (.star e) m
  | plus {e m} : Refers e m → Refers (.plus e) m
  | and {e m} : Refers e m → Refers (.and e) m
  | not {e m} : Refers e m → Refers (.not e) m

/-- The nonterminal `n` is reachable from `s` (sec-grammar-notation-well-formedness condition 4,
    with `s` the goal symbol `Component`). -/
inductive Reachable (s : Nat) : Nat → Prop
  | start : Reachable s s
  | step {a b n} : Reachable s a → g.rules[a]? = some b → Refers b n → Reachable s n

/-- The external recognizer answers as the specification requires: a match `S[i, j)` has
    `i ≤ j` (sec-external-nonterminals-conventions) and `j ≤ |S|` (it is a range of the input,
    sec-grammar-notation-semantics), and an external that `ν` declares never empty does not
    match the empty sequence. With `ν = External.mayBeEmpty`, the last part follows from the
    clause of each external nonterminal (sec-externalexpression, sec-externaleachblockexpression,
    sec-externalpattern, sec-externalsnippetparameters, sec-externallexicaldeclaration,
    sec-external-unicode; see `External.mayBeEmpty`), not from
    sec-external-nonterminals-conventions, which requires only `j ≥ i`. -/
def ExtSound (S : Array Nat) (X : Ext) : Prop :=
  ∀ x i j, X x i = some j → i ≤ j ∧ j ≤ S.size ∧ (j = i → ν x = true)

end defs

/-- The external nonterminals that may match the empty sequence: `@Program` (an empty script,
    sec-externalprogram) and `@StyleSheet` (an empty style sheet, sec-externalstylesheet). The
    others match at least one code point: an ECMAScript expression, pattern, parameter list or
    declaration has at least one token (sec-externalexpression, sec-externaleachblockexpression,
    sec-externalpattern, sec-externalsnippetparameters, sec-externallexicaldeclaration), and the
    Unicode externals match exactly one code point (sec-external-unicode). -/
def External.mayBeEmpty : External → Bool
  | .program | .styleSheet => true
  | _ => false

/-! ## Facts about matches -/

section facts
variable {g : Grammar} {ν : External → Bool} {S : Array Nat} {X : Ext}

/-- An index with an element is in bounds (sec-grammar-notation-semantics). -/
theorem lt_of_getElem? {α : Type} {A : Array α} {i : Nat} {d : α} (h : A[i]? = some d) :
    i < A.size := by
  obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
  exact hlt

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem litAt_bound {ci : Bool} : ∀ {cps : List Nat} {i : Nat}, litAt S ci cps i = true →
    i ≤ S.size → i + cps.length ≤ S.size
  | [], i, _, hi => by simpa using hi
  | c :: cs, i, h, _ => by
    unfold litAt at h
    split at h
    · rename_i d hd
      have hlt := lt_of_getElem? hd
      have := litAt_bound (Bool.and_eq_true _ _ ▸ h).2 hlt
      simp only [List.length_cons]
      omega
    · simp at h

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem litStep_le {cps ci i j} (h : litStep S cps ci i = some j) : i ≤ j ∧ (j = i → cps = []) := by
  unfold litStep at h
  split at h
  · cases h
    refine ⟨Nat.le_add_right _ _, fun h => ?_⟩
    cases cps with
    | nil => rfl
    | cons _ _ => simp at h
  · simp at h

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem litStep_bound {cps ci i j} (h : litStep S cps ci i = some j) (hi : i ≤ S.size) :
    j ≤ S.size := by
  unfold litStep at h
  split at h
  · cases h; exact litAt_bound (by assumption) hi
  · simp at h

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem clsStep_eq {neg rs i j} (h : clsStep S neg rs i = some j) : j = i + 1 ∧ i < S.size := by
  unfold clsStep at h
  split at h
  · rename_i c hc
    split at h
    · cases h; exact ⟨rfl, lt_of_getElem? hc⟩
    · simp at h
  · simp at h

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem anyStep_eq {i j} (h : anyStep S i = some j) : j = i + 1 ∧ i < S.size := by
  unfold anyStep at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · simp at h

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem backrefStep_le {Γ x i j} (h : backrefStep S Γ x i = some j) : i ≤ j := by
  unfold backrefStep at h
  split at h
  · simp at h
  · exact (litStep_le h).1

/-- A step of Match stays in the input and does not move backwards (sec-match). -/
theorem backrefStep_bound {Γ x i j} (h : backrefStep S Γ x i = some j) (hi : i ≤ S.size) :
    j ≤ S.size := by
  unfold backrefStep at h
  split at h
  · simp at h
  · exact litStep_bound h hi

/-- A mapped match comes from a match (sec-match). -/
theorem map_pair_some {α : Type} {o : Option Nat} {Γ Γ' : α} {j : Nat}
    (h : o.map (fun x => (x, Γ)) = some (j, Γ')) : o = some j ∧ Γ = Γ' := by
  cases o with
  | none => simp at h
  | some k => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- A match never moves backwards: Match(e, i, Γ) = (j, Γ') implies i ≤ j (sec-match,
    sec-external-nonterminals-conventions). -/
theorem Match.le (hX : ExtSound ν S X) {e i Γ r} (h : Match g S X e i Γ r) :
    ∀ {j Γ'}, r = some (j, Γ') → i ≤ j := by
  induction h with
  | lit => intro j Γ' hr; exact (litStep_le (map_pair_some hr).1).1
  | cls => intro j Γ' hr; have := (clsStep_eq (map_pair_some hr).1).1; omega
  | any => intro j Γ' hr; have := (anyStep_eq (map_pair_some hr).1).1; omega
  | ext => intro j Γ' hr; exact (hX _ _ _ (map_pair_some hr).1).1
  | backref => intro j Γ' hr; exact backrefStep_le (map_pair_some hr).1
  | @ref _ _ _ _ r _ _ ih =>
    intro j Γ' hr
    cases r with
    | none => simp at hr
    | some p => simp at hr; obtain ⟨rfl, -⟩ := hr; exact ih rfl
  | @capture _ _ _ _ r _ ih =>
    intro j Γ' hr
    cases r with
    | none => simp at hr
    | some p => simp at hr; obtain ⟨rfl, -⟩ := hr; exact ih rfl
  | seqFail => intro _ _ hr; cases hr
  | seqOk _ _ ih₁ ih₂ => intro _ _ hr; exact Nat.le_trans (ih₁ rfl) (ih₂ hr)
  | choiceOk _ ih => exact ih
  | choiceNext _ _ _ ih₂ => exact ih₂
  | optOk _ ih => exact ih
  | optNone => intro _ _ hr; cases hr; exact Nat.le_refl _
  | starDone => intro _ _ hr; cases hr; exact Nat.le_refl _
  | starStep _ _ ih₁ ih₂ => intro _ _ hr; exact Nat.le_trans (ih₁ rfl) (ih₂ hr)
  | plus _ ih => exact ih
  | @and _ _ _ r _ _ =>
    intro j Γ' hr
    cases r with
    | none => simp at hr
    | some p => simp at hr; obtain ⟨rfl, -⟩ := hr; exact Nat.le_refl _
  | @not _ _ _ r _ _ =>
    intro j Γ' hr
    cases r with
    | none => simp at hr; obtain ⟨rfl, -⟩ := hr; exact Nat.le_refl _
    | some p => simp at hr

/-- A match stays inside the input: Match(e, i, Γ) = (j, Γ') with i ≤ |S| implies j ≤ |S|
    (sec-match, sec-external-nonterminals-conventions). -/
theorem Match.bound (hX : ExtSound ν S X) {e i Γ r} (h : Match g S X e i Γ r) :
    i ≤ S.size → ∀ {j Γ'}, r = some (j, Γ') → j ≤ S.size := by
  induction h with
  | lit => intro hi j Γ' hr; exact litStep_bound (map_pair_some hr).1 hi
  | cls => intro hi j Γ' hr; have := clsStep_eq (map_pair_some hr).1; omega
  | any => intro hi j Γ' hr; have := anyStep_eq (map_pair_some hr).1; omega
  | ext => intro hi j Γ' hr; exact (hX _ _ _ (map_pair_some hr).1).2.1
  | backref => intro hi j Γ' hr; exact backrefStep_bound (map_pair_some hr).1 hi
  | @ref _ _ _ _ r _ _ ih =>
    intro hi j Γ' hr
    cases r with
    | none => simp at hr
    | some p => simp at hr; obtain ⟨rfl, -⟩ := hr; exact ih hi rfl
  | @capture _ _ _ _ r _ ih =>
    intro hi j Γ' hr
    cases r with
    | none => simp at hr
    | some p => simp at hr; obtain ⟨rfl, -⟩ := hr; exact ih hi rfl
  | seqFail => intro _ _ _ hr; cases hr
  | seqOk _ _ ih₁ ih₂ => intro hi _ _ hr; exact ih₂ (ih₁ hi rfl) hr
  | choiceOk _ ih => exact ih
  | choiceNext _ _ _ ih₂ => exact ih₂
  | optOk _ ih => exact ih
  | optNone => intro hi _ _ hr; cases hr; exact hi
  | starDone => intro hi _ _ hr; cases hr; exact hi
  | starStep _ _ ih₁ ih₂ => intro hi _ _ hr; exact ih₂ (ih₁ hi rfl) hr
  | plus _ ih => exact ih
  | @and _ _ _ r _ _ =>
    intro hi j Γ' hr
    cases r with
    | none => simp at hr
    | some p => simp at hr; obtain ⟨rfl, -⟩ := hr; exact hi
  | @not _ _ _ r _ _ =>
    intro hi j Γ' hr
    cases r with
    | none => simp at hr; obtain ⟨rfl, -⟩ := hr; exact hi
    | some p => simp at hr

/-- An expression that matches the empty sequence is `Nullable`: the syntactic notion of condition 3
    of sec-grammar-notation-well-formedness over-approximates the empty matches. -/
theorem Match.nullable (hX : ExtSound ν S X) {e i Γ r} (h : Match g S X e i Γ r) :
    ∀ {Γ'}, r = some (i, Γ') → Nullable g ν e := by
  induction h with
  | lit =>
    intro Γ' hr
    have := (litStep_le (map_pair_some hr).1).2 rfl; subst this; exact .lit
  | cls => intro Γ' hr; have := (clsStep_eq (map_pair_some hr).1).1; omega
  | any => intro Γ' hr; have := (anyStep_eq (map_pair_some hr).1).1; omega
  | ext => intro Γ' hr; exact .ext ((hX _ _ _ (map_pair_some hr).1).2.2 rfl)
  | backref => intro _ _; exact .backref
  | @ref _ _ _ _ r hb _ ih =>
    intro Γ' hr
    cases r with
    | none => simp at hr
    | some p =>
      obtain ⟨j, Γ₁⟩ := p
      simp at hr; obtain ⟨rfl, -⟩ := hr; exact .ref hb (ih rfl)
  | @capture _ _ _ _ r _ ih =>
    intro Γ' hr
    cases r with
    | none => simp at hr
    | some p =>
      obtain ⟨j, Γ₁⟩ := p
      simp at hr; obtain ⟨rfl, -⟩ := hr; exact .capture (ih rfl)
  | seqFail => intro _ hr; cases hr
  | seqOk h₁ h₂ ih₁ ih₂ =>
    intro Γ' hr
    have l₁ := h₁.le hX rfl
    have l₂ := h₂.le hX hr
    have : _ := Nat.le_antisymm l₂ l₁
    subst this
    exact .seq (ih₁ rfl) (ih₂ hr)
  | choiceOk _ ih => intro _ hr; cases hr; exact .choiceL (ih rfl)
  | choiceNext _ _ _ ih₂ => intro _ hr; exact .choiceR (ih₂ hr)
  | optOk => intro _ _; exact .opt
  | optNone => intro _ _; exact .opt
  | starDone => intro _ _; exact .star
  | starStep => intro _ _; exact .star
  | plus _ ih =>
    intro Γ' hr
    have := ih hr
    cases this with
    | seq ha _ => exact .plus ha
  | and => intro _ _; exact .and
  | not => intro _ _; exact .not

/-! ## Termination -/

/-- A left call of a defined nonterminal is to a defined nonterminal (condition 1) (sec-grammar-notation-well-formedness). -/
theorem FirstCall.lt_size {e m} (hf : FirstCall g ν e m) (hR : RefsDefined g e) :
    m < g.rules.size := by
  induction hf with
  | ref => exact hR
  | capture _ ih | opt _ ih | star _ ih | plus _ ih | and _ ih | not _ ih => exact ih hR
  | seqL _ ih | choiceL _ ih => exact ih hR.1
  | seqR _ _ ih | choiceR _ ih => exact ih hR.2

/-- A bound of a function on the numbers below `n` (the largest rank of the nonterminals, in the
    proof of termination, sec-grammar-notation-well-formedness). -/
def boundBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (f n + 1) (boundBelow f n)

/-- The bound on the ranks below a rank (sec-grammar-notation-well-formedness). -/
theorem lt_boundBelow (f : Nat → Nat) : ∀ {n m}, m < n → f m < boundBelow f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m, h => by
    unfold boundBelow
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := lt_boundBelow f h; omega
    · omega

/-- The induction of `Match.total`: on the remaining input, then on the rank, then on the expression (sec-grammar-notation-well-formedness). -/
theorem total_aux (hrefs : ∀ (n : Nat) (b : Expr), g.rules[n]? = some b → RefsDefined g b)
    (hrep : ∀ (n : Nat) (b : Expr), g.rules[n]? = some b → NoNullableRep g ν b)
    (rank : Nat → Nat) (hrank : ∀ n m, LeftCall g ν n m → rank m < rank n)
    (hX : ExtSound ν S X) :
    ∀ d i, S.size - i = d → i ≤ S.size → ∀ k e, RefsDefined g e → NoNullableRep g ν e →
      (∀ m, FirstCall g ν e m → rank m < k) → ∀ Γ, ∃ r, Match g S X e i Γ r := by
  -- every well-formed expression has its left calls below a global bound
  have hK : ∀ e, RefsDefined g e → ∀ m, FirstCall g ν e m → rank m < boundBelow rank g.rules.size :=
    fun e hR m hm => lt_boundBelow rank (hm.lt_size hR)
  intro d
  refine Nat.strongRecOn d ?_
  intro d ihd i hd hi k
  refine Nat.strongRecOn k ?_
  intro k ihk e
  -- moving to a later position
  have later : ∀ {j : Nat} (e' : Expr), i < j → j ≤ S.size → RefsDefined g e' →
      NoNullableRep g ν e' → ∀ Γ, ∃ r, Match g S X e' j Γ r := fun {j} e' hij hj hR hN Γ =>
    ihd (S.size - j) (by omega) j rfl hj _ e' hR hN (hK e' hR) Γ
  induction e with
  | lit => intro _ _ _ Γ; exact ⟨_, .lit⟩
  | cls => intro _ _ _ Γ; exact ⟨_, .cls⟩
  | any => intro _ _ _ Γ; exact ⟨_, .any⟩
  | ext => intro _ _ _ Γ; exact ⟨_, .ext⟩
  | backref => intro _ _ _ Γ; exact ⟨_, .backref⟩
  | ref n =>
    intro hR _ hF Γ
    have hn : n < g.rules.size := hR
    have hb : g.rules[n]? = some g.rules[n] := by simp [hn]
    obtain ⟨r, hr⟩ := ihk (rank n) (hF n .ref) _ (hrefs n _ hb) (hrep n _ hb)
      (fun m hm => hrank n m ⟨_, hb, hm⟩) Γ
    exact ⟨_, .ref hb hr⟩
  | capture x e ih =>
    intro hR hN hF Γ
    obtain ⟨r, hr⟩ := ih hR hN (fun m hm => hF m (.capture hm)) Γ
    exact ⟨_, .capture hr⟩
  | seq a b iha ihb =>
    intro hR hN hF Γ
    obtain ⟨ra, hra⟩ := iha hR.1 hN.1 (fun m hm => hF m (.seqL hm)) Γ
    match ra, hra with
    | none, hra => exact ⟨_, .seqFail hra⟩
    | some (j, Γ₁), hra =>
      have hij := hra.le hX rfl
      have hj := hra.bound hX hi rfl
      by_cases hji : j = i
      · subst hji
        have hnull := hra.nullable hX rfl
        obtain ⟨rb, hrb⟩ := ihb hR.2 hN.2 (fun m hm => hF m (.seqR hnull hm)) Γ₁
        exact ⟨_, .seqOk hra hrb⟩
      · obtain ⟨rb, hrb⟩ := later b (by omega) hj hR.2 hN.2 Γ₁
        exact ⟨_, .seqOk hra hrb⟩
  | choice a b iha ihb =>
    intro hR hN hF Γ
    obtain ⟨ra, hra⟩ := iha hR.1 hN.1 (fun m hm => hF m (.choiceL hm)) Γ
    match ra, hra with
    | some p, hra => exact ⟨_, .choiceOk hra⟩
    | none, hra =>
      obtain ⟨rb, hrb⟩ := ihb hR.2 hN.2 (fun m hm => hF m (.choiceR hm)) Γ
      exact ⟨_, .choiceNext hra hrb⟩
  | opt e ih =>
    intro hR hN hF Γ
    obtain ⟨r, hr⟩ := ih hR hN (fun m hm => hF m (.opt hm)) Γ
    match r, hr with
    | some p, hr => exact ⟨_, .optOk hr⟩
    | none, hr => exact ⟨_, .optNone hr⟩
  | star e ih =>
    intro hR hN hF Γ
    obtain ⟨r, hr⟩ := ih hR hN.2 (fun m hm => hF m (.star hm)) Γ
    match r, hr with
    | none, hr => exact ⟨_, .starDone hr⟩
    | some (j, Γ₁), hr =>
      have hij := hr.le hX rfl
      have hj := hr.bound hX hi rfl
      have hji : j ≠ i := fun h => by subst h; exact hN.1 (hr.nullable hX rfl)
      obtain ⟨r', hr'⟩ := later (.star e) (by omega) hj hR hN Γ₁
      exact ⟨_, .starStep hr hr'⟩
  | plus e ih =>
    intro hR hN hF Γ
    obtain ⟨r, hr⟩ := ih hR hN.2 (fun m hm => hF m (.plus hm)) Γ
    match r, hr with
    | none, hr => exact ⟨_, .plus (.seqFail hr)⟩
    | some (j, Γ₁), hr =>
      have hij := hr.le hX rfl
      have hj := hr.bound hX hi rfl
      have hji : j ≠ i := fun h => by subst h; exact hN.1 (hr.nullable hX rfl)
      obtain ⟨r', hr'⟩ := later (.star e) (by omega) hj hR (show NoNullableRep g ν (.star e) from hN) Γ₁
      exact ⟨_, .plus (.seqOk hr hr')⟩
  | and e ih =>
    intro hR hN hF Γ
    obtain ⟨r, hr⟩ := ih hR hN (fun m hm => hF m (.and hm)) Γ
    exact ⟨_, .and hr⟩
  | not e ih =>
    intro hR hN hF Γ
    obtain ⟨r, hr⟩ := ih hR hN (fun m hm => hF m (.not hm)) Γ
    exact ⟨_, .not hr⟩

/-- **Termination** (sec-grammar-notation-well-formedness): on a well-formed grammar, and with
    external nonterminals that behave as sec-external-nonterminals-conventions requires, Match
    of every nonterminal has a result at every position of every input. With `Match.det`, Match
    is a total function there (sec-match: "for each e, i and Γ there is exactly one result"). -/
theorem Match.total (hwf : WellFormed g ν) (hX : ExtSound ν S X) {n : Nat}
    (hn : n < g.rules.size) {i : Nat} (hi : i ≤ S.size) (Γ : Env) :
    ∃ r, Match g S X (.ref n) i Γ r ∧ ∀ r', Match g S X (.ref n) i Γ r' → r' = r := by
  obtain ⟨rank, hrank⟩ := hwf.noLeftRecursion
  obtain ⟨r, hr⟩ := total_aux hwf.refsDefined hwf.noNullableRepetition rank hrank hX
    (S.size - i) i rfl hi (rank n + 1) (.ref n) hn trivial
    (fun m hm => by cases hm; exact Nat.lt_succ_self _) Γ
  exact ⟨r, hr, fun r' h' => h'.det hr⟩

/-- On a well-formed grammar the interpreter terminates: for every nonterminal, position and
    environment there is a fuel from which on it returns the result of Match, with a forest
    (sec-grammar-notation-well-formedness). -/
theorem interp_terminates (hwf : WellFormed g ν) (hX : ExtSound ν S X) {n : Nat}
    (hn : n < g.rules.size) {i : Nat} (hi : i ≤ S.size) (Γ : Env) :
    ∃ fuel r, Match g S X (.ref n) i Γ r ∧
      ∀ m, fuel ≤ m → ∃ r', interp g S X m (.ref n) i Γ = some r' ∧ strip r' = r := by
  obtain ⟨r, hr, -⟩ := Match.total hwf hX hn hi Γ
  obtain ⟨fuel, hf⟩ := interp_complete_match hr
  exact ⟨fuel, r, hr, hf⟩

/-! ## An explicit fuel

`interp_terminates` gives some fuel. The theorems below give one that depends only on the length
of the input, a bound `K` of the ranks of a well-formed grammar and the bound `Grammar.depBound`
of its definitions, so that an executable can compute a fuel that provably suffices. -/

/-- The fuel that the interpreter spends on an expression before it invokes a nonterminal or
    reaches a terminal (the nesting of the steps of sec-match; `e+` is step 11, `e e*`). -/
def Expr.dep : Expr → Nat
  | .capture _ e | .opt e | .star e | .and e | .not e => e.dep + 1
  | .plus e => e.dep + 3
  | .seq a b | .choice a b => max a.dep b.dep + 1
  | _ => 1

/-- A strict upper bound of `Expr.dep` of the definitions of the grammar
    (sec-grammar-notation-productions). -/
def Grammar.depBound (g : Grammar) : Nat :=
  boundBelow (fun n => (g.rules[n]?.map Expr.dep).getD 0) g.rules.size

/-- The fuel that suffices for an expression whose left calls have ranks below `k`, at a position
    with `d` code points left (sec-match), given a bound `K` of the ranks and `D` of `dep`. -/
def fuelAt (K D d k : Nat) : Nat := d * (K * D + 1) + k * D + 1

/-- A fuel that suffices for every nonterminal at every position of an input of length `len`
    (sec-match, sec-grammar-notation-well-formedness), given a bound `K` of the ranks and `D` of
    `dep`. -/
def fuelBound (K D len : Nat) : Nat := (len + 1) * (K * D + 1) + 1

/-- Every expression takes at least one step of Match (sec-match). -/
theorem Expr.dep_pos (e : Expr) : 0 < e.dep := by
  cases e <;> simp [Expr.dep] <;> omega

/-- The interpreter has a result when its operand has one (sec-match). -/
theorem mapR_ne_none {f : Nat × Env × Forest → Nat × Env × Forest} {x : Option ResT}
    (h : x ≠ none) : mapR f x ≠ none := by
  cases x with
  | none => exact absurd rfl h
  | some r => simp [mapR]

/-- The interpreter has a result when its operands have one (sec-match). -/
theorem orElseR_ne_none {x : Option ResT} {y : Unit → Option ResT} (hx : x ≠ none)
    (hy : y () ≠ none) : orElseR x y ≠ none := by
  match x, hx with
  | some none, _ => exact hy
  | some (some _), _ => simp [orElseR]

/-- The interpreter has a result when its operands have one (sec-match). -/
theorem bindR_ne_none {x : Option ResT} {k : Nat × Env × Forest → Option ResT} (hx : x ≠ none)
    (hk : ∀ p, x = some (some p) → k p ≠ none) : bindR x k ≠ none := by
  match x, hx, hk with
  | some none, _, _ => simp [bindR]
  | some (some p), _, hk => exact hk p rfl

/-- The repetition loop has a result if each round has one and each successful round moves
    forward within the input (sec-match step 10). -/
theorem starLoop_ne_none {step : Nat → Env → Option ResT} {i : Nat}
    (hstep : ∀ j Δ, i ≤ j → j ≤ S.size → step j Δ ≠ none)
    (hadv : ∀ j Δ r, i ≤ j → j ≤ S.size → step j Δ = some (some r) → j < r.1 ∧ r.1 ≤ S.size) :
    ∀ b j Δ acc, i ≤ j → j ≤ S.size → S.size - j < b → starLoop step b j Δ acc ≠ none
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | b + 1, j, Δ, acc, hij, hj, hb => by
    simp only [starLoop]
    split
    · rename_i h; exact absurd h (hstep j Δ hij hj)
    · simp
    · rename_i j' Γ₁ ts h
      obtain ⟨h1, h2⟩ := hadv j Δ _ hij hj h
      exact starLoop_ne_none hstep hadv b j' Γ₁ _ (by simp at h1; omega) h2
        (by simp at h1; omega)

/-- The induction of `interp_fuelBound` (sec-grammar-notation-well-formedness). -/
theorem fuel_aux (hrefs : ∀ (n : Nat) (b : Expr), g.rules[n]? = some b → RefsDefined g b)
    (hrep : ∀ (n : Nat) (b : Expr), g.rules[n]? = some b → NoNullableRep g ν b)
    (rank : Nat → Nat) (hrank : ∀ n m, LeftCall g ν n m → rank m < rank n)
    (hX : ExtSound ν S X) :
    ∀ d i, S.size - i = d → i ≤ S.size → ∀ k e, RefsDefined g e → NoNullableRep g ν e →
      (∀ m, FirstCall g ν e m → rank m < k) →
      ∀ n, fuelAt (boundBelow rank g.rules.size) g.depBound d k + e.dep ≤ n →
      ∀ Γ, interp g S X n e i Γ ≠ none := by
  have hK : ∀ e, RefsDefined g e → ∀ m, FirstCall g ν e m → rank m < boundBelow rank g.rules.size :=
    fun e hR m hm => lt_boundBelow rank (hm.lt_size hR)
  generalize boundBelow rank g.rules.size = K at hK
  have hD : ∀ (m : Nat) (b : Expr), g.rules[m]? = some b → b.dep < g.depBound := by
    intro m b hb
    have := lt_boundBelow (fun n => (g.rules[n]?.map Expr.dep).getD 0) (lt_of_getElem? hb)
    simp only [hb, Option.map_some, Option.getD_some] at this
    exact this
  generalize g.depBound = D at hD
  have hlater : ∀ {d d' k}, d' < d → fuelAt K D d' K ≤ fuelAt K D d k := by
    intro d d' k h
    have := Nat.mul_le_mul_right (K * D + 1) (show d' + 1 ≤ d by omega)
    rw [Nat.succ_mul] at this
    unfold fuelAt; omega
  have hpos : ∀ {d k}, d < fuelAt K D d k := by
    intro d k
    have := Nat.le_mul_of_pos_right d (show 0 < K * D + 1 by omega)
    unfold fuelAt; omega
  have hrk : ∀ {d k k'}, k' + 1 ≤ k → fuelAt K D d k' + D ≤ fuelAt K D d k := by
    intro d k k' h
    have := Nat.mul_le_mul_right D h
    rw [Nat.succ_mul] at this
    unfold fuelAt; omega
  intro d
  refine Nat.strongRecOn d ?_
  intro d ihd i hd hi k
  refine Nat.strongRecOn k ?_
  intro k ihk e
  -- moving to a later position
  have later : ∀ {j : Nat} (e' : Expr), i < j → j ≤ S.size → RefsDefined g e' →
      NoNullableRep g ν e' → ∀ n, fuelAt K D d k + e'.dep ≤ n → ∀ Γ,
      interp g S X n e' j Γ ≠ none := fun {j} e' hij hj hR hN n hn Γ =>
    ihd (S.size - j) (by omega) j rfl hj K e' hR hN (hK e' hR) n
      (Nat.le_trans (Nat.add_le_add_right (hlater (by omega)) _) hn) Γ
  -- a successful match moves forward or is nullable, and stays in the input
  have adv : ∀ {e' n j Δ r}, interp g S X n e' j Δ = some (some r) → j ≤ S.size →
      j ≤ r.1 ∧ r.1 ≤ S.size ∧ (r.1 = j → Nullable g ν e') := by
    intro e' n j Δ r h hj
    have hm := interp_sound_match h
    exact ⟨hm.le hX rfl, hm.bound hX hj rfl, fun h' => hm.nullable hX (by rw [← h']; rfl)⟩
  induction e with
  | lit | cls | any | ext | backref =>
    intro _ _ _ n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n => simp [interp]
  | ref m =>
    intro hR _ hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      have hm : m < g.rules.size := hR
      have hb : g.rules[m]? = some g.rules[m] := by simp [hm]
      rw [interp_ref, hb]
      refine mapR_ne_none (ihk (rank m) (hF m .ref) _ (hrefs m _ hb) (hrep m _ hb)
        (fun m' hm' => hrank m m' ⟨_, hb, hm'⟩) n ?_ Γ)
      have := hrk (d := d) (hF m .ref)
      have := hD m _ hb
      simp [Expr.dep] at hn; omega
  | capture x e ih =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_capture]
      exact mapR_ne_none (ih hR hN (fun m hm => hF m (.capture hm)) n
        (by simp [Expr.dep] at hn; omega) Γ)
  | and e ih =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_and]
      exact mapR_ne_none (ih hR hN (fun m hm => hF m (.and hm)) n
        (by simp [Expr.dep] at hn; omega) Γ)
  | not e ih =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_not]
      have := ih hR hN (fun m hm => hF m (.not hm)) n (by simp [Expr.dep] at hn; omega) Γ
      intro h
      exact this (Option.map_eq_none_iff.mp h)
  | opt e ih =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_opt]
      exact orElseR_ne_none (ih hR hN (fun m hm => hF m (.opt hm)) n
        (by simp [Expr.dep] at hn; omega) Γ) (by simp)
  | choice a b iha ihb =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_choice]
      simp only [Expr.dep] at hn
      exact orElseR_ne_none
        (iha hR.1 hN.1 (fun m hm => hF m (.choiceL hm)) n (by omega) Γ)
        (ihb hR.2 hN.2 (fun m hm => hF m (.choiceR hm)) n (by omega) Γ)
  | seq a b iha ihb =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_seq]
      simp only [Expr.dep] at hn
      refine bindR_ne_none (iha hR.1 hN.1 (fun m hm => hF m (.seqL hm)) n (by omega) Γ) ?_
      rintro ⟨j, Γ₁, ts⟩ h
      obtain ⟨hij, hj, hnull⟩ := adv h hi
      refine mapR_ne_none ?_
      by_cases hji : j = i
      · subst hji
        exact ihb hR.2 hN.2 (fun m hm => hF m (.seqR (hnull rfl) hm)) n (by omega) Γ₁
      · exact later b (by omega) hj hR.2 hN.2 n (by omega) Γ₁
  | star e ih =>
    intro hR hN hF n hn Γ
    cases n with
    | zero => simp [Expr.dep] at hn
    | succ n =>
      rw [interp_star]
      simp only [Expr.dep] at hn
      refine starLoop_ne_none (i := i) ?_ ?_ n i Γ [] (Nat.le_refl _) hi
        (by have := @hpos d k; omega)
      · intro j Δ hij hj
        by_cases hji : j = i
        · subst hji
          exact ih hR hN.2 (fun m hm => hF m (.star hm)) n (by omega) Δ
        · exact later e (by omega) hj hR hN.2 n (by omega) Δ
      · intro j Δ r _ hj h
        obtain ⟨h1, h2, h3⟩ := adv h hj
        refine ⟨?_, h2⟩
        by_cases h' : r.1 = j
        · exact absurd (h3 h') hN.1
        · omega
  | plus e ih =>
    intro hR hN hF n hn Γ
    simp only [Expr.dep] at hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [interp_plus, interp_seq]
    refine bindR_ne_none (ih hR hN.2 (fun m hm => hF m (.plus hm)) n (by omega) Γ) ?_
    rintro ⟨j, Γ₁, ts⟩ h
    obtain ⟨hij, hj, hnull⟩ := adv h hi
    have hji : j ≠ i := fun h' => hN.1 (hnull h')
    refine mapR_ne_none ?_
    exact later (.star e) (by simp at hij; omega) hj hR
      (show NoNullableRep g ν (.star e) from hN) n (by simp only [Expr.dep]; omega) Γ₁

/-- **A fuel that suffices** (sec-grammar-notation-well-formedness, sec-match): on a well-formed
    grammar, with a ranking `rank` of its left calls and external nonterminals that respect
    `ExtSound`, the interpreter with the fuel `fuelBound` of the length of the input, the largest
    rank and the largest `dep` of the definitions never runs out of fuel on a nonterminal, at any
    position and in any environment. -/
theorem interp_fuelBound (hwf : WellFormed g ν) (rank : Nat → Nat)
    (hrank : ∀ n m, LeftCall g ν n m → rank m < rank n) (hX : ExtSound ν S X) {n : Nat}
    (hn : n < g.rules.size) {i : Nat} (hi : i ≤ S.size) (Γ : Env) {m : Nat}
    (hm : fuelBound (boundBelow rank g.rules.size) g.depBound S.size ≤ m) :
    interp g S X m (.ref n) i Γ ≠ none := by
  refine fuel_aux hwf.refsDefined hwf.noNullableRepetition rank hrank hX (S.size - i) i rfl hi
    (rank n + 1) (.ref n) hn trivial (fun m hm => by cases hm; exact Nat.lt_succ_self _) m ?_ Γ
  have hK := lt_boundBelow rank hn
  generalize boundBelow rank g.rules.size = K at *
  generalize g.depBound = D at *
  have h1 := Nat.mul_le_mul_right D (show rank n + 1 ≤ K from hK)
  have h2 := Nat.mul_le_mul_right (K * D + 1) (show S.size - i ≤ S.size by omega)
  unfold fuelBound at hm
  rw [Nat.succ_mul] at hm
  unfold fuelAt
  simp only [Expr.dep]
  omega

/-- Condition 2 of sec-grammar-notation-well-formedness in its usual form: no nonterminal is
    left-recursive, directly or through other nonterminals. -/
theorem WellFormed.noLeftCycle (hwf : WellFormed g ν) (n : Nat) :
    ¬ Relation.TransGen (LeftCall g ν) n n := by
  obtain ⟨rank, hrank⟩ := hwf.noLeftRecursion
  have key : ∀ a b, Relation.TransGen (LeftCall g ν) a b → rank b < rank a := by
    intro a b h
    induction h with
    | single h => exact hrank _ _ h
    | tail _ h ih => exact Nat.lt_trans (hrank _ _ h) ih
  exact fun h => Nat.lt_irrefl _ (key _ _ h)

end facts

end SvelteSyntax
