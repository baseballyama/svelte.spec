/-
  Annex D.4 (SvelteSyntax): a decidable checker for the well-formedness conditions of
  sec-grammar-notation-well-formedness, the same conditions that `grammar/wellformed.js` checks,
  and its soundness with respect to the propositions of `SvelteSyntax/WellFormed.lean`.

  The checker verifies certificates instead of searching: a set of nonterminals closed under
  nullability, a ranking that decreases along left calls, and a spanning tree of the
  nonterminals reachable from the goal symbol. `tools/gen-lean-grammar.js` computes them; the
  build recomputes nothing but checks them, in the kernel (`decide +kernel`).
-/
import SvelteSyntax.WellFormed

namespace SvelteSyntax

open SvelteCore

section
variable (ν : External → Bool)

/-- Nullability of an expression, given the set `N` of nullable nonterminals (the Bool version of
    `Nullable`, sec-grammar-notation-well-formedness condition 3). -/
def nullableB (N : List Nat) : Expr → Bool
  | .lit cps _ => cps.isEmpty
  | .cls .. | .any => false
  | .ref n => N.contains n
  | .ext x => ν x
  | .backref _ => true
  | .capture _ e | .plus e => nullableB N e
  | .seq a b => nullableB N a && nullableB N b
  | .choice a b => nullableB N a || nullableB N b
  | .opt _ | .star _ | .and _ | .not _ => true

/-- The nonterminals that an expression can invoke at its start position (the Bool version of
    `FirstCall`, sec-grammar-notation-well-formedness condition 2). -/
def firstCallsB (N : List Nat) : Expr → List Nat
  | .ref n => [n]
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => firstCallsB N e
  | .seq a b => firstCallsB N a ++ (if nullableB ν N a then firstCallsB N b else [])
  | .choice a b => firstCallsB N a ++ firstCallsB N b
  | _ => []

/-- No repetition of a nullable expression (sec-grammar-notation-well-formedness condition 3). -/
def repOkB (N : List Nat) : Expr → Bool
  | .star e | .plus e => !nullableB ν N e && repOkB N e
  | .capture _ e | .opt e | .and e | .not e => repOkB N e
  | .seq a b | .choice a b => repOkB N a && repOkB N b
  | _ => true

end

/-- Every nonterminal used is below `size` (sec-grammar-notation-well-formedness condition 1). -/
def refsOkB (size : Nat) : Expr → Bool
  | .ref n => n < size
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => refsOkB size e
  | .seq a b | .choice a b => refsOkB size a && refsOkB size b
  | _ => true

/-- The nonterminals that occur in an expression (sec-grammar-notation-well-formedness
    condition 4). -/
def refsB : Expr → List Nat
  | .ref n => [n]
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => refsB e
  | .seq a b | .choice a b => refsB a ++ refsB b
  | _ => []

/-- The certificates of well-formedness that `tools/gen-lean-grammar.js` emits with the grammar:
    the nullable nonterminals (a set closed under `nullableB`), a rank for each nonterminal, and,
    for each nonterminal, a parent that refers to it and a depth smaller than its own (a spanning
    tree of the reference graph from the goal symbol) (sec-grammar-notation-well-formedness). -/
structure Certificate where
  nullable : List Nat
  rank : List Nat
  parent : List Nat
  depth : List Nat
deriving Repr

/-- `p n b` for every production `n ::= b` of the grammar (sec-grammar-notation-productions). -/
def forallRules (g : Grammar) (p : Nat → Expr → Bool) : Bool :=
  (List.range g.rules.size).all fun n =>
    match g.rules[n]? with
    | some b => p n b
    | none => true

/-- The checker of conditions 1 to 3 of sec-grammar-notation-well-formedness, given certificates. -/
def checkWellFormed (g : Grammar) (ν : External → Bool) (c : Certificate) : Bool :=
  forallRules g fun n b =>
    (!nullableB ν c.nullable b || c.nullable.contains n) &&
    refsOkB g.rules.size b &&
    repOkB ν c.nullable b &&
    (firstCallsB ν c.nullable b).all (fun m => c.rank.getD m 0 < c.rank.getD n 0)

/-- The checker of condition 4 of sec-grammar-notation-well-formedness (every nonterminal is
    reachable from the goal symbol `s`), given a spanning tree. -/
def checkReachable (g : Grammar) (s : Nat) (c : Certificate) : Bool :=
  forallRules g fun n _ =>
    n == s ||
      match g.rules[c.parent.getD n 0]? with
      | some b => (refsB b).contains n && c.depth.getD (c.parent.getD n 0) 0 < c.depth.getD n 0
      | none => false

section
variable {g : Grammar} {ν : External → Bool}

/-- Soundness of a step of the checker of the well-formedness conditions (sec-grammar-notation-well-formedness). -/
theorem forallRules_spec {p : Nat → Expr → Bool} (h : forallRules g p = true) {n : Nat} {b : Expr}
    (hb : g.rules[n]? = some b) : p n b = true := by
  have hn := lt_of_getElem? hb
  have := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  simpa [hb] using this

/-- Soundness of a step of the checker of the well-formedness conditions (sec-grammar-notation-well-formedness). -/
theorem nullableB_sound {N : List Nat}
    (hcl : ∀ n b, g.rules[n]? = some b → nullableB ν N b = true → N.contains n = true)
    {e : Expr} (h : Nullable g ν e) : nullableB ν N e = true := by
  induction h with
  | lit => rfl
  | ext hx => exact hx
  | backref => rfl
  | ref hb _ ih => exact hcl _ _ hb ih
  | capture _ ih => exact ih
  | seq _ _ iha ihb => simp [nullableB, iha, ihb]
  | choiceL _ ih => simp [nullableB, ih]
  | choiceR _ ih => simp [nullableB, ih]
  | opt | star | and | not => rfl
  | plus _ ih => exact ih

/-- Soundness of a step of the checker of the well-formedness conditions (sec-grammar-notation-well-formedness). -/
theorem firstCallsB_sound {N : List Nat}
    (hcl : ∀ n b, g.rules[n]? = some b → nullableB ν N b = true → N.contains n = true)
    {e : Expr} {m : Nat} (h : FirstCall g ν e m) : m ∈ firstCallsB ν N e := by
  induction h with
  | ref => simp [firstCallsB]
  | capture _ ih | opt _ ih | star _ ih | plus _ ih | and _ ih | not _ ih => exact ih
  | seqL _ ih => simp [firstCallsB, ih]
  | seqR hn _ ih => simp [firstCallsB, nullableB_sound hcl hn, ih]
  | choiceL _ ih => simp [firstCallsB, ih]
  | choiceR _ ih => simp [firstCallsB, ih]

/-- Soundness of a step of the checker of the well-formedness conditions (sec-grammar-notation-well-formedness). -/
theorem refsOkB_sound {e : Expr} (h : refsOkB g.rules.size e = true) : RefsDefined g e := by
  induction e with
  | ref n => simpa [refsOkB, RefsDefined] using h
  | capture _ e ih | opt e ih | star e ih | plus e ih | and e ih | not e ih => exact ih h
  | seq a b iha ihb | choice a b iha ihb =>
    simp only [refsOkB, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | lit | cls | any | ext | backref => trivial

/-- Soundness of a step of the checker of the well-formedness conditions (sec-grammar-notation-well-formedness). -/
theorem repOkB_sound {N : List Nat}
    (hcl : ∀ n b, g.rules[n]? = some b → nullableB ν N b = true → N.contains n = true)
    {e : Expr} (h : repOkB ν N e = true) : NoNullableRep g ν e := by
  induction e with
  | star e ih | plus e ih =>
    simp only [repOkB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun hn => by rw [nullableB_sound hcl hn] at h; exact Bool.noConfusion h.1, ih h.2⟩
  | capture _ e ih | opt e ih | and e ih | not e ih => exact ih h
  | seq a b iha ihb | choice a b iha ihb =>
    simp only [repOkB, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | lit | cls | any | ext | backref | ref => trivial

/-- **Soundness of the checker** (sec-grammar-notation-well-formedness): a grammar accepted by
    `checkWellFormed` with any certificate satisfies conditions 1 to 3. -/
theorem checkWellFormed_sound {c : Certificate} (h : checkWellFormed g ν c = true) :
    WellFormed g ν := by
  have each : ∀ n b, g.rules[n]? = some b →
      (!nullableB ν c.nullable b || c.nullable.contains n) = true ∧
      refsOkB g.rules.size b = true ∧ repOkB ν c.nullable b = true ∧
      (firstCallsB ν c.nullable b).all (fun m => c.rank.getD m 0 < c.rank.getD n 0) = true := by
    intro n b hb
    have := forallRules_spec h hb
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hcl : ∀ n b, g.rules[n]? = some b → nullableB ν c.nullable b = true →
      c.nullable.contains n = true := by
    intro n b hb hn
    have := (each n b hb).1
    simpa [hn] using this
  refine ⟨fun n b hb => refsOkB_sound (each n b hb).2.1, ⟨fun m => c.rank.getD m 0, ?_⟩,
    fun n b hb => repOkB_sound hcl (each n b hb).2.2.1⟩
  rintro n m ⟨b, hb, hf⟩
  have := List.all_eq_true.mp (each n b hb).2.2.2 m (firstCallsB_sound hcl hf)
  simpa using this

/-- The ranks of a certificate accepted by `checkWellFormed` decrease along every left call
    (sec-grammar-notation-well-formedness condition 2), so they can serve as the ranking of
    `interp_fuelBound`. -/
theorem checkWellFormed_rank {c : Certificate} (h : checkWellFormed g ν c = true) :
    ∀ n m, LeftCall g ν n m → c.rank.getD m 0 < c.rank.getD n 0 := by
  have each : ∀ n b, g.rules[n]? = some b →
      (!nullableB ν c.nullable b || c.nullable.contains n) = true ∧
      (firstCallsB ν c.nullable b).all (fun m => c.rank.getD m 0 < c.rank.getD n 0) = true := by
    intro n b hb
    have := forallRules_spec h hb
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.2⟩
  have hcl : ∀ n b, g.rules[n]? = some b → nullableB ν c.nullable b = true →
      c.nullable.contains n = true := by
    intro n b hb hn
    have := (each n b hb).1
    simpa [hn] using this
  rintro n m ⟨b, hb, hf⟩
  have := List.all_eq_true.mp (each n b hb).2 m (firstCallsB_sound hcl hf)
  simpa using this

/-- Soundness of a step of the checker of the well-formedness conditions (sec-grammar-notation-well-formedness). -/
theorem refsB_sound {e : Expr} {n : Nat} (h : n ∈ refsB e) : Refers e n := by
  induction e with
  | ref k => simp [refsB] at h; subst h; exact .ref
  | capture _ e ih => exact .capture (ih h)
  | opt e ih => exact .opt (ih h)
  | star e ih => exact .star (ih h)
  | plus e ih => exact .plus (ih h)
  | and e ih => exact .and (ih h)
  | not e ih => exact .not (ih h)
  | seq a b iha ihb =>
    simp only [refsB, List.mem_append] at h
    rcases h with h | h
    · exact .seqL (iha h)
    · exact .seqR (ihb h)
  | choice a b iha ihb =>
    simp only [refsB, List.mem_append] at h
    rcases h with h | h
    · exact .choiceL (iha h)
    · exact .choiceR (ihb h)
  | lit | cls | any | ext | backref => simp [refsB] at h

/-- **Soundness of the reachability check** (sec-grammar-notation-well-formedness condition 4). -/
theorem checkReachable_sound {s : Nat} {c : Certificate} (h : checkReachable g s c = true) :
    ∀ n, n < g.rules.size → Reachable g s n := by
  suffices ∀ d n, c.depth.getD n 0 = d → n < g.rules.size → Reachable g s n by
    intro n hn; exact this _ n rfl hn
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih n hd hn
  have hb : g.rules[n]? = some g.rules[n] := by simp [hn]
  have := forallRules_spec h hb
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with rfl | this
  · exact .start
  · split at this
    · rename_i b hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
      have hpn := lt_of_getElem? hp
      exact .step (ih _ (hd ▸ this.2) _ rfl hpn) hp (refsB_sound this.1)
    · simp at this

end

end SvelteSyntax
