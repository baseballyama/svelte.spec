/-
  Annex D.6 (SvelteRender), components: lemmas on one instance script (sec-instantiatecomponent
  step 4.a): the map of the instance after its script (`runScript_map`), what a context-reading
  statement returns (`runScript_read`), and the positions of its events and deferred effects.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.ComponentsMaps

namespace SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K]

/-- The position of a user effect: its instance and statement (sec-createusereffect, the order of
    lifecycle.onmount.order). -/
def upos (u : Path × Nat × UKind × Bool) : Path × Nat := (u.1, u.2.1)

theorem inherit_cons (o : Option (CMap K V)) (ch : List (Option (CMap K V))) :
    inherit (o :: ch) = ctxMap (inherit ch) o := by
  cases o <;> rfl

theorem setsOf_cons (s : Stmt K V) (ss : List (Stmt K V)) :
    setsOf (s :: ss) = setsOf [s] ++ setsOf ss := by
  cases s <;> rfl

theorem usersL_append (xs ys : List (Eff K V)) : usersL (xs ++ ys) = usersL xs ++ usersL ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [usersL, ih]

theorem tdL_append (xs ys : List (Eff K V)) : tdL (xs ++ ys) = tdL xs ++ tdL ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [tdL, ih]

theorem eraseL_append (xs ys : List (Eff K V)) : eraseL (xs ++ ys) = eraseL xs ++ eraseL ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [eraseL, ih]

theorem updL_append (σ' : Nat → Option Nat) (xs ys : List (Eff K V)) :
    updL σ' (xs ++ ys) = ((updL σ' xs).1 ++ (updL σ' ys).1, (updL σ' xs).2 ++ (updL σ' ys).2) := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [updL, ih]

theorem flushL_append (xs ys : List (Eff K V)) :
    flushL (xs ++ ys) = ((flushL xs).1 ++ (flushL ys).1, (flushL xs).2 ++ (flushL ys).2) := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [flushL, ih]

/-! ## One statement -/

theorem stepStmt_map (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) :
    ctxMap inh (stepStmt c inh r own s).1 = applySets (setsOf [s]) (ctxMap inh own) := by
  cases s <;> rfl

theorem stepStmt_ev (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) : ∀ e ∈ (stepStmt c inh r own s).2.1, e.pos = (c, r) := by
  cases s <;> simp [stepStmt, Ev.pos]

theorem stepStmt_ev_len (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) : (stepStmt c inh r own s).2.1.length ≤ 1 := by
  cases s <;> simp [stepStmt]

theorem stepStmt_users (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) :
    ∀ u ∈ usersL (stepStmt c inh r own s).2.2, u.1 = c ∧ u.2.1 = r ∧ u.2.2.2 = false := by
  cases s <;> simp [stepStmt, usersL, usersE]

theorem stepStmt_users_len (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) : (usersL (stepStmt c inh r own s).2.2).length ≤ 1 := by
  cases s <;> simp [stepStmt, usersL, usersE]

theorem stepStmt_read (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) :
    ∀ e ∈ (stepStmt c inh r own s).2.1, e.isRead = true →
      readEv c r (ctxMap inh own) s = some e := by
  cases s <;> simp [stepStmt, readEv, Ev.isRead]

theorem stepStmt_erase (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V))
    (s : Stmt K V) : eraseL (stepStmt c inh r own s).2.2 = (stepStmt c inh r own s).2.2 := by
  cases s <;> rfl

/-! ## A script -/

/-- The map of an instance after its script (sec-getcontextmap, sec-setcontext): the map it
    started with (or the inherited one) with the script's `setContext` calls applied in order. -/
theorem runScript_map (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)),
      ctxMap inh (runScript c inh r own S).1 = applySets (setsOf S) (ctxMap inh own) := by
  induction S with
  | nil => intro r own; rfl
  | cons s ss ih =>
    intro r own
    simp only [runScript]
    rw [ih, stepStmt_map, setsOf_cons s ss, applySets_append]

/-- What a context-reading statement of a script returns (sec-getcontext, sec-hascontext,
    sec-getallcontexts, context.set.own-component): statement `j` reads the map with the
    `setContext` calls of the statements before it applied. -/
theorem runScript_read (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)) (e : Ev K V), e ∈ (runScript c inh r own S).2.1 →
      e.isRead = true → ∃ j s, S[j]? = some s ∧
        readEv c (r + j) (applySets (setsOf (S.take j)) (ctxMap inh own)) s = some e := by
  induction S with
  | nil => intro r own e he; simp [runScript] at he
  | cons s ss ih =>
    intro r own e he hr
    simp only [runScript, List.mem_append] at he
    rcases he with he | he
    · exact ⟨0, s, rfl, by simpa [setsOf, applySets] using stepStmt_read c inh r own s e he hr⟩
    · obtain ⟨j, s', hj, hrd⟩ := ih (r + 1) _ e he hr
      refine ⟨j + 1, s', by simpa using hj, ?_⟩
      rw [stepStmt_map] at hrd
      rw [List.take_succ_cons, setsOf_cons s, applySets_append]
      rw [show r + (j + 1) = r + 1 + j by omega]
      exact hrd

theorem runScript_pos (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)), ∀ e ∈ (runScript c inh r own S).2.1,
      e.pos.1 = c ∧ r ≤ e.pos.2 := by
  induction S with
  | nil => intro r own e he; simp [runScript] at he
  | cons s ss ih =>
    intro r own e he
    simp only [runScript, List.mem_append] at he
    rcases he with he | he
    · rw [stepStmt_ev c inh r own s e he]; simp
    · have := ih (r + 1) _ e he; exact ⟨this.1, by omega⟩

theorem runScript_pw (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)),
      (runScript c inh r own S).2.1.Pairwise (fun a b => a.pos.2 < b.pos.2) := by
  induction S with
  | nil => intro r own; simp [runScript]
  | cons s ss ih =>
    intro r own
    simp only [runScript]
    rw [List.pairwise_append]
    refine ⟨?_, ih _ _, fun a ha b hb => ?_⟩
    · have hl := stepStmt_ev_len c inh r own s
      match h : (stepStmt c inh r own s).2.1, hl with
      | [], _ => simp
      | [_], _ => simp
    · rw [stepStmt_ev c inh r own s a ha]
      have := runScript_pos c inh ss (r + 1) _ b hb
      simp; omega

theorem runScript_users (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)), ∀ u ∈ usersL (runScript c inh r own S).2.2,
      u.1 = c ∧ r ≤ u.2.1 ∧ u.2.2.2 = false := by
  induction S with
  | nil => intro r own u hu; simp [runScript, usersL] at hu
  | cons s ss ih =>
    intro r own u hu
    simp only [runScript, usersL_append, List.mem_append] at hu
    rcases hu with hu | hu
    · have := stepStmt_users c inh r own s u hu; exact ⟨this.1, by omega, this.2.2⟩
    · have := ih (r + 1) _ u hu; exact ⟨this.1, by omega, this.2.2⟩

theorem runScript_users_pw (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)),
      (usersL (runScript c inh r own S).2.2).Pairwise (fun a b => a.2.1 < b.2.1) := by
  induction S with
  | nil => intro r own; simp [runScript, usersL]
  | cons s ss ih =>
    intro r own
    simp only [runScript, usersL_append]
    rw [List.pairwise_append]
    refine ⟨?_, ih _ _, fun a ha b hb => ?_⟩
    · have hl := stepStmt_users_len c inh r own s
      match h : usersL (stepStmt c inh r own s).2.2, hl with
      | [], _ => simp
      | [_], _ => simp
    · have h1 := stepStmt_users c inh r own s a ha
      have h2 := runScript_users c inh ss (r + 1) _ b hb
      omega

theorem runScript_erase (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)),
      eraseL (runScript c inh r own S).2.2 = (runScript c inh r own S).2.2 := by
  induction S with
  | nil => intro r own; rfl
  | cons s ss ih =>
    intro r own
    simp only [runScript, eraseL_append, ih, stepStmt_erase]

/-- A script logs no run of a user effect and no teardown: user effects are deferred
    (sec-createusereffect step 3, component.mount.effects-deferred). -/
theorem runScript_no_run (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)), ∀ e ∈ (runScript c inh r own S).2.1,
      (∀ c' r', e ≠ .run c' r') ∧ (∀ c' r', e ≠ .teardown c' r') := by
  induction S with
  | nil => intro r own e he; simp [runScript] at he
  | cons s ss ih =>
    intro r own e he
    simp only [runScript, List.mem_append] at he
    rcases he with he | he
    · cases s <;> simp [stepStmt] at he <;> subst he <;> simp
    · exact ih _ _ e he

end SvelteRender.Comp
