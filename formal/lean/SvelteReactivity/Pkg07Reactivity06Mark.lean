/-
  Annex D.1, package 07-reactivity-06: MarkReactions as a recursion over the [[Reactions]] lists.

  `markRx` is the algorithm of sec-markreactions: for each element of the [[Reactions]] list of a
  signal, it marks it, schedules it if it is an effect, and goes on with the lists of the deriveds. It
  reads no list of dependencies, so it would mark a reaction left behind in a list. When the lists are
  the recorded dependencies (`Tidy`) and the state satisfies the invariants of the deriveds, it gives
  the statuses of the closed form `mark` and schedules the same effects (`markRx_eq`). With `Tidy` in
  every reachable state (`Pkg07Reactivity06Path`), a change of a signal invalidates exactly the reactions
  that depend on it (reactivity.get.tracks).

  Clause references: sec-markreactions, sec-scheduleeffect, sec-internalset.
-/
import SvelteReactivity.Pkg07Reactivity06Check

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- What MarkReactions changes: the [[Status]] of the deriveds and of the effects, and [[Scheduled]]. -/
structure MSt where
  dst : Nat → Status
  est : Nat → Status
  sch : List Nat

/-- "If r.[[Status]] is not dirty, set r.[[Status]] to status" (steps 1.c.i of sec-markreactions and 5 of
  sec-scheduleeffect). -/
def raise (old status : Status) : Status := if old = .dirty then .dirty else status

/-- MarkReactions(signal, status, user) (sec-markreactions) for the [[Reactions]] lists `rx` and the
  ActiveEffect `act`; the first argument bounds the depth of the recursion. -/
def markRx (rx : Sig → List Rx) (act : Option Nat) : Nat → Sig → Status → MSt → MSt
  | 0, _, _, m => m
  | n + 1, s, status, m => (rx s).foldl (fun m r => match r with
      | .der k => markRx rx act n (.der k) .maybeDirty { m with dst := fset m.dst k (raise (m.dst k) status) }
      | .eff e => if act = some e ∨ m.est e = .dirty then m else
          { m with est := fset m.est e status, sch := m.sch ++ [e] }) m

/-- `r` is reached from `s` through the lists `rx` by a path of at most `n` steps. -/
inductive RReach (rx : Sig → List Rx) : Nat → Sig → Rx → Prop
  | here {n : Nat} {s : Sig} {r : Rx} : r ∈ rx s → RReach rx (n + 1) s r
  | step {n k : Nat} {s : Sig} {r : Rx} : Rx.der k ∈ rx s → RReach rx n (.der k) r → RReach rx (n + 1) s r

theorem RReach.mono {rx : Sig → List Rx} {n : Nat} {s : Sig} {r : Rx} (h : RReach rx n s r) :
    ∀ {m}, n ≤ m → RReach rx m s r := by
  induction h with
  | here h => intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact .here h
  | step h _ ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact .step h (ih (by omega))

theorem RReach.snoc {rx : Sig → List Rx} {n k : Nat} {s : Sig} {r0 r : Rx} (h : RReach rx n s r0) (e : r0 = .der k)
    (hr : r ∈ rx (.der k)) : RReach rx (n + 1) s r := by
  induction h with
  | here h => subst e; exact .step h (.here hr)
  | step h _ ih => exact .step h (ih e)

/-- What marking the reactions `L` with `status`, each followed to depth `n`, does. -/
structure Marked (rx : Sig → List Rx) (act : Option Nat) (n : Nat) (L : List Rx) (status : Status) (m m' : MSt) : Prop where
  dDirty : ∀ k, m'.dst k = .dirty ↔ m.dst k = .dirty ∨ (status = .dirty ∧ Rx.der k ∈ L)
  dClean : ∀ k, m'.dst k = .clean ↔ m.dst k = .clean ∧
    ¬ (Rx.der k ∈ L ∨ ∃ j, Rx.der j ∈ L ∧ RReach rx n (.der j) (.der k))
  eDirty : ∀ e, m'.est e = .dirty ↔ m.est e = .dirty ∨ (status = .dirty ∧ act ≠ some e ∧ Rx.eff e ∈ L)
  eClean : ∀ e, m'.est e = .clean ↔ m.est e = .clean ∧
    ¬ (act ≠ some e ∧ (Rx.eff e ∈ L ∨ ∃ j, Rx.der j ∈ L ∧ RReach rx n (.der j) (.eff e)))
  sch : ∀ e, e ∈ m'.sch ↔ e ∈ m.sch ∨ (m.est e ≠ .dirty ∧ act ≠ some e ∧
    (Rx.eff e ∈ L ∨ ∃ j, Rx.der j ∈ L ∧ RReach rx n (.der j) (.eff e)))

theorem raise_dirty {o s : Status} : raise o s = .dirty ↔ o = .dirty ∨ s = .dirty := by
  cases o <;> cases s <;> simp [raise]

theorem raise_clean {o s : Status} (hs : s ≠ .clean) : raise o s ≠ .clean := by
  cases o <;> cases s <;> simp_all [raise]

/-- MarkReactions marks and schedules what it reaches (sec-markreactions). -/
theorem markRx_marked (rx : Sig → List Rx) (act : Option Nat) : ∀ (n : Nat) (s : Sig) (status : Status) (m : MSt),
    status ≠ .clean → Marked rx act n (rx s) status m (markRx rx act (n + 1) s status m) := by
  intro n
  induction n with
  | zero =>
    intro s status m hs
    simp only [markRx]
    generalize rx s = L
    induction L generalizing m with
    | nil => exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    | cons r L ih =>
      simp only [List.foldl_cons]
      have none : ∀ j r', ¬ RReach rx 0 (.der j) r' := fun j r' h => by cases h
      cases r with
      | der k =>
        have h := ih { m with dst := fset m.dst k (raise (m.dst k) status) }
        refine ⟨fun x => ?_, fun x => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
        · rw [h.dDirty]; dsimp only; rw [fset_apply]
          by_cases hx : x = k
          · subst hx; simp [raise_dirty]; grind
          · simp [hx]
        · rw [h.dClean]; dsimp only; rw [fset_apply]
          by_cases hx : x = k
          · subst hx; simp [raise_clean hs]
          · simp [hx, none]
        · rw [h.eDirty]; simp
        · rw [h.eClean]; simp [none]
        · rw [h.sch]; simp [none]
      | eff f =>
        dsimp only
        split
        · rename_i hc
          have h := ih m
          refine ⟨fun x => ?_, fun x => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
          · rw [h.dDirty]; simp
          · rw [h.dClean]; simp [none]
          · rw [h.eDirty]; by_cases he : e = f
            · subst he; rcases hc with hc | hc <;> simp [hc]
            · simp [he]
          · rw [h.eClean]; by_cases he : e = f
            · subst he; rcases hc with hc | hc <;> simp [hc]
            · simp [he, none]
          · rw [h.sch]; by_cases he : e = f
            · subst he; rcases hc with hc | hc <;> simp [hc]
            · simp [he, none]
        · rename_i hc
          rw [not_or] at hc
          have h := ih { m with est := fset m.est f status, sch := m.sch ++ [f] }
          refine ⟨fun x => ?_, fun x => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
          · rw [h.dDirty]; simp
          · rw [h.dClean]; simp [none]
          · rw [h.eDirty]; dsimp only; rw [fset_apply]; by_cases he : e = f
            · subst he; simp [hc]; grind
            · simp [he]
          · rw [h.eClean]; dsimp only; rw [fset_apply]; by_cases he : e = f
            · subst he; simp [hc, hs]
            · simp [he, none]
          · rw [h.sch]; dsimp only; rw [fset_apply]; by_cases he : e = f
            · subst he; simp [hc]
            · simp [he, none]
  | succ n ihn =>
    intro s status m hs
    rw [markRx]
    generalize rx s = L
    induction L generalizing m with
    | nil => exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    | cons r L ih =>
      simp only [List.foldl_cons]
      -- one more step of a path
      have unf : ∀ j r', RReach rx (n + 1) (.der j) r' ↔
          (r' ∈ rx (.der j) ∨ ∃ i, Rx.der i ∈ rx (.der j) ∧ RReach rx n (.der i) r') := by
        intro j r'
        constructor
        · intro h; cases h with
          | here h => exact Or.inl h
          | step h1 h2 => exact Or.inr ⟨_, h1, h2⟩
        · rintro (h | ⟨i, h1, h2⟩)
          · exact .here h
          · exact .step h1 h2
      cases r with
      | der k =>
        dsimp only
        have h0 := ihn (.der k) .maybeDirty { m with dst := fset m.dst k (raise (m.dst k) status) } (by simp)
        generalize markRx rx act (n + 1) (.der k) .maybeDirty { m with dst := fset m.dst k (raise (m.dst k) status) } = m1 at h0
        have h := ih m1
        have ex : ∀ r', (∃ j, (Rx.der j = Rx.der k ∨ Rx.der j ∈ L) ∧ RReach rx (n + 1) (.der j) r') ↔
            (r' ∈ rx (.der k) ∨ ∃ i, Rx.der i ∈ rx (.der k) ∧ RReach rx n (.der i) r') ∨
              ∃ j, Rx.der j ∈ L ∧ RReach rx (n + 1) (.der j) r' := by
          intro r'
          rw [← unf]
          constructor
          · rintro ⟨j, h1 | h1, h2⟩
            · cases h1; exact Or.inl h2
            · exact Or.inr ⟨j, h1, h2⟩
          · rintro (h1 | ⟨j, h1, h2⟩)
            · exact ⟨k, Or.inl rfl, h1⟩
            · exact ⟨j, Or.inr h1, h2⟩
        refine ⟨fun x => ?_, fun x => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
        · rw [h.dDirty, h0.dDirty]; dsimp only; rw [fset_apply]
          by_cases hx : x = k
          · subst hx; simp [raise_dirty]; grind
          · simp [hx]
        · rw [h.dClean, h0.dClean]; dsimp only; rw [fset_apply]
          simp only [List.mem_cons, ex]
          by_cases hx : x = k
          · subst hx; simp [raise_clean hs]
          · simp only [Rx.der.injEq, hx, false_or]; grind
        · rw [h.eDirty, h0.eDirty]; simp
        · rw [h.eClean, h0.eClean]; simp only [List.mem_cons, ex, reduceCtorEq, false_or]; grind
        · have hd := h0.eDirty e
          rw [h.sch, h0.sch]; simp only [List.mem_cons, ex, reduceCtorEq, false_or, false_and, or_false] at hd ⊢; grind
      | eff f =>
        have ex : ∀ r', (∃ j, (Rx.der j = Rx.eff f ∨ Rx.der j ∈ L) ∧ RReach rx (n + 1) (.der j) r') ↔
              ∃ j, Rx.der j ∈ L ∧ RReach rx (n + 1) (.der j) r' := by simp
        dsimp only
        split
        · rename_i hc
          have h := ih m
          refine ⟨fun x => ?_, fun x => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
          · rw [h.dDirty]; simp
          · rw [h.dClean]; simp only [List.mem_cons, reduceCtorEq, false_or]
          · rw [h.eDirty]; by_cases he : e = f
            · subst he; rcases hc with hc | hc <;> simp [hc]
            · simp [he]
          · rw [h.eClean]; simp only [List.mem_cons, ex]; by_cases he : e = f
            · subst he; rcases hc with hc | hc <;> simp [hc]
            · simp [he]
          · rw [h.sch]; simp only [List.mem_cons, ex]; by_cases he : e = f
            · subst he; rcases hc with hc | hc <;> simp [hc]
            · simp [he]
        · rename_i hc
          rw [not_or] at hc
          have h := ih { m with est := fset m.est f status, sch := m.sch ++ [f] }
          refine ⟨fun x => ?_, fun x => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
          · rw [h.dDirty]; simp
          · rw [h.dClean]; simp only [List.mem_cons, reduceCtorEq, false_or]
          · rw [h.eDirty]; dsimp only; rw [fset_apply]; by_cases he : e = f
            · subst he; simp [hc]; grind
            · simp [he]
          · rw [h.eClean]; simp only [List.mem_cons, ex]; rw [fset_apply]; by_cases he : e = f
            · subst he; simp [hc, hs]
            · simp [he]
          · rw [h.sch]; simp only [List.mem_cons, ex]; rw [fset_apply]; by_cases he : e = f
            · subst he; simp [hc]
            · simp [he]

/-! ### The closed form -/

theorem Status.ext' {a b : Status} (h1 : a = .dirty ↔ b = .dirty) (h2 : a = .clean ↔ b = .clean) : a = b := by
  cases a <;> cases b <;> simp_all

theorem markStatus_dirty_iff {a b : Bool} {o : Status} :
    markStatus a b o = .dirty ↔ o = .dirty ∨ (a = true ∧ b = true) := by
  cases a <;> cases b <;> cases o <;> simp [markStatus]

theorem markStatus_clean_iff {a b : Bool} {o : Status} :
    markStatus a b o = .clean ↔ o = .clean ∧ a = false := by
  cases a <;> cases b <;> cases o <;> simp [markStatus]

/-- The edges of the effects of the machine: effect `e` exists and has recorded `s`
  (sec-commitdependencies). -/
def EdgeE (st : St V) (e : Nat) (s : Sig) : Prop := st.dead e = false ∧ s ∈ sigs (st.effDeps e)

/-- The first edge of a path (`Reach` has the last one first). -/
theorem Reach.cons {ds : DSt V} (ht : Topo ds) {s : Sig} {j k : Nat} (hm : Rx.der j ∈ ds.rx s)
    (hs : s ∈ sigs (ds.deps j)) (h : Reach ds (.der j) k) : Reach ds s k := by
  obtain ⟨d0, hd0, hs0⟩ := List.mem_map.mp hs
  have h0 : Reach ds s j := .direct hd0 (by rw [hs0]; exact hm) hs0
  induction h with
  | direct hd hr he => exact .trans hd hr he (ht _ _ hd _ he) h0
  | trans hd hr he hj _ ih => exact .trans hd hr he hj ih

theorem rreach_of_reach {ds : DSt V} {s : Sig} {k : Nat} (h : Reach ds s k) : RReach ds.rx (k + 1) s (.der k) := by
  induction h with
  | direct _ hr he => rw [he] at hr; exact .here hr
  | trans _ hr he hj _ ih => rw [he] at hr; exact (RReach.snoc ih rfl hr).mono (by omega)

section
variable {g : Graph V} {st : St V} (ht : Topo st.ds) (hx : Ex (EdgeE st) None2 st.ds)
include ht hx

/-- Through lists that are the recorded dependencies, MarkReactions reaches a derived exactly when it
  depends on the signal, and an effect likewise. -/
theorem reach_of_rreach {n : Nat} {s : Sig} {r : Rx} (h : RReach st.ds.rx n s r) :
    (∀ k, r = .der k → Reach st.ds s k) ∧ (∀ e, r = .eff e → affEff st s e = true) := by
  induction h with
  | @here n s r h =>
    refine ⟨fun k hk => ?_, fun e he => ?_⟩
    · subst hk
      obtain ⟨d, hd, hds⟩ := List.mem_map.mp ((hx s _ h).resolve_right id).2
      exact .direct hd (by rw [hds]; exact h) hds
    · subst he
      obtain ⟨d, hd, hds⟩ := List.mem_map.mp ((hx s _ h).resolve_right id).2
      simp only [affEff, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨d, hd, by rw [hds]; exact h, Or.inl hds⟩
  | @step n j s r h _ ih =>
    have hs := ((hx s _ h).resolve_right id).2
    refine ⟨fun k hk => Reach.cons ht h hs (ih.1 k hk), fun e he => ?_⟩
    have := ih.2 e he
    simp only [affEff, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
    obtain ⟨d, hd, h1, h2⟩ := this
    refine ⟨d, hd, h1, Or.inr ?_⟩
    obtain ⟨d0, hd0, hs0⟩ := List.mem_map.mp hs
    have hj : Reach st.ds s j := .direct hd0 (by rw [hs0]; exact h) hs0
    rcases h2 with h2 | h2
    · rw [h2]; exact affDer_of_reach hj
    · split at h2
      · exact affDer_of_reach (Reach.cons ht h hs (reach_of_affDer h2))
      · cases h2

theorem rreach_of_affEff {B : Nat} (hB : ∀ k, st.ds.conn k = true → k < B) {s : Sig} {e : Nat}
    (h : affEff st s e = true) : RReach st.ds.rx (B + 1) s (.eff e) := by
  simp only [affEff, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, _, h1, h2⟩ := h
  rcases h2 with h2 | h2
  · rw [h2] at h1; exact .here h1
  · split at h2
    · rename_i j hj
      have hr := reach_of_affDer h2
      have hjB : j < B := by
        cases hr with
        | direct _ hm _ => exact hB j ((hx _ _ hm).resolve_right id).1
        | trans _ hm _ _ _ => exact hB j ((hx _ _ hm).resolve_right id).1
      rw [hj] at h1
      exact (RReach.snoc (rreach_of_reach hr) rfl h1).mono (by omega)
    · cases h2

end

/-- MarkReactions(s, dirty, user) (sec-markreactions) on the machine, by the recursion `markRx` with
  depth `n`. -/
def markR (act : Option Nat) (n : Nat) (st : St V) (s : Sig) : St V :=
  let m := markRx st.ds.rx act n s .dirty ⟨st.ds.status, st.effStatus, st.sched⟩
  { st with ds := { st.ds with status := m.dst }, effStatus := m.est, sched := m.sch }

/-- **The recursion over the [[Reactions]] lists gives the closed form** (sec-markreactions), once its
  depth exceeds the numbers of the connected deriveds: the same statuses, and the same effects
  scheduled. -/
theorem markR_eq (g : Graph V) {st : St V} (hb : Topo st.ds) (ht : Tidy g (EdgeE st) st.ds)
    (hn : ∀ e, g.nEff ≤ e → st.dead e = true) (s : Sig) :
    ∃ N, ∀ n, N ≤ n →
      (∀ act k, (markR act n st s).ds.status k = (mark g st s).ds.status k) ∧
      (∀ act e, (markR act n st s).effStatus e =
        if act = some e then st.effStatus e else (mark g st s).effStatus e) ∧
      (∀ act e, e ∈ (markR act n st s).sched ↔
        if act = some e then e ∈ st.sched else e ∈ (mark g st s).sched) := by
  obtain ⟨B, hB⟩ := ht.bound
  refine ⟨B + 2, fun n hle => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- what the recursion reaches
  have hd : ∀ k, (Rx.der k ∈ st.ds.rx s ∨ ∃ j, Rx.der j ∈ st.ds.rx s ∧ RReach st.ds.rx n (.der j) (.der k)) ↔
      affDer st.ds s k = true := by
    intro k
    have h1 : (Rx.der k ∈ st.ds.rx s ∨ ∃ j, Rx.der j ∈ st.ds.rx s ∧ RReach st.ds.rx n (.der j) (.der k)) ↔
        RReach st.ds.rx (n + 1) s (.der k) :=
      ⟨fun h => h.elim .here (fun ⟨j, a, b⟩ => .step a b), fun h => by
        cases h with
        | here h => exact Or.inl h
        | step a b => exact Or.inr ⟨_, a, b⟩⟩
    rw [h1]
    refine ⟨fun h => affDer_of_reach ((reach_of_rreach hb ht.ex h).1 k rfl), fun h => ?_⟩
    have hr := reach_of_affDer h
    have hk : k < B := by
      cases hr with
      | direct _ hm _ => exact hB k ((ht.ex _ _ hm).resolve_right id).1
      | trans _ hm _ _ _ => exact hB k ((ht.ex _ _ hm).resolve_right id).1
    exact (rreach_of_reach hr).mono (by omega)
  have he : ∀ e, (Rx.eff e ∈ st.ds.rx s ∨ ∃ j, Rx.der j ∈ st.ds.rx s ∧ RReach st.ds.rx n (.der j) (.eff e)) ↔
      affEff st s e = true := by
    intro e
    have h1 : (Rx.eff e ∈ st.ds.rx s ∨ ∃ j, Rx.der j ∈ st.ds.rx s ∧ RReach st.ds.rx n (.der j) (.eff e)) ↔
        RReach st.ds.rx (n + 1) s (.eff e) :=
      ⟨fun h => h.elim .here (fun ⟨j, a, b⟩ => .step a b), fun h => by
        cases h with
        | here h => exact Or.inl h
        | step a b => exact Or.inr ⟨_, a, b⟩⟩
    rw [h1]
    exact ⟨fun h => (reach_of_rreach hb ht.ex h).2 e rfl, fun h => (rreach_of_affEff hb ht.ex hB h).mono (by omega)⟩
  -- the elements of the list of `s` are its direct dependents
  have dd : ∀ k, directDer st.ds s k = true ↔ Rx.der k ∈ st.ds.rx s := by
    intro k
    simp only [directDer, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨_, _, _, h⟩ => h, fun h => ?_⟩
    obtain ⟨d, hd, hds⟩ := List.mem_map.mp ((ht.ex s _ h).resolve_right id).2
    exact ⟨d, hd, hds, h⟩
  have de : ∀ e, directEff st s e = true ↔ Rx.eff e ∈ st.ds.rx s := by
    intro e
    simp only [directEff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨_, _, _, h⟩ => h, fun h => ?_⟩
    obtain ⟨d, hd, hds⟩ := List.mem_map.mp ((ht.ex s _ h).resolve_right id).2
    exact ⟨d, hd, hds, h⟩
  -- an effect that is reached exists
  have hlt : ∀ e, affEff st s e = true → e < g.nEff := by
    intro e h
    simp only [affEff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, _, h1, _⟩ := h
    have hdd := ((ht.ex _ _ h1).resolve_right id).1
    rcases Nat.lt_or_ge e g.nEff with h | h
    · exact h
    · rw [hn e h] at hdd; cases hdd
  have M := fun act => markRx_marked st.ds.rx act n s .dirty ⟨st.ds.status, st.effStatus, st.sched⟩ (by simp)
  refine ⟨fun act k => ?_, fun act e => ?_, fun act e => ?_⟩
  · show (markRx st.ds.rx act (n + 1) s .dirty ⟨st.ds.status, st.effStatus, st.sched⟩).dst k =
      markStatus (affDer st.ds s k) (directDer st.ds s k) (st.ds.status k)
    have a1 := (M act).dDirty k
    have a2 := (M act).dClean k
    rw [hd] at a2
    have hda : directDer st.ds s k = true → affDer st.ds s k = true := fun h => (hd k).mp (Or.inl ((dd k).mp h))
    refine Status.ext' ?_ ?_
    · rw [a1, markStatus_dirty_iff, ← dd]; grind
    · rw [a2, markStatus_clean_iff]; grind
  · show (markRx st.ds.rx act (n + 1) s .dirty ⟨st.ds.status, st.effStatus, st.sched⟩).est e =
      if act = some e then st.effStatus e else
        if e < g.nEff then markStatus (affEff st s e) (directEff st s e) (st.effStatus e) else st.effStatus e
    have a1 := (M act).eDirty e
    have a2 := (M act).eClean e
    rw [he] at a2
    have hda : directEff st s e = true → affEff st s e = true := fun h => (he e).mp (Or.inl ((de e).mp h))
    have hl := hlt e
    have m1 := @markStatus_dirty_iff (affEff st s e) (directEff st s e) (st.effStatus e)
    have m2 := @markStatus_clean_iff (affEff st s e) (directEff st s e) (st.effStatus e)
    have d1 := de e
    split
    · refine Status.ext' ?_ ?_ <;> grind
    · split <;> refine Status.ext' ?_ ?_ <;> grind
  · show e ∈ (markRx st.ds.rx act (n + 1) s .dirty ⟨st.ds.status, st.effStatus, st.sched⟩).sch ↔
      if act = some e then e ∈ st.sched else e ∈ st.sched ++ (List.range g.nEff).filter
        (fun e => affEff st s e && decide (st.effStatus e ≠ .dirty))
    have a1 := (M act).sch e
    rw [he] at a1
    have hl := hlt e
    rw [a1]
    simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    split <;> grind

/-- InternalSet(source, value, user) (sec-internalset) with the recursion `markR`; `act` is the
  ActiveEffect, over which MarkReactions passes. -/
def setR (g : Graph V) (act : Option Nat) (n : Nat) (st : St V) (i : Nat) (v : V) : St V :=
  if g.srcEquals i v (st.src.val i) = true then st else markR act n (bump st i v) (.src i)

theorem Topo.of_good {g : Graph V} {σ : Src V} {ds : DSt V} (h : Good g σ ds) : Topo ds := h.below

/-- **Set follows the [[Reactions]] lists** (sec-markreactions): a write outside a run, or in the run of
  effect `e`, by the recursive algorithm, gives the statuses that `set`, or `setBy`, gives, and schedules
  the same effects. -/
theorem setR_eq (g : Graph V) {st : St V} (hb : Topo st.ds) (ht : Tidy g (EdgeE st) st.ds)
    (hn : ∀ e, g.nEff ≤ e → st.dead e = true) (i : Nat) (v : V) :
    ∃ N, ∀ n, N ≤ n →
      ((∀ k, (setR g none n st i v).ds.status k = (set g st i v).ds.status k) ∧
        (∀ e, (setR g none n st i v).effStatus e = (set g st i v).effStatus e) ∧
        ∀ e, e ∈ (setR g none n st i v).sched ↔ e ∈ (set g st i v).sched) ∧
      ∀ x, (∀ k, (setR g (some x) n st i v).ds.status k = (setBy g x st i v).ds.status k) ∧
        (∀ e, (setR g (some x) n st i v).effStatus e = (setBy g x st i v).effStatus e) ∧
        ∀ e, e ∈ (setR g (some x) n st i v).sched ↔ e ∈ (setBy g x st i v).sched := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · refine ⟨0, fun n _ => ?_⟩
    simp only [setR, hv, ite_true, set_eq_self g st i v hv, setBy_self g _ st i v hv]
    simp
  · obtain ⟨N, hN⟩ := markR_eq g (st := bump st i v) hb (ht.same rfl rfl rfl) hn (.src i)
    refine ⟨N, fun n hle => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hle
    have hR : ∀ a, setR g a n st i v = markR a n (bump st i v) (.src i) := fun _ => ite_eq_right hv
    simp only [hR]
    refine ⟨⟨fun k => ?_, fun e => ?_, fun e => ?_⟩, fun x => ⟨fun k => ?_, fun e => ?_, fun e => ?_⟩⟩
    · rw [h1, set_ne g st i v hv]
    · rw [h2, set_ne g st i v hv]; simp
    · rw [h3, set_ne g st i v hv]; simp
    · rw [h1]; show _ = (set g st i v).ds.status k; rw [set_ne g st i v hv]
    · rw [h2]
      by_cases hx : e = x
      · subst hx; simp [setBy_status]
      · rw [setBy_status_ne g hx, set_ne g st i v hv]; simp [Ne.symm hx]
    · rw [h3, mem_setBy_sched, set_ne g st i v hv]
      by_cases hx : e = x
      · subst hx; simp [mark]; grind
      · simp [Ne.symm hx, hx]

end SvelteReactivity.Pkg07Reactivity06
