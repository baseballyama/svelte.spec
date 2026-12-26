/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: one run of a block effect.

  * `Le`: a later state of the signals; `MemoOk`: an earlier evaluation is what the expression would give
    now unless a signal that it read has changed. Both are kept by every operation (`Store.set_le`).
  * `chain_sel`, `chain_evs`, `chain_ms`: steps 2.b to 2.d of sec-createifblock: the selected branch is the
    first whose test is truthy now, whatever the implementation reuses; the tests evaluated are, in source
    order, the reached ones that must be evaluated or are not reused (if.test-order, if.test-reevaluation).
-/
import SvelteRender.Pkg09ControlFlow07

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-! ## Signals over time -/

/-- `σ'` is a later state of the signals than `σ`: versions grow, and a signal whose version is the same has
    not changed (sec-reactivity-signals). -/
def Le (σ σ' : Store) : Prop := ∀ s, σ.ver s ≤ σ'.ver s ∧ (σ'.ver s = σ.ver s → σ'.val s = σ.val s)

theorem Le.refl (σ : Store) : Le σ σ := fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩

theorem Store.set_le (σ : Store) (l : Bool) (s : Nat) (v : JV) : Le σ (σ.set l s v) := by
  unfold Store.set
  split
  · intro x
    by_cases h : x = s
    · subst h; simp
    · simp [h]
  · exact Le.refl σ

/-- An evaluation of `e` is up to date unless a signal that it read has changed: the versions that it
    recorded are not from the future, and if they are the current ones, `e` evaluates to the same now
    (sec-isdirty). -/
def MemoOk (σ : Store) (e : Ex) (m : Memo) : Prop :=
  (∀ p ∈ m.reads, p.2 ≤ σ.ver p.1) ∧ (m.stale σ = false → e.run σ = m)

theorem stale_false {σ : Store} {m : Memo} : m.stale σ = false ↔ ∀ p ∈ m.reads, σ.ver p.1 = p.2 := by
  simp [Memo.stale]

theorem run_reads (σ : Store) (e : Ex) : ∀ p ∈ (e.run σ).reads, σ.ver p.1 = p.2 := by
  induction e with
  | ret v => simp [Ex.run]
  | read s k ih =>
    intro p hp
    simp only [Ex.run, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih _ p hp

theorem run_fresh (σ : Store) (e : Ex) : (e.run σ).stale σ = false := stale_false.2 (run_reads σ e)

theorem run_ok (σ : Store) (e : Ex) : MemoOk σ e (e.run σ) :=
  ⟨fun p hp => Nat.le_of_eq (run_reads σ e p hp).symm, fun _ => rfl⟩

/-- An evaluation depends only on the signals that it reads. -/
theorem run_congr {σ σ' : Store} (e : Ex)
    (h : ∀ p ∈ (e.run σ).reads, σ'.ver p.1 = σ.ver p.1 ∧ σ'.val p.1 = σ.val p.1) : e.run σ' = e.run σ := by
  induction e with
  | ret v => rfl
  | read s k ih =>
    simp only [Ex.run, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [h.1.1, h.1.2, ih _ h.2]

theorem MemoOk.le {σ σ' : Store} {e : Ex} {m : Memo} (h : MemoOk σ e m) (l : Le σ σ') : MemoOk σ' e m := by
  refine ⟨fun p hp => Nat.le_trans (h.1 p hp) (l p.1).1, fun hs => ?_⟩
  have hs := stale_false.1 hs
  have h1 : ∀ p ∈ m.reads, σ.ver p.1 = p.2 := fun p hp =>
    Nat.le_antisymm ((hs p hp) ▸ (l p.1).1) (h.1 p hp)
  have h2 := h.2 (stale_false.2 h1)
  rw [← h2]
  refine run_congr e fun p hp => ?_
  rw [h2] at hp
  have h3 : σ'.ver p.1 = σ.ver p.1 := (hs p hp).trans (h1 p hp).symm
  exact ⟨h3, (l p.1).2 h3⟩

/-! ## The tests -/

/-- The first branch whose test is truthy (if.select): the ToBoolean of the current values. -/
def selected (σ : Store) (ts : List Test) : Option Nat := ts.findIdx? fun t : Test => toBool (t.e.run σ).val

/-- The number of tests that are reached (if.test-order): those up to and including the first truthy one,
    all of them when none is truthy. -/
def reached (σ : Store) (ts : List Test) : Nat := (selected σ ts).elim ts.length (· + 1)

/-- A test must be evaluated (if.test-reevaluation): it has no earlier evaluation, or a signal read by the
    most recent one has changed since. -/
def must (σ : Store) (old : Option Memo) : Bool := old.elim true (·.stale σ)

theorem selected_cons (σ : Store) (t : Test) (ts : List Test) :
    selected σ (t :: ts) = if toBool (t.e.run σ).val then some 0 else (selected σ ts).map (· + 1) := by
  simp only [selected, List.findIdx?_cons]

theorem reached_cons (σ : Store) (t : Test) (ts : List Test) :
    reached σ (t :: ts) = if toBool (t.e.run σ).val then 1 else reached σ ts + 1 := by
  unfold reached
  rw [selected_cons]
  split
  · rfl
  · cases selected σ ts <;> simp

theorem selected_lt {σ : Store} {ts : List Test} {i : Nat} (h : selected σ ts = some i) : i < ts.length := by
  unfold selected at h
  exact (List.findIdx?_eq_some_iff_getElem.1 h).1

theorem reached_le (σ : Store) (ts : List Test) : reached σ ts ≤ ts.length := by
  unfold reached
  cases h : selected σ ts with
  | none => simp
  | some i => exact selected_lt h

/-- The last evaluations `ms` of the tests `ts` are up to date in the sense of `MemoOk`. -/
def MsOk (σ : Store) (ts : List Test) (ms : List (Option Memo)) : Prop :=
  ∀ (i : Nat) (t : Test) (m : Memo), ts[i]? = some t → ms[i]?.join = some m → MemoOk σ t.e m

theorem getElem?_join_zero (ms : List (Option Memo)) : ms[0]?.join = ms.head?.join := by cases ms <;> rfl

theorem getElem?_tail (ms : List (Option Memo)) (i : Nat) : ms.tail[i]? = ms[i + 1]? := by cases ms <;> simp

theorem MsOk.head {σ : Store} {t : Test} {ts : List Test} {ms : List (Option Memo)} (h : MsOk σ (t :: ts) ms) :
    ∀ m, ms.head?.join = some m → MemoOk σ t.e m := fun m hm =>
  h 0 t m rfl (by rw [getElem?_join_zero]; exact hm)

theorem MsOk.tail {σ : Store} {t : Test} {ts : List Test} {ms : List (Option Memo)} (h : MsOk σ (t :: ts) ms) :
    MsOk σ ts ms.tail := fun i u m hi hm => h (i + 1) u m (by simpa using hi) (by rw [← getElem?_tail]; exact hm)

/-- EvaluateIfTest gives the current value, and evaluates when it must or when the policy says so. -/
theorem evalT_spec {σ : Store} {reuse : Bool} {old : Option Memo} {e : Ex}
    (h : ∀ m, old = some m → MemoOk σ e m) :
    evalT σ reuse old e = (e.run σ, must σ old || !reuse) := by
  cases old with
  | none => rfl
  | some m =>
    simp only [evalT, must, Option.elim]
    cases hs : m.stale σ with
    | true => simp
    | false =>
      cases reuse with
      | true => simp [(h m rfl).2 hs]
      | false => simp

theorem chain_cons {σ : Store} {pol : Nat → Bool} {i : Nat} {t : Test} {ts : List Test}
    {ms : List (Option Memo)} (h : MsOk σ (t :: ts) ms) :
    chain σ pol i (t :: ts) ms =
      if toBool (t.e.run σ).val then
        ⟨some i, some (t.e.run σ) :: ms.tail, if must σ ms.head?.join || !pol i then [(i, t.e.run σ)] else []⟩
      else
        ⟨(chain σ pol (i + 1) ts ms.tail).sel, some (t.e.run σ) :: (chain σ pol (i + 1) ts ms.tail).ms,
          (if must σ ms.head?.join || !pol i then [(i, t.e.run σ)] else []) ++ (chain σ pol (i + 1) ts ms.tail).evs⟩ := by
  simp only [chain, evalT_spec h.head]

/-- **The selected branch is the first whose test is truthy now** (if.select), whatever is reused. -/
theorem chain_sel {σ : Store} {pol : Nat → Bool} : ∀ {ts : List Test} {i : Nat} {ms : List (Option Memo)},
    MsOk σ ts ms → (chain σ pol i ts ms).sel = (selected σ ts).map (i + ·) := by
  intro ts
  induction ts with
  | nil => intro i ms _; rfl
  | cons t ts ih =>
    intro i ms h
    rw [chain_cons h, selected_cons]
    split
    · simp
    · simp only [ih h.tail, Option.map_map]
      congr 1; funext x; simp; omega

/-- **The tests evaluated by a run** (if.test-order, if.test-reevaluation): of the reached tests, in source
    order, those that must be evaluated and those that the implementation does not reuse; each evaluation
    gives the value of the test now. -/
theorem chain_evs {σ : Store} {pol : Nat → Bool} : ∀ {ts : List Test} {i : Nat} {ms : List (Option Memo)},
    MsOk σ ts ms → (chain σ pol i ts ms).evs.map (·.1) =
      ((List.range (reached σ ts)).filter fun j => must σ ms[j]?.join || !pol (i + j)).map (i + ·) := by
  intro ts
  induction ts with
  | nil => intro i ms _; rfl
  | cons t ts ih =>
    intro i ms h
    rw [chain_cons h, reached_cons]
    split
    · simp only [List.range_one, List.filter_cons, getElem?_join_zero, Nat.add_zero, List.filter_nil]
      split <;> simp
    · simp only [List.map_append, ih h.tail, List.range_succ_eq_map, List.filter_cons, getElem?_join_zero, Nat.add_zero,
        List.filter_map]
      have e1 : (fun j => must σ ms.tail[j]?.join || !pol (i + 1 + j)) =
          ((fun j => must σ ms[j]?.join || !pol (i + j)) ∘ Nat.succ) := by
        funext j; simp only [getElem?_tail, Function.comp, Nat.succ_eq_add_one]
        rw [show i + 1 + j = i + (j + 1) by omega]
      have e2 : (fun x => i + 1 + x) = ((fun x => i + x) ∘ Nat.succ) := by
        funext x; simp only [Function.comp, Nat.succ_eq_add_one]; omega
      rw [e1, e2]
      split <;> simp

theorem chain_evs_val {σ : Store} {pol : Nat → Bool} : ∀ {ts : List Test} {i : Nat} {ms : List (Option Memo)},
    MsOk σ ts ms → ∀ p ∈ (chain σ pol i ts ms).evs, ∃ j t, p.1 = i + j ∧ ts[j]? = some t ∧ p.2 = t.e.run σ := by
  intro ts
  induction ts with
  | nil => intro i ms _ p hp; simp [chain] at hp
  | cons t ts ih =>
    intro i ms h p hp
    have h0 : p ∈ (if must σ ms.head?.join || !pol i then [(i, t.e.run σ)] else []) →
        ∃ j t', p.1 = i + j ∧ (t :: ts)[j]? = some t' ∧ p.2 = t'.e.run σ := by
      intro hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp; exact ⟨0, t, rfl, rfl, rfl⟩
      · simp at hp
    rw [chain_cons h] at hp
    split at hp
    · exact h0 hp
    · simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact h0 hp
      · obtain ⟨j, t', h1, h2, h3⟩ := ih h.tail p hp
        exact ⟨j + 1, t', by omega, by simpa using h2, h3⟩

/-- **The last evaluations after a run**: the current ones for the reached tests, the earlier ones for the
    others. -/
theorem chain_ms {σ : Store} {pol : Nat → Bool} : ∀ {ts : List Test} {i : Nat} {ms : List (Option Memo)},
    MsOk σ ts ms → ∀ j, ((chain σ pol i ts ms).ms)[j]?.join =
      if j < reached σ ts then (ts[j]?).map (·.e.run σ) else ms[j]?.join := by
  intro ts
  induction ts with
  | nil => intro i ms _ j; simp [chain, reached, selected]
  | cons t ts ih =>
    intro i ms h j
    rw [chain_cons h, reached_cons]
    split
    · cases j with
      | zero => simp
      | succ j => simp
    · cases j with
      | zero => simp
      | succ j => simp only [List.getElem?_cons_succ, ih h.tail, getElem?_tail, Nat.add_lt_add_iff_right]

/-- Without earlier evaluations every reached test is evaluated. -/
theorem msOk_nil (σ : Store) (ts : List Test) : MsOk σ ts [] := fun i t m _ h => by simp at h

/-- **The server evaluates the reached tests in source order** (if.test-order), each once. -/
theorem serverTests_spec (σ : Store) : ∀ (ts : List Test) (i : Nat),
    (serverTests σ i ts).1 = (selected σ ts).map (i + ·) ∧
    (serverTests σ i ts).2 = (chain σ (fun _ => false) i ts []).evs := by
  intro ts
  induction ts with
  | nil => intro i; exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    intro i
    rw [chain_cons (msOk_nil σ _), selected_cons]
    simp only [serverTests]
    split
    · simp [must]
    · obtain ⟨h1, h2⟩ := ih (i + 1)
      refine ⟨?_, ?_⟩
      · simp only [h1, Option.map_map]; congr 1; funext x; simp; omega
      · simp only [h2]; simp [must]

/-! ## The run of a block -/

theorem MsOk.key {σ : Store} {l : Bool} {t : Test} {pol : Nat → Bool} {ms : List (Option Memo)} {r : Nat} :
    (Src.key l t).run σ pol ms r = ⟨keyOf l (t.e.run σ).val r, 0, [some (t.e.run σ)], [(0, t.e.run σ)]⟩ := rfl

/-- The tests of a block, and the expression of a key block. -/
def Src.tests : Src → List Test
  | .ifs ts => ts
  | .key _ t => [t]

/-- The last evaluation of test `j` after a list of evaluations (none: no evaluation of it is in the list). -/
def lastE (evs : List (Nat × Memo)) (j : Nat) : Option Memo := (evs.reverse.find? (·.1 == j)).map (·.2)

theorem lastE_append (a b : List (Nat × Memo)) (j : Nat) : lastE (a ++ b) j = (lastE b j).or (lastE a j) := by
  unfold lastE
  rw [List.reverse_append, List.find?_append]
  cases b.reverse.find? (·.1 == j) <;> rfl

theorem lastE_none {evs : List (Nat × Memo)} {j : Nat} (h : j ∉ evs.map (·.1)) : lastE evs j = none := by
  unfold lastE
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp he
  simp only [beq_iff_eq] at he
  exact h (List.mem_map.2 ⟨p, by simpa using hp, he⟩)

theorem lastE_some {evs : List (Nat × Memo)} {j : Nat} {v : Memo} (h : j ∈ evs.map (·.1))
    (hv : ∀ p ∈ evs, p.1 = j → p.2 = v) : lastE evs j = some v := by
  unfold lastE
  obtain ⟨p, hp, hj⟩ := List.mem_map.1 h
  cases hf : evs.reverse.find? (·.1 == j) with
  | none => exact absurd (by simpa using hj) (List.find?_eq_none.1 hf p (by simpa using hp))
  | some q =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    simp [hv q (by simpa using h1) h2]

/-- A block keeps evaluations of its own tests only. -/
def Short (s : Src) (ms : List (Option Memo)) : Prop := ∀ j, s.tests.length ≤ j → ms[j]?.join = none

theorem Short.nil (s : Src) : Short s [] := fun j _ => by simp

theorem run_short {σ : Store} {pol : Nat → Bool} {s : Src} {ms : List (Option Memo)} {r : Nat}
    (h : MsOk σ s.tests ms) (hk : Short s ms) : Short s (s.run σ pol ms r).ms := by
  intro j hj
  cases s with
  | key l t =>
    cases j with
    | zero => simp [Src.tests] at hj
    | succ j => simp [Src.run]
  | ifs ts =>
    have h : MsOk σ ts ms := h
    simp only [Src.run]
    rw [chain_ms h]
    split
    · next hr => exact absurd (Nat.lt_of_lt_of_le hr (reached_le σ ts)) (Nat.not_lt.2 hj)
    · exact hk j hj

/-- **The memory of a block is its history**: after a run, the last evaluation of a test that the block keeps
    is the one that the run made, or, if the run made none, the one that it kept before. -/
theorem run_last {σ : Store} {pol : Nat → Bool} {s : Src} {ms : List (Option Memo)} {r : Nat}
    (h : MsOk σ s.tests ms) (hk : Short s ms) (j : Nat) :
    (s.run σ pol ms r).ms[j]?.join = (lastE (s.run σ pol ms r).evs j).or ms[j]?.join := by
  cases s with
  | key l t =>
    cases j with
    | zero => simp [Src.run, lastE]
    | succ j => rw [hk (j + 1) (by simp [Src.tests])]; simp [Src.run, lastE]
  | ifs ts =>
    have h : MsOk σ ts ms := h
    simp only [Src.run]
    rw [chain_ms h]
    have he := chain_evs (pol := pol) (i := 0) h
    have hv := chain_evs_val (pol := pol) (i := 0) h
    by_cases hr : j < reached σ ts
    · rw [ite_eq_left_of_eq_true _ _ (by simpa using hr)]
      have hl : j < ts.length := Nat.lt_of_lt_of_le hr (reached_le σ ts)
      rw [List.getElem?_eq_getElem hl, Option.map_some]
      by_cases hm : (must σ ms[j]?.join || !pol j) = true
      · rw [lastE_some (v := ts[j].e.run σ)]
        · rfl
        · rw [he]; simp only [List.mem_map, List.mem_filter, List.mem_range]
          exact ⟨j, ⟨hr, by simpa using hm⟩, by simp⟩
        · intro p hp hj
          obtain ⟨i, t, h1, h2, h3⟩ := hv p hp
          have : i = j := by omega
          subst this
          rw [List.getElem?_eq_getElem hl] at h2; cases h2; exact h3
      · rw [lastE_none]
        · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hm
          cases ho : ms[j]?.join with
          | none => rw [ho] at hm; simp [must] at hm
          | some m =>
            rw [ho] at hm
            have := (h j ts[j] m (List.getElem?_eq_getElem hl) ho).2 (by simpa [must] using hm.1)
            simp [this]
        · rw [he]; simp only [List.mem_map, List.mem_filter, List.mem_range, not_exists, not_and]
          rintro x ⟨_, hx⟩ hj
          have : x = j := by omega
          subst this; exact hm (by simpa using hx)
    · rw [ite_eq_right_of_eq_false _ _ (by simpa using hr), lastE_none]
      · rfl
      · rw [he]; simp only [List.mem_map, List.mem_filter, List.mem_range, not_exists, not_and]
        rintro x ⟨hx, _⟩ hj; omega

/-- After a run every evaluation kept is up to date. -/
theorem run_msOk {σ : Store} {pol : Nat → Bool} {s : Src} {ms : List (Option Memo)} {r : Nat}
    (h : MsOk σ s.tests ms) : MsOk σ s.tests (s.run σ pol ms r).ms := by
  cases s with
  | key l t =>
    intro i u m hi hm
    cases i with
    | zero => simp only [Src.tests, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
              simp only [Src.run, List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at hm; subst hm
              exact run_ok σ _
    | succ i => simp [Src.tests] at hi
  | ifs ts =>
    intro i u m hi hm
    simp only [Src.run, Src.tests] at hi hm h
    rw [chain_ms h] at hm
    split at hm
    · rw [hi] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm; exact run_ok σ _
    · exact h i u m hi hm

/-! ## Tests with untracked reads -/

/-- **A reached test must be evaluated, for any earlier evaluations** (if.test-reevaluation): there is no hypothesis on `ms`, so
    the value of an earlier evaluation need not be the one that the test would give now. This is the case of a test that
    also reads signals inside `untrack`: at the time of a run such a test is an expression `Ex` in which the untracked
    values are constants, and its earlier evaluation was that of an expression with other constants. A test is reached if
    the value that the run used for every earlier test, evaluated or reused, is falsy. -/
theorem chain_must (σ : Store) (pol : Nat → Bool) : ∀ (ts : List Test) (n : Nat) (ms : List (Option Memo)) (i : Nat) (t : Test),
    ts[i]? = some t → (∀ j < i, ∃ m, (chain σ pol n ts ms).ms[j]? = some (some m) ∧ toBool m.val = false) →
    (ms[i]?.join = none ∨ ∃ m, ms[i]?.join = some m ∧ ∃ p ∈ m.reads, σ.ver p.1 ≠ p.2) →
    (n + i, t.e.run σ) ∈ (chain σ pol n ts ms).evs := by
  intro ts
  induction ts with
  | nil => intro n ms i t h; simp at h
  | cons t0 ts ih =>
    intro n ms i t h hr hm
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      have he : evalT σ (pol n) ms.head?.join t0.e = (t0.e.run σ, true) := by
        rw [getElem?_join_zero] at hm
        rcases hm with hm | ⟨m, hm, p, hp, hv⟩
        · rw [hm]; rfl
        · have hs : m.stale σ = true := List.any_eq_true.2 ⟨p, hp, by simpa using hv⟩
          rw [hm]; simp [evalT, hs]
      simp only [chain, he]; split <;> simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨m, h1, h2⟩ := hr 0 (Nat.succ_pos i)
      by_cases hv : toBool (evalT σ (pol n) ms.head?.join t0.e).1.val = true
      · simp only [chain, hv, ite_true, List.getElem?_cons_zero, Option.some.injEq] at h1
        rw [h1, h2] at hv; cases hv
      · have := ih (n + 1) ms.tail i t h (fun j hj => by
          obtain ⟨m', h3, h4⟩ := hr (j + 1) (Nat.succ_lt_succ hj)
          simp only [chain, hv, Bool.false_eq_true, ite_false, List.getElem?_cons_succ] at h3
          exact ⟨m', h3, h4⟩) (by rw [getElem?_tail]; exact hm)
        simp only [chain, hv, Bool.false_eq_true, ite_false, List.mem_append]
        exact .inr (by rw [show n + (i + 1) = n + 1 + i by omega]; exact this)

end SvelteRender.Pkg09ControlFlow07
