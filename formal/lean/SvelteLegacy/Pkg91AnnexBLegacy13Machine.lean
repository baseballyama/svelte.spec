/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): theorems on the effect machine, for every
  system of effects.

  - `path_cause`, `rerun_cause`: an effect runs in a flush only if it was dirty when the flush started
    or another effect changed a source that it had recorded, since its last run.
  - `batch_runs`: a dirty effect runs in the next batch.
  - `reach_good`: in every reachable state an effect is dirty, or the sources that it recorded have the
    values that they had at the end of its last run.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (Phase markNext setAt)

variable {S V : Type} [DecidableEq S] [DecidableEq V]

/-! ## Writes -/

omit [DecidableEq V] in
theorem upd_same {env : Env S V} {w : S × V} (h : env w.1 = some w.2) : upd env w = env := by
  funext s
  unfold upd
  split
  · rename_i hs; rw [hs, h]
  · rfl

omit [DecidableEq V] in
theorem applyW_append (env : Env S V) (a b : List (S × V)) : applyW env (a ++ b) = applyW (applyW env a) b := by
  simp [applyW]

omit [DecidableEq V] in
theorem applyW_nil (env : Env S V) : applyW env [] = env := rfl

omit [DecidableEq V] in
theorem applyW_cons (env : Env S V) (w : S × V) (ws : List (S × V)) :
    applyW env (w :: ws) = applyW (upd env w) ws := rfl

omit [DecidableEq V] in
theorem applyW_keep {s : S} : ∀ {ws : List (S × V)} {env : Env S V}, (∀ w ∈ ws, w.1 ≠ s) →
    applyW env ws s = env s
  | [], _, _ => rfl
  | w :: ws, env, h => by
    rw [applyW_cons, applyW_keep fun x hx => h x (List.mem_cons_of_mem _ hx)]
    unfold upd
    rw [ite_eq_right]
    exact fun e => h w List.mem_cons_self e.symm

omit [DecidableEq V] in
theorem applyW_some {s : S} : ∀ {ws : List (S × V)} {env : Env S V}, (env s).isSome →
    (applyW env ws s).isSome
  | [], _, h => h
  | w :: ws, env, h => by
    rw [applyW_cons]
    apply applyW_some
    unfold upd
    split
    · rfl
    · exact h

omit [DecidableEq V] in
theorem applyW_mem {s : S} : ∀ {ws : List (S × V)} {env : Env S V}, (∃ w ∈ ws, w.1 = s) →
    (applyW env ws s).isSome
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | w :: ws, env, ⟨x, hx, hs⟩ => by
    rw [applyW_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · apply applyW_some; unfold upd; rw [ite_eq_left hs.symm]; rfl
    · exact applyW_mem ⟨x, hx, hs⟩

theorem not_changed {s : S} : ∀ {ws : List (S × V)} {env : Env S V}, s ∉ changed env ws →
    applyW env ws s = env s
  | [], _, _ => rfl
  | w :: ws, env, h => by
    rw [applyW_cons]
    unfold changed at h
    split at h
    · rename_i hw; rw [upd_same hw]; exact not_changed h
    · simp only [List.mem_cons, not_or] at h
      rw [not_changed h.2]; unfold upd; rw [ite_eq_right h.1]

theorem changed_mem {s : S} : ∀ {ws : List (S × V)} {env : Env S V}, s ∈ changed env ws →
    ∃ w ∈ ws, w.1 = s
  | [], _, h => by cases h
  | w :: ws, env, h => by
    unfold changed at h
    split at h
    · obtain ⟨x, hx, hs⟩ := changed_mem h; exact ⟨x, List.mem_cons_of_mem _ hx, hs⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨w, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hs⟩ := changed_mem h; exact ⟨x, List.mem_cons_of_mem _ hx, hs⟩

/-- A source whose value differs after the writes is changed by them. -/
theorem changed_of_ne {s : S} {ws : List (S × V)} {env : Env S V} (h : applyW env ws s ≠ env s) :
    s ∈ changed env ws := Classical.byContradiction fun hn => h (not_changed hn)

/-- Whether the writes `ws`, made from `env`, change a source of `D`. -/
def hit (env : Env S V) (ws : List (S × V)) (D : List S) : Bool :=
  (changed env ws).any fun s => decide (s ∈ D)

theorem hit_iff {env : Env S V} {ws : List (S × V)} {D : List S} :
    hit env ws D = true ↔ ∃ s ∈ changed env ws, s ∈ D := by simp [hit]

variable (M : Sys S V)

theorem writes_eq (ph : Phase) (i : Nat) : ∀ (ws : List (S × V)) (st : MState S V),
    ws.foldl (write1 M ph i) st = { st with
      env := applyW st.env ws
      stale := fun j => st.stale j || (decide (j ≠ i) && hit st.env ws (st.deps j) && markNow M ph i j)
      next := fun j => st.next j || (decide (j ≠ i) && hit st.env ws (st.deps j) && markNext ph) }
  | [], st => by simp [hit, changed, applyW]
  | w :: ws, st => by
    simp only [List.foldl_cons]
    rw [writes_eq ph i ws]
    by_cases h : st.env w.1 = some w.2
    · have h1 : write1 M ph i st w = st := by unfold write1; rw [ite_eq_left h]
      rw [h1, applyW_cons, upd_same h]
      have h2 : ∀ D, hit st.env (w :: ws) D = hit st.env ws D := by
        intro D; unfold hit; rw [changed, ite_eq_left h]
      simp only [h2]
    · have h1 : write1 M ph i st w = { st with
          env := upd st.env w
          stale := fun j => st.stale j || (decide (j ≠ i) && decide (w.1 ∈ st.deps j) && markNow M ph i j)
          next := fun j => st.next j || (decide (j ≠ i) && decide (w.1 ∈ st.deps j) && markNext ph) } := by
        unfold write1; rw [ite_eq_right h]
      have h2 : ∀ D, hit st.env (w :: ws) D = (decide (w.1 ∈ D) || hit (upd st.env w) ws D) := by
        intro D; unfold hit; rw [changed, ite_eq_right h]; rfl
      rw [h1]
      simp only [h2, applyW_cons, MState.mk.injEq, and_true, true_and]
      refine ⟨?_, ?_⟩ <;>
      · funext j
        cases decide (j ≠ i) <;> cases decide (w.1 ∈ st.deps j) <;> cases hit (upd st.env w) ws (st.deps j) <;>
          simp

/-- Whether a run of `i` in the state `st` changes a source that `j` recorded. -/
def Hits (st : MState S V) (i j : Nat) : Prop := ∃ s ∈ changed st.env (M.body i st.env), s ∈ st.deps j

theorem runEff_env (ph : Phase) (i : Nat) (st : MState S V) :
    (runEff M ph i st).env = applyW st.env (M.body i st.env) := by unfold runEff; rw [writes_eq]

theorem runEff_deps (ph : Phase) (i : Nat) (st : MState S V) :
    (runEff M ph i st).deps = setAt st.deps i (M.reads i st.env) := by unfold runEff; rw [writes_eq]

theorem runEff_last (ph : Phase) (i : Nat) (st : MState S V) :
    (runEff M ph i st).last = setAt st.last i (some st.env) := by unfold runEff; rw [writes_eq]

theorem runEff_trace (ph : Phase) (i : Nat) (st : MState S V) :
    (runEff M ph i st).trace = st.trace ++ [i] := by unfold runEff; rw [writes_eq]

/-- After its run an effect is clean, whatever it wrote (sec-markreactions step 1.a). -/
theorem runEff_self (ph : Phase) (i : Nat) (st : MState S V) :
    (runEff M ph i st).stale i = false ∧ (runEff M ph i st).next i = false := by
  unfold runEff; rw [writes_eq]; simp [setAt]

theorem runEff_stale (ph : Phase) (i j : Nat) (st : MState S V) (h : j ≠ i) :
    (runEff M ph i st).stale j = true ↔ st.stale j = true ∨ (Hits M st i j ∧ markNow M ph i j = true) := by
  unfold runEff; rw [writes_eq]
  simp only [setAt, h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, hit_iff, Hits]

theorem runEff_next (ph : Phase) (i j : Nat) (st : MState S V) (h : j ≠ i) :
    (runEff M ph i st).next j = true ↔ st.next j = true ∨ (Hits M st i j ∧ markNext ph = true) := by
  unfold runEff; rw [writes_eq]
  simp only [setAt, h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, hit_iff, Hits]

theorem external_eq (ws : List (S × V)) (st : MState S V) :
    external M ws st = { st with
      env := applyW st.env ws
      stale := fun j => st.stale j || (decide (j ≠ M.n) && hit st.env ws (st.deps j)) } := by
  unfold external; rw [writes_eq]; simp [markNow, markNext]

/-- **Writes outside of the effects dirty exactly the dependents** (sec-internalset step 7): an effect is
    dirty after the writes if and only if it was dirty or they change a source that it recorded. -/
theorem external_stale (ws : List (S × V)) (st : MState S V) (j : Nat) (hj : j < M.n) :
    (external M ws st).stale j = true ↔
      st.stale j = true ∨ ∃ s ∈ changed st.env ws, s ∈ st.deps j := by
  rw [external_eq]
  simp only [ne_eq, Nat.ne_of_lt hj, not_false_eq_true, decide_true, Bool.true_and, Bool.or_eq_true, hit_iff]

/-! ## The runs of a flush -/

/-- `Path M st l st'`: `st'` results from `st` by the runs `l` of dirty effects (each with the state in
    which it starts) and ends of batches. -/
inductive Path (st : MState S V) : List (MState S V × Nat) → MState S V → Prop where
  | nil : Path st [] st
  | run {l st1} (ph : Phase) (e : Nat) : Path st l st1 → e < M.n → st1.stale e = true → M.once e = false →
      Path st (l ++ [(st1, e)]) (runEff M ph e st1)
  | endB {l st1} : Path st l st1 → (∀ e, e < M.n → M.once e = false → st1.stale e = false) →
      Path st l (endBatch st1)

variable {M}

theorem Path.trans {st st1 st2 : MState S V} {l1 l2} (h1 : Path M st l1 st1) (h2 : Path M st1 l2 st2) :
    Path M st (l1 ++ l2) st2 := by
  induction h2 with
  | nil => simpa using h1
  | run ph e _ hn hs ho ih => rw [← List.append_assoc]; exact .run ph e ih hn hs ho
  | endB _ hc ih => exact .endB ih hc

theorem Path.trace {st st' : MState S V} {l} (h : Path M st l st') : st'.trace = st.trace ++ l.map Prod.snd := by
  induction h with
  | nil => simp
  | run ph e _ _ _ _ ih => rw [runEff_trace, ih]; simp
  | endB _ _ ih => exact ih

theorem foldl_path (f : MState S V → Nat → MState S V)
    (hf : ∀ st e, e < M.n → f st e = st ∨
      ∃ ph, st.stale e = true ∧ M.once e = false ∧ f st e = runEff M ph e st) :
    ∀ (L : List Nat) (st : MState S V), (∀ e ∈ L, e < M.n) → ∃ l, Path M st l (L.foldl f st)
  | [], st, _ => ⟨[], .nil⟩
  | e :: L, st, h => by
    obtain ⟨l, hl⟩ := foldl_path f hf L (f st e) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases hf st e (h e List.mem_cons_self) with h1 | ⟨ph, hs, ho, h1⟩
    · rw [h1] at hl; exact ⟨l, by simpa [h1] using hl⟩
    · have : Path M st [(st, e)] (f st e) := by
        rw [h1]; exact .run (l := []) ph e .nil (h e List.mem_cons_self) hs ho
      exact ⟨_, this.trans hl⟩

theorem travStep_cases (st : MState S V) (e : Nat) : travStep M st e = st ∨
    (M.user e = false ∧ M.once e = false ∧ st.stale e = true ∧ travStep M st e = runEff M .traverse e st) := by
  unfold travStep
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact Or.inr ⟨h.1.1, h.1.2, h.2, rfl⟩
  · exact Or.inl rfl

theorem userStep_cases (st : MState S V) (e : Nat) : userStep M st e = st ∨
    (M.user e = true ∧ M.once e = false ∧ st.stale e = true ∧ userStep M st e = runEff M .user e st) := by
  unfold userStep
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact Or.inr ⟨h.1.1, h.1.2, h.2, rfl⟩
  · exact Or.inl rfl

/-- Every effect is clean at the end of the user effects of a batch. -/
theorem batch_clean (st : MState S V) (e : Nat) (he : e < M.n) (ho : M.once e = false) :
    (userPhase M (traverse M st)).stale e = false := by
  have trav : ∀ (n : Nat), n ≤ M.n → ∀ (e : Nat), M.once e = false → M.user e = false → e < n →
      ((List.range n).foldl (travStep M) st).stale e = false := by
    intro n
    induction n with
    | zero => intro _ e _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm e ho hu hl
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have ih := ih (Nat.le_of_succ_le hm)
      generalize (List.range m).foldl (travStep M) st = t at ih
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · rcases travStep_cases (M := M) t m with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
        · exact ih e ho hu hl
        · apply Bool.eq_false_iff.mpr
          rw [ne_eq, runEff_stale M _ _ _ _ (Nat.ne_of_lt hl)]
          simp [ih e ho hu hl, markNow, hu, Nat.not_lt.mpr (Nat.le_of_lt hl)]
      · cases hs : t.stale e
        · unfold travStep; simp [hs]
        · unfold travStep; simp [hu, ho, hs, (runEff_self M _ _ _).1]
  have user : ∀ (n : Nat), ∀ (e : Nat), M.once e = false → e < M.n → (M.user e = false ∨ e < n) →
      ((List.range n).foldl (userStep M) (traverse M st)).stale e = false := by
    intro n
    induction n with
    | zero =>
      intro e ho he h
      exact h.elim (fun hu => trav M.n (Nat.le_refl _) e ho hu he) fun h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro e ho he hl
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.range m).foldl (userStep M) (traverse M st) = t at ih
      by_cases hem : e = m
      · subst hem
        cases hs : t.stale e
        · unfold userStep; simp [hs]
        · cases hu : M.user e
          · rw [ih e ho he (Or.inl hu)] at hs; cases hs
          · unfold userStep; simp [hu, ho, hs, (runEff_self M _ _ _).1]
      · have h2 := ih e ho he (hl.imp id fun h => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hem)
        rcases userStep_cases (M := M) t m with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
        · exact h2
        · apply Bool.eq_false_iff.mpr
          rw [ne_eq, runEff_stale M _ _ _ _ hem]
          simp [h2, markNow]
  exact user M.n e ho he (Or.inr he)

theorem batch_path (st : MState S V) : ∃ l, Path M st l (batch M st) := by
  obtain ⟨l1, h1⟩ := foldl_path (travStep M) (fun st e _ => (travStep_cases st e).imp id
    fun ⟨_, ho, hs, h⟩ => ⟨.traverse, hs, ho, h⟩) (List.range M.n) st (fun e h => List.mem_range.mp h)
  obtain ⟨l2, h2⟩ := foldl_path (userStep M) (fun st e _ => (userStep_cases st e).imp id
    fun ⟨_, ho, hs, h⟩ => ⟨.user, hs, ho, h⟩) (List.range M.n) (traverse M st) (fun e h => List.mem_range.mp h)
  exact ⟨l1 ++ l2, .endB (h1.trans h2) (batch_clean st)⟩

theorem flush_path : ∀ (f : Nat) (st : MState S V), ∃ l, Path M st l (flush M f st)
  | 0, st => ⟨[], .nil⟩
  | f + 1, st => by
    unfold flush
    split
    · obtain ⟨l1, h1⟩ := batch_path (M := M) st
      obtain ⟨l2, h2⟩ := flush_path f (batch M st)
      exact ⟨_, h1.trans h2⟩
    · exact ⟨[], .nil⟩

/-- Some run of an effect other than `e` in the list changed a source that `e` had recorded, and `e` has
    not run since. -/
def Caused (M : Sys S V) (e : Nat) (l : List (MState S V × Nat)) : Prop :=
  ∃ a st j b, l = a ++ (st, j) :: b ∧ j ≠ e ∧ Hits M st j e ∧ e ∉ b.map Prod.snd

theorem Path.marked {st st' : MState S V} {l} (h : Path M st l st') (e : Nat)
    (hm : st'.stale e = true ∨ st'.next e = true) :
    ((st.stale e = true ∨ st.next e = true) ∧ e ∉ l.map Prod.snd) ∨ Caused M e l := by
  induction h with
  | nil => exact Or.inl ⟨hm, by simp⟩
  | @run l st1 ph i hp _ _ _ ih =>
    by_cases hi : e = i
    · subst hi
      rw [(runEff_self M ph e st1).1, (runEff_self M ph e st1).2] at hm
      simp at hm
    · rw [runEff_stale M ph i e st1 hi, runEff_next M ph i e st1 hi] at hm
      by_cases hh : Hits M st1 i e
      · exact Or.inr ⟨l, st1, i, [], rfl, Ne.symm hi, hh, by simp⟩
      · have : st1.stale e = true ∨ st1.next e = true := by simpa [hh] using hm
        rcases ih this with ⟨h1, h2⟩ | ⟨a, s, j, b, rfl, hj, h1, h2⟩
        · exact Or.inl ⟨h1, by simp only [List.map_append, List.mem_append]; simp_all⟩
        · exact Or.inr ⟨a, s, j, b ++ [(st1, i)], by simp, hj, h1, by
            simp only [List.map_append, List.mem_append]; simp_all⟩
  | endB _ _ ih =>
    apply ih
    simp only [endBatch] at hm
    simpa using Or.inr hm

/-- **Why an effect runs** (sec-markreactions, legacy.lifecycle.triggers, legacy.lifecycle.self-write).
    Every run of an effect in a flush is its first and the effect was dirty when the flush started, or
    another effect changed a source that it had recorded, after its previous run in the flush. -/
theorem Path.cause {st st' : MState S V} {l} (h : Path M st l st') {a b s e} (hl : l = a ++ (s, e) :: b) :
    ((st.stale e = true ∨ st.next e = true) ∧ e ∉ a.map Prod.snd) ∨ Caused M e a := by
  induction h generalizing b with
  | nil => simp at hl
  | @run l st1 ph i hp _ hs _ ih =>
    rcases List.eq_nil_or_concat b with rfl | ⟨b', x, rfl⟩
    · have := List.append_inj' hl rfl
      obtain ⟨rfl, h2⟩ := this
      cases h2
      exact hp.marked e (Or.inl hs)
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hl
      exact ih (List.append_inj' hl rfl).1
  | endB _ _ ih => exact ih hl

/-- **An effect runs again only because of another effect** (legacy.lifecycle.self-write). Between two
    runs of an effect in one flush, another effect changed a source that the effect had recorded: its own
    writes never make it run again. -/
theorem Path.rerun {st st' : MState S V} {l} (h : Path M st l st') {a m b s1 s2 e}
    (hl : l = a ++ (s1, e) :: (m ++ (s2, e) :: b)) :
    ∃ m1 s j m2, m = m1 ++ (s, j) :: m2 ∧ j ≠ e ∧ Hits M s j e := by
  have hl' : l = (a ++ (s1, e) :: m) ++ (s2, e) :: b := by simp [hl]
  rcases h.cause hl' with ⟨_, hn⟩ | ⟨a', s, j, b', h1, hj, hh, hn⟩
  · simp at hn
  · rcases List.append_eq_append_iff.mp h1 with ⟨c, rfl, h2⟩ | ⟨c, rfl, h2⟩
    · cases c with
      | nil => simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2; exact absurd h2.1.2.symm hj
      | cons x c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact ⟨c, s, j, b', h2.2, hj, hh⟩
    · exfalso
      cases c with
      | nil => simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2; exact hj h2.1.2
      | cons x c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact hn (by rw [h2.2]; simp)

/-! ## Dirty effects run -/

omit [DecidableEq S] [DecidableEq V] in
theorem foldl_visit (f : MState S V → Nat → MState S V) (e : Nat)
    (keep : ∀ st j, j ≠ e → st.stale e = true → (f st j).stale e = true)
    (fire : ∀ st, st.stale e = true → (f st e).trace = st.trace ++ [e])
    (pre : ∀ st j, ∃ T, (f st j).trace = st.trace ++ T) :
    ∀ (L : List Nat) (st : MState S V), st.stale e = true → e ∈ L →
      ∃ A B, (L.foldl f st).trace = st.trace ++ A ++ e :: B
  | [], _, _, h => by cases h
  | j :: L, st, hs, hm => by
    have pre' : ∀ (L : List Nat) (st : MState S V), ∃ T, (L.foldl f st).trace = st.trace ++ T := by
      intro L
      induction L with
      | nil => intro st; exact ⟨[], by simp⟩
      | cons j L ih =>
        intro st
        obtain ⟨T1, h1⟩ := pre st j
        obtain ⟨T2, h2⟩ := ih (f st j)
        exact ⟨T1 ++ T2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩
    by_cases hj : j = e
    · subst hj
      obtain ⟨T, hT⟩ := pre' L (f st j)
      exact ⟨[], T, by rw [List.foldl_cons, hT, fire st hs]; simp⟩
    · obtain ⟨T, hT⟩ := pre st j
      obtain ⟨A, B, h⟩ := foldl_visit f e keep fire pre L (f st j) (keep st j hj hs)
        ((List.mem_cons.mp hm).resolve_left (Ne.symm hj))
      exact ⟨T ++ A, B, by rw [List.foldl_cons, h, hT]; simp⟩

theorem travStep_pre (st : MState S V) (j : Nat) : ∃ T, (travStep M st j).trace = st.trace ++ T := by
  rcases travStep_cases (M := M) st j with h | ⟨_, _, _, h⟩ <;> rw [h]
  · exact ⟨[], by simp⟩
  · exact ⟨[j], runEff_trace M _ _ _⟩

theorem userStep_pre (st : MState S V) (j : Nat) : ∃ T, (userStep M st j).trace = st.trace ++ T := by
  rcases userStep_cases (M := M) st j with h | ⟨_, _, _, h⟩ <;> rw [h]
  · exact ⟨[], by simp⟩
  · exact ⟨[j], runEff_trace M _ _ _⟩

theorem travStep_keep (st : MState S V) (j e : Nat) (h : j ≠ e) (hs : st.stale e = true) :
    (travStep M st j).stale e = true := by
  rcases travStep_cases (M := M) st j with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
  · exact hs
  · exact (runEff_stale M _ _ _ _ (Ne.symm h)).mpr (Or.inl hs)

theorem userStep_keep (st : MState S V) (j e : Nat) (h : j ≠ e) (hs : st.stale e = true) :
    (userStep M st j).stale e = true := by
  rcases userStep_cases (M := M) st j with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
  · exact hs
  · exact (runEff_stale M _ _ _ _ (Ne.symm h)).mpr (Or.inl hs)

/-- **A dirty effect runs in the next batch** (sec-processbatch, legacy.lifecycle.triggers). -/
theorem batch_runs (st : MState S V) (e : Nat) (he : e < M.n) (ho : M.once e = false)
    (hs : st.stale e = true) : ∃ A B, (batch M st).trace = st.trace ++ A ++ e :: B := by
  have hm := List.mem_range.mpr he
  show ∃ A B, (userPhase M (traverse M st)).trace = _
  cases hu : M.user e
  · obtain ⟨A, B, h⟩ := foldl_visit (travStep M) e (fun st j => travStep_keep st j e)
      (fun st hs => by unfold travStep; simp [hu, ho, hs, runEff_trace]) travStep_pre _ st hs hm
    have pre' : ∀ (L : List Nat) (st : MState S V), ∃ T, (L.foldl (userStep M) st).trace = st.trace ++ T := by
      intro L
      induction L with
      | nil => intro st; exact ⟨[], by simp⟩
      | cons j L ih =>
        intro st
        obtain ⟨T1, h1⟩ := userStep_pre (M := M) st j
        obtain ⟨T2, h2⟩ := ih (userStep M st j)
        exact ⟨T1 ++ T2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩
    obtain ⟨T, hT⟩ := pre' (List.range M.n) (traverse M st)
    exact ⟨A, B ++ T, by unfold userPhase; rw [hT]; unfold traverse; rw [h]; simp⟩
  · have keep' : ∀ (L : List Nat) (st : MState S V), st.stale e = true →
        (L.foldl (travStep M) st).stale e = true := by
      intro L
      induction L with
      | nil => intro _ h; exact h
      | cons j L ih =>
        intro st h
        apply ih
        by_cases hj : j = e
        · subst hj; unfold travStep; simp [hu, h]
        · exact travStep_keep st j e hj h
    have pre' : ∀ (L : List Nat) (st : MState S V), ∃ T, (L.foldl (travStep M) st).trace = st.trace ++ T := by
      intro L
      induction L with
      | nil => intro st; exact ⟨[], by simp⟩
      | cons j L ih =>
        intro st
        obtain ⟨T1, h1⟩ := travStep_pre (M := M) st j
        obtain ⟨T2, h2⟩ := ih (travStep M st j)
        exact ⟨T1 ++ T2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩
    obtain ⟨T, hT⟩ := pre' (List.range M.n) st
    obtain ⟨A, B, h⟩ := foldl_visit (userStep M) e (fun st j => userStep_keep st j e)
      (fun st hs => by unfold userStep; simp [hu, ho, hs, runEff_trace]) userStep_pre _ (traverse M st)
      (keep' _ st hs) hm
    exact ⟨T ++ A, B, by unfold userPhase; rw [h]; unfold traverse; rw [hT]; simp⟩

omit [DecidableEq S] [DecidableEq V] in
theorem pending_iff (st : MState S V) :
    pending M st = true ↔ ∃ e, e < M.n ∧ M.once e = false ∧ st.stale e = true := by
  simp only [pending, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact ⟨fun ⟨e, h1, h2, h3⟩ => ⟨e, h1, h3, h2⟩, fun ⟨e, h1, h2, h3⟩ => ⟨e, h1, h3, h2⟩⟩

/-- A dirty effect runs in the next flush. -/
theorem flush_runs (f : Nat) (st : MState S V) (e : Nat) (he : e < M.n) (ho : M.once e = false)
    (hs : st.stale e = true) : ∃ A B, (flush M (f + 1) st).trace = st.trace ++ A ++ e :: B := by
  unfold flush
  rw [ite_eq_left ((pending_iff st).mpr ⟨e, he, ho, hs⟩)]
  obtain ⟨A, B, h⟩ := batch_runs st e he ho hs
  obtain ⟨l, hl⟩ := flush_path (M := M) f (batch M st)
  exact ⟨A, B ++ l.map Prod.snd, by rw [hl.trace, h]; simp⟩

/-- Nothing happens in a flush if no effect is dirty. -/
theorem flush_idle (f : Nat) (st : MState S V) (h : pending M st = false) : flush M f st = st := by
  cases f with
  | zero => rfl
  | succ f => unfold flush; rw [ite_eq_right]; simp [h]

/-! ## Reachable states -/

/-- The states of the executions: after the creation, after a batch, and after writes from outside of the
    effects that satisfy `X` in the state in which they are made. -/
inductive Reach (M : Sys S V) (X : Env S V → List (S × V) → Prop) (env0 : Env S V) : MState S V → Prop where
  | init : Reach M X env0 (creation M (start env0))
  | batch {st} : Reach M X env0 st → Reach M X env0 (Pkg91AnnexBLegacy13.batch M st)
  | ext {st} (ws : List (S × V)) : X st.env ws → Reach M X env0 st → Reach M X env0 (external M ws st)

variable {X : Env S V → List (S × V) → Prop} {env0 : Env S V}

theorem Reach.flush {st : MState S V} (h : Reach M X env0 st) : ∀ f, Reach M X env0 (flush M f st)
  | 0 => h
  | f + 1 => by
    unfold Pkg91AnnexBLegacy13.flush
    split
    · exact Reach.flush (.batch h) f
    · exact h

/-- A property of states that every kind of step keeps. -/
theorem Reach.induct {st : MState S V} (h : Reach M X env0 st) (Q : MState S V → Prop) (h0 : Q (start env0))
    (hr : ∀ ph e st, Q st → Q (runEff M ph e st)) (he : ∀ st, Q st → Q (endBatch st))
    (hx : ∀ ws st, X st.env ws → Q st → Q (external M ws st)) : Q st := by
  have fold : ∀ (f : MState S V → Nat → MState S V), (∀ st e, Q st → Q (f st e)) →
      ∀ (L : List Nat) (st : MState S V), Q st → Q (L.foldl f st) := by
    intro f hf L
    induction L with
    | nil => intro _ h; exact h
    | cons e L ih => intro st h; exact ih _ (hf st e h)
  induction h with
  | init =>
    refine fold _ (fun st e h => ?_) _ _ h0
    unfold createStep; split
    · exact hr _ _ _ h
    · exact h
  | batch _ ih =>
    refine he _ (fold _ (fun st e h => ?_) _ _ (fold _ (fun st e h => ?_) _ _ ih))
    · rcases userStep_cases (M := M) st e with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
      · exact h
      · exact hr _ _ _ h
    · rcases travStep_cases (M := M) st e with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
      · exact h
      · exact hr _ _ _ h
  | ext ws hX _ ih => exact hx _ _ hX ih

/-- **What an effect has recorded** (sec-commitdependencies): the sources that its last run read, with the
    values at that run. -/
theorem Reach.recorded {st : MState S V} (h : Reach M X env0 st) (e : Nat) :
    (st.last e = none ∧ st.deps e = []) ∨ ∃ env, st.last e = some env ∧ st.deps e = M.reads e env := by
  refine h.induct (fun st => (st.last e = none ∧ st.deps e = []) ∨
    ∃ env, st.last e = some env ∧ st.deps e = M.reads e env) (Or.inl ⟨rfl, rfl⟩) ?_ (fun _ h => h) ?_
  · intro ph i st h
    rw [runEff_last, runEff_deps]
    by_cases hi : e = i
    · subst hi; exact Or.inr ⟨st.env, by simp [setAt], by simp [setAt]⟩
    · simpa [setAt, hi] using h
  · intro ws st _ h; rw [external_eq]; exact h

theorem Reach.next {st : MState S V} (h : Reach M X env0 st) (e : Nat) : st.next e = false := by
  induction h with
  | init =>
    have : ∀ (L : List Nat) (st : MState S V), st.next e = false →
        (L.foldl (createStep M) st).next e = false := by
      intro L
      induction L with
      | nil => intro _ h; exact h
      | cons i L ih =>
        intro st h
        apply ih
        unfold createStep; split
        · by_cases hi : e = i
          · subst hi; exact (runEff_self M _ _ _).2
          · apply Bool.eq_false_iff.mpr
            rw [ne_eq, runEff_next M _ _ _ _ hi]
            simp [h, markNext]
        · exact h
    exact this _ _ rfl
  | batch _ _ => rfl
  | ext ws _ _ ih => rw [external_eq]; exact ih

/-- The values that an effect saw at the end of its last run are the current ones, for the sources that it
    recorded and for those in `P e`. -/
def Agrees (M : Sys S V) (P : Nat → S → Prop) (st : MState S V) (e : Nat) : Prop :=
  ∃ env, st.last e = some env ∧ ∀ s, s ∈ st.deps e ∨ P e s →
    st.env s = applyW env (M.body e env) s

/-- Only `e` writes the sources in `P e`, after it has run. -/
def Private (M : Sys S V) (X : Env S V → List (S × V) → Prop) (P : Nat → S → Prop) : Prop :=
  (∀ e j, j ≠ e → (e < j ∨ M.once j = false) → ∀ env, ∀ w ∈ M.body j env, ¬ P e w.1) ∧
    ∀ e env ws, X env ws → ∀ w ∈ ws, ¬ P e w.1

theorem runEff_agrees {P : Nat → S → Prop} (ph : Phase) (e : Nat) (st : MState S V) :
    Agrees M P (runEff M ph e st) e := by
  refine ⟨st.env, by rw [runEff_last]; simp [setAt], ?_⟩
  intro s _; rw [runEff_env]

theorem runEff_other_agrees {P : Nat → S → Prop} {ph : Phase} {i e : Nat} {st : MState S V} (hi : e ≠ i)
    (hP : ∀ env, ∀ w ∈ M.body i env, ¬ P e w.1) (hh : ¬ Hits M st i e) (h : Agrees M P st e) :
    Agrees M P (runEff M ph i st) e := by
  obtain ⟨env, h1, h2⟩ := h
  refine ⟨env, by rw [runEff_last]; simpa [setAt, hi] using h1, ?_⟩
  intro s hs
  rw [runEff_deps] at hs
  simp only [setAt, hi, ↓reduceIte] at hs
  rw [← h2 s hs, runEff_env]
  rcases hs with hs | hs
  · exact not_changed fun hc => hh ⟨s, hc, hs⟩
  · exact applyW_keep fun w hw e => hP _ w hw (e ▸ hs)

/-- An effect is dirty, or marked for the next batch, or saw the current values. -/
def Ok (M : Sys S V) (P : Nat → S → Prop) (st : MState S V) (e : Nat) : Prop :=
  st.stale e = true ∨ st.next e = true ∨ Agrees M P st e

theorem run_ok {P : Nat → S → Prop} (hP : Private M X P) {ph : Phase} {i e : Nat} {st : MState S V}
    (hj : e < i ∨ M.once i = false ∨ st.stale e = true) (h : Ok M P st e) :
    Ok M P (runEff M ph i st) e := by
  by_cases hi : e = i
  · subst hi; exact Or.inr (Or.inr (runEff_agrees ph e st))
  · unfold Ok
    rw [runEff_stale M ph i e st hi, runEff_next M ph i e st hi]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · by_cases hs : st.stale e = true
      · exact Or.inl (Or.inl hs)
      · by_cases hh : Hits M st i e
        · cases ph
          · exact Or.inl (Or.inr ⟨hh, rfl⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨hh, rfl⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨hh, rfl⟩))
        · refine Or.inr (Or.inr (runEff_other_agrees hi (hP.1 e i (Ne.symm hi) ?_) hh h))
          rcases hj with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hs

omit [DecidableEq S] [DecidableEq V] in
theorem foldl_range_inv {f : MState S V → Nat → MState S V} (Q : Nat → MState S V → Prop) (n : Nat)
    (hf : ∀ m st, m < n → Q m st → Q (m + 1) (f st m)) :
    ∀ st, Q 0 st → Q n ((List.range n).foldl f st) := by
  have : ∀ m st, m ≤ n → Q 0 st → Q m ((List.range m).foldl f st) := by
    intro m
    induction m with
    | zero => intro st _ h; exact h
    | succ m ih =>
      intro st hm h
      rw [List.range_succ, List.foldl_append]
      exact hf m _ hm (ih st (Nat.le_of_succ_le hm) h)
  exact fun st h => this n st (Nat.le_refl n) h

theorem batch_ok {P : Nat → S → Prop} (hP : Private M X P) {st : MState S V}
    (h : ∀ e, e < M.n → M.once e = false → Ok M P st e) (e : Nat) (he : e < M.n) (ho : M.once e = false) :
    Ok M P (batch M st) e := by
  have h1 : (∀ e, M.once e = false → e < M.n → Ok M P (traverse M st) e ∧
      (M.user e = false → (traverse M st).stale e = false)) := by
    have := foldl_range_inv (f := travStep M) (fun m st => ∀ e, M.once e = false → e < M.n → Ok M P st e ∧
      (M.user e = false → e < m → st.stale e = false)) M.n ?_ st
      (fun e ho he => ⟨h e he ho, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    · exact fun e ho he => ⟨(this e ho he).1, fun hu => (this e ho he).2 hu he⟩
    · intro m st hm ih e ho he
      obtain ⟨i1, i2⟩ := ih e ho he
      rcases travStep_cases (M := M) st m with h1 | ⟨hum, hom, hs, h1⟩
      · refine ⟨by rw [h1]; exact i1, fun hu hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · rw [h1]; exact i2 hu hl
        · cases hs : st.stale e
          · rw [h1]; exact hs
          · unfold travStep; simp [hu, ho, hs, (runEff_self M _ _ _).1]
      · rw [h1]
        refine ⟨run_ok hP (Or.inr (Or.inl hom)) i1, fun hu hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · apply Bool.eq_false_iff.mpr
          rw [ne_eq, runEff_stale M _ _ _ _ (Nat.ne_of_lt hl)]
          simp [i2 hu hl, markNow, hu, Nat.not_lt.mpr (Nat.le_of_lt hl)]
        · exact (runEff_self M _ _ _).1
  have h2 : ∀ e, M.once e = false → e < M.n → Ok M P (userPhase M (traverse M st)) e ∧
      (userPhase M (traverse M st)).stale e = false := by
    have := foldl_range_inv (f := userStep M) (fun m st => ∀ e, M.once e = false → e < M.n → Ok M P st e ∧
      ((M.user e = false ∨ e < m) → st.stale e = false)) M.n ?_ (traverse M st)
      (fun e ho he => ⟨(h1 e ho he).1, fun h => h.elim (h1 e ho he).2 fun h => absurd h (Nat.not_lt_zero _)⟩)
    · exact fun e ho he => ⟨(this e ho he).1, (this e ho he).2 (Or.inr he)⟩
    · intro m st hm ih e ho he
      obtain ⟨i1, i2⟩ := ih e ho he
      rcases userStep_cases (M := M) st m with h1 | ⟨hum, hom, hs, h1⟩
      · refine ⟨by rw [h1]; exact i1, fun hl => ?_⟩
        rcases hl with hu | hl
        · rw [h1]; exact i2 (Or.inl hu)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
          · rw [h1]; exact i2 (Or.inr hl)
          · cases hu : M.user e
            · rw [h1]; exact i2 (Or.inl hu)
            · cases hs : st.stale e
              · rw [h1]; exact hs
              · unfold userStep; simp [hu, ho, hs, (runEff_self M _ _ _).1]
      · rw [h1]
        refine ⟨run_ok hP (Or.inr (Or.inl hom)) i1, fun hl => ?_⟩
        by_cases hem : e = m
        · subst hem; exact (runEff_self M _ _ _).1
        · apply Bool.eq_false_iff.mpr
          rw [ne_eq, runEff_stale M _ _ _ _ hem]
          have : st.stale e = false := i2 (hl.imp id fun h => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hem)
          simp [this, markNow]
  obtain ⟨h3, h4⟩ := h2 e ho he
  rcases h3 with h3 | h3 | h3
  · rw [h4] at h3; cases h3
  · exact Or.inl h3
  · exact Or.inr (Or.inr h3)

/-- **Clean effects saw the current values** (sec-commitdependencies, sec-markreactions). In every
    reachable state, every effect is dirty, or every source that it recorded has the value that it had at
    the end of the last run of the effect. -/
theorem Reach.good {P : Nat → S → Prop} (hP : Private M X P) {st : MState S V} (h : Reach M X env0 st)
    (e : Nat) (he : e < M.n) (ho : M.once e = false) : st.stale e = true ∨ Agrees M P st e := by
  have key : ∀ e, e < M.n → M.once e = false → Ok M P st e := by
    induction h with
    | init =>
      have := foldl_range_inv (f := createStep M) (fun m st => ∀ e, e < M.n → M.once e = false →
        Ok M P st e ∧ ((m ≤ e ∨ M.user e = true) → st.stale e = true)) M.n ?_ (start env0)
        (fun e _ _ => ⟨Or.inl rfl, fun _ => rfl⟩)
      · exact fun e he ho => (this e he ho).1
      · intro m st hm ih e he ho
        obtain ⟨i1, i2⟩ := ih e he ho
        unfold createStep
        split
        · rename_i hum
          refine ⟨run_ok hP ?_ i1, fun hl => ?_⟩
          · by_cases h : e < m
            · exact Or.inl h
            · exact Or.inr (Or.inr (i2 (Or.inl (Nat.not_lt.mp h))))
          · have hem : e ≠ m := by
              rintro rfl
              rcases hl with hl | hl
              · exact absurd hl (Nat.not_succ_le_self _)
              · simp [hl] at hum
            exact (runEff_stale M _ _ _ _ hem).mpr
              (Or.inl (i2 (hl.imp (fun h => Nat.le_of_succ_le h) id)))
        · refine ⟨i1, fun hl => i2 (hl.imp (fun h => Nat.le_of_succ_le h) id)⟩
    | batch _ ih => exact batch_ok hP ih
    | @ext st ws hX _ ih =>
      intro e he ho
      rcases ih e he ho with h | h | ⟨env, h1, h2⟩
      · exact Or.inl ((external_stale M ws st e he).mpr (Or.inl h))
      · exact Or.inr (Or.inl (by rw [external_eq]; exact h))
      · by_cases hh : ∃ s ∈ changed st.env ws, s ∈ st.deps e
        · exact Or.inl ((external_stale M ws st e he).mpr (Or.inr hh))
        · refine Or.inr (Or.inr ⟨env, by rw [external_eq]; exact h1, ?_⟩)
          intro s hs
          rw [external_eq] at hs ⊢
          rw [← h2 s hs]
          rcases hs with hs | hs
          · exact not_changed fun hc => hh ⟨s, hc, hs⟩
          · exact applyW_keep fun w hw e => hP.2 _ _ ws hX w hw (e ▸ hs)
  rcases key e he ho with h1 | h1 | h1
  · exact Or.inl h1
  · rw [h.next e] at h1; cases h1
  · exact Or.inr h1

/-! ## Creation -/

/-- **A source exists from its creation on**: if every run of entry `j`, which is not a user effect,
    leaves `s` existing, then `s` exists in every reachable state, and it existed at the last run of every
    entry after `j` and of every user effect. -/
theorem Reach.created {st : MState S V} (h : Reach M X env0 st) {j : Nat} {s : S} (hj : j < M.n)
    (hu : M.user j = false) (hc : ∀ env, (applyW env (M.body j env) s).isSome) :
    (st.env s).isSome ∧ ∀ e, (j < e ∨ M.user e = true) → ∀ env, st.last e = some env → (env s).isSome := by
  have step : ∀ ph i st, ((st.env s).isSome ∧
      ∀ e, (j < e ∨ M.user e = true) → ∀ env, st.last e = some env → (env s).isSome) →
      (((runEff M ph i st).env s).isSome ∧ ∀ e, (j < e ∨ M.user e = true) → ∀ env,
        (runEff M ph i st).last e = some env → (env s).isSome) := by
    intro ph i st ⟨h1, h2⟩
    refine ⟨by rw [runEff_env]; exact applyW_some h1, ?_⟩
    intro e he env hl
    rw [runEff_last] at hl
    by_cases hi : e = i
    · subst hi; simp only [setAt, ↓reduceIte, Option.some.injEq] at hl; rw [← hl]; exact h1
    · simp only [setAt, hi, ↓reduceIte] at hl; exact h2 e he env hl
  induction h with
  | init =>
    have := foldl_range_inv (f := createStep M) (fun m st =>
      (j < m → ((st.env s).isSome ∧
        ∀ e, (j < e ∨ M.user e = true) → ∀ env, st.last e = some env → (env s).isSome)) ∧
      (∀ e, (m ≤ e ∨ M.user e = true) → st.last e = none)) M.n ?_ (start env0)
      ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    · exact this.1 hj
    · intro m st hm ⟨i1, i2⟩
      unfold createStep
      cases hum : M.user m
      · simp only [Bool.not_false, ↓reduceIte]
        refine ⟨fun hl => ?_, fun e he => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
          · exact step _ _ _ (i1 hl)
          · refine ⟨by rw [runEff_env]; exact hc _, fun e he env hle => ?_⟩
            rw [runEff_last] at hle
            have hej : e ≠ j := by
              rintro rfl
              rcases he with he | he
              · exact absurd he (Nat.lt_irrefl _)
              · rw [hum] at he; cases he
            simp only [setAt, hej, ↓reduceIte] at hle
            rw [i2 e (he.imp Nat.le_of_lt id)] at hle; cases hle
        · have hem : e ≠ m := by
            rintro rfl
            rcases he with he | he
            · exact absurd he (Nat.not_succ_le_self _)
            · rw [hum] at he; cases he
          rw [runEff_last]; simp only [setAt, hem, ↓reduceIte]
          exact i2 e (he.imp Nat.le_of_succ_le id)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hl => ?_, fun e he => i2 e (he.imp Nat.le_of_succ_le id)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · exact i1 hl
        · rw [hu] at hum; cases hum
  | @batch st _ ih =>
    have fold : ∀ (f : MState S V → Nat → MState S V), (∀ st e, f st e = st ∨ ∃ ph, f st e = runEff M ph e st) →
        ∀ (L : List Nat) (st : MState S V), ((st.env s).isSome ∧
          ∀ e, (j < e ∨ M.user e = true) → ∀ env, st.last e = some env → (env s).isSome) →
        (((L.foldl f st).env s).isSome ∧ ∀ e, (j < e ∨ M.user e = true) → ∀ env,
          (L.foldl f st).last e = some env → (env s).isSome) := by
      intro f hf L
      induction L with
      | nil => intro _ h; exact h
      | cons e L ih =>
        intro st h
        apply ih
        rcases hf st e with h1 | ⟨ph, h1⟩ <;> rw [h1]
        · exact h
        · exact step _ _ _ h
    exact fold _ (fun st e => (userStep_cases (M := M) st e).imp id fun ⟨_, _, _, h⟩ => ⟨_, h⟩) _ _
      (fold _ (fun st e => (travStep_cases (M := M) st e).imp id fun ⟨_, _, _, h⟩ => ⟨_, h⟩) _ _ ih)
  | ext ws _ _ ih =>
    rw [external_eq]
    exact ⟨applyW_some ih.1, ih.2⟩

/-- During the creation, a source that no entry before `e` creates did not exist when `e` ran. -/
theorem creation_absent {e : Nat} {s : S} (he : e < M.n) (hu : M.user e = false) (h0 : env0 s = none)
    (hw : ∀ j, j < e → ∀ env : Env S V, env s = none → applyW env (M.body j env) s = none) :
    ∃ env, (creation M (start env0)).last e = some env ∧ env s = none := by
  have := foldl_range_inv (f := createStep M) (fun m st =>
    (m ≤ e → st.env s = none) ∧ (e < m → ∃ env, st.last e = some env ∧ env s = none)) M.n ?_ (start env0)
    ⟨fun _ => h0, fun h => absurd h (Nat.not_lt_zero _)⟩
  · exact this.2 he
  · intro m st hm ⟨i1, i2⟩
    unfold createStep
    cases hum : M.user m
    · simp only [Bool.not_false, ↓reduceIte]
      refine ⟨fun hl => ?_, fun hl => ?_⟩
      · rw [runEff_env]; exact hw m hl _ (i1 (Nat.le_of_succ_le hl))
      · rw [runEff_last]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · simp only [setAt, Nat.ne_of_lt hl, ↓reduceIte]; exact i2 hl
        · exact ⟨st.env, by simp [setAt], i1 (Nat.le_refl _)⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hl => i1 (Nat.le_of_succ_le hl), fun hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact i2 hl
      · rw [hu] at hum; cases hum

/-- A source that exists when a flush starts existed at every run of the flush. -/
theorem Path.last_some {st st' : MState S V} {l} (h : Path M st l st') {s : S} (hs : (st.env s).isSome) :
    (st'.env s).isSome ∧ ∀ e, e ∈ l.map Prod.snd → ∃ env, st'.last e = some env ∧ (env s).isSome := by
  induction h with
  | nil => exact ⟨hs, by simp⟩
  | @run l st1 ph i _ _ _ _ ih =>
    refine ⟨by rw [runEff_env]; exact applyW_some ih.1, fun e he => ?_⟩
    rw [runEff_last]
    by_cases hi : e = i
    · exact ⟨st1.env, by simp [setAt, hi], ih.1⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, hi,
        or_false] at he
      obtain ⟨env, h1, h2⟩ := ih.2 e he
      exact ⟨env, by simpa [setAt, hi] using h1, h2⟩
  | endB _ _ ih => exact ih

/-- An effect that does not run keeps its last run and what it recorded. -/
theorem Path.not_run {st st' : MState S V} {l} (h : Path M st l st') {e : Nat} (he : e ∉ l.map Prod.snd) :
    st'.last e = st.last e ∧ st'.deps e = st.deps e := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @run l st1 ph i _ _ _ _ ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
      not_or] at he
    rw [runEff_last, runEff_deps]
    simpa [setAt, he.2] using ih he.1
  | endB _ _ ih => exact ih he

/-! ## Logs -/

/-- If each run of an entry `e` appends `t e` to a log `L` kept in the sources, then the log grows by the
    entries of the runs, in order. -/
theorem Path.log {α : Type} {L : Env S V → List α} {t : Nat → List α}
    (hL : ∀ e, e < M.n → ∀ env, L (applyW env (M.body e env)) = L env ++ t e) {st st' : MState S V} {l}
    (h : Path M st l st') : L st'.env = L st.env ++ (l.map Prod.snd).flatMap t := by
  induction h with
  | nil => simp
  | run ph e _ hn _ _ ih => rw [runEff_env, hL e hn, ih]; simp
  | endB _ _ ih => exact ih

/-! ## A user effect that writes -/

/-- **A write of a user effect runs the dependents in the next batch** (sec-scheduleeffect step 3,
    legacy.lifecycle.self-write): if, among the user effects of a batch, the run of `a` changes a source
    that an effect `b` that is not a user effect had recorded, then `b` is dirty after the batch, so it
    runs in the next batch of the flush, after `a`. -/
theorem user_write_next (st : MState S V) (A B : List Nat) (a b : Nat) (hsplit : List.range M.n = A ++ a :: B)
    (hua : M.user a = true) (hoa : M.once a = false) (hub : M.user b = false)
    (hs : (A.foldl (userStep M) (traverse M st)).stale a = true)
    (hh : Hits M (A.foldl (userStep M) (traverse M st)) a b) : (batch M st).stale b = true := by
  show (userPhase M (traverse M st)).next b = true
  have hba : b ≠ a := by rintro rfl; rw [hua] at hub; cases hub
  unfold userPhase
  rw [hsplit, List.foldl_append, List.foldl_cons]
  generalize A.foldl (userStep M) (traverse M st) = t at *
  have h1 : (userStep M t a).next b = true := by
    unfold userStep; simp only [hua, hoa, hs, Bool.not_false, Bool.and_self, ↓reduceIte]
    exact (runEff_next M _ _ _ _ hba).mpr (Or.inr ⟨hh, rfl⟩)
  clear hsplit
  generalize userStep M t a = t' at h1
  induction B generalizing t' with
  | nil => exact h1
  | cons j B ih =>
    apply ih
    rcases userStep_cases (M := M) t' j with h | ⟨huj, _, _, h⟩ <;> rw [h]
    · exact h1
    · have : b ≠ j := by rintro rfl; rw [huj] at hub; cases hub
      exact (runEff_next M _ _ _ _ this).mpr (Or.inl h1)

/-! ## More about the runs of a flush -/

theorem changed_append (env : Env S V) : ∀ (a b : List (S × V)),
    changed env (a ++ b) = changed env a ++ changed (applyW env a) b
  | [], _ => rfl
  | w :: a, b => by
    simp only [List.cons_append, changed, applyW_cons]
    split
    · rename_i h; rw [changed_append env a b, upd_same h]
    · rw [changed_append _ a b, List.cons_append]

/-- **A change by another effect is not lost** (sec-markreactions, sec-processbatch,
    legacy.lifecycle.self-write): if a run of `a` changes a source that `b` had recorded, `b` runs later in
    the flush, or it is still dirty. -/
theorem Path.hit_later {st st' : MState S V} {l} (h : Path M st l st') {x y s a b} (hl : l = x ++ (s, a) :: y)
    (hb : b < M.n) (ho : M.once b = false) (hab : b ≠ a) (hh : Hits M s a b) :
    b ∈ y.map Prod.snd ∨ st'.stale b = true ∨ st'.next b = true := by
  induction h generalizing y with
  | nil => simp at hl
  | @run l st1 ph i _ _ _ _ ih =>
    by_cases hbi : b = i
    · subst hbi
      rcases List.eq_nil_or_concat y with rfl | ⟨y', z, rfl⟩
      · have := (List.append_inj' hl rfl).2; simp only [List.cons.injEq, Prod.mk.injEq] at this
        exact absurd this.1.2 hab
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hl
        have := (List.append_inj' hl rfl).2; simp only [List.cons.injEq] at this
        refine Or.inl ?_
        rw [List.concat_eq_append, ← this.1]; simp
    · rw [runEff_stale M ph i b st1 hbi, runEff_next M ph i b st1 hbi]
      rcases List.eq_nil_or_concat y with rfl | ⟨y', z, rfl⟩
      · have := (List.append_inj' hl rfl).2; simp only [List.cons.injEq, Prod.mk.injEq] at this
        obtain ⟨⟨rfl, rfl⟩, _⟩ := this
        cases ph
        · exact Or.inr (Or.inl (Or.inr ⟨hh, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hh, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hh, rfl⟩))
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hl
        rcases ih (List.append_inj' hl rfl).1 with h | h | h
        · exact Or.inl (by rw [List.concat_eq_append, List.map_append]; exact List.mem_append_left _ h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
  | endB _ hc ih =>
    rcases ih hl with h | h | h
    · exact Or.inl h
    · rw [hc b hb ho] at h; cases h
    · exact Or.inr (Or.inl h)

/-- If a source has another value after some runs, one of the runs changed it. -/
theorem Path.changer {st st' : MState S V} {l} (h : Path M st l st') {s : S} (hc : st'.env s ≠ st.env s) :
    ∃ x s1 j y, l = x ++ (s1, j) :: y ∧ j < M.n ∧ M.once j = false ∧ s ∈ changed s1.env (M.body j s1.env) := by
  induction h with
  | nil => exact absurd rfl hc
  | @run l st1 ph e _ hn _ ho ih =>
    by_cases h1 : st1.env s = st.env s
    · refine ⟨l, st1, e, [], rfl, hn, ho, changed_of_ne ?_⟩
      rw [runEff_env] at hc; rw [h1]; exact hc
    · obtain ⟨x, s1, j, y, rfl, h2⟩ := ih h1
      exact ⟨x, s1, j, y ++ [(st1, e)], by simp, h2⟩
  | endB _ _ ih => exact ih hc

/-- Only effects run in a flush. -/
theorem Path.effects {st st' : MState S V} {l} (h : Path M st l st') : ∀ x ∈ l, M.once x.2 = false := by
  induction h with
  | nil => simp
  | run ph e _ _ _ ho ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ho
  | endB _ _ ih => exact ih

/-- A property of states that runs and ends of batches keep holds along a flush. -/
theorem Path.inv {st st' : MState S V} {l} (h : Path M st l st') (Q : MState S V → Prop) (h0 : Q st)
    (hr : ∀ ph e st, e < M.n → M.once e = false → Q st → Q (runEff M ph e st))
    (he : ∀ st, Q st → Q (endBatch st)) : Q st' ∧ ∀ x ∈ l, Q x.1 := by
  induction h with
  | nil => exact ⟨h0, by simp⟩
  | @run l st1 ph i _ hn _ ho ih =>
    refine ⟨hr _ _ _ hn ho ih.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ih.2 x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ih.1
  | endB _ _ ih => exact ⟨he _ ih.1, ih.2⟩

/-- **Changes that stay in a class of effects**: if the dirty effects are in `C`, and the effects of `C`
    keep the invariant `I` of the values and never change a source that an effect outside of `C` has
    recorded, then only effects of `C` run. -/
theorem Path.closed {st st' : MState S V} {l} (h : Path M st l st') (C : Nat → Prop) (I : Env S V → Prop)
    (h0 : I st.env) (hs : ∀ e, e < M.n → M.once e = false → st.stale e = true ∨ st.next e = true → C e)
    (hI : ∀ i, i < M.n → M.once i = false → C i → ∀ env, I env → I (applyW env (M.body i env)))
    (hh : ∀ i, i < M.n → M.once i = false → C i → ∀ env, I env → ∀ j, j < M.n → M.once j = false → ¬ C j →
      ∀ s ∈ changed env (M.body i env), s ∉ st.deps j) :
    (∀ x ∈ l, C x.2) ∧ I st'.env := by
  suffices key : (∀ x ∈ l, C x.2) ∧ I st'.env ∧ (∀ e, e < M.n → M.once e = false →
      st'.stale e = true ∨ st'.next e = true → C e) ∧ ∀ j, ¬ C j → st'.deps j = st.deps j from ⟨key.1, key.2.1⟩
  induction h with
  | nil => exact ⟨by simp, h0, hs, fun _ _ => rfl⟩
  | @run l st1 ph i _ hn hd ho ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hCi := i3 i hn ho (Or.inl hd)
    refine ⟨fun x hx => ?_, by rw [runEff_env]; exact hI i hn ho hCi _ i2, fun e he hoe hd => ?_, fun j hj => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact i1 x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hCi
    · by_cases hei : e = i
      · rw [hei]; exact hCi
      · rw [runEff_stale M ph i e st1 hei, runEff_next M ph i e st1 hei] at hd
        apply Classical.byContradiction
        intro hC
        rcases hd with (hd | ⟨⟨s, h1, h2⟩, _⟩) | (hd | ⟨⟨s, h1, h2⟩, _⟩)
        · exact hC (i3 e he hoe (Or.inl hd))
        · exact hh i hn ho hCi _ i2 e he hoe hC s h1 (i4 e hC ▸ h2)
        · exact hC (i3 e he hoe (Or.inr hd))
        · exact hh i hn ho hCi _ i2 e he hoe hC s h1 (i4 e hC ▸ h2)
    · have : j ≠ i := by rintro rfl; exact hj hCi
      rw [runEff_deps]; simpa [setAt, this] using i4 j hj
  | endB _ _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    exact ⟨i1, i2, fun e he ho hd => i3 e he ho (Or.inr (by simpa [endBatch] using hd)), i4⟩

/-- A dirty effect is among the runs of the next flush. -/
theorem flush_dirty (f : Nat) (st : MState S V) (e : Nat) (he : e < M.n) (ho : M.once e = false)
    (hs : st.stale e = true) : ∃ l, Path M st l (flush M (f + 1) st) ∧ e ∈ l.map Prod.snd := by
  obtain ⟨l, hl⟩ := flush_path (M := M) (f + 1) st
  obtain ⟨A, B, h⟩ := flush_runs f st e he ho hs
  refine ⟨l, hl, ?_⟩
  rw [hl.trace, List.append_assoc] at h
  rw [List.append_cancel_left h]; simp

/-- After `mount`, every effect that is not a user effect has run. -/
theorem Reach.ran {st : MState S V} (h : Reach M X env0 st) {e : Nat} (he : e < M.n) (hu : M.user e = false) :
    ∃ env, st.last e = some env := by
  have hr : ∀ ph i st, (∃ env, st.last e = some env) → ∃ env, (runEff M ph i st).last e = some env := by
    intro ph i st h
    rw [runEff_last]
    by_cases hi : e = i
    · exact ⟨st.env, by simp [setAt, hi]⟩
    · simpa [setAt, hi] using h
  have fold : ∀ (f : MState S V → Nat → MState S V), (∀ st i, f st i = st ∨ ∃ ph, f st i = runEff M ph i st) →
      ∀ (L : List Nat) (st : MState S V), (∃ env, st.last e = some env) → ∃ env, (L.foldl f st).last e = some env := by
    intro f hf L
    induction L with
    | nil => intro _ h; exact h
    | cons i L ih =>
      intro st h
      refine ih _ ?_
      rcases hf st i with h1 | ⟨ph, h1⟩ <;> rw [h1]
      · exact h
      · exact hr _ _ _ h
  induction h with
  | init =>
    refine foldl_range_inv (f := createStep M) (fun m st => e < m → ∃ env, st.last e = some env) M.n ?_ (start env0)
      (fun h => absurd h (Nat.not_lt_zero _)) he
    intro m st _ ih hl
    unfold createStep
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · split
      · exact hr _ _ _ (ih hl)
      · exact ih hl
    · simp only [hu, Bool.not_false, ↓reduceIte]
      exact ⟨st.env, by rw [runEff_last]; simp [setAt]⟩
  | batch _ ih =>
    exact fold _ (fun st i => (userStep_cases (M := M) st i).imp id fun ⟨_, _, _, h⟩ => ⟨_, h⟩) _ _
      (fold _ (fun st i => (travStep_cases (M := M) st i).imp id fun ⟨_, _, _, h⟩ => ⟨_, h⟩) _ _ ih)
  | ext ws _ _ ih => rw [external_eq]; exact ih

/-- What existed at the last run of an effect exists. -/
theorem Reach.exist {st : MState S V} (h : Reach M X env0 st) :
    ∀ e env, st.last e = some env → ∀ s, (env s).isSome → (st.env s).isSome := by
  refine h.induct (fun st => ∀ e env, st.last e = some env → ∀ s, (env s).isSome → (st.env s).isSome)
    (fun e env h => by cases h) ?_ (fun _ h => h) ?_
  · intro ph i st h e env hl s hs
    rw [runEff_env]
    apply applyW_some
    rw [runEff_last] at hl
    by_cases hi : e = i
    · simp only [setAt, hi, ↓reduceIte, Option.some.injEq] at hl; rw [hl]; exact hs
    · simp only [setAt, hi, ↓reduceIte] at hl; exact h e env hl s hs
  · intro ws st _ h e env hl s hs
    rw [external_eq] at hl ⊢
    exact applyW_some (h e env hl s hs)

/-! ## Entries that only run at the creation -/

/-- An entry that is not a user effect and reads nothing: a derived, whose changes are computed by the code
    that causes them. -/
def Quiet (M : Sys S V) (e : Nat) : Prop := M.user e = false ∧ ∀ env, M.reads e env = []

theorem Path.quiet {st st' : MState S V} {l} (h : Path M st l st') {e : Nat}
    (h0 : st.stale e = false ∧ st.next e = false ∧ st.deps e = []) :
    e ∉ l.map Prod.snd ∧ st'.stale e = false ∧ st'.next e = false ∧ st'.deps e = [] := by
  induction h with
  | nil => exact ⟨by simp, h0⟩
  | @run l st1 ph i _ _ hd _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hi : e ≠ i := by rintro rfl; rw [i2] at hd; cases hd
    have hh : ¬ Hits M st1 i e := by rintro ⟨s, _, h⟩; rw [i4] at h; cases h
    refine ⟨by simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or]
               exact ⟨i1, hi⟩, ?_, ?_, ?_⟩
    · apply Bool.eq_false_iff.mpr; rw [ne_eq, runEff_stale M _ _ _ _ hi]; simp [i2, hh]
    · apply Bool.eq_false_iff.mpr; rw [ne_eq, runEff_next M _ _ _ _ hi]; simp [i3, hh]
    · rw [runEff_deps]; simpa [setAt, hi] using i4
  | endB _ _ ih => exact ⟨ih.1, ih.2.2.1, rfl, ih.2.2.2⟩

/-- **A quiet entry is never dirty after the creation**. -/
theorem Reach.quiet {st : MState S V} (h : Reach M X env0 st) {e : Nat} (he : e < M.n) (hq : Quiet M e) :
    st.stale e = false ∧ st.next e = false ∧ st.deps e = [] := by
  have hd : ∀ {st}, Reach M X env0 st → st.deps e = [] := fun h => by
    rcases h.recorded e with ⟨_, h⟩ | ⟨env, _, h⟩
    · exact h
    · rw [h, hq.2]
  refine ⟨?_, h.next e, hd h⟩
  induction h with
  | init =>
    refine (foldl_range_inv (f := createStep M) (fun m st => st.deps e = [] ∧ (e < m → st.stale e = false)) M.n ?_
      (start env0) ⟨rfl, fun h => absurd h (Nat.not_lt_zero _)⟩).2 he
    intro m st _ ⟨i1, i2⟩
    unfold createStep
    split
    · by_cases hem : e = m
      · subst hem
        exact ⟨by rw [runEff_deps]; simp [setAt, hq.2], fun _ => (runEff_self M _ _ _).1⟩
      · refine ⟨by rw [runEff_deps]; simpa [setAt, hem] using i1, fun hl => ?_⟩
        apply Bool.eq_false_iff.mpr
        rw [ne_eq, runEff_stale M _ _ _ _ hem]
        have hh : ¬ Hits M st m e := by rintro ⟨s, _, h⟩; rw [i1] at h; cases h
        simp [i2 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) hem), hh]
    · rename_i hum
      refine ⟨i1, fun hl => i2 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) ?_)⟩
      rintro rfl; rw [hq.1] at hum; exact hum rfl
  | @batch st h ih =>
    obtain ⟨l, hl⟩ := batch_path (M := M) st
    exact (hl.quiet ⟨ih, h.next e, hd h⟩).2.1
  | @ext st ws _ h ih =>
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, external_stale M ws st e he]
    simp [ih, hd h]

/-- A property of states that every kind of step keeps, where a run is one of the creation, before every later
    entry has run, or one of an effect that is not quiet. -/
theorem Reach.induct_ord {st : MState S V} (h : Reach M X env0 st) (Q : MState S V → Prop) (h0 : Q (start env0))
    (hr : ∀ ph e st, e < M.n → (∀ e', e ≤ e' → st.last e' = none) ∨ (M.once e = false ∧ ¬ Quiet M e) → Q st →
      Q (runEff M ph e st))
    (he : ∀ st, Q st → Q (endBatch st)) (hx : ∀ ws st, X st.env ws → Q st → Q (external M ws st)) : Q st := by
  induction h with
  | init =>
    refine (foldl_range_inv (f := createStep M) (fun m st => Q st ∧ ∀ e', m ≤ e' → st.last e' = none) M.n ?_
      (start env0) ⟨h0, fun _ _ => rfl⟩).1
    intro m st hm ⟨i1, i2⟩
    unfold createStep
    split
    · refine ⟨hr _ _ _ hm (Or.inl i2) i1, fun e' he' => ?_⟩
      rw [runEff_last]
      have : e' ≠ m := by omega
      simpa [setAt, this] using i2 e' (Nat.le_of_succ_le he')
    · exact ⟨i1, fun e' he' => i2 e' (Nat.le_of_succ_le he')⟩
  | @batch st h ih =>
    obtain ⟨l, hl⟩ := batch_path (M := M) st
    have hn : ∀ e, Quiet M e → e < M.n → e ∉ l.map Prod.snd := fun e hq hen => (hl.quiet (h.quiet hen hq)).1
    clear h
    generalize Pkg91AnnexBLegacy13.batch M st = st2 at hl ⊢
    induction hl with
    | nil => exact ih
    | @run l st1 ph i _ hin _ ho ih2 =>
      refine hr _ _ _ hin (Or.inr ⟨ho, fun hq => hn i hq hin (by simp)⟩) (ih2 fun e hq he hm => hn e hq he ?_)
      rw [List.map_append]; exact List.mem_append_left _ hm
    | endB _ _ ih2 => exact he _ (ih2 hn)
  | ext ws hX _ ih => exact hx _ _ hX ih

end SvelteLegacy.Pkg91AnnexBLegacy13
