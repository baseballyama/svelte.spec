/-
  Annex D.1, package 05-derived-effects-06: the rounds of a flush (sec-effect-ordering), for every
  effect tree of the base machine, with effects that write, that create effects and that throw.

  * `step_round`: the events of a round are the segments of the effects that the traversal runs,
    then those of the user effects that the traversal collected, each in tree order.
  * `order_siblings` (effect.order.siblings), `order_pre_before_user` (effect.order.pre-before-user).
  * `order_rounds` and `scheduled_runs_later` (effect.order.rounds): an effect created or
    invalidated in phase 2 does not run in that phase, and runs in a later round.

  Clause references: sec-effect-ordering, sec-processbatch, sec-traverseeffecttree,
  sec-runusereffects, sec-scheduleeffect.
-/
import SvelteReactivity.Pkg05DerivedEffects06Order

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V) (Q : St V → List Nat)

/-! ### The effects across a round -/

/-- `Fr` without the schedule, which a traversal empties when it starts (step 3 of
  sec-resolveroots). -/
structure Fe (L : List Event) (st st' : St V) : Prop where
  ev : st'.ev = st.ev ++ L
  ver : VB st → ∀ i, st.src.ver i ≤ st'.src.ver i
  vb : VB st → VB st'
  eff : VB st → ∀ e, st.dead e = false → ¬ Touched e L → EffKeep e st st'

variable {g}

theorem Fr.fe {L : List Event} {st st' : St V} (h : Fr g No L st st') : Fe L st st' :=
  ⟨h.ev, h.ver, h.vb, fun hv e hd ht => h.eff hv e (fun h => h) hd ht⟩

theorem Fe.trans {L1 L2 : List Event} {a b c : St V} (h1 : Fe L1 a b) (h2 : Fe L2 b c) :
    Fe (L1 ++ L2) a c := by
  refine ⟨by rw [h2.ev, h1.ev, List.append_assoc], fun hv i => Nat.le_trans (h1.ver hv i) (h2.ver (h1.vb hv) i),
    fun hv => h2.vb (h1.vb hv), fun hv e hd ht => ?_⟩
  rw [touched_append] at ht
  have k1 := h1.eff hv e hd (fun h => ht (Or.inl h))
  have k2 := h2.eff (h1.vb hv) e k1.dead (fun h => ht (Or.inr h))
  refine ⟨k2.dead, k2.inert.trans k1.inert, k2.deps.trans k1.deps, k2.failed.trans k1.failed,
    fun h => k2.dirty (k1.dirty h), fun h => ?_⟩
  rcases k2.cause h with h | ⟨i, hi, hlt⟩
  · rcases k1.cause h with h | ⟨i, hi, hlt⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, Nat.lt_of_lt_of_le hlt (h2.ver (h1.vb hv) i)⟩
  · rw [k1.deps] at hi
    exact Or.inr ⟨i, hi, Nat.lt_of_le_of_lt (h1.ver hv i) hlt⟩

/-- A change of fields that the frame does not mention. -/
theorem Fe.same {st st' : St V} (h1 : st'.ev = st.ev) (h2 : st'.src = st.src) (h3 : st'.ds = st.ds)
    (h4 : st'.dead = st.dead) (h5 : st'.inert = st.inert) (h6 : st'.effDeps = st.effDeps)
    (h7 : st'.failed = st.failed) (h8 : st'.effStatus = st.effStatus) : Fe [] st st' :=
  ⟨by simp [h1], fun _ i => by rw [h2]; exact Nat.le_refl _, fun hv i => by rw [h2, h3]; exact hv i,
    fun _ e hd _ => ⟨by rw [h4]; exact hd, by rw [h5], by rw [h6], by rw [h7],
      by rw [h8]; exact id, by rw [h8]; exact Or.inl⟩⟩

theorem Fe.refl (st : St V) : Fe [] st st := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl

variable (g)

/-! ### One round -/

theorem pass_segs (st : St V) : ∃ T, Fe (flat T) st (pass g st) ∧ Segs g T ∧
    (T.map (·.1)).Sublist (travList g) ∧
    Fr g No (flat T) { st with sched := [], again := false } (pass g st) := by
  obtain ⟨T, h1, h2, h3⟩ := foldl_visit_segs g (travList g) { st with sched := [], again := false }
  refine ⟨T, ?_, h2, h3, h1⟩
  have h0 : Fe [] st { st with sched := [], again := false } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 := h0.trans h1.fe
  rw [List.nil_append] at h2
  exact h2

/-- The user effects of a round (sec-runusereffects). -/
theorem commit_segs (st : St V) : ∃ U, Fe (flat U) st (commit g Q st) ∧
    Segs g U ∧ (U.map (·.1)).Sublist (userRunQ g Q st) ∧
    (∀ S1 p S2, U = S1 ++ p :: S2 → Event.create p.1 ∉ flat S1) ∧
    (VB st → ∀ e, g.kind e = .user → Event.create e ∈ flat U → (∀ b, Event.run e b ∉ flat U) →
      (commit g Q st).dead e = false → (commit g Q st).effStatus e = .dirty) := by
  obtain ⟨U, h1, h2, h3, h4⟩ := foldl_visitC_segs g st.ev (userRunQ g Q st)
    { st with prev := fun _ => none } [] (by simp)
  have h0 : Fe [] st { st with prev := fun _ => none } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
  have h5 := (h0.trans h1.fe).trans (Fe.same (st' := commit g Q st) rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [List.nil_append, List.append_nil] at h5
  exact ⟨U, h5, h2, h3, fun S1 p S2 h => by simpa using h4 S1 p S2 h,
    fun hv e hk hc hr hd => h1.newd hv e (fun h => h) hk hc hr hd⟩

/-- The events of phase 1 of the round that starts at `st` (sec-effect-ordering): the traversal. -/
def phase1 (st : St V) : List Event := (pass g st).ev.drop st.ev.length

/-- The events of phase 2 of the round: the user effects. -/
def phase2 (st : St V) : List Event := (step g Q st).ev.drop (pass g st).ev.length

/-- The round `st` in segments: `T` are the effects that the traversal runs, `U` the user effects
  that phase 2 runs, each with the events of its run (sec-effect-ordering). -/
structure Round (st : St V) (T U : List (Nat × List Event)) : Prop where
  p1 : phase1 g st = flat T
  p2 : phase2 g Q st = flat U
  f1 : Fe (flat T) st (pass g st)
  f2 : Fe (flat U) (pass g st) (step g Q st)
  tseg : Segs g T
  tord : (T.map (·.1)).Sublist (travList g)
  useg : Segs g U
  uord : (U.map (·.1)).Sublist (userRunQ g Q (pass g st))
  unew : ∀ S1 p S2, U = S1 ++ p :: S2 → Event.create p.1 ∉ flat S1
  udirty : VB st → ∀ e, g.kind e = .user → Event.create e ∈ flat U → (∀ b, Event.run e b ∉ flat U) →
      (step g Q st).dead e = false → (step g Q st).effStatus e = .dirty

/-- Every round splits into segments (sec-processbatch), also when an effect throws. -/
theorem step_round (st : St V) : ∃ T U, Round g Q st T U := by
  obtain ⟨T, h1, h2, h3, _⟩ := pass_segs g st
  have hp1 : phase1 g st = flat T := by unfold phase1; rw [h1.ev]; simp
  by_cases hc : (pass g st).exc = false ∧ (pass g st).again = false
  · obtain ⟨U, u1, u2, u3, u4, u5⟩ := commit_segs g Q (pass g st)
    have hs : step g Q st = commit g Q (pass g st) := by unfold step; simp [hc.1, hc.2]
    refine ⟨T, U, hp1, ?_, h1, by rw [hs]; exact u1, h2, h3, u2, u3, u4, ?_⟩
    · unfold phase2; rw [hs, u1.ev]; simp
    · intro hv; rw [hs]; exact u5 (h1.vb hv)
  · have hs : Fe [] (pass g st) (step g Q st) := by
      unfold step
      dsimp only
      split
      · exact Fe.refl _
      · split
        · exact Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
        · rename_i a b
          exact absurd ⟨by simpa using a, by simpa using b⟩ hc
    refine ⟨T, [], hp1, ?_, h1, hs, h2, h3, fun _ h => by simp at h, List.nil_sublist _,
      fun S1 p S2 h => by simp at h, fun _ _ _ h => by simp [flat] at h⟩
    unfold phase2; rw [hs.ev]; simp [flat]

/-! ### The runs of a round -/

/-- The effects that run, in order, in a list of events. -/
def runs : List Event → List Nat
  | [] => []
  | .run e _ :: L => e :: runs L
  | .create _ :: L => runs L
  | .teardown _ _ :: L => runs L
  | .destroy _ :: L => runs L
  | .suspend _ :: L => runs L

/-- The user effects that run, in order. -/
def userRuns (L : List Event) : List Nat := (runs L).filter (fun e => decide (g.kind e = .user))

theorem runs_append : ∀ (A B : List Event), runs (A ++ B) = runs A ++ runs B
  | [], _ => rfl
  | .run e _ :: A, B => by simp [runs, runs_append A B]
  | .create _ :: A, B => by simp [runs, runs_append A B]
  | .teardown _ _ :: A, B => by simp [runs, runs_append A B]
  | .destroy _ :: A, B => by simp [runs, runs_append A B]
  | .suspend _ :: A, B => by simp [runs, runs_append A B]

theorem mem_runs {e : Nat} : ∀ (L : List Event), e ∈ runs L ↔ ∃ b, Event.run e b ∈ L
  | [] => by simp [runs]
  | .run x c :: L => by
    simp only [runs, List.mem_cons, mem_runs L, Event.run.injEq]
    constructor
    · rintro (h | ⟨b, h⟩)
      · exact ⟨c, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨b, Or.inr h⟩
    · rintro ⟨b, h | h⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨b, h⟩
  | .create _ :: L => by simp [runs, mem_runs L]
  | .teardown _ _ :: L => by simp [runs, mem_runs L]
  | .destroy _ :: L => by simp [runs, mem_runs L]
  | .suspend _ :: L => by simp [runs, mem_runs L]

theorem userRuns_append (A B : List Event) : userRuns g (A ++ B) = userRuns g A ++ userRuns g B := by
  unfold userRuns; rw [runs_append, List.filter_append]

theorem Calm.runs {L : List Event} (h : Calm L) : runs L = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨b, hb⟩ := (mem_runs L).mp he
  exact (h _ hb).2 e b rfl

theorem Own.run_mem {L : List Event} {x : Nat} {b : Bool} (h : Own g [] L) (hx : Event.run x b ∈ L) :
    Event.create x ∈ L ∧ g.kind x ≠ .user := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  obtain ⟨h1, h2⟩ := Own.split g A [] x b B h
  exact ⟨List.mem_append_left _ (h1.resolve_left (by simp)), h2⟩

theorem Seg.userRuns {e : Nat} {L : List Event} (h : Seg g e L) :
    userRuns g L = if g.kind e = .user then [e] else [] := by
  obtain ⟨Q, b, L2, rfl, hq, ho, _⟩ := h
  have h2 : (runs L2).filter (fun e => decide (g.kind e = .user)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨c, hc⟩ := (mem_runs L2).mp hx
    simpa using (Own.run_mem g ho hc).2
  unfold Pkg05DerivedEffects06.userRuns
  rw [runs_append, hq.runs]
  simp only [runs, List.nil_append, List.filter_cons, h2, decide_eq_true_eq]

theorem userRuns_flat : ∀ (S : List (Nat × List Event)), Segs g S →
    userRuns g (flat S) = (S.map (·.1)).filter (fun e => decide (g.kind e = .user))
  | [], _ => rfl
  | p :: S, h => by
    rw [flat_cons, userRuns_append, Seg.userRuns g (h p (List.mem_cons_self ..)),
      userRuns_flat S (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [List.map_cons, List.filter_cons, decide_eq_true_eq]
    split <;> rfl

variable {g} in
theorem Round.runs1 {st : St V} {T U : List (Nat × List Event)} (h : Round g Q st T U) :
    userRuns g (phase1 g st) = [] := by
  rw [h.p1, userRuns_flat g T h.tseg]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have := h.tord.subset hx
  simp only [travList, List.mem_filter, decide_eq_true_eq] at this
  simpa using this.2

variable {g} in
/-- The user effects that phase 2 runs are the heads of its segments. -/
theorem Round.runs2 {st : St V} {T U : List (Nat × List Event)} (h : Round g Q st T U) :
    userRuns g (phase2 g Q st) = U.map (·.1) := by
  rw [h.p2, userRuns_flat g U h.useg]
  apply List.filter_eq_self.mpr
  intro x hx
  simpa using (mem_userRun_kind g Q (h.uord.subset hx)).2

theorem range_lt (n : Nat) : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range

/-- The events of a round are those of the two phases. -/
theorem round_events (st : St V) : (step g Q st).ev = st.ev ++ (phase1 g st ++ phase2 g Q st) := by
  obtain ⟨T, U, h⟩ := step_round g Q st
  rw [h.f2.ev, h.f1.ev, h.p1, h.p2, List.append_assoc]

/-- The traversal runs effects of the traversal order only, in tree order. -/
theorem trav_sorted {l : List Nat} (h : l.Sublist (travList g)) : l.Pairwise (· < ·) :=
  ((range_lt _).filter _).sublist h

theorem userRun_sorted {st : St V} {l : List Nat} (h : l.Sublist (userRunQ g Q st)) : l.Pairwise (· < ·) :=
  (((range_lt _).filter _).filter _).sublist h

/-! ### effect.order.siblings -/

/-- **User effects of a round run in tree order** (effect.order.siblings,
  reactivity.effect.siblings-order): from every state, for every effect tree and whatever the
  effects do, the user effects that run in one round run in strictly increasing tree order (so
  siblings run in the order of their creation, each at most once), and every one was collected by
  the batch: it was live when phase 1 ended, and not clean or in `Q` (`userRunQ`). The order depends on
  the tree only, not on the order of the writes. -/
theorem order_siblings (hp : Preorder g) (st : St V) :
    (userRuns g (phase1 g st ++ phase2 g Q st)).Pairwise (TreeBefore g) ∧
    ∀ e ∈ userRuns g (phase1 g st ++ phase2 g Q st), e ∈ userRunQ g Q (pass g st) := by
  obtain ⟨T, U, h⟩ := step_round g Q st
  rw [userRuns_append, h.runs1, h.runs2, List.nil_append]
  exact ⟨(userRun_sorted g Q h.uord).imp (fun hab => (lt_iff_treeBefore g hp _ _).mp hab),
    fun e he => h.uord.subset he⟩

/-! ### effect.order.pre-before-user -/

/-- Splitting a list of segments at an event. -/
theorem flat_split : ∀ (S : List (Nat × List Event)) (A B : List Event) (x : Event),
    flat S = A ++ x :: B → ∃ S1 p S2 A' B', S = S1 ++ p :: S2 ∧ p.2 = A' ++ x :: B' ∧ A = flat S1 ++ A'
  | [], A, B, x, h => by simp [flat] at h
  | q :: S, A, B, x, h => by
    rw [flat_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · obtain ⟨S1, p, S2, A', B', e1, e2, e3⟩ := flat_split S C B x h2
      exact ⟨q :: S1, p, S2, A', B', by rw [e1]; rfl, e2, by rw [h1, e3, flat_cons, List.append_assoc]⟩
    · cases C with
      | nil =>
        simp only [List.nil_append] at h2
        obtain ⟨S1, p, S2, A', B', e1, e2, e3⟩ := flat_split S [] B x (by simpa using h2.symm)
        exact ⟨q :: S1, p, S2, A', B', by rw [e1]; rfl, e2, by
          have : A = q.2 := by simpa using h1.symm
          rw [flat_cons, List.append_assoc, ← e3, List.append_nil, this]⟩
      | cons y C =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        exact ⟨[], q, S, A, C, rfl, h1, by simp [flat]⟩

/-- **`$effect.pre` functions run before the `$effect` functions of a round**
  (effect.order.pre-before-user, reactivity.effect.kind-order): from every state,

  * the events of a round are those of phase 1, then those of phase 2;
  * no user effect runs in phase 1, and the effects that the traversal runs (the heads of the
    segments; the other runs of phase 1 are of effects that these runs created) run in tree order;
  * an effect of another kind that runs in phase 2 was created during phase 2, after the start of a
    run of a user effect of the round: the traversal did not run it, it runs during that function
    (effect.pre.immediate). -/
theorem order_pre_before_user (hp : Preorder g) (st : St V) :
    (step g Q st).ev = st.ev ++ (phase1 g st ++ phase2 g Q st) ∧
    (∀ e b, Event.run e b ∈ phase1 g st → g.kind e ≠ .user) ∧
    (∃ T, phase1 g st = flat T ∧ Segs g T ∧ (T.map (·.1)).Pairwise (TreeBefore g)) ∧
    ∀ A p b B, phase2 g Q st = A ++ .run p b :: B → g.kind p ≠ .user →
      ∃ A1 u c A2, A = A1 ++ .run u c :: A2 ∧ g.kind u = .user ∧ Event.create p ∈ A2 := by
  obtain ⟨T, U, h⟩ := step_round g Q st
  refine ⟨round_events g Q st, fun e b he hk => ?_,
    ⟨T, h.p1, h.tseg, (trav_sorted g h.tord).imp (fun hab => (lt_iff_treeBefore g hp _ _).mp hab)⟩,
    fun A p b B hs hk => ?_⟩
  · have : e ∈ userRuns g (phase1 g st) := by
      simp only [userRuns, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_runs _).mpr ⟨b, he⟩, hk⟩
    rw [h.runs1] at this; simp at this
  · rw [h.p2] at hs
    obtain ⟨S1, q, S2, A', B', e1, e2, e3⟩ := flat_split U A B _ hs
    have hqm : q ∈ U := by rw [e1]; simp
    have hqu := (mem_userRun_kind g Q (h.uord.subset (List.mem_map_of_mem (f := (·.1)) hqm))).2
    obtain ⟨Q, c, L2, hL, hq, ho, _⟩ := h.useg q hqm
    rw [hL] at e2
    rcases List.append_eq_append_iff.mp e2 with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · cases C with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Event.run.injEq] at h2
        exact absurd (h2.1.1 ▸ hqu) hk
      | cons y C =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        rw [h2] at ho
        obtain ⟨hc, _⟩ := Own.split g C [] p b B' ho
        exact ⟨flat S1 ++ Q, q.1, c, C, by rw [e3, h1]; simp, hqu, hc.resolve_left (by simp)⟩
    · cases C with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Event.run.injEq] at h2
        exact absurd (h2.1.1 ▸ hqu) hk
      | cons y C =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        exact absurd rfl ((hq _ (by rw [h1]; simp)).2 p b)

/-! ### effect.order.rounds -/

/-- A user effect that is created in phase 2 does not run in that phase. -/
theorem created_not_run {st : St V} {T U : List (Nat × List Event)} (h : Round g Q st T U) {e : Nat}
    (hk : g.kind e = .user) (hc : Event.create e ∈ flat U) : ∀ b, Event.run e b ∉ flat U := by
  intro b hr
  have hm : e ∈ U.map (·.1) := by
    rw [← h.runs2, h.p2]
    simp only [userRuns, List.mem_filter, decide_eq_true_eq]
    exact ⟨(mem_runs _).mpr ⟨b, hr⟩, hk⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨S1, S2, hU⟩ := List.append_of_mem hp
  have h1 := h.unew S1 p S2 hU
  rw [hU, flat_append, flat_cons] at hc
  have hs := userRun_sorted g Q h.uord
  rw [hU, List.map_append, List.map_cons] at hs
  -- a segment that creates `p.1` belongs to an effect before it
  have key : ∀ q ∈ U, Event.create p.1 ∈ q.2 → q.1 < p.1 := by
    intro q hq hcq
    obtain ⟨Q, c, L2, hL, hq', _, hl⟩ := h.useg q hq
    rw [hL] at hcq
    rcases List.mem_append.mp hcq with hcq | hcq
    · exact absurd rfl ((hq' _ hcq).1 _)
    · rcases List.mem_cons.mp hcq with hcq | hcq
      · cases hcq
      · exact hl _ hcq
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact Nat.lt_irrefl _ (key p hp hc)
    · simp only [flat, List.mem_flatMap] at hc
      obtain ⟨q, hq, hcq⟩ := hc
      have h2 := key q (by rw [hU]; simp [hq]) hcq
      have h3 := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 q.1 (List.mem_map_of_mem hq)
      omega

/-- No batch is being processed only if the effects dropped by earlier flushes have been visited
  (step 12 of sec-processbatch, instrumentation `held`). -/
def HeldDone (st : St V) : Prop := st.exc = false → st.mid = false → st.held = []

theorem step_heldDone (st : St V) : HeldDone (step g Q st) := by
  unfold step
  dsimp only
  split
  · rename_i h; intro hx; rw [h] at hx; cases hx
  · split
    · intro _ h; cases h
    · intro _ _; rfl

/-- The rounds that follow a state of a flush that settles (steps 3 of sec-flushbatch and 5 of
  sec-processbatch), those after the round limit included. -/
theorem overLoop_fe (hgr : g.Acyclic) (hrm : g.Std) : ∀ (k : Nat) (st s : St V), InvF g st → st.exc = false →
    HeldDone st → overLoop g Q k st = .ok s → ∃ L, Fe L st s ∧ InvF g s ∧ s.exc = false ∧ HeldDone s ∧ settled s
  | 0, st, s, hi, hx, hh, h => by
    unfold overLoop at h
    split at h
    · rename_i hs; cases h; exact ⟨[], Fe.refl _, hi, hx, hh, hs⟩
    · cases h
  | k + 1, st, s, hi, hx, hh, h => by
    unfold overLoop at h
    split at h
    · rename_i hs; cases h; exact ⟨[], Fe.refl _, hi, hx, hh, hs⟩
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hx1 hx2
          have h1 := raise_ok g hrm st hi hx
          obtain ⟨T, U, hr⟩ := step_round g Q (raise g st)
          have hr1 : ∃ L, Fe L st (raise g st) := by
            unfold raise
            split
            · rename_i e _
              obtain ⟨L, hL, _⟩ := invokeBoundary_fr g e { st with exc := true }
              have h0 : Fe [] st { st with exc := true } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
              exact ⟨[] ++ L, h0.trans hL.fe⟩
            · exact ⟨[], Fe.same rfl rfl rfl rfl rfl rfl rfl rfl⟩
          obtain ⟨L1, hr1⟩ := hr1
          obtain ⟨L, h2, h3⟩ := overLoop_fe hgr hrm k _ s (step_ok g Q hgr hrm _ h1) (by simpa using hx2)
            (step_heldDone g Q _) h
          exact ⟨_, (hr1.trans (hr.f1.trans hr.f2)).trans h2, h3⟩

theorem flushLoop_fe (hgr : g.Acyclic) (hrm : g.Std) (k : Nat) : ∀ (n : Nat) (st s : St V), InvF g st →
    st.exc = false → HeldDone st → flushLoop g Q k n st = .ok s →
    ∃ L, Fe L st s ∧ InvF g s ∧ s.exc = false ∧ HeldDone s ∧ settled s
  | 0, st, s, hi, hx, hh, h => overLoop_fe g Q hgr hrm k st s hi hx hh (by unfold flushLoop at h; exact h)
  | n + 1, st, s, hi, hx, hh, h => by
    unfold flushLoop at h
    split at h
    · rename_i hs; cases h; exact ⟨[], Fe.refl _, hi, hx, hh, hs⟩
    · dsimp only at h
      split at h
      · cases h
      · rename_i hx1
        obtain ⟨T, U, hr⟩ := step_round g Q st
        obtain ⟨L, h2, h3⟩ := flushLoop_fe hgr hrm k n _ s (step_ok g Q hgr hrm _ hi) (by simpa using hx1)
          (step_heldDone g Q _) h
        exact ⟨_, (hr.f1.trans hr.f2).trans h2, h3⟩

/-- When a flush has settled, no live effect waits for a run (reactivity.inv.no-lost-updates). -/
theorem settled_clean {s : St V} (hi : InvF g s) (hx : s.exc = false) (hh : HeldDone s) (hs : settled s)
    {e : Nat} (hl : s.live e = true) : s.effStatus e = .clean := by
  apply Classical.byContradiction
  intro hn
  have h := (hi.invH g hs.2 hx).2.2.1 e hn hl
  rw [hs.1, hh hx hs.2] at h
  simp at h

/-- **What a settled flush does with the effects that a round leaves** (effect.order.rounds): let
  `st` be the state after a round of a flush whose further rounds settle in `s`, with the events
  `L`. Then for every live effect `e` of `st`:

  * if it is `dirty`, `L` contains a run of `e`, or `e` is destroyed;
  * if a source that its last run read has a newer version, also (`set_newer`: every write that
    changes a dependency gives it one);
  * if `L` neither runs nor destroys it, its last run read the current values. -/
theorem scheduled_runs_later (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st s : St V} (hi : InvF g st)
    (hx : st.exc = false) (hh : HeldDone st) (h : flushLoop g Q k n st = .ok s) :
    ∃ L, s.ev = st.ev ++ L ∧ ∀ e, st.live e = true →
      (st.effStatus e = .dirty → Touched e L) ∧
      (e ∉ st.failed → ∀ d ∈ st.effDeps e, ∀ i, d.sig = .src i → d.ver < st.src.ver i → Touched e L) ∧
      (e ∉ st.failed → ¬ Touched e L → s.effDeps e = st.effDeps e ∧
        ∀ d ∈ st.effDeps e, curVer s.src s.ds d.sig = d.ver ∧ d.val = trueVal g s.src d.sig) := by
  obtain ⟨L, hf, hi', hx', hh', hs⟩ := flushLoop_fe g Q hgr hrm k n st s hi hx hh h
  have hv : VB st := hi.1.srcVer
  refine ⟨L, hf.ev, fun e hl => ?_⟩
  simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  have keep := fun ht => hf.eff hv e hl.1 ht
  have hcl : ¬ Touched e L → s.effStatus e = .clean := fun ht =>
    settled_clean g hi' hx' hh' hs (by simp [St.live, (keep ht).dead, (keep ht).inert, hl.2])
  have hcur : e ∉ st.failed → ¬ Touched e L → ∀ d ∈ st.effDeps e,
      curVer s.src s.ds d.sig = d.ver ∧ d.val = trueVal g s.src d.sig := by
    intro hfl ht d hd
    obtain ⟨hg, _, _, hef, hout⟩ := hi'
    have hlt : e < g.nEff := by
      apply Classical.byContradiction
      intro hn
      have := hout e (by omega)
      rw [(keep ht).dead] at this; cases this
    have hd' : d ∈ s.effDeps e := by rw [(keep ht).deps]; exact hd
    obtain ⟨_, hdeps⟩ := hef.clean e hlt (keep ht).dead (hcl ht) (fun h => hfl ((keep ht).failed.mp h))
    refine ⟨(hdeps d hd').1, ?_⟩
    rw [← hef.ghost e d hd' (hdeps d hd').1]
    cases hsg : d.sig with
    | src i => rfl
    | der j =>
      have := hg.ok_val hgr j ((hdeps d hd').2 j hsg)
      simp [curVal, trueVal, this]
  refine ⟨fun hd => ?_, fun hfl d hd i hs' hne => ?_, fun hfl ht => ⟨(keep ht).deps, hcur hfl ht⟩⟩
  · apply Classical.byContradiction
    intro ht
    have := (keep ht).dirty hd
    rw [hcl ht] at this; cases this
  · apply Classical.byContradiction
    intro ht
    have h1 := (hcur hfl ht d hd).1
    rw [hs'] at h1
    have h1 : s.src.ver i = d.ver := h1
    have h2 := hf.ver hv i
    omega

/-- A write that changes the value of a source gives it a version that is newer than the one that
  every effect recorded for it (step 5 of sec-internalset, sec-newversion), also a write by the
  function of an effect (`setBy`). -/
theorem set_newer {st : St V} {R : List Nat} (h : InvR g st R) (x i : Nat) (v : V)
    (hv : g.srcEquals i v (st.src.val i) = false) (e : Nat) (d : Dep V)
    (hd : d ∈ (setBy g x st i v).effDeps e) (_hs : d.sig = .src i) :
    d.ver < (setBy g x st i v).src.ver i := by
  have h1 : (setBy g x st i v).src.ver i = st.ds.wv + 1 := by
    unfold setBy; dsimp only
    rw [set_ne g st i v (by simp [hv])]
    simp [mark, bump]
  have h2 : (setBy g x st i v).effDeps = st.effDeps := by
    unfold setBy; dsimp only
    rw [set_ne g st i v (by simp [hv])]
    rfl
  rw [h2] at hd
  rw [h1]
  exact Nat.lt_succ_of_le (h.2.2.2.1.ver e d hd)

/-- **Effects scheduled during a round run in a later round** (effect.order.rounds,
  reactivity.effect.nested-user-order, reactivity.effect.invalidated-during-user-effects). Let
  `st` start a round of a flush (`InvF`) that throws no unhandled exception, and let the flush
  settle in `s`. The events of the rest of the flush are those of the round, then `L`, those of the
  later rounds. For every effect `e` that is live at the end of the round:

  * if `e` is a user effect that phase 2 created, it does not run in phase 2 and `L` has a run
    of it, unless it is destroyed first;
  * if `e` is a user effect that phase 1 did not leave waiting (`userRunQ`), it does not run in
    phase 2, whatever phase 2 writes; if `e` is another effect and phase 2 did not create it,
    neither;
  * if `e` is `dirty` at the end of the round, or a source that its last run read has been
    written since, `L` has a run of it, unless it is destroyed first.

  So the run comes after all the user effects of the round and before the flush ends. -/
theorem order_rounds (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st s : St V} (hi : InvF g st)
    (hx : (step g Q st).exc = false) (h : flushLoop g Q k n (step g Q st) = .ok s) :
    ∃ L, s.ev = st.ev ++ (phase1 g st ++ phase2 g Q st) ++ L ∧
    ∀ e, (step g Q st).live e = true →
      (g.kind e = .user → Event.create e ∈ phase2 g Q st →
        (∀ b, Event.run e b ∉ phase2 g Q st) ∧ Touched e L) ∧
      (g.kind e = .user → e ∉ userRunQ g Q (pass g st) → ∀ b, Event.run e b ∉ phase2 g Q st) ∧
      (g.kind e ≠ .user → Event.create e ∉ phase2 g Q st → ∀ b, Event.run e b ∉ phase2 g Q st) ∧
      ((step g Q st).effStatus e = .dirty → Touched e L) ∧
      (e ∉ (step g Q st).failed → ∀ d ∈ (step g Q st).effDeps e, ∀ i, d.sig = .src i →
        d.ver < (step g Q st).src.ver i → Touched e L) := by
  obtain ⟨T, U, hr⟩ := step_round g Q st
  obtain ⟨L, h1, h2⟩ := scheduled_runs_later g Q hgr hrm k n (step_ok g Q hgr hrm st hi) hx
    (step_heldDone g Q st) h
  refine ⟨L, by rw [h1, round_events g Q st], fun e hl => ?_⟩
  obtain ⟨a, b, _⟩ := h2 e hl
  have hd : (step g Q st).dead e = false := by
    simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl; exact hl.1
  refine ⟨fun hk hc => ?_, fun hk hn c hc => ?_, fun hk hn c hc => ?_, a, b⟩
  · rw [hr.p2] at hc ⊢
    have h3 := created_not_run g Q hr hk hc
    exact ⟨h3, a (hr.udirty hi.1.srcVer e hk hc h3 hd)⟩
  · have : e ∈ userRuns g (phase2 g Q st) := by
      simp only [userRuns, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_runs _).mpr ⟨c, hc⟩, hk⟩
    rw [hr.runs2] at this
    exact hn (hr.uord.subset this)
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem hc
    rw [hr.p2] at hAB hn
    obtain ⟨S1, q, S2, A', B', e1, e2, _⟩ := flat_split U A B _ hAB
    have hqm : q ∈ U := by rw [e1]; simp
    have hqu := (mem_userRun_kind g Q (hr.uord.subset (List.mem_map_of_mem (f := (·.1)) hqm))).2
    obtain ⟨Q, c', L2, hL, hq, ho, _⟩ := hr.useg q hqm
    have hm : Event.run e c ∈ q.2 := by rw [e2]; simp
    have hsub : ∀ x ∈ q.2, x ∈ flat U := fun x hx => List.mem_flatMap.mpr ⟨q, hqm, hx⟩
    rw [hL] at hm hsub
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd rfl ((hq _ hm).2 e c)
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact hk hqu
      · exact hn (hsub _ (List.mem_append_right _ (List.mem_cons_of_mem _ (Own.run_mem g ho hm).1)))

end

end SvelteReactivity.Pkg05DerivedEffects06
