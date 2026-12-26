/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the pending fragment is never created
  for a thenable that calls a callback from within `then` (await.sync-settle), whatever happens
  later and also during hydration; and every evaluation of the expression is one run.
-/
import SvelteRender.Pkg09ControlFlow09Reqs

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

variable {V : Type} (S : Sys V)

/-- `v` is a thenable whose method `then` starts with a call of one of the callbacks. -/
def SyncCall (v : V) : Prop := thenable S v = true ∧ ∃ o as, S.T.acts v = .settle o :: as

/-- The runs are distinct, every content was created for a run, and a run (but `x`) whose thenable
    called a callback from within `then` has settled and has no pending fragment. -/
structure Y (x : Option Nat) (s : St V) : Prop where
  runs : (rans s.log).Pairwise (fun a b => a.1 < b.1)
  enters : ∀ r b, .enter r b ∈ s.log → r < s.next
  sync : ∀ r v, (r, v) ∈ rans s.log → SyncCall S v → some r ≠ x → r ∈ s.settled ∧ .enter r 0 ∉ s.log

/-- A part of a step without an evaluation of the expression. -/
structure K (s s' : St V) : Prop where
  m : M s s'
  j : J S s → J S s'
  rans : rans s'.log = rans s.log
  enters : J S s → ∀ r b, .enter r b ∈ s'.log → .enter r b ∈ s.log ∨ r < s'.next

variable {S}

theorem K.refl (s : St V) : K S s s := ⟨.refl s, id, rfl, fun _ _ _ h => .inl h⟩

theorem K.trans {a b c : St V} (h1 : K S a b) (h2 : K S b c) : K S a c :=
  ⟨h1.m.trans h2.m, fun j => h2.j (h1.j j), h2.rans.trans h1.rans, fun j r x h => by
    rcases h2.enters (h1.j j) r x h with h | h
    · rcases h1.enters j r x h with h | h
      · exact .inl h
      · exact .inr (Nat.lt_of_lt_of_le h h2.m.next)
    · exact .inr h⟩

theorem Y.k {x : Option Nat} {s s' : St V} (k : K S s s') (j : J S s) (y : Y S x s) : Y S x s' := by
  refine ⟨by rw [k.rans]; exact y.runs, fun r b h => ?_, fun r v h hs hx => ?_⟩
  · rcases k.enters j r b h with h | h
    · exact Nat.lt_of_lt_of_le (y.enters r b h) k.m.next
    · exact h
  · rw [k.rans] at h
    obtain ⟨h1, h2⟩ := y.sync r v h hs hx
    refine ⟨k.m.settled r h1, fun hc => ?_⟩
    obtain ⟨l, hl, hp⟩ := k.m.log
    rw [hl] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h2 hc
    · exact hp r hc h1

/-- A part of a step without an event. -/
theorem same_log {s s' : St V} (m : M s s') (j : J S s → J S s') (h : s'.log = s.log) : K S s s' :=
  ⟨m, j, by rw [h], fun _ _ _ hr => .inl (by rw [← h]; exact hr)⟩

theorem Quiet.k {s s' : St V} (q : Quiet s s') : K S s s' := by
  obtain ⟨l, hl, hx⟩ := q.log
  refine ⟨(q.t (S := S)).m, (q.t (S := S)).j, ?_, fun _ r b h => ?_⟩
  · rw [hl, rans_append, (handled_rans hx).1, List.append_nil]
  · rw [hl] at h
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · obtain ⟨e, he⟩ := hx _ h
      cases he

theorem select_k (s : St V) (r : Nat) (st : AwaitState V) (h : s.current r = true)
    (hp : st.branch = 0 → r ∉ s.settled) : K S s (select S r st s) := by
  have t := select_t (S := S) s r st (current_iff.mp h).1 hp
  rcases select_cases (S := S) s r st with ⟨c, _, he⟩ | ⟨_, q⟩
  · refine ⟨t.m, t.j, ?_, fun j r' b h' => ?_⟩
    · rw [he]; simp only [selected]; rw [rans_append, (enter_log s r _).1, List.append_nil]
    · rw [he] at h' ⊢
      rcases List.mem_append.mp h' with h' | h'
      · exact .inl h'
      · right
        split at h'
        · cases h'
        · simp only [List.mem_singleton, Ev.enter.injEq] at h'
          rw [h'.1]
          exact (j.latest r h).1
  · exact q.k

theorem doCheck_k (r : Nat) (s : St V) : K S s (doCheck S r s) := by
  unfold doCheck
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact select_k s r .pending h.1 (fun _ => h.2)
  · exact .refl s

/-- The callback after it has marked the run as settled. -/
theorem settleCore_marked (r : Nat) (o : Outcome V) (s : St V) (h : s.current r = true) :
    K S { s with settled := r :: s.settled } (settleCore S r o s) := by
  unfold settleCore
  rw [ite_eq_left h]
  cases o with
  | fulfilled v => exact select_k _ r (.value v) h (by simp [AwaitState.branch])
  | rejected e =>
    dsimp only
    split
    · exact select_k _ r (.rejected e) h (by simp [AwaitState.branch])
    · have c := clear_t (S := S) { s with settled := r :: s.settled }
      exact (same_log c.m c.j rfl).trans (report_quiet e _).k

theorem settleCore_k (r : Nat) (o : Outcome V) (s : St V) : K S s (settleCore S r o s) := by
  cases h : s.current r with
  | true =>
    have m := mark_t (S := S) s r h
    exact (same_log m.m m.j rfl).trans (settleCore_marked r o s h)
  | false => unfold settleCore; rw [h]; exact .refl s

theorem runActs_k (r : Nat) : ∀ (as : List (Act V)) (s : St V), K S s (runActs S r as s)
  | [], s => .refl s
  | .settle o :: as, s => by
    unfold runActs
    dsimp only
    split
    · exact settleCore_k r o s
    · exact (settleCore_k r o s).trans (runActs_k r as _)
  | .throws e :: _, s => (report_quiet e s).k

theorem jobs_k (s : St V) (js : List (Job V)) (ps : List (Nat × Outcome V)) (rs : List (Nat × Nat)) :
    K S s { s with jobs := js, proms := ps, regs := rs } :=
  same_log (jobs_t (S := S) s js ps rs).m (jobs_t s js ps rs).j rfl

theorem register_k (r : Nat) (v : V) (s : St V) : K S s (register S r v s) := by
  obtain ⟨js, rs, h⟩ := register_eq (S := S) r v s
  rw [h]; exact jobs_k s _ s.proms rs

/-- The rest of a run after `then` was called. -/
theorem runThenable_k (hyd : Bool) (s : St V) (v : V) :
    K S (acted S s v) (runThenable S hyd s.next v (ran s v)) := by
  rw [runThenable_eq]
  split
  · exact .refl _
  · split
    · exact (register_k _ _ _).trans (doCheck_k _ _)
    · exact (register_k _ _ _).trans (jobs_k _ _ _ _)

theorem run_pairwise {s : St V} (j : J S s) (y : (rans s.log).Pairwise (fun a b => a.1 < b.1)) (v : V) :
    (rans s.log ++ [(s.next, v)]).Pairwise (fun a b => a.1 < b.1) := by
  rw [List.pairwise_append]
  refine ⟨y, by simp, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact j.ran a.1 a.2 ha

theorem runBlock_y (hyd : Bool) {s : St V} (hl : s.live = true) (j : J S s) (y : Y S none s) :
    Y S none (runBlock S hyd s) := by
  have hrans : ∀ v, rans (ran s v).log = rans s.log ++ [(s.next, v)] := by
    intro v; simp only [ran]; rw [rans_append]; rfl
  have hran : ∀ v, thenable S v = false → Y S none (ran s v) := by
    intro v hv
    refine ⟨by rw [hrans]; exact run_pairwise j y.runs v, fun r b h => ?_, fun r w h hs hx => ?_⟩
    · simp only [ran, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
      exact Nat.lt_succ_of_lt (y.enters r b h)
    · rw [hrans] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨h1, h2⟩ := y.sync r w h hs hx
        exact ⟨h1, by simpa [ran] using h2⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        rw [h.2] at hs
        rw [hs.1] at hv; cases hv
  rw [runBlock_eq]
  split
  · exact y.k (failWith_quiet _ s).k j
  · rename_i v _
    split
    · rename_i e he
      have hv : thenable S v = false := by simp [thenable, he]
      exact (hran v hv).k (failWith_quiet e _).k ((ran_t s v hv).j j)
    · rename_i he
      have hv : thenable S v = false := by simp [thenable, he]
      exact (hran v hv).k (select_k (ran s v) _ _ (current_iff.mpr ⟨hl, rfl⟩)
        (by simp [AwaitState.branch])) ((ran_t s v hv).j j)
    · rename_i he
      have hv : thenable S v = true := by simp [thenable, he]
      have jc : J S (called s v) := (called_t s v hv).j j
      have hrc : rans (called s v).log = rans s.log ++ [(s.next, v)] := by
        simp only [called]; rw [rans_append, hrans]; simp [rans]
      have hen : ∀ r b, .enter r b ∈ (called s v).log → .enter r b ∈ s.log := by
        intro r b h; simpa [called, ran] using h
      -- every run but this one
      have yc : Y S (some s.next) (called s v) := by
        refine ⟨by rw [hrc]; exact run_pairwise j y.runs v,
          fun r b h => Nat.lt_succ_of_lt (y.enters r b (hen r b h)), fun r w h hs hx => ?_⟩
        rw [hrc] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨h1, h2⟩ := y.sync r w h hs (by simp)
          exact ⟨h1, fun hc => h2 (hen r 0 hc)⟩
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          rw [h.1] at hx
          exact absurd rfl hx
      by_cases hs : SyncCall S v
      · obtain ⟨_, o, as, ha⟩ := hs
        have hcur : (called s v).current s.next = true := current_iff.mpr ⟨hl, rfl⟩
        have jm := (mark_t (S := S) (called s v) s.next hcur).j jc
        have ym : Y S none { called s v with settled := s.next :: (called s v).settled } := by
          refine ⟨yc.runs, yc.enters, fun r w h hs _ => ?_⟩
          by_cases hr : r = s.next
          · subst hr
            refine ⟨List.mem_cons_self .., fun hc => ?_⟩
            exact absurd (y.enters _ _ (hen _ _ hc)) (Nat.lt_irrefl _)
          · obtain ⟨h1, h2⟩ := yc.sync r w h hs (by simp [hr])
            exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        have k : K S { called s v with settled := s.next :: (called s v).settled } (acted S s v) := by
          unfold acted
          rw [ha]
          unfold runActs
          dsimp only
          split
          · exact settleCore_marked _ o _ hcur
          · exact (settleCore_marked _ o _ hcur).trans (runActs_k _ as _)
        exact ym.k (k.trans (runThenable_k hyd s v)) jm
      · have y' : Y S none (called s v) := by
          refine ⟨yc.runs, yc.enters, fun r w h hs' _ => ?_⟩
          by_cases hr : r = s.next
          · subst hr
            rw [hrc] at h
            rcases List.mem_append.mp h with h | h
            · exact absurd (j.ran _ _ h) (Nat.lt_irrefl _)
            · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at h
              rw [h] at hs'
              exact absurd hs' hs
          · exact yc.sync r w h hs' (by simp [hr])
        exact y'.k ((runActs_k _ _ _).trans (runThenable_k hyd s v)) jc

theorem Y.congr {s s' : St V} (y : Y S none s) (h1 : s'.log = s.log) (h2 : s'.next = s.next)
    (h3 : s'.settled = s.settled) : Y S none s' :=
  ⟨by rw [h1]; exact y.runs, by rw [h1, h2]; exact y.enters, by rw [h1, h3]; exact y.sync⟩

theorem create_y (hyd : Bool) {s : St V} (ho : isOn S.C s.sc S.frames = true) (j : J S s)
    (y : Y S none s) : Y S none (create S hyd s) := by
  have h := runBlock_y (S := S) hyd (s := { s with status := .live, slot := none, latest := none }) rfl
    ((open_t s ho).j j) (y.congr rfl rfl rfl)
  unfold create
  dsimp only
  split
  · exact h.congr rfl rfl rfl
  · exact h

theorem refresh_k (s : St V) : K S s (refresh S s) := by
  have t := refresh_t (S := S) s
  rcases refresh_cases (S := S) s with ⟨_, h⟩ | ⟨sl, hsl, ⟨c, hb, h⟩ | ⟨e, _, h⟩⟩
  · rw [h]; exact .refl s
  · exact same_log t.m t.j (by rw [h])
  · rw [h]; exact (failWith_quiet e s).k

theorem runEffects_y {s : St V} (j : J S s) (y : Y S none s) : Y S none (runEffects S s) := by
  cases hst : s.stale with
  | false => rw [runEffects_stale hst]; exact y
  | true =>
    rw [runEffects_eq s hst]
    split
    · rename_i hs
      have hl : s.live = true := live_iff.mpr hs
      split
      · rename_i ho
        have j0 := flushing_j s j (fun _ => ho)
        have y0 : Y S none (flushing s) := y.congr rfl rfl rfl
        have h1 : J S (if s.inval then runBlock S false (flushing s) else flushing s) ∧
            Y S none (if s.inval then runBlock S false (flushing s) else flushing s) := by
          split
          · exact ⟨(runBlock_t false (flushing s) hl).j j0, runBlock_y false hl j0 y0⟩
          · exact ⟨j0, y0⟩
        unfold liveEffects
        generalize (if s.inval then runBlock S false (flushing s) else flushing s) = s1 at h1 ⊢
        dsimp only
        split
        · exact h1.2
        · exact h1.2.k (refresh_k s1) h1.1
      · exact y.congr rfl rfl rfl
    · rename_i hs
      have hl : s.live = false := by simp [St.live, hs]
      split
      · unfold refreshFailed
        split
        · split
          · exact y.congr rfl rfl rfl
          · rename_i e2 _
            exact (y.congr (s' := flushing s) rfl rfl rfl).k (reportAt_quiet _ _ _).k
              (flushing_j s j (fun h => by rw [h] at hl; cases hl))
          · exact y.congr rfl rfl rfl
        · exact y.congr rfl rfl rfl
      · exact y.congr rfl rfl rfl
    · rename_i hs
      have hl : s.live = false := by simp [St.live, hs]
      split
      · rename_i ho
        exact create_y false ho (flushing_j s j (fun h => by rw [h] at hl; cases hl)) (y.congr rfl rfl rfl)
      · exact y.congr rfl rfl rfl
    · exact y.congr rfl rfl rfl

theorem foldChecks_k : ∀ (js : List (Job V)) (s : St V), K S s (js.foldl (checkJob S) s)
  | [], s => .refl s
  | .check r :: js, s => (doCheck_k r s).trans (foldChecks_k js _)
  | .react _ _ :: js, s => foldChecks_k js s
  | .flush :: js, s => foldChecks_k js s

theorem runChecks_k (s : St V) : K S s (runChecks S s) := by
  rw [runChecks_eq]
  exact (jobs_k s _ s.proms s.regs).trans (foldChecks_k _ _)

theorem flush_y {s : St V} (j : J S s) (y : Y S none s) : J S (flush S s) ∧ Y S none (flush S s) := by
  have j1 := (runChecks_k (S := S) s).j j
  have y1 := y.k (runChecks_k s) j
  have j2 := settle_good.runEffects_j _ j1
  have y2 := runEffects_y j1 y1
  unfold flush
  dsimp only
  split
  · exact ⟨j1, y1⟩
  · split
    · exact ⟨j2, y2⟩
    · exact ⟨(runChecks_k _).j j2, y2.k (runChecks_k _) j2⟩

theorem finish_y {s : St V} (y : Y S none s) : Y S none (finish s) := by
  unfold finish
  split
  · refine ⟨?_, fun r b h => ?_, fun r v h hs hx => ?_⟩
    · dsimp only; rw [rans_append]; simpa [rans] using y.runs
    · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
      exact y.enters r b h
    · dsimp only at h
      rw [rans_append] at h
      obtain ⟨h1, h2⟩ := y.sync r v (by simpa [rans] using h) hs hx
      exact ⟨h1, by simpa using h2⟩
  · exact y

theorem settle_y {r : Nat} {o : Outcome V} {s : St V} (j : J S s) (y : Y S none s) :
    Y S none (settle S r o s) := by
  cases h : s.current r with
  | false => rw [settle_not_current h]; exact y
  | true =>
    rw [settle_eq r o s h]
    have j1 := (settleCore_k (S := S) r o s).j j
    have y1 := y.k (settleCore_k (S := S) r o s) j
    have h2 := flush_y (exn_j _ none j1) (y1.congr (s' := { settleCore S r o s with exn := none }) rfl rfl rfl)
    exact finish_y (h2.2.congr rfl rfl rfl)

theorem step_y {s : St V} (g : Good S s) (y : Y S none s) (o : Op V) : Y S none (step S s o) := by
  cases o with
  | write sc i => exact y.congr rfl rfl rfl
  | flush => exact finish_y (flush_y g.j y).2
  | settle r o =>
    unfold step
    dsimp only
    split
    · exact settle_y g.j y
    · exact y
  | promise k o =>
    unfold step
    dsimp only
    split
    · exact y
    · exact y.congr rfl rfl rfl
  | job =>
    unfold step
    dsimp only
    split
    · exact y
    · rename_i r js _
      have h := jobs_t (S := S) s js s.proms s.regs
      exact finish_y ((y.congr (s' := { s with jobs := js }) rfl rfl rfl).k (doCheck_k r _) (h.j g.j))
    · rename_i r o js _
      have h := jobs_t (S := S) s js s.proms s.regs
      exact settle_y (h.j g.j) (y.congr rfl rfl rfl)
    · rename_i js _
      have h := jobs_t (S := S) s js s.proms s.regs
      exact finish_y (runEffects_y (h.j g.j) (y.congr rfl rfl rfl))
  | unmount => exact y.congr rfl rfl rfl

theorem reachable_y {s : St V} (h : Reachable S s) : Y S none s := by
  obtain ⟨hyd, ps, sc, ops, rfl⟩ := h
  have y0 : Y S none ({ init sc with proms := ps } : St V) :=
    ⟨by simp [init, rans], by simp [init], by simp [init, rans]⟩
  have ys : Y S none (start S hyd ps sc) := by
    unfold start
    split
    · rename_i ho
      exact finish_y (create_y hyd ho (init_good sc ps).j y0)
    · exact y0
  have : ∀ (ops : List (Op V)) (s : St V), Good S s → Y S none s → Y S none (exec S s ops) := by
    intro ops
    induction ops with
    | nil => intro s _ y; exact y
    | cons o ops ih => intro s g y; exact ih _ (step_good s g o) (step_y g y o)
  exact this ops _ (start_good hyd ps sc) ys

/-- **await.thenable**: every evaluation of the expression is one run with its own number, so
    `then_called_once` gives one call of `then` for each evaluation that gives a thenable. -/
theorem runs_distinct {s : St V} (h : Reachable S s) :
    (rans s.log).Pairwise (fun a b => a.1 < b.1) := (reachable_y h).runs

/-- **await.sync-settle**: in every reachable state, after a mount or a hydration and any schedule,
    a run whose thenable called a callback from within `then` has settled, and the pending fragment
    has never been created for it (nor will it be: the state after any later schedule is reachable
    too). -/
theorem sync_never_pending {s : St V} (h : Reachable S s) {r : Nat} {v : V}
    (hr : (r, v) ∈ rans s.log) (hv : SyncCall S v) : r ∈ s.settled ∧ .enter r 0 ∉ s.log :=
  (reachable_y h).sync r v hr hv (by simp)

/-! ## Destruction by an if block -/

/-- **await.destroyed**: a flush in which the test of an if block around the block became falsy
    destroys the block. -/
theorem destroyed_by_if {s : St V} (h : Reachable S s) (hst : s.stale = true) (hl : s.live = true)
    (hj : ∀ r, .check r ∉ s.jobs) (ho : isOn S.C s.sc S.frames = false) :
    (step S s .flush).live = false ∧ (step S s .flush).slot = none := by
  have g := reachable_good h
  have hno : NoTask s := fun r hr => absurd hr (hj r)
  have heff : runEffects S (quietJobs s) =
      { flushing (quietJobs s) with status := .off, slot := none } := by
    rw [runEffects_eq (quietJobs s) hst, show (quietJobs s).status = .live from live_iff.mp hl]
    dsimp only
    rw [ite_eq_right (by rw [show (quietJobs s).sc = s.sc from rfl, ho]; simp)]
  have hfl : flush S s = quietJobs { flushing (quietJobs s) with status := .off, slot := none } := by
    unfold flush
    dsimp only
    rw [runChecks_id hno, show (quietJobs s).exn = none from g.exn, heff]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [show (flushing (quietJobs s)).exn = none from g.exn]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact runChecks_id (not_live_noTask rfl)
  have : step S s .flush = flush S s := finish_id (by rw [hfl]; exact g.exn)
  rw [this, hfl]
  exact ⟨rfl, rfl⟩

/-! ## Hydration -/

theorem register_no_check (r : Nat) (v : V) (s : St V) (h : ∀ r, .check r ∉ s.jobs) :
    ∀ r', .check r' ∉ (register S r v s).jobs := by
  intro r' hr
  unfold register at hr
  split at hr
  · exact h r' hr
  · split at hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact h r' hr
      · simp at hr
    · exact h r' hr

theorem runActs_jobs (r : Nat) (as : List (Act V)) (s : St V) : (runActs S r as s).jobs = s.jobs := by
  have hsel : ∀ (s : St V) st, (select S r st s).jobs = s.jobs := by
    intro s st
    rcases select_cases (S := S) s r st with ⟨c, _, he⟩ | ⟨_, q⟩
    · rw [he]; rfl
    · exact q.jobs
  have hset : ∀ (s : St V) o, (settleCore S r o s).jobs = s.jobs := by
    intro s o
    unfold settleCore
    split
    · cases o with
      | fulfilled v => exact hsel _ _
      | rejected e =>
        dsimp only
        split
        · exact hsel _ _
        · exact (report_quiet e _).jobs
    · rfl
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | settle o =>
      unfold runActs
      dsimp only
      split
      · exact hset s o
      · exact (ih _).trans (hset s o)
    | throws e => exact (report_quiet e s).jobs

theorem filter_check {js : List (Job V)} (h : ∀ r, .check r ∉ js) :
    js.filter (fun j => !j.isCheck) = js := by
  rw [List.filter_eq_self]
  intro j hj
  cases j with
  | check r => exact absurd hj (h r)
  | _ => rfl

/-- During hydration a run does at once what the waiting task of the client does. -/
theorem runBlock_hydrate (s : St V) (h : ∀ r, .check r ∉ s.jobs) :
    runBlock S true s = runChecks S (runBlock S false s) ∧
      (∀ r, .check r ∉ (runBlock S true s).jobs) := by
  have hplain : ∀ s' : St V, (∀ r, .check r ∉ s'.jobs) →
      s' = runChecks S s' ∧ (∀ r, .check r ∉ s'.jobs) := by
    intro s' h'
    refine ⟨?_, h'⟩
    rw [runChecks_id (fun r hr => absurd hr (h' r))]
    unfold quietJobs
    rw [filter_check h']
  rw [runBlock_eq, runBlock_eq]
  split
  · refine hplain _ ?_
    rw [(failWith_quiet _ s).jobs]; exact h
  · rename_i v _
    split
    · rename_i e _
      refine hplain _ ?_
      rw [(failWith_quiet e (ran s v)).jobs]; exact h
    · refine hplain _ ?_
      rcases select_cases (S := S) (ran s v) s.next (.value v) with ⟨c, _, he⟩ | ⟨_, q⟩
      · rw [he]; exact h
      · rw [q.jobs]; exact h
    · rw [runThenable_eq, runThenable_eq]
      have hact : ∀ r, .check r ∉ (acted S s v).jobs := by
        unfold acted; rw [runActs_jobs]; exact h
      split
      · exact hplain _ hact
      · have hreg := register_no_check (S := S) s.next v (acted S s v) hact
        generalize register S s.next v (acted S s v) = s2 at hreg ⊢
        simp only [↓reduceIte, Bool.false_eq_true]
        refine ⟨?_, by rw [doCheck_jobs]; exact hreg⟩
        rw [runChecks_eq]
        have e1 : ({ s2 with jobs := (s2.jobs ++ [Job.check s.next]).filter (fun j => !j.isCheck) } : St V) = s2 := by
          rw [List.filter_append, filter_check hreg]
          simp [Job.isCheck]
        dsimp only
        rw [e1, List.foldl_append, fold_id s2.jobs s2 (fun r hr => absurd hr (hreg r))]
        rfl

theorem runBlock_exn (s : St V) (h : (runBlock S true s).exn = none) :
    (runBlock S false s).exn = none := by
  rw [runBlock_eq] at h ⊢
  split at h
  · exact h
  · split at h
    · exact h
    · exact h
    · rename_i v _ _ _
      rw [runThenable_eq] at h ⊢
      split at h
      · rename_i hx; rw [ite_eq_left hx]; exact h
      · rename_i hx
        rw [ite_eq_right hx]
        obtain ⟨js, rs, hreg⟩ := register_eq (S := S) s.next v (acted S s v)
        rw [hreg]
        simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hx
        simpa using hx.1

/-- **await.hydrate.pending**, **await.sync-settle**: the state after hydration is the state after
    `mount` and a flush. The pending fragment is selected in the first run of the block, no task
    waits, and since the states are the same, every later step (a settlement in particular) does what
    it does on the client. The hypotheses: hydration does not throw, and the component is created with
    the block (without it both are the same state, `start_off`). -/
theorem hydrate_start (ps : List (Nat × Outcome V)) (sc : Scope V)
    (ho : isOn S.C sc S.frames = true) (hc : Clean (start S true ps sc)) :
    start S true ps sc = step S (start S false ps sc) .flush ∧
      ∀ r, .check r ∉ (start S true ps sc).jobs := by
  have g := init_good (S := S) sc ps
  have hs : ∀ hyd, start S hyd ps sc = finish (create S hyd { init sc with proms := ps }) := by
    intro hyd; unfold start; rw [ite_eq_left ho]
  rw [hs true] at hc ⊢
  obtain ⟨hf, hc'⟩ := finish_clean hc
  rw [hf]
  rw [hs false]
  have hcr : ∀ hyd, create S hyd { init sc with proms := ps } =
      let s' := runBlock S hyd { init sc with proms := ps, status := .live }
      if s'.exn.isSome then { s' with status := .gone, slot := none } else s' := fun _ => rfl
  obtain ⟨h1, h2⟩ := runBlock_hydrate (S := S) { init sc with proms := ps, status := .live }
    (by intro r hr; cases hr)
  have hst : ∀ hyd, (runBlock S hyd { init sc with proms := ps, status := .live }).stale = false :=
    fun hyd => runBlock_stale hyd _
  have hx : (runBlock S true { init sc with proms := ps, status := .live }).exn = none := by
    have := hc'.1
    rw [hcr] at this
    dsimp only at this
    split at this
    · rename_i h; rw [show (runBlock S true _).exn = none from this] at h; cases h
    · exact this
  have hx' := runBlock_exn _ hx
  rw [hcr true, hcr false]
  dsimp only
  rw [hx, hx']
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, h2⟩
  rw [finish_id hx']
  show _ = finish (flush S _)
  have hfl : flush S (runBlock S false { init sc with proms := ps, status := .live }) =
      runBlock S true { init sc with proms := ps, status := .live } := by
    unfold flush
    dsimp only
    rw [← h1, hx, runEffects_stale (hst true), hx]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [runChecks_id (fun r hr => absurd hr (h2 r))]
    unfold quietJobs
    rw [filter_check h2]
  rw [hfl, finish_id hx]

/-- A component that is created without the block. -/
theorem start_off (ps : List (Nat × Outcome V)) (sc : Scope V) (ho : isOn S.C sc S.frames = false) :
    start S true ps sc = start S false ps sc := by
  unfold start; rw [ho]; rfl

end SvelteRender.Pkg09ControlFlow09
