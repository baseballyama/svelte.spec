/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: every step of a schedule keeps the
  invariants of the await block machine (sec-createawaitblock, sec-flush), and what a flush leaves.
-/
import SvelteRender.Pkg09ControlFlow09Inv

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

variable {V : Type} {S : Sys V}

/-! ## The parts of a flush -/

/-- The first four fields of `T`: what holds whatever the state before is. -/
structure M (s s' : St V) : Prop where
  next : s.next ≤ s'.next
  cur : ∀ r, r < s.next → s'.current r = true → s.current r = true
  settled : ∀ r, r ∈ s.settled → r ∈ s'.settled
  log : ∃ l, s'.log = s.log ++ l ∧ ∀ r, .enter r 0 ∈ l → r ∉ s.settled

theorem T.m {s s' : St V} (h : T S s s') : M s s' := ⟨h.next, h.cur, h.settled, h.log⟩

theorem M.refl (s : St V) : M s s := ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp, by simp⟩⟩

theorem M.trans {a b c : St V} (h1 : M a b) (h2 : M b c) : M a c := by
  refine ⟨Nat.le_trans h1.next h2.next,
    fun r hr hc => h1.cur r hr (h2.cur r (Nat.lt_of_lt_of_le hr h1.next) hc),
    fun r hr => h2.settled r (h1.settled r hr), ?_⟩
  obtain ⟨l1, e1, p1⟩ := h1.log
  obtain ⟨l2, e2, p2⟩ := h2.log
  refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with h | h
  · exact p1 r h
  · exact fun hs => p2 r h (h1.settled r hs)

/-- Destroying the block, or keeping it destroyed. -/
theorem destroy_t (s : St V) (st : Status V) (hst : ∀ x : St V, x.status = st → x.live = false) :
    T S s { s with status := st, slot := none } := by
  have hl := hst { s with status := st, slot := none } rfl
  refine ⟨Nat.le_refl _, fun r _ h => ?_, fun _ h => h, ⟨[], by simp, by simp⟩, fun j => ?_,
    fun _ _ _ sl h => by cases h⟩
  · rw [(current_iff.mp h).1] at hl; cases hl
  · refine ⟨j.ran, fun r h => ?_, j.settled, j.calls, fun _ h => (by cases h), fun _ => rfl, j.seen,
      j.inval, fun h => ?_⟩
    · rw [(current_iff.mp h).1] at hl; cases hl
    · rw [h] at hl; cases hl

/-- The creation of the branch slot and of the block effect. -/
theorem open_t (s : St V) (ho : isOn S.C s.sc S.frames = true) :
    T S s { s with status := .live, slot := none, latest := none } := by
  refine ⟨Nat.le_refl _, fun r _ h => ?_, fun _ h => h, ⟨[], by simp, by simp⟩, fun j => ?_,
    fun _ _ _ sl h => by cases h⟩
  · have := (current_iff.mp h).2; cases this
  · refine ⟨j.ran, fun r h => ?_, j.settled, j.calls, fun _ h => (by cases h), fun _ => rfl, j.seen,
      j.inval, fun _ _ => ho⟩
    have := (current_iff.mp h).2; cases this

theorem create_t (hyd : Bool) (s : St V) (ho : isOn S.C s.sc S.frames = true) :
    T S s (create S hyd s) := by
  have h1 := (open_t s ho).trans (runBlock_t hyd _ rfl)
  unfold create
  dsimp only
  split
  · exact h1.trans (destroy_t _ .gone (fun x h => by simp [St.live, h]))
  · exact h1

theorem not_live_w {s : St V} (h : s.live = false) (js : List (Job V)) : W s js := by
  intro _ r hr
  rw [(current_iff.mp hr).1] at h; cases h

theorem create_w (hyd : Bool) (s : St V) (j : J S s) (ho : isOn S.C s.sc S.frames = true) :
    W (create S hyd s) (create S hyd s).jobs := by
  unfold create
  dsimp only
  split
  · exact not_live_w rfl _
  · exact runBlock_w hyd _ rfl ((open_t s ho).j j)

theorem refresh_cases (s : St V) : (s.slot = none ∧ refresh S s = s) ∨
    ∃ sl, s.slot = some sl ∧
      ((∃ c, build S s sl.st = .ok c ∧
        refresh S s = { s with slot := some { sl with content := c }, gen := s.gen + 1 }) ∨
      ∃ e, build S s sl.st = .error e ∧ refresh S s = failWith S e s) := by
  unfold refresh
  split
  · rename_i h; exact .inl ⟨h, rfl⟩
  · rename_i sl h
    refine .inr ⟨sl, h, ?_⟩
    cases hb : build S s sl.st with
    | ok c => exact .inl ⟨c, rfl, rfl⟩
    | error e => exact .inr ⟨e, rfl, rfl⟩

theorem refresh_t (s : St V) : T S s (refresh S s) := by
  rcases refresh_cases (S := S) s with ⟨_, h⟩ | ⟨sl, hsl, ⟨c, hb, h⟩ | ⟨e, _, h⟩⟩
  · rw [h]; exact .refl s
  · rw [h]
    refine ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp, by simp⟩, fun j => ?_,
      fun j _ hC sl' h' _ _ _ => ?_⟩
    · refine ⟨j.ran, j.latest, j.settled, j.calls, ?_, ?_, j.seen, j.inval, j.on⟩
      · intro sl' h'
        cases h'
        exact ⟨(build_ok j hb).1, fun hC => ((build_ok j hb).2 hC).1⟩
      · intro hd
        have := j.dead hd
        rw [hsl] at this; cases this
    · cases h'
      exact ((build_ok j hb).2 hC).2
  · rw [h]; exact (failWith_quiet e s).t

/-- After the effects of the content have run, the content is what the clause denotes. -/
theorem refresh_d (s : St V) (j : J S s) : D S (refresh S s) := by
  intro hC sl' h' hc hst
  rcases refresh_cases (S := S) s with ⟨h0, h⟩ | ⟨sl, hsl, ⟨c, hb, h⟩ | ⟨e, _, h⟩⟩
  · rw [h, h0] at h'; cases h'
  · rw [h] at h' ⊢
    cases h'
    exact ((build_ok j hb).2 hC).2
  · rw [h] at h' hc
    cases hl : s.live with
    | false => rw [j.dead hl] at hsl; cases hsl
    | true =>
      have := ((failWith_quiet (S := S) e s).t.j j).dead (failWith_ne e s hl hc)
      rw [this] at h'; cases h'

theorem refresh_jobs (s : St V) : (refresh S s).jobs = s.jobs := by
  rcases refresh_cases (S := S) s with ⟨_, h⟩ | ⟨sl, hsl, ⟨c, hb, h⟩ | ⟨e, _, h⟩⟩ <;> rw [h]
  exact (failWith_quiet e s).jobs

theorem refresh_w (s : St V) (js : List (Job V)) (hl : s.live = true) (h : W s js) :
    W (refresh S s) js := by
  rcases refresh_cases (S := S) s with ⟨_, h'⟩ | ⟨sl, hsl, ⟨c, hb, h'⟩ | ⟨e, _, h'⟩⟩
  · rw [h']; exact h
  · rw [h']
    intro hc r a b d
    rcases h hc r a b d with ⟨sl', h1, h2⟩ | h3
    · rw [hsl] at h1; cases h1
      exact .inl ⟨_, rfl, h2⟩
    · exact .inr h3
  · rw [h']; exact failWith_w e s hl js

theorem refreshFailed_t (e : V) (sid : Nat) (c : Option (List (Inst V))) (rest : List Frame)
    (s : St V) (hl : s.live = false) :
    T S s (refreshFailed S e sid c rest s) ∧ (refreshFailed S e sid c rest s).live = false := by
  unfold refreshFailed
  split
  · split
    · refine ⟨⟨Nat.le_refl _, fun r _ h => ?_, fun _ h => h, ⟨[], by simp, by simp⟩, fun j => ?_,
        fun j _ _ sl h => ?_⟩, rfl⟩
      · have := (current_iff.mp h).1; cases this
      · refine ⟨j.ran, fun r h => ?_, j.settled, j.calls, j.content, fun _ => j.dead hl, j.seen,
          j.inval, fun h => (by cases h)⟩
        have := (current_iff.mp h).1; cases this
      · exact absurd h (by simp [j.dead hl])
    · rename_i e2 _
      have q := reportAt_quiet (S := S) (.bound (some sid) [] [] :: rest) e2 s
      refine ⟨q.t, ?_⟩
      cases h : (reportAt S (.bound (some sid) [] [] :: rest) e2 s).live with
      | false => rfl
      | true => rw [(q.live h).1] at hl; cases hl
    · rename_i m _
      exact ⟨(failWith_quiet (S := S) (.model m) s).t, hl⟩
  · exact ⟨.refl s, hl⟩

/-- The state in which the effects of a flush run. -/
def flushing (s : St V) : St V := { s with stale := false, seen := s.sc, inval := false }

/-- The flush of a live block whose if blocks show it. -/
def liveEffects (S : Sys V) (s : St V) : St V :=
  let s1 := if s.inval then runBlock S false (flushing s) else flushing s
  if s1.exn.isSome || !s1.live then s1 else refresh S s1

theorem runEffects_eq (s : St V) (h : s.stale = true) : runEffects S s =
    match s.status with
    | .live =>
      if isOn S.C s.sc S.frames then liveEffects S s
      else { flushing s with status := .off, slot := none }
    | .failed e sid c rest =>
      if isOn S.C s.sc rest then refreshFailed S e sid c rest (flushing s)
      else { flushing s with status := .off }
    | .off => if isOn S.C s.sc S.frames then create S false (flushing s) else flushing s
    | .gone => flushing s := by
  unfold runEffects
  rw [ite_eq_left h]
  rfl

theorem flushing_m (s : St V) : M s (flushing s) :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp [flushing], by simp⟩⟩

theorem flushing_j (s : St V) (j : J S s) (ho : s.live = true → isOn S.C s.sc S.frames = true) :
    J S (flushing s) :=
  ⟨j.ran, j.latest, j.settled, j.calls, j.content, j.dead, fun _ => rfl, fun h => (by cases h),
    fun h _ => ho h⟩

/-- What a part of a step establishes: `M`, the structural invariant, the correctness of the
    content and the waiting task. -/
structure G (S : Sys V) (s s' : St V) : Prop where
  m : M s s'
  good : J S s → W s s.jobs → (D S s ∨ s.stale = true) → J S s' ∧ D S s' ∧ W s' s'.jobs

theorem runEffects_g (s : St V) : G S s (runEffects S s) := by
  cases hst : s.stale with
  | false =>
    have : runEffects S s = s := by unfold runEffects; rw [hst]; rfl
    rw [this]
    refine ⟨M.refl s, fun j w d => ⟨j, ?_, w⟩⟩
    rcases d with d | d
    · exact d
    · rw [hst] at d; cases d
  | true =>
    rw [runEffects_eq s hst]
    split
    · rename_i hs
      have hl : s.live = true := live_iff.mpr hs
      split
      · rename_i ho
        unfold liveEffects
        have h1 : T S (flushing s) (if s.inval then runBlock S false (flushing s) else flushing s) := by
          split
          · exact runBlock_t false _ hl
          · exact .refl _
        generalize hs1 : (if s.inval then runBlock S false (flushing s) else flushing s) = s1 at h1 ⊢
        have hw1 : J S s → W s s.jobs → W s1 s1.jobs := by
          intro j w
          rw [← hs1]
          split
          · exact runBlock_w false _ hl (flushing_j s j (fun _ => ho))
          · exact w
        dsimp only
        split
        · rename_i hx
          refine ⟨(flushing_m s).trans h1.m, fun j w _ => ?_⟩
          have j1 := h1.j (flushing_j s j (fun _ => ho))
          refine ⟨j1, fun hC sl hsl hc hst' => ?_, hw1 j w⟩
          rcases Bool.or_eq_true _ _ |>.mp hx with h | h
          · rw [hc.1] at h; cases h
          · rw [j1.dead (by simpa using h)] at hsl; cases hsl
        · rename_i hx
          refine ⟨(flushing_m s).trans (h1.trans (refresh_t s1)).m, fun j w _ => ?_⟩
          have j1 := h1.j (flushing_j s j (fun _ => ho))
          refine ⟨(refresh_t s1).j j1, refresh_d s1 j1, ?_⟩
          rw [refresh_jobs]
          refine refresh_w s1 _ ?_ (hw1 j w)
          cases hl1 : s1.live with
          | true => rfl
          | false => simp [hl1] at hx
      · have h1 := destroy_t (S := S) (flushing s) .off (fun x h => by simp [St.live, h])
        refine ⟨(flushing_m s).trans h1.m, fun j _ _ => ⟨?_, fun _ sl h => (by cases h), not_live_w rfl _⟩⟩
        exact ⟨j.ran, fun r h => (by have := (current_iff.mp h).1; cases this), j.settled, j.calls,
          fun _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
    · rename_i e sid c rest hs
      have hl : s.live = false := by simp [St.live, hs]
      have hj : J S s → J S (flushing s) := fun j =>
        flushing_j s j (fun h => by rw [h] at hl; cases hl)
      split
      · obtain ⟨h1, h2⟩ := refreshFailed_t (S := S) e sid c rest (flushing s) hl
        refine ⟨(flushing_m s).trans h1.m, fun j _ _ => ⟨h1.j (hj j), ?_, not_live_w h2 _⟩⟩
        intro _ sl hsl
        rw [(h1.j (hj j)).dead h2] at hsl; cases hsl
      · refine ⟨(flushing_m s).trans ⟨Nat.le_refl _, fun r _ h => ?_, fun _ h => h,
          ⟨[], by simp, by simp⟩⟩, fun j _ _ => ⟨?_, fun _ sl h => ?_, not_live_w rfl _⟩⟩
        · have := (current_iff.mp h).1; cases this
        · exact ⟨j.ran, fun r h => (by have := (current_iff.mp h).1; cases this), j.settled, j.calls,
            j.content, fun _ => j.dead hl, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
        · exact absurd h (by simp [flushing, j.dead hl])
    · rename_i hs
      have hl : s.live = false := by simp [St.live, hs]
      have hj : J S s → J S (flushing s) := fun j =>
        flushing_j s j (fun h => by rw [h] at hl; cases hl)
      split
      · rename_i ho
        have h1 := create_t (S := S) false (flushing s) ho
        refine ⟨(flushing_m s).trans h1.m, fun j _ _ => ⟨h1.j (hj j), ?_, create_w false _ (hj j) ho⟩⟩
        exact (h1.d (hj j) (fun _ sl h => absurd h (by simp [flushing, j.dead hl]))).d
      · exact ⟨flushing_m s, fun j _ _ => ⟨hj j,
          fun _ sl h => absurd h (by simp [flushing, j.dead hl]), not_live_w hl _⟩⟩
    · rename_i hs
      have hl : s.live = false := by simp [St.live, hs]
      exact ⟨flushing_m s, fun j _ _ => ⟨flushing_j s j (fun h => by rw [h] at hl; cases hl),
        fun _ sl h => absurd h (by simp [flushing, j.dead hl]), not_live_w hl _⟩⟩

theorem D.or_stale {s : St V} (h : s.stale = true) : D S s :=
  fun _ _ _ _ h' => by rw [h] at h'; cases h'

theorem G.trans {a b c : St V} (h1 : G S a b) (h2 : G S b c) : G S a c :=
  ⟨h1.m.trans h2.m, fun j w d => by
    obtain ⟨j1, d1, w1⟩ := h1.good j w d
    exact h2.good j1 w1 (.inl d1)⟩

theorem runChecks_g (s : St V) : G S s (runChecks S s) := by
  refine ⟨(runChecks_t s).m, fun j w d => ⟨(runChecks_t s).j j, ?_, ?_⟩⟩
  · refine (runChecks_t s).keep (runChecks_rans s) j ?_
    rcases d with d | d
    · exact d
    · exact .or_stale d
  · exact (runChecks_w s w).mono (by simp)

theorem flush_g (s : St V) : G S s (flush S s) := by
  unfold flush
  dsimp only
  split
  · exact runChecks_g s
  · split
    · exact (runChecks_g s).trans (runEffects_g _)
    · exact ((runChecks_g s).trans (runEffects_g _)).trans (runChecks_g _)

/-- No pending task waits after a flush, unless it threw (await.pending). -/
theorem flush_no_check (s : St V) (h : (flush S s).exn = none) (r : Nat) :
    .check r ∉ (flush S s).jobs := by
  have hc : ∀ s : St V, .check r ∉ (runChecks S s).jobs := by
    intro s; rw [runChecks_jobs]; simp [Job.isCheck]
  unfold flush at h ⊢
  dsimp only at h ⊢
  split
  · exact hc _
  · split
    · rename_i h1 h2
      rw [ite_eq_right h1, ite_eq_left h2] at h
      rw [h] at h2; cases h2
    · exact hc _

/-! ## The steps -/

/-- What holds between two steps. -/
structure Good (S : Sys V) (s : St V) : Prop where
  j : J S s
  d : D S s
  w : W s s.jobs
  exn : s.exn = none

theorem finish_m (s : St V) : M s (finish s) := by
  unfold finish
  split
  · exact ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[.thrown _], rfl, by simp⟩⟩
  · exact M.refl s

theorem finish_j (s : St V) (j : J S s) : J S (finish s) := by
  unfold finish
  split
  · refine ⟨?_, ?_, j.settled, ?_, j.content, j.dead, j.seen, j.inval, j.on⟩
    · dsimp only; rw [rans_append]; simpa [rans] using j.ran
    · intro r h; dsimp only; rw [rans_append]; simpa [rans] using j.latest r h
    · dsimp only; rw [rans_append, calls_append]; simpa [rans, calls] using j.calls
  · exact j

theorem finish_clean {s : St V} (h : Clean (finish s)) : finish s = s ∧ Clean s := by
  unfold finish at h ⊢
  split
  · rename_i e he
    rw [he] at h
    exact absurd rfl (h.2.2 s.log e [] rfl)
  · rename_i he
    rw [he] at h
    exact ⟨rfl, h⟩

theorem finish_exn (s : St V) : (finish s).exn = none := by
  unfold finish
  split
  · rfl
  · assumption

/-- The end of a step: it is enough that the invariants of the content hold if nothing was thrown. -/
theorem finish_good (s : St V) (j : J S s) (h : Clean s → D S s ∧ W s s.jobs) : Good S (finish s) := by
  refine ⟨finish_j s j, fun hC sl hsl hc hst => ?_, fun hc => ?_, finish_exn s⟩
  · obtain ⟨he, hc'⟩ := finish_clean hc
    rw [he] at hsl hst ⊢
    exact (h hc').1 hC sl hsl hc' hst
  · obtain ⟨he, hc'⟩ := finish_clean hc
    rw [he]
    exact (h hc').2 hc'

theorem settleCore_settled (r : Nat) (o : Outcome V) (s : St V) (h : s.current r = true) :
    (settleCore S r o s).settled = r :: s.settled := by
  unfold settleCore
  rw [ite_eq_left h]
  have hsel : ∀ (s' : St V) st, (select S r st s').settled = s'.settled := by
    intro s' st
    rcases select_cases (S := S) s' r st with ⟨c, _, he⟩ | ⟨_, q⟩
    · rw [he]; rfl
    · exact q.settled
  cases o with
  | fulfilled v => exact hsel _ _
  | rejected e =>
    dsimp only
    split
    · exact hsel _ _
    · exact (report_quiet e _).settled

/-- Once the current run has settled, nothing waits. -/
theorem settled_w {s : St V} {r : Nat} (hl : s.latest = some r) (h : r ∈ s.settled)
    (js : List (Job V)) : W s js := by
  intro _ r' hr _ hs
  have := (current_iff.mp hr).2
  rw [hl] at this
  cases this
  exact absurd h hs

theorem settle_eq (r : Nat) (o : Outcome V) (s : St V) (h : s.current r = true) :
    settle S r o s = finish { flush S { settleCore S r o s with exn := none } with
      exn := (flush S { settleCore S r o s with exn := none }).exn <|> (settleCore S r o s).exn } := by
  unfold settle; rw [ite_eq_left h]

theorem exn_m (s : St V) (e : Option V) : M s { s with exn := e } :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp, by simp⟩⟩

theorem exn_j (s : St V) (e : Option V) (j : J S s) : J S { s with exn := e } :=
  ⟨j.ran, j.latest, j.settled, j.calls, j.content, j.dead, j.seen, j.inval, j.on⟩

theorem settle_m (r : Nat) (o : Outcome V) (s : St V) : M s (settle S r o s) := by
  cases h : s.current r with
  | false => unfold settle; rw [h]; exact M.refl s
  | true =>
    rw [settle_eq r o s h]
    exact (((settleCore_t r o s).m.trans (exn_m _ _)).trans (flush_g _).m).trans
      ((exn_m _ _).trans (finish_m _))

theorem settle_good (r : Nat) (o : Outcome V) (s : St V) (g : Good S s) : Good S (settle S r o s) := by
  cases h : s.current r with
  | false => unfold settle; rw [h]; exact g
  | true =>
    rw [settle_eq r o s h]
    have j1 := (settleCore_t (S := S) r o s).j g.j
    have d1 := (settleCore_t (S := S) r o s).keep (settleCore_rans r o s) g.j g.d
    have w1 : W (settleCore S r o s) (settleCore S r o s).jobs :=
      settled_w (by rw [runBlock_w.settleCore_latest]; exact (current_iff.mp h).2)
        (by rw [settleCore_settled r o s h]; exact List.mem_cons_self ..) _
    generalize settleCore S r o s = s1 at j1 d1 w1 ⊢
    have hw : W { s1 with exn := none } s1.jobs ∨ s1.exn.isSome := by
      cases hx : s1.exn with
      | some e => exact .inr rfl
      | none => left; rw [show ({ s1 with exn := none } : St V) = s1 by cases s1; simp_all]; exact w1
    cases hx : s1.exn with
    | some e =>
      -- the exception leaves the runtime: only the structural invariant is needed
      have j2 : J S (flush S { s1 with exn := none }) := by
        unfold flush
        dsimp only
        have a := (runChecks_t (S := S) { s1 with exn := none }).j (exn_j s1 none j1)
        split
        · exact a
        · have b := runEffects_j _ a
          split
          · exact b
          · exact (runChecks_t _).j b
      refine finish_good _ (exn_j _ _ j2) (fun hc => ?_)
      have := hc.1
      cases hy : (flush S { s1 with exn := none }).exn <;> simp [hy] at this
    | none =>
      have he : ({ s1 with exn := none } : St V) = s1 := by cases s1; simp_all
      rw [he]
      obtain ⟨j2, d2, w2⟩ := (flush_g (S := S) s1).good j1 w1 (.inl d1)
      have he' : ({ flush S s1 with exn := (flush S s1).exn <|> none } : St V) = flush S s1 := by
        cases hy : (flush S s1).exn <;> (cases hz : flush S s1; simp_all)
      rw [he']
      exact finish_good _ j2 (fun _ => ⟨d2, w2⟩)
where
  runEffects_j (s : St V) (j : J S s) : J S (runEffects S s) := by
    -- `W` is needed only for the waiting task: use it with a run that nothing waits for
    by_cases hst : s.stale = true
    · rw [runEffects_eq s hst]
      split
      · rename_i hs
        have hl : s.live = true := live_iff.mpr hs
        split
        · rename_i ho
          unfold liveEffects
          have j0 := flushing_j s j (fun _ => ho)
          have h1 : J S (if s.inval then runBlock S false (flushing s) else flushing s) := by
            split
            · exact (runBlock_t false (flushing s) hl).j j0
            · exact j0
          generalize (if s.inval then runBlock S false (flushing s) else flushing s) = s1 at h1 ⊢
          dsimp only
          split
          · exact h1
          · exact (refresh_t _).j h1
        · exact ⟨j.ran, fun r h => (by have := (current_iff.mp h).1; cases this), j.settled, j.calls,
            fun _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun h => (by cases h),
            fun h => (by cases h)⟩
      · rename_i e sid c rest hs
        have hl : s.live = false := by simp [St.live, hs]
        have hj := flushing_j s j (fun h => by rw [h] at hl; cases hl)
        split
        · exact (refreshFailed_t (S := S) e sid c rest (flushing s) hl).1.j hj
        · exact ⟨j.ran, fun r h => (by have := (current_iff.mp h).1; cases this), j.settled, j.calls,
            j.content, fun _ => j.dead hl, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
      · rename_i hs
        have hl : s.live = false := by simp [St.live, hs]
        have hj := flushing_j s j (fun h => by rw [h] at hl; cases hl)
        split
        · rename_i ho; exact (create_t false (flushing s) ho).j hj
        · exact hj
      · rename_i hs
        have hl : s.live = false := by simp [St.live, hs]
        exact flushing_j s j (fun h => by rw [h] at hl; cases hl)
    · have : runEffects S s = s := by unfold runEffects; rw [ite_eq_right hst]
      rw [this]; exact j

theorem write_m (s : St V) (sc : Scope V) (i : Bool) : M s (step S s (.write sc i)) :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp [step], by simp⟩⟩

theorem step_m (s : St V) (o : Op V) : M s (step S s o) := by
  cases o with
  | write sc i => exact write_m s sc i
  | flush => exact (flush_g s).m.trans (finish_m _)
  | settle r o =>
    unfold step
    dsimp only
    split
    · exact settle_m r o s
    · exact M.refl s
  | promise k o =>
    unfold step
    dsimp only
    split
    · exact M.refl s
    · exact (jobs_t (S := S) s _ _ s.regs).m
  | job =>
    unfold step
    dsimp only
    split
    · exact M.refl s
    · exact ((jobs_t (S := S) s _ s.proms s.regs).trans (doCheck_t _ _)).m.trans (finish_m _)
    · exact (jobs_t (S := S) s _ s.proms s.regs).m.trans (settle_m _ _ _)
    · exact ((jobs_t (S := S) s _ s.proms s.regs).m.trans (runEffects_g _).m).trans (finish_m _)
  | unmount => exact (destroy_t (S := S) s .gone (fun x h => by simp [St.live, h])).m

theorem step_good (s : St V) (g : Good S s) (o : Op V) : Good S (step S s o) := by
  cases o with
  | write sc i =>
    refine ⟨⟨g.j.ran, g.j.latest, g.j.settled, g.j.calls, g.j.content, g.j.dead,
      fun h => (by cases h), fun _ => rfl, fun _ h => (by cases h)⟩, .or_stale rfl, ?_, g.exn⟩
    exact W.mono g.w (fun j h => List.mem_append_left _ h)
  | flush =>
    obtain ⟨j, d, w⟩ := (flush_g (S := S) s).good g.j g.w (.inl g.d)
    exact finish_good _ j (fun _ => ⟨d, w⟩)
  | settle r o =>
    unfold step
    dsimp only
    split
    · exact settle_good r o s g
    · exact g
  | promise k o =>
    unfold step
    dsimp only
    split
    · exact g
    · have h := jobs_t (S := S) s (s.jobs ++ (s.regs.filter (fun x => x.1 == k)).map (fun x => .react x.2 o))
        (s.proms ++ [(k, o)]) s.regs
      exact ⟨h.j g.j, h.keep rfl g.j g.d, W.mono g.w (fun j h => List.mem_append_left _ h), g.exn⟩
  | job =>
    unfold step
    dsimp only
    split
    · exact g
    · rename_i r js hjs
      have h := jobs_t (S := S) s js s.proms s.regs
      have hc := doCheck_t (S := S) r { s with jobs := js }
      refine finish_good _ (hc.j (h.j g.j)) (fun _ => ⟨hc.keep (doCheck_rans _ _) (h.j g.j) (h.keep rfl g.j g.d), ?_⟩)
      rw [doCheck_jobs]
      have w := g.w
      rw [hjs] at w
      exact doCheck_w r { s with jobs := js } js w
    · rename_i r o js hjs
      have h := jobs_t (S := S) s js s.proms s.regs
      refine settle_good r o _ ⟨h.j g.j, h.keep rfl g.j g.d, ?_, g.exn⟩
      have w := g.w
      rw [hjs] at w
      exact fun a b c d e => (w a b c d e).imp id (by simp)
    · rename_i js hjs
      have h := jobs_t (S := S) s js s.proms s.regs
      have w := g.w
      rw [hjs] at w
      obtain ⟨j, d, w⟩ := (runEffects_g (S := S) { s with jobs := js }).good (h.j g.j)
        (fun a b c d e => (w a b c d e).imp id (by simp)) (.inl (h.keep rfl g.j g.d))
      exact finish_good _ j (fun _ => ⟨d, w⟩)
  | unmount =>
    have h := destroy_t (S := S) s .gone (fun x h => by simp [St.live, h])
    exact ⟨h.j g.j, h.keep rfl g.j g.d, not_live_w rfl _, g.exn⟩

theorem init_good (sc : Scope V) (ps : List (Nat × Outcome V)) :
    Good S { init sc with proms := ps } :=
  ⟨⟨by simp [init, rans], fun r h => (by simp [St.current, St.live, init] at h), by simp [init], rfl,
    fun _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩,
    fun _ _ h => (by cases h), not_live_w rfl _, rfl⟩

theorem start_good (hyd : Bool) (ps : List (Nat × Outcome V)) (sc : Scope V) :
    Good S (start S hyd ps sc) := by
  unfold start
  split
  · rename_i ho
    have h := create_t (S := S) hyd { init sc with proms := ps } ho
    have g := init_good (S := S) sc ps
    exact finish_good _ (h.j g.j) (fun _ => ⟨(h.d g.j (fun _ _ h => by cases h)).d, create_w hyd _ g.j ho⟩)
  · exact init_good sc ps

theorem exec_good : ∀ (ops : List (Op V)) (s : St V), Good S s → Good S (exec S s ops)
  | [], _, g => g
  | o :: ops, s, g => exec_good ops _ (step_good s g o)

theorem exec_m : ∀ (ops : List (Op V)) (s : St V), M s (exec S s ops)
  | [], s => M.refl s
  | o :: ops, s => (step_m s o).trans (exec_m ops _)

/-- The invariants hold in every reachable state. -/
theorem reachable_good {s : St V} (h : Reachable S s) : Good S s := by
  obtain ⟨hyd, ps, sc, ops, rfl⟩ := h
  exact exec_good ops _ (start_good hyd ps sc)

theorem Reachable.exec {s : St V} (h : Reachable S s) (ops : List (Op V)) :
    Reachable S (exec S s ops) := by
  obtain ⟨hyd, ps, sc, ops0, rfl⟩ := h
  exact ⟨hyd, ps, sc, ops0 ++ ops, by simp [Pkg09ControlFlow09.exec]⟩

end SvelteRender.Pkg09ControlFlow09
