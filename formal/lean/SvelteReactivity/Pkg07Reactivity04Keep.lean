/-
  Annex D.1, package 07-reactivity-04: an effect whose run threw, or that a flush dropped, afterwards.

  * `reach_idle` (req reactivity.inv.error-containment): in every state of the host, whatever exceptions the
    operations before ended with, the graph of signals, the versions and the tree of effects are well formed;
  * `failed_reads` (req reactivity.inv.error-containment, req
    reactivity.error.effect-no-boundary-ends-flush): the failing effect keeps exactly the dependencies that its
    run read before the throw; `own_write` : its own writes do not schedule it;
  * `reruns`, `reruns_assign` : it runs again when one of them changes after the run;
  * `next_scheduled` : a dropped effect runs when it is next scheduled.

  Clause references: sec-updatereaction, sec-adddependency, sec-commitdependencies, sec-markreactions,
  sec-flushbatch, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity04Destroy

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.Pkg07Reactivity01 (VI)
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : BG V X R}

/-! ### The states of the host -/

/-- A state between operations from outside any reaction: no run and no flush is in progress. -/
structure Idle (g : BG V X R) (st : BS V X R) : Prop where
  bs : Bs g st
  stk : st.m.stk = []
  frames : st.m.frames = []
  count : st.m.count = 0

/-- `s` comes after `st`: more events, the versions of signals only increase, effects persist. -/
structure After (g : BG V X R) (st s : BS V X R) : Prop where
  log : ∃ l, s.log = st.log ++ l
  vs : VerStep st.m.d s.m.d
  eff : EffMono st.m s.m
  held : Hl [] [] [] st.m st.log s.m s.log

omit [Inhabited V] [DecidableEq V] in
theorem How.task_cases (h : How) : (h.task : T V X) = .flush ∨ (h.task : T V X) = .sync := by
  cases h with
  | micro => exact .inl rfl
  | _ => exact .inr rfl

variable (hg : g.x.Acyclic)
include hg

theorem idle_init (vals : Nat → V) : Idle g (BS.init (X := X) (R := R) vals) :=
  ⟨⟨⟨DReach.init vals, fun _ h => (nomatch h), fun _ h => (nomatch h), fun h => (nomatch h)⟩, ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
    ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, fun _ h => (nomatch h), rfl⟩, rfl, rfl, rfl⟩

/-- The end of an operation. -/
theorem settle_ok {st s : BS V X R} (hb : Bs g st) (h : Sm g [] [] st.m st.log s.m s.log) : Idle g (settleB s) ∧ After g st (settleB s) := by
  have k : Bs g (s.throwing none) := h.bs (s := s.throwing none) hb rfl
  have hk : Good g.mg (settleB s).m ∧ VI (settleB s).m ∧ TI g (settleB s).m :=
    ⟨⟨k.good.1, k.good.2.1, k.good.2.2.1, k.good.2.2.2⟩, ⟨k.vi.1, fun _ h => (nomatch h)⟩, ⟨k.ti.lt, k.ti.kid⟩⟩
  refine ⟨⟨⟨hk.1, hk.2.1, hk.2.2, fun _ h => (nomatch h), rfl⟩, rfl, rfl, rfl⟩, h.pg.log, h.pg.vs, h.pg.eff, fun e key he hh => ?_⟩
  rcases h.held [] e key he hh with h' | h'
  · exact .inl (heldX_same (a := s.m) (b := (settleB s).m) rfl rfl (fun _ => rfl) id h')
  · exact .inr h'

theorem start_sm {st : BS V X R} (hb : Bs g st) (h : How) : Sm g [] [] st.m st.log (h.start st).m (h.start st).log := by
  unfold How.start startBatch
  cases h with
  | micro =>
    dsimp only; split
    · exact hb.log hg [.batch]
    · exact hb.refl hg
  | _ => exact hb.refl hg

/-- Every operation from outside keeps the invariants, whether it returns or ends with an exception. -/
theorem op_ok {st s : BS V X R} {o : Obs V X} {fuel : Nat} {op : Op V} (hi : Idle g st) (h : runOp g fuel op st = some (s, o)) :
    Idle g s ∧ After g st s := by
  have hb := hi.bs
  have data : ∀ m : MS V X R, Em g [] [] st.m m → m.stk.map sk = st.m.stk.map sk → m.count = st.m.count →
      Idle g { st with m := m } ∧ After g st { st with m := m } := by
    intro m em hk hc
    have h1 := hb.em0 hg em hk
    refine ⟨⟨h1.bs (s := { st with m := m }) hb hb.err, ?_, h1.frames.trans hi.frames, hc.trans hi.count⟩, h1.pg.log, h1.pg.vs, h1.pg.eff, h1.held []⟩
    have h2 := h1.stk; rw [hi.stk] at h2; simpa using h2
  cases op with
  | set i v => cases h; exact data _ (wr_em hg hb.good false i v) (wr_sk _ _ _ _) (wr_keep g.mg hb.good false i v).count
  | assign d v => cases h; exact data _ (asgE_em hg hb.good d v) (asgE_sk _ _ _) (asgE_keep g.mg hg hb.good d v).count
  | get sg =>
    cases h
    have k := (readE_keep g.mg hg hb.good false sg)
    refine data _ (readE_em hg hb.good false sg) ?_ k.count
    have h2 := k.stk; rw [hi.stk] at h2 ⊢; simp at h2; rw [h2]
  | flush w =>
    obtain ⟨s1, h1, h2, _⟩ := runOp_flush' h
    subst h2
    have hs := start_sm hg hb w
    have hb1 := hs.bs hb (start_bs hb w).err
    refine settle_ok hg hb (hs.trans ?_)
    cases w <;> exact task_ok hg h1 hb1 trivial
  | mount t =>
    simp only [runOp, Option.map_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h; cases h2
    exact settle_ok hg hb (task_ok hg (run_goB g h1) hb trivial)
  | destroy e =>
    simp only [runOp, Option.map_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h; cases h2
    exact settle_ok hg hb (task_ok hg (run_goB g h1) hb trivial)

/-- **req reactivity.inv.error-containment, first sentence.** In every state that operations from outside
  reach, however many of their effects, teardowns and deriveds have thrown, with or without error boundaries:
  the deriveds are in a state of `XM.DReach`, for which `XM.consistency` and `XM.dep_change_reruns` hold (the
  second sentence of the requirement); every version that an effect has recorded stands for the value that the
  effect read (`VI`); and [[Parent]] and [[Children]] agree (`TI`). -/
theorem reach_idle {st : BS V X R} (h : Reach g st) : Idle g st := by
  induction h with
  | init vals => exact idle_init hg vals
  | step fuel op _ h ih => exact (op_ok hg ih h).1

/-- `s` comes after `st` by any operations from outside. -/
inductive Later (g : BG V X R) : BS V X R → BS V X R → Prop
  | refl (st : BS V X R) : Later g st st
  | step {st s1 s : BS V X R} {o : Obs V X} (fuel : Nat) (op : Op V) : runOp g fuel op st = some (s1, o) → Later g s1 s → Later g st s

theorem after_refl {st : BS V X R} (hi : Idle g st) : After g st st :=
  ⟨⟨[], by simp⟩, ver_self hg hi.bs.good, EffMono.refl _, fun _ _ _ h => .inl h⟩

omit hg in
theorem After.trans {a b c : BS V X R} (h : After g a b) (k : After g b c) : After g a c := by
  refine ⟨?_, h.vs.trans k.vs, h.eff.trans k.eff, h.held.trans k.held h.log k.log⟩
  obtain ⟨l, h1⟩ := h.log; obtain ⟨l', h2⟩ := k.log
  exact ⟨l ++ l', by rw [h2, h1, List.append_assoc]⟩

theorem later_ok {st s : BS V X R} (hi : Idle g st) (h : Later g st s) : Idle g s ∧ After g st s := by
  induction h with
  | refl => exact ⟨hi, after_refl hg hi⟩
  | step fuel op h _ ih =>
    obtain ⟨h1, h2⟩ := op_ok hg hi h
    obtain ⟨h3, h4⟩ := ih h1
    exact ⟨h3, h2.trans h4⟩

/-! ### A flush that completes -/

/-- A flush that ends without an exception leaves nothing scheduled (step 4 of sec-flush, step 5 of
  sec-processbatch). -/
theorem flush_empty {t : T V X} {st s : BS V X R} (h : run g t st = some s) (ht : t = .flush ∨ t = .sync) (hb : Bs g st) (he : s.err = none) :
    s.m.sched = [] := by
  let K' : T V X → BS V X R → BS V X R → Prop := fun t _ s => (t = .flush ∨ t = .sync) → s.err = none → s.m.sched = []
  refine hoare_add g (K' := K') (step_ok hg) (fun t st hj => ?_) h ⟨hb, by rcases ht with h | h <;> subst h <;> trivial⟩ ht he
  by_cases hf : t = .flush
  · subst hf
    rw [step_flush]; dsimp only
    have loop : ∀ s : BS V X R, Pr.All (fun _ _ => True) (fun t st s => Post g t st s ∧ K' t st s) (K' .flush st) ((perform .round s).bind (fun s =>
          if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) := by
      intro s
      simp only [all_bind, all_perform]
      refine ⟨trivial, fun s1 _ => ?_⟩
      split
      · exact fun _ _ => rfl
      · exact ⟨trivial, fun s2 h2 => h2.2⟩
    split
    · rename_i h; exact fun _ _ => h
    split
    · split
      · exact fun _ _ => rfl
      · simp only [all_bind, all_perform]
        refine ⟨trivial, fun s1 _ => ?_⟩
        split
        · exact fun _ _ => rfl
        · exact loop s1
    · exact loop _
  · by_cases hs : t = .sync
    · subst hs
      rw [step_sync]; simp only [all_seqE, all_perform]
      refine ⟨trivial, fun s1 _ => ⟨fun h _ h' => absurd h' h, fun _ => ?_⟩⟩
      split
      · rename_i h; exact fun _ _ => h
      · simp only [all_bind, all_perform, all_seqE, all_done]
        exact ⟨trivial, fun s2 _ => ⟨fun h _ h' => absurd h' h, fun _ => ⟨trivial, fun s3 h3 _ he => h3.2 (.inr rfl) he⟩⟩⟩
    · exact all_true (fun s h => absurd h (by simp [hf, hs])) _

/-- Effect `e` is up to date with the key `k`: its last run ended, it did not invalidate itself, and every
  dependency that this run recorded has, brought up to date, the version, so the value, that the run read. -/
def UpToDate (e : Nat) (k : Key V X) (m : MS V X R) : Prop :=
  ∃ r, m.effs e = some r ∧ keyOf r = k ∧ k.2.1 = true ∧ k.2.2 = false ∧ ∀ dp ∈ k.1, m.d.curVer dp.sig = dp.ver ∧ fresh m.d dp.sig ∧ m.d.cur dp.sig = dp.val

/-- After a flush that returns, an effect that was waiting or up to date before it has run, or is destroyed,
  or is up to date with what its last run read. (Or a batch was dropped: a nested flush ended with an
  exception that the calling function caught.) -/
theorem flush_runs {st s : BS V X R} {h : How} {fuel : Nat} (hi : Idle g st) (hr : runOp g fuel (.flush h) st = some (s, .returned))
    {e : Nat} {k : Key V X} (hh : HeldX [] e k st.m) :
    s.m.dead e = true ∨ Seen st.log s.log e ∨ UpToDate e k s.m := by
  obtain ⟨h1, h2⟩ := op_ok hg hi hr
  obtain ⟨s1, h3, h4, h5⟩ := runOp_flush' hr
  have he : s1.err = none := by
    cases he : s1.err with
    | none => rfl
    | some x => rw [he] at h5; cases h <;> cases h5
  have hs : s.m.sched = [] := by
    have := flush_empty hg (s := s1) h3 h.task_cases (start_bs hi.bs h) he
    rw [h4]; exact this
  rcases h2.held e k (by simp) hh with ⟨r, h6, h7⟩ | h7
  · rcases h7 with h7 | ⟨h7, _, h8⟩
    · exact .inl (by unfold MS.dead; rw [h6]; exact h7)
    · have hd : s.m.dirtyB e = false := by
        cases hd : s.m.dirtyB e with
        | false => rfl
        | true => rcases h8 hd with h | h
                  · rw [hs] at h; cases h
                  · cases h
      rw [dirtyB_false_iff h6] at hd
      subst h7
      refine .inr (.inr ⟨r, h6, rfl, hd.2.1, hd.1, fun dp hdp => ?_⟩)
      obtain ⟨h9, h10⟩ := hd.2.2 dp hdp
      exact ⟨h9, h10, (h1.bs.vi.1 e r h6 dp hdp).2 h9⟩
  · exact .inr (.inl h7)

/-! ### A change after the run -/

omit hg in
theorem reach_self (d : DS V X R) (s : Sig) : reachB d s s = true := by
  cases s <;> (rw [reachB]; simp)

/-- A Set from outside that changes source `i` schedules every live effect that has read it or a derived that
  depends on it, whatever its status is, and gives it a version that no run has recorded. -/
theorem set_schedules {st : BS V X R} (hi : Idle g st) {i : Nat} {v : V} (hv : g.x.srcEquals i v (st.m.d.sval i) = false)
    {e : Nat} {r : ER V X} (hr : st.m.effs e = some r) (hd : r.dead = false) {dp : Dep (Except X V)} (hdp : dp ∈ r.deps)
    (hre : reachB st.m.d (.src i) dp.sig = true) :
    let s := wr g.mg false st.m i v
    e ∈ s.sched ∧ s.effs e = some r ∧ HeldX [] e (keyOf r) s ∧ (dp.sig = .src i → dp.ver < s.d.curVer (.src i)) := by
  intro s
  have hb := hi.bs
  have hrun : st.m.running e = false := by unfold MS.running; rw [hi.stk]; rfl
  have heff : s.effs e = some r := by show (wr g.mg false st.m i v).effs e = _; rw [wr_effs]; exact hr
  have hx : g.mg.x.srcEquals i v (st.m.d.sval i) = false := hv
  have main : e ∈ s.sched ∧ s.d = setS g.x i v st.m.d := by
    rcases wr_cases g.mg false st.m i v with h | ⟨h, _⟩ | ⟨l', stk', b, h, _, _, h1⟩
    · exfalso
      have h2 : (wr g.mg false st.m i v).d.sver i = st.m.d.wv + 1 := by
        unfold wr; rw [hx]; simp only [Bool.false_eq_true, ↓reduceIte]
        have : g.mg.server = false := rfl
        rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨b, hb', _⟩ := ensureBatch_eq st.m
        rw [hb']
        obtain ⟨l, hl, _⟩ := markAll_eq ({ st.m with bopen := true, bid := b, d := setS g.mg.x i v st.m.d, bws := st.m.bws ++ [(b, i, v)] } : MS V X R) (.src i)
        dsimp only; rw [hl]; unfold setS; simp [hx, fset]
      rw [h] at h2
      have := (dreach_inv g.mg.x hg hb.good.1).1.sverLe i; omega
    · cases h
    · refine ⟨?_, ?_⟩
      · show e ∈ (wr g.mg false st.m i v).sched; rw [h]
        exact h1 e r hr (hb.good.2.1 e (by simp [hr])) hrun hd dp hdp hre
      · show (wr g.mg false st.m i v).d = _; rw [h]; rfl
  refine ⟨main.1, heff, ⟨r, heff, .inr ⟨rfl, ?_, fun _ => .inl main.1⟩⟩, fun hs => ?_⟩
  · rw [running_of_stk (st := st.m) (wr_keep g.mg hb.good false i v).stk]; exact hrun
  · have h3 : dp.ver ≤ st.m.d.wv := (hb.vi.1 e r hr dp hdp).1
    rw [main.2]; unfold setS; rw [hv]; simp only [Bool.false_eq_true, ↓reduceIte, DS.curVer, fset]; omega

/-- **req reactivity.inv.error-containment** and **req reactivity.error.effect-no-boundary-ends-flush**: an
  effect runs again when one of the dependencies that its last run read changes after the run. `st` is any
  state between operations, for example the one after a flush that the effect ended with an exception
  (`effect_no_boundary`: then `r.deps` is what the failed run read, and `e` may be dirty by its own writes and
  not scheduled); `op` is a Set that changes source `i`, which the effect has read; then any operations
  follow, and a flush that returns. Then `e` has run since, or is destroyed (or another exception has dropped
  its batch, `Seen`). -/
theorem reruns {st s1 s2 s : BS V X R} {o : Obs V X} {i : Nat} {v : V} {f1 f2 : Nat} {h : How} (hi : Idle g st)
    {e : Nat} {r : ER V X} (hr : st.m.effs e = some r) (hd : r.dead = false) {dp : Dep (Except X V)} (hdp : dp ∈ r.deps) (hs : dp.sig = .src i)
    (hv : g.x.srcEquals i v (st.m.d.sval i) = false) (h1 : runOp g f1 (.set i v) st = some (s1, o)) (h2 : Later g s1 s2)
    (h3 : runOp g f2 (.flush h) s2 = some (s, .returned)) : s.m.dead e = true ∨ Seen s1.log s.log e := by
  obtain ⟨i1, _⟩ := op_ok hg hi h1
  obtain ⟨i2, a2⟩ := later_ok hg i1 h2
  obtain ⟨_, a3⟩ := op_ok hg i2 h3
  cases h1
  obtain ⟨_, _, hh, hver⟩ := set_schedules hg hi hv hr hd hdp (by rw [hs]; exact reach_self _ _)
  rcases a2.held e _ (by simp) hh with h' | h'
  · rcases flush_runs hg i2 h3 h' with h4 | h4 | ⟨_, _, _, _, _, h4⟩
    · exact .inl h4
    · exact .inr (h4.post a2.log)
    · exfalso
      have h5 := (h4 dp hdp).1
      have h6 := hver hs
      have h7 : (wr g.mg false st.m i v).d.curVer (.src i) ≤ s.m.d.curVer (.src i) := by
        have hvs := a2.vs.trans a3.vs
        by_cases hc : s.m.d.curVer (.src i) = (wr g.mg false st.m i v).d.curVer (.src i)
        · exact Nat.le_of_eq hc.symm
        · exact Nat.le_trans (hvs.srcLe _) (Nat.le_of_lt (hvs.verFresh _ hc))
      rw [hs] at h5; omega
  · exact .inr (h'.pre a3.log)

/-- The same for a source below a derived that the effect has read: after the flush the effect has run again,
  or is destroyed, or the derived, evaluated again, still has the value that the failed run read (the
  dependency has not changed). -/
theorem reruns_derived {st s1 s2 s : BS V X R} {o : Obs V X} {i : Nat} {v : V} {f1 f2 : Nat} {h : How} (hi : Idle g st)
    {e : Nat} {r : ER V X} (hr : st.m.effs e = some r) (hd : r.dead = false) {dp : Dep (Except X V)} (hdp : dp ∈ r.deps)
    (hre : reachB st.m.d (.src i) dp.sig = true) (hv : g.x.srcEquals i v (st.m.d.sval i) = false)
    (h1 : runOp g f1 (.set i v) st = some (s1, o)) (h2 : Later g s1 s2) (h3 : runOp g f2 (.flush h) s2 = some (s, .returned)) :
    s.m.dead e = true ∨ Seen s1.log s.log e ∨ (fresh s.m.d dp.sig ∧ s.m.d.cur dp.sig = dp.val) := by
  obtain ⟨i1, _⟩ := op_ok hg hi h1
  obtain ⟨i2, a2⟩ := later_ok hg i1 h2
  obtain ⟨_, a3⟩ := op_ok hg i2 h3
  cases h1
  obtain ⟨_, _, hh, _⟩ := set_schedules hg hi hv hr hd hdp hre
  rcases a2.held e _ (by simp) hh with h' | h'
  · rcases flush_runs hg i2 h3 h' with h4 | h4 | ⟨_, _, _, _, _, h4⟩
    · exact .inl h4
    · exact .inr (.inl (h4.post a2.log))
    · exact .inr (.inr (h4 dp hdp).2)
  · exact .inr (.inl (h'.pre a3.log))

/-- **Each of them runs when it is next scheduled** (req reactivity.error.effect-no-boundary-ends-flush). An
  effect that no run has completed yet, for example a user effect whose first run a failed flush has dropped,
  and that is scheduled, runs in the next flush that returns, unless it is destroyed. (For an effect that has
  run before and that a change has scheduled, `reruns` and `reruns_derived` say it.) -/
theorem next_scheduled {st s2 s : BS V X R} {f2 : Nat} {h : How} (hi : Idle g st) {e : Nat} {r : ER V X} (hr : st.m.effs e = some r)
    (hn : r.ran = false) (hsc : e ∈ st.m.sched) (h2 : Later g st s2) (h3 : runOp g f2 (.flush h) s2 = some (s, .returned)) :
    s.m.dead e = true ∨ Seen st.log s.log e := by
  obtain ⟨i2, a2⟩ := later_ok hg hi h2
  obtain ⟨_, a3⟩ := op_ok hg i2 h3
  have hh : HeldX [] e (keyOf r) st.m := ⟨r, hr, .inr ⟨rfl, by unfold MS.running; rw [hi.stk]; rfl, fun _ => .inl hsc⟩⟩
  rcases a2.held e _ (by simp) hh with h' | h'
  · rcases flush_runs hg i2 h3 h' with h4 | h4 | ⟨_, _, _, h4, _⟩
    · exact .inl h4
    · exact .inr (h4.post a2.log)
    · simp only [keyOf] at h4; rw [hn] at h4; cases h4
  · exact .inr (h'.pre a3.log)

/-! ### What the failing run read, and its own writes -/

/-- The signal that the next step of the function reads with tracking. -/
def readOf (g : BG V X R) : BP V X → BS V X R → List Sig
  | .read s _, st => if tracksTop g.mg st.m then [s] else []
  | _, _ => []

/-- The function `p` comes from `st` to `p'` in `st'`, and reads the signals `rs` with tracking on the way
  (not those that the runs nested in it read). -/
inductive Reads (g : BG V X R) : BP V X → BS V X R → List Sig → BP V X → BS V X R → Prop
  | refl (p : BP V X) (st : BS V X R) : Reads g p st [] p st
  | step {p p1 p' : BP V X} {st st1 st' : BS V X R} {rs : List Sig} : DCall g (.exec p, st) (.exec p1, st1) → Reads g p1 st1 rs p' st' →
      Reads g p st (readOf g p st ++ rs) p' st'

omit hg in
theorem mem_recordX_sig {acc : List (Dep (Except X V))} {s : Sig} {ver : Nat} {x : Except X V} {t : Sig} :
    (∃ dp ∈ recordX acc s ver x, dp.sig = t) ↔ (∃ dp ∈ acc, dp.sig = t) ∨ t = s := by
  have hl : ∀ acc : List (Dep (Except X V)), (lookup acc s).isSome = true ↔ ∃ dp ∈ acc, dp.sig = s := by
    intro acc
    induction acc with
    | nil => simp [lookup]
    | cons a acc ih => simp only [lookup]; split <;> simp_all
  unfold recordX
  split
  · rename_i h
    exact ⟨.inl, fun h' => h'.elim id (fun h' => h' ▸ (hl acc).1 h)⟩
  · constructor
    · rintro ⟨dp, h1, h2⟩
      rcases List.mem_append.mp h1 with h1 | h1
      · exact .inl ⟨dp, h1, h2⟩
      · simp at h1; subst h1; exact .inr h2.symm
    · rintro (⟨dp, h1, h2⟩ | h)
      · exact ⟨dp, List.mem_append_left _ h1, h2⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), h.symm⟩

/-- **The dependencies of the failing effect** (req reactivity.inv.error-containment, req
  reactivity.error.effect-no-boundary-ends-flush). The run of effect `f.e` in progress in `st` reads the
  signals `rs` and comes to `st'`. Then the run record has exactly the signals that it had and `rs`; the run
  starts with none (`startRun`), and a throw makes them the dependencies of the effect (`effect_no_boundary`,
  `r.deps = f.acc`). -/
theorem failed_reads {p p' : BP V X} {st st' : BS V X R} {rs : List Sig} (h : Reads g p st rs p' st') (hb : Bs g st)
    {f : Fr V X} {fs : List (Fr V X)} (hs : st.m.stk = f :: fs) :
    ∃ f' fs', st'.m.stk = f' :: fs' ∧ f'.e = f.e ∧ ∀ s, (∃ dp ∈ f'.acc, dp.sig = s) ↔ (∃ dp ∈ f.acc, dp.sig = s) ∨ s ∈ rs := by
  induction h generalizing f fs with
  | refl p st => exact ⟨f, fs, hs, rfl, fun s => by simp⟩
  | @step p p1 p' st st1 st' rs hd _ ih =>
    have pre1 := path_pre g (J := fun t st => Bs g st ∧ Pre t st) (K := Post g) (step_ok hg)
      (Path.step (A := fun _ _ => True) (a := (.exec p, st)) trivial hd (.refl _)) ⟨hb, by show st.m.stk ≠ []; rw [hs]; simp⟩
    -- one step
    have one : ∃ f1 fs1, st1.m.stk = f1 :: fs1 ∧ f1.e = f.e ∧ ∀ s, (∃ dp ∈ f1.acc, dp.sig = s) ↔ (∃ dp ∈ f.acc, dp.sig = s) ∨ s ∈ readOf g p st := by
      have same : st1.m.stk.map sk = st.m.stk.map sk → readOf g p st = [] → ∃ f1 fs1, st1.m.stk = f1 :: fs1 ∧ f1.e = f.e ∧ ∀ s, (∃ dp ∈ f1.acc, dp.sig = s) ↔ (∃ dp ∈ f.acc, dp.sig = s) ∨ s ∈ readOf g p st := fun hk hr => by
        rw [hs] at hk
        cases h1 : st1.m.stk with
        | nil => rw [h1] at hk; cases hk
        | cons f1 fs1 =>
          rw [h1] at hk; simp only [List.map_cons, List.cons.injEq, sk, Prod.mk.injEq] at hk
          exact ⟨f1, fs1, rfl, hk.1.1, fun s => by rw [hr, hk.1.2]; simp⟩
      obtain ⟨k, hk⟩ := hd
      dsimp only at hk
      -- a step that calls another task first
      have two : ∀ {t : T V X} {f : BS V X R → Pr V X R}, ¬ IsEx t → Pre t st → (∀ s, ∃ q, f s = perform (.exec q) (s.throwing none)) →
          (∀ {s}, Post g t st s → Sm g [] [] st.m st.log s.m s.log) → PCall g ((perform t st).bind f) (.exec p1, st1) k → st1.m.stk.map sk = st.m.stk.map sk := by
        intro t f ht hpre hf hpost h
        rcases pcall_bind g h with ⟨k', h1, _⟩ | ⟨a, h0, h1⟩
        · have := (pcall_perform g h1).1; cases this; exact absurd trivial ht
        · obtain ⟨q, h2⟩ := hf a; rw [h2] at h1
          have := (pcall_perform g h1).1; cases this
          rw [interp_perform] at h0
          exact (hpost (task_ok hg h0 hb hpre)).stk
      cases p with
      | ret td tx =>
        exfalso; rw [step_ret, hs] at hk; dsimp only at hk; repeat' split at hk
        all_goals first | exact pcall_done g hk | (have := (pcall_perform g hk).1; cases this)
      | throw x =>
        exfalso; rw [step_throw, hs] at hk; dsimp only at hk; repeat' split at hk
        all_goals first | exact pcall_done g hk | (have := (pcall_perform g hk).1; cases this)
      | read s k =>
        rw [step_read] at hk
        have := (pcall_perform g hk).1; cases this
        have h1 := readE_sk (g := g) (tracksTop g.mg st.m) s st.m hs
        cases h2 : (readE g.mg (tracksTop g.mg st.m) s st.m).1.stk with
        | nil => rw [h2] at h1; cases h1
        | cons f1 fs1 =>
          rw [h2] at h1; simp only [List.map_cons, List.cons.injEq, sk, Prod.mk.injEq] at h1
          refine ⟨f1, fs1, rfl, h1.1.1, fun t => ?_⟩
          rw [h1.1.2]; unfold readOf
          cases ht : tracksTop g.mg st.m with
          | true => simp only [↓reduceIte]; rw [mem_recordX_sig]; simp [ht]
          | false => simp [ht]
      | readU s k =>
        rw [step_readU] at hk
        have := (pcall_perform g hk).1; cases this
        exact same (by show (readE g.mg false s st.m).1.stk.map sk = _; rw [readE_sk (g := g) false s st.m hs, hs]; rfl) rfl
      | write i v n =>
        rw [step_write] at hk
        have := (pcall_perform g hk).1; cases this
        exact same (wr_sk _ _ _ _) rfl
      | assign i v n =>
        rw [step_assign] at hk
        have := (pcall_perform g hk).1; cases this
        exact same (asgE_sk _ _ _) rfl
      | spawn t k =>
        rw [step_exec_spawn] at hk
        refine same (two (by simp [IsEx]) ?_ (fun s => ⟨_, rfl⟩) id hk) rfl
        cases ht : topEff st.m with
        | none => trivial
        | some p => exact topEff_isSome hb ht
      | destroy t k => rw [step_exec_destroy] at hk; exact same (two (t := .destroy t) (by simp [IsEx]) trivial (fun s => ⟨_, rfl⟩) id hk) rfl
      | flush k => rw [step_exec_flush] at hk; exact same (two (t := .sync) (by simp [IsEx]) trivial (fun s => ⟨_, rfl⟩) id hk) rfl
    obtain ⟨f1, fs1, h1, h2, h3⟩ := one
    obtain ⟨f2, fs2, h4, h5, h6⟩ := ih pre1.1 h1
    exact ⟨f2, fs2, h4, h5.trans h2, fun s => by rw [h6, h3]; simp [or_assoc]⟩

omit hg in
/-- **A write of the run does not schedule its effect** (req reactivity.inv.error-containment; step 1.a of
  sec-markreactions): the effect of the run in progress is scheduled after the write only if it was before;
  and the end of a run that throws schedules nothing (step 8 of sec-updatereaction, `popRun_pg`). -/
theorem own_write {m : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (hs : m.stk = f :: fs) (i : Nat) (v : V)
    (h : f.e ∈ (wr g.mg true m i v).sched) : f.e ∈ m.sched := by
  unfold wr at h
  split at h
  · exact h
  split at h
  · exact h
  obtain ⟨b, hb, _⟩ := ensureBatch_eq m
  simp only [hb, ↓reduceIte] at h
  obtain ⟨stk', ha, _⟩ := addWrite_eq (markRun ({ m with bopen := true, bid := b, d := setS g.mg.x i v m.d, bws := m.bws ++ [(b, i, v)] } : MS V X R) (.src i)) i
  rw [ha] at h
  have sub : ∀ (l : List Nat) (a : MS V X R), f.e ∈ (l.foldl schedule a).sched → f.e ∈ l ∨ f.e ∈ a.sched := by
    intro l; induction l with
    | nil => exact fun _ h => .inr h
    | cons x l ih =>
      intro a h
      rcases ih (schedule a x) h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · unfold schedule at h; split at h
        · exact .inr h
        · rcases List.mem_append.mp h with h | h
          · exact .inr h
          · simp at h; exact .inl (by simp [h])
  rcases sub _ _ h with h | h
  · have := (List.mem_filter.mp h).2
    simp [topEff, hs] at this
  · exact h

end SvelteReactivity.Pkg07Reactivity04
