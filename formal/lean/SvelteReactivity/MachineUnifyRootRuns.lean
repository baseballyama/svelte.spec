/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): the function of a root effect
  runs once.

  req effect.root.untracked says that the function of `$effect.root` is "called exactly once and is
  never re-run". In the machine a root effect runs when it is created (step 5 of sec-createeffect);
  it could run again only if a round visited it (sec-processbatch, step 5.c), that is, if it were
  scheduled (sec-scheduleeffect). It never is: a write schedules only effects with a dependency
  (MarkReactions, sec-markreactions), and a root effect has none (`root_untracked`); the end of its
  run schedules it only if it is not clean (steps 7.c and 7.d of sec-updatereaction), and a run of a
  root effect records no read, so it ends clean. The invariant `NRS` (every effect that is scheduled
  or in a round in progress is an existing effect that is not a root effect) holds for every task,
  so the machine starts at most one run of each root effect (`root_runs_once`), whatever writes,
  flushes, nested flushes, exceptions and destructions happen.

  Clause references: sec-createeffect, sec-scheduleeffect, sec-markreactions, sec-processbatch,
  sec-updatereaction, sec-runeffect, sec-reactivity-untracked.
-/
import SvelteReactivity.MachineUnifyFrames

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section rootruns
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- Whether effect `e` is scheduled ([[Scheduled]], sec-scheduleeffect) or waits in a round in
  progress (sec-processbatch, step 5.c). -/
def InSF (st : MS V X R) (e : Nat) : Prop := e ∈ st.sched ∨ ∃ l ∈ st.frames, e ∈ l

/-- The invariant of scheduling (req effect.root.untracked): every effect that is scheduled or waits
  in a round is an existing effect that is not a root effect. -/
def NRS (st : MS V X R) : Prop := ∀ e, InSF st e → ∃ r, st.effs e = some r ∧ g.kind r.t ≠ .root

/-- The dependencies ([[Deps]], sec-commitdependencies) of root effects are empty (`RootInv`,
  second part; req untrack.inv.untracked). -/
def RD (st : MS V X R) : Prop := ∀ e r, st.effs e = some r → g.kind r.t = .root → r.deps = []

/-- The invariant of runs of root effects (req effect.root.untracked): no event starts a run of an
  effect that does not exist, and at most one event starts a run of each root effect. -/
def StartInv (st : MS V X R) : Prop :=
  (∀ e, st.effs e = none → starts e st.ev = 0) ∧
    (∀ e r, st.effs e = some r → g.kind r.t = .root → starts e st.ev ≤ 1)

/-! ### Scheduling -/

theorem nrs_add {st st' : MS V X R} (h : NRS g st)
    (hs : ∀ e ∈ st'.sched, e ∈ st.sched ∨ ∃ r, st'.effs e = some r ∧ g.kind r.t ≠ .root)
    (hf : st'.frames = st.frames) (he : EffMono st st') : NRS g st' := by
  intro e hin
  have old : ∀ {e}, InSF st e → ∃ r, st'.effs e = some r ∧ g.kind r.t ≠ .root := by
    intro e hin
    obtain ⟨r, hr, hk⟩ := h e hin
    obtain ⟨r', hr', ht, _⟩ := he e r hr
    exact ⟨r', hr', by rw [ht]; exact hk⟩
  rcases hin with h1 | ⟨l, hl, hel⟩
  · rcases hs e h1 with h2 | h2
    · exact old (.inl h2)
    · exact h2
  · exact old (.inr ⟨l, hf ▸ hl, hel⟩)

theorem nrs_same {st st' : MS V X R} (h : NRS g st) (hs : st'.sched = st.sched) (hf : st'.frames = st.frames)
    (he : st'.effs = st.effs) : NRS g st' :=
  nrs_add g h (fun _ he' => .inl (hs ▸ he')) hf (fun _ r hr => ⟨r, by rw [he]; exact hr, rfl, id⟩)

theorem nrs_keep {st st' : MS V X R} (h : NRS g st) (k : Keep g st st') (hs : st'.sched = st.sched) : NRS g st' :=
  nrs_add g h (fun _ he' => .inl (hs ▸ he')) k.frames k.effs

theorem foldl_sched (l : List Nat) : ∀ (st : MS V X R) (e : Nat), e ∈ (l.foldl schedule st).sched →
    e ∈ st.sched ∨ e ∈ l := by
  induction l with
  | nil => intro st e h; exact .inl h
  | cons a l ih =>
    intro st e h
    rcases ih (schedule st a) e h with h1 | h1
    · unfold schedule at h1
      split at h1
      · exact .inl h1
      · simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact .inl h1
        · exact .inr (by simp [h1])
    · exact .inr (List.mem_cons_of_mem _ h1)

theorem affected_some {st : MS V X R} {x : Sig} {e : Nat} (h : e ∈ affected st x) :
    ∃ r, st.effs e = some r ∧ r.deps ≠ [] := by
  unfold affected at h
  rw [List.mem_filter] at h
  have h2 := h.2
  split at h2
  · rename_i r hr
    refine ⟨r, hr, fun hd => ?_⟩
    simp [hd] at h2
  · cases h2

/-- MarkReactions schedules no root effect: a root effect has no dependency. -/
theorem nrs_markAll {st : MS V X R} (hd : RD g st) (h : NRS g st) (x : Sig) : NRS g (markAll st x) := by
  obtain ⟨l, hm, _⟩ := markAll_eq st x
  have hs : ∀ e ∈ (markAll st x).sched, e ∈ st.sched ∨ ∃ r, (markAll st x).effs e = some r ∧ g.kind r.t ≠ .root := by
    intro e he
    rcases foldl_sched _ st e he with h1 | h1
    · exact .inl h1
    · obtain ⟨r, hr, hne⟩ := affected_some h1
      refine .inr ⟨r, by rw [hm]; exact hr, fun hk => hne (hd e r hr hk)⟩
  exact nrs_add g h hs (by rw [hm]) (by rw [hm]; exact fun _ r hr => ⟨r, hr, rfl, id⟩)

/-- As `nrs_markAll`, for a write of the run in progress. -/
theorem nrs_markRun {st : MS V X R} (hd : RD g st) (h : NRS g st) (x : Sig) : NRS g (markRun st x) := by
  obtain ⟨l, hm, _⟩ := markRun_eq st x
  have hs : ∀ e ∈ (markRun st x).sched, e ∈ st.sched ∨ ∃ r, (markRun st x).effs e = some r ∧ g.kind r.t ≠ .root := by
    intro e he
    rcases foldl_sched _ st e he with h1 | h1
    · exact .inl h1
    · obtain ⟨r, hr, hne⟩ := affected_some (List.mem_filter.mp h1).1
      refine .inr ⟨r, by rw [hm]; exact hr, fun hk => hne (hd e r hr hk)⟩
  exact nrs_add g h hs (by rw [hm]) (by rw [hm]; exact fun _ r hr => ⟨r, hr, rfl, id⟩)

theorem nrs_wr {st : MS V X R} (hd : RD g st) (h : NRS g st) (b : Bool) (i : Nat) (v : V) :
    NRS g (wr g b st i v) := by
  unfold wr
  split
  · exact h
  split
  · exact nrs_same g h rfl rfl rfl
  dsimp only
  obtain ⟨bb, hb, _⟩ := ensureBatch_eq st
  rw [hb]
  have h3 := nrs_markAll g (st := ({ st with bopen := true, bid := bb, d := setS g.x i v st.d, bws := st.bws ++ [(bb, i, v)] } : MS V X R))
    hd (nrs_same g h rfl rfl rfl) (.src i)
  split
  · have h4 := nrs_markRun g (st := ({ st with bopen := true, bid := bb, d := setS g.x i v st.d, bws := st.bws ++ [(bb, i, v)] } : MS V X R))
      hd (nrs_same g h rfl rfl rfl) (.src i)
    obtain ⟨stk', ha, _⟩ := addWrite_eq (markRun ({ st with bopen := true, bid := bb, d := setS g.x i v st.d, bws := st.bws ++ [(bb, i, v)] } : MS V X R) (.src i)) i
    rw [ha]; exact nrs_same g h4 rfl rfl rfl
  · exact h3

theorem nrs_wrList (ws : List (Nat × V)) : ∀ (st : MS V X R), RD g st → NRS g st → NRS g (wrList g ws st) := by
  induction ws with
  | nil => intro st _ h; exact h
  | cons p ws ih =>
    intro st hd h
    exact ih _ (fun e r hr hk => hd e r (by rw [← wr_effs g false st p.1 p.2]; exact hr) hk) (nrs_wr g hd h false p.1 p.2)

theorem nrs_drainD {st : MS V X R} (hd : RD g st) (h : NRS g st) : NRS g (drainD g st) := by
  unfold drainD
  exact nrs_wrList g _ _ hd (nrs_same g h rfl rfl rfl)

theorem nrs_readE {st : MS V X R} (hd : RD g st) (h : NRS g st) (b : Bool) (s : Sig) : NRS g (readE g b s st).1 := by
  unfold readE
  dsimp only
  apply nrs_drainD g
  · split
    · unfold recordTop; split <;> exact hd
    · exact hd
  · split
    · unfold recordTop; split <;> exact nrs_same g h rfl rfl rfl
    · exact nrs_same g h rfl rfl rfl

theorem rd_effs {st st' : MS V X R} (hd : RD g st) (he : st'.effs = st.effs) : RD g st' :=
  fun e r hr hk => hd e r (by rw [← he]; exact hr) hk

theorem markAll_effs (st : MS V X R) (x : Sig) : (markAll st x).effs = st.effs := by
  obtain ⟨l, h, _⟩ := markAll_eq st x; rw [h]

theorem markRun_effs (st : MS V X R) (x : Sig) : (markRun st x).effs = st.effs := by
  obtain ⟨l, h, _⟩ := markRun_eq st x; rw [h]

theorem ensureBatch_effs (st : MS V X R) : (ensureBatch st).effs = st.effs := by
  obtain ⟨b, h, _⟩ := ensureBatch_eq st; rw [h]

theorem nrs_ensureBatch {st : MS V X R} (h : NRS g st) : NRS g (ensureBatch st) := by
  obtain ⟨b, hb, _⟩ := ensureBatch_eq st; rw [hb]; exact nrs_same g h rfl rfl rfl

theorem nrs_schedIf {S : MS V X R} {e : Nat} (h : NRS g S)
    (hk : S.dirtyB e = true → ∃ r, S.effs e = some r ∧ g.kind r.t ≠ .root) :
    NRS g (if S.dirtyB e = true then schedule S e else S) := by
  split
  · rename_i hd
    obtain ⟨r, hr, hk'⟩ := hk hd
    refine nrs_add g h (fun x hx => ?_) (by unfold schedule; split <;> rfl)
      (by unfold schedule; split <;> exact fun _ q hq => ⟨q, hq, rfl, id⟩)
    unfold schedule at hx
    split at hx
    · exact .inl hx
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact .inl hx
      · subst hx
        exact .inr ⟨r, by unfold schedule; split <;> exact hr, hk'⟩
  · exact h

theorem commitRun_ev (td : Option (List (Nat × V))) (st : MS V X R) :
    ∃ l, (commitRun g td st).ev = st.ev ++ l ∧ ∀ e n, MEv.start e n ∉ l := by
  cases hstk : st.stk with
  | nil => unfold commitRun; simp only [hstk]; exact ⟨[], by simp, by simp⟩
  | cons f fs =>
    unfold commitRun
    simp only [hstk]
    cases hr : st.effs f.e with
    | none => exact ⟨[], by simp, by simp⟩
    | some r =>
      by_cases hd : r.dead = true
      · simp only [hd, ↓reduceIte]
        cases td with
        | some ws => exact ⟨[MEv.stop f.e true f.rq, MEv.teardown f.e], by rw [(wrList_stk g _ _).2]; simp, by simp⟩
        | none => exact ⟨[MEv.stop f.e false f.rq], rfl, by simp⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        split
        · exact ⟨[MEv.stop f.e td.isSome f.rq], by unfold schedule; split <;> rfl, by simp⟩
        · exact ⟨[MEv.stop f.e td.isSome f.rq], rfl, by simp⟩

theorem abruptRun_ev (st : MS V X R) :
    ∃ l, (abruptRun st).ev = st.ev ++ l ∧ ∀ e n, MEv.start e n ∉ l := by
  unfold abruptRun
  split
  · exact ⟨[], by simp, by simp⟩
  · dsimp only
    split
    · exact ⟨[MEv.stop _ _ _], rfl, by simp⟩
    · split
      · exact ⟨[MEv.stop _ _ _], rfl, by simp⟩
      · exact ⟨[MEv.stop _ _ _], rfl, by simp⟩

theorem nrs_asgE {st : MS V X R} (hd : RD g st) (h : NRS g st) (d : Nat) (w : V) : NRS g (asgE g d w st) := by
  unfold asgE
  dsimp only
  apply nrs_drainD g
  · split
    · exact hd
    · exact rd_effs g hd (by rw [markRun_effs, ensureBatch_effs])
  · split
    · exact nrs_same g h rfl rfl rfl
    · apply nrs_markRun g
      · exact rd_effs g hd (by rw [ensureBatch_effs])
      · exact nrs_ensureBatch g (nrs_same g h rfl rfl rfl)

theorem rd_rk {st st' : MS V X R} (hi : RootInv g st) (k : RK st st') : RD g st' := (hi.rk g k).2

/-! ### Every task -/

/-- Runs of root effects start only once (sec-createeffect): a step that starts no run keeps the
  invariant. -/
theorem si_keep {st st' : MS V X R} (h : StartInv g st) (he : EffMono st st')
    (hev : ∃ l, st'.ev = st.ev ++ l ∧ ∀ e n, MEv.start e n ∉ l) : StartInv g st' := by
  obtain ⟨l, el, sl⟩ := hev
  have h0 : ∀ x, starts x l = 0 := by
    intro x
    unfold starts
    rw [List.countP_eq_zero]
    intro a ha
    cases a with
    | start y n => exact absurd ha (sl y n)
    | _ => simp
  refine ⟨fun e hn => ?_, fun e r hr hk => ?_⟩
  · have hn0 : st.effs e = none := by
      cases h0' : st.effs e with
      | none => rfl
      | some r0 =>
        obtain ⟨r', hr', _⟩ := he e r0 h0'
        rw [hn] at hr'; cases hr'
    rw [el, starts_append, h0, h.1 e hn0]
  · rw [el, starts_append, h0, Nat.add_zero]
    cases h0' : st.effs e with
    | none => rw [h.1 e h0']; exact Nat.zero_le _
    | some r0 =>
      obtain ⟨r', hr', ht, _⟩ := he e r0 h0'
      rw [hr] at hr'; cases hr'
      exact h.2 e r0 h0' (by rw [← ht]; exact hk)

theorem Keep.si {st st' : MS V X R} (k : Keep g st st') (h : StartInv g st) : StartInv g st' := by
  obtain ⟨l, el, _, sl⟩ := k.ev
  exact si_keep g h k.effs ⟨l, el, sl⟩

/-- Steps 5 and 6 of RunEffect and steps 1 to 5 of UpdateReaction: the run of `e` starts; it is not
  a root effect or no run of it has started yet. -/
theorem startRun_rs {st : MS V X R} (hs : Good g st) (hi : RootInv g st) (h : NRS g st) (hst : StartInv g st)
    {e : Nat} {r : ER V X} (he : st.effs e = some r) (hfirst : g.kind r.t = .root → starts e st.ev = 0) :
    NRS g (startRun g e st) ∧ StartInv g (startRun g e st) := by
  have k1 := abortE_keep g hs .rerun e
  have n1 : NRS g (abortE g .rerun e st) := by
    unfold abortE
    simp only [he]
    split
    · refine nrs_wrList g _ _ (rd_rk g hi (rk_oset (r' := { r with req := false }) he rfl rfl rfl rfl)) ?_
      exact nrs_add g h (fun x hx => .inl hx) rfl (effMono_oset he rfl id)
    · exact h
  have s1 := k1.si g hst
  obtain ⟨r1, hr1, ht1, _⟩ := abortE_rec g .rerun e st he
  have hev1 : ∃ l, (abortE g .rerun e st).ev = st.ev ++ l ∧ ∀ x, starts x l = 0 := by
    obtain ⟨l, el, _, sl⟩ := k1.ev
    refine ⟨l, el, fun x => ?_⟩
    unfold starts; rw [List.countP_eq_zero]
    intro a ha
    cases a with
    | start y n => exact absurd ha (sl y n)
    | _ => simp
  unfold startRun
  simp only [hr1]
  refine ⟨nrs_add g n1 (fun x hx => .inl hx) rfl (effMono_oset hr1 rfl id), fun x hn => ?_, fun x q hq hk => ?_⟩
  · simp only [oset] at hn
    split at hn
    · cases hn
    · rename_i hxe
      rw [starts_append, s1.1 x hn]
      simp [starts, Ne.symm hxe]
  · simp only [oset] at hq
    split at hq
    · rename_i hxe
      subst hxe; cases hq
      have hk' : g.kind r.t = .root := by rw [← ht1]; exact hk
      obtain ⟨l, el, sl⟩ := hev1
      rw [starts_append, el, starts_append, sl, hfirst hk']
      simp [starts]
    · rename_i hxe
      rw [starts_append]
      have := s1.2 x q hq hk
      have h0 : starts x ([MEv.start e r1.runs] : List (MEv R)) = 0 := by simp [starts, Ne.symm hxe]
      omega

variable (hg : g.x.Acyclic)
include hg

/-- The end of a run (steps 7 and 8 of sec-runeffect, step 7 of sec-updatereaction): only an effect
  that is not a root effect can be scheduled again, since the run of a root effect recorded no read
  and ends clean. -/
theorem nrs_commitRun {st : MS V X R} (hi : RootInv g st) (h : NRS g st) (td : Option (List (Nat × V))) :
    NRS g (commitRun g td st) := by
  cases hstk : st.stk with
  | nil => unfold commitRun; simp only [hstk]; exact h
  | cons f fs =>
    have hf := hi.1 f (by rw [hstk]; simp)
    have h0 : NRS g ({ st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e) } : MS V X R) :=
      nrs_same g h rfl rfl rfl
    unfold commitRun
    simp only [hstk]
    cases hr : st.effs f.e with
    | none => exact h0
    | some r =>
      by_cases hd : r.dead = true
      · simp only [hd, ↓reduceIte]
        split
        · exact nrs_wrList g _ _ (rd_effs g hi.2 rfl) (nrs_same g h0 rfl rfl rfl)
        · exact h0
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine nrs_schedIf g (nrs_add g h0 (fun x hx => .inl hx) rfl (effMono_oset hr rfl (fun h' => absurd h' hd))) (fun hdirty => ?_)
        refine ⟨_, by exact ite_eq_left rfl, fun hk => ?_⟩
        have hacc : f.acc = [] := hf.2 (by unfold isRootB; rw [hr]; simpa using hk)
        unfold MS.dirtyB at hdirty
        simp [oset, hacc] at hdirty

omit hg in
theorem nrs_abruptRun {st : MS V X R} (h : NRS g st) : NRS g (abruptRun st) := by
  unfold abruptRun
  split
  · exact nrs_same g h rfl rfl rfl
  · rename_i f fs hstk
    dsimp only
    split
    · exact nrs_same g h rfl rfl rfl
    · rename_i r hr
      split
      · exact nrs_same g h rfl rfl rfl
      · exact nrs_add g h (fun x hx => .inl hx) rfl (effMono_oset hr rfl id)

omit hg in
theorem unlink_sched (e : Nat) (st : MS V X R) : (unlink e st).sched = st.sched := by
  unfold unlink; split <;> (try split) <;> (try split) <;> rfl

omit hg in
theorem kill_sched (e : Nat) (st : MS V X R) : (kill e st).sched = st.sched := by
  unfold kill; split <;> rfl

omit hg in
/-- The task-level precondition: RunEffect (sec-runeffect) is applied only to an effect that is not
  a root effect. -/
def TPre : Task V X → MS V X R → Prop
  | .runE e, st => ∀ r, st.effs e = some r → g.kind r.t ≠ .root
  | _, _ => True

omit hg in
theorem nrs_flushStep {st : MS V X R} (h : NRS g st) :
    NRS g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) := by
  intro e hin
  apply h e
  rcases hin with h1 | ⟨l, hl, hel⟩
  · cases h1
  · simp only [List.mem_cons] at hl
    rcases hl with hl | hl
    · subst hl
      rcases List.mem_append.mp hel with h2 | h2
      · exact .inl h2
      · unfold pullE at h2
        rw [List.mem_eraseDups, List.mem_filter, List.mem_flatten] at h2
        exact .inr h2.1
    · exact .inr ⟨l, hl, hel⟩

/-- **No root effect is ever scheduled, and no run of a root effect starts twice, in any task**
  (req effect.root.untracked, sec-createeffect, sec-processbatch). -/
theorem go_rs (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → RootInv g st → NRS g st →
    StartInv g st → TPre g t st → NRS g (go g n t st) ∧ StartInv g (go g n t st) := by
  induction n with
  | zero => intro t st _ _ h s _; exact ⟨nrs_same g h rfl rfl rfl, s⟩
  | succ n ih =>
    intro t st hs hi h s ht
    cases t with
    | runE e =>
      rw [go]
      split
      · exact ⟨h, s⟩
      · rename_i r hr
        split
        · exact ⟨h, s⟩
        · have k0 := clearKids_keep g hs e
          have n0 := nrs_keep g h k0 (by unfold clearKids; split <;> rfl)
          have i0 := hi.rk g (clearKids_rk e st)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          obtain ⟨n1, s1⟩ := ih (.destroyKids r.kids) _ k0.good i0 n0 (k0.si g s) trivial
          have i1 := go_root g hg n (.destroyKids r.kids) _ k0.good i0
          have k2 := teardownE_keep g p1.good e
          have n2 : NRS g (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) := by
            unfold teardownE
            split
            · rename_i q hq
              split
              · exact nrs_wrList g _ _ (rd_rk g i1 (rk_oset (r' := { q with td := none }) hq rfl rfl rfl rfl))
                  (nrs_add g n1 (fun x hx => .inl hx) rfl (effMono_oset hq rfl id))
              · exact n1
            · exact n1
          have s2 := k2.si g s1
          have i2 := i1.rk g (teardownE_rk g e _)
          dsimp only
          split
          · exact ⟨n2, s2⟩
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨q, hq, _⟩ := live_some hl
            obtain ⟨r', hr', ht', _⟩ := (k0.effs.trans p1.effs |>.trans k2.effs) e r hr
            rw [hq] at hr'; cases hr'
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            have hnr : g.kind q.t ≠ .root := by rw [ht']; exact ht r hr
            obtain ⟨n3, s3⟩ := startRun_rs g k2.good i2 n2 s2 hq (fun hk => absurd hk hnr)
            exact ih _ _ p3.good (startRun_root g i2 e (by rw [hq]; rfl)) n3 s3 trivial
    | exec p =>
      cases p with
      | done td =>
        rw [go]
        exact ⟨nrs_commitRun g hg hi h td, si_keep g s (commitRun_ok g hg hs (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) td).1.effs (commitRun_ev g td st)⟩
      | throw =>
        rw [go]
        exact ⟨nrs_abruptRun g h, si_keep g s (abruptRun_ok g hg hs).1.effs (abruptRun_ev st)⟩
      | read s' k =>
        rw [go]
        have kr := readE_keep g hg hs (tracksTop g st) s'
        exact ih _ _ kr.good (readE_root g hi s') (nrs_readE g hi.2 h _ s') (kr.si g s) trivial
      | readU s' k =>
        rw [go]
        have kr := readE_keep g hg hs false s'
        exact ih _ _ kr.good (hi.rk g ((rk_eq (by rfl) (by rfl)).trans (drainD_rk g _))) (nrs_readE g hi.2 h _ s')
          (kr.si g s) trivial
      | write i v next =>
        rw [go]
        have kr := wr_keep g hs (tracksTop g st) i v
        exact ih _ _ kr.good (hi.rk g (wr_rk g _ st i v)) (nrs_wr g hi.2 h _ i v) (kr.si g s) trivial
      | assign d v next =>
        rw [go]
        have kr := asgE_keep g hg hs d v
        exact ih _ _ kr.good (hi.rk g (asgE_rk g d v st)) (nrs_asgE g hi.2 h d v) (kr.si g s) trivial
      | spawn t next =>
        rw [go]
        have p1 := (go_post g hg n (.spawn t) hs).1
        have i1 := go_root g hg n (.spawn t) st hs hi
        obtain ⟨n1, s1⟩ := ih (.spawn t) st hs hi h s trivial
        split
        · exact ⟨nrs_abruptRun g n1, si_keep g s1 (abruptRun_ok g hg p1.good).1.effs (abruptRun_ev _)⟩
        · exact ih _ _ p1.good i1 n1 s1 trivial
      | flush next =>
        rw [go]
        have p1 := (go_post g hg n .flush hs).1
        have i1 := go_root g hg n .flush st hs hi
        obtain ⟨n1, s1⟩ := ih .flush st hs hi h s trivial
        split
        · exact ⟨nrs_abruptRun g n1, si_keep g s1 (abruptRun_ok g hg p1.good).1.effs (abruptRun_ev _)⟩
        · exact ih _ _ p1.good i1 n1 s1 trivial
      | signal next =>
        rw [go]
        have kr := setRq_keep g hs
        exact ih _ _ kr.good (hi.rk g (setRq_rk st)) (nrs_keep g h kr (by unfold setRq; split <;> rfl)) (kr.si g s) trivial
      | tracking k => rw [go]; exact ih _ _ hs hi h s trivial
    | spawn t =>
      rw [go]
      split
      · exact ⟨h, s⟩
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        obtain ⟨rc, hc, hct, _⟩ := create_new t st
        have hnone : st.effs st.next = none := by
          cases h' : st.effs st.next with
          | none => rfl
          | some _ => have := hs.2.1 st.next (by simp [h']); omega
        have i1 := create_root g hs hi t
        have n1 : NRS g (create t st) := nrs_add g h (fun x hx => .inl hx) rfl p1.effs
        have s1 : StartInv g (create t st) := si_keep g s p1.effs ⟨[MEv.create st.next t (topEff st)], rfl, by simp⟩
        have h0 : starts st.next (create t st).ev = 0 := by
          show starts st.next (st.ev ++ [MEv.create st.next t (topEff st)]) = 0
          rw [starts_append, s.1 _ hnone]; rfl
        split
        · rename_i hk
          have kb := ensureBatch_keep g p1.good
          have nb := nrs_keep g n1 kb (by obtain ⟨b, hb, _⟩ := ensureBatch_eq (create t st); rw [hb])
          have ks := schedule_keep g kb.good st.next
          obtain ⟨rc', hrc', hrt', _⟩ := kb.effs st.next rc hc
          have ns : NRS g (schedule (ensureBatch (create t st)) st.next) := by
            refine nrs_add g nb (fun x hx => ?_) ks.frames ks.effs
            unfold schedule at hx
            split at hx
            · exact .inl hx
            · simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx
              · exact .inl hx
              · subst hx
                refine .inr ⟨rc', by unfold schedule; split <;> exact hrc', ?_⟩
                rw [hrt', hct, hk]; simp
          have ka := attach_keep g hg ks.good (topEff st) st.next
          exact ⟨nrs_keep g ns ka (by unfold attach; split <;> (try split) <;> rfl), ka.si g (ks.si g (kb.si g s1))⟩
        · rename_i hk
          obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨n3, s3⟩ := startRun_rs g p1.good i1 n1 s1 hc (fun _ => h0)
          have i3 := startRun_root g i1 st.next (by rw [hc]; rfl)
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          have i4 := go_root g hg n (.exec (g.prog t)) _ p3.good i3
          obtain ⟨n4, s4⟩ := ih (.exec (g.prog t)) _ p3.good i3 n3 s3 trivial
          split
          · exact ih _ _ p4.good i4 n4 s4 trivial
          · have ka := attach_keep g hg p4.good (topEff st) st.next
            exact ⟨nrs_keep g n4 ka (by unfold attach; split <;> (try split) <;> rfl), ka.si g s4⟩
    | destroyE e =>
      rw [go]
      split
      · exact ⟨h, s⟩
      · rename_i r hr
        split
        · exact ⟨h, s⟩
        · have k0 := clearKids_keep g hs e
          have n0 := nrs_keep g h k0 (by unfold clearKids; split <;> rfl)
          have i0 := hi.rk g (clearKids_rk e st)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          obtain ⟨n1, s1⟩ := ih (.destroyKids r.kids) _ k0.good i0 n0 (k0.si g s) trivial
          have i1 := go_root g hg n (.destroyKids r.kids) _ k0.good i0
          have k2 := teardownE_keep g p1.good e
          have n2 : NRS g (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) := by
            unfold teardownE
            split
            · rename_i q hq
              split
              · exact nrs_wrList g _ _ (rd_rk g i1 (rk_oset (r' := { q with td := none }) hq rfl rfl rfl rfl))
                  (nrs_add g n1 (fun x hx => .inl hx) rfl (effMono_oset hq rfl id))
              · exact n1
            · exact n1
          have k3 := markDead_keep g hg k2.good e
          exact ⟨nrs_keep g n2 k3 ((kill_sched _ _).trans (unlink_sched _ _)),
            k3.si g (k2.si g s1)⟩
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact ⟨h, s⟩
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        have n1 : NRS g (abortE g .destroy c st) := by
          unfold abortE
          split
          · rename_i q hq
            split
            · exact nrs_wrList g _ _ (rd_rk g hi (rk_oset (r' := { q with req := false }) hq rfl rfl rfl rfl))
                (nrs_add g h (fun x hx => .inl hx) rfl (effMono_oset hq rfl id))
            · exact h
          · exact h
        have i1 := hi.rk g (abortE_rk g .destroy c st)
        have s1 := k1.si g s
        split
        · rename_i rc hc
          split
          · have k2 := detach_keep g k1.good c
            exact ih _ _ k2.good (i1.rk g (detach_rk c _)) (nrs_keep g n1 k2 (by unfold detach; split <;> rfl))
              (k2.si g s1) trivial
          · have p2 := (go_post g hg n (.destroyE c) k1.good).1
            obtain ⟨n2, s2⟩ := ih (.destroyE c) _ k1.good i1 n1 s1 trivial
            exact ih _ _ p2.good (go_root g hg n (.destroyE c) _ k1.good i1) n2 s2 trivial
        · exact ih _ _ k1.good i1 n1 s1 trivial
    | flush =>
      rw [go]
      split
      · exact ⟨h, s⟩
      · split
        · exact ⟨h, s⟩
        · split
          · exact ⟨nrs_same g h rfl rfl rfl, s⟩
          · split
            · exact ⟨nrs_same g h rfl rfl rfl, s⟩
            · rename_i hsv hx hsc hlim
              have hle : st.count ≤ g.limit := by omega
              have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
              have i0 := hi.rk g (rk_eq (st' := { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }) (by rfl) (by rfl))
              obtain ⟨n1, s1⟩ := ih .round _ q0.1.good i0 (nrs_flushStep g h) s trivial
              have p1 := (go_post g hg n .round q0.1.good).1
              exact ih _ _ p1.good (go_root g hg n .round _ q0.1.good i0) n1 s1 trivial
    | round =>
      rw [go]
      split
      · exact ⟨h, s⟩
      · split
        · exact ⟨h, s⟩
        · rename_i fs hf
          refine ⟨fun e hin => h e ?_, s⟩
          rcases hin with h1 | ⟨l, hl, hel⟩
          · exact .inl h1
          · exact .inr ⟨l, by rw [hf]; exact List.mem_cons_of_mem _ hl, hel⟩
        · rename_i e es fs hf
          have hs1 := good_frames g hs (es :: fs)
          have hin : ∃ r, st.effs e = some r ∧ g.kind r.t ≠ .root := h e (.inr ⟨e :: es, by rw [hf]; simp, by simp⟩)
          have n1 : NRS g ({ st with frames := es :: fs } : MS V X R) := by
            intro x hx
            apply h x
            rcases hx with h1 | ⟨l, hl, hel⟩
            · exact .inl h1
            · simp only [List.mem_cons] at hl
              rcases hl with hl | hl
              · rw [hl] at hel; exact .inr ⟨e :: es, by rw [hf]; simp, List.mem_cons_of_mem _ hel⟩
              · exact .inr ⟨l, by rw [hf]; exact List.mem_cons_of_mem _ hl, hel⟩
          have i1 := hi.rk g (rk_eq (st' := { st with frames := es :: fs }) (by rfl) (by rfl))
          dsimp only
          split
          · have kd := (isDirtyE_ok g hg hs1 e).1
            have nd : NRS g (isDirtyE g e { st with frames := es :: fs }).2 := by
              unfold isDirtyE
              split
              · split
                · exact n1
                · exact nrs_drainD g hi.2 (nrs_same g n1 rfl rfl rfl)
              · exact n1
            have id := i1.rk g (isDirtyE_rk g e _)
            have sd := kd.si g s
            split
            · have p2 := (go_post g hg n (.runE e) kd.good).1
              obtain ⟨r0, hr0, hk0⟩ := hin
              obtain ⟨r1, hr1, ht1, _⟩ := kd.effs e r0 hr0
              have tp : TPre g (.runE e) (isDirtyE g e { st with frames := es :: fs }).2 := by
                intro q hq; rw [hr1] at hq; cases hq; rw [ht1]; exact hk0
              obtain ⟨n2, s2⟩ := ih (.runE e) _ kd.good id nd sd tp
              exact ih _ _ p2.good (go_root g hg n (.runE e) _ kd.good id) n2 s2 trivial
            · exact ih _ _ kd.good id nd sd trivial
          · exact ih _ _ hs1 i1 n1 s trivial

/-- **No root effect is ever scheduled, and every root effect runs at most once**
  (req effect.root.untracked: the function of `$effect.root` "is called exactly once and is never
  re-run"; sec-createeffect, sec-scheduleeffect, sec-processbatch). In every reachable state, every
  scheduled effect is an existing effect that is not a root effect, and the events so far contain at
  most one start of a run of each root effect. -/
theorem mreach_rs {st : MS V X R} (h : MReach g st) : NRS g st ∧ StartInv g st := by
  induction h with
  | init vals =>
    exact ⟨fun e hin => by rcases hin with h1 | ⟨l, hl, _⟩ <;> simp [MS.init] at *,
      fun e _ => rfl, fun e r hr => by simp [MS.init] at hr⟩
  | step op hr ih =>
    rename_i st
    have ti := mreach_inv g hg hr
    have hs := ti.1
    have hi := mreach_root g hg hr
    obtain ⟨n0, s0⟩ := ih
    have settle_rs : ∀ S : MS V X R, NRS g S → StartInv g S → NRS g (settle S) ∧ StartInv g (settle S) := by
      intro S hn hsi
      unfold settle
      split
      · refine ⟨fun e hin => ?_, hsi⟩
        rcases hin with h1 | ⟨l, hl, _⟩
        · cases h1
        · cases hl
      · exact ⟨nrs_same g hn rfl rfl rfl, hsi⟩
    cases op with
    | set i v => exact ⟨nrs_wr g hi.2 n0 false i v, (wr_keep g hs false i v).si g s0⟩
    | assign d v => exact ⟨nrs_asgE g hi.2 n0 d v, (asgE_keep g hg hs d v).si g s0⟩
    | get s => exact ⟨nrs_readE g hi.2 n0 false s, (readE_keep g hg hs false s).si g s0⟩
    | disconnect k =>
      show NRS g (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st) ∧
        StartInv g (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · rename_i ha
        have k1 := disconnect_keep g hs k ha
        exact ⟨nrs_drainD g hi.2 (nrs_same g n0 rfl rfl rfl), (k1.trans g (drainD_keep g k1.good)).si g s0⟩
      · exact ⟨n0, s0⟩
    | flush fuel =>
      obtain ⟨n1, s1⟩ := go_rs g hg fuel .flush st hs hi n0 s0 trivial
      exact settle_rs _ n1 s1
    | mount t fuel =>
      obtain ⟨n1, s1⟩ := go_rs g hg fuel (.spawn t) st hs hi n0 s0 trivial
      exact settle_rs _ n1 s1
    | destroy e fuel =>
      obtain ⟨n1, s1⟩ := go_rs g hg fuel (.destroyE e) st hs hi n0 s0 trivial
      exact settle_rs _ n1 s1

/-- **The function of `$effect.root` is never re-run** (req effect.root.untracked). In every
  reachable state, at most one run of each root effect has started: the run when it was created. -/
theorem root_runs_once {st : MS V X R} (h : MReach g st) {e : Nat} {r : ER V X} (he : st.effs e = some r)
    (hk : g.kind r.t = .root) : starts e st.ev ≤ 1 :=
  (mreach_rs g hg h).2.2 e r he hk

/-- **No root effect is ever scheduled** (req effect.root.untracked, sec-scheduleeffect): in every
  reachable state, no scheduled effect is a root effect. -/
theorem root_never_scheduled {st : MS V X R} (h : MReach g st) {e : Nat} (hs : e ∈ st.sched) :
    ∃ r, st.effs e = some r ∧ g.kind r.t ≠ .root :=
  (mreach_rs g hg h).1 e (.inl hs)

end rootruns

end SvelteReactivity.XM
