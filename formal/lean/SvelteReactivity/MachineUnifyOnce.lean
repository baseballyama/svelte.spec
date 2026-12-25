/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): flushes in which no effect
  writes.

  req reactivity.inv.termination says: "If no effect writes a source, each effect runs at most
  once per flush." Here this is proved for the extended machine (`flush_once`): when no function of
  an effect writes a source, assigns a derived or creates an effect, no teardown writes and no abort
  listener writes (`NoWrites`), a flush from a reachable state makes at most one round, so the round
  limit is never reached, and no effect starts more than one run during the flush, whatever the
  deriveds read, the `flushSync()` calls made by the effects and the exceptions. The reason is the
  invariant `NW`: the reads that a run in progress has recorded are up to date with their versions
  (`CleanDeps`), since a step that writes nothing changes no up-to-date signal (`Frame`), so when the
  run ends its effect is clean and nothing is scheduled again (steps 7.c and 7.d of
  sec-updatereaction). Since nothing is scheduled during a round, a `flushSync()` called by an
  effect finds nothing to run. `NoWrites` also excludes CreateEffect; `MachineUnifyOnceRoots.lean`
  allows it in the functions of root effects.

  Clause references: sec-reactivity-invariant-termination, sec-flushbatch, sec-processbatch,
  sec-updatereaction, sec-isdirty, sec-scheduleeffect, sec-runeffect, sec-get.
-/
import SvelteReactivity.MachineUnifyServer

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

/-! ### The abort listeners of deriveds write nothing -/

section lw
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (hL : ∀ k n, g.listenD k n = [])
include hL

theorem abortD_lw (k : Nat) (why : Why) (st : DS V X R) : (abortD g k why st).lw = st.lw := by
  unfold abortD; split <;> simp [hL]

omit hL in
theorem commitX_lw (k : Nat) (r : RunRes V X R) : (commitX k r).lw = r.st.lw := by
  unfold commitX; dsimp only; split <;> rfl

omit hL in
theorem runX_lw (k : Nat) (rec : XRec V X R k) (hrec : ∀ j h st, (rec j h st).lw = st.lw) :
    ∀ (p : XProg V X) acc uacc rq (st : DS V X R), (runX k rec p acc uacc rq st).st.lw = st.lw := by
  intro p
  induction p with
  | ret v => intro _ _ _ _; rfl
  | throw x => intro _ _ _ _; rfl
  | read s k' ih =>
    intro acc uacc rq st
    simp only [runX]
    rw [ih]
    unfold getIn; split
    · rfl
    · split
      · exact hrec _ _ _
      · rfl
  | readU s k' ih =>
    intro acc uacc rq st
    simp only [runX]
    rw [ih]
    unfold getIn; split
    · rfl
    · split
      · exact hrec _ _ _
      · rfl
  | signal next ih => intro acc uacc rq st; simp only [runX]; rw [ih]

omit hL in
theorem checkDepsX_lw (k : Nat) (rec : XRec V X R k) (hrec : ∀ j h st, (rec j h st).lw = st.lw) :
    ∀ (l : List (Dep (Except X V))) (st : DS V X R), (checkDepsX k rec l st).2.lw = st.lw := by
  intro l
  induction l with
  | nil => intro st; rfl
  | cons dp rest ih =>
    intro st
    unfold checkDepsX
    split
    · split
      · exact ih st
      · rfl
    · split
      · rename_i j hj
        dsimp only
        split
        · rw [ih, hrec]
        · exact hrec _ _ _
      · rfl

/-- UpdateDerived performs no write of an abort listener when the listeners write nothing. -/
theorem upd_lw (k : Nat) (st : DS V X R) : (upd g k st).lw = st.lw := by
  induction k using Nat.strongRecOn generalizing st with
  | _ k ih =>
  have hrec : ∀ j (h : j < k) (st' : DS V X R), ((fun j (_ : j < k) st' => upd g j st') j h st').lw = st'.lw :=
    fun j h st' => ih j h st'
  rw [upd_eq]
  unfold updStepX isDirtyX
  dsimp only
  split
  · split
    · unfold executeX; rw [commitX_lw, runX_lw k _ hrec, abortD_lw g hL]
    · rfl
  · split
    · unfold executeX; rw [commitX_lw, runX_lw k _ hrec, abortD_lw g hL, checkDepsX_lw k _ hrec]
    · exact checkDepsX_lw k _ hrec _ _

theorem get_lw (s : Sig) (st : DS V X R) : (get g s st).1.lw = st.lw := by
  cases s with
  | src i => rfl
  | der j => exact upd_lw g hL j st

end lw

section once
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-! ### Programs that write nothing -/

/-- A function of an effect that writes nothing (sec-reactivity-invariant-termination): no Set, no
  AssignDerived, no CreateEffect, and a teardown, if any, that writes nothing. It may read, call
  `flushSync()`, `getAbortSignal()` and `$effect.tracking()`, and throw. -/
def NoWrite : EP V X → Prop
  | .done td => ∀ ws, td = some ws → ws = []
  | .throw => True
  | .read _ k => ∀ r, NoWrite (k r)
  | .readU _ k => ∀ r, NoWrite (k r)
  | .write _ _ _ => False
  | .assign _ _ _ => False
  | .spawn _ _ => False
  | .flush next => NoWrite next
  | .signal next => NoWrite next
  | .tracking k => ∀ b, NoWrite (k b)

/-- No effect writes a source (req reactivity.inv.termination): the functions of the effects write
  nothing, and neither do the abort listeners of effects and of deriveds. -/
structure NoWrites (g : MG V X R) : Prop where
  prog : ∀ t, NoWrite (g.prog t)
  listenE : ∀ t n, g.listenE t n = []
  listenD : ∀ k n, g.x.listenD k n = []

/-- The invariant: no write of an abort listener is queued, the runs in progress wrote nothing and
  their recorded reads are up to date with their versions, and no teardown writes. -/
def NW (st : MS V X R) : Prop :=
  st.d.lw = [] ∧ (∀ f ∈ st.stk, f.ws = [] ∧ CleanDeps st.d f.acc) ∧
    (∀ e r, st.effs e = some r → ∀ ws, r.td = some ws → ws = [])

/-- The number of starts of runs of effect `x` among events `l`. -/
def starts (x : Nat) (l : List (MEv R)) : Nat :=
  l.countP (fun ev => match ev with | .start y _ => y == x | _ => false)

theorem starts_append (x : Nat) (a b : List (MEv R)) : starts x (a ++ b) = starts x a + starts x b := by
  unfold starts; rw [List.countP_append]

/-- An elementary step: it keeps the invariant, changes no up-to-date signal, schedules nothing,
  keeps the round counter and starts no run. -/
structure EOK (st st' : MS V X R) : Prop where
  nw : NW st'
  frame : Frame st.d st'.d
  sched : st'.sched = st.sched
  count : st'.count = st.count
  ev : ∃ l, st'.ev = st.ev ++ l ∧ ∀ x, starts x l = 0

theorem EOK.refl {st : MS V X R} (h : NW st) : EOK st st :=
  ⟨h, Frame.refl _, rfl, rfl, ⟨[], by simp, fun _ => rfl⟩⟩

theorem EOK.trans {a b c : MS V X R} (h1 : EOK a b) (h2 : EOK b c) : EOK a c := by
  refine ⟨h2.nw, h1.frame.trans h2.frame, h2.sched.trans h1.sched, h2.count.trans h1.count, ?_⟩
  obtain ⟨l1, e1, s1⟩ := h1.ev
  obtain ⟨l2, e2, s2⟩ := h2.ev
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x => by rw [starts_append, s1, s2]⟩

/-- A step that changes only fields that the invariant does not read. -/
theorem eok_same {st st' : MS V X R} (h : NW st) (hd : st'.d = st.d) (hstk : st'.stk = st.stk)
    (he : st'.effs = st.effs) (hs : st'.sched = st.sched) (hc : st'.count = st.count)
    (hev : ∃ l, st'.ev = st.ev ++ l ∧ ∀ x, starts x l = 0) : EOK st st' := by
  refine ⟨⟨by rw [hd]; exact h.1, fun f hf => ?_, fun e r hr => h.2.2 e r (by rw [← he]; exact hr)⟩,
    by rw [hd]; exact Frame.refl _, hs, hc, hev⟩
  rw [hstk] at hf; rw [hd]; exact h.2.1 f hf

theorem ev_nil (st : MS V X R) : ∃ l, st.ev = st.ev ++ l ∧ ∀ x, starts x l = 0 := ⟨[], by simp, fun _ => rfl⟩

theorem ev_one (st : MS V X R) (a : MEv R) (ha : ∀ y n, a ≠ .start y n) :
    ∃ l, (st.ev ++ [a]) = st.ev ++ l ∧ ∀ x, starts x l = 0 := by
  refine ⟨[a], rfl, fun x => ?_⟩
  cases a with
  | start y n => exact absurd rfl (ha y n)
  | _ => rfl

/-- An update of the record of an effect that keeps its teardown or gives it none. -/
theorem eok_oset {st : MS V X R} (h : NW st) {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (htd : r'.td = r.td ∨ r'.td = none) :
    EOK st { st with effs := oset st.effs a r' } := by
  refine ⟨⟨h.1, h.2.1, fun e q hq ws hw => ?_⟩, Frame.refl _, rfl, rfl, ev_nil st⟩
  simp only [oset] at hq
  split at hq
  · rename_i hea; subst hea; cases hq
    rcases htd with htd | htd
    · rw [htd] at hw; exact h.2.2 e r ha ws hw
    · rw [htd] at hw; cases hw
  · exact h.2.2 e q hq ws hw

theorem eok_ev {st : MS V X R} (h1 : EOK st st) (a : MEv R) (ha : ∀ y n, a ≠ .start y n) :
    EOK st { st with ev := st.ev ++ [a] } :=
  ⟨⟨h1.nw.1, h1.nw.2.1, h1.nw.2.2⟩, Frame.refl _, rfl, rfl, ev_one st a ha⟩

/-- Writes of an empty list. -/
theorem wrList_nil (st : MS V X R) : wrList g [] st = st := rfl

/-- `drainD` with no queued write. -/
theorem drainD_nil {st : MS V X R} (h : NW st) : EOK st (drainD g st) := by
  unfold drainD
  rw [h.1, wrList_nil]
  refine ⟨⟨rfl, fun f hf => ?_, h.2.2⟩, frame_lw _, rfl, rfl, ev_nil st⟩
  obtain ⟨h1, h2⟩ := h.2.1 f hf
  exact ⟨h1, h2.frame (frame_lw _)⟩

variable (hN : NoWrites g)
include hN

theorem abortE_eok {st : MS V X R} (h : NW st) (why : Why) (e : Nat) : EOK st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r hr
    split
    · dsimp only
      rw [hN.listenE, wrList_nil]
      refine ⟨⟨h.1, h.2.1, fun x q hq ws hw => ?_⟩, Frame.refl _, rfl, rfl, ev_one st _ (by intro y n; simp)⟩
      simp only [oset] at hq
      split at hq
      · rename_i hxe; subst hxe; cases hq; exact h.2.2 x r hr ws hw
      · exact h.2.2 x q hq ws hw
    · exact EOK.refl h
  · exact EOK.refl h

theorem teardownE_eok {st : MS V X R} (h : NW st) (e : Nat) : EOK st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r hr
    split
    · rename_i ws hws
      rw [h.2.2 e r hr ws hws, wrList_nil]
      refine ⟨⟨h.1, h.2.1, fun x q hq ws' hw => ?_⟩, Frame.refl _, rfl, rfl, ev_one st _ (by intro y n; simp)⟩
      simp only [oset] at hq
      split at hq
      · rename_i hxe; subst hxe; cases hq; cases hw
      · exact h.2.2 x q hq ws' hw
    · exact EOK.refl h
  · exact EOK.refl h

omit hN in
theorem clearKids_eok {st : MS V X R} (h : NW st) (e : Nat) : EOK st (clearKids e st) := by
  unfold clearKids; split
  · rename_i r hr; exact eok_oset h hr (.inl rfl)
  · exact EOK.refl h

omit hN in
theorem detach_eok {st : MS V X R} (h : NW st) (e : Nat) : EOK st (detach e st) := by
  unfold detach; split
  · rename_i r hr; exact eok_oset h hr (.inl rfl)
  · exact EOK.refl h

omit hN in
theorem markDead_eok {st : MS V X R} (h : NW st) (e : Nat) : EOK st (markDead e st) := by
  have k1 : EOK st (unlink e st) := by
    unfold unlink; split
    · split
      · split
        · rename_i rp hp; exact eok_oset h hp (.inl rfl)
        · exact EOK.refl h
      · exact EOK.refl h
    · exact EOK.refl h
  refine k1.trans ?_
  show EOK (unlink e st) (kill e (unlink e st))
  unfold kill; split
  · rename_i r hr
    have k2 := eok_oset k1.nw (r' := { r with dead := true }) hr (.inl rfl)
    exact ⟨k2.nw, k2.frame, rfl, rfl, ev_one _ _ (by intro y n; simp)⟩
  · exact EOK.refl k1.nw

variable (hg : g.x.Acyclic)
include hg

/-- A Get made by a run: it brings the signal up to date, changes no up-to-date signal, and records
  the read with the version it saw, which is up to date. -/
theorem readE_eok {st : MS V X R} (hs : Good g st) (h : NW st) (tracked : Bool) (s : Sig) :
    EOK st (readE g tracked s st).1 := by
  unfold readE
  dsimp only
  have hF := get_frame g hg hs.1 s
  have hlw : (get g.x s st.d).1.lw = [] := by rw [get_lw g.x hN.listenD, h.1]
  have hfr : fresh (get g.x s st.d).1 s := by
    cases s with
    | src i => simp [fresh]
    | der j => exact (upd_ok g.x hg j st.d (dreach_inv g.x hg hs.1).1).fresh
  have h1 : NW ({ st with d := (get g.x s st.d).1 } : MS V X R) :=
    ⟨hlw, fun f hf => ⟨(h.2.1 f hf).1, (h.2.1 f hf).2.frame hF⟩, h.2.2⟩
  have k1 : EOK st ({ st with d := (get g.x s st.d).1 } : MS V X R) := ⟨h1, hF, rfl, rfl, ev_nil st⟩
  have k2 : EOK st (if tracked = true then recordTop ({ st with d := (get g.x s st.d).1 } : MS V X R) s
      ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 else { st with d := (get g.x s st.d).1 }) := by
    split
    · refine k1.trans ?_
      unfold recordTop
      split
      · exact EOK.refl h1
      · rename_i f fs hstk
        refine ⟨⟨hlw, fun f' hf' => ?_, h.2.2⟩, Frame.refl _, rfl, rfl, ev_nil _⟩
        rcases List.mem_cons.mp hf' with hf' | hf'
        · subst hf'
          have hf0 := h1.2.1 f (by rw [hstk]; simp)
          refine ⟨hf0.1, fun dp hdp => ?_⟩
          rcases mem_recordX hdp with hdp | hdp
          · exact hf0.2 dp hdp
          · subst hdp; exact ⟨rfl, hfr⟩
        · exact h1.2.1 f' (by rw [hstk]; exact List.mem_cons_of_mem _ hf')
    · exact k1
  exact k2.trans (drainD_nil g k2.nw)

/-- IsDirty of an effect: it changes no up-to-date signal. -/
theorem isDirtyE_eok {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) : EOK st (isDirtyE g e st).2 := by
  unfold isDirtyE
  split
  · split
    · exact EOK.refl h
    · rename_i r hr hc
      obtain ⟨_, hF, _⟩ := checkDepsE_ok g hg r.deps st.d hs.1
      have hlw : (checkDepsE g r.deps st.d).2.lw = [] := by
        have : ∀ (l : List (Dep (Except X V))) (d : DS V X R), (checkDepsE g l d).2.lw = d.lw := by
          intro l; induction l with
          | nil => intro d; rfl
          | cons dp rest ih =>
            intro d; unfold checkDepsE; split
            · split
              · exact ih d
              · rfl
            · dsimp only; split
              · rw [ih, upd_lw g.x hN.listenD]
              · exact upd_lw g.x hN.listenD _ _
        rw [this, h.1]
      have h1 : NW ({ st with d := (checkDepsE g r.deps st.d).2 } : MS V X R) :=
        ⟨hlw, fun f hf => ⟨(h.2.1 f hf).1, (h.2.1 f hf).2.frame hF⟩, h.2.2⟩
      have k1 : EOK st ({ st with d := (checkDepsE g r.deps st.d).2 } : MS V X R) := ⟨h1, hF, rfl, rfl, ev_nil st⟩
      exact k1.trans (drainD_nil g h1)
  · exact EOK.refl h

omit hN hg in
theorem setRq_eok {st : MS V X R} (h : NW st) : EOK st (setRq st) := by
  unfold setRq; split
  · exact EOK.refl h
  · rename_i f fs hstk
    refine ⟨⟨h.1, fun f' hf' => ?_, h.2.2⟩, Frame.refl _, rfl, rfl, ev_nil st⟩
    rcases List.mem_cons.mp hf' with hf' | hf'
    · subst hf'; exact h.2.1 f (by rw [hstk]; simp)
    · exact h.2.1 f' (by rw [hstk]; exact List.mem_cons_of_mem _ hf')

/-- Steps 5 and 6 of RunEffect: the new run has written nothing and recorded nothing; one run of `e`
  starts. -/
theorem startRun_nw {st : MS V X R} (h : NW st) (e : Nat) :
    NW (startRun g e st) ∧ Frame st.d (startRun g e st).d ∧ (startRun g e st).sched = st.sched ∧
      (startRun g e st).count = st.count ∧
      ∃ l, (startRun g e st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ (if x = e then 1 else 0) := by
  have k1 := abortE_eok g hN h .rerun e
  unfold startRun
  dsimp only
  split
  · rename_i r hr
    obtain ⟨l1, e1, s1⟩ := k1.ev
    have hnw := k1.nw
    refine ⟨⟨hnw.1, fun f hf => ?_, fun x q hq ws hw => ?_⟩, k1.frame, k1.sched, k1.count,
      ⟨l1 ++ [MEv.start e r.runs], by rw [e1, List.append_assoc], fun x => ?_⟩⟩
    · rcases List.mem_cons.mp hf with hf | hf
      · subst hf; exact ⟨rfl, fun dp hdp => by cases hdp⟩
      · exact hnw.2.1 f hf
    · simp only [oset] at hq
      split at hq
      · rename_i hxe; subst hxe; cases hq; exact hnw.2.2 x r hr ws hw
      · exact hnw.2.2 x q hq ws hw
    · rw [starts_append, s1]
      unfold starts
      by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Ne.symm hx]
  · obtain ⟨l1, e1, s1⟩ := k1.ev
    exact ⟨k1.nw, k1.frame, k1.sched, k1.count, l1, e1, fun x => by rw [s1]; exact Nat.zero_le _⟩

omit hN hg in
theorem passW_ws (f : Fr V X) (st : MS V X R) (hf : f.ws = []) :
    ∀ fs, passW g f st fs = fs
  | [] => rfl
  | f' :: fs => by simp only [passW]; split <;> simp [hf]

omit hN hg in
theorem commit_tail {st S : MS V X R} {e : Nat} (h : NW st) (hev : ∃ l, S.ev = st.ev ++ l ∧ ∀ x, starts x l = 0)
    (hd : S.d = st.d) (hs : S.sched = st.sched) (hc : S.count = st.count) (hstk : ∀ f ∈ S.stk, f ∈ st.stk)
    (htdr : ∀ x q, S.effs x = some q → ∀ ws, q.td = some ws → ws = []) (hcl : S.dirtyB e = false) :
    EOK st (if S.dirtyB e = true then schedule S e else S) := by
  rw [hcl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨by rw [hd]; exact h.1, fun f hf => by rw [hd]; exact h.2.1 f (hstk f hf), htdr⟩,
    by rw [hd]; exact Frame.refl _, hs, hc, hev⟩

/-- The end of a run that returns, when the run wrote nothing: its recorded reads are up to date,
  so the effect is clean and is not scheduled again (steps 7.c and 7.d of sec-updatereaction). -/
theorem commitRun_eok {st : MS V X R} (h : NW st) (td : Option (List (Nat × V)))
    (htd : ∀ ws, td = some ws → ws = []) : EOK st (commitRun g td st) := by
  unfold commitRun
  split
  · exact EOK.refl h
  · rename_i f fs hstk
    obtain ⟨hws, hcl⟩ := h.2.1 f (by rw [hstk]; simp)
    rw [passW_ws g f st hws]
    have h0 : NW ({ st with stk := fs, held := st.held.filter (fun x => x ≠ f.e) } : MS V X R) :=
      ⟨h.1, fun f' hf' => h.2.1 f' (by rw [hstk]; exact List.mem_cons_of_mem _ hf'), h.2.2⟩
    dsimp only
    split
    · exact ⟨h0, Frame.refl _, rfl, rfl, ev_nil st⟩
    · rename_i r hr
      split
      · split
        · rename_i _ ws
          rw [htd ws rfl, wrList_nil]
          exact ⟨⟨h.1, h0.2.1, h.2.2⟩, Frame.refl _, rfl, rfl,
            ⟨[MEv.stop f.e true f.rq, MEv.teardown f.e], by simp, fun x => rfl⟩⟩
        · exact ⟨⟨h.1, h0.2.1, h.2.2⟩, Frame.refl _, rfl, rfl, ev_one st _ (by intro y n; simp)⟩
      · rename_i hd
        have hforced : (f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i)))) = false := by
          rw [hws]; rfl
        rw [hforced]
        refine commit_tail h ?_ rfl rfl rfl (fun f' hf' => ?_) (fun x q hq ws hw => ?_) ?_
        · exact ev_one st _ (by intro y n; simp)
        · rw [hstk]; exact List.mem_cons_of_mem _ hf'
        · simp only [oset] at hq
          split at hq
          · cases hq; exact htd ws hw
          · exact h.2.2 x q hq ws hw
        · rw [dirtyB_false_iff (r := { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := false })
            (by simp [oset])]
          exact ⟨rfl, rfl, hcl⟩

omit hN hg in
/-- The end of a run that throws. -/
theorem abruptRun_eok {st : MS V X R} (h : NW st) : EOK st (abruptRun st) := by
  unfold abruptRun
  split
  · exact ⟨h, Frame.refl _, rfl, rfl, ev_nil st⟩
  · rename_i f fs hstk
    have h0 : NW ({ st with stk := fs, exc := true, ev := st.ev ++ [MEv.stop f.e false f.rq] } : MS V X R) :=
      ⟨h.1, fun f' hf' => h.2.1 f' (by rw [hstk]; exact List.mem_cons_of_mem _ hf'), h.2.2⟩
    dsimp only
    split
    · exact ⟨h0, Frame.refl _, rfl, rfl, ev_one st _ (by intro y n; simp)⟩
    · rename_i r hr
      split
      · exact ⟨h0, Frame.refl _, rfl, rfl, ev_one st _ (by intro y n; simp)⟩
      · refine ⟨⟨h.1, h0.2.1, fun x q hq ws hw => ?_⟩, Frame.refl _, rfl, rfl, ev_one st _ (by intro y n; simp)⟩
        simp only [oset] at hq
        split at hq
        · rename_i hxe; subst hxe; cases hq; exact h.2.2 _ r hr ws hw
        · exact h.2.2 x q hq ws hw

/-! ### Every task -/

/-- What a task does when no effect writes: it keeps the invariant, changes no up-to-date signal,
  leaves the scheduled effects as they were or empties them (a flush), and, if nothing was scheduled,
  keeps the round counter and starts, for each effect `x`, at most `b x` runs. -/
structure RB (b : Nat → Nat) (st st' : MS V X R) : Prop where
  nw : NW st'
  frame : Frame st.d st'.d
  sched : st'.sched = st.sched ∨ st'.sched = []
  quiet : st.sched = [] → st'.count = st.count ∧ ∃ l, st'.ev = st.ev ++ l ∧ ∀ x, starts x l ≤ b x

omit hN hg in
theorem EOK.rb {st st' : MS V X R} (k : EOK st st') (b : Nat → Nat) : RB b st st' := by
  refine ⟨k.nw, k.frame, .inl k.sched, fun _ => ⟨k.count, ?_⟩⟩
  obtain ⟨l, e, s0⟩ := k.ev
  exact ⟨l, e, fun x => by rw [s0]; exact Nat.zero_le _⟩

omit hN hg in
theorem RB.trans {b1 b2 : Nat → Nat} {a b c : MS V X R} (h1 : RB b1 a b) (h2 : RB b2 b c) :
    RB (fun x => b1 x + b2 x) a c := by
  refine ⟨h2.nw, h1.frame.trans h2.frame, ?_, fun ha => ?_⟩
  · rcases h2.sched with h | h
    · rw [h]; exact h1.sched
    · exact .inr h
  · obtain ⟨c1, l1, e1, s1⟩ := h1.quiet ha
    have hb : b.sched = [] := by rcases h1.sched with h | h <;> rw [h]; exact ha
    obtain ⟨c2, l2, e2, s2⟩ := h2.quiet hb
    exact ⟨c2.trans c1, l1 ++ l2, by rw [e2, e1, List.append_assoc],
      fun x => by rw [starts_append]; exact Nat.add_le_add (s1 x) (s2 x)⟩

omit hN hg in
theorem RB.mono {b b' : Nat → Nat} {a c : MS V X R} (h : RB b a c) (hle : ∀ x, b x ≤ b' x) : RB b' a c := by
  refine ⟨h.nw, h.frame, h.sched, fun ha => ?_⟩
  obtain ⟨c1, l, e, s0⟩ := h.quiet ha
  exact ⟨c1, l, e, fun x => Nat.le_trans (s0 x) (hle x)⟩

/-- The tasks that a function that writes nothing can start: every task but CreateEffect, and only
  functions that write nothing. -/
def TaskNW : Task V X → Prop
  | .exec p => NoWrite p
  | .spawn _ => False
  | _ => True

/-- The runs that a task may start: one of `e` for RunEffect(e), one of each effect of the round for
  the rest of a round, none otherwise. -/
def bound : Task V X → MS V X R → Nat → Nat
  | .runE e, _, x => if x = e then 1 else 0
  | .round, st, x => (st.frames.headD []).count x
  | _, _, _ => 0

omit hN hg in
theorem round_exc_rb (n : Nat) {st : MS V X R} (h : NW st) (hx : st.exc = true) :
    RB (fun _ => 0) st (go g n .round st) := by
  cases n with
  | zero => rw [go]; exact EOK.rb (by exact eok_same h rfl rfl rfl rfl rfl (ev_nil st)) _
  | succ n => rw [go]; simp only [hx, ↓reduceIte]; exact (EOK.refl h).rb _

/-- **A task keeps the invariant when no effect writes.** -/
theorem go_nw (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → NW st → TaskNW t →
    RB (bound t st) st (go g n t st) := by
  induction n with
  | zero => intro t st _ h _; rw [go]; exact EOK.rb (by exact eok_same h rfl rfl rfl rfl rfl (ev_nil st)) _
  | succ n ih =>
    intro t st hs h ht
    cases t with
    | runE e =>
      rw [go]
      split
      · exact (EOK.refl h).rb _
      · rename_i r hr
        split
        · exact (EOK.refl h).rb _
        · have k0 := clearKids_keep g hs e
          have e0 := clearKids_eok h e
          have r1 := ih (.destroyKids r.kids) _ k0.good e0.nw trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have e2 := teardownE_eok g hN r1.nw e
          have k2 := teardownE_keep g p1.good e
          have a2 := ((e0.rb (fun _ => 0)).trans r1).trans (e2.rb (fun _ => 0))
          dsimp only
          split
          · exact a2.mono (fun x => by simp [bound])
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            obtain ⟨s1, s2, s3, s4, s5⟩ := startRun_nw g hN hg e2.nw e
            have a3 : RB (fun x => if x = e then 1 else 0) _ (startRun g e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st)))) :=
              ⟨s1, s2, .inl s3, fun _ => ⟨s4, s5⟩⟩
            have r4 := ih (.exec (g.prog r.t)) _ p3.good s1 (hN.prog r.t)
            exact ((a2.trans a3).trans r4).mono (fun x => by simp [bound])
    | exec p =>
      cases p with
      | done td => rw [go]; exact (commitRun_eok g hN hg h td ht).rb _
      | throw => rw [go]; exact (abruptRun_eok h).rb _
      | read s k =>
        rw [go]
        have e1 := readE_eok g hN hg hs h (tracksTop g st) s
        exact ((e1.rb (fun _ => 0)).trans (ih (.exec (k _)) _ (readE_keep g hg hs _ s).good e1.nw (ht _))).mono
          (fun x => by simp [bound])
      | readU s k =>
        rw [go]
        have e1 := readE_eok g hN hg hs h false s
        exact ((e1.rb (fun _ => 0)).trans (ih (.exec (k _)) _ (readE_keep g hg hs _ s).good e1.nw (ht _))).mono
          (fun x => by simp [bound])
      | write i v next => exact absurd ht id
      | assign d v next => exact absurd ht id
      | spawn t next => exact absurd ht id
      | flush next =>
        rw [go]
        have r1 := ih .flush st hs h trivial
        have p1 := (go_post g hg n .flush hs).1
        split
        · exact (r1.trans ((abruptRun_eok r1.nw).rb (fun _ => 0))).mono (fun x => by simp [bound])
        · exact (r1.trans (ih (.exec next) _ p1.good r1.nw ht)).mono (fun x => by simp [bound])
      | signal next =>
        rw [go]
        have e1 := setRq_eok h
        exact ((e1.rb (fun _ => 0)).trans (ih (.exec next) _ (setRq_keep g hs).good e1.nw ht)).mono (fun x => by simp [bound])
      | tracking k => rw [go]; exact (ih (.exec (k _)) _ hs h (ht _)).mono (fun x => by simp [bound])
    | spawn t => exact absurd ht id
    | destroyE e =>
      rw [go]
      split
      · exact (EOK.refl h).rb _
      · rename_i r hr
        split
        · exact (EOK.refl h).rb _
        · have k0 := clearKids_keep g hs e
          have e0 := clearKids_eok h e
          have r1 := ih (.destroyKids r.kids) _ k0.good e0.nw trivial
          have e2 := teardownE_eok g hN r1.nw e
          have e3 := markDead_eok e2.nw e
          exact ((((e0.rb (fun _ => 0)).trans r1).trans (e2.rb (fun _ => 0))).trans (e3.rb (fun _ => 0))).mono
            (fun x => by simp [bound])
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact (EOK.refl h).rb _
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        have e1 := abortE_eok g hN h .destroy c
        split
        · rename_i rc hc
          split
          · have e2 := detach_eok e1.nw c
            have k2 := detach_keep g k1.good c
            exact ((((e1.rb (fun _ => 0)).trans (e2.rb (fun _ => 0)))).trans (ih (.destroyKids cs) _ k2.good e2.nw trivial)).mono
              (fun x => by simp [bound])
          · have r2 := ih (.destroyE c) _ k1.good e1.nw trivial
            have p2 := (go_post g hg n (.destroyE c) k1.good).1
            exact (((e1.rb (fun _ => 0)).trans r2).trans (ih (.destroyKids cs) _ p2.good r2.nw trivial)).mono
              (fun x => by simp [bound])
        · exact ((e1.rb (fun _ => 0)).trans (ih (.destroyKids cs) _ k1.good e1.nw trivial)).mono (fun x => by simp [bound])
    | flush =>
      rw [go]
      split
      · exact (EOK.refl h).rb _
      · split
        · exact (EOK.refl h).rb _
        · split
          · exact EOK.rb (by exact eok_same h rfl rfl rfl rfl rfl (ev_nil st)) _
          · split
            · exact EOK.rb (by exact eok_same h rfl rfl rfl rfl rfl (ev_nil st)) _
            · rename_i hsv hx hsc hlim
              have hle : st.count ≤ g.limit := by omega
              have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
              have h0 : NW ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
                ⟨h.1, h.2.1, h.2.2⟩
              have r1 := ih .round _ q0.1.good h0 trivial
              have p1 := (go_post g hg n .round q0.1.good).1
              have r2 := ih .flush _ p1.good r1.nw trivial
              have hs1 : (go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }).sched = [] := by
                rcases r1.sched with h' | h' <;> rw [h']
              refine ⟨r2.nw, Frame.trans (b := (go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }).d) r1.frame r2.frame, .inr ?_, fun h' => absurd h' hsc⟩
              rcases r2.sched with h' | h' <;> rw [h'] <;> first | exact hs1 | rfl
    | round =>
      rw [go]
      split
      · exact (EOK.refl h).rb _
      · split
        · exact (EOK.refl h).rb _
        · exact EOK.rb (by exact eok_same h rfl rfl rfl rfl rfl (ev_nil st)) _
        · rename_i e es fs hf
          have hs1 := good_frames g hs (es :: fs)
          have h1 : NW ({ st with frames := es :: fs } : MS V X R) := ⟨h.1, h.2.1, h.2.2⟩
          have e1 : EOK st ({ st with frames := es :: fs } : MS V X R) := eok_same h rfl rfl rfl rfl rfl (ev_nil st)
          have hb : ∀ x, bound .round st x = (if x = e then 1 else 0) + es.count x := by
            intro x; simp only [bound, hf, List.headD_cons, List.count_cons]; split <;> simp_all <;> omega
          dsimp only
          split
          · have kd := (isDirtyE_ok g hg hs1 e).1
            have ed := isDirtyE_eok g hN hg hs1 h1 e
            split
            · have r2 := ih (.runE e) _ kd.good ed.nw trivial
              have p2 := go_post g hg n (.runE e) kd.good
              cases hx : (go g n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2).exc with
              | true =>
                have r3 := round_exc_rb g n r2.nw hx
                exact ((((e1.rb (fun _ => 0)).trans (ed.rb (fun _ => 0))).trans r2).trans r3).mono
                  (fun x => by rw [hb]; simp [bound] <;> (try split) <;> omega)
              | false =>
                have hf2 : (go g n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2).frames = es :: fs := by
                  rw [(p2.2 hx).1, kd.frames]
                have r3 := ih .round _ p2.1.good r2.nw trivial
                exact ((((e1.rb (fun _ => 0)).trans (ed.rb (fun _ => 0))).trans r2).trans r3).mono
                  (fun x => by rw [hb]; simp [bound, hf2] <;> (try split) <;> omega)
            · have r3 := ih .round _ kd.good ed.nw trivial
              exact (((e1.rb (fun _ => 0)).trans (ed.rb (fun _ => 0))).trans r3).mono
                (fun x => by rw [hb]; simp [bound, kd.frames])
          · have r3 := ih .round _ hs1 h1 trivial
            exact ((e1.rb (fun _ => 0)).trans r3).mono (fun x => by rw [hb]; simp [bound])

/-! ### Reachable states -/

/-- The invariant of the states between operations when no effect writes: no write of an abort
  listener is queued, no teardown writes, and no effect is scheduled twice (step 2 of
  sec-scheduleeffect). -/
def RI (st : MS V X R) : Prop :=
  st.d.lw = [] ∧ (∀ e r, st.effs e = some r → ∀ ws, r.td = some ws → ws = []) ∧ st.sched.Nodup

omit hN hg in
theorem RI.nw {st : MS V X R} (h : RI st) (hstk : st.stk = []) : NW st :=
  ⟨h.1, fun f hf => (by rw [hstk] at hf; cases hf), h.2.1⟩

omit hN hg in
theorem ri_cong {st st' : MS V X R} (h : RI st) (hd : st'.d.lw = st.d.lw) (he : st'.effs = st.effs)
    (hs : st'.sched = st.sched) : RI st' :=
  ⟨by rw [hd]; exact h.1, fun e r hr => h.2.1 e r (by rw [← he]; exact hr), by rw [hs]; exact h.2.2⟩

omit hN hg in
theorem ri_of_nw {st st' : MS V X R} (h : RI st) (hn : NW st') (hs : st'.sched = st.sched ∨ st'.sched = []) :
    RI st' := ⟨hn.1, hn.2.2, by
    rcases hs with hs | hs <;> rw [hs]
    · exact h.2.2
    · exact List.nodup_nil⟩

omit hN hg in
theorem ri_schedule {st : MS V X R} (h : RI st) (e : Nat) : RI (schedule st e) := by
  unfold schedule
  split
  · exact h
  · rename_i he
    exact ⟨h.1, h.2.1, List.nodup_append.mpr ⟨h.2.2, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      fun a ha b hb => by simp at hb; subst hb; intro hab; subst hab; exact he ha⟩⟩

omit hN hg in
theorem ri_foldl : ∀ (l : List Nat) {st : MS V X R}, RI st → RI (l.foldl schedule st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons e l ih => intro st h; exact ih (ri_schedule h e)

omit hN hg in
theorem ri_markAll {st : MS V X R} (h : RI st) (x : Sig) : RI (markAll st x) := ri_foldl _ h

omit hN hg in
theorem ri_markRun {st : MS V X R} (h : RI st) (x : Sig) : RI (markRun st x) := ri_foldl _ h

omit hN hg in
theorem ri_ensureBatch {st : MS V X R} (h : RI st) : RI (ensureBatch st) := by
  obtain ⟨b, hb, _⟩ := ensureBatch_eq st; rw [hb]; exact h

omit hN hg in
theorem ri_oset {st : MS V X R} (h : RI st) {a : Nat} {r' : ER V X}
    (htd : r'.td = none ∨ ∃ r, st.effs a = some r ∧ r'.td = r.td) :
    RI { st with effs := oset st.effs a r' } := by
  refine ⟨h.1, fun e q hq ws hw => ?_, h.2.2⟩
  simp only [oset] at hq
  split at hq
  · rename_i hea; subst hea; cases hq
    rcases htd with htd | ⟨r, ha, htd⟩
    · rw [htd] at hw; cases hw
    · rw [htd] at hw; exact h.2.1 e r ha ws hw
  · exact h.2.1 e q hq ws hw

omit hN hg in
theorem ri_create {st : MS V X R} (h : RI st) (t : Nat) : RI (create t st) :=
  ri_cong (ri_oset (r' := ⟨t, topEff st, [], [], false, false, false, none, 0, false⟩) (a := st.next) h (.inl rfl))
    rfl rfl rfl

omit hN hg in
theorem ri_attach {st : MS V X R} (h : RI st) (p : Option Nat) (c : Nat) : RI (attach p c st) := by
  unfold attach
  split
  · split
    · rename_i rp hp; exact ri_oset h (.inr ⟨rp, hp, rfl⟩)
    · exact h
  · exact h

omit hN hg in
theorem ri_settle {st : MS V X R} (h : RI st) : RI (settle st) := by
  unfold settle
  split
  · exact ⟨h.1, h.2.1, List.nodup_nil⟩
  · exact h

omit hg in
theorem ri_wr {st : MS V X R} (h : RI st) (i : Nat) (v : V) : RI (wr g false st i v) := by
  unfold wr
  split
  · exact h
  · split
    · refine ri_cong h ?_ rfl rfl
      show (setS g.x i v st.d).lw = st.d.lw
      unfold setS; split <;> rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ri_markAll ?_ _
      have h1 := ri_ensureBatch h
      refine ri_cong h1 ?_ rfl rfl
      show (setS g.x i v (ensureBatch st).d).lw = (ensureBatch st).d.lw
      unfold setS; split <;> rfl

omit hg in
theorem ri_drainD {st : MS V X R} (h : RI st) : RI (drainD g st) := by
  unfold drainD; rw [h.1, wrList_nil]; exact ri_cong h h.1.symm rfl rfl

omit hg in
theorem ri_asgE {st : MS V X R} (h : RI st) (d : Nat) (w : V) : RI (asgE g d w st) := by
  unfold asgE
  have hl : (assignStep g.x (upd g.x d st.d) d w).lw = st.d.lw := by
    rw [← upd_lw g.x hN.listenD d st.d]
    unfold assignStep; split <;> (try split) <;> rfl
  have h1 : RI ({ st with d := assignStep g.x (upd g.x d st.d) d w } : MS V X R) := ri_cong h hl rfl rfl
  dsimp only
  refine ri_drainD g hN ?_
  split
  · exact h1
  · exact ri_markRun (ri_ensureBatch h1) _

/-- **The invariant holds in every reachable state** when no effect writes. -/
theorem mreach_ri {st : MS V X R} (h : MReach g st) : RI st := by
  induction h with
  | init vals => exact ⟨rfl, ⟨fun _ _ h => by simp [MS.init] at h, List.nodup_nil⟩⟩
  | step op hr ih =>
    rename_i st
    have ti := mreach_inv g hg hr
    have hnw : NW st := ih.nw ti.2.1
    cases op with
    | set i v => exact ri_wr g hN ih i v
    | assign d v => exact ri_asgE g hN ih d v
    | get s =>
      have e1 := readE_eok g hN hg ti.1 hnw false s
      exact ri_of_nw ih e1.nw (.inl e1.sched)
    | disconnect k =>
      show RI (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · refine ri_drainD g hN (ri_cong ih ?_ rfl rfl)
        show (disconnectD g.x k st.d).lw = st.d.lw
        unfold disconnectD; dsimp only; split
        · exact abortD_lw g.x hN.listenD k .disconnect _
        · rfl
      · exact ih
    | flush fuel =>
      have r := go_nw g hN hg fuel .flush st ti.1 hnw trivial
      exact ri_settle (ri_of_nw ih r.nw r.sched)
    | destroy e fuel =>
      have r := go_nw g hN hg fuel (.destroyE e) st ti.1 hnw trivial
      exact ri_settle (ri_of_nw ih r.nw r.sched)
    | mount t fuel =>
      show RI (settle (go g fuel (.spawn t) st))
      refine ri_settle ?_
      cases fuel with
      | zero => rw [go]; exact ri_cong ih rfl rfl rfl
      | succ n =>
        rw [go]
        split
        · exact ih
        · rename_i hsv
          have hsv' : g.server = false := by simpa using hsv
          dsimp only
          split
          · exact ri_attach (ri_schedule (ri_ensureBatch (ri_create ih t)) _) _ _
          · obtain ⟨p1, gi1, hl1, _⟩ := create_ok g ti.1 hsv' ti.2.2.2.2.1 t
            have hs1 : (create t st).stk = [] := ti.2.1
            have n1 : NW (create t st) := (ri_create ih t).nw hs1
            obtain ⟨p2, _, _⟩ := startRun_ok g hg p1.good hl1 gi1
            have n2 := (startRun_nw g hN hg n1 st.next).1
            have r3 := go_nw g hN hg n (.exec (g.prog t)) _ p2.good n2 (hN.prog t)
            have p3 := (go_post g hg n (.exec (g.prog t)) p2.good).1
            have i3 : RI (go g n (.exec (g.prog t)) (startRun g st.next (create t st))) :=
              ri_of_nw (ri_create ih t) r3.nw (by
                rcases r3.sched with h' | h' <;> rw [h']
                · exact .inl (startRun_nw g hN hg n1 st.next).2.2.1
                · exact .inr rfl)
            split
            · have r4 := go_nw g hN hg n (.destroyE st.next) _ p3.good r3.nw trivial
              exact ri_of_nw i3 r4.nw r4.sched
            · exact ri_attach i3 _ _

/-- **A flush runs each effect at most once when no effect writes** (req reactivity.inv.termination,
  req reactivity.inv.batching). In every reachable state, if no effect function, teardown or abort
  listener writes a signal, then `flushSync()` (with any fuel) takes at most one round, and in it
  every effect starts at most one run: the effects scheduled by the writes since the last flush,
  each once, and nothing else, even when an effect calls `flushSync()` itself. -/
theorem flush_once {st : MS V X R} (h : MReach g st) (fuel : Nat) :
    (go g fuel .flush st).count ≤ st.count + 1 ∧
      ∃ l, (go g fuel .flush st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  have ti := mreach_inv g hg h
  have ri := mreach_ri g hN hg h
  have hnw : NW st := ri.nw ti.2.1
  cases fuel with
  | zero => rw [go]; exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
  | succ n =>
    rw [go]
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    rename_i hlim
    have hpull : pullE g st = [] := by unfold pullE; rw [ti.2.2.1]; rfl
    have hle : st.count ≤ g.limit := by omega
    have q0 := flushStep_ok g ti.1 hle (gi_all g ti.1 (E := List.range st.next) (fun e he => List.mem_range.mpr he))
    have h0 : NW ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
      ⟨hnw.1, hnw.2.1, hnw.2.2⟩
    have r1 := go_nw g hN hg n .round _ q0.1.good h0 trivial
    have p1 := (go_post g hg n .round q0.1.good).1
    have hs1 : (go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }).sched = [] := by
      rcases r1.sched with h' | h' <;> rw [h']
    have r2 := go_nw g hN hg n .flush _ p1.good r1.nw trivial
    obtain ⟨c1, l1, e1, s1⟩ := r1.quiet rfl
    obtain ⟨c2, l2, e2, s2⟩ := r2.quiet hs1
    refine ⟨Nat.le_of_eq (c2.trans c1), l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x => ?_⟩
    have b1 := s1 x
    have b2 := s2 x
    simp only [bound, List.headD_cons, hpull, List.append_nil] at b1 b2
    rw [starts_append]
    have := List.nodup_iff_count.mp ri.2.2 x
    omega

/-- **`flushSync()` runs each effect at most once when no effect writes** (req
  reactivity.inv.termination): the operation `flushSync()` from outside any reaction, in any
  reachable state, starts at most one run of each effect, and the next state is reachable. -/
theorem flushSync_once {st : MS V X R} (h : MReach g st) (fuel : Nat) :
    ∃ l, ((TopOp.flush fuel).run g st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  obtain ⟨_, l, e, s⟩ := flush_once g hN hg h fuel
  refine ⟨l, ?_, s⟩
  show (settle (go g fuel .flush st)).ev = _
  unfold settle; split <;> exact e

end once

end SvelteReactivity.XM
