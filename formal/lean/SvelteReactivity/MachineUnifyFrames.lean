/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): the run records of nested runs,
  and `$effect.tracking()` in the function of an effect.

  Step 3 of UpdateReaction (sec-updatereaction) makes the running effect ActiveReaction (or null for
  a root effect), and step 7 restores the previous one, so the reads of a function are recorded in
  the run record of its own effect, never in that of the effect that created it or of the run that
  called `flushSync()`. Two theorems state this for the machine:

  * `go_iso`: every task other than the rest of a function (CreateEffect, a flush, RunEffect,
    DestroyEffect) leaves the run records in progress, with the reads they recorded, as it found
    them, unless an exception propagates; the rest of a function removes only its own record. So the
    reads made by the function of an effect created by a run (a child effect, or a root effect
    created by `$effect.root`) are not added to the reads of the run that created it
    (`spawn_keeps_reads`, req untrack.inv.untracked).
  * `tracking_const`: `$effect.tracking()` (sec-effect-tracking-runtime-client) answers, at every call made by the
    function of an effect, false if the effect is a root effect and true otherwise
    (req effect.tracking). It is stated as an equality of machines: replacing, in the function of
    every template, each call of `$effect.tracking()` by the constant answer for the kind of the
    template (`trackConst`) changes the result of no task and of no operation. The proof is the
    discipline of run records: while the function of an effect runs, the innermost run record is
    the record of that effect, across the effects it creates and the flushes it calls.

  Clause references: sec-updatereaction, sec-effect-tracking-runtime-client, sec-get, sec-adddependency,
  sec-createeffect, sec-runeffect, sec-flush, sec-reactivity-untracked.
-/
import SvelteReactivity.MachineUnifyOnce

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section frames
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The run records in progress (sec-updatereaction), innermost first, each as its effect and the
  reads it recorded ([[Reads]], sec-adddependency). -/
abbrev frs (st : MS V X R) : List (Nat × List (Dep (Except X V))) := st.stk.map (fun f => (f.e, f.acc))

/-- The discipline of run records (sec-updatereaction, steps 3 and 7): the rest of the function of
  a run removes the record of that run; every other task leaves the records in progress, with their
  reads, as it found them. -/
def IsoShape : Task V X → MS V X R → MS V X R → Prop
  | .exec _, st, st' => frs st' = (frs st).tail
  | _, st, st' => frs st' = frs st

/-! ### Elementary operations -/

theorem RK.frs {st st' : MS V X R} (k : RK st st') : frs st' = frs st := k.stk

theorem startRun_frs {st : MS V X R} {e : Nat} (h : (st.effs e).isSome = true) :
    frs (startRun g e st) = (e, []) :: frs st := by
  have k1 := abortE_rk g .rerun e st
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨r1, hr1⟩ := k1.per e r0 hr0
  unfold startRun
  simp only [hr1, frs, List.map_cons]
  rw [k1.stk]

theorem commitRun_frs (td : Option (List (Nat × V))) (st : MS V X R) :
    frs (commitRun g td st) = (frs st).tail := by
  cases hstk : st.stk with
  | nil => unfold commitRun; simp only [hstk]; simp [frs, hstk]
  | cons f fs =>
    have hp := passW_acc g f st fs
    have h0 : frs ({ st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e) } : MS V X R) =
        (frs st).tail := by
      simp only [frs, hstk, List.map_cons, List.tail_cons]; exact hp
    unfold commitRun
    simp only [hstk]
    cases hr : st.effs f.e with
    | none => exact h0
    | some r =>
      by_cases hd : r.dead = true
      · simp only [hd, ↓reduceIte]
        split
        · exact (wrList_rk g _ _).frs.trans h0
        · exact h0
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        split
        · exact (schedule_rk _ _).frs.trans h0
        · exact h0

theorem readE_frs (b : Bool) (s : Sig) (st : MS V X R) :
    (frs (readE g b s st).1).tail = (frs st).tail := by
  unfold readE
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(drainD_rk g _).frs]
  | true =>
    simp only [↓reduceIte]
    rw [(drainD_rk g _).frs]
    unfold recordTop
    split <;> simp_all [frs]

theorem create_frs (t : Nat) (st : MS V X R) : frs (create t st) = frs st := rfl

variable (hg : g.x.Acyclic)
include hg

/-- **Run records are restored** (sec-updatereaction, steps 3 and 7). For every amount of fuel, every
  task and every well-formed state, unless an exception propagates, the rest of a function removes
  only the record of its own run, and every other task leaves the records in progress and the reads
  they recorded as they were. -/
theorem go_iso (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → (go g n t st).exc = false →
    IsoShape t st (go g n t st) := by
  induction n with
  | zero => intro t st _ hx; rw [go] at hx; cases hx
  | succ n ih =>
    intro t st hs hx
    cases t with
    | runE e =>
      rw [go] at hx ⊢
      cases hr : st.effs e with
      | none => rfl
      | some r =>
        simp only [hr] at hx ⊢
        by_cases hd : r.dead = true
        · simp only [hd, ↓reduceIte]; rfl
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          have k0 := clearKids_keep g hs e
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have k2 := teardownE_keep g p1.good e
          have hx2 : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc = false := by
            cases h2 : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc
            · rfl
            · simp [h2] at hx
          have hx1 : (go g n (.destroyKids r.kids) (clearKids e st)).exc = false := by
            rw [← k2.exc]; exact hx2
          have i1 : frs (go g n (.destroyKids r.kids) (clearKids e st)) = frs (clearKids e st) :=
            ih (.destroyKids r.kids) _ k0.good hx1
          have f2 : frs (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) = frs st :=
            (teardownE_rk g e _).frs.trans (i1.trans (clearKids_rk e st).frs)
          split
          · exact f2
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            rw [ite_eq_right hc] at hx
            obtain ⟨q, hq, _⟩ := live_some hl
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            have i3 := ih (.exec (g.prog r.t)) _ p3.good hx
            show frs _ = frs st
            rw [i3]
            show (frs (startRun g e _)).tail = frs st
            rw [startRun_frs g (by rw [hq]; rfl)]
            exact f2
    | exec p =>
      cases p with
      | done td => rw [go]; exact commitRun_frs g td st
      | throw => rw [go] at hx; rw [(abruptRun_ok g hg hs).2] at hx; cases hx
      | read s k =>
        rw [go] at hx ⊢
        have i1 := ih (.exec (k _)) _ (readE_keep g hg hs _ s).good hx
        exact i1.trans (readE_frs g _ s st)
      | readU s k =>
        rw [go] at hx ⊢
        have i1 := ih (.exec (k _)) _ (readE_keep g hg hs _ s).good hx
        exact i1.trans (readE_frs g _ s st)
      | write i v next =>
        rw [go] at hx ⊢
        have i1 := ih (.exec next) _ (wr_keep g hs _ i v).good hx
        show frs _ = (frs st).tail
        rw [i1]
        show (frs (wr g _ st i v)).tail = _
        rw [(wr_rk g _ st i v).frs]
      | assign d v next =>
        rw [go] at hx ⊢
        have i1 := ih (.exec next) _ (asgE_keep g hg hs d v).good hx
        show frs _ = (frs st).tail
        rw [i1]
        show (frs (asgE g d v st)).tail = _
        rw [(asgE_rk g d v st).frs]
      | spawn t next =>
        rw [go] at hx ⊢
        have p1 := (go_post g hg n (.spawn t) hs).1
        split
        · rename_i hx1
          simp only [hx1, ↓reduceIte] at hx
          rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
        · rename_i hx1
          simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hx
          simp only [Bool.not_eq_true] at hx1
          have i1 : frs (go g n (.spawn t) st) = frs st := ih (.spawn t) st hs hx1
          have i2 := ih (.exec next) _ p1.good hx
          show frs _ = (frs st).tail
          rw [i2]
          show (frs (go g n (.spawn t) st)).tail = _
          rw [i1]
      | flush next =>
        rw [go] at hx ⊢
        have p1 := (go_post g hg n .flush hs).1
        split
        · rename_i hx1
          simp only [hx1, ↓reduceIte] at hx
          rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
        · rename_i hx1
          simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hx
          simp only [Bool.not_eq_true] at hx1
          have i1 : frs (go g n .flush st) = frs st := ih .flush st hs hx1
          have i2 := ih (.exec next) _ p1.good hx
          show frs _ = (frs st).tail
          rw [i2]
          show (frs (go g n .flush st)).tail = _
          rw [i1]
      | signal next =>
        rw [go] at hx ⊢
        have i1 := ih (.exec next) _ (setRq_keep g hs).good hx
        show frs _ = (frs st).tail
        rw [i1]
        show (frs (setRq st)).tail = _
        rw [(setRq_rk st).frs]
      | tracking k =>
        rw [go] at hx ⊢
        exact ih (.exec (k _)) _ hs hx
    | spawn t =>
      rw [go] at hx ⊢
      split
      · rfl
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hx
        dsimp only at hx ⊢
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        split
        · exact (attach_rk _ _ _).frs.trans ((schedule_rk _ _).frs.trans ((ensureBatch_rk _).frs.trans (create_frs t st)))
        · rename_i hk
          simp only at hx
          obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨q, hq, _⟩ := live_some hl1
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          split
          · rename_i hx4
            simp only [hx4, ↓reduceIte] at hx
            rw [(go_post g hg n (.destroyE st.next) p4.good).1.exc hx4] at hx; cases hx
          · rename_i hx4
            simp only [hx4, Bool.false_eq_true, ↓reduceIte] at hx
            simp only [Bool.not_eq_true] at hx4
            have i4 := ih (.exec (g.prog t)) _ p3.good hx4
            refine (attach_rk _ _ _).frs.trans ?_
            show frs _ = frs st
            rw [i4]
            show (frs (startRun g st.next (create t st))).tail = _
            rw [startRun_frs g (by rw [hq]; rfl)]
            rfl
    | destroyE e =>
      rw [go] at hx ⊢
      cases hr : st.effs e with
      | none => rfl
      | some r =>
        simp only [hr] at hx ⊢
        by_cases hd : r.dead = true
        · simp only [hd, ↓reduceIte]; rfl
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          have k0 := clearKids_keep g hs e
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have k2 := teardownE_keep g p1.good e
          have k3 := markDead_keep g hg k2.good e
          have hx1 : (go g n (.destroyKids r.kids) (clearKids e st)).exc = false := by
            rw [← k2.exc, ← k3.exc]; exact hx
          have i1 : frs (go g n (.destroyKids r.kids) (clearKids e st)) = frs (clearKids e st) :=
            ih (.destroyKids r.kids) _ k0.good hx1
          exact (markDead_rk e _).frs.trans ((teardownE_rk g e _).frs.trans (i1.trans (clearKids_rk e st).frs))
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; rfl
      | cons c cs =>
        rw [go] at hx ⊢
        have k1 := abortE_keep g hs .destroy c
        have f1 : frs (abortE g .destroy c st) = frs st := (abortE_rk g .destroy c st).frs
        split
        · rename_i rc hc
          simp only [hc] at hx
          split
          · rename_i hroot
            simp only [hroot, ↓reduceIte] at hx
            have k2 := detach_keep g k1.good c
            have i2 : frs (go g n (.destroyKids cs) (detach c (abortE g .destroy c st))) = _ :=
              ih (.destroyKids cs) _ k2.good hx
            exact i2.trans ((detach_rk c _).frs.trans f1)
          · rename_i hroot
            simp only [hroot, ↓reduceIte] at hx
            have p2 := (go_post g hg n (.destroyE c) k1.good).1
            have p3 := (go_post g hg n (.destroyKids cs) p2.good).1
            have hx2 := excF g p3 hx
            have i2 : frs (go g n (.destroyE c) (abortE g .destroy c st)) = _ := ih (.destroyE c) _ k1.good hx2
            have i3 : frs (go g n (.destroyKids cs) (go g n (.destroyE c) (abortE g .destroy c st))) = _ :=
              ih (.destroyKids cs) _ p2.good hx
            exact i3.trans (i2.trans f1)
        · rename_i hc
          simp only [hc] at hx
          have i2 : frs (go g n (.destroyKids cs) (abortE g .destroy c st)) = _ := ih (.destroyKids cs) _ k1.good hx
          exact i2.trans f1
    | flush =>
      rw [go] at hx ⊢
      split
      · rfl
      · rename_i hsv
        rw [ite_eq_right hsv] at hx
        split
        · rfl
        · rename_i hxs
          rw [ite_eq_right hxs] at hx
          split
          · rfl
          · rename_i hsc
            rw [ite_eq_right hsc] at hx
            split
            · rename_i hlim; rw [ite_eq_left hlim] at hx; cases hx
            · rename_i hlim
              rw [ite_eq_right hlim] at hx
              have hle : st.count ≤ g.limit := by omega
              have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
              have p1 := (go_post g hg n .round q0.1.good).1
              have p2 := (go_post g hg n .flush p1.good).1
              have hx1 := excF g p2 hx
              have i1 : frs (go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }) = frs st :=
                ih .round _ q0.1.good hx1
              have i2 : frs (go g n .flush (go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] })) = _ :=
                ih .flush _ p1.good hx
              exact i2.trans i1
    | round =>
      rw [go] at hx ⊢
      split
      · rfl
      · rename_i hxs
        rw [ite_eq_right hxs] at hx
        split
        · rfl
        · rfl
        · rename_i e es fs hf
          simp only [hf] at hx
          have hs1 := good_frames g hs (es :: fs)
          dsimp only
          split
          · rename_i hl
            rw [ite_eq_left hl] at hx
            have kd := (isDirtyE_ok g hg hs1 e).1
            have fd : frs (isDirtyE g e { st with frames := es :: fs }).2 = frs st := (isDirtyE_rk g e _).frs
            split
            · rename_i hdd
              rw [ite_eq_left hdd] at hx
              have p2 := (go_post g hg n (.runE e) kd.good).1
              have p3 := (go_post g hg n .round p2.good).1
              have i2 : frs (go g n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2) = _ :=
                ih (.runE e) _ kd.good (excF g p3 hx)
              have i3 : frs (go g n .round (go g n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2)) = _ :=
                ih .round _ p2.good hx
              exact i3.trans (i2.trans fd)
            · rename_i hdd
              rw [ite_eq_right hdd] at hx
              have i3 : frs (go g n .round (isDirtyE g e { st with frames := es :: fs }).2) = _ :=
                ih .round _ kd.good hx
              exact i3.trans fd
          · rename_i hl
            rw [ite_eq_right hl] at hx
            exact ih .round _ hs1 hx

/-- **The reads of a function stay in its own run record** (req untrack.inv.untracked,
  sec-updatereaction). When the function of a running effect creates an effect (CreateEffect, for
  example `$effect.root(fn)` or a child `$effect.pre`) and the creation returns normally, the run
  records in progress, the creating run's included, have the reads they had before: the reads made
  by the function of the created effect, and by every run nested in it, are not added to the reads
  of the enclosing runs. -/
theorem spawn_keeps_reads {st : MS V X R} (hs : Good g st) (n t : Nat) (hx : (go g n (.spawn t) st).exc = false) :
    frs (go g n (.spawn t) st) = frs st :=
  go_iso g hg n (.spawn t) st hs hx

/-- **The reads of a function are not those of a nested flush** (req untrack.inv.untracked,
  req batch.flushsync.nested): a `flushSync()` called by a function that returns normally leaves the
  reads of the runs in progress as they were. -/
theorem flush_keeps_reads {st : MS V X R} (hs : Good g st) (n : Nat) (hx : (go g n .flush st).exc = false) :
    frs (go g n .flush st) = frs st :=
  go_iso g hg n .flush st hs hx

omit hg in
/-- The function of an effect in which every call of `$effect.tracking()` has the constant answer
  `b` (sec-effect-tracking-runtime-client): each `tracking k` becomes a call whose continuation ignores the answer
  and continues with `k b`. -/
def fixT (b : Bool) : EP V X → EP V X
  | .done td => .done td
  | .throw => .throw
  | .read s k => .read s (fun x => fixT b (k x))
  | .readU s k => .readU s (fun x => fixT b (k x))
  | .write i v next => .write i v (fixT b next)
  | .assign d v next => .assign d v (fixT b next)
  | .spawn t next => .spawn t (fixT b next)
  | .flush next => .flush (fixT b next)
  | .signal next => .signal (fixT b next)
  | .tracking k => .tracking (fun _ => fixT b (k b))

omit hg in
/-- The machine in which `$effect.tracking()` has, in the function of every template, the answer
  that req effect.tracking requires for the kind of the template: false in the function of
  `$effect.root`, true in the functions of `$effect` and `$effect.pre` (and of the render and block
  effects of `sync` kind). -/
def trackConst (g : MG V X R) : MG V X R :=
  { g with prog := fun t => fixT (g.kind t != .root) (g.prog t) }

omit hg in
/-- A run is in progress (sec-updatereaction) and the innermost run record belongs to an effect that
  exists (sec-reactivity-effect-records). -/
def TopOK (st : MS V X R) : Prop := ∃ f fs r, st.stk = f :: fs ∧ st.effs f.e = some r

section tc
omit hg

theorem tc_prog (t : Nat) : (trackConst g).prog t = fixT (g.kind t != .root) (g.prog t) := rfl
theorem tc_kind : (trackConst g).kind = g.kind := rfl
theorem tc_server : (trackConst g).server = g.server := rfl
theorem tc_limit : (trackConst g).limit = g.limit := rfl
theorem tc_readE (b : Bool) (s : Sig) (st : MS V X R) : readE (trackConst g) b s st = readE g b s st := rfl
theorem tc_tracksTop (st : MS V X R) : tracksTop (trackConst g) st = tracksTop g st := rfl
theorem tc_wr (b : Bool) (st : MS V X R) (i : Nat) (v : V) : wr (trackConst g) b st i v = wr g b st i v := rfl
theorem tc_asgE (d : Nat) (w : V) (st : MS V X R) : asgE (trackConst g) d w st = asgE g d w st := rfl
theorem tc_startRun (e : Nat) (st : MS V X R) : startRun (trackConst g) e st = startRun g e st := rfl
theorem tc_teardownE (e : Nat) (st : MS V X R) : teardownE (trackConst g) e st = teardownE g e st := rfl
theorem tc_abortE (why : Why) (e : Nat) (st : MS V X R) : abortE (trackConst g) why e st = abortE g why e st := rfl
theorem tc_commitRun (td : Option (List (Nat × V))) (st : MS V X R) :
    commitRun (trackConst g) td st = commitRun g td st := rfl
theorem tc_checkDepsE (l : List (Dep (Except X V))) :
    ∀ d : DS V X R, checkDepsE (trackConst g) l d = checkDepsE g l d := by
  induction l with
  | nil => intro d; rfl
  | cons dp rest ih =>
    intro d
    cases h : dp.sig with
    | src i => simp only [checkDepsE, h, ih]
    | der j => simp only [checkDepsE, h, ih]; rfl
theorem tc_isDirtyE (e : Nat) (st : MS V X R) : isDirtyE (trackConst g) e st = isDirtyE g e st := by
  unfold isDirtyE
  split
  · split
    · rfl
    · rw [tc_checkDepsE]; rfl
  · rfl
theorem tc_pullE (st : MS V X R) : pullE (trackConst g) st = pullE g st := rfl
theorem tc_drainD (st : MS V X R) : drainD (trackConst g) st = drainD g st := rfl

/-- The answer of `$effect.tracking()` depends only on the innermost run record and the template of
  its effect. -/
theorem top_keep {st st' : MS V X R} (h : TopOK st) (hs : st'.stk.map Fr.e = st.stk.map Fr.e)
    (he : EffMono st st') : TopOK st' ∧ tracksTop g st' = tracksTop g st := by
  obtain ⟨f, fs, r, hstk, hr⟩ := h
  rw [hstk] at hs
  cases h' : st'.stk with
  | nil => rw [h'] at hs; cases hs
  | cons f' fs' =>
    rw [h'] at hs
    simp only [List.map_cons, List.cons.injEq] at hs
    obtain ⟨r', hr', ht, _⟩ := he f.e r hr
    rw [← hs.1] at hr'
    refine ⟨⟨f', fs', r', h', hr'⟩, ?_⟩
    unfold tracksTop
    rw [h', hstk]
    dsimp only
    rw [hr', hr]
    simp only [ht]

/-- Steps 3 and 4 of UpdateReaction: once the run of `e` starts, the innermost run record is the
  record of `e`, and `$effect.tracking()` answers whether `e` is not a root effect. -/
theorem startRun_top {st : MS V X R} {e : Nat} {r : ER V X} (h : st.effs e = some r) :
    TopOK (startRun g e st) ∧ tracksTop g (startRun g e st) = (g.kind r.t != .root) := by
  obtain ⟨r1, hr1, ht, _⟩ := abortE_rec g .rerun e st h
  unfold startRun
  simp only [hr1]
  refine ⟨⟨⟨e, [], [], false⟩, _, { r1 with forced := false, runs := r1.runs + 1 }, rfl, by simp [oset]⟩, ?_⟩
  unfold tracksTop
  simp [oset, ht]

end tc

/-- **`$effect.tracking()` answers by the kind of the running effect** (req effect.tracking,
  sec-effect-tracking-runtime-client, sec-updatereaction). For every amount of fuel and every well-formed state:
  every task other than the rest of a function gives the same result in the machine and in the
  machine `trackConst g`, in which every call of `$effect.tracking()` in the function of a root
  effect is replaced by false and in the function of any other effect by true; and the rest of a
  function, while the innermost run record belongs to an existing effect, gives the same result as
  the rest of that function with every call of `$effect.tracking()` answered by the kind of that
  effect. -/
theorem go_tc (n : Nat) :
    (∀ (t : Task V X) (st : MS V X R), Good g st → (∀ p, t ≠ .exec p) → go g n t st = go (trackConst g) n t st) ∧
    (∀ (p : EP V X) (st : MS V X R), Good g st → TopOK st →
      go g n (.exec p) st = go (trackConst g) n (.exec (fixT (tracksTop g st) p)) st) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨fun t st hs ht => ?_, fun p st hs htop => ?_⟩
    · cases t with
      | exec p => exact absurd rfl (ht p)
      | runE e =>
        rw [go, go]
        cases hr : st.effs e with
        | none => rfl
        | some r =>
          dsimp only
          by_cases hd : r.dead = true
          · rw [ite_eq_left hd, ite_eq_left hd]
          · rw [ite_eq_right hd, ite_eq_right hd]
            have k0 := clearKids_keep g hs e
            have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
            have k2 := teardownE_keep g p1.good e
            rw [← ihA (.destroyKids r.kids) (clearKids e st) k0.good (fun _ h => by cases h), tc_teardownE,
              tc_startRun, tc_prog]
            split
            · rfl
            · rename_i hc
              have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
              obtain ⟨q, hq, _⟩ := live_some hl
              obtain ⟨r', hr', ht', _⟩ := (k0.effs.trans p1.effs |>.trans k2.effs) e r hr
              rw [hq] at hr'; cases hr'
              obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
                (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
              obtain ⟨tp, tt⟩ := startRun_top g hq
              rw [ihB _ _ p3.good tp, tt, ht']
      | spawn t =>
        rw [go, go, tc_server]
        by_cases hsv : g.server = true
        · rw [ite_eq_left hsv, ite_eq_left hsv]
        · rw [ite_eq_right hsv, ite_eq_right hsv]
          have hsv' : g.server = false := by simpa using hsv
          dsimp only
          rw [tc_kind]
          obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv' (gi_all g hs (E := List.range st.next)
            (fun e he => List.mem_range.mpr he)) t
          obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨rc, hc, hct, _⟩ := create_new t st
          obtain ⟨tp, tt⟩ := startRun_top g hc
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          cases hk : g.kind t with
          | user => rfl
          | sync =>
            dsimp only
            rw [tc_startRun, tc_prog, ihA (.destroyE st.next) _ p4.good (fun _ h => by cases h),
              ihB _ _ p3.good tp, tt, hct]
          | root =>
            dsimp only
            rw [tc_startRun, tc_prog, ihA (.destroyE st.next) _ p4.good (fun _ h => by cases h),
              ihB _ _ p3.good tp, tt, hct]
      | destroyE e =>
        rw [go, go]
        cases hr : st.effs e with
        | none => rfl
        | some r =>
          dsimp only
          by_cases hd : r.dead = true
          · rw [ite_eq_left hd, ite_eq_left hd]
          · rw [ite_eq_right hd, ite_eq_right hd]
            have k0 := clearKids_keep g hs e
            rw [← ihA (.destroyKids r.kids) (clearKids e st) k0.good (fun _ h => by cases h), tc_teardownE]
      | destroyKids cs =>
        cases cs with
        | nil => rfl
        | cons c cs =>
          rw [go, go, tc_abortE]
          have k1 := abortE_keep g hs .destroy c
          cases hc : (abortE g .destroy c st).effs c with
          | none =>
            rw [← ihA (.destroyKids cs) _ k1.good (fun _ h => by cases h)]
          | some rc =>
            dsimp only
            rw [tc_kind]
            by_cases hroot : g.kind rc.t = .root
            · rw [ite_eq_left hroot, ite_eq_left hroot,
                ← ihA (.destroyKids cs) _ (detach_keep g k1.good c).good (fun _ h => by cases h)]
            · rw [ite_eq_right hroot, ite_eq_right hroot]
              have p2 := (go_post g hg n (.destroyE c) k1.good).1
              rw [← ihA (.destroyE c) _ k1.good (fun _ h => by cases h),
                ← ihA (.destroyKids cs) _ p2.good (fun _ h => by cases h)]
      | flush =>
        rw [go, go, tc_server, tc_limit, tc_pullE]
        have hs0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
          ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        have p1 := (go_post g hg n .round hs0).1
        rw [← ihA .round _ hs0 (fun _ h => by cases h), ← ihA .flush _ p1.good (fun _ h => by cases h)]
      | round =>
        rw [go, go]
        cases hf : st.frames with
        | nil => rfl
        | cons l fs =>
          cases l with
          | nil => rfl
          | cons e es =>
            dsimp only
            rw [tc_isDirtyE]
            have hs1 := good_frames g hs (es :: fs)
            have kd := (isDirtyE_ok g hg hs1 e).1
            have p2 := (go_post g hg n (.runE e) kd.good).1
            rw [← ihA (.runE e) _ kd.good (fun _ h => by cases h), ← ihA .round _ p2.good (fun _ h => by cases h),
              ← ihA .round _ kd.good (fun _ h => by cases h), ← ihA .round _ hs1 (fun _ h => by cases h)]
    · cases p with
      | done td => rfl
      | throw => rfl
      | read s k =>
        simp only [fixT]
        rw [go, go]
        rw [tc_tracksTop, tc_readE]
        have kr := readE_keep g hg hs (tracksTop g st) s
        obtain ⟨tp, tt⟩ := top_keep g htop kr.stk kr.effs
        rw [ihB _ _ kr.good tp, tt]
      | readU s k =>
        simp only [fixT]
        rw [go, go]
        rw [tc_readE]
        have kr := readE_keep g hg hs false s
        obtain ⟨tp, tt⟩ := top_keep g htop kr.stk kr.effs
        rw [ihB _ _ kr.good tp, tt]
      | write i v next =>
        simp only [fixT]
        rw [go, go]
        rw [tc_tracksTop, tc_wr]
        have kr := wr_keep g hs (tracksTop g st) i v
        obtain ⟨tp, tt⟩ := top_keep g htop kr.stk kr.effs
        rw [ihB _ _ kr.good tp, tt]
      | assign d v next =>
        simp only [fixT]
        rw [go, go]
        rw [tc_asgE]
        have kr := asgE_keep g hg hs d v
        obtain ⟨tp, tt⟩ := top_keep g htop kr.stk kr.effs
        rw [ihB _ _ kr.good tp, tt]
      | signal next =>
        simp only [fixT]
        rw [go, go]
        have kr := setRq_keep g hs
        obtain ⟨tp, tt⟩ := top_keep g htop kr.stk kr.effs
        rw [ihB _ _ kr.good tp, tt]
      | tracking k =>
        simp only [fixT]
        rw [go, go]
        rw [ihB _ _ hs htop]
      | spawn t next =>
        simp only [fixT]
        rw [go, go]
        rw [← ihA (.spawn t) st hs (fun _ h => by cases h)]
        have pp := go_post g hg n (.spawn t) hs
        by_cases hx1 : (go g n (.spawn t) st).exc = true
        · rw [ite_eq_left hx1, ite_eq_left hx1]
        · rw [ite_eq_right hx1, ite_eq_right hx1]
          have hx1' : (go g n (.spawn t) st).exc = false := by simpa using hx1
          obtain ⟨tp, tt⟩ := top_keep g htop (pp.2 hx1').2 pp.1.effs
          rw [ihB _ _ pp.1.good tp, tt]
      | flush next =>
        simp only [fixT]
        rw [go, go]
        rw [← ihA .flush st hs (fun _ h => by cases h)]
        have pp := go_post g hg n .flush hs
        by_cases hx1 : (go g n .flush st).exc = true
        · rw [ite_eq_left hx1, ite_eq_left hx1]
        · rw [ite_eq_right hx1, ite_eq_right hx1]
          have hx1' : (go g n .flush st).exc = false := by simpa using hx1
          obtain ⟨tp, tt⟩ := top_keep g htop (pp.2 hx1').2 pp.1.effs
          rw [ihB _ _ pp.1.good tp, tt]

/-- **`$effect.tracking()` is false in the function of `$effect.root` and true in the functions of
  `$effect` and `$effect.pre`** (req effect.tracking, req effect.root.untracked, sec-effect-tracking-runtime-client).
  From every reachable state, every operation from outside any reaction (writes, reads, `flushSync()`,
  the creation and destruction of effects) has the same result in the machine and in the machine in
  which every call of `$effect.tracking()` made by the function of a root effect is replaced by false
  and every call made by the function of any other effect by true: whatever effects the function
  creates and whatever flushes it calls before or after the call, `$effect.tracking()` answers for
  the effect whose function makes the call. -/
theorem tracking_const {st : MS V X R} (h : MReach g st) (op : TopOp V) :
    op.run g st = op.run (trackConst g) st := by
  have hs := (mreach_inv g hg h).1
  cases op with
  | set i v => rfl
  | assign d v => rfl
  | get s => rfl
  | disconnect k => rfl
  | flush fuel => show settle _ = settle _; rw [(go_tc g hg fuel).1 .flush st hs (fun _ h => by cases h)]
  | mount t fuel => show settle _ = settle _; rw [(go_tc g hg fuel).1 (.spawn t) st hs (fun _ h => by cases h)]
  | destroy e fuel => show settle _ = settle _; rw [(go_tc g hg fuel).1 (.destroyE e) st hs (fun _ h => by cases h)]

/-- The machine with constant answers reaches the same states. -/
theorem tracking_const_reach {st : MS V X R} (h : MReach g st) : MReach (trackConst g) st := by
  induction h with
  | init vals => exact .init vals
  | step op hr ih => rw [tracking_const g hg hr op]; exact .step op ih


end frames

end SvelteReactivity.XM
