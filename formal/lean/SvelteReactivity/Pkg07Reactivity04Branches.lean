/-
  Annex D.1, package 07-reactivity-04: the cases that the theorems of the other modules leave open.

  * `Unhandled`, `unhandled_iff`, `teardown_unhandled` (req reactivity.error.teardown-no-boundary): "no error
    boundary handles the exception" covers more than "there is no live boundary": a boundary that has neither
    `onerror` nor `failed` passes the exception on, and one that has not completed its first run throws it;
  * `late_teardown`, `late_teardown_unhandled` (req reactivity.error.teardown, step 8.b of sec-runeffect): the
    teardown that a run returns after its effect was destroyed;
  * `round_last`, `schedule_last` (req batch.depth-exceeded-boundary): the last element of [[Scheduled]] is the
    effect scheduled last;
  * `write_schedules`, `failed_current`, `write_in_flush` (req reactivity.inv.error-containment):
    an effect that threw runs again whoever makes the change.

  Clause references: sec-invokeerrorboundary, sec-runteardown, sec-runeffect, sec-processbatch,
  sec-scheduleeffect, sec-markreactions, sec-flushbatch.
-/
import SvelteReactivity.Pkg07Reactivity04Term

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.Pkg07Reactivity01 (VI)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : BG V X R}

/-! ### Exceptions that no boundary handles -/

/-- No boundary among `a` and its ancestors handles an exception (step 2 of sec-invokeerrorboundary): each of
  them is no live boundary (`up`) or is not able to handle errors (`unable`), up to the end of the tree
  (`root`) or to a boundary that has not completed its first run, which throws the exception (`first`). -/
inductive Unhandled (g : BG V X R) (st : BS V X R) : Option Nat → Prop
  | root : Unhandled g st none
  | up {a : Nat} : liveB g st a = false → Unhandled g st (parentOf st.m a) → Unhandled g st (some a)
  | first {a : Nat} : liveB g st a = true → ranB st.m a = false → Unhandled g st (some a)
  | unable {a : Nat} : liveB g st a = true → ranB st.m a = true → ableB g st.m a = false → Unhandled g st (parentOf st.m a) →
      Unhandled g st (some a)

theorem NoLive.unhandled {st : BS V X R} {a : Option Nat} (h : NoLive g st a) : Unhandled g st a := by
  induction h with
  | root => exact .root
  | up h _ ih => exact .up h ih

theorem Unhandled.congr {st st' : BS V X R} (h1 : ∀ a, liveB g st' a = liveB g st a) (h2 : ∀ a, parentOf st'.m a = parentOf st.m a)
    (h3 : ∀ a, ranB st'.m a = ranB st.m a) (h4 : ∀ a, ableB g st'.m a = ableB g st.m a) {a : Option Nat} (h : Unhandled g st a) :
    Unhandled g st' a := by
  induction h with
  | root => exact .root
  | up h _ ih => exact .up ((h1 _).trans h) (by rw [h2]; exact ih)
  | first h k => exact .first ((h1 _).trans h) ((h3 _).trans k)
  | unable h k l _ ih => exact .unable ((h1 _).trans h) ((h3 _).trans k) ((h4 _).trans l) (by rw [h2]; exact ih)

/-- A boundary that is not able to handle errors passes the exception on (step 1 of sec-boundaryhandleerror). -/
theorem handle_unable {st : BS V X R} {b : Nat} (x : Err X) (h : ableB g st.m b = false) :
    run g (.handle b x) st = some ((st.emit (.pass b x)).throwing (some x)) := by
  rw [run_eq, step_handle]; dsimp only
  have : ¬ (match st.m.effs b with | some r => (g.handler r.t).able | none => false) = true := by
    show ¬ ableB g st.m b = true; rw [h]; simp
  rw [ite_eq_right (by exact this)]; rfl

/-- Without a boundary that handles it, the exception itself is thrown, and nothing happens but that the
  boundaries that are not able to handle errors get it. -/
theorem up_unhandled {st0 : BS V X R} (x : Err X) {a : Option Nat} (h : Unhandled g st0 a) :
    ∀ st : BS V X R, st.m = st0.m → st.dying = st0.dying →
      ∃ l, run g (.up x a) st = some { st with err := some x, log := st.log ++ l } ∧ ∀ ev ∈ l, ∃ b, ev = .pass b x := by
  have hl : ∀ {st : BS V X R} (a : Nat), st.m = st0.m → st.dying = st0.dying → liveB g st a = liveB g st0 a := by
    intro st a h1 h2; unfold liveB; rw [h1, h2]
  induction h with
  | root => intro st _ _; exact ⟨[], by rw [up_none x .root]; simp [BS.throwing], by simp⟩
  | @up a h _ ih =>
    intro st h1 h2
    obtain ⟨l, h3, h4⟩ := ih st h1 h2
    refine ⟨l, ?_, h4⟩
    rw [run_eq, step_up]; simp only [(hl _ h1 h2).trans h, Bool.false_eq_true, ↓reduceIte, interp_perform]
    rw [show parentOf st.m a = parentOf st0.m a by rw [h1]]; exact h3
  | @first a h k =>
    intro st h1 h2
    refine ⟨[], ?_, by simp⟩
    rw [up_live x ((hl _ h1 h2).trans h), show ranB st.m a = false by rw [h1]; exact k]; simp [BS.throwing]
  | @unable a h k h5 _ ih =>
    intro st h1 h2
    obtain ⟨l, h3, h4⟩ := ih ((st.emit (.pass a x)).throwing none) h1 h2
    refine ⟨.pass a x :: l, ?_, fun ev he => ?_⟩
    · rw [up_live x ((hl _ h1 h2).trans h), show ranB st.m a = true by rw [h1]; exact k, handle_unable x (by rw [h1]; exact h5)]
      simp only [↓reduceIte, Option.bind_some, BS.throwing]
      have h3 : run g (.up x (parentOf st0.m a)) ((st.emit (.pass a x)).throwing none) = _ := h3
      show run g (.up x (parentOf st.m a)) ((st.emit (.pass a x)).throwing none) = _
      rw [show parentOf st.m a = parentOf st0.m a by rw [h1], h3]; simp [BS.throwing, BS.emit]
    · rcases List.mem_cons.mp he with he | he
      · exact ⟨a, he⟩
      · exact h4 ev he

/-- InvokeErrorBoundary throws exactly if no boundary handles the exception. -/
theorem unhandled_iff (hg : g.x.Acyclic) {x : Err X} : ∀ (n : Nat) {a : Option Nat} {st s : BS V X R}, (∀ e, a = some e → e < n) → Bs g st →
    run g (.up x a) st = some s → (s.err ≠ none ↔ Unhandled g st a) := by
  intro n
  induction n with
  | zero =>
    intro a st s ha hb h
    cases a with
    | none => rw [up_none x .root] at h; cases h; exact ⟨fun _ => .root, fun _ => by simp [BS.throwing]⟩
    | some e => exact absurd (ha e rfl) (Nat.not_lt_zero _)
  | succ n ih =>
    intro a st s ha hb h
    cases a with
    | none => rw [up_none x .root] at h; cases h; exact ⟨fun _ => .root, fun _ => by simp [BS.throwing]⟩
    | some e =>
      refine ⟨fun hne => ?_, fun hu => ?_⟩
      · have hp : ∀ p, parentOf st.m e = some p → p < n := by
          intro p hp
          have := parentOf_lt hb.ti hp; have := ha e rfl; omega
        cases hl : liveB g st e with
        | false =>
          rw [run_eq, step_up] at h; simp only [hl, Bool.false_eq_true, ↓reduceIte, interp_perform] at h
          exact .up hl ((ih hp hb h).1 hne)
        | true =>
          cases hr : ranB st.m e with
          | false => exact .first hl hr
          | true =>
            rw [up_live x hl, hr] at h; simp only [↓reduceIte] at h
            cases hc : ableB g st.m e with
            | true =>
              rw [Option.bind_eq_some_iff] at h
              obtain ⟨s1, h1, h2⟩ := h
              have he := (handled hg h1 hb ⟨hl, hr, hc⟩).1
              rw [he] at h2; cases h2; exact absurd he hne
            | false =>
              rw [handle_unable x hc, Option.bind_some] at h
              have := (ih (st := ((st.emit (.pass e x)).throwing (some x)).throwing none) hp ⟨hb.good, hb.vi, hb.ti, hb.stk, rfl⟩ h).1 hne
              exact .unable hl hr hc (Unhandled.congr (st := ((st.emit (.pass e x)).throwing (some x)).throwing none) (st' := st) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) this)
      · obtain ⟨l, h1, _⟩ := up_unhandled x hu st rfl rfl
        rw [h1] at h; cases h; simp

/-- InvokeErrorBoundary with the parent of an effect, when no boundary handles the exception. -/
theorem invoke_unhandled {st : BS V X R} {a : Option Nat} (x : Err X) (hd : ∀ p, a = some p → st.m.dead p = false) (hn : Unhandled g st a) :
    ∃ l, run g (.invoke x a) st = some { st with err := some x, log := st.log ++ l } ∧ ∀ ev ∈ l, ∃ b, ev = .pass b x := by
  obtain ⟨l, h1, h2⟩ := up_unhandled x hn st rfl rfl
  refine ⟨l, ?_, h2⟩
  rw [run_eq, step_invoke]
  cases a with
  | none => rw [interp_perform]; exact h1
  | some p => simp only [hd p rfl, Bool.false_eq_true, ↓reduceIte, interp_perform]; exact h1

/-- **req reactivity.error.teardown-no-boundary**, in full: `teardown_no_boundary` for every exception that no
  error boundary handles (`Unhandled`, `unhandled_iff`), also if there are live boundaries that are not able to
  handle it or have not completed their first run. The operation `t` ends with the exception itself; after the
  teardown of `c` there are only the passes through boundaries that are not able to handle errors and the drop
  of the batch, so no other teardown and no effect. -/
theorem teardown_unhandled {t : T V X} {st0 st : BS V X R} {c : Nat} {r : ER V X} {x : X} (hp : Path g ET (t, st0) (.tear c, st))
    (hr : st.m.effs c = some r) (ht : r.td.isSome = true) (hx : st.tx c = some x)
    (hd : ∀ p, r.parent = some p → st.m.dead p = false) (hn : Unhandled g st r.parent) :
    ∃ s l, run g t st0 = some s ∧ s.err = some (.user x) ∧ s.log = st.log ++ [.td c] ++ l ∧
      ∀ ev ∈ l, ev = .dropped ∨ ∃ b, ev = .pass b (.user x) := by
  have form := teardownE_effs (g := g) hr
  have same : ∀ a, ranB (teardownE g.mg c st.m) a = ranB st.m a ∧ ableB g (teardownE g.mg c st.m) a = ableB g st.m a := by
    intro a
    rcases Pkg07Reactivity03.teardownE_form g.mg c st.m with ⟨h, _⟩ | ⟨r', h1, _, h2⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [hr] at h1; cases h1
      unfold ranB ableB; rw [h2.effs]
      by_cases ha : a = c
      · subst ha; simp [oset, hr]
      · simp [oset, ha]
  obtain ⟨l, h1, h1'⟩ := invoke_unhandled (g := g) (st := (st.up (teardownE g.mg c)).emit (.td c)) (a := r.parent) (.user x)
    (fun p hp => ((form p).2.2).trans (hd p hp))
    (hn.congr (st' := (st.up (teardownE g.mg c)).emit (.td c)) (fun a => (form a).1 st.dying) (fun a => (form a).2.1) (fun a => (same a).1) (fun a => (same a).2))
  rw [← teardown_invokes hr ht hx] at h1
  obtain ⟨s, h2, h3⟩ := path_throws g hp h1 (by simp)
  obtain ⟨n, h4⟩ := h3.log
  refine ⟨s, l ++ List.replicate n .dropped, h2, h3.err, by rw [h4]; simp [BS.emit, BS.up], fun ev he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact .inr (h1' ev he)
  · exact .inl (List.eq_of_mem_replicate he)

/-! ### The teardown of a run whose effect was destroyed (step 8.b of sec-runeffect) -/

/-- The effects after the end of a run whose effect was destroyed. -/
theorem commitRun_dead {m : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (hs : m.stk = f :: fs) (hd : m.dead f.e = true) :
    (commitRun g.mg none m).effs = m.effs := by
  unfold commitRun; rw [hs]; dsimp only
  cases hr : m.effs f.e with
  | none => rfl
  | some r =>
    have : r.dead = true := by unfold MS.dead at hd; rw [hr] at hd; exact hd
    simp only [this, ↓reduceIte]

/-- The state after the call of the teardown that the run of the destroyed effect `f.e` returned. -/
def lateTd (g : BG V X R) (e : Nat) (ws : List (Nat × V)) (st : BS V X R) : BS V X R :=
  ((st.up (commitRun g.mg none)).up (wrList g.mg ws)).emit (.td e)

/-- **req reactivity.error.teardown**, for the teardown of a run during which the effect was destroyed: it is
  called at the end of the run, and what it throws is passed to InvokeErrorBoundary with the parent. -/
theorem late_teardown {st : BS V X R} {f : Fr V X} {fs : List (Fr V X)} (hs : st.m.stk = f :: fs) (hd : st.m.dead f.e = true)
    (ws : List (Nat × V)) (x : X) :
    run g (.exec (.ret (some ws) (some x))) st = run g (.invoke (.user x) (parentOf st.m f.e)) (lateTd g f.e ws st) := by
  rw [run_eq, step_ret, hs]; simp only [hd, ↓reduceIte, interp_perform]; rfl

/-- **req reactivity.error.teardown-no-boundary**, for that teardown. -/
theorem late_teardown_unhandled {t : T V X} {st0 st : BS V X R} {f : Fr V X} {fs : List (Fr V X)} {ws : List (Nat × V)} {x : X}
    (hp : Path g ET (t, st0) (.exec (.ret (some ws) (some x)), st)) (hs : st.m.stk = f :: fs) (hd : st.m.dead f.e = true)
    (hpd : ∀ p, parentOf st.m f.e = some p → st.m.dead p = false) (hn : Unhandled g st (parentOf st.m f.e)) :
    ∃ s l, run g t st0 = some s ∧ s.err = some (.user x) ∧ s.log = st.log ++ [.td f.e] ++ l ∧
      ∀ ev ∈ l, ev = .dropped ∨ ∃ b, ev = .pass b (.user x) := by
  have he : (lateTd g f.e ws st).m.effs = st.m.effs := by
    show (wrList g.mg ws (commitRun g.mg none st.m)).effs = _
    rw [wrList_effs, commitRun_dead hs hd]
  obtain ⟨l, h1, h1'⟩ := invoke_unhandled (g := g) (st := lateTd g f.e ws st) (a := parentOf st.m f.e) (.user x)
    (fun p hp => by unfold MS.dead; rw [he]; exact hpd p hp)
    (hn.congr (fun a => by unfold liveB; rw [he]; rfl) (fun a => by unfold parentOf; rw [he]) (fun a => by unfold ranB; rw [he])
      (fun a => by unfold ableB; rw [he]))
  rw [← late_teardown hs hd] at h1
  obtain ⟨s, h2, h3⟩ := path_throws g hp h1 (by simp)
  obtain ⟨n, h4⟩ := h3.log
  refine ⟨s, l ++ List.replicate n .dropped, h2, h3.err, by rw [h4]; simp [lateTd, BS.emit, BS.up], fun ev he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact .inr (h1' ev he)
  · exact .inl (List.eq_of_mem_replicate he)

/-! ### The effect scheduled last -/

/-- ScheduleEffect makes the effect the last one of [[Scheduled]] (step 6 of sec-scheduleeffect), if it is not
  in it. -/
theorem schedule_last {m : MS V X R} {e : Nat} (h : e ∉ m.sched) : (schedule m e).sched.getLast? = some e := by
  unfold schedule; rw [ite_eq_right h]; simp

/-- **req batch.depth-exceeded-boundary**, "the most recently scheduled effect": a round whose traversal
  schedules effects puts the user effects that it collected back (step 5.d of sec-processbatch), and the last
  effect is still the one that the traversal scheduled last, not one of those. -/
theorem round_last {st s : BS V X R}
    (h : run g (.visits ((visitList g st.m).filter (fun e => !isUser g st.m e)) ((visitList g st.m).filter (isUser g st.m) :: st.m.frames))
      (st.up (fun m => { m with sched := [] })) = some s) (he : s.err = none) (hs : s.m.sched ≠ []) :
    ∃ s', run g .round st = some s' ∧ s'.err = none ∧ s'.m.sched.getLast? = s.m.sched.getLast? ∧
      ∀ e, e ∈ s'.m.sched ↔ e ∈ s.m.sched ∨ e ∈ (visitList g st.m).filter (isUser g st.m) := by
  refine ⟨s.up (fun m => { m with sched := ((visitList g st.m).filter (isUser g st.m)).filter (fun e => !m.sched.contains e) ++ m.sched, frames := st.m.frames }), ?_, he, ?_, fun e => ?_⟩
  · rw [run_eq, step_round]; dsimp only
    rw [interp_seqE, interp_perform, h]; simp only [seqO, Option.bind_some, he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hs, interp_done]
  · have hy := List.getLast?_eq_some_getLast hs
    show List.getLast? (_ ++ s.m.sched) = _
    rw [List.getLast?_append, hy]; rfl
  · show e ∈ _ ++ s.m.sched ↔ _
    by_cases hx : e ∈ s.m.sched <;> simp [hx]

/-! ### A change after the run, whoever makes it -/

section
variable (hg : g.x.Acyclic)
include hg

/-- **Every write schedules what read the source** (req reactivity.inv.error-containment, sec-markreactions): in
  any state, also in the middle of a flush, whether the function of an effect makes the write (`b = true`) or
  a teardown, `onerror` or code outside, a write that changes source `i` schedules every live effect `e`, other
  than those that are running, whose last run read `i` or a derived that depends on it. It does not matter how
  that run ended, nor whether `e` is out of date already. -/
theorem write_schedules {m : MS V X R} (hs : Good g.mg m) (hv : VI m) (b : Bool) {i : Nat} {v : V}
    (hc : g.x.srcEquals i v (m.d.sval i) = false) {e : Nat} {r : ER V X} (hr : m.effs e = some r) (hd : r.dead = false)
    (hrun : m.running e = false) {dp : Dep (Except X V)} (hdp : dp ∈ r.deps) (hre : reachB m.d (.src i) dp.sig = true) :
    e ∈ (wr g.mg b m i v).sched ∧ HeldX [] e (keyOf r) (wr g.mg b m i v) ∧ (dp.sig = .src i → dp.ver < (wr g.mg b m i v).d.curVer (.src i)) := by
  have hx : g.mg.x.srcEquals i v (m.d.sval i) = false := hc
  have hsv : (wr g.mg b m i v).d.sver i = m.d.wv + 1 := by
    unfold wr; rw [hx]; simp only [Bool.false_eq_true, ↓reduceIte]
    have : g.mg.server = false := rfl
    rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b', hb', _⟩ := ensureBatch_eq m
    rw [hb']; dsimp only
    let S : MS V X R := { m with bopen := true, bid := b', d := setS g.mg.x i v m.d, bws := m.bws ++ [(b', i, v)] }
    have hS : S.d.sver i = m.d.wv + 1 := by show (setS g.mg.x i v m.d).sver i = _; unfold setS; simp [hx, fset]
    split
    · obtain ⟨l, hl, _⟩ := markRun_eq S (.src i)
      obtain ⟨k, hk, _⟩ := addWrite_eq (markRun S (.src i)) i
      show (addWrite (markRun S (.src i)) i).d.sver i = _
      rw [hk, hl]; exact hS
    · obtain ⟨l, hl, _⟩ := markAll_eq S (.src i)
      show (markAll S (.src i)).d.sver i = _
      rw [hl]; exact hS
  have main : e ∈ (wr g.mg b m i v).sched := by
    rcases wr_cases g.mg b m i v with h | ⟨h, _⟩ | ⟨l', stk', b', h, _, _, h1⟩
    · exfalso; rw [h] at hsv
      have := (dreach_inv g.mg.x hg hs.1).1.sverLe i; omega
    · cases h
    · rw [h]; exact h1 e r hr (hs.2.1 e (by simp [hr])) hrun hd dp hdp hre
  refine ⟨main, ⟨r, by rw [wr_effs]; exact hr, .inr ⟨rfl, ?_, fun _ => .inl main⟩⟩, fun _ => ?_⟩
  · rw [running_of_stk (st := m) (wr_keep g.mg hs b i v).stk]; exact hrun
  · have h3 : dp.ver ≤ m.d.wv := (hv.1 e r hr dp hdp).1
    show dp.ver < (wr g.mg b m i v).d.sver i; omega

/-- **A failed effect stays current, whoever makes the changes** (req reactivity.inv.error-containment). Let the
  last run of effect `e`, which can have thrown, not have invalidated its own dependencies (`dirtyB`). Then
  after any operations and a flush that returns, whatever changed what `e` read (a Set or an assignment from
  outside, another effect, a teardown, `onerror`), `e` has run again, or is destroyed, or all its dependencies
  still have the versions and values that the run read. (Or an exception has dropped a batch, `Seen`.) -/
theorem failed_current {st s2 s : BS V X R} {f2 : Nat} {h : How} (hi : Idle g st) {e : Nat} {r : ER V X} (hr : st.m.effs e = some r)
    (hc : st.m.dirtyB e = false) (h2 : Later g st s2) (h3 : runOp g f2 (.flush h) s2 = some (s, .returned)) :
    s.m.dead e = true ∨ Seen st.log s.log e ∨
      ∀ dp ∈ r.deps, s.m.d.curVer dp.sig = dp.ver ∧ fresh s.m.d dp.sig ∧ s.m.d.cur dp.sig = dp.val := by
  obtain ⟨i2, a2⟩ := later_ok hg hi h2
  obtain ⟨_, a3⟩ := op_ok hg i2 h3
  have hrun : st.m.running e = false := by unfold MS.running; rw [hi.stk]; rfl
  have hh : HeldX [] e (keyOf r) st.m := ⟨r, hr, .inr ⟨rfl, hrun, fun h => by rw [hc] at h; cases h⟩⟩
  rcases a2.held e _ (by simp) hh with h' | h'
  · rcases flush_runs hg i2 h3 h' with h4 | h4 | ⟨_, _, _, _, _, h4⟩
    · exact .inl h4
    · exact .inr (.inl (h4.post a2.log))
    · exact .inr (.inr h4)
  · exact .inr (.inl (h'.pre a3.log))

/-! #### A write in the middle of a flush -/

/-- The tasks between a flush and the function of an effect that it runs: FlushBatch, a round, a traversal,
  RunEffect, the function, and the flushes that it calls. -/
def RT : T V X → Prop
  | .flush | .round | .visits _ _ | .run _ | .sync | .exec _ => True
  | _ => False

/-- The tasks that guarantee nothing about [[Scheduled]] when they end with an exception (the FlushBatch that
  they belong to drops the batch then). -/
def Md : T V X → Prop
  | .round | .visits _ _ | .run _ => True
  | _ => False

/-- What is known after the task `t` of an effect `e` that waited, or was up to date, in the state `m0` (with the
  events `l0`). -/
structure Rm (e : Nat) (k : Key V X) (m0 : MS V X R) (l0 : List (BE X)) (t : T V X) (s : BS V X R) : Prop where
  log : ∃ l, s.log = l0 ++ l
  vs : VerStep m0.d s.m.d
  held : (Md t → s.err = none) → HeldX [] e k s.m ∨ Seen l0 s.log e

omit hg in
theorem Rm.next {e : Nat} {k : Key V X} {m0 : MS V X R} {l0 : List (BE X)} {t1 t : T V X} {s1 s : BS V X R} (h : Rm e k m0 l0 t1 s1)
    {P L : List Nat} (pg : Pg g P L s1.m s1.log s.m s.log)
    (hh : (Md t → s.err = none) → Seen l0 s.log e ∨ ((Md t1 → s1.err = none) ∧ ∃ Y, Hl [] Y [] s1.m s1.log s.m s.log)) : Rm e k m0 l0 t s := by
  obtain ⟨l1, e1⟩ := h.log
  obtain ⟨l2, e2⟩ := pg.log
  refine ⟨⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩, h.vs.trans pg.vs, fun he => ?_⟩
  rcases hh he with h' | ⟨h1, Y, h2⟩
  · exact .inr h'
  rcases h.held h1 with ⟨r, h3, h4⟩ | h3
  · have : HeldX Y e k s1.m := ⟨r, h3, h4.imp id (fun ⟨a, b, c⟩ => ⟨a, b, fun hy => .inl ((c hy).resolve_right (by simp))⟩)⟩
    exact (h2 e k (by simp) this).imp id (fun h' => h'.post ⟨l1, e1⟩)
  · exact .inr (h3.pre pg.log)

omit hg in
/-- A step after `t1` that changes neither the signals, the effects, the runs, [[Scheduled]] nor the events. -/
theorem Rm.same {e : Nat} {k : Key V X} {m0 : MS V X R} {l0 : List (BE X)} {t1 t : T V X} {s1 s : BS V X R} (h : Rm e k m0 l0 t1 s1)
    (h1 : s.log = s1.log) (h2 : s.m.d = s1.m.d) (h3 : s.m.effs = s1.m.effs) (h4 : s.m.stk = s1.m.stk) (h5 : s.m.sched = s1.m.sched)
    (hm : (Md t → s.err = none) → (Md t1 → s1.err = none)) : Rm e k m0 l0 t s := by
  refine ⟨by rw [h1]; exact h.log, by rw [h2]; exact h.vs, fun he => ?_⟩
  rw [h1]
  exact (h.held (hm he)).imp (heldX_same h3 h2 (fun hr => by unfold MS.running at hr ⊢; rw [h4]; exact hr) (fun hy => by rw [h5]; exact hy)) id

omit hg in
theorem pcall_all {J : T V X → BS V X R → Prop} {K : T V X → BS V X R → BS V X R → Prop} {Q : BS V X R → Prop}
    (hk : ∀ t st s, run g t st = some s → J t st → K t st s) {p : Pr V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R}
    (h : PCall g p c k) (hp : p.All J K Q) {s : BS V X R} (hr : run g c.1 c.2 = some s) : (k s).All J K Q := by
  induction h with
  | head => exact hp.2 _ (hk _ _ _ hr hp.1)
  | tail hr' _ ih => exact ih (hp.2 _ (hk _ _ _ hr' hp.1)) hr

/-- What is known after a part of a task is known after the task. -/
theorem rt_step {e : Nat} {key : Key V X} {m0 : MS V X R} {l0 : List (BE X)} {t t1 : T V X} {st st1 s1 s : BS V X R} {k : BS V X R → Pr V X R}
    (ht : RT t) (ht1 : RT t1) (hb : Bs g st) (hp : Pre t st) (hc : PCall g (stepB g t st) (t1, st1) k) (h1 : run g t1 st1 = some s1)
    (h2 : (k s1).interp (run g) = some s) (h : Rm e key m0 l0 t1 s1) : Rm e key m0 l0 t s := by
  have hall : (k s1).All (fun t st => Bs g st ∧ Pre t st) (Post g) (Post g t st) :=
    pcall_all (fun _ _ _ hr hj => task_ok hg hr hj.1 hj.2) hc (step_ok hg t st ⟨hb, hp⟩) h1
  -- the last call of a task
  have last : ∀ {a : T V X} {b : BS V X R}, (Md t1 → Md t) → PCall g (perform a b) (t1, st1) k → Rm e key m0 l0 t s := by
    intro a b hm hc
    rw [(pcall_perform g hc).2] at h2
    simp only [interp_done, Option.some.injEq] at h2; subst h2
    exact h.same rfl rfl rfl rfl rfl (fun he hy => he (hm hy))
  -- a call of a destruction or of the search of a boundary, or of a creation
  have no : ∀ {a : T V X} {b : BS V X R} {k' : BS V X R → Pr V X R}, ¬ RT a → PCall g (perform a b) (t1, st1) k' → False := by
    intro a b k' ha hc
    have := (pcall_perform g hc).1; cases this; exact ha ht1
  cases t with
  | invoke | up | handle | tear | kids | destroy | spawn | tasks => exact absurd ht (by simp [RT])
  | run x =>
    rw [step_run] at hc
    split at hc
    · rcases pcall_seqE g hc with ⟨_, hc, _⟩ | ⟨_, _, _, hc⟩
      · exact (no (by simp [RT]) hc).elim
      rcases pcall_seqE g hc with ⟨_, hc, _⟩ | ⟨_, _, _, hc⟩
      · exact (no (by simp [RT]) hc).elim
      split at hc
      · exact absurd hc (pcall_done g)
      · split at hc
        · exact absurd hc (pcall_done g)
        · exact last (fun _ => trivial) hc
    · exact absurd hc (pcall_done g)
  | visits es fs =>
    rw [step_visits] at hc
    cases es with
    | nil => exact absurd hc (pcall_done g)
    | cons x es =>
      dsimp only at hc
      split at hc
      · split at hc
        · rcases pcall_seqE g hc with ⟨k', hc', hk⟩ | ⟨_, _, _, hc⟩
          · have hk' := (pcall_perform g hc').2; subst hk'; subst hk
            simp only [all_seqE, all_done, all_perform] at hall
            rw [interp_seqE, interp_done, seqO_some] at h2
            rcases h2 with ⟨h2, h3⟩ | ⟨a, h2, h3, h4⟩
            · cases h2
              exact ⟨h.log, h.vs, fun he => absurd (he trivial) h3⟩
            · cases h2
              rw [interp_perform] at h4
              obtain ⟨pg, _, hh⟩ := task_ok hg h4 (hall.2 h3).1.1 trivial
              exact h.next pg (fun he => .inr ⟨fun _ => h3, _, (hh (he trivial)).2 []⟩)
          · exact last (fun _ => trivial) hc
        · exact last (fun _ => trivial) hc
      · exact last (fun _ => trivial) hc
  | round =>
    rw [step_round] at hc
    dsimp only at hc
    rcases pcall_seqE g hc with ⟨k', hc', hk⟩ | ⟨_, _, _, hc⟩
    · have hk' := (pcall_perform g hc').2; subst hk'; subst hk
      have ht1' := (pcall_perform g hc').1; cases ht1'
      simp only [all_seqE, all_done] at hall
      rw [interp_seqE, interp_done, seqO_some] at h2
      rcases h2 with ⟨h2, h3⟩ | ⟨a, h2, h3, h4⟩
      · cases h2
        exact ⟨h.log, h.vs, fun he => absurd (he trivial) h3⟩
      · cases h2
        have hall := hall.2 h3
        split at h4
        · rename_i h5
          rw [ite_eq_left h5] at hall
          rw [interp_perform] at h4
          obtain ⟨pg, _, hh⟩ := task_ok hg h4 hall.1.1 trivial
          exact h.next pg (fun he => .inr ⟨fun _ => h3, _, (hh (he trivial)).2 []⟩)
        · simp only [interp_done, Option.some.injEq] at h4; subst h4
          refine ⟨h.log, h.vs, fun _ => ?_⟩
          refine (h.held (fun _ => h3)).imp (heldX_same (a := s1.m) rfl rfl id (fun hy => ?_)) id
          rcases hy with hy | hy
          · exact .inl (List.mem_append_right _ hy)
          · exact .inr hy
    · split at hc
      · exact last (fun _ => trivial) hc
      · exact absurd hc (pcall_done g)
  | flush =>
    rw [step_flush] at hc
    dsimp only at hc
    have loop : ∀ {s0 : BS V X R}, PCall g ((perform .round s0).bind (fun s =>
        if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) (t1, st1) k → Rm e key m0 l0 .flush s := by
      intro s0 hc
      rcases pcall_bind g hc with ⟨k', hc', hk⟩ | ⟨s2, _, hc⟩
      · have hk' := (pcall_perform g hc').2; subst hk'; subst hk
        have ht1' := (pcall_perform g hc').1; cases ht1'
        simp only [Pr.bind] at hall h2
        cases he : s1.err with
        | some x =>
          simp only [he, Option.isSome_some, ↓reduceIte, interp_done, Option.some.injEq] at h2; subst h2
          obtain ⟨l1, e1⟩ := h.log
          refine ⟨⟨l1 ++ [.dropped], by show s1.log ++ [.dropped] = _; rw [e1, List.append_assoc]⟩, h.vs, fun _ => .inr ⟨l1 ++ [.dropped], ?_, .inr (by simp)⟩⟩
          show s1.log ++ [.dropped] = _; rw [e1, List.append_assoc]
        | none =>
          simp only [he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, interp_perform, all_perform] at h2 hall
          have q : Sm g [] [] s1.m s1.log s.m s.log := task_ok hg h2 hall.1.1 trivial
          exact h.next q.pg (fun _ => .inr ⟨fun _ => he, _, q.held []⟩)
      · split at hc
        · exact absurd hc (pcall_done g)
        · have e1 := (pcall_perform g hc).1; cases e1
          exact last (fun h => h) hc
    split at hc
    · exact absurd hc (pcall_done g)
    split at hc
    · split at hc
      · exact absurd hc (pcall_done g)
      · rcases pcall_bind g hc with ⟨_, hc, _⟩ | ⟨_, _, hc⟩
        · exact (no (by simp [RT]) hc).elim
        · split at hc
          · exact absurd hc (pcall_done g)
          · exact loop hc
    · exact loop hc
  | sync =>
    rw [step_sync] at hc
    rcases pcall_seqE g hc with ⟨_, hc, _⟩ | ⟨_, _, _, hc⟩
    · exact (no (by simp [RT]) hc).elim
    split at hc
    · exact absurd hc (pcall_done g)
    rcases pcall_bind g hc with ⟨k', hc', hk⟩ | ⟨_, _, hc⟩
    · have hk' := (pcall_perform g hc').2; subst hk'; subst hk
      have ht1' := (pcall_perform g hc').1; cases ht1'
      simp only [Pr.bind] at hall h2
      have hE : Rm e key m0 l0 .sync (endBatch s1) := by
        unfold endBatch; split
        · exact h.same rfl rfl rfl rfl rfl (fun _ hy => hy.elim)
        · exact h.same rfl rfl rfl rfl rfl (fun _ hy => hy.elim)
      simp only [all_seqE, all_done, all_perform] at hall
      rw [interp_seqE, interp_done, seqO_some] at h2
      rcases h2 with ⟨h2, h3⟩ | ⟨a, h2, h3, h4⟩
      · cases h2; exact hE
      · cases h2
        rw [interp_perform] at h4
        have q : Sm g [] [] (endBatch s1).m (endBatch s1).log s.m s.log := task_ok hg h4 (hall.2 h3).1.1 trivial
        exact hE.next q.pg (fun _ => .inr ⟨fun hy => hy.elim, _, q.held []⟩)
    · rcases pcall_seqE g hc with ⟨_, hc, _⟩ | ⟨_, _, _, hc⟩
      · exact absurd hc (pcall_done g)
      · have e1 := (pcall_perform g hc).1; cases e1
        exact last (fun h => h) hc
  | exec p =>
    have ex : ∀ {a : BP V X} {b : BS V X R}, PCall g (perform (.exec a) b) (t1, st1) k → Rm e key m0 l0 (.exec p) s := by
      intro a b hc
      exact last (fun h => by have := (pcall_perform g hc).1; cases this; exact h) hc
    cases p with
    | ret td tx =>
      exfalso
      rw [step_ret] at hc
      repeat' split at hc
      all_goals first | exact absurd hc (pcall_done g) | exact no (by simp [RT]) hc
    | throw x =>
      exfalso
      rw [step_throw] at hc
      repeat' split at hc
      all_goals first | exact absurd hc (pcall_done g) | exact no (by simp [RT]) hc
    | read s k => exact ex (by rw [step_read] at hc; exact hc)
    | readU s k => exact ex (by rw [step_readU] at hc; exact hc)
    | write i v next => exact ex (by rw [step_write] at hc; exact hc)
    | assign d v next => exact ex (by rw [step_assign] at hc; exact hc)
    | spawn t k' =>
      rw [step_exec_spawn] at hc
      rcases pcall_bind g hc with ⟨_, hc, _⟩ | ⟨_, _, hc⟩
      · exact (no (by simp [RT]) hc).elim
      · exact ex hc
    | destroy x k' =>
      rw [step_exec_destroy] at hc
      rcases pcall_bind g hc with ⟨_, hc, _⟩ | ⟨_, _, hc⟩
      · exact (no (by simp [RT]) hc).elim
      · exact ex hc
    | flush k' =>
      rw [step_exec_flush] at hc
      rcases pcall_bind g hc with ⟨k2, hc', hk⟩ | ⟨_, _, hc⟩
      · have hk' := (pcall_perform g hc').2; subst hk'; subst hk
        have ht1' := (pcall_perform g hc').1; cases ht1'
        simp only [Pr.bind, interp_perform, all_perform] at hall h2
        obtain ⟨pg, hh, _⟩ := task_ok hg h2 hall.1.1 hall.1.2
        have hE : Rm e key m0 l0 .sync (s1.throwing none) := h.same rfl rfl rfl rfl rfl (fun _ hy => hy.elim)
        exact hE.next pg (fun _ => .inr ⟨fun hy => hy.elim, _, hh []⟩)
      · exact ex hc

/-- What is known at the end of a function that a flush runs is known at the end of the flush. -/
theorem rt_path {e : Nat} {key : Key V X} {m0 : MS V X R} {l0 : List (BE X)} {c c' : T V X × BS V X R}
    (hp : Path g (fun a b => RT a ∧ RT b) c c') (hj : Bs g c.2 ∧ Pre c.1 c.2) {s1 s : BS V X R} (h1 : run g c'.1 c'.2 = some s1)
    (h2 : run g c.1 c.2 = some s) (h : Rm e key m0 l0 c'.1 s1) : Rm e key m0 l0 c.1 s := by
  induction hp generalizing s with
  | refl => rw [h1] at h2; cases h2; exact h
  | @step a b c ha hd hbc ih =>
    obtain ⟨k, hk⟩ := hd
    have hj' := pcall_pre g (fun _ _ _ hr hj => task_ok hg hr hj.1 hj.2) hk (step_ok hg a.1 a.2 hj)
    cases hr : run g b.1 b.2 with
    | none => rw [run_eq, pcall_none g hk hr] at h2; cases h2
    | some s' =>
      have := ih hj' h1 hr h
      rw [run_eq, pcall_run g hk hr] at h2
      exact rt_step hg ha.1 ha.2 hj.1 hj.2 hk hr h2 this

/-- **A change that another effect makes during a flush** (req reactivity.inv.error-containment, req
  reactivity.error.effect-no-boundary-ends-flush): the counterpart of `reruns` for a write inside a flush. A
  flush comes to the function of an effect (`hp`; also in a nested `flushSync()`), which writes source `i` and
  changes it. Effect `e` is live and not running; its last run, however it ended, read `i` or a derived that
  depends on it, and `e` can be out of date and not scheduled, for example by its own writes. If the flush
  returns, then after the write `e` has run, or is destroyed, or the dependency is a derived that, brought up to
  date, still has the value that the run read. (Or a batch was dropped: a nested flush ended with an
  exception that its caller caught, `Seen`.) -/
theorem write_in_flush {st0 st1 s : BS V X R} {h : How} {fuel : Nat} {i : Nat} {v : V} {next : BP V X} (hi : Idle g st0)
    (hp : Path g (fun a b => RT a ∧ RT b) (h.task, h.start st0) (.exec (.write i v next), st1))
    (hc : g.x.srcEquals i v (st1.m.d.sval i) = false) {e : Nat} {r : ER V X} (hr : st1.m.effs e = some r) (hd : r.dead = false)
    (hrun : st1.m.running e = false) {dp : Dep (Except X V)} (hdp : dp ∈ r.deps) (hre : reachB st1.m.d (.src i) dp.sig = true)
    (h3 : runOp g fuel (.flush h) st0 = some (s, .returned)) :
    s.m.dead e = true ∨ Seen st1.log s.log e ∨ (dp.sig ≠ .src i ∧ fresh s.m.d dp.sig ∧ s.m.d.cur dp.sig = dp.val) := by
  obtain ⟨i3, _⟩ := op_ok hg hi h3
  obtain ⟨s', h4, h5, h6⟩ := runOp_flush' h3
  have he : s'.err = none := by
    cases he : s'.err with
    | none => rfl
    | some x => rw [he] at h6; cases h <;> cases h6
  have hb0 := start_bs hi.bs h
  have hj0 : Bs g (h.start st0) ∧ Pre (h.task : T V X) (h.start st0) := ⟨hb0, by cases h <;> trivial⟩
  obtain ⟨hb1, hp1⟩ : Bs g st1 ∧ Pre (.exec (.write i v next)) st1 := path_pre g (fun t st => step_ok hg t st) hp hj0
  obtain ⟨w1, w2, w3⟩ := write_schedules hg hb1.good hb1.vi (tracksTop g.mg st1.m) hc hr hd hrun hdp hre
  have hsch : s'.m.sched = [] := flush_empty hg h4 h.task_cases hb0 he
  let w : BS V X R := st1.up (fun m => wr g.mg (tracksTop g.mg m) m i v)
  have hex : run g (.exec (.write i v next)) st1 = run g (.exec next) w := by rw [run_eq, step_write, interp_perform]
  have hjw : Bs g w ∧ Pre (.exec next) w := (step_ok hg (.exec (.write i v next)) st1 ⟨hb1, hp1⟩).1
  cases h7 : run g (.exec (.write i v next)) st1 with
  | none => have h4 : run g (h.task : T V X) (h.start st0) = some s' := h4
            have := path_none g hp h7; rw [h4] at this; cases this
  | some s1 =>
    have h8 := h7; rw [hex] at h8
    obtain ⟨pg, hh, _⟩ := task_ok hg h8 hjw.1 hjw.2
    have r0 : Rm e (keyOf r) w.m w.log (.exec next) w := ⟨⟨[], by simp⟩, ver_self hg hjw.1.good, fun _ => .inl w2⟩
    have r1 : Rm e (keyOf r) w.m w.log (.exec (.write i v next)) s1 := r0.next pg (fun _ => .inr ⟨fun hy => hy.elim, _, hh []⟩)
    have r2 := rt_path hg hp hj0 h7 h4 r1
    have hs : s.m.effs = s'.m.effs ∧ s.m.d = s'.m.d ∧ s.log = s'.log := by rw [h5]; exact ⟨rfl, rfl, rfl⟩
    rcases r2.held (fun _ => he) with ⟨r', a1, a2⟩ | a1
    · rcases a2 with a2 | ⟨a2, _, a3⟩
      · exact .inl (by unfold MS.dead; rw [hs.1, a1]; exact a2)
      · have hdf : s'.m.dirtyB e = false := by
          cases hdf : s'.m.dirtyB e with
          | false => rfl
          | true => rcases a3 hdf with h | h
                    · rw [hsch] at h; cases h
                    · cases h
        rw [dirtyB_false_iff a1] at hdf
        have hdeps : r'.deps = r.deps := congrArg (·.1) a2
        obtain ⟨b1, b2⟩ := hdf.2.2 dp (by rw [hdeps]; exact hdp)
        refine .inr (.inr ⟨fun hsrc => ?_, by rw [hs.2.1]; exact b2, ?_⟩)
        · have b3 := w3 hsrc
          have b4 : (wr g.mg (tracksTop g.mg st1.m) st1.m i v).d.curVer (.src i) ≤ s'.m.d.curVer (.src i) := by
            have hvs : VerStep (wr g.mg (tracksTop g.mg st1.m) st1.m i v).d s'.m.d := r2.vs
            by_cases hc : s'.m.d.curVer (.src i) = (wr g.mg (tracksTop g.mg st1.m) st1.m i v).d.curVer (.src i)
            · exact Nat.le_of_eq hc.symm
            · exact Nat.le_trans (hvs.srcLe _) (Nat.le_of_lt (hvs.verFresh _ hc))
          rw [hsrc] at b1; omega
        · exact (i3.bs.vi.1 e r' (by rw [hs.1]; exact a1) dp (by rw [hdeps]; exact hdp)).2 (by rw [hs.2.1]; exact b1)
    · exact .inr (.inl (by rw [hs.2.2]; exact a1))
end

end SvelteReactivity.Pkg07Reactivity04
