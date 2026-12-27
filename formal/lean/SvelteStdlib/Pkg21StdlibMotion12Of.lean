/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: `Spring.of` and `Tween.of` on the reactivity machine (lib.motion.spring.of,
  lib.motion.spring.of-options, lib.motion.tween.of): what the call does, for every function `fn`; that the effect sets the target again
  when a signal that `fn` read changes; and that it ends with the effect that was active.
  Clause references: sec-spring-of, sec-tween-of, sec-spring-set, sec-tween-set, sec-createeffect, sec-runeffect, sec-destroyeffect.
-/
import SvelteStdlib.Pkg21StdlibMotion12Reqs

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

variable {H : Host}

/-! ### The effect of `of`, for both classes -/

/-- What the function of an effect that `of` creates does with the value of `fn()`: `set` of an object of either class. `Done v a b`: a `set` with
    the value `v` in the state `a` leads to the state `b`. (sec-spring-of step 3, sec-tween-of step 3) -/
structure Setter where
  set : Val → Prog MV
  Done : Val → St MV → St MV → Prop
  ok : ∀ {n : Nat} {v : Val} {st st' : St MV} {r : Out MV}, NoInspect st → go cfg n (.exec (set v)) st = (st', .ok r) → Done v st st' ∧ Acc st st'
  sval : ∀ {v : Val} {a a' b : St MV}, Done v a b → b.sval = a'.sval → Done v a a'

/-- The effect of `Spring.of`. (sec-spring-of) -/
def setterS (H : Host) (S : SRef) (hS : S.Apart) : Setter where
  set v := springSet H false S v .undef
  Done v a b := SpringSetDone H S v .undef a b
  ok hn h := ⟨(springSet_ok hS hn h).2.1, (springSet_ok hS hn h).2.2.2⟩
  sval h e := ⟨e ▸ h.tgt, e ▸ h.cur, e ▸ h.priv, e ▸ h.rest⟩

/-- The effect of `Tween.of`. (sec-tween-of) -/
def setterT (H : Host) (T : TRef) (hT : T.Apart) : Setter where
  set v := tweenSet H false T v []
  Done v a b := TweenSetDone H T v [] a b
  ok hn h := ⟨(tweenSet_ok hT hn h).2.1, (tweenSet_ok hT hn h).2.2.2⟩
  sval h e := ⟨e ▸ h.tgt, e ▸ h.cur, e ▸ h.priv, e ▸ h.rest⟩

/-- The function of the effect. (sec-spring-of step 3, sec-tween-of step 3) -/
def Setter.fn (X : Setter) (fn : Prog MV) : Prog MV := fn.bind fun v => X.set v.val

theorem springOfFn_eq (fn : Prog MV) (S : SRef) (hS : S.Apart) : springOfFn H fn S = (setterS H S hS).fn fn := rfl
theorem tweenOfFn_eq (fn : Prog MV) (T : TRef) (hT : T.Apart) : tweenOfFn H fn T = (setterT H T hT).fn fn := rfl

/-- One complete run of the effect `c` from the state `a` to the state `s`: `fn` is called and returns `v`, and `set` is called with it. -/
def SetRun (X : Setter) (fn : Prog MV) (c : Nat) (v : Val) (a s : St MV) : Prop :=
  ∃ n m w s1, Arrives cfg n fn (beginE c a) m (.ret w) s1 ∧ w.val = v ∧ X.Done v s1 s

/-- **Every run of the effect that does not throw calls `fn`, and then `set` with what it returned.** (sec-spring-of step 3) -/
theorem set_run {X : Setter} {fn : Prog MV} {c n : Nat} {fl : Bool} {a s : St MV} {o : Out MV} (hd : (a.effs c).dead = false)
    (hf : fl = true ∨ fresh (a.effs c) = true) (hfn : (a.effs c).fn = X.fn fn)
    (hq : ∀ b, Later cfg a b → NoInspect b) (h : go cfg (n + 1) (.runE fl c) a = (s, .ok o)) : ∃ v, SetRun X fn c v a s := by
  rw [runE_eq hd hf, hfn] at h
  generalize hg : go cfg n (.exec (X.fn fn)) (beginE c a) = r at h
  obtain ⟨q, x | o'⟩ := r
  · cases h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨m, w, s1, _, ha, hg'⟩ := bind_ok n hg
    have hl : Later cfg a s1 := (Later.step .refl (step_any (.beginE (fl := fl) c hf hd))).trans ha.steps.later
    have shq := go_shape cfg n (.exec (X.fn fn)) (beginE c a)
    rw [hg] at shq
    obtain ⟨G, rest, g1, g2, _⟩ := shq.cons (F := { id := a.nr, rx := .eff c, ae := some c, start := a.wv }) (rest := a.runs) rfl
    simp only [Run.key, Prod.mk.injEq] at g2
    refine ⟨w.val, n, m, w, s1, ha, rfl, X.sval (X.ok (hq _ hl) hg').1 ?_⟩
    rw [← h.1]; exact (endE_deps g1 g2.2.1).2.1.symm

/-- A program without `$inspect` had none before. -/
theorem quiet_before {a b : St MV} (m : Later cfg a b) (h : NoInspect b) : NoInspect a := by
  intro x hx
  rw [← (later_eff m hx).2.1]
  exact h x (Nat.lt_of_lt_of_le hx (later_ne m))
where
  later_ne {a b : St MV} (m : Later cfg a b) : a.ne ≤ b.ne := by
    induction m with
    | refl => exact Nat.le_refl _
    | step _ s ih => exact Nat.le_trans ih (Steps.snoc .refl s).kind.1
    | out _ _ ih => exact ih
    | abandon _ ih => exact ih

/-- **In every state of any program (`last_run`), the target was last set by a complete run of the effect**: `c` is an effect of `of` that has run and whose
    last run did not throw. `a`, `s`: before and after that run; no run of `c` has started since. -/
theorem of_last {st : St MV} {c : Nat} (h : Ran c st) (hn : NoInspect st) {X : Setter} {fn : Prog MV} (hfn : (st.effs c).fn = X.fn fn)
    (hc : c < st.ne) (hb : (st.effs c).begun = true) (hl : (st.effs c).lost = false) :
    ∃ v a s, SetRun X fn c v a s ∧ Later cfg s st ∧ ∃ l, st.log = s.log ++ l ∧ ∀ r, .start r (.eff c) ∉ l := by
  obtain ⟨a, s, L⟩ := h.2.2 hc hb hl
  obtain ⟨n, fl, o, hfl, g⟩ := L.ran
  have hs : Later cfg a s := by have := (go_steps cfg (n + 1) (.runE fl c) a).later; rw [g] at this; exact this
  have hq := quiet_before (hs.trans L.later) hn
  have hk : go cfg n (.exec (X.fn fn)) (beginE c a) = go cfg n (.exec (a.effs c).fn) (beginE c a) := by rw [← L.fn, hfn]
  -- the states of the run come before `st`
  rw [runE_eq L.live hfl, ← hk] at g
  generalize hg : go cfg n (.exec (X.fn fn)) (beginE c a) = r at g
  obtain ⟨q, x | o'⟩ := r
  · cases g
  · simp only [Prod.mk.injEq] at g
    obtain ⟨m, w, s1, _, ha, hg'⟩ := bind_ok n hg
    have hl1 : Later cfg (beginE c a) s1 := ha.steps.later
    have hl2 : Later cfg s1 q := by have := (go_steps cfg m (.exec (X.set w.val)) s1).later; rw [hg'] at this; exact this
    have shq := go_shape cfg n (.exec (X.fn fn)) (beginE c a)
    rw [hg] at shq
    obtain ⟨G, rest, g1, g2, _⟩ := shq.cons (F := { id := a.nr, rx := .eff c, ae := some c, start := a.wv }) (rest := a.runs) rfl
    simp only [Run.key, Prod.mk.injEq] at g2
    have hq1 : NoInspect s1 := by
      refine quiet_before (hl2.trans ?_) hn
      have : Later cfg q s := by
        rw [← g.1]
        have k := endE_later (q := q)
        exact k
      exact this.trans L.later
    exact ⟨w.val, a, s, ⟨n, m, w, s1, ha, rfl, X.sval (X.ok hq1 hg').1 (by rw [← g.1]; exact (endE_deps g1 g2.2.1).2.1.symm)⟩, L.later, L.after⟩
where
  endE_later {q : St MV} : Later cfg q (endE q) := .step .refl .endE

/-- **A flush sets the target to the value that `fn()` has now** (lib.motion.spring.of, lib.motion.tween.of): `fn` returns any function `f` of the
    values of the sources `is`. In every program, after every flush that completes, the last `set` of the effect was with the value
    of `f` for the current values of the sources, unless the effect was destroyed or its last run threw. -/
theorem of_current {st0 st : St MV} (h : Reach H st0) {n : Nat} {o : Out MV} (hf : go cfg n .flush st0 = (st, .ok o)) (hn : NoInspect st) {X : Setter}
    {is : List Nat} {f : List MV → MV} {c : Nat} (hfn : (st.effs c).fn = X.fn (readAll false is fun vs => .ret (f vs)))
    (hd : (st.effs c).dead = false) (hb : (st.effs c).begun = true) (hl : (st.effs c).lost = false) :
    ∃ s1 s, X.Done (f (is.map st.sval)).val s1 s ∧ Later cfg s st ∧ ∃ l, st.log = s.log ++ l ∧ ∀ r, .start r (.eff c) ∉ l := by
  have R := ran_go (c := c) n .flush st0 (last_run h c)
  rw [hf] at R
  obtain ⟨h1, _, h3⟩ := R
  have hc := live_lt h1 hd
  obtain ⟨a, s, L⟩ := h3 hc hb hl
  obtain ⟨n', fl, o', hfl, g⟩ := L.ran
  have hfn' : (a.effs c).fn = readAll false is fun vs => X.set (f vs).val := by
    rw [← L.fn, hfn]; exact readAll_bind _ _ _
  have hs : Later cfg a s := by have := (go_steps cfg (n' + 1) (.runE fl c) a).later; rw [g] at this; exact this
  have hqa := quiet_before (hs.trans L.later) hn
  have hq0 : NoInspect (recordAll false is (beginE c a)) := by
    refine (recordAll_mem false is (beginE c a)).quiet (hqa.of rfl (fun x => ?_))
    exact fset_same_fields (·.kind) a.effs c { a.effs c with status := .clean, begun := true, lost := false } rfl x
  obtain ⟨m, q, o1, k1, k2, k3, _⟩ := run_reads L.live hfl (by rw [hfn']) g (fun m q o hg => (X.ok hq0 hg).2)
  have rc := read_current (reach_inv h) (reach_nil h) hf hd (hn c hc) hl L k2
  refine ⟨recordAll false is (beginE c a), s, ?_, L.later, L.after⟩
  rw [← rc]
  exact X.sval (X.ok hq0 k1).1 k3.symm

/-- **The effect sets the target again whenever a signal that `fn` read changes** (lib.motion.spring.of, lib.motion.tween.of), for every function
    `fn`: `st0` is any state that a program reaches, in which the source `i` is among the dependencies of the effect `c`; the actions `as` change its
    value; and the flush after them completes. Then a run of the effect that ended after `st0` has called `fn` again and has called `set` with
    the new value, unless the effect was destroyed or a run of it threw. -/
theorem of_reruns {st0 st : St MV} (h : Reach H st0) {n0 n : Nat} {as : List Act} {o : Out MV} (hf : go cfg n .flush (acts H n0 as st0) = (st, .ok o))
    (hn : NoInspect st) {X : Setter} {fn : Prog MV} {c i : Nat} (hfn : (st0.effs c).fn = X.fn fn) (hd0 : (st0.effs c).dead = false)
    (hb : (st0.effs c).begun = true) (hl0 : (st0.effs c).lost = false) (hi : i < st0.ns) (hdep : hasSig (st0.effs c).deps (.src i) = true)
    (hv : (acts H n0 as st0).sval i ≠ st0.sval i) (hl : (st.effs c).lost = false) :
    (∃ v a s l, SetRun X fn c v a s ∧ Later cfg s st ∧ s.log = st0.log ++ l ∧ l ≠ []) ∨ (st.effs c).dead = true ∨ Ev.fail c ∈ st.log.drop st0.log.length := by
  have hI := reach_inv h
  have hlt := live_lt hI hd0
  have hr1 := reach_acts n0 as h
  have hla := acts_later H n0 as st0
  have hlb : Later cfg (acts H n0 as st0) st := by
    have := (go_steps cfg n .flush (acts H n0 as st0)).later; rw [hf] at this; exact this
  obtain ⟨k1, k2, _, k3⟩ := later_eff (hla.trans hlb) hlt
  have hk : (st0.effs c).kind ≠ .eager := quiet_before (hla.trans hlb) hn c hlt
  obtain ⟨l, e, w⟩ := changed_reruns hI hi hd0 hk hl0 (last_run h c).2.1 hdep hla hv (reach_nil hr1) hf
  rcases w with ⟨r, w⟩ | w | w
  · left
    have hr2 := ran_go (c := c) n .flush _ (last_run hr1 c)
    rw [hf] at hr2
    have hlt' := Nat.lt_of_lt_of_le hlt (quiet_before.later_ne (hla.trans hlb))
    obtain ⟨v, a, s, h1, h2, l', e', hls⟩ := of_last hr2 hn (X := X) (fn := fn) (k1.trans hfn) hlt' (k3 hb) hl
    have e' : st.log = s.log ++ l' := e'
    rw [e] at e'
    rcases List.append_eq_append_iff.mp e' with ⟨x, x1, x2⟩ | ⟨x, _, x2⟩
    · refine ⟨v, a, s, x, h1, h2, x1, fun hx => ?_⟩
      subst hx
      exact hls r (by rw [← List.nil_append l', ← x2]; exact w)
    · exact absurd (by rw [x2]; exact List.mem_append_right _ w) (hls r)
  · exact .inr (.inl w)
  · right; right; rw [e]; simpa using w

/-- **The effect of `of` ends with the effect that was active when `of` was called** (lib.motion.spring.of, lib.motion.tween.of; sec-spring-of): when the
    effect `p`, its parent or any effect above it, is destroyed, no run of the effect `c` ever starts again, so it never calls `fn` or `set`. -/
theorem of_ends {st b : St MV} (h : Reach H st) {p k c : Nat} (hu : Under st p k c) (hk : k ≤ st.ne) (hc : c < st.ne) (n : Nat)
    (m : Later cfg (act H n st (.destroy p)) b) :
    (b.effs c).dead = true ∧ ∃ l, b.log = (act H n st (.destroy p)).log ++ l ∧ ∀ r, .start r (.eff c) ∉ l := by
  have hr := (last_run h c).2.1
  exact dead_never_runs m hc (kill_under hr (.inl ⟨hu, hk⟩)) hr

/-! ### The call -/

theorem shape_ae {a b : St MV} (h : Shape a b) : b.ae = a.ae := by
  unfold St.ae
  cases hr : a.runs with
  | nil => rw [h.nil hr]
  | cons F rest =>
    obtain ⟨G, r', g, k, _⟩ := h.cons hr
    simp only [Run.key, Prod.mk.injEq] at k
    rw [g]; exact k.2.2.1

/-- **CreateEffect with the kind `render`** (sec-createeffect), if the program goes on after it: the effect `st.ne`, whose parent is ActiveEffect,
    has made its first run, before the program goes on. -/
theorem mkEff_ok {n : Nat} {F : Prog MV} {k : Nat → Prog MV} {st st' : St MV} {o : Out MV}
    (h : go cfg n (.exec (.mkEff .render F fun r => match r with | .ok e => k e | .error x => .throw x)) st = (st', .ok o)) :
    ∃ m s, go cfg (m + 1) (.runE false st.ne) (newEff .render F st) = (s, .ok .unit) ∧
      go cfg (m + 2) (.exec (k st.ne)) (attach st.ne s) = (st', .ok o) := by
  match n with
  | 0 => cases h
  | 1 => cases h
  | 2 =>
    exfalso
    by_cases hm : mayCreate st = true
    · have : go cfg 1 (.mk .render F) st = (kill true st.ne (newEff .render F st), .error .overflow) := by
        show body cfg _ _ _ = _
        simp only [body, hm, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
      rw [exec_step (p' := .throw .overflow) (st' := kill true st.ne (newEff .render F st)) (by simp only [next, this, asEff])] at h
      cases h
    · have : go cfg 1 (.mk .render F) st = (st, .error .noEffectHere) := by
        show body cfg _ _ _ = _
        simp only [body, hm, Bool.not_false, ite_true]
      rw [exec_step (p' := .throw .noEffectHere) (st' := st) (by simp only [next, this, asEff])] at h
      cases h
  | m + 3 =>
    by_cases hm : mayCreate st = true
    · have e : go cfg (m + 2) (.mk .render F) st = (match (go cfg (m + 1) (.runE false st.ne) (newEff .render F st)).2 with
          | .ok _ => (attach st.ne (go cfg (m + 1) (.runE false st.ne) (newEff .render F st)).1, .ok (.eff st.ne))
          | .error x => (kill true st.ne (go cfg (m + 1) (.runE false st.ne) (newEff .render F st)).1, .error x)) := by
        show body cfg _ _ _ = _
        simp only [body, hm, Bool.not_true, Bool.false_eq_true, ite_false]; rw [ite_eq_right (show ¬ EKind.render = EKind.user from nofun)]
        generalize go cfg (m + 1) (.runE false st.ne) (newEff .render F st) = q
        obtain ⟨_, _ | _⟩ := q <;> rfl
      have hf : fresh ((newEff .render F st).effs st.ne) = true := by simp [newEff, fset_same, fresh]
      have hd : ((newEff .render F st).effs st.ne).dead = false := by simp [newEff, fset_same]
      generalize hq : go cfg (m + 1) (.runE false st.ne) (newEff .render F st) = q at e
      obtain ⟨s, x | o'⟩ := q
      · rw [exec_step (p' := .throw x) (st' := kill true st.ne s) (by simp only [next, e, asEff])] at h
        cases h
      · rw [exec_step (p' := k st.ne) (st' := attach st.ne s) (by simp only [next, e, asEff])] at h
        refine ⟨m, s, ?_, h⟩
        have hq' := hq
        rw [runE_eq hd (.inr hf)] at hq'
        generalize go cfg m (.exec ((newEff .render F st).effs st.ne).fn) (beginE st.ne (newEff .render F st)) = q at hq'
        obtain ⟨q1, y | y⟩ := q
        · cases hq'
        · simp only [Prod.mk.injEq] at hq'
          rw [hq, hq'.2]
    · exfalso
      have : go cfg (m + 2) (.mk .render F) st = (st, .error .noEffectHere) := by
        show body cfg _ _ _ = _
        simp only [body, hm, Bool.not_false, ite_true]
      rw [exec_step (p' := .throw .noEffectHere) (st' := st) (by simp only [next, this, asEff])] at h
      cases h

/-- The first run of an effect that `of` creates. -/
theorem first_run {X : Setter} {fn : Prog MV} {m : Nat} {st s b : St MV} {o : Out MV}
    (h : go cfg (m + 1) (.runE false st.ne) (newEff .render (X.fn fn) st) = (s, .ok o)) (hl : Later cfg s b) (hn : NoInspect b) :
    (∃ v, SetRun X fn st.ne v (newEff .render (X.fn fn) st) s) ∧ (s.effs st.ne).fn = X.fn fn ∧ (s.effs st.ne).parent = st.ae ∧
      (s.effs st.ne).kind = .render ∧ st.ne < s.ne := by
  have hd : ((newEff .render (X.fn fn) st).effs st.ne).dead = false := by simp [newEff, fset_same]
  have hf : fresh ((newEff .render (X.fn fn) st).effs st.ne) = true := by simp [newEff, fset_same, fresh]
  have hfn : ((newEff .render (X.fn fn) st).effs st.ne).fn = X.fn fn := by simp [newEff, fset_same]
  have hs : Later cfg (newEff .render (X.fn fn) st) s := by
    have := (go_steps cfg (m + 1) (.runE false st.ne) (newEff .render (X.fn fn) st)).later; rw [h] at this; exact this
  have hlt : st.ne < (newEff .render (X.fn fn) st).ne := Nat.lt_succ_self _
  obtain ⟨k1, k2, k3, _⟩ := later_eff hs hlt
  refine ⟨?_, k1.trans hfn, k3.trans (by simp [newEff, fset_same]), k2.trans (by simp [newEff, fset_same]),
    Nat.lt_of_lt_of_le hlt (quiet_before.later_ne hs)⟩
  -- the states of the run come before `b`
  have hkeep := h
  rw [runE_eq hd (.inr hf), hfn] at h
  generalize hg : go cfg m (.exec (X.fn fn)) (beginE st.ne (newEff .render (X.fn fn) st)) = r at h
  obtain ⟨q, x | o'⟩ := r
  · cases h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨m', w, s1, _, ha, hg'⟩ := bind_ok m hg
    have shq := go_shape cfg m (.exec (X.fn fn)) (beginE st.ne (newEff .render (X.fn fn) st))
    rw [hg] at shq
    obtain ⟨G, rest, g1, g2, _⟩ := shq.cons (F := { id := st.nr, rx := .eff st.ne, ae := some st.ne, start := st.wv }) (rest := st.runs) rfl
    simp only [Run.key, Prod.mk.injEq] at g2
    have hl2 : Later cfg s1 q := by have := (go_steps cfg m' (.exec (X.set w.val)) s1).later; rw [hg'] at this; exact this
    have hq1 : NoInspect s1 := quiet_before (hl2.trans ((h.1 ▸ of_last.endE_later : Later cfg q s).trans hl)) hn
    exact ⟨w.val, m, m', w, s1, ha, rfl, X.sval (X.ok hq1 hg').1 (by rw [← h.1]; exact (endE_deps g1 g2.2.1).2.1.symm)⟩

/-- A constructor call that goes on: the options were accepted, and the program goes on with the new object. (sec-spring-constructor) -/
theorem newSpring_ok {n : Nat} {v : Val} {o : Pkg21StdlibMotion07.Arg} {f : SRef → Prog MV} {st st' : St MV} {r : Out MV}
    (h : go cfg n (.exec (newSpring v o f)) st = (st', .ok r)) :
    ∃ w m, Pkg21StdlibMotion07.construct (toS v) o = some w ∧ go cfg m (.exec (f (bornS st))) (afterS v w st) = (st', .ok r) := by
  cases hw : Pkg21StdlibMotion07.construct (toS v) o with
  | none =>
    unfold newSpring at h; rw [hw] at h
    cases n <;> cases h
  | some w =>
    refine ⟨w, ?_⟩
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => exfalso; unfold newSpring at h; rw [hw] at h; cases h
    | n + 6 => rw [(newSpring_run hw).1.exec] at h; exact ⟨n, rfl, h⟩

theorem newTween_ok {n : Nat} {v : Val} {o : Pkg21StdlibMotion09.Props} {f : TRef → Prog MV} {st st' : St MV} {r : Out MV}
    (h : go cfg n (.exec (newTween v o f)) st = (st', .ok r)) : ∃ m, go cfg m (.exec (f (bornT st))) (afterT v o st) = (st', .ok r) := by
  match n with
  | 0 | 1 | 2 => cases h
  | n + 3 => rw [newTween_run.1.exec] at h; exact ⟨n, h⟩

/-- What a call of `of` that returns has done, up to the return: `s1` is the state after the first call of `fn`, which returned `v0`; `s2` the state
    after the constructor; the effect `s2.ne` has the active effect as parent and has made its first run, which has called `fn` again and `set`.
    The program goes on from the state `s4`. (sec-spring-of, sec-tween-of) -/
structure OfCall (X : Setter) (fn : Prog MV) (st s1 s2 s4 : St MV) (v0 : MV) : Prop where
  first : ∃ n m, Arrives cfg n fn st m (.ret v0) s1
  run : ∃ v s3, SetRun X fn s2.ne v (newEff .render (X.fn fn) s2) s3 ∧ s4 = attach s2.ne s3
  effect : (s4.effs s2.ne).fn = X.fn fn ∧ (s4.effs s2.ne).parent = s1.ae ∧ (s4.effs s2.ne).kind = .render ∧ s2.ne < s4.ne

theorem of_call {X : Setter} {fn : Prog MV} {m n0 m0 : Nat} {k : Nat → Prog MV} {st s1 s2 st' : St MV} {v0 : MV} {r : Out MV}
    (ha : Arrives cfg n0 fn st m0 (.ret v0) s1) (hae : s2.ae = s1.ae)
    (h : go cfg m (.exec (.mkEff .render (X.fn fn) fun r => match r with | .ok e => k e | .error x => .throw x)) s2 = (st', .ok r))
    (hn : NoInspect st') : ∃ m' s4, OfCall X fn st s1 s2 s4 v0 ∧ go cfg m' (.exec (k s2.ne)) s4 = (st', .ok r) := by
  obtain ⟨m', s3, h1, h2⟩ := mkEff_ok h
  have a1 : Step cfg false s3 (attach s2.ne s3) := .attach s2.ne
  have l2 : Later cfg (attach s2.ne s3) st' := by have := (go_steps cfg (m' + 2) (.exec (k s2.ne)) (attach s2.ne s3)).later; rw [h2] at this; exact this
  obtain ⟨⟨v, hv⟩, e1, e2, e3, e4⟩ := first_run h1 ((Later.step .refl (step_any a1)).trans l2) hn
  obtain ⟨g1, g2, g3, _⟩ := step_eff a1 e4
  exact ⟨m' + 2, attach s2.ne s3, ⟨⟨_, _, ha⟩, ⟨v, s3, hv, rfl⟩, g1.trans e1, g3.trans (e2.trans hae), g2.trans e3,
    Nat.lt_of_lt_of_le e4 (Steps.snoc .refl a1).kind.1⟩, h2⟩

/-- **`Spring.of(fn, options)`** (lib.motion.spring.of, lib.motion.spring.of-options), for every `fn`, every options and every program `f` that goes on
    with the returned object: it is a new `Spring` whose state is the one that the constructor of the class computes from the value of
    `fn()` and the options, [[Current]] and [[Target]] being the value itself; and an effect below the active effect has called `set` with the
    value of `fn()`. -/
theorem spring_of_call {n : Nat} {fn : Prog MV} {o : Pkg21StdlibMotion07.Arg} {f : SRef → Prog MV} {st st' : St MV} {r : Out MV}
    (h : go cfg n (.exec (springOfP H fn o f)) st = (st', .ok r)) (hn : NoInspect st') :
    ∃ v w s1 s4 m, Pkg21StdlibMotion07.construct (toS v.val) o = some w ∧ (bornS s1).Ok (afterS v.val w s1) ∧
      (afterS v.val w s1).sval (bornS s1).cur = .js v.val ∧ (afterS v.val w s1).sval (bornS s1).tgt = .js v.val ∧
      (afterS v.val w s1).sval (bornS s1).priv = .springSlots w ∧ (afterS v.val w s1).sval (bornS s1).k = .js (.num w.k) ∧
      (afterS v.val w s1).sval (bornS s1).c = .js (.num w.c) ∧ (afterS v.val w s1).sval (bornS s1).p = .js (ofS w.p) ∧
      (∃ hS : (bornS s1).Apart, OfCall (setterS H (bornS s1) hS) fn st s1 (afterS v.val w s1) s4 v) ∧
      go cfg m (.exec (f (bornS s1))) s4 = (st', .ok r) := by
  obtain ⟨m1, v, s1, _, ha, h⟩ := bind_ok n h
  obtain ⟨w, m2, hw, h⟩ := newSpring_ok h
  obtain ⟨_, b1, b2, b3, b4, b5, b6, b7, _, _, _, _, _, _, b8⟩ := newSpring_run (n := 0) (f := f) (st := s1) hw
  obtain ⟨m3, s4, h1, h2⟩ := of_call (X := setterS H (bornS s1) b1.toOk.apart) (k := fun _ => f (bornS s1)) ha (shape_ae b8) h hn
  exact ⟨v, w, s1, s4, m3, hw, b1, b2, b3, b4, b5, b6, b7, ⟨_, h1⟩, h2⟩

/-- **`Tween.of(fn, options)`** (lib.motion.tween.of), likewise: the slots of the new object are those that the constructor of the class computes from the
    value of `fn()` and the options. -/
theorem tween_of_call {n : Nat} {fn : Prog MV} {o : Pkg21StdlibMotion09.Props} {f : TRef → Prog MV} {st st' : St MV} {r : Out MV}
    (h : go cfg n (.exec (tweenOfP H fn o f)) st = (st', .ok r)) (hn : NoInspect st') :
    ∃ v s1 s4 m, (bornT s1).Ok (afterT v.val o s1) ∧ (afterT v.val o s1).sval (bornT s1).cur = .js v.val ∧
      (afterT v.val o s1).sval (bornT s1).tgt = .js v.val ∧
      (afterT v.val o s1).sval (bornT s1).priv = .tweenSlots (Pkg21StdlibMotion09.construct v.val o) ∧
      (∃ hT : (bornT s1).Apart, OfCall (setterT H (bornT s1) hT) fn st s1 (afterT v.val o s1) s4 v) ∧
      go cfg m (.exec (f (bornT s1))) s4 = (st', .ok r) := by
  obtain ⟨m1, v, s1, _, ha, h⟩ := bind_ok n h
  obtain ⟨m2, h⟩ := newTween_ok h
  obtain ⟨_, b1, b2, b3, b4, _, _, _, _, _, _, b8⟩ := newTween_run (n := 0) (v := v.val) (o := o) (f := f) (st := s1)
  obtain ⟨m3, s4, h1, h2⟩ := of_call (X := setterT H (bornT s1) b1.apart) (k := fun _ => f (bornT s1)) ha (shape_ae b8) h hn
  exact ⟨v, s1, s4, m3, b1, b2, b3, b4, ⟨_, h1⟩, h2⟩

/-! ### Functions that read sources -/

theorem arrive_throw {n m : Nat} {x : Err MV} {w : MV} {st s : St MV} (h : Arrives cfg n (.throw x) st m (.ret w) s) : False := by
  cases h with
  | step h _ => cases h

theorem arrive_ret {n m : Nat} {v w : MV} {st s : St MV} (h : Arrives cfg n (.ret v) st m (.ret w) s) : w = v ∧ s = st := by
  cases h with
  | here => exact ⟨rfl, rfl⟩
  | step h _ => cases h

/-- What a function that returns `f` of the values of the sources `is` returns. (sec-get) -/
theorem arrive_reads {u : Bool} {f : List MV → MV} : ∀ (is : List Nat) {n m : Nat} {w : MV} {st s : St MV},
    Arrives cfg n (readAll u is fun vs => .ret (f vs)) st m (.ret w) s →
      w = f (is.map st.sval) ∧ s = recordAll u is st ∧ ∀ i ∈ is, i < st.ns
  | [], _, _, _, _, _, h => ⟨(arrive_ret h).1, (arrive_ret h).2, by simp⟩
  | i :: is, n, m, w, st, s, h => by
    have K : ∀ {p1 st1 n}, next cfg (go cfg n) (readAll u (i :: is) fun vs => .ret (f vs)) st = some (p1, st1) →
        Arrives cfg n p1 st1 m (.ret w) s → w = f ((i :: is).map st.sval) ∧ s = recordAll u (i :: is) st ∧ ∀ j ∈ i :: is, j < st.ns := by
      intro p1 st1 n hx ht
      simp only [readAll, rd, next, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨hx1, hx2⟩ := hx
      subst hx1 hx2
      match n with
      | 0 => exact (arrive_throw ht).elim
      | n + 1 =>
        by_cases hi : i < st.ns
        · have hr : go cfg (n + 1) (.get u (.src i)) st = (record u (.src i) st, .ok (.val (st.sval i))) := by
            show body cfg _ _ _ = _
            simp only [body, St.has, hi, decide_true, ite_true]
          rw [hr] at ht
          obtain ⟨a1, a2, a3⟩ := arrive_reads (f := fun vs => f (st.sval i :: vs)) is ht
          have hm := record_mem u (.src i) st
          rw [hm.sval] at a1
          rw [hm.ns] at a3
          exact ⟨a1, a2, fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; exact hi; exact a3 j hj⟩
        · have hr : go cfg (n + 1) (.get u (.src i)) st = (st, .error .missing) := by
            show body cfg _ _ _ = _
            simp only [body, St.has, hi, decide_false, Bool.false_eq_true, ite_false]
          rw [hr] at ht
          exact (arrive_throw ht).elim
    generalize hq : (readAll u (i :: is) fun vs => Prog.ret (f vs)) = q at h
    cases h with
    | here => cases hq
    | step h t => subst hq; exact K h t

theorem taken_self (v : MV) : taken v v = v := by unfold taken; split <;> rfl

/-- The value that an effect of `of` sets in its first run is the one that the constructor got, if `fn` returns a function of the values of
    sources. -/
theorem first_same {X : Setter} {is : List Nat} {f : List MV → MV} {st s1 s2 s4 : St MV} {v0 : MV}
    (h : OfCall X (readAll false is fun vs => .ret (f vs)) st s1 s2 s4 v0) (h2 : ∀ i, i < s1.ns → s2.sval i = s1.sval i) :
    v0 = f (is.map st.sval) ∧ ∃ a, a.sval = s2.sval ∧ X.Done v0.val a s4 := by
  obtain ⟨_, _, h1⟩ := h.first
  obtain ⟨a1, a2, a3⟩ := arrive_reads is h1
  obtain ⟨v, s3, ⟨n, m, w, q, b1, b2, b3⟩, hs⟩ := h.run
  obtain ⟨c1, c2, _⟩ := arrive_reads is b1
  have m1 := recordAll_mem false is st
  have m2 := recordAll_mem false is (beginE s2.ne (newEff .render (X.fn (readAll false is fun vs => .ret (f vs))) s2))
  have hw : w = v0 := by
    rw [c1, a1]
    refine congrArg f (List.map_congr_left fun i hi => ?_)
    show s2.sval i = st.sval i
    rw [h2 i (by rw [a2, m1.ns]; exact a3 i hi), a2, m1.sval]
  refine ⟨a1, q, by rw [c2, m2.sval]; rfl, ?_⟩
  rw [← hw, b2]
  refine X.sval b3 ?_
  rw [hs]; unfold attach; split <;> rfl

/-- **The initial value of `Spring.of(fn, options)` is the value of `fn()`** (lib.motion.spring.of, lib.motion.spring.of-options): `fn` returns any function
    `f` of the values of sources. When the program goes on with the object, in the state `s4`, [[Current]] and [[Target]] are the value of `fn()`
    itself, and [[Stiffness]], [[Damping]] and [[Precision]] are those that the constructor gives for the options. -/
theorem spring_of_initial {n : Nat} {is : List Nat} {f : List MV → MV} {o : Pkg21StdlibMotion07.Arg} {k : SRef → Prog MV} {st st' : St MV} {r : Out MV}
    (h : go cfg n (.exec (springOfP H (readAll false is fun vs => .ret (f vs)) o k)) st = (st', .ok r)) (hn : NoInspect st') :
    ∃ S w s4 m, Pkg21StdlibMotion07.construct (toS (f (is.map st.sval)).val) o = some w ∧ go cfg m (.exec (k S)) s4 = (st', .ok r) ∧
      s4.sval S.cur = .js (f (is.map st.sval)).val ∧ s4.sval S.tgt = .js (f (is.map st.sval)).val ∧
      s4.sval S.k = .js (.num w.k) ∧ s4.sval S.c = .js (.num w.c) ∧ s4.sval S.p = .js (ofS w.p) := by
  obtain ⟨v, w, s1, s4, m, hw, hS, b1, b2, _, b4, b5, b6, ⟨_, hc⟩, hg⟩ := spring_of_call h hn
  obtain ⟨e, a, ha, hD⟩ := first_same hc (newSrcs_facts _ s1).2.2.2.2.2.1
  subst e
  have hD : SpringSetDone H (bornS s1) (f (is.map st.sval)).val .undef a s4 := hD
  refine ⟨bornS s1, w, s4, m, hw, hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD.cur, ha, b1, taken_self]; split <;> rfl
  · rw [hD.tgt, ha, b2, taken_self]
  · rw [hD.rest _ hS.kp.2.1 hS.kp.1 hS.kp.2.2, ha, b4]
  · rw [hD.rest _ hS.cp'.2.1 hS.cp'.1 hS.cp'.2.2, ha, b5]
  · rw [hD.rest _ hS.pp.2.1 hS.pp.1 hS.pp.2.2, ha, b6]

/-- **The initial value of `Tween.of(fn, options)` is the value of `fn()`** (lib.motion.tween.of), and the options are the defaults that the
    constructor of the class stores: later calls of `set` use them. -/
theorem tween_of_initial {n : Nat} {is : List Nat} {f : List MV → MV} {o : Pkg21StdlibMotion09.Props} {k : TRef → Prog MV} {st st' : St MV} {r : Out MV}
    (h : go cfg n (.exec (tweenOfP H (readAll false is fun vs => .ret (f vs)) o k)) st = (st', .ok r)) (hn : NoInspect st') :
    ∃ T s4 m t, go cfg m (.exec (k T)) s4 = (st', .ok r) ∧
      s4.sval T.cur = .js (f (is.map st.sval)).val ∧ s4.sval T.tgt = .js (f (is.map st.sval)).val ∧
      s4.sval T.priv = .tweenSlots (Pkg21StdlibMotion09.set (tweenOf (.tweenSlots (Pkg21StdlibMotion09.construct (f (is.map st.sval)).val o))
        (.js (f (is.map st.sval)).val) (.js (f (is.map st.sval)).val)) t (f (is.map st.sval)).val []) := by
  obtain ⟨v, s1, s4, m, hT, b1, b2, b3, ⟨_, hc⟩, hg⟩ := tween_of_call h hn
  obtain ⟨e, a, ha, hD⟩ := first_same hc (newSrcs_facts _ s1).2.2.2.2.2.1
  subst e
  have hD : TweenSetDone H (bornT s1) (f (is.map st.sval)).val [] a s4 := hD
  refine ⟨bornT s1, s4, m, (a.sval H.clock).time, hg, ?_, ?_, ?_⟩
  · rw [hD.cur, ha, b1, taken_self]; split <;> rfl
  · rw [hD.tgt, ha, b2, taken_self]
  · rw [hD.priv]; unfold tweenAt; rw [ha, b1, b2, b3]

end Pkg21StdlibMotion12
end SvelteStdlib
