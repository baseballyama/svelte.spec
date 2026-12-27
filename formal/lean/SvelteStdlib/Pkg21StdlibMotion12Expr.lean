/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: template expressions that decide what they read, such as
  `{open ? spring.current : 0}` (lib.motion.spring.reactive, lib.motion.tween.reactive), and writes inside `untrack` while a derived is evaluated
  (lib.motion.unsafe-mutation, lib.motion.unsafe-mutation.accessors); and `Spring.of` and `Tween.of` with such a function (lib.motion.spring.of,
  lib.motion.tween.of).
  Clause references: sec-legacy-template-expressions, sec-get, sec-checkmutation, sec-spring-accessors, sec-tween-accessors.
-/
import SvelteStdlib.Pkg21StdlibMotion12Of
import SvelteStdlib.Pkg21StdlibMotion12Server

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

variable {H : Host}

/-! ### Expressions that decide what they read -/

/-- A template expression over sources: every read may depend on the values that were read before it. (sec-legacy-template-expressions) -/
inductive Expr where
  | value (v : MV)
  | read (i : Nat) (k : MV → Expr)

/-- Its value when the sources have the values `o`. -/
def Expr.eval (o : Nat → MV) : Expr → MV
  | .value v => v
  | .read i k => (k (o i)).eval o

/-- The sources that it reads when the sources have the values `o`. -/
def Expr.path (o : Nat → MV) : Expr → List Nat
  | .value _ => []
  | .read i k => i :: (k (o i)).path o

/-- The code that evaluates it and goes on with its value. (sec-get) -/
def Expr.code (u : Bool) (g : MV → Prog MV) : Expr → Prog MV
  | .value v => g v
  | .read i k => rd u i fun v => (k v).code u g

/-- The function of the effect of an expression tag in a component of the mode `m`; `tagFn` is the case in which the reads are fixed.
    (sec-legacy-template-expressions) -/
def exprFn (m : Mode) (t : Expr) : Prog MV := t.code (!m.tracked) fun v => .say v (.ret undef)

theorem code_bind {u : Bool} (g : MV → Prog MV) : ∀ t : Expr, (t.code u .ret).bind g = t.code u g
  | .value _ => rfl
  | .read i k => by
    simp only [Expr.code, rd, Prog.bind, Prog.read.injEq, true_and]
    funext r
    cases r with
    | ok v => exact code_bind g (k v)
    | error x => rfl

/-- The value and the reads depend only on the values that are read. -/
theorem expr_congr {o o' : Nat → MV} : ∀ (t : Expr), (∀ i ∈ t.path o, o i = o' i) → t.eval o = t.eval o' ∧ t.path o = t.path o'
  | .value _, _ => ⟨rfl, rfl⟩
  | .read i k, h => by
    have h0 : o i = o' i := h i List.mem_cons_self
    obtain ⟨h1, h2⟩ := expr_congr (k (o i)) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨?_, ?_⟩
    · show (k (o i)).eval o = (k (o' i)).eval o'
      rw [← h0]; exact h1
    · show i :: (k (o i)).path o = i :: (k (o' i)).path o'
      rw [← h0, h2]

/-- In a given state, the function does what the one does that reads the sources of its path. (sec-get) -/
theorem code_reads {u : Bool} (g : MV → Prog MV) : ∀ (t : Expr) (n : Nat) (st : St MV),
    go cfg n (.exec (t.code u g)) st = go cfg n (.exec (readAll u (t.path st.sval) fun _ => g (t.eval st.sval))) st
  | .value _, _, _ => rfl
  | .read i k, 0, _ => rfl
  | .read i k, 1, _ => rfl
  | .read i k, n + 2, st => by
    by_cases hi : i < st.ns
    · have hm := record_mem u (.src i) st
      show go cfg (n + 2) (.exec (rd u i fun v => (k v).code u g)) st =
        go cfg (n + 2) (.exec (rd u i fun _ => readAll u ((k (st.sval i)).path st.sval) fun _ => g ((k (st.sval i)).eval st.sval))) st
      rw [exec_rd hi, exec_rd hi, code_reads g (k (st.sval i)) (n + 1), hm.sval]
    · have hr : go cfg (n + 1) (.get u (.src i)) st = (st, .error .missing) := by
        show body cfg _ _ _ = _
        simp only [body, St.has, hi, decide_false, Bool.false_eq_true, ite_false]
      have F : ∀ f : MV → Prog MV, go cfg (n + 2) (.exec (rd u i f)) st = (st, .error .missing) := fun f => by
        rw [exec_step (p' := .throw .missing) (st' := st) (by simp only [rd, next, hr, asVal, orThrow])]; rfl
      exact (F _).trans (F _).symm

/-- The text that a complete run of the effect has written. (sec-legacy-template-expressions) -/
theorem expr_run {c n : Nat} {fl : Bool} {m : Mode} {t : Expr} {a s : St MV} {o : Out MV} (hm : m.tracked = true)
    (hd : (a.effs c).dead = false) (hf : fl = true ∨ fresh (a.effs c) = true) (hfn : (a.effs c).fn = exprFn m t)
    (h : go cfg (n + 1) (.runE fl c) a = (s, .ok o)) :
    ReadAt c (t.path a.sval) a s ∧ ∀ x, s.log.foldl (textStep c) x = (some (t.eval a.sval), false) := by
  have E : ∀ m q o, go cfg m (.exec (.say (t.eval a.sval) (.ret undef))) (recordAll false (t.path a.sval) (beginE c a)) = (q, .ok o) →
      q = (recordAll false (t.path a.sval) (beginE c a)).emit (.say (t.eval a.sval)) := by
    intro m q o hg
    match m with
    | 0 => cases hg
    | 1 => cases hg
    | m + 2 =>
      have : go cfg (m + 2) (.exec (.say (t.eval a.sval) (.ret undef))) (recordAll false (t.path a.sval) (beginE c a)) = (_, .ok (.val undef)) :=
        (exec_step rfl).trans (exec_ret m undef _)
      rw [this] at hg; simp only [Prod.mk.injEq] at hg; exact hg.1.symm
  have hfn' : go cfg n (.exec (a.effs c).fn) (beginE c a) =
      go cfg n (.exec (readAll false (t.path a.sval) fun _ => .say (t.eval a.sval) (.ret undef))) (beginE c a) := by
    rw [hfn]; unfold exprFn; rw [hm]; exact code_reads _ t n (beginE c a)
  obtain ⟨m', q, o', g, R, _, g3⟩ := run_reads hd hf hfn' h (fun m q o hg => by rw [E m q o hg]; rfl)
  refine ⟨R, fun x => ?_⟩
  rw [g3, E _ _ _ g]
  simp only [St.emit, List.foldl_append, List.foldl_cons, List.foldl_nil, text_reads]
  simp only [beginE, St.emit, List.foldl_append, List.foldl_cons, List.foldl_nil, textStep, ite_true]

/-- **After a flush that completes, any template expression over sources shows the current values, and depends on what it reads now**
    (lib.motion.spring.reactive, lib.motion.tween.reactive): `tag_shows` for an expression that decides what it reads. -/
theorem expr_shows {st0 st : St MV} (h : Reach H st0) {n : Nat} {o : Out MV} (hf : go cfg n .flush st0 = (st, .ok o)) {c : Nat} {m : Mode}
    {t : Expr} (hm : m.tracked = true) (hfn : (st.effs c).fn = exprFn m t) (hd : (st.effs c).dead = false)
    (hk : (st.effs c).kind = .render) (hb : (st.effs c).begun = true) (hl : (st.effs c).lost = false) :
    textOf c st.log = some (t.eval st.sval) ∧ ∀ i ∈ t.path st.sval, hasSig (st.effs c).deps (.src i) = true := by
  have R := ran_go (c := c) n .flush st0 (last_run h c)
  rw [hf] at R
  obtain ⟨h1, _, h3⟩ := R
  obtain ⟨a, s, L⟩ := h3 (live_lt h1 hd) hb hl
  obtain ⟨n', fl, o', hfl, g⟩ := L.ran
  obtain ⟨r1, r2⟩ := expr_run hm L.live hfl (L.fn.symm.trans hfn) g
  have rc := read_current (reach_inv h) (reach_nil h) hf hd (by rw [hk]; decide) hl L r1
  obtain ⟨e1, e2⟩ := expr_congr t (List.map_inj_left.mp rc)
  obtain ⟨l, e, hls⟩ := L.after
  have e : st.log = s.log ++ l := e
  refine ⟨?_, fun i hi => ?_⟩
  · unfold textOf
    rw [e, List.foldl_append, r2, text_after hls, e1]
  · obtain ⟨_, q, hq, hs, _⟩ := r1 i (by rw [e2]; exact hi)
    exact hasSig_iff.mpr ⟨q, L.deps ▸ hq, hs⟩

/-- **Any template expression over sources is updated after each frame that changes a source on which it depends** (lib.motion.spring.reactive,
    lib.motion.tween.reactive): `frame_template` for an expression that decides what it reads. By `expr_shows`, after a flush the
    effect depends on every source that the expression reads. -/
theorem expr_template {st0 st : St MV} (h : Reach H st0) {n0 n : Nat} {now : Dbl} {os : List Obj} {o : Out MV}
    (hf : go cfg n .flush (act H n0 st0 (.frame now os)) = (st, .ok o)) {c : Nat} {m : Mode} {t : Expr}
    (hm : m.tracked = true) (hfn : (st0.effs c).fn = exprFn m t) (hd0 : (st0.effs c).dead = false)
    (hk : (st0.effs c).kind = .render) (hb : (st0.effs c).begun = true) (hl0 : (st0.effs c).lost = false)
    (hd : (st.effs c).dead = false) (hl : (st.effs c).lost = false) :
    textOf c st.log = some (t.eval st.sval) ∧
    ∀ i, i < st0.ns → hasSig (st0.effs c).deps (.src i) = true → (act H n0 st0 (.frame now os)).sval i ≠ st0.sval i →
      ∃ l, st.log = st0.log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ Ev.fail c ∈ l) := by
  have hI := reach_inv h
  have hr1 : Reach H (act H n0 st0 (.frame now os)) := h.act _ _
  have hla := act_later H n0 (.frame now os) st0
  have hlb : Later cfg (act H n0 st0 (.frame now os)) st := by
    have := (go_steps cfg n .flush (act H n0 st0 (.frame now os))).later; rw [hf] at this; exact this
  obtain ⟨k1, k2, _, k3⟩ := later_eff (hla.trans hlb) (live_lt hI hd0)
  refine ⟨(expr_shows hr1 hf hm (k1.trans hfn) hd (k2.trans hk) (k3 hb) hl).1, fun i hi hdep hne => ?_⟩
  obtain ⟨l, e, w⟩ := changed_reruns hI hi hd0 (by rw [hk]; decide) hl0 (last_run h c).2.1 hdep hla hne (reach_nil hr1) hf
  refine ⟨l, e, ?_⟩
  rcases w with w | w | w
  · exact .inl w
  · rw [w] at hd; cases hd
  · exact .inr w

/-- `open ? spring.current : other`, for the source `i` of `open`: an expression that reads `current` only sometimes. -/
def condExpr (i : Nat) (S : SRef) (other : MV) : Expr :=
  .read i fun v => if cfg.truthy v then .read (S.slot .current) .value else .value other

/-- It reads [[Current]] when `open` is truthy, and shows it. -/
theorem condExpr_open {i : Nat} {S : SRef} {other : MV} {o : Nat → MV} (h : cfg.truthy (o i) = true) :
    (condExpr i S other).eval o = o S.cur ∧ S.cur ∈ (condExpr i S other).path o := by
  simp [condExpr, Expr.eval, Expr.path, h, SRef.slot]

/-! ### `of` with a function that decides what it reads -/

/-- **A flush sets the target to the value that `fn()` has now, for a function that decides what it reads** (lib.motion.spring.of, lib.motion.tween.of):
    `of_current` for `fn` any expression `t` over sources, such as `() => (open ? a : b)`; and the effect depends on what `fn` reads now. -/
theorem of_current_expr {st0 st : St MV} (h : Reach H st0) {n : Nat} {o : Out MV} (hf : go cfg n .flush st0 = (st, .ok o)) (hn : NoInspect st) {X : Setter}
    {t : Expr} {c : Nat} (hfn : (st.effs c).fn = X.fn (t.code false .ret))
    (hd : (st.effs c).dead = false) (hb : (st.effs c).begun = true) (hl : (st.effs c).lost = false) :
    (∃ s1 s, X.Done (t.eval st.sval).val s1 s ∧ Later cfg s st ∧ ∃ l, st.log = s.log ++ l ∧ ∀ r, .start r (.eff c) ∉ l) ∧
      ∀ i ∈ t.path st.sval, hasSig (st.effs c).deps (.src i) = true := by
  have R := ran_go (c := c) n .flush st0 (last_run h c)
  rw [hf] at R
  obtain ⟨h1, _, h3⟩ := R
  have hc := live_lt h1 hd
  obtain ⟨a, s, L⟩ := h3 hc hb hl
  obtain ⟨n', fl, o', hfl, g⟩ := L.ran
  have hfn' : go cfg n' (.exec (a.effs c).fn) (beginE c a) =
      go cfg n' (.exec (readAll false (t.path a.sval) fun _ => X.set (t.eval a.sval).val)) (beginE c a) := by
    rw [← L.fn, hfn]; unfold Setter.fn; rw [code_bind]; exact code_reads (fun v => X.set v.val) t n' (beginE c a)
  have hs : Later cfg a s := by have := (go_steps cfg (n' + 1) (.runE fl c) a).later; rw [g] at this; exact this
  have hqa := quiet_before (hs.trans L.later) hn
  have hq0 : NoInspect (recordAll false (t.path a.sval) (beginE c a)) := by
    refine (recordAll_mem false _ (beginE c a)).quiet (hqa.of rfl (fun x => ?_))
    exact fset_same_fields (·.kind) a.effs c { a.effs c with status := .clean, begun := true, lost := false } rfl x
  obtain ⟨m, q, o1, k1, k2, k3, _⟩ := run_reads L.live hfl hfn' g (fun m q o hg => (X.ok hq0 hg).2)
  have rc := read_current (reach_inv h) (reach_nil h) hf hd (hn c hc) hl L k2
  obtain ⟨e1, e2⟩ := expr_congr t (List.map_inj_left.mp rc)
  refine ⟨⟨recordAll false (t.path a.sval) (beginE c a), s, ?_, L.later, L.after⟩, fun i hi => ?_⟩
  · rw [← e1]
    exact X.sval (X.ok hq0 k1).1 k3.symm
  · obtain ⟨_, p, hp, hs, _⟩ := k2 i (by rw [e2]; exact hi)
    exact hasSig_iff.mpr ⟨p, L.deps ▸ hp, hs⟩

/-! ### Writes inside `untrack` while a derived is evaluated -/

variable {n m d : Nat} {st st' : St MV}

/-- **Inside `untrack`, `set` of any `Spring` completes while a derived is evaluated, and does what it does outside** (sec-checkmutation step 2): the
    error of lib.motion.unsafe-mutation is for calls outside `untrack`. -/
theorem spring_set_untracked {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {k : MV → Prog MV} (h : Inv st)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 13) ((springSet H true S v o).bind k) st') (hS : S.Ok st') (ht : H.clock < st'.ns)
    (hn : NoInspect st') : ∃ s, go cfg (m + 13) (.exec (springSet H true S v o)) st' = (s, .ok (.val undef)) ∧ SpringSetDone H S v o st' s := by
  obtain ⟨s, r1, r2, _⟩ := springSet_run m (H := H) (u := true) (v := v) (o := o) hS ht hn (untracked_passes h ha) (untracked_passes h ha) (untracked_passes h ha)
  exact ⟨s, r1, r2⟩

/-- **The same for a `Tween`** (sec-checkmutation step 2). -/
theorem tween_set_untracked {T : TRef} {v : Val} {o : Pkg21StdlibMotion09.Props} {k : MV → Prog MV} (h : Inv st)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 13) ((tweenSet H true T v o).bind k) st') (hT : T.Ok st') (ht : H.clock < st'.ns)
    (hn : NoInspect st') : ∃ s, go cfg (m + 13) (.exec (tweenSet H true T v o)) st' = (s, .ok (.val undef)) ∧ TweenSetDone H T v o st' s := by
  obtain ⟨s, r1, r2, _⟩ := tweenSet_run m (H := H) (u := true) (v := v) (o := o) hT ht hn (untracked_passes h ha) (untracked_passes h ha) (untracked_passes h ha)
  exact ⟨s, r1, r2⟩

/-- An assignment to an accessor property that CheckMutation accepts for every cell. (sec-spring-accessors) -/
theorem spring_assign_run {u : Bool} {S : SRef} {a : Pkg21StdlibMotion07.Slot} {v : Val} (ha : a ≠ .current) (hS : S.Ok st) (ht : H.clock < st.ns)
    (hn : NoInspect st) (hc : ∀ i, checkMutation u i st = none) (hp : checkMutation true S.priv st = none) :
    ∃ s, go cfg (m + 13) (.exec (springAssign H u S a v)) st = (s, .ok (.val undef)) ∧ SpringAssigned H S a v st s := by
  have one : ∀ i w, i < st.ns → go cfg (m + 13) (.exec (asg u i w (.ret undef))) st = (wrote i w st, .ok (.val undef)) := by
    intro i w hi
    show go cfg (m + 11 + 2) _ _ = _
    rw [exec_asg (hc i) hi hn]; rfl
  cases a with
  | current => exact absurd rfl ha
  | target => obtain ⟨s, r1, r2, _⟩ := springSet_run m (H := H) (u := u) (v := v) (o := .undef) hS ht hn (hc _) (hc _) hp; exact ⟨s, r1, r2⟩
  | stiffness => exact ⟨_, one _ _ hS.k, funext fun j => wrote_sval _ _ _ j⟩
  | damping => exact ⟨_, one _ _ hS.c, funext fun j => wrote_sval _ _ _ j⟩
  | precision => exact ⟨_, one _ _ hS.p, funext fun j => wrote_sval _ _ _ j⟩

/-- **Inside `untrack`, an assignment to an accessor property of any `Spring` completes while a derived is evaluated** (sec-checkmutation step 2). -/
theorem spring_assign_untracked {S : SRef} {a : Pkg21StdlibMotion07.Slot} {v : Val} {k : MV → Prog MV} (hset : a ≠ .current) (h : Inv st)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 13) ((springAssign H true S a v).bind k) st') (hS : S.Ok st') (ht : H.clock < st'.ns)
    (hn : NoInspect st') : ∃ s, go cfg (m + 13) (.exec (springAssign H true S a v)) st' = (s, .ok (.val undef)) ∧ SpringAssigned H S a v st' s :=
  spring_assign_run hset hS ht hn (fun _ => untracked_passes h ha) (untracked_passes h ha)

/-- **An assignment to an accessor property outside every reaction on the client** changes the cells as on the server (`spring_assign_server`), whose
    relation `SpringAssigned` is therefore what the assignment does outside a derived (lib.motion.unsafe-mutation.server). -/
theorem spring_assign_outside {S : SRef} {a : Pkg21StdlibMotion07.Slot} {v : Val} {u : Bool} (hset : a ≠ .current) (hr : st.runs = []) (hS : S.Ok st)
    (ht : H.clock < st.ns) (hn : NoInspect st) :
    ∃ s, go cfg (m + 13) (.exec (springAssign H u S a v)) st = (s, .ok (.val undef)) ∧ SpringAssigned H S a v st s := by
  have c : ∀ u i, checkMutation u i st = none := fun u i => by unfold checkMutation; rw [hr]
  exact spring_assign_run hset hS ht hn (c u) (c true _)

end Pkg21StdlibMotion12
end SvelteStdlib
