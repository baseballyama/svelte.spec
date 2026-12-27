/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: programs that satisfy the hypotheses of the theorems, computed by the machines.
  Clause references: those of `Pkg21StdlibMotion12.lean`.
-/
import SvelteStdlib.Pkg21StdlibMotion12Unsafe
import SvelteStdlib.Pkg21StdlibMotion12Of
import SvelteStdlib.Pkg21StdlibMotion12Derived
import SvelteStdlib.Pkg21StdlibMotion12Server
import SvelteStdlib.Pkg21StdlibMotion12Expr
import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder

namespace SvelteStdlib
namespace Pkg21StdlibMotion12
namespace Examples

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

open Lean Meta Elab Tactic in
/-- Closes `a = b` with `rfl`, which only the kernel checks: it evaluates the double arithmetic, which the elaborator does not unfold. -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

/-- The host, with the clock in the cell 0. (sec-frame-tasks) -/
def H : Host := ⟨⟨fun _ => .nan⟩, 0⟩

/-- Tags are lists of values. -/
def listOf (vs : List MV) : MV := .js (.arr 0 (vs.map MV.val))

/-- A component with a state (cell 1), `Spring.of(() => state)` (cells 2 to 7, effect 1) and `{spring.current} {spring.target}` (effect 2). -/
def page : Prog MV :=
  .mkSrc (.js (.num (.zero false))) fun _ => .mkEff .pre
    (.mkSrc (.js (.num (litD 1 0))) fun n =>
      springOfP H (readAll false [n] fun vs => .ret (vs.headD undef)) .undef fun S =>
        .mkEff .render (tagFn .runes [S.cur, S.tgt] listOf) fun _ => .ret undef)
    fun _ => .ret undef

/-- The page after its first flush. -/
def s0 : St MV := acts H 60 [.code page, .flush] (init cfg)

/-- The state is set, and a flush has set the target of the spring. -/
def s1 : St MV := acts H 60 [.code (asg false 1 (.js (.num (litD 2 0))) (.ret undef)), .flush] s0

/-- The `Spring` of the page, and an animation frame with it. -/
def S : SRef := ⟨⟨2, 3, 4⟩, 5, 6, 7⟩
def tick : Act := .frame (litD 16 0) [.spring S]

/-- The state after the frame. -/
def s2 : St MV := act H 60 s1 tick

theorem s0_reach : Reach H s0 := reach_acts 60 _ .init
theorem s1_reach : Reach H s1 := reach_acts 60 _ s0_reach
theorem s2_reach : Reach H s2 := s1_reach.act 60 tick

theorem fn2 : (s1.effs 2).fn = tagFn .runes ([.current, .target].map S.slot) listOf := by krfl
theorem fn1 : (s1.effs 1).fn = springOfFn H (readAll false [1] fun vs => .ret (vs.headD undef)) S := by krfl

/-- The state after a flush that completes. -/
def after (st : St MV) : St MV := (go cfg 60 .flush st).1
theorem s2_flush : go cfg 60 .flush s2 = (after s2, .ok .unit) := by krfl

theorem ne_of_same {a b : MV} (h : same a b = false) (hb : same b b = true) : a ≠ b := by
  intro e; subst e; rw [hb] at h; cases h

/-- The hypotheses of `spring_template` (so of `frame_template` and `tag_shows`): the frame changes `spring.current`. -/
example : textOf 2 (after s2).log = some (listOf ([.current, .target].map fun a => (after s2).sval (S.slot a))) ∧
    ∃ l, (after s2).log = s1.log ++ l ∧ ((∃ r, Ev.start r (.eff 2) ∈ l) ∨ Ev.fail 2 ∈ l) := by
  have h := spring_template (S := S) (ps := [.current, .target]) (n0 := 60) (now := litD 16 0) (os := [.spring S]) (n := 60) (m := .runes) (c := 2)
    (f := listOf) s1_reach s2_flush rfl fn2 (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
  exact ⟨h.1, h.2 (by simp) (ne_of_same (by krfl) (by krfl))⟩

/-! ### An expression that decides what it reads -/

/-- A page with a state `open` (cell 1), a `Spring` (cells 2 to 7), `{open ? spring.current : undefined}` (effect 1), and
    `Tween.of(() => (open ? spring.current : undefined))` (cells 8 to 10, effect 2). -/
def pageC : Prog MV :=
  .mkSrc (.js (.num (.zero false))) fun _ => .mkEff .pre
    (.mkSrc (.js (.bool true)) fun i => newSpring (.num (.zero false)) .undef fun S =>
      .mkEff .render (exprFn .runes (condExpr i S undef)) fun _ => tweenOfP H ((condExpr i S undef).code false .ret) [] fun _ => .ret undef)
    fun _ => .ret undef
def c0 : St MV := acts H 60 [.code pageC, .flush, .code ((springSet H false S one0 .undef).bind .ret), .flush] (init cfg)
where one0 : Val := .num (litD 1 0)
def c1 : St MV := act H 60 c0 tick
theorem c0_reach : Reach H c0 := reach_acts 60 _ .init
theorem c1_flush : go cfg 60 .flush c1 = (after c1, .ok .unit) := by krfl

/-- The hypotheses of `expr_shows` and `expr_template`: the frame changes `spring.current`, on which the expression depends. -/
example : textOf 1 (after c1).log = some ((condExpr 1 S undef).eval (after c1).sval) ∧
    ∃ l, (after c1).log = c0.log ++ l ∧ ((∃ r, Ev.start r (.eff 1) ∈ l) ∨ Ev.fail 1 ∈ l) := by
  have h := expr_template (n0 := 60) (now := litD 16 0) (os := [.spring S]) (n := 60) (m := .runes) (c := 1) (t := condExpr 1 S undef)
    c0_reach c1_flush rfl (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
  exact ⟨h.1, h.2 2 (by decide +kernel) (by krfl) (ne_of_same (by krfl) (by krfl))⟩

/-- The hypotheses of `of_current_expr`. -/
example : ∀ i ∈ (condExpr 1 S undef).path (after c1).sval, hasSig ((after c1).effs 2).deps (.src i) = true :=
  (of_current_expr (X := setterT H ⟨8, 9, 10⟩ ⟨by decide, by decide, by decide⟩) (t := condExpr 1 S undef) (c := 2) (n := 60) (c0_reach.act 60 tick) c1_flush
    (by unfold NoInspect; decide +kernel) (by krfl) (by krfl) (by krfl) (by krfl)).2

/-! ### `Spring.of` -/

theorem S_apart : S.Apart := ⟨by decide, by decide, by decide⟩
theorem s2_quiet : NoInspect (after s2) := by unfold NoInspect; decide +kernel

/-- The function of `Spring.of(() => state)`: `f` of the values of the cell 1. -/
def headOf (vs : List MV) : MV := vs.headD undef

/-- The hypotheses of `of_current`: the last `set` was with the current value of the state. -/
example : ∃ a s, SpringSetDone H S (headOf ([1].map (after s2).sval)).val .undef a s ∧ Later cfg s (after s2) ∧
    ∃ l, (after s2).log = s.log ++ l ∧ ∀ r, .start r (.eff 1) ∉ l :=
  of_current (X := setterS H S S_apart) (f := headOf) (c := 1) (n := 60) s2_reach s2_flush s2_quiet (by krfl) (by krfl) (by krfl) (by krfl)

/-- The hypotheses of `of_reruns` (so of `changed_reruns`): the state has changed since `s0`. -/
example : (∃ v a s l, SetRun (setterS H S S_apart) (readAll false [1] fun vs => .ret (headOf vs)) 1 v a s ∧ Later cfg s s1 ∧
      s.log = s0.log ++ l ∧ l ≠ []) ∨ (s1.effs 1).dead = true ∨ Ev.fail 1 ∈ s1.log.drop s0.log.length := by
  have hf : go cfg 60 .flush (acts H 60 [.code (asg false 1 (.js (.num (litD 2 0))) (.ret undef)), .flush] s0) = (after s1, .ok .unit) := by krfl
  have := of_reruns (n0 := 60) (n := 60) (as := [.code (asg false 1 (.js (.num (litD 2 0))) (.ret undef)), .flush]) (X := setterS H S S_apart)
    (fn := readAll false [1] fun vs => .ret (headOf vs)) (c := 1) (i := 1) s0_reach hf (by unfold NoInspect; decide +kernel) (by krfl) (by krfl) (by krfl)
    (by krfl) (by decide +kernel) (by krfl) (ne_of_same (by krfl) (by krfl)) (by krfl)
  rw [show after s1 = s1 from by krfl] at this
  exact this

/-- The hypotheses of `of_ends`: the component is the parent of the effect. -/
example (b : St MV) (m : Later cfg (act H 60 s1 (.destroy 0)) b) :
    (b.effs 1).dead = true ∧ ∃ l, b.log = (act H 60 s1 (.destroy 0)).log ++ l ∧ ∀ r, .start r (.eff 1) ∉ l :=
  of_ends s1_reach (.child (by krfl)) (by decide +kernel) (by decide +kernel) 60 m

/-- The state with one variable, in which `Spring.of` is called. -/
def p0 : St MV := acts H 60 [.code (.mkSrc (.js (.num (.zero false))) fun _ => .mkSrc (.js (.num (litD 1 0))) fun _ => .ret undef)] (init cfg)

/-- The hypotheses of `spring_of_initial` (so of `spring_of_call`) and of `tween_of_initial`: the calls return. -/
def callS : Res MV := go cfg 60 (.exec (springOfP H (readAll false [1] fun vs => .ret (headOf vs))
  (.obj fun k => if k = "stiffness" then .num (litD 1 0) else .undef) fun S => .ret (.spring S))) p0
def callT : Res MV := go cfg 60 (.exec (tweenOfP H (readAll false [1] fun vs => .ret (headOf vs)) [] fun T => .ret (.tween T))) p0
example : callS.2 = .ok (.val (.spring S)) ∧ NoInspect callS.1 := ⟨by krfl, by unfold NoInspect; decide +kernel⟩
example : callT.2 = .ok (.val (.tween S.toTRef)) ∧ NoInspect callT.1 := ⟨by krfl, by unfold NoInspect; decide +kernel⟩

/-- With a derived that doubles the state: the hypotheses of `of_current_derived`. The source 1 is the target. -/
def g : SvelteReactivity.Graph Nat :=
  { fn := fun _ => .read (.src 0) fun v => .pure (2 * v), eff := fun _ => ofEff 1 id (.read (.der 0) .pure), nEff := 1 }
def gs : SvelteReactivity.St Nat := SvelteReactivity.set g (SvelteReactivity.init g fun _ => 1) 0 5
def flushedG : SvelteReactivity.St Nat := match SvelteReactivity.flush g 5 gs with | .ok st => st | _ => gs

example : (SvelteReactivity.Prog.read (.der 0) .pure).eval (SvelteReactivity.oracle (flushedG.effDeps 0)) =
    (SvelteReactivity.Prog.read (.der 0) .pure).eval (SvelteReactivity.trueVal g flushedG.src) :=
  (of_current_derived (g := g) (fn := .read (.der 0) .pure) (tgt := 1) (enc := id) (e := 0) (fun d => ⟨by simp, fun _ => trivial⟩)
    ⟨rfl, fun _ _ _ h _ _ => of_decide_eq_true h⟩ (.set 0 5 (.init _)) 5 (show SvelteReactivity.flush g 5 gs = .ok flushedG by krfl) (by decide) rfl
    (by krfl) (by decide +kernel) (by krfl) (by decide +kernel)).2.2
example : flushedG.src.val 1 = 10 := by krfl

/-! ### Deriveds that set -/

/-- `Object.freeze({ instant: true })`. -/
def inst : Pkg21StdlibMotion07.Arg := .obj fun k => if k = "instant" then .bool true else .undef

/-- A `Spring` (cells 1 to 6), a `Tween` (cells 7 to 9), and deriveds that set them, that assign to them, and that set objects of their own. -/
def T1 : TRef := ⟨7, 8, 9⟩
def S1 : SRef := ⟨⟨1, 2, 3⟩, 4, 5, 6⟩
def one : Val := .num (litD 1 0)
def q0 : St MV := acts H 60 [.code (.mkSrc (.js (.num (.zero false))) fun _ => newSpring (.num (.zero false)) .undef fun _ => newTween (.num (.zero false)) [] fun _ =>
  .mkDer ((springSet H false S1 one inst).bind .ret) fun _ => .mkDer ((tweenSet H false T1 one []).bind .ret) fun _ =>
  .mkDer ((springAssign H false S1 .stiffness one).bind .ret) fun _ => .mkDer ((tweenAssign H false T1 .target one).bind .ret) fun _ =>
  .mkDer (newSpring one .undef fun S => (springSet H false S one inst).bind .ret) fun _ =>
  .mkDer (newTween one [] fun T => (tweenSet H false T one []).bind .ret) fun _ => .ret undef)] (init cfg)

theorem q0_inv : Inv q0 := reach_inv (reach_acts 60 _ .init)
theorem q0_S (d : Nat) : S1.Ok (beginD d q0) := by
  have : 7 ≤ (beginD d q0).ns := by show 7 ≤ q0.ns; decide +kernel
  exact ⟨⟨Nat.lt_of_lt_of_le (by decide) this, Nat.lt_of_lt_of_le (by decide) this, Nat.lt_of_lt_of_le (by decide) this, by decide, by decide, by decide⟩,
    Nat.lt_of_lt_of_le (by decide) this, Nat.lt_of_lt_of_le (by decide) this, Nat.lt_of_lt_of_le (by decide) this, by decide, by decide, by decide⟩
theorem q0_T (d : Nat) : T1.Ok (beginD d q0) := by
  have : 10 ≤ (beginD d q0).ns := by show 10 ≤ q0.ns; decide +kernel
  exact ⟨Nat.lt_of_lt_of_le (by decide) this, Nat.lt_of_lt_of_le (by decide) this, Nat.lt_of_lt_of_le (by decide) this, by decide, by decide, by decide⟩
theorem q0_t (d : Nat) : H.clock < (beginD d q0).ns := by show 0 < q0.ns; decide +kernel
theorem q0_quiet (d : Nat) : NoInspect (beginD d q0) := by show ∀ x, x < q0.ne → (q0.effs x).kind ≠ .eager; decide +kernel

/-- An evaluation that has just started has created nothing. -/
theorem q0_own (d : Nat) (s : Sig) : Ev.own q0.nr s ∉ (beginD d q0).log := by
  have : ∀ e ∈ q0.log, match e with | .own _ _ => False | _ => True := by
    have : q0.log.all (fun e => match e with | .own _ _ => false | _ => true) = true := by krfl
    intro e he
    have := List.all_eq_true.mp this e he
    cases e <;> first | trivial | cases this
  intro h
  rcases List.mem_append.mp h with h | h
  · exact this _ h
  · simp at h

/-- The hypotheses of `spring_set_unsafe`, `tween_set_unsafe`, `spring_assign_unsafe` and `tween_assign_unsafe`. -/
example : ((go cfg 12 (.evalD 0) q0).1.ders 0).val = some (.error .unsafeMutation) := by
  have a : Arrives cfg 11 (q0.ders 0).fn (beginD 0 q0) 11 ((springSet H false S1 one inst).bind .ret) (beginD 0 q0) :=
    (show (q0.ders 0).fn = _ from by krfl) ▸ .here
  obtain ⟨_, _, _, h⟩ := spring_set_unsafe (m := 0) q0_inv (by krfl) a (q0_S 0) (q0_t 0) (q0_quiet 0) (q0_own 0 _)
  exact h
example : ((go cfg 12 (.evalD 1) q0).1.ders 1).val = some (.error .unsafeMutation) := by
  have a : Arrives cfg 11 (q0.ders 1).fn (beginD 1 q0) 11 ((tweenSet H false T1 one []).bind .ret) (beginD 1 q0) :=
    (show (q0.ders 1).fn = _ from by krfl) ▸ .here
  obtain ⟨_, _, _, h⟩ := tween_set_unsafe (m := 0) q0_inv (by krfl) a (q0_T 1) (q0_t 1) (q0_quiet 1) (q0_own 1 _)
  exact h
example : ((go cfg 12 (.evalD 2) q0).1.ders 2).val = some (.error .unsafeMutation) := by
  have a : Arrives cfg 11 (q0.ders 2).fn (beginD 2 q0) 11 ((springAssign H false S1 .stiffness one).bind .ret) (beginD 2 q0) :=
    (show (q0.ders 2).fn = _ from by krfl) ▸ .here
  obtain ⟨_, _, _, h⟩ := spring_assign_unsafe (m := 0) (by decide) q0_inv (by krfl) a (q0_S 2) (q0_t 2) (q0_quiet 2) (q0_own 2 _)
  exact h
example : ((go cfg 12 (.evalD 3) q0).1.ders 3).val = some (.error .unsafeMutation) := by
  have a : Arrives cfg 11 (q0.ders 3).fn (beginD 3 q0) 11 ((tweenAssign H false T1 .target one).bind .ret) (beginD 3 q0) :=
    (show (q0.ders 3).fn = _ from by krfl) ▸ .here
  obtain ⟨_, _, _, h⟩ := tween_assign_unsafe (m := 0) (by decide) q0_inv (by krfl) a (q0_T 3) (q0_t 3) (q0_quiet 3) (q0_own 3 _)
  exact h

/-- The hypotheses of `spring_set_untracked`: the derived 6 sets the `Spring` inside `untrack`. -/
def q1 : St MV := acts H 60 [.code (.mkDer ((springSet H true S1 one inst).bind .ret) fun _ => .ret undef)] q0
example : ∃ s, go cfg 13 (.exec (springSet H true S1 one inst)) (beginD 6 q1) = (s, .ok (.val undef)) ∧ SpringSetDone H S1 one inst (beginD 6 q1) s := by
  have a : Arrives cfg 13 (q1.ders 6).fn (beginD 6 q1) 13 ((springSet H true S1 one inst).bind .ret) (beginD 6 q1) :=
    (show (q1.ders 6).fn = _ from by krfl) ▸ .here
  have e : (beginD 6 q1).ns = (beginD 6 q0).ns := by krfl
  exact spring_set_untracked (m := 0) (reach_inv (reach_acts 60 _ (reach_acts 60 _ .init))) a ((q0_S 6).of (Nat.le_of_eq e.symm))
    (Nat.lt_of_lt_of_eq (q0_t 6) e.symm) (by show ∀ x, x < q1.ne → (q1.effs x).kind ≠ .eager; decide +kernel)

/-- What the constructor of `new Spring(1)` returns. -/
def w1 : SpringSt := (Pkg21StdlibMotion07.construct (toS one) .undef).getD (Pkg21StdlibMotion07.St.mk .undef .undef .nan .nan .undef .undef .nan .nan .undef none none [] [] [])

/-- The hypotheses of `spring_set_inner` and `tween_set_inner`. -/
example : ∃ s, go cfg 13 (.exec (springSet H false (bornS (beginD 4 q0)) one inst)) (afterS one w1 (beginD 4 q0)) = (s, .ok (.val undef)) := by
  have a : Arrives cfg 19 (q0.ders 4).fn (beginD 4 q0) 19 (newSpring one .undef fun S => (springSet H false S one inst).bind .ret) (beginD 4 q0) :=
    (show (q0.ders 4).fn = _ from by krfl) ▸ .here
  obtain ⟨s, h, _⟩ := spring_set_inner (m := 0) (w := w1) (l := 13) (v := one) (o := inst) (H := H) (u := false) (k := .ret) q0_inv (by krfl) a .here
    (Nat.lt_of_lt_of_le (q0_t 4) (Nat.le.intro (newSrcs_facts _ _).1.symm)) (fun x hx => by
      have f := newSrcs_facts [.js one, .js one, .springSlots w1, .js (.num w1.k), .js (.num w1.c), .js (ofS w1.p)] (beginD 4 q0)
      unfold afterS at hx ⊢; rw [f.2.1]; rw [f.2.2.1] at hx; exact q0_quiet 4 x hx)
  exact ⟨s, h⟩
example : ∃ s, go cfg 13 (.exec (tweenSet H false (bornT (beginD 5 q0)) one [])) (afterT one [] (beginD 5 q0)) = (s, .ok (.val undef)) := by
  have a : Arrives cfg 16 (q0.ders 5).fn (beginD 5 q0) 16 (newTween one [] fun T => (tweenSet H false T one []).bind .ret) (beginD 5 q0) :=
    (show (q0.ders 5).fn = _ from by krfl) ▸ .here
  obtain ⟨s, h, _⟩ := tween_set_inner (m := 0) (l := 13) (v := one) (o := []) (H := H) (u := false) (k := .ret) q0_inv a .here
    (Nat.lt_of_lt_of_le (q0_t 5) (Nat.le.intro (newSrcs_facts _ _).1.symm)) (fun x hx => by
      have f := newSrcs_facts [.js one, .js one, .tweenSlots (Pkg21StdlibMotion09.construct one [])] (beginD 5 q0)
      unfold afterT at hx ⊢; rw [f.2.1]; rw [f.2.2.1] at hx; exact q0_quiet 5 x hx)
  exact ⟨s, h⟩

/-- The hypotheses of `spring_get_depends` and `tween_get_depends`: a derived that reads a property first. -/
example : ∀ b, Later cfg (record false (.src 4) (beginD 0 q0)) b → ∀ d, (b.ders d).last = some q0.nr → hasSig (b.ders d).deps (.src 4) = true :=
  fun b hb => ((spring_get_depends (S := S1) (m := 0) (k := .ret) .stiffness ((Step.one (cf := cfg) (fl := false) (.beginD 0)).inv q0_inv) rfl .here (q0_S 0)
    (q0_own 0 _)).2 b hb).2
example : ∀ b, Later cfg (record false (.src 7) (beginD 0 q0)) b → ∀ d, (b.ders d).last = some q0.nr → hasSig (b.ders d).deps (.src 7) = true :=
  fun b hb => ((tween_get_depends (T := T1) (m := 0) (k := .ret) .current ((Step.one (cf := cfg) (fl := false) (.beginD 0)).inv q0_inv) rfl .here (q0_T 0)
    (q0_own 0 _)).2 b hb).2

/-! ### The server -/

/-- A server state with the same objects, in which a derived is being evaluated: the hypotheses of the theorems about the server. -/
def v0 : Srv := { m := { q0 with ders := fset q0.ders 0 { fn := (springSet H false S1 one inst).bind fun _ => springGet false S1 .current .ret, owner := none } }, stack := [1] }

example : ∃ m', srv 15 (.read false (.der 0) (orThrow .ret)) v0 =
    srv 14 (.ret (taken (.js one) (q0.sval 1))) { v0 with m := m', memo := fset v0.memo 0 (some (taken (.js one) (q0.sval 1))) } :=
  let ⟨m', h, _⟩ := spring_instant_server 0 (H := H) (S := S1) (v := one) (o := inst) (s := v0) (d := 0) (u := false) (u1 := false) (u2 := false)
    (k := orThrow .ret) ((q0_S 0).of (Nat.le_refl _)) (q0_t 0) (show 0 < q0.nd from by decide +kernel) rfl (by simp [v0, fset_same]) (by krfl)
  ⟨m', h⟩

/-- And the value is the new one: the old value is not strictly equal to it. -/
example : taken (.js one) (q0.sval 1) = .js one := by
  have : same (.js one) (q0.sval 1) = false := by krfl
  unfold taken; rw [this]; rfl

end Examples
end Pkg21StdlibMotion12
end SvelteStdlib
