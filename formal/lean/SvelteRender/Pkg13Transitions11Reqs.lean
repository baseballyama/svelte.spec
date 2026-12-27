/-
  Annex D.6 (SvelteRender), work package 13-transitions-11: the theorems for transition.stop, on the machine of
  `Pkg13Transitions05.lean` that `transition-reversal` and `transition-stop` run.

  "Destroyed" is: the transition manager is not in the content of the state (`mL S.u.tree`) any more. The end of an outro, an enclosing block
  that is removed without waiting, an item of an each block, and a failed boundary all take content out of the tree. By `reach_cv` the managers
  outside the tree are the ones that do not exist any more, and by `Pkg13Transitions07.reach_d` all runs of such a manager are aborted.
  `unmount`, and the replacement of an element by
  `<svelte:element>`, which are not steps of the machine, are `stop_destroyed` and `stop_unmount`: the destruction, and then any later states.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions11Tree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions11

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions06
open SvelteRender.Pkg13Transitions07 (reach_d mgr_alive direction aborted_silent)
open SvelteRender.Pkg13Transitions03 (Bnd It itsL itsU mansI)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-- **A transition manager does not exist any more exactly when its content has been destroyed** (transition.stop, sec-destroyeffect): in every reachable
    state it exists if and only if it is in the content of the state. -/
theorem exists_iff {S : St F} (h : Reach C S) {m : Nat} {y : UMgr} (hy : S.u.mgr? m = some y) : y.alive = true ↔ m ∈ mL S.u.tree :=
  ⟨(reach_cv h).2 m y hy, fun hm => mgr_alive h hm hy⟩

/-- **Every run of destroyed content is aborted** (transition.stop, sec-stoptransitions), whatever the manager holds: the run in
    [[IntroRun]], the one in [[OutroRun]], and those that a waiting run was to replace. -/
theorem stopped {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {m : Nat} (hm : x.mgr = some m)
    (hd : m ∉ mL S.u.tree) : x.aborted = true := by
  obtain ⟨y, hy, -⟩ := direction h hx hm
  refine (reach_d h).h r x m y hx hm hy ?_
  cases ha : y.alive with
  | false => rfl
  | true => exact absurd ((exists_iff h hy).mp ha) hd

theorem later_go {S S' : St F} (h : Reach C S) (hl : Later C S S') : Go S S' ∧ Reach C S' := by
  induction hl with
  | refl => exact ⟨.refl S, h⟩
  | flush _ writes ih => exact ⟨ih.1.trans (go_flush _ writes (reach_cv ih.2).1), .flush ih.2 writes⟩
  | frame _ T hT ih => exact ⟨ih.1.trans (go_frame _ T), .frame ih.2 T hT⟩

/-- A flush or a frame gives a run of destroyed content no entry in the log (transition.stop), and its content does not come back. -/
theorem later_silent {S S' : St F} (h : Reach C S) (hl : Later C S S') {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {m : Nat} (hm : x.mgr = some m)
    (hd : m ∉ mL S.u.tree) : m ∉ mL S'.u.tree ∧ S'.sub r = S.sub r := by
  obtain ⟨y, hy, -⟩ := direction h hx hm
  have k : K r m S.u := by
    refine ⟨(reach_cv h).1, (List.getElem?_eq_some_iff.mp hy).1, ⟨x, hx, stopped h hx hm hd⟩, fun m' y' hy' ho => ?_⟩
    obtain ⟨w, hw, hwm, -⟩ := I.Mo (reach_ok h).1 m' y' r hy' ho
    rw [show S.u.runs[r]? = some x from hx] at hw; cases hw
    rw [hm] at hwm; cases hwm; rfl
  have g := (later_go h hl).1
  exact ⟨g.out k.1 m k.2.1 hd, g.sl r m hd k⟩

/-- **The runs of destroyed content are aborted** (transition.stop). Let `r` be any run of a transition whose content is not in the
    state `S` any more: one that plays, that waits for its delay or its deferred configuration, that another run has deactivated and waits to replace, or
    that has finished. Then `r` is aborted, and in every later state `S'`, after any flushes and animation frames,
    * its styles are removed: it gives no property a value;
    * it has done nothing: its log, with all calls of `tick` and `css` of any kind and all start and end events, is that of `S`; and
    * when it had not finished, there is no call of `tick` for the end of the run in the log at all, and no end event. -/
theorem stop (H : Host F) {S S' : St F} (h : Reach C S) (hl : Later C S S') {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    {m : Nat} (hm : x.mgr = some m) (hd : m ∉ mL S.u.tree) :
    x.aborted = true ∧ (∃ x', S'.u.run? r = some x' ∧ x'.aborted = true ∧ x'.phase = x.phase) ∧ (∀ p, runValue H S' r p = none) ∧
    S'.sub r = S.sub r ∧ (x.phase ≠ .fin → ∀ e ∈ S'.sub r, (∀ t u, e.act ≠ .tick .final t u) ∧ ∀ ev, e.act ≠ .finish ev) := by
  have ha := stopped h hx hm hd
  obtain ⟨a, b, -, d⟩ := aborted_silent H h hl hx ha
  exact ⟨ha, a, b, (later_silent h hl hx hm hd).2, d⟩

/-- **This includes the runs that a waiting run was to replace** (transition.stop, the second sentence): when content is destroyed while the run
    `r` waits, its counterpart `c`, and so on along the chain of counterparts, are aborted and do nothing more, also when the manager
    holds none of them any more. -/
theorem stop_replaced (H : Host F) {S S' : St F} (h : Reach C S) (hl : Later C S S') {r c : Nat} {x : URun F} (hx : S.u.run? r = some x) (hc : x.cp = some c)
    {m : Nat} (hm : x.mgr = some m) (hd : m ∉ mL S.u.tree) :
    ∃ w, S.u.run? c = some w ∧ w.mgr = some m ∧ w.aborted = true ∧ (∀ p, runValue H S' c p = none) ∧ S'.sub c = S.sub c := by
  obtain ⟨-, w, hw, -, a2, -⟩ := (reach_ok h).1.cp r x c hx hc
  have hw : S.u.run? c = some w := hw
  obtain ⟨a, -, b, d, -⟩ := stop H h hl hw (a2.trans hm) hd
  exact ⟨w, hw, a2.trans hm, a, b, d⟩

/-- **Content that a flush or a frame destroys** (transition.stop): the content of `S` with the manager `m` is not in the content of a later state `S1`
    any more. Every run of `m`, also one that was created in between, is aborted in `S1`, and nothing changes for it afterwards. -/
theorem stop_later (H : Host F) {S S1 S' : St F} (h : Reach C S) (hl : Later C S S1) (hl' : Later C S1 S') {m : Nat}
    (hm : m ∈ mL S.u.tree) (hd : m ∉ mL S1.u.tree) : m ∉ mL S'.u.tree ∧ ∀ (r : Nat) (x : URun F), S1.u.run? r = some x → x.mgr = some m →
      x.aborted = true ∧ (∀ p, runValue H S' r p = none) ∧ S'.sub r = S1.sub r := by
  obtain ⟨g, h1⟩ := later_go h hl
  obtain ⟨y, hy⟩ := (reach_rest h).ti.mgr hm
  have hl1 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hy).1 g.ub.mlen
  refine ⟨(later_go h1 hl').1.out (reach_cv h1).1 m hl1 hd, fun r x hx hxm => ?_⟩
  obtain ⟨a, -, b, c, -⟩ := stop H h1 hl' hx hxm hd
  exact ⟨a, b, c⟩

/-! ## Inside the step that destroys the content -/

/-- **From the moment of the destruction** (transition.stop). In every state, reachable or not, when a sweep takes content out of the tree, in the middle
    of a flush or a frame, every run `r` of its manager `m` is aborted and applies no styles, and the rest of the step gives it no entry in the
    log: neither the microtasks that are left (a deferred configuration, the beginning of a delay), nor the runs that are due. -/
theorem stop_sweep (S : St F) {m : Nat} (hm : m ∈ mL S.u.tree) (hd : m ∉ mL (MotionU.sweep S.u).tree) {r : Nat} {x : URun F}
    (hx : S.u.run? r = some x) (hxm : x.mgr = some m) :
    (∃ x', (MotionU.sweep S.u).run? r = some x' ∧ x'.aborted = true ∧ x'.styled = false) ∧
    (∀ T n, (settle C { S with u := MotionU.sweep S.u } T n).sub r = S.sub r) ∧
    ∀ T n, let S1 := drain C { S with u := MotionU.sweep S.u }; (settle C { S1 with u := MotionU.sweep S1.u } T n).sub r = S.sub r := by
  obtain ⟨de, g, -⟩ := sweep_stops S.u
  obtain ⟨x', hx', a, -⟩ := de.ub.rg r x hx
  have g := (g m hm).resolve_left hd
  obtain ⟨b, c⟩ := g.2 r x' hx' (a.trans hxm)
  refine ⟨⟨x', hx', b, c⟩, fun T n => (settle_silent T n { S with u := MotionU.sweep S.u }).2 r x' hx' b, fun T n => ?_⟩
  exact (((si_drain (C := C) { S with u := MotionU.sweep S.u }).trans (si_sweep _)).trans (settle_silent T n _)).2 r x' hx' b

/-- **A boundary that fails** (transition.stop, sec-invokeerrorboundary) in a flush destroys all content: every run of it is aborted, and the rest of the flush gives
    none of them an entry in the log. `runEffs C S` is the state when the boundary fails. -/
theorem stop_failed (S : St F) (hf : (runEffs C S).u.failed = true) {m : Nat} (hm : m ∈ mL (runEffs C S).u.tree) {r : Nat} {x : URun F}
    (hx : (runEffs C S).u.run? r = some x) (hxm : x.mgr = some m) :
    (∃ x', (MotionU.failCheck (runEffs C S).u).run? r = some x' ∧ x'.aborted = true ∧ x'.styled = false) ∧
    (finish C S).sub r = (runEffs C S).sub r := by
  obtain ⟨de, g, -⟩ := failCheck_stops (runEffs C S).u
  obtain ⟨x', hx', a, -⟩ := de.ub.rg r x hx
  have hn : m ∉ mL (MotionU.failCheck (runEffs C S).u).tree := by
    unfold MotionU.failCheck
    rw [ite_eq_left hf]
    simp [itsL, mansI]
  have g := (g m hm).resolve_left hn
  obtain ⟨b, c⟩ := g.2 r x' hx' (a.trans hxm)
  exact ⟨⟨x', hx', b, c⟩, (finish_silent S).1.2 r x' hx' b⟩

/-! ## Destruction from outside a flush: `unmount` and the replacement of an element -/

/-- `Go` for the later states of any state, also of one that is not `Reach` (transition.stop). -/
theorem go_later {S S' : St F} (b : Bnd S.u) (hl : Later C S S') : Go S S' := by
  induction hl with
  | refl => exact .refl S
  | flush _ writes ih => exact ih.trans (go_flush _ writes (ih.ub.bnd b))
  | frame _ T _ ih => exact ih.trans (go_frame _ T)

/-- **Whatever destroys the content `l`** (transition.stop, sec-stoptransitions): the state `S0` is `S` after sec-destroyeffect of `l`, whatever the
    teardown view is, and with any content `t` that has not the manager `m`, which was in `l` or had been destroyed before. Every run of
    `m` is aborted in `S0`, and in every state after further flushes and animation frames it gives no property a value and its log is that of `S`. -/
theorem stop_destroyed (H : Host F) {S S' : St F} (h : Reach C S) (view : List (Nat × Val)) (l t : List INode) {m : Nat} (hm : m ∈ mL l ∨ m ∉ mL S.u.tree) (hd : m ∉ mL t)
    (hl : Later C { S with u := { MotionU.destroyL S.u view l with tree := t } } S') {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    (hxm : x.mgr = some m) :
    (∃ x', (MotionU.destroyL S.u view l).run? r = some x' ∧ x'.aborted = true) ∧
    m ∉ mL S'.u.tree ∧ (∀ p, runValue H S' r p = none) ∧ S'.sub r = S.sub r := by
  obtain ⟨de0, g0⟩ := destroyL_stops view l S.u
  have de : De S.u { MotionU.destroyL S.u view l with tree := t } := de0.trans (.of_eq rfl rfl rfl)
  obtain ⟨x', hx', a, a'⟩ := de0.ub.rg r x hx
  have b : x'.aborted = true := hm.elim (fun hm => ((g0 m hm).2 r x' hx' (a.trans hxm)).1) (fun hm => a' (stopped h hx hxm hm))
  have bnd := de.ub.bnd (reach_cv h).1
  obtain ⟨y, hy, -⟩ := direction h hx hxm
  have hr := (List.getElem?_eq_some_iff.mp hx).1
  have k : K r m ({ MotionU.destroyL S.u view l with tree := t } : UState F) := by
    refine ⟨bnd, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hy).1 de.ub.mlen, ⟨x', hx', b⟩, fun m' y' hy' ho => ?_⟩
    rcases de.ub.mg m' y' hy' with ⟨y1, a1, -, d | ⟨r', d, e⟩⟩ | ⟨-, d⟩
    · obtain ⟨w, hw, hwm, -⟩ := I.Mo (reach_ok h).1 m' y1 r a1 (d ▸ ho)
      rw [show S.u.runs[r]? = some x from hx] at hw; cases hw
      rw [hxm] at hwm; cases hwm; rfl
    · rw [d] at ho; cases ho; exact absurd e (Nat.not_le.mpr hr)
    · exact absurd (d r ho) (Nat.not_le.mpr hr)
  have g := go_later bnd hl
  obtain ⟨x2, hx2, -, c2⟩ := g.ub.rg r x' hx'
  refine ⟨⟨x', hx', b⟩, g.out bnd m k.2.1 hd, fun p => ?_, g.sl r m hd k⟩
  unfold runValue
  rw [show S'.u.run? r = some x2 from hx2]
  simp [c2 b]

/-- `unmount` without its option `outro` (sec-stoptransitions: "its component is unmounted"): all content is destroyed at once, without
    PauseTransitions. -/
def unmount (S : St F) : St F := { S with u := { MotionU.destroyL S.u [] S.u.tree with tree := [] } }

/-- **`unmount` aborts every run** (transition.stop): in a reachable state, let the component be unmounted. Every transition run that exists, of any
    element and whatever its manager holds, is aborted then, and in every later state it gives no property a value and its log is the same: no call
    of `tick` or `css`, and no transition event. -/
theorem stop_unmount (H : Host F) {S S' : St F} (h : Reach C S) (hl : Later C (unmount S) S') {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    {m : Nat} (hxm : x.mgr = some m) :
    (∃ x', (unmount S).u.run? r = some x' ∧ x'.aborted = true) ∧ (∀ p, runValue H S' r p = none) ∧ S'.sub r = S.sub r := by
  obtain ⟨a, -, b, c⟩ := stop_destroyed H h [] S.u.tree [] (Classical.em _) (by simp [itsL, mansI]) hl hx hxm
  exact ⟨a, b, c⟩

end SvelteRender.Pkg13Transitions11
