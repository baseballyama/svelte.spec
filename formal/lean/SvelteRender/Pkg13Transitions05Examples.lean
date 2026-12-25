/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: the hypotheses of the theorems of
  `Pkg13Transitions05Reqs.lean` can be satisfied. Each example gives a run of the machine that has them.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Reqs

namespace SvelteRender.Pkg13Transitions05

open SvelteRender.Motion (Timing)
open SvelteRender.MotionU (UNode UDir UMgr URun UState UCtx INode IUnit Val truthy)
open SvelteRender.MotionU.Rows091321 (tgt)

/-! ## The template of the examples

  `instL` and `updL` recurse over the template by well-founded recursion, which the kernel does not evaluate, so the
  states below are given by equations for this template; `mount_eq` and `flush_eq` say that they are those of
  `mount` and `flush`. -/

/-- A `transition:` directive whose function is the variable 1. -/
abbrev both : UDir := ⟨true, true, false, 1, none⟩
/-- `{#if v0}<p transition:v1>{/if}`. -/
abbrev prog1 : List UNode := [.ifb 0 0 [.el 1 [both] none none []]]

/-- The instantiation of the element. -/
def inst1 (S : UState Rat) (inn : Option Bool) (path : List Nat) : UState Rat × List INode × List Nat :=
  let a := MotionU.newEl S 1 path none
  let b := MotionU.newMgrs a.1 a.2 [both] inn
  (b.1, [.el a.2 b.2.1 []], b.2.2)

theorem instL_kid (C : UCtx Rat) (S : UState Rat) (inn : Option Bool) (path : List Nat) :
    MotionU.instL C S inn path [.el 1 [both] none none []] = inst1 S inn path := by
  simp [MotionU.instL, inst1]

/-- The instantiation of the template. -/
def instP (S : UState Rat) : UState Rat × List INode × List Nat :=
  if truthy (S.var 0) then
    let r := inst1 S (some false) []
    (r.1, [.slot true [.mk [1] .on none r.2.1]], r.2.2)
  else (S, [.slot true []], [])

theorem instL_prog (C : UCtx Rat) (S : UState Rat) : MotionU.instL C S none [] prog1 = instP S := by
  simp only [prog1, MotionU.instL, instP, inst1]
  split <;> simp

/-- What `create` does with an instantiation. -/
def put (S : St Rat) (r : UState Rat × List INode × List Nat) : St Rat × List INode :=
  ({ S with u := r.1, effs := S.effs ++ r.2.2 }, r.2.1)

/-- `mount` of the template. -/
def mount1 (C : Ctx Rat) (env0 : List (Nat × Val)) (intro : Bool) : St Rat :=
  let r := put (init env0 intro) (instP (init env0 intro).u)
  finish C { r.1 with u := { r.1.u with tree := r.2, ie := true } }

theorem mount_eq {C : Ctx Rat} (hC : C.prog = prog1) (env0 : List (Nat × Val)) (intro : Bool) :
    mount C env0 intro = mount1 C env0 intro := by
  unfold mount mount1 create put
  rw [hC]; simp only [instL_prog]

theorem updL_kid (C : Ctx Rat) (S : St Rat) (path : List Nat) (ks : List INode) :
    updL C S path [.el 1 [both] none none []] ks = (S, ks) := by
  cases ks with
  | nil => simp [updL]
  | cons k ks => cases k <;> simp [updL]

/-- The update of the template. -/
def upd1 (C : Ctx Rat) (S : St Rat) (is : List INode) : St Rat × List INode :=
  match is with
  | [.slot sc us] =>
    let r := blockUpd C S (if truthy (S.u.var 0) then [[1]] else []) none
      (fun S _ => put S (inst1 S.u (some true) [])) (fun S _ ks => (S, ks)) us
    (r.1, [.slot sc r.2])
  | is => updL C S [] prog1 is

theorem updL_prog (C : Ctx Rat) (S : St Rat) (is : List INode) : updL C S [] prog1 is = upd1 C S is := by
  unfold upd1
  split
  · rename_i sc us
    have h1 : (fun S (_ : Val) => create C S (some true) [] [.el 1 [both] none none []]) =
        (fun S (_ : Val) => put S (inst1 S.u (some true) [])) := by
      funext S _; unfold create put; rw [instL_kid]
    simp only [prog1, updL, h1, updL_kid]
  · rfl

/-- A flush of the template. -/
def flush1 (C : Ctx Rat) (S : St Rat) (writes : List (Nat × Val)) : St Rat :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) w =>
    if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
  let S := { S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } }
  if S.u.failed then S else
  let r := upd1 C S S.u.tree
  finish C { r.1 with u := { r.1.u with tree := r.2 } }

theorem flush_eq {C : Ctx Rat} (hC : C.prog = prog1) (S : St Rat) (ws : List (Nat × Val)) :
    flush C S ws = flush1 C S ws := by
  unfold flush flush1
  rw [hC]; simp only [updL_prog]

theorem Reach.mount1 {C : Ctx Rat} (hC : C.prog = prog1) (env0 : List (Nat × Val)) (intro : Bool) :
    Reach C (mount1 C env0 intro) := by rw [← mount_eq hC]; exact .mount _ _
theorem Reach.flush1 {C : Ctx Rat} (hC : C.prog = prog1) {S : St Rat} (h : Reach C S) (ws : List (Nat × Val)) :
    Reach C (flush1 C S ws) := by rw [← flush_eq hC]; exact .flush h _

/-! ## A run -/

/-- A function with a delay, a duration, `css` and `tick`, and one without delay and duration; two keyframe
    intervals. -/
def exC : Ctx Rat where
  prog := prog1
  raws := [some { delay := some 20, duration := some 100, css := true, tick := true }, some { css := true, tick := true }]
  fns := [⟨false, false, [0]⟩, ⟨false, false, [1]⟩]
  kf := fun _ => 1

/-- Nothing is shown after `mount`. -/
def s0 : St Rat := mount1 exC [(0, []), (1, [0])] true
/-- A flush shows the element: an intro is requested, and waits for its delay. -/
def s1 : St Rat := flush1 exC s0 [(0, [1])]
/-- The intro starts. -/
def s2 : St Rat := frame exC s1 20
/-- The intro has played half of its duration. -/
def s3 : St Rat := frame exC s2 70
/-- A flush removes the element: an outro with the intro as its counterpart. -/
def s4 : St Rat := flush1 exC s3 [(0, [])]
/-- The outro starts from the progress 7/10 of the intro. -/
def s5 : St Rat := frame exC s4 90
/-- The outro has finished. -/
def s6 : St Rat := frame exC s5 300

theorem r0 : Reach exC s0 := .mount1 rfl _ _
theorem r1 : Reach exC s1 := r0.flush1 rfl _
theorem r2 : Reach exC s2 := r1.frame _ (by decide +kernel)
theorem r3 : Reach exC s3 := r2.frame _ (by decide +kernel)
theorem r4 : Reach exC s4 := r3.flush1 rfl _
theorem r5 : Reach exC s5 := r4.frame _ (by decide +kernel)
theorem r6 : Reach exC s6 := r5.frame _ (by decide +kernel)

/-- The state of a run, in a form that the kernel compares. -/
def look (S : St Rat) (r : Nat) : Option ((Bool × Bool × Bool) × Nat × Option Nat × Nat) :=
  (S.u.run? r).map (fun x => ((x.intro, x.active, x.aborted), x.cfg, x.cp, match x.phase with | .wait _ => 0 | .play _ => 1 | .fin => 2))

theorem of_look {S : St Rat} {r : Nat} {a b c : Bool} {d : Nat} {e : Option Nat} {f : Nat} (h : look S r = some ((a, b, c), d, e, f)) :
    ∃ x, S.u.run? r = some x ∧ x.intro = a ∧ x.active = b ∧ x.aborted = c ∧ x.cfg = d ∧ x.cp = e ∧
      (match x.phase with | .wait _ => 0 | .play _ => 1 | .fin => 2) = f := by
  unfold look at h
  cases hx : S.u.run? r with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨x, rfl, h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-- A list with an element that has a decidable property is split at it. -/
theorem split_any {l : List (Ent Rat)} {p : Ent Rat → Bool} (h : l.any p = true) : ∃ a e b, l = a ++ e :: b ∧ p e = true := by
  obtain ⟨e, he, hp⟩ := List.any_eq_true.mp h
  obtain ⟨a, b, hl⟩ := List.append_of_mem he
  exact ⟨a, e, b, hl, hp⟩

/-- `run_delay` (transition.run.delay): the log of `s2` has a start event. -/
example : ∃ l1 e l2 ev, s2.log = l1 ++ e :: l2 ∧ e.act = .begin ev := by
  obtain ⟨a, e, b, h, hp⟩ := split_any (l := s2.log) (p := fun e => e.act.isBegin) (by decide +kernel)
  cases hh : e.act with
  | begin ev => exact ⟨a, e, b, ev, h, hh⟩
  | _ => rw [hh] at hp; cases hp

/-- `run_starts` (transition.run.delay): the intro waits in `s1`. -/
example : ∃ x a, s1.u.run? 0 = some x ∧ x.phase = .wait a ∧ x.aborted = false := by
  obtain ⟨x, hx, -, -, h1, -, -, h2⟩ := of_look (S := s1) (r := 0) (a := true) (b := true) (c := false) (d := 0) (e := none) (f := 0) (by decide +kernel)
  cases hp : x.phase with
  | wait a => exact ⟨x, a, hx, hp, h1⟩
  | _ => rw [hp] at h2; cases h2

/-- The calls of `tick` and `css` with the first argument 1/2 and another kind: `run_u`, `run_ends`. -/
example : s6.log.any (fun e => match e.act with | .tick .frame t u => t == 1/2 && u == 1/2 | _ => false) = true := by decide +kernel
example : s6.log.any (fun e => match e.act with | .css .key t u => t == 7/20 && u == 13/20 | _ => false) = true := by decide +kernel
example : s6.log.any (fun e => match e.act with | .css .init t u => t == 0 && u == 1 | _ => false) = true := by decide +kernel

/-- `run_easing` (transition.run.easing) and `easing_default`: both runs have started in `s5`, the second one with a
    counterpart; the configuration has no easing. -/
example : (∃ x, s5.u.run? 1 = some x ∧ x.cp = some 0) ∧ (∃ e ∈ s5.sub 1, e.act.isBegin = true) ∧ exC.raws[0]?.isSome = true := by
  refine ⟨?_, by simpa using (show (s5.sub 1).any (fun e => e.act.isBegin) = true by decide +kernel), by decide +kernel⟩
  obtain ⟨x, hx, -, -, -, -, h, -⟩ := of_look (S := s5) (r := 1) (a := false) (b := true) (c := false) (d := 0) (e := some 0) (f := 1) (by decide +kernel)
  exact ⟨x, hx, h⟩

/-- `run_tick` and `run_tick_end` (transition.run.tick): the outro plays in `s5`, its run has a `tick`, and `s6` is
    a later frame, in which the outro has finished. -/
example : (∃ x tm, s5.u.run? 1 = some x ∧ x.phase = .play tm ∧ (exC.cfg x.cfg).tick = true) ∧ s5.u.now ≤ 300 ∧
    (look s6 1).map (·.2.2.2) = some 2 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  obtain ⟨x, hx, -, -, -, h1, -, h2⟩ := of_look (S := s5) (r := 1) (a := false) (b := true) (c := false) (d := 0) (e := some 0) (f := 1) (by decide +kernel)
  cases hp : x.phase with
  | play tm => exact ⟨x, tm, hx, hp, by rw [h1]; rfl⟩
  | _ => rw [hp] at h2; cases h2

/-- `run_final` (transition.run.tick): in `s6` the outro has finished and the deactivated intro has not, and both
    have a `tick`. -/
example : (look s6 1).map (·.2.2.2) = some 2 ∧ (look s6 0).map (·.2.2.2) = some 1 ∧ (exC.cfg 0).tick = true := by decide +kernel

/-- `events_order` (transition.events.order): the outro of `s6` has dispatched its end event. -/
example : ∃ x a e b ev, s6.u.run? 1 = some x ∧ s6.sub 1 = a ++ e :: b ∧ e.act = .finish ev := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (show (s6.u.run? 1).isSome = true by decide +kernel)
  obtain ⟨a, e, b, h, hp⟩ := split_any (l := s6.sub 1) (p := fun e => e.act.isFin) (by decide +kernel)
  cases hh : e.act with
  | finish ev => exact ⟨x, a, e, b, ev, hx, h, hh⟩
  | _ => rw [hh] at hp; cases hp

/-- A flush that shows the element with the function without delay and duration. -/
def z1 : St Rat := flush1 exC s0 [(0, [1]), (1, [1])]
theorem rz : Reach exC z1 := r0.flush1 rfl _

/-- `run_zero` and `request_zero` (transition.run.zero): the intro of `z1`, which has finished in the flush. -/
example : (∃ x, z1.u.run? 0 = some x ∧ (exC.cfg x.cfg).delay = 0 ∧ (exC.cfg x.cfg).duration = 0) ∧ (z1.sub 0).length = 4 := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨x, hx, -, -, -, h1, -⟩ := of_look (S := z1) (r := 0) (a := true) (b := true) (c := false) (d := 1) (e := none) (f := 2) (by decide +kernel)
  exact ⟨x, hx, by rw [h1]; rfl, by rw [h1]; rfl⟩

/-- `deactivated_no_end` (transition.events.deactivated): the intro is deactivated in `s4` and aborted in `s5`, before
    it finished, and `s6` is later. -/
example : (∃ x, s4.u.run? 0 = some x ∧ x.active = false ∧ x.phase ≠ .fin) ∧
    (∃ x, s5.u.run? 0 = some x ∧ x.aborted = true ∧ x.phase ≠ .fin) ∧ Later exC s4 s6 := by
  refine ⟨?_, ?_, (Later.refl.frame _ (by decide +kernel)).frame _ (by decide +kernel)⟩
  · obtain ⟨x, hx, -, h1, -, -, -, h2⟩ := of_look (S := s4) (r := 0) (a := true) (b := false) (c := false) (d := 0) (e := none) (f := 1) (by decide +kernel)
    exact ⟨x, hx, h1, fun h => by rw [h] at h2; cases h2⟩
  · obtain ⟨x, hx, -, -, h1, -, -, h2⟩ := of_look (S := s5) (r := 0) (a := true) (b := false) (c := true) (d := 0) (e := none) (f := 1) (by decide +kernel)
    exact ⟨x, hx, h1, fun h => by rw [h] at h2; cases h2⟩

/-- `reversed_no_end` (transition.events.deactivated): the outro of `s4` has a counterpart. -/
example : ∃ x, s4.u.run? 1 = some x ∧ x.cp = some 0 := by
  obtain ⟨x, hx, -, -, -, -, h, -⟩ := of_look (S := s4) (r := 1) (a := false) (b := true) (c := false) (d := 0) (e := some 0) (f := 0) (by decide +kernel)
  exact ⟨x, hx, h⟩

/-- `reversed_no_end_plain`: the request of this outro has a configuration that is not deferred. -/
example : (s4.sub 1).any (fun e => match e.act with | .request _ _ _ d => !d | _ => false) = true := by decide +kernel

/-- `reversal_counterpart`: in `s3` the manager of the element has an intro, and an outro request does not fail. -/
example : (s3.u.mgr? 0).any (fun x => x.dir.isOut && x.dir.isIn && x.introRun == some 0) = true ∧ s3.u.failed = false ∧
    0 < s3.u.runs.length ∧ (transitionOut exC 0 s3 0).u.failed = false := by decide +kernel
/-- The same for an intro request in `s5`, with the outro 1. -/
example : (s5.u.mgr? 0).any (fun x => x.dir.isOut && x.dir.isIn && x.outroRun == some 1) = true ∧ s5.u.failed = false ∧
    1 < s5.u.runs.length ∧ (transitionIn exC s5 0).u.failed = false := by decide +kernel

end SvelteRender.Pkg13Transitions05
