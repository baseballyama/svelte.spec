/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: the hypotheses of the theorems of
  `Pkg13Transitions07Reqs.lean` and `Pkg13Transitions07Go.lean` can be satisfied. The states with a `transition:` directive are those of
  `Pkg13Transitions05Examples.lean`; those of an element with `in:` and `out:` are computed here in the same way.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Go
import SvelteRender.Pkg13Transitions06Examples

namespace SvelteRender.Pkg13Transitions07

open SvelteRender.Motion (Timing)
open SvelteRender.MotionU (UNode UDir UMgr URun UState UCtx INode IUnit Val truthy tOfL)
open SvelteRender.Pkg13Transitions03 (It itsL mansI)
open SvelteRender.Pkg13Transitions05 (Ctx St Reach Later look of_look init create finish flush mount blockUpd updL frame exC s1 s3 s4 s5 s6 r1 r3 r4 r5 r6 flush1 flush_eq transitionIn transitionOut)

/-- The managers of the units that are being removed. -/
def lvs (S : St Rat) : List Nat := (itsL S.u.tree).flatMap (fun it => match it with
  | .lv kids => tOfL S.u true kids
  | .node .. => [])

theorem removing_of {S : St Rat} {m : Nat} (h : (lvs S).contains m = true) : Removing S m := by
  have h : m ∈ lvs S := by simpa using h
  obtain ⟨it, h1, h2⟩ := List.mem_flatMap.mp h
  cases it with
  | node a b => cases h2
  | lv kids => exact ⟨kids, h1, h2⟩

/-- An element directly in the unit with the key 1 of an if block, the only node of the content. -/
def top (l : List INode) : Option (Nat × List Nat) := match l with
  | [.slot _ [.mk [1] _ _ (.el iid ms _ :: _)]] => some (iid, ms)
  | _ => none

theorem sel_of {val : Nat → Val} {l : List INode} {iid : Nat} {ms : List Nat} {ds : List UDir} (h : top l = some (iid, ms)) (hv : truthy (val 0) = true) :
    Sel val [.ifb 0 0 [.el 1 ds none none []]] l iid ms := by
  unfold top at h
  split at h
  · cases h; exact .ifb hv (List.mem_singleton.mpr rfl) .here
  · cases h

theorem get_mgr {S : St Rat} {m : Nat} {p : UMgr → Bool} (h : (S.u.mgr? m).any p = true) : ∃ y, S.u.mgr? m = some y ∧ p y = true := by
  cases hy : S.u.mgr? m with
  | none => rw [hy] at h; cases h
  | some y => rw [hy] at h; exact ⟨y, rfl, h⟩

/-- `intro_to_outro` (transition.reverse.intro-to-outro): the element of `s4` is being removed, and its intro 0 plays; the outro 1 waits. -/
example : s4.u.failed = false ∧ Removing s4 0 ∧ (s4.u.mgr? 0).any (fun y => y.dir.isOut) = true ∧
    (look s4 0) = some ((true, false, false), 0, none, 1) ∧ (s4.u.runs.map (fun x => (x.intro, x.mgr))) = [(true, some 0), (false, some 0)] :=
  ⟨by decide +kernel, removing_of (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `OutroFrom`: in `s5` the outro has started. -/
example : Later exC s4 s5 ∧ (s5.sub 1).any (fun e => e.act.isBegin) = true := ⟨.frame .refl _ (by decide +kernel), by decide +kernel⟩

/-- `reverse_delay` (transition.reverse.delay): on a frame at 80 the outro 1 still waits, with the intro 0 as its counterpart, which plays. -/
example : (look (frame exC s4 80) 1) = some ((false, true, false), 0, some 0, 0) ∧ (look s4 0).map (·.2.2.2) = some 1 ∧ s4.u.now ≤ 80 := by decide +kernel

/-- The flush that selects the content of `s5` again. -/
def s7 : St Rat := flush1 exC s5 [(0, [1])]
theorem s7_eq : flush exC s5 [(0, [1])] = s7 := flush_eq rfl _ _

/-- `outro_to_intro` (transition.reverse.outro-to-intro): the element of `s5` is being removed, and the flush selects it. -/
example : (flush exC s5 [(0, [1])]).u.failed = false ∧ (∃ iid ms, Sel (flush exC s5 [(0, [1])]).u.var exC.prog s5.u.tree iid ms ∧ 0 ∈ ms) ∧ Removing s5 0 ∧
    (s5.u.mgr? 0).any (fun y => y.dir.isIn && y.dir.isOut) = true := by
  rw [s7_eq]
  exact ⟨by decide +kernel, ⟨0, [0], sel_of (by decide +kernel) (by decide +kernel), by simp⟩, removing_of (by decide +kernel), by decide +kernel⟩

/-- `IntroFrom`: after a frame at 120 the new intro has started. -/
example : Later exC s7 (frame exC s7 120) ∧ ((frame exC s7 120).sub 2).any (fun e => e.act.isBegin) = true := ⟨.frame .refl _ (by decide +kernel), by decide +kernel⟩

/-- `direction` and `stop_held` (transition.stop): the content of `s6` has been destroyed, and its manager holds the outro 1. -/
example : (∃ x, s6.u.run? 1 = some x ∧ x.mgr = some 0) ∧ (s6.u.mgr? 0).any (fun y => !y.alive && y.outroRun == some 1) = true := by
  refine ⟨?_, by decide +kernel⟩
  cases h : s6.u.run? 1 with
  | none => exact absurd (show (s6.u.run? 1).isSome = true by decide +kernel) (by rw [h]; simp)
  | some x =>
    have : (s6.u.run? 1).map (·.mgr) = some (some 0) := by decide +kernel
    rw [h] at this; simp at this; exact ⟨x, rfl, this⟩

/-! ## `in:` and `out:` -/

/-- `in:v1`. -/
abbrev onlyIn : UDir := ⟨true, false, false, 1, none⟩
/-- `out:v1`. -/
abbrev onlyOut : UDir := ⟨false, true, false, 1, none⟩
/-- `{#if v0}<p in:v1 out:v1>{/if}`. -/
abbrev progIO : List UNode := [.ifb 0 0 [.el 1 [onlyIn, onlyOut] none none []]]

/-- The instantiation of the element. -/
def inst1 (S : UState Rat) (inn : Option Bool) (path : List Nat) : UState Rat × List INode × List Nat :=
  let a := MotionU.newEl S 1 path none
  let b := MotionU.newMgrs a.1 a.2 [onlyIn, onlyOut] inn
  (b.1, [.el a.2 b.2.1 []], b.2.2)

theorem instL_kid (C : UCtx Rat) (S : UState Rat) (inn : Option Bool) (path : List Nat) :
    MotionU.instL C S inn path [.el 1 [onlyIn, onlyOut] none none []] = inst1 S inn path := by
  simp [MotionU.instL, inst1]

/-- The instantiation of the template. -/
def instP (S : UState Rat) : UState Rat × List INode × List Nat :=
  if truthy (S.var 0) then
    let r := inst1 S (some false) []
    (r.1, [.slot true [.mk [1] .on none r.2.1]], r.2.2)
  else (S, [.slot true []], [])

theorem instL_prog (C : UCtx Rat) (S : UState Rat) : MotionU.instL C S none [] progIO = instP S := by
  simp only [progIO, MotionU.instL, instP, inst1]
  split <;> simp

/-- What `create` does with an instantiation. -/
def put (S : St Rat) (r : UState Rat × List INode × List Nat) : St Rat × List INode :=
  ({ S with u := r.1, effs := S.effs ++ r.2.2 }, r.2.1)

/-- `mount` of the template. -/
def mount1 (C : Ctx Rat) (env0 : List (Nat × Val)) (intro : Bool) : St Rat :=
  let r := put (init env0 intro) (instP (init env0 intro).u)
  finish C { r.1 with u := { r.1.u with tree := r.2, ie := true } }

theorem mount_eq {C : Ctx Rat} (hC : C.prog = progIO) (env0 : List (Nat × Val)) (intro : Bool) :
    mount C env0 intro = mount1 C env0 intro := by
  unfold mount mount1 create put
  rw [hC]; simp only [instL_prog]

theorem updL_kid (C : Ctx Rat) (S : St Rat) (path : List Nat) (ks : List INode) :
    updL C S path [.el 1 [onlyIn, onlyOut] none none []] ks = (S, ks) := by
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
  | is => updL C S [] progIO is

theorem updL_prog (C : Ctx Rat) (S : St Rat) (is : List INode) : updL C S [] progIO is = upd1 C S is := by
  unfold upd1
  split
  · rename_i sc us
    have h1 : (fun S (_ : Val) => create C S (some true) [] [.el 1 [onlyIn, onlyOut] none none []]) =
        (fun S (_ : Val) => put S (inst1 S.u (some true) [])) := by
      funext S _; unfold create put; rw [instL_kid]
    simp only [progIO, updL, h1, updL_kid]
  · rfl

/-- A flush of the template. -/
def flush1 (C : Ctx Rat) (S : St Rat) (writes : List (Nat × Val)) : St Rat :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) w =>
    if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
  let S := { S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } }
  if S.u.failed then S else
  let r := upd1 C S S.u.tree
  finish C { r.1 with u := { r.1.u with tree := r.2 } }

theorem flush_eq {C : Ctx Rat} (hC : C.prog = progIO) (S : St Rat) (ws : List (Nat × Val)) :
    flush C S ws = flush1 C S ws := by
  unfold flush flush1
  rw [hC]; simp only [updL_prog]

theorem reachMount {C : Ctx Rat} (hC : C.prog = progIO) (env0 : List (Nat × Val)) (intro : Bool) :
    Reach C (mount1 C env0 intro) := by rw [← mount_eq hC]; exact .mount _ _
theorem reachFlush {C : Ctx Rat} (hC : C.prog = progIO) {S : St Rat} (h : Reach C S) (ws : List (Nat × Val)) :
    Reach C (flush1 C S ws) := by rw [← flush_eq hC]; exact .flush h _

/-- The context of `Pkg13Transitions05Examples.lean` with this template. -/
def ioC : Ctx Rat := { exC with prog := progIO }

/-- Nothing is shown after `mount`. -/
def i0 : St Rat := mount1 ioC [(0, []), (1, [0])] true
/-- A flush shows the element, and the intro starts. -/
def i1 : St Rat := flush1 ioC i0 [(0, [1])]
def i2 : St Rat := frame ioC i1 20
/-- The element is removed while the intro plays. -/
def i3 : St Rat := flush1 ioC i2 [(0, [])]
/-- The outro starts; both play. -/
def i4 : St Rat := frame ioC i3 60
/-- The element is selected again. -/
def i5 : St Rat := flush1 ioC i4 [(0, [1])]

theorem q0 : Reach ioC i0 := reachMount rfl _ _
theorem q1 : Reach ioC i1 := reachFlush rfl q0 _
theorem q2 : Reach ioC i2 := q1.frame _ (by decide +kernel)
theorem q3 : Reach ioC i3 := reachFlush rfl q2 _
theorem q4 : Reach ioC i4 := q3.frame _ (by decide +kernel)

/-- `in_continues` (transition.inout.continue): in `i4` the element is being removed, and its intro 0, the only run of the manager 0, plays
    alongside the outro 1. -/
example : i4.u.failed = false ∧ (mansI (itsL i4.u.tree)).contains 0 = true ∧ (lvs i4).contains 0 = true ∧ (i4.u.mgr? 0).any (fun y => !y.dir.isOut) = true ∧
    (look i4 0) = some ((true, true, false), 0, none, 1) ∧ (look i4 1) = some ((false, true, false), 0, none, 1) ∧
    i4.u.runs.map (·.mgr) = [some 0, some 1] := by decide +kernel
/-- It finishes at 120, and then `introend` has been dispatched. -/
example : (look (frame ioC i4 125) 0).map (·.2.2.2) = some 2 := by decide +kernel

/-- `provides` (transition.direction): the requests for the intro and the outro of the element of `i2` do not throw. -/
example : i2.u.failed = false ∧ (transitionIn ioC i2 0).u.failed = false ∧ (transitionOut ioC 0 i2 1).u.failed = false := by decide +kernel

/-- `out_leaves_in`. -/
example : (i2.u.mgr? 0).any (fun y => !y.dir.isOut) = true := by decide +kernel

theorem i5_eq : flush ioC i4 [(0, [1])] = i5 := flush_eq rfl _ _

/-- `inout_restart` (transition.inout.restart): the flush after `i4` selects the element, whose transitions 0 (`in:`) and 1 (`out:`) are being removed. -/
example : (flush ioC i4 [(0, [1])]).u.failed = false ∧ (∃ iid ms, Sel (flush ioC i4 [(0, [1])]).u.var ioC.prog i4.u.tree iid ms ∧ 0 ∈ ms ∧ 1 ∈ ms) ∧
    Removing i4 0 ∧ Removing i4 1 ∧ (i4.u.mgr? 0).any (fun y => y.dir.isIn && !y.dir.isOut) = true ∧ (i4.u.mgr? 1).any (fun y => !y.dir.isIn && y.dir.isOut) = true := by
  rw [i5_eq]
  exact ⟨by decide +kernel, ⟨0, [0, 1], sel_of (by decide +kernel) (by decide +kernel), by simp, by simp⟩, removing_of (by decide +kernel), removing_of (by decide +kernel),
    by decide +kernel, by decide +kernel⟩

/-- `aborted_silent`: the outro of `i5` is aborted. -/
example : (look i5 1).map (·.1) = some (false, true, true) := by decide +kernel

/-- As `top`, for a unit that is shown. -/
def topOn (l : List INode) : Option (Nat × List Nat) := match l with
  | [.slot _ [.mk [1] .on _ (.el iid ms _ :: _)]] => some (iid, ms)
  | _ => none

theorem shn_of {l : List INode} {iid : Nat} {ms : List Nat} (h : topOn l = some (iid, ms)) : Shn l iid ms := by
  unfold topOn at h
  split at h
  · cases h; exact .unit (List.mem_singleton.mpr rfl) .here
  · cases h

theorem i3_eq : flush ioC i2 [(0, [])] = i3 := flush_eq rfl _ _

/-- `in_untouched` (transition.inout.continue): the flush after `i2` removes the element, whose intro 0 plays and is the only run. The element
    is still in the tree. -/
example : (flush ioC i2 [(0, [])]).u.failed = false ∧ Shn i2.u.tree 0 [0, 1] ∧ (i2.u.mgr? 0).any (fun y => !y.dir.isOut) = true ∧
    (mansI (itsL (flush ioC i2 [(0, [])]).u.tree)).contains 0 = true ∧ Removing (flush ioC i2 [(0, [])]) 0 ∧
    (look i2 0).map (·.2.2.2) = some 1 ∧ i2.u.runs.map (·.mgr) = [some 0] := by
  rw [i3_eq]
  exact ⟨by decide +kernel, shn_of (by decide +kernel), by decide +kernel, by decide +kernel, removing_of (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- `delay_keeps` (transition.reverse.delay), `flush_plays` and `frame_plays`: in `s4` the outro 1 waits with the counterpart 0, which plays and is not aborted. -/
example : look s4 1 = some ((false, true, false), 0, some 0, 0) ∧ (look s4 0).map (fun x => (x.1.2.2, x.2.2.2)) = some (false, 1) := by decide +kernel

/-- `in_one` (transition.inout.restart): `i5` has two intros of the manager 0; the first one is aborted, the second one is in progress. -/
example : i5.u.runs.map (fun x => (x.mgr, x.intro, x.aborted)) = [(some 0, true, true), (some 1, false, true), (some 0, true, false)] := by decide +kernel

end SvelteRender.Pkg13Transitions07
