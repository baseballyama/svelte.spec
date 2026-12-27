/-
  Annex D.6 (SvelteRender), work package 13-transitions-11: the hypotheses of the theorems of `Pkg13Transitions11Reqs.lean` can
  be satisfied, by the content of the tests `stop-waiting-reversals`: an element whose transition is reversed twice during its delay, in a
  block that is then removed without waiting. As in `Pkg13Transitions05Examples.lean`, the states are given by equations for the template.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions11Reqs
import SvelteRender.Pkg13Transitions07Examples

namespace SvelteRender.Pkg13Transitions11

open SvelteRender.MotionU (UNode UDir UMgr URun UState UCtx INode IUnit Val truthy)
open SvelteRender.Pkg13Transitions05 (Ctx St Reach Later look of_look init create finish flush mount blockUpd updL frame exC)

/-- `transition:v2`. -/
abbrev bi : UDir := ⟨true, true, false, 2, none⟩
/-- `<p transition:v2>`. -/
abbrev kid : List UNode := [.el 2 [bi] none none []]
/-- `{#if v1}<p transition:v2>{/if}`. -/
abbrev inner : List UNode := [.ifb 1 1 kid]
/-- `{#if v0}<div>{#if v1}<p transition:v2>{/if}</div>{/if}`. -/
abbrev progN : List UNode := [.ifb 0 0 [.el 1 [] none none inner]]

/-- The instantiation of the inner element. -/
def instK (S : UState Rat) (inn : Option Bool) (path : List Nat) : UState Rat × List INode × List Nat :=
  let a := MotionU.newEl S 2 path none
  let b := MotionU.newMgrs a.1 a.2 [bi] inn
  (b.1, [.el a.2 b.2.1 []], b.2.2)
theorem instL_kid (C : UCtx Rat) (S : UState Rat) (inn : Option Bool) (path : List Nat) : MotionU.instL C S inn path kid = instK S inn path := by
  simp [MotionU.instL, instK]

/-- The instantiation of the inner block. -/
def instI (S : UState Rat) (path : List Nat) : UState Rat × List INode × List Nat :=
  if truthy (S.var 1) then
    let r := instK S (some false) path
    (r.1, [.slot true [.mk [1] .on none r.2.1]], r.2.2)
  else (S, [.slot true []], [])
theorem instL_inner (C : UCtx Rat) (S : UState Rat) (inn : Option Bool) (path : List Nat) : MotionU.instL C S inn path inner = instI S path := by
  simp only [inner, MotionU.instL, instI, instK]
  split <;> simp

/-- The instantiation of the outer element. -/
def instO (S : UState Rat) (inn : Option Bool) (path : List Nat) : UState Rat × List INode × List Nat :=
  let a := MotionU.newEl S 1 path none
  let b := MotionU.newMgrs a.1 a.2 [] inn
  let c := instI b.1 path
  (c.1, [.el a.2 b.2.1 c.2.1], b.2.2 ++ c.2.2)
theorem instL_outer (C : UCtx Rat) (S : UState Rat) (inn : Option Bool) (path : List Nat) :
    MotionU.instL C S inn path [.el 1 [] none none inner] = instO S inn path := by
  rw [MotionU.instL]
  simp only [instL_inner, MotionU.instL, instO, List.append_nil]

/-- The instantiation of the template. -/
def instP (S : UState Rat) : UState Rat × List INode × List Nat :=
  if truthy (S.var 0) then
    let r := instO S (some false) []
    (r.1, [.slot true [.mk [1] .on none r.2.1]], r.2.2)
  else (S, [.slot true []], [])
theorem instL_prog (C : UCtx Rat) (S : UState Rat) : MotionU.instL C S none [] progN = instP S := by
  unfold progN instP
  rw [MotionU.instL]
  simp only [instL_outer, MotionU.instL]
  split <;> simp

/-- What `create` does with an instantiation. -/
def put (S : St Rat) (r : UState Rat × List INode × List Nat) : St Rat × List INode :=
  ({ S with u := r.1, effs := S.effs ++ r.2.2 }, r.2.1)

/-- `mount` of the template. -/
def mount1 (C : Ctx Rat) (env0 : List (Nat × Val)) (intro : Bool) : St Rat :=
  let r := put (init env0 intro) (instP (init env0 intro).u)
  finish C { r.1 with u := { r.1.u with tree := r.2, ie := true } }
theorem mount_eq {C : Ctx Rat} (hC : C.prog = progN) (env0 : List (Nat × Val)) (intro : Bool) : mount C env0 intro = mount1 C env0 intro := by
  unfold mount mount1 create put
  rw [hC]; simp only [instL_prog]

theorem updL_kid (C : Ctx Rat) (S : St Rat) (path : List Nat) (ks : List INode) : updL C S path kid ks = (S, ks) := by
  cases ks with
  | nil => simp [updL]
  | cons k ks => cases k <;> simp [updL]

/-- The update of the inner block. -/
def updI (C : Ctx Rat) (S : St Rat) (is : List INode) : St Rat × List INode :=
  match is with
  | [.slot sc us] =>
    let r := blockUpd C S (if truthy (S.u.var 1) then [[1]] else []) none (fun S _ => put S (instK S.u (some true) [])) (fun S _ ks => (S, ks)) us
    (r.1, [.slot sc r.2])
  | is => updL C S [] inner is
theorem updL_inner (C : Ctx Rat) (S : St Rat) (is : List INode) : updL C S [] inner is = updI C S is := by
  unfold updI
  split
  · have h1 : (fun S (_ : Val) => create C S (some true) [] kid) = (fun S (_ : Val) => put S (instK S.u (some true) [])) := by
      funext S _; unfold create put; rw [instL_kid]
    simp only [inner, updL, h1, updL_kid]
  · rfl

/-- The update of the outer element. -/
def updO (C : Ctx Rat) (S : St Rat) (is : List INode) : St Rat × List INode :=
  match is with
  | [.el iid ms kids] => let a := updI C S kids; (a.1, [.el iid ms a.2])
  | is => updL C S [] [.el 1 [] none none inner] is
theorem updL_outer (C : Ctx Rat) (S : St Rat) (is : List INode) : updL C S [] [.el 1 [] none none inner] is = updO C S is := by
  unfold updO
  split
  · rw [updL]; simp only [updL_inner, updL]
  · rfl

/-- The update of the template. -/
def upd1 (C : Ctx Rat) (S : St Rat) (is : List INode) : St Rat × List INode :=
  match is with
  | [.slot sc us] =>
    let r := blockUpd C S (if truthy (S.u.var 0) then [[1]] else []) none (fun S _ => put S (instO S.u (some true) [])) (fun S _ ks => updO C S ks) us
    (r.1, [.slot sc r.2])
  | is => updL C S [] progN is
theorem updL_prog (C : Ctx Rat) (S : St Rat) (is : List INode) : updL C S [] progN is = upd1 C S is := by
  unfold upd1
  split
  · have h1 : (fun S (_ : Val) => create C S (some true) [] [.el 1 [] none none inner]) = (fun S (_ : Val) => put S (instO S.u (some true) [])) := by
      funext S _; unfold create put; rw [instL_outer]
    unfold progN
    rw [updL]
    simp only [h1, updL_outer, updL]
  · rfl

/-- A flush of the template. -/
def flush1 (C : Ctx Rat) (S : St Rat) (writes : List (Nat × Val)) : St Rat :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) w =>
    if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
  let S := { S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } }
  if S.u.failed then S else
  let r := upd1 C S S.u.tree
  finish C { r.1 with u := { r.1.u with tree := r.2 } }
theorem flush_eq {C : Ctx Rat} (hC : C.prog = progN) (S : St Rat) (ws : List (Nat × Val)) : flush C S ws = flush1 C S ws := by
  unfold flush flush1
  rw [hC]; simp only [updL_prog]

/-- The context of `Pkg13Transitions05Examples.lean`, a delay of 20 and a duration of 100, with this template. -/
def nC : Ctx Rat := { exC with prog := progN }

theorem reachFlush {S : St Rat} (h : Reach nC S) (ws : List (Nat × Val)) : Reach nC (flush1 nC S ws) := by
  rw [← flush_eq rfl]; exact .flush h _
theorem laterFlush {S S' : St Rat} (h : Later nC S S') (ws : List (Nat × Val)) : Later nC S (flush1 nC S' ws) := by
  rw [← flush_eq rfl]; exact .flush h _

/-- The outer block is shown and the inner one is not. -/
def n0 : St Rat := mount1 nC [(0, [1]), (1, []), (2, [0])] true
/-- The inner block is shown: the intro 0 waits, and it plays from 20. -/
def n1 : St Rat := frame nC (flush1 nC n0 [(1, [1])]) 20
/-- The inner block is removed at 50: the outro 1 waits until 70 to replace the intro. -/
def n2 : St Rat := flush1 nC (frame nC n1 50) [(1, [])]
/-- The inner block is selected again at 55: the intro 2 waits until 75 to replace the outro, which has not started. -/
def n3 : St Rat := frame nC (flush1 nC (frame nC n2 55) [(1, [1])]) 60
/-- The outer block is removed. -/
def n4 : St Rat := flush1 nC n3 [(0, [])]
/-- A frame after the time at which every run would have finished. -/
def n5 : St Rat := frame nC n4 500

theorem q0 : Reach nC n0 := by unfold n0; rw [← mount_eq rfl]; exact .mount _ _
theorem q1 : Reach nC n1 := (reachFlush q0 _).frame _ (by decide +kernel)
theorem q2 : Reach nC n2 := reachFlush (q1.frame _ (by decide +kernel)) _
theorem q3 : Reach nC n3 := (reachFlush (q2.frame _ (by decide +kernel)) _).frame _ (by decide +kernel)
theorem q4 : Reach nC n4 := reachFlush q3 _

/-- In `n3` the intro 0 plays, the outro 1 waits to replace it and the intro 2 waits to replace the outro. The manager holds the runs 2 and 1,
    and not the run 0. -/
example : look n3 0 = some ((true, false, false), 0, none, 1) ∧ look n3 1 = some ((false, false, false), 0, some 0, 0) := by decide +kernel
example : look n3 2 = some ((true, true, false), 0, some 1, 0) ∧ (n3.u.mgr? 0).any (fun y => y.introRun == some 2 && y.outroRun == some 1) = true := by decide +kernel

/-- The hypotheses of `stop`, `stop_replaced` and `stop_later` (transition.stop): the content of the manager 0 is in `n3` and not in `n4`, its three runs had not
    finished, and `n5` is later. -/
example : (mL n3.u.tree).contains 0 = true ∧ (mL n4.u.tree).contains 0 = false ∧ n4.u.runs.map (·.mgr) = [some 0, some 0, some 0] ∧
    n4.u.runs.map (·.cp) = [none, some 0, some 1] ∧ (n4.u.runs.all (fun x => !(x.phase matches .fin))) = true ∧
    n4.u.failed = false := by decide +kernel
example : Later nC n3 n4 ∧ Later nC n4 n5 := ⟨laterFlush .refl _, .frame .refl _ (by decide +kernel)⟩

/-- What `stop` says, computed: the three runs are aborted, and a later frame adds nothing to the log. Without the destruction the log grows. -/
example : n4.u.runs.map (·.aborted) = [true, true, true] ∧ n5.log.length = n4.log.length ∧ (frame nC n3 500).log.length ≠ n3.log.length := by decide +kernel

/-- The state of the flush of `n4` before its first sweep. -/
def pre4 : St Rat :=
  let S := { n3 with step := n3.step + 1, effs := [], u := { n3.u with env := [(0, [])] ++ n3.u.env, view := [(0, [1])], ie := true } }
  let r := upd1 nC S S.u.tree
  { r.1 with u := { r.1.u with tree := r.2 } }

/-- The hypotheses of `stop_sweep` (transition.stop): the first sweep of this flush takes the content of the manager 0 out of the tree. -/
example : (mL pre4.u.tree).contains 0 = true ∧ (mL (MotionU.sweep pre4.u).tree).contains 0 = false ∧
    (pre4.u.run? 0).any (fun x => x.mgr == some 0 && !x.aborted && x.styled) = true := by decide +kernel

/-- The hypotheses of `stop_unmount` (transition.stop): `n3` is reachable (`q3`), and `unmount` aborts its three runs, of which the manager does not hold the first. A
    later frame adds nothing to the log, and without `unmount` it would. -/
example : Later nC (unmount n3) (frame nC (unmount n3) 500) ∧ n3.u.runs.map (fun x => (x.mgr, x.aborted)) = [(some 0, false), (some 0, false), (some 0, false)] ∧
    (unmount n3).u.runs.map (·.aborted) = [true, true, true] ∧ (frame nC (unmount n3) 500).log.length = n3.log.length ∧
    (frame nC n3 500).log.length ≠ n3.log.length := ⟨.frame .refl _ (by decide +kernel), by decide +kernel⟩

/-- The state `n1`, in which the intro 0 plays, when a transition function has thrown in the flush. -/
def fail1 : St Rat := { n1 with u := { n1.u with failed := true } }
/-- The hypotheses of `stop_failed` (transition.stop): the boundary has failed while the intro 0 plays. -/
example : (Pkg13Transitions05.runEffs nC fail1).u.failed = true ∧ (mL (Pkg13Transitions05.runEffs nC fail1).u.tree).contains 0 = true ∧
    ((Pkg13Transitions05.runEffs nC fail1).u.run? 0).any (fun x => x.mgr == some 0 && !x.aborted) = true := by decide +kernel

end SvelteRender.Pkg13Transitions11
