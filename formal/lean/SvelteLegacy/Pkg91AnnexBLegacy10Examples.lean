/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): programs that satisfy the hypotheses of the theorems of
  Pkg91AnnexBLegacy10Reqs and Pkg91AnnexBLegacy10Forward.
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Command
import SvelteLegacy.Pkg91AnnexBLegacy10Once

namespace SvelteLegacy.Pkg91AnnexBLegacy10.Examples

open SvelteLegacy (Modifier)

/-- A root with the `events` option for `x` and an element with a forwarding directive; its child has the directives
    `on:x={f1}`, `on:x` and `on:y|once={f2}`, and an element with a handler. -/
def P : Prog where
  insts
    | 0 => { events := [("x", 0)], init := [.mkDisp 0], children := [1] }
    | 1 => { parent := some 0, dirs := [⟨"x", [], some (.const 1)⟩, ⟨"x", [], none⟩, ⟨"y", [], some (.var 0)⟩], init := [.mkDisp 1, .mkBub 1] }
    | _ => {}
  els
    | 0 => { inst := 0, dirs := [⟨"x", [], none⟩, ⟨"x", [], some (.const 1)⟩] }
    | _ => { inst := 1, up := [0], dirs := [⟨"y", [], some (.const 2)⟩] }
  body
    | 1 => [.prevent]
    | _ => []
  vars := fun _ => some 2

/-- The same, with `once` on the first directive, and with other functions. -/
def Q : Prog where
  insts
    | 0 => { init := [.mkDisp 0], children := [1] }
    | 1 => { parent := some 0, dirs := [⟨"x", [.once], some (.const 0)⟩], init := [.mkDisp 1] }
    | _ => {}
  els := fun _ => { inst := 0, dirs := [⟨"x", [], some (.const 1)⟩, ⟨"y", [], some (.const 4)⟩] }
  body
    | 0 => [.dispatch 1 "x" .undef .absent]
    | 1 => [.handlers [some 2, none, some 3, some 2]]
    | 2 => [.throw 1]
    | 3 => [.stopI]
    | 4 => [.prevent, .mkDisp 5, .prevent]
    | _ => []
  vars := fun _ => none

theorem all_inits {A : Cmd → Prop} {P : Prog} (h0 : ∀ c ∈ (P.insts 0).init, A c) (h1 : ∀ c ∈ (P.insts 1).init, A c)
    (h2 : ∀ k, (P.insts (k + 2)).init = []) : ∀ k, ∀ c ∈ (P.insts k).init, A c
  | 0 => h0
  | 1 => h1
  | k + 2 => by rw [h2]; simp

/-- `Prog.Only still`, `Prog.Only (rooted P)` and `Plain` hold for `P`. -/
theorem P_still : P.Only still where
  body := fun f => match f with
    | 0 => by simp [P]
    | 1 => by simp [P, still]
    | f + 2 => by simp [P]
  init := all_inits (by simp [P, still]) (by simp [P, still]) fun _ => rfl

theorem P_rooted : P.Only (rooted P) where
  body := fun f => match f with
    | 0 => by simp [P]
    | 1 => by simp [P, rooted]
    | f + 2 => by simp [P]
  init := all_inits (by simp [P, rooted]) (by simp [P, rooted]) fun _ => rfl

theorem P_plain : Plain P where
  mods := fun k => match k with
    | 0 => by simp [P]
    | 1 => by simp [P]
    | k + 2 => by simp [P]
  parent := fun k p => match k with
    | 0 => by simp [P]
    | 1 => by simp only [P, Option.some.injEq]; omega
    | k + 2 => by simp [P]

/-- After the mount of `P`: a state with live and ready instances that satisfies the invariant. -/
def st1 : St := (step P 9 P.start (.mount 0)).2

theorem st1_good : Good P st1 := step_good P_rooted (good_start P) 9 _ trivial

example : st1.live 1 = true ∧ st1.ready 0 = true ∧ st1.disps 1 = some (.client 1) ∧ st1.bubs 1 = some 1 := by decide

/-- A dispatch from the child completes; the calls are `f1` of the directive and then `f0` of the `events` option,
    through the forwarding directive (hypotheses of `component_on`, `dispatch_exact`, `dispatch_spec`). -/
example : (dispatchFrom (run P 9) P none 0 1 "x" (.num 5) .absent st1).1 = .ok ∧
    (st1.listeners 1 "x").flatMap (expectOne st1 "x" (P.thisOf st1 1) st1.nev) =
      [⟨.comp 1 0, 1, .exports 1, 0⟩, ⟨.event 0 0, 0, .exports 1, 0⟩] := by decide

/-- The hypotheses of `mount_events`: one entry of the `events` option for `x`, and a dispatch that completes. -/
example : (P.insts 0).events[0]? = some ("x", 0) ∧ (P.insts 0).parent = none ∧
    (dispatchFrom (run P 9) P none 0 0 "x" .undef (.obj (.bool true) (.num 1)) st1).1 = .ok := by decide

/-- Null options: a TypeError with listeners, and true without. -/
example : (dispatchFrom (run P 9) P none 0 0 "x" .undef .null st1).1 = .thrown .typeError ∧
    (dispatchFrom (run P 9) P none 0 0 "z" .undef .null st1).1 = .ok := by decide

/-- The hypotheses of `on_called`: after `$on`, a later state in which the listener is not removed. -/
example : Later P 9 (step P 9 st1 (.on 0 "x" 2 0)).2 (step P 9 (step P 9 st1 (.on 0 "x" 2 0)).2 (.dispatch 0 "x" .undef .absent)).2 ∧
    st1.next ∉ (step P 9 (step P 9 st1 (.on 0 "x" 2 0)).2 (.dispatch 0 "x" .undef .absent)).2.removed :=
  ⟨.step _ (show rooted P (.dispatch 0 "x" .undef .absent) from trivial) (.refl _), by decide⟩

/-- The hypothesis of `off_not_called`: a variable that holds a remover. -/
example : (step P 9 st1 (.on 0 "x" 2 0)).2.removers 0 = some 0 := by decide

/-- A DOM event of `P` on a live element (`dom_event`), forwarded to the listener of the `events` option (`forward_element`):
    without a listener for the type the forwarding directive does nothing (`forward_none`). -/
example : (cmd (run P 9) P none 0 none (.dom 1 "x" true false) st1).1 = .ok ∧ st1.live (P.els 1).inst = true ∧
    (run P 9 (.listen (.dir (.elem 0 0) [] (.fwd 0)) (.elem 0) 0) none 0 (st1.create { ty := "x" })).1 = .ok ∧
    st1.listeners 0 "z" = [] := by decide

/-- The hypothesis of `dom_not_component`: no forwarding directive for `y` on the path of element 1. -/
example : ∀ e ∈ [1, 0], ∀ d ∈ (P.els e).dirs, d.ty = "y" → d.h ≠ none := by decide

/-- A bubbled handler that completes (`bubble_spec`). -/
example : (bubbleFrom (run P 9) P none 0 1 "x" 0 (st1.create { ty := "a", cancelable := true })).1 = .ok := by decide

/-- The hypothesis of `component_once`; the listener dispatches the event again, and is called once. -/
example : Modifier.once ∈ ((Q.insts 1).dirs[0]!).mods ∧
    callsVia (.comp 1 0) (exec Q 30 [.mount 0, .dispatch 1 "x" .undef .absent, .dispatch 1 "x" .undef .absent]).2.log = 1 := by decide

theorem Q_rooted : Q.Only (rooted Q) where
  body := fun f => match f with
    | 0 | 1 | 2 | 3 | 4 => by simp [Q, rooted]
    | f + 5 => by simp [Q]
  init := all_inits (by simp [Q, rooted]) (by simp [Q, rooted]) fun _ => rfl

/-- The hypotheses of `component_once_called`: the listener dispatches the event that calls it again. -/
example (st' : St) (h : cmd (run Q 9) Q none 0 none (.dispatch 1 "x" .undef .absent) (exec Q 9 [.mount 0]).2 = (.ok, st')) :
    callsVia (.comp 1 0) st'.log = 1 :=
  component_once_called Q_rooted 9 1 0 0 0 ⟨"x", [.once], some (.const 0)⟩ rfl rfl rfl (by simp) (by simp) [.mount 0]
    (by simp [rooted]) _ st' (Prod.ext (by decide) rfl) (by decide) 9 none 0 none 1 .undef .absent (by decide) h

example : (cmd (run Q 9) Q none 0 none (.dispatch 1 "x" .undef .absent) (exec Q 9 [.mount 0]).2).1 = .ok := by decide

/-- A dispatch that throws (`dispatch_spec`): the exception is that of the last function called. -/
example : (dispatchFrom (run { Q with body := fun _ => [.throw 7] } 9) Q none 0 1 "x" .undef .absent (exec Q 9 [.mount 0]).2).1 =
    .thrown (.user 7) := by decide

/-- `handlers`: the third argument stops, so the last one is not called, and one microtask rethrows the exception. -/
example : (exec Q 30 [.mount 0, .dom 0 "x" false false]).2.log.filterMap
      (fun | .call l c _ => some (l, c.f) | _ => none) = [(0, 1), (1, 2), (1, 3)] ∧
    (exec Q 30 [.mount 0, .dom 0 "x" false false]).2.log.getLast? = some (.later (.user 1)) := by decide

/-- The hypothesis of `create_in_function`: a function that reaches `createEventDispatcher`. -/
example : Q.body 4 = [.prevent] ++ .mkDisp 5 :: [.prevent] ∧
    (each (cmd (run Q 5) Q none 1 (some (.elem 0, 0))) [.prevent] (Q.start.push (.call 0 ⟨.elem 0 1, 4, .elem 0, 0⟩ (Q.start.evs 0)))).1 = .ok := by decide

/-- The hypothesis of `dce_completes`. -/
example : ∀ f, ∀ c ∈ P.body f, quiet c := fun f => match f with
  | 0 => by simp [P]
  | 1 => by simp [P, quiet]
  | f + 2 => by simp [P]

/-- Server rendering of `P`: the scripts run and nothing is called. -/
example : (exec { P with server := true } 30 [.mount 0]).2.log = [] ∧
    (exec { P with server := true } 30 [.mount 0]).2.disps 1 = some .noop := by decide

end SvelteLegacy.Pkg91AnnexBLegacy10.Examples
