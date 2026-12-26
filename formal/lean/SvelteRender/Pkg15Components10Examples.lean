/-
  Annex D.6 (SvelteRender), work package 15-components-10: the hypotheses of the theorems are satisfiable.

  The program: the root shows the dynamic component element 1, whose component name expression is the state variable 0 and whose only argument is
  the state variable 1. Component 0 has an element with a local `in:` and a local `out:` directive and its prop as text, component 1 an
  element with its prop as text. The transition function returns a configuration that lasts 100.
-/
import SvelteRender.Pkg15Components10Where

namespace SvelteRender.Pkg15Components10.Examples

open SvelteRender.MotionU SvelteRender.MotionU.Live

def dirIn : UDir := ⟨true, false, false, 9, none⟩
def dirOut : UDir := ⟨false, true, false, 9, none⟩
def A : List CNode := [.el 2 [dirIn, dirOut] (.prop 0) []]
def B : List CNode := [.el 3 [] (.prop 0) []]
def root : List CNode := [.dyn 1 (.var 0) [.var 1] [A, B]]
def prog : Prog Rat := ⟨root, [{ Motion.Config.none with duration := 100, css := true }], [[0]]⟩
/-- Component 0 is shown first. -/
def init : List (Nat × Val) := [(0, [0]), (1, [5])]
/-- The event that shows component `i`. -/
def pick (i : Nat) : Event Rat := .set [(0, [i])]

theorem distinct : prog.Distinct := by unfold Prog.Distinct; decide +kernel

mutual
/-- Equality of trees, as a decision. -/
def sameL : List INode → List INode → Bool
  | [], [] => true
  | .el i ms k :: r, .el j ns l :: s => i == j && ms == ns && sameL k l && sameL r s
  | .slot a u :: r, .slot b v :: s => a == b && sameU u v && sameL r s
  | _, _ => false
def sameU : List IUnit → List IUnit → Bool
  | [], [] => true
  | .mk k st g ks :: r, .mk k' st' g' ks' :: s => k == k' && decide (st = st') && g == g' && sameL ks ks' && sameU r s
  | _, _ => false
end

mutual
theorem sameL_eq : ∀ a b : List INode, sameL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameL] at h
  | .el _ _ _ :: _, [], h => by simp [sameL] at h
  | .slot _ _ :: _, [], h => by simp [sameL] at h
  | .el _ _ _ :: _, .slot _ _ :: _, h => by simp [sameL] at h
  | .slot _ _ :: _, .el _ _ _ :: _, h => by simp [sameL] at h
  | .el i ms k :: r, .el j ns l :: s, h => by
    simp only [sameL, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, h.1.1.2, sameL_eq k l h.1.2, sameL_eq r s h.2]
  | .slot a u :: r, .slot b v :: s, h => by
    simp only [sameL, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, sameU_eq u v h.1.2, sameL_eq r s h.2]
theorem sameU_eq : ∀ a b : List IUnit, sameU a b = true → a = b
  | [], [], _ => rfl
  | [], .mk _ _ _ _ :: _, h => by simp [sameU] at h
  | .mk _ _ _ _ :: _, [], h => by simp [sameU] at h
  | .mk k st g ks :: r, .mk k' st' g' ks' :: s, h => by
    simp only [sameU, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, sameL_eq ks ks' h.1.2, sameU_eq r s h.2]
end

/-- The page after `mount` shows component 0, whose instance is the element instance 1. -/
theorem tree0 : (run prog init true []).S.tree =
    [.slot false [.mk [0] .on none [.el 0 [] [.slot false [.mk [0] .on none [.el 1 [] [.el 2 [0, 1] []]]]]]]] :=
  sameL_eq _ _ (by decide +kernel)

/-- After the switch to component 1 the first unit is being removed and the second one is shown. -/
theorem tree1 : (run prog init true [pick 1]).S.tree =
    [.slot false [.mk [0] .on none [.el 0 [] [.slot false [.mk [0] (.leaving 0) none [.el 1 [] [.el 2 [0, 1] []]],
      .mk [1] .on none [.el 3 [] [.el 4 [] []]]]]]]] :=
  sameL_eq _ _ (by decide +kernel)

/-- The dynamic component element 1 in the root instance. -/
theorem at_of {S : UState Rat} {us : List IUnit} (h : S.tree = [.slot false [.mk [0] .on none [.el 0 [] [.slot false us]]]]) :
    At 1 (.var 0) [.var 1] [A, B] prog.tmpl [] S.tree [(0, some [0])] [] us := by
  rw [h]
  exact .dynb (List.mem_singleton.mpr rfl) rfl .here

theorem along_one {P : Prog Rat} {p : Page Rat} {e : Event Rat} {G : (Nat → Val) → Prop} (h : G (step P p e).S.var) : Along P p [e] G := by
  intro pre e' hp
  cases pre with
  | nil => simp at hp; subst hp; exact h
  | cons a pre =>
    have := hp.length_le
    simp at this

/-- `dynamic_switch`: the element shows component 0 with an outro, an event selects component 1, and a frame follows. -/
example : ∃ us, At 1 (.var 0) [.var 1] [A, B] prog.tmpl [] (run prog init true []).S.tree [(0, some [0])] [] us ∧
    .mk [0] .on none [.el 1 [] [.el 2 [0, 1] []]] ∈ us ∧
    (∀ g ∈ [((0, some [0]) : Guard)], Guard.holds (run prog init true ([] ++ [pick 1])).S.var g) ∧
    (run prog init true ([] ++ [pick 1])).S.var ((Ref.var 0).at []) ≠ [0] ∧
    Along prog (run prog init true ([] ++ [pick 1])) [.frame 50]
      (fun E => (∀ g ∈ [((0, some [0]) : Guard)], Guard.holds E g) ∧ E ((Ref.var 0).at []) ≠ [0]) := by
  refine ⟨_, at_of tree0, List.mem_singleton.mpr rfl, ?_, by decide +kernel, along_one ⟨?_, by decide +kernel⟩⟩ <;>
  · intro g hg
    rw [List.mem_singleton] at hg; subst hg
    show UState.var _ 0 = [0]
    decide +kernel

/-- In that run the outro is requested and has not finished at 50, so both instances are in the document; it has finished at 100. -/
example : runsTo (run prog init true [pick 1]).S 0 = [(2, some 1, false, some 0)] ∧
    (run prog init true [pick 1, .frame 50]).S.els = [0, 1, 2, 3, 4] ∧ (run prog init true [pick 1, .frame 50, .frame 100]).S.els = [0, 3, 4] := by
  decide +kernel

/-- `Playing` is true at 50 and false at 100, and the element then has no unit of component 0. -/
example : Playing (run prog init true [pick 1, .frame 50]).S 0 ∧ ¬ Playing (run prog init true [pick 1, .frame 50, .frame 100]).S 0 := by
  constructor
  · have h : (run prog init true [pick 1, .frame 50]).S.runs.any (fun x => x.pend == some 0 && !x.phase.isFin) = true := by decide +kernel
    obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    exact ⟨x, hx, h.1, h.2⟩
  · rintro ⟨x, hx, h1, h2⟩
    have h : (run prog init true [pick 1, .frame 50, .frame 100]).S.runs.all (fun x => !(x.pend == some 0 && !x.phase.isFin)) = true := by decide +kernel
    have := List.all_eq_true.mp h x hx
    simp [h1, h2] at this

/-- `outros_unit`: the `out:` directive of the only element of component 0, the element instance 2, is directly in the content. -/
example : Dir A [.el 2 [0, 1] []] false 2 dirOut := .here (by simp)

/-- `dynamic_same`: the prop changes and the value is component 0 again. -/
example : Along prog (run prog init true []) [.set [(0, [0]), (1, [7])]]
    (fun E => (∀ g ∈ [((0, some [0]) : Guard)], Guard.holds E g) ∧ E ((Ref.var 0).at []) = [0]) := by
  refine along_one ⟨?_, by decide +kernel⟩
  intro g hg
  rw [List.mem_singleton] at hg; subst hg
  show UState.var _ 0 = [0]
  decide +kernel

/-- `dynamic_resume`: component 0 is still being removed, the element shows component 1, and the binding holds the instance 3 of it. -/
example : ∃ us, At 1 (.var 0) [.var 1] [A, B] prog.tmpl [] (run prog init true [pick 1]).S.tree [(0, some [0])] [] us ∧
    .mk [0] (.leaving 0) none [.el 1 [] [.el 2 [0, 1] []]] ∈ us ∧ .mk [1] .on none [.el 3 [] [.el 4 [] []]] ∈ us ∧
    (run prog init true [pick 1]).binds 1 = some 3 ∧
    (∀ g ∈ [((0, some [0]) : Guard)], Guard.holds (run prog init true ([pick 1] ++ [pick 0])).S.var g) ∧
    (run prog init true ([pick 1] ++ [pick 0])).S.var ((Ref.var 0).at []) = [0] := by
  refine ⟨_, at_of tree1, by simp, by simp, by decide +kernel, ?_, by decide +kernel⟩
  intro g hg
  rw [List.mem_singleton] at hg; subst hg
  show UState.var _ 0 = [0]
  decide +kernel

/-- `unmount_outro` and `unmount_none`: a page that has not been unmounted; with component 1 there is no transition at all. -/
example : (run prog init true []).prom = none ∧ (run prog init true [pick 1, .frame 100]).prom = none := by decide +kernel
example : ∀ m b y, Pkg13Transitions02.Holds (run prog [(0, [1]), (1, [5])] true []).S.tree b m →
    (run prog [(0, [1]), (1, [5])] true []).S.mgr? m = some y → (y.dir.global = true ∨ b = false) → y.dir.isOut = false := by
  intro m b y _ h
  have e : (run prog [(0, [1]), (1, [5])] true []).S.mgrs = [] := List.eq_nil_of_length_eq_zero (by decide +kernel)
  unfold UState.mgr? at h
  rw [e] at h; simp at h

/-- `mount_intro`: the default starts the intro of component 0, `intro: false` does not. -/
example : sigs (mounted prog init true).S = [(2, some 0, true, none)] ∧ sigs (mounted prog init false).S = [] := by decide +kernel

end SvelteRender.Pkg15Components10.Examples
