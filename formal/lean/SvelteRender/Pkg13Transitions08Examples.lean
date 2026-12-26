/-
  Annex D.6 (SvelteRender), package 13-transitions-08: the hypotheses of the theorems of
  `Pkg13Transitions08Reqs.lean` and `Pkg13Transitions08Settle.lean` can be met, each example by the evaluation of the definitions that the
  command runs.
-/
import SvelteRender.Pkg13Transitions08Settle

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-- An element with a local and a global `transition:` directive. -/
def exEl (id : Nat) (kids : T) : T := .el id [⟨true, true, false, 0, none⟩, ⟨true, true, true, 0, none⟩] kids .nil

/-- `<svelte:element>` or another construct on the variable 0 with this element. -/
def exP (k : Kind) : T := .slot k 0 (fun _ => exEl 1 .nil) .nil

/-- The element instance of `exP`. -/
def exN (e : Nat) (w : List Nat) : N := .el e ⟨1, [], [⟨true, true, false, 0, none⟩, ⟨true, true, true, 0, none⟩]⟩ w .nil .nil

/-- The state after `mount` without the option, with the value `v` of the variable. -/
theorem ex_reach (k : Kind) (v : Val) : Reach (exP k) (mount (exP k) [(0, v)] none) := ⟨_, _, .refl⟩

/-- `intro_plays`, `intro_global`, `intro_local`: in an if block that `mount` creates the global intro plays and
    the local one does not; in an if block that adds its content later, both do. -/
example : (0, ⟨1, [], [⟨true, true, false, 0, none⟩, ⟨true, true, true, 0, none⟩]⟩, some 0) ∈
      doc none (mount (exP (.ifb 1 false)) [(0, [1])] none).tree ∧
    (mount (exP (.ifb 1 false)) [(0, [1])] none).S.hist = [.create 0 true, .ran 0, .show 0, .intro 0 1] ∧
    (flush (exP (.ifb 1 false)) (mount (exP (.ifb 1 false)) [(0, [0])] none) [(0, [1])]).S.hist =
      [.ran 0, .op, .create 0 true, .show 0, .intro 0 0, .intro 0 1] := by decide

/-- `mount_option`, `hydrate_option`: with the option false the elements are created, and no intro starts. -/
example : (mount (exP .render) [(0, [1])] (some false)).S.hist = [.create 0 false, .show 0] ∧
    (hydrate (exP .render) [(0, [1])] none).S.hist = [.create 0 false, .show 0] ∧
    (hydrate (exP .render) [(0, [1])] (some true)).S.hist = [.create 0 true, .show 0, .intro 0 0, .intro 0 1] := by
  decide

/-- `intro_transparent`, `after_mount`: a render tag whose snippet changes after `mount` with the option false. -/
example : (mount (exP .render) [(0, [1])] (some false)).tree = .slot .render none (.unit [1] .on (exN 0 []) .nil) .nil ∧
    truthy (valOf ([(0, [2])] ++ [(0, [1])]) 0) = true ∧
    valOf ([(0, [2])] ++ [(0, [1])]) 0 ∉ keys (.unit [1] .on (exN 0 []) .nil) := by decide

example : At [(0, [2]), (0, [1])] none (exP .render) (mount (exP .render) [(0, [1])] (some false)).tree none
    (exP .render) (.slot .render none (.unit [1] .on (exN 0 []) .nil) .nil) := .here

example : NoRepl [(0, [2]), (0, [1])] (exP .render) (mount (exP .render) [(0, [1])] (some false)).tree := by
  refine ⟨rfl, fun u hu hw => ?_, trivial⟩
  have : u.1 = [1] := by
    have : u ∈ [(([1] : Val), USt.on, exN 0 [])] := hu
    simp only [List.mem_singleton] at this
    rw [this]
  rw [this] at hw
  exact absurd hw (by decide)

/-- `svelte_element_replace`: the tag changes from one name to another; `svelte_element_hide`: to a nullish
    value; the element has an outro, and stays. -/
example : At [(0, [2]), (0, [1])] none (exP .dyn) (mount (exP .dyn) [(0, [1])] none).tree none (exP .dyn)
    (.slot .dyn none (.unit [1] .on (exN 0 []) .nil) .nil) := .here

example : (flush (exP .dyn) (mount (exP .dyn) [(0, [1])] none) [(0, [2])]).S.hist =
      [.create 0 true, .show 0, .intro 0 0, .intro 0 1, .op, .gone 0, .create 1 false, .show 1] ∧
    (flush (exP .dyn) (mount (exP .dyn) [(0, [1])] none) [(0, [])]).tree =
      .slot .dyn none (.unit [1] (.leaving [(0, 0), (0, 1)]) (exN 0 []) .nil) .nil ∧
    outs (exN 0 []) ≠ [] ∧ outs (.el 0 ⟨1, [], []⟩ [] .nil .nil) = [] := by decide

/-- `leaving_stays`, `leaving_ends`: the end of one of the two outros, and of both. -/
example : (ends (flush (exP .dyn) (mount (exP .dyn) [(0, [1])] none) [(0, [])]) [(0, 0)]).tree =
      .slot .dyn none (.unit [1] (.leaving [(0, 1)]) (exN 0 []) .nil) .nil ∧
    (ends (flush (exP .dyn) (mount (exP .dyn) [(0, [1])] none) [(0, [])]) [(0, 0), (0, 1)]).tree =
      .slot .dyn none .nil .nil := by decide

/-- `svelte_element_show`: a nullish value to a tag name. -/
example : truthy (valOf (mount (exP .dyn) [(0, [])] none).S.env 0) = false ∧
    (flush (exP .dyn) (mount (exP .dyn) [(0, [])] none) [(0, [1])]).S.hist =
      [.op, .create 0 true, .show 0, .intro 0 0, .intro 0 1] := by decide

/-- `intro_async`, `async_settled`: content that waits for a promise after `mount`; with the option true its
    intros play when the promise has settled, with false they do not. -/
example : (mount (exP .later) [(0, [])] none).tree =
      .slot .later none (.unit [0] .on (exN 0 []) (.unit [1] .held (exN 1 [0, 1]) .nil)) .nil ∧
    (flush (exP .later) (mount (exP .later) [(0, [])] none) [(0, [1])]).S.hist =
      [.create 0 true, .create 1 true, .show 0, .intro 0 0, .intro 0 1, .op, .outro 0 0, .outro 0 1,
        .show 1, .intro 1 0, .intro 1 1] ∧
    (flush (exP .later) (mount (exP .later) [(0, [])] (some false)) [(0, [1])]).S.hist =
      [.create 0 false, .create 1 false, .show 0, .op, .outro 0 0, .outro 0 1, .show 1] := by decide

/-- `{#if await p}` (promise 0, condition 1) in a component that waits for the promise. -/
def exW : T := .slot .later 0 (fun key => if key = [1] then
  .slot .wait 0 (fun _ => .slot (.ifb 1 false) 1 (fun _ => exEl 1 .nil) .nil) .nil else .nil) .nil

/-- `async_initial`: nothing is created before the promise has settled; then the global intro plays with the option
    true, and none with false; the local one does not, since the if block is in its first run. -/
example : (mount exW [(0, []), (1, [1])] none).S.hist = [] ∧
    (flush exW (mount exW [(0, []), (1, [1])] none) [(0, [1])]).S.hist =
      [.op, .create 0 true, .ran 0, .show 0, .intro 0 1] ∧
    (flush exW (mount exW [(0, []), (1, [1])] (some false)) [(0, [1])]).S.hist =
      [.op, .create 0 false, .ran 0, .show 0] := by decide

theorem exW_prom : Prom 0 exW := by
  refine ⟨fun _ => .inl rfl, fun key => ?_, trivial⟩
  dsimp only
  split
  · exact ⟨fun _ => .inr rfl, fun _ => ⟨by simp, fun _ => ⟨trivial, trivial⟩, trivial⟩, trivial⟩
  · trivial

example : Settle exW (mount exW [(0, []), (1, [1])] (some false))
    (flush exW (mount exW [(0, []), (1, [1])] (some false)) [(0, [1])]) :=
  .flush _ (fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact ⟨exW_prom, rfl⟩) .refl

/-- `wait_mark`, `wait_settled`: such a block that is not in content that waits itself. -/
example : (mount (exP .wait) [(0, [])] (some false)).tree = .slot .wait (some 0) .nil .nil ∧
    (mount (exP .wait) [(0, [])] none).tree = .slot .wait none .nil .nil ∧
    (flush (exP .wait) (mount (exP .wait) [(0, [])] (some false)) [(0, [1])]).S.hist =
      [.op, .create 0 false, .show 0] := by decide

/-- `svelte_element_replace_resume`: the tag 1, nullish, 2, and 1 again while the first element is being removed. -/
example : (flush (exP .dyn) (flush (exP .dyn) (flush (exP .dyn) (mount (exP .dyn) [(0, [1])] (some false))
        [(0, [])]) [(0, [2])]) [(0, [1])]).S.hist =
      [.create 0 false, .show 0, .op, .outro 0 0, .outro 0 1, .op, .create 1 true, .show 1, .intro 1 0, .intro 1 1,
        .op, .intro 0 0, .intro 0 1, .gone 1] := by decide

/-- `outs_iff`: the outros of an element, and of one in an if block in the unit, where only the global one counts. -/
example : outs (exN 0 []) = [(0, 0), (0, 1)] ∧
    outs (.slot (.ifb 1 false) (some 0) (.unit [1] .on (exN 0 []) .nil) .nil) = [(0, 1)] := by decide

end SvelteRender.Pkg13Transitions08
