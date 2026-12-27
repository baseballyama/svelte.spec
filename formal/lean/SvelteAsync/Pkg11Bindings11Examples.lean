/-
  Annex D.9 (SvelteAsync), work package 11-bindings-11: examples: the hypotheses of the theorems hold on pages that a run reaches, and the rule is needed.
-/
import SvelteAsync.Pkg11Bindings11Thm

namespace SvelteAsync.Full.Pkg11Bindings11.Examples

open SvelteAsync (W Rid latest srcVal dedup)

/-- `{await find(q)}`, with the source `q`. -/
def A : App Int where
  g := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }
  init := fun _ => 1
  nA := 1
  req := fun _ => .read (.sig (.src 0)) .pure
  tmpl := [.aexp 0]

/-- A text input, whose texts are numbers here. -/
def C : Cfg Int Int := ⟨A, 0, textInput id id, id⟩

/-- The page after its first promise, with the focus. -/
def s0 : X Int Int := runX C (startX C 0) [.resolve ⟨0, 0, 0⟩ 1, .focus true]

/-- The user types 2, then 23, while both updates are pending; the first one settles. -/
def typing : List (In Int Int) := [.task [.user 2], .tick, .task [.user 23], .tick, .resolve ⟨1, 0, 0⟩ 2]

/-- `typed_stays` applies: its hypotheses hold on this page, for these inputs. -/
example : (runX C s0 typing).el = 23 := by
  refine (typed_stays C (fun _ _ => rfl) typing s0 (by decide) (by decide) (by decide) (by decide) ?_).trans (by decide)
  intro i hi
  simp only [typing, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> try trivial
  · intro a ha; rw [List.mem_singleton.1 ha]; exact ⟨by simp, fun e he _ => by cases he; decide⟩
  · intro a ha; rw [List.mem_singleton.1 ha]; exact ⟨by simp, fun e he _ => by cases he; decide⟩

/-- The first update is committed there, in a state where the bound value is 2, and the effect keeps the element. -/
example : (runX C s0 typing).runs.getLast? = some (2, true) := by decide

/-- Without the focus the commit writes the older text. -/
example : (runX C s0 (.focus false :: typing)).el = 2 := by decide

/-- Another code writes the source while the typed update is pending: its commit writes the element (bind.value.focused-programmatic). -/
example : (runX C s0 [.task [.user 2], .tick, .task [.prog 0 5], .tick, .resolve ⟨2, 0, 0⟩ 5, .resolve ⟨1, 0, 0⟩ 2]).el = 5 := by decide

/-- In one task: the last write decides. -/
example : (runX C s0 [.task [.user 2, .prog 0 5], .resolve ⟨1, 0, 0⟩ 5]).el = 5 := by decide
example : (runX C s0 [.task [.prog 0 5, .user 2], .resolve ⟨1, 0, 0⟩ 2]).el = 2 := by decide

/-- The batch of the first commit is ready, has a new write of the source, and the condition of the rule holds: the hypotheses of `focused_deferred`. -/
example : Assigned (fun t => t == 1) 0 [(⟨0, 2, 1⟩ : W Int)] := ⟨⟨0, 2, 1⟩, by simp, rfl, rfl, by simp⟩
example : ¬ Assigned (fun t => t == 1) 0 [(⟨0, 5, 2⟩ : W Int), ⟨0, 2, 1⟩] := by
  rintro ⟨w, h1, h2, h3, h4⟩
  have := h4 ⟨0, 5, 2⟩ (by simp) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl <;> simp at h3 this

/-- A `select` that the user changes while the update is pending. -/
def D : Cfg (Option Nat) Int := ⟨A, 0, selectOne [1, 2, 3] 1, id⟩
def t0 : X (Option Nat) Int := runX D (startX D none) [.resolve ⟨0, 0, 0⟩ 1, .focus true]
example : t0.el = some 0 := by decide
example : (runX D t0 [.task [.user (some 1)], .task [.user (some 2)], .resolve ⟨1, 0, 0⟩ 2]).el = some 2 := by decide
example : (runX D t0 [.focus false, .task [.user (some 1)], .task [.user (some 2)], .resolve ⟨1, 0, 0⟩ 2]).el = some 1 := by decide
example : (runX D t0 [.task [.user (some 1), .prog 0 3], .resolve ⟨1, 0, 0⟩ 3]).el = some 2 := by decide

/-- A `select multiple`: the user selects the options 1 and 2, then 2 and 3, while the update is pending; without the focus the commit writes the older selection. -/
def AM : App (Option (Nat × List Int)) where
  g := { fn := fun _ => .pure none, eff := fun _ => .done, nEff := 0 }
  init := fun _ => some (0, [1])
  nA := 1
  req := fun _ => .read (.sig (.src 0)) .pure
  tmpl := [.aexp 0]
def M : Cfg (Nat × List Nat) (Option (Nat × List Int)) := ⟨AM, 0, selectMany [1, 2, 3], id⟩
def m0 : X (Nat × List Nat) (Option (Nat × List Int)) := runX M (startX M (0, [])) [.resolve ⟨0, 0, 0⟩ (some (0, [1])), .focus true]
example : m0.el = (0, [0]) := by decide
example : (runX M m0 [.task [.user (1, [0, 1])], .task [.user (2, [1, 2])], .resolve ⟨1, 0, 0⟩ none]).el = (2, [1, 2]) := by decide
example : (runX M m0 [.focus false, .task [.user (1, [0, 1])], .task [.user (2, [1, 2])], .resolve ⟨1, 0, 0⟩ none]).el = (2, [0, 1]) := by decide

end SvelteAsync.Full.Pkg11Bindings11.Examples
