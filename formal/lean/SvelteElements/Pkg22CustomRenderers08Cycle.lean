/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": two shared containers that are nested in a cycle
  (renderer.cross.shared-container-nested). The repetition of SyncSharedContainer does not end, for any number of rounds.
-/
import SvelteElements.Pkg22CustomRenderers08Shared

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

deriving instance DecidableEq for Kind, Rec

/-- Whether two worlds agree on the nodes that exist and on the crossings of the containers. -/
def World.same (w w' : World) : Bool :=
  decide (w.next = w'.next) && decide (w.boxes = w'.boxes) && decide (w.calls = w'.calls) && w.boxes.all (fun b => decide (w.reg b = w'.reg b)) &&
    (List.range w.next).all fun n => decide (w.st n = w'.st n)

theorem World.same_eq {z : Cfg} {w w' : World} (h : Inv z w) (h' : Inv z w') (e : w.same w' = true) : w = w' := by
  unfold World.same at e
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at e
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
  have r : w.reg = w'.reg := funext fun b => by
    by_cases hb : b ∈ w.boxes
    · exact e4 b hb
    · have h1 : w.reg b = [] := Decidable.byContradiction fun hn => hb (h.boxes b hn)
      have h2 : w'.reg b = [] := Decidable.byContradiction fun hn => hb (by rw [e2]; exact h'.boxes b hn)
      rw [h1, h2]
  have s : w.st = w'.st := funext fun n => by
    by_cases hn : n < w.next
    · exact e5 n hn
    · rw [h.tree.none (by omega), h'.tree.none (by omega)]
  cases w; cases w'; simp_all

/-- A world to which two rounds bring back, with moves in both: the repetition does not end. -/
theorem settle_never {z : Cfg} {w : World} (h : Inv z w) (h1 : (pass w.boxes w).2 = true)
    (h2 : (pass (pass w.boxes w).1.boxes (pass w.boxes w).1).2 = true)
    (e : (pass (pass w.boxes w).1.boxes (pass w.boxes w).1).1.same w = true) : ∀ f, settle f w = none ∧ settle f (pass w.boxes w).1 = none := by
  have i1 := (pass_ok w.boxes w h).1
  have i2 := (pass_ok (pass w.boxes w).1.boxes _ i1).1
  have e := World.same_eq i2 h e
  intro f
  induction f with
  | zero => exact ⟨rfl, rfl⟩
  | succ f ih =>
    constructor
    · unfold settle; dsimp only; rw [ite_eq_left h1]; exact ih.2
    · unfold settle; dsimp only; rw [ite_eq_left h2, e]; exact ih.1

/-- The renderer of the example: `embed` always gives the container 2, and `host` the container 3. -/
def cyc : Rd := .custom 0 true true

def cycP : Answers := fun _ g _ => ⟨none, some (if g = .dom then 3 else 2)⟩

/-- `Scene.svelte` with the depth that is left: `<s>{name}</s>{#if depth}<Dom depth={depth - 1} />{/if}`. -/
def scene : Nat → Nat → Tm (List (String × Nat))
  | 0, _ => .elem "s" .nil
  | f + 1, d => .seq (.elem "s" .nil) (.cond (fun σ => decide (d < (σ.headD ("", 0)).2)) (.place .dom (.place cyc (scene f (d + 1)))) .nil)

/-- `{#each items as [name, depth] (name)}<Scene {name} {depth} />{/each}`. -/
def cycT : Tm (List (String × Nat)) := .each (fun σ => σ.map fun x => (x.1, [x])) (.place cyc (scene 2 0))

/-- The target 0 with the anchor 1, and the containers 2 and 3. -/
def cycW : World where
  st := fun n => match n with
    | 0 => some ⟨.element "main" [], [1], none⟩
    | 1 => some ⟨.comment "", [], some 0⟩
    | 2 => some ⟨.fragment, [], none⟩
    | 3 => some ⟨.element "div" [], [], none⟩
    | _ => none
  next := 4
  reg := fun _ => []
  boxes := []
  calls := 0

/-- The mounted program. -/
def cycM : Mounted (List (String × Nat)) := mount cycP cycT .dom [("a", 2), ("b", 1)] 1 cycW

/-- The mounted program after its first microtask. -/
def cyc0 : Mounted (List (String × Nat)) :=
  (Mounted.steps cycP .dom 5 [.microtask] cycM).getD ⟨cycW, .nil, true, []⟩

/-- The world of the update that reverses the items, before the synchronization. -/
def cyc1 : World := (cyc0.before cycP .dom (.flush [("b", 1), ("a", 2)])).1

/-- One round. -/
def World.round (w : World) : World := (pass w.boxes w).1

theorem cycW_tree : Tree cycW.st cycW.next where
  ex n := by
    match n with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 => simp [cycW]
  mem n p := by
    match n, p with
    | 0, p | 2, p | 3, p | _ + 4, p => match p with
      | 0 | 1 | 2 | 3 | _ + 4 => simp [cycW, parOf, kidsOf]
    | 1, p => match p with
      | 0 | 1 | 2 | 3 | _ + 4 => simp [cycW, parOf, kidsOf]
  nodup p := by
    match p with
    | 0 | 1 | 2 | 3 | _ + 4 => simp [cycW, kidsOf]
  lt n p h := by
    match n with
    | 0 | 2 | 3 | _ + 4 => simp [cycW, parOf] at h
    | 1 => simp [cycW, parOf] at h; omega

theorem cyc_mounts : (Mounted.steps cycP .dom 5 [.microtask] cycM).isSome = true := by decide +kernel
theorem cyc_moves1 : (pass cyc1.boxes cyc1).2 = true := by decide +kernel
theorem cyc_moves2 : (pass cyc1.round.boxes cyc1.round).2 = true := by decide +kernel
theorem cyc_moves3 : (pass cyc1.round.round.boxes cyc1.round.round).2 = true := by decide +kernel
theorem cyc_moves4 : (pass cyc1.round.round.round.boxes cyc1.round.round.round).2 = true := by decide +kernel
theorem cyc_again : cyc1.round.round.round.round.same cyc1.round.round = true := by decide +kernel

/-- Nothing is known about how the containers are nested. -/
abbrev cycZ : Cfg := ⟨4, fun _ => False, fun _ => 0, False⟩

theorem cyc_fits : Fits cycZ cycP := fun i g o b h => by
  refine ⟨?_, fun h => h.elim id fun ⟨_, h⟩ => h, fun _ _ h => False.elim h⟩
  simp only [cycP, Option.some.injEq] at h
  split at h <;> (dsimp only; omega)

theorem cycM_good : Good cycZ 0 cycM :=
  mount_good cyc_fits (p := 0) (a := 1) ⟨cycW_tree, rfl, fun _ => rfl, rfl, fun _ _ h => False.elim h, fun _ h => False.elim h⟩ cycT .dom [("a", 2), ("b", 1)]

theorem cyc0_eq : Mounted.steps cycP .dom 5 [.microtask] cycM = some cyc0 := by
  have hs := cyc_mounts
  unfold cyc0
  exact (Option.some_get hs).symm.trans (congrArg some (Option.get_eq_getD _))

theorem cyc_step (f : Nat) : cyc0.step cycP .dom f (.flush [("b", 1), ("a", 2)]) =
    (settle f cyc1).map fun w => ⟨w, (cyc0.before cycP .dom (.flush [("b", 1), ("a", 2)])).2, cyc0.queued, cyc0.seen ++ [w]⟩ := rfl

theorem cyc1_eq : cyc1 = (cyc0.before cycP .dom (.flush [("b", 1), ("a", 2)])).1 := rfl

theorem round_eq (w : World) : w.round = (pass w.boxes w).1 := rfl

attribute [local irreducible] cycM cyc0 cyc1 World.round pass

/-- **Shared containers that are nested in a cycle**: the program is mounted and its containers are synchronized in the first microtask,
    but after the update that reverses the items the contents of the container 2 move in every round, so the repetition that
    renderer.cross.shared-container-nested requires has no end, for any number of rounds. The hypothesis `Ordered` of
    `shared_container_ends` is needed. -/
theorem cycle_never_ends : (Mounted.steps cycP .dom 5 [.microtask] cycM).isSome = true ∧
    ∀ f, cyc0.step cycP .dom f (.flush [("b", 1), ("a", 2)]) = none := by
  refine ⟨cyc_mounts, fun f => ?_⟩
  have g1 := steps_good cyc_fits _ cycM_good cyc0_eq
  have i1 : Inv cycZ cyc1 := by rw [cyc1_eq]; exact (before_good cyc_fits .dom g1 (.flush [("b", 1), ("a", 2)])).1
  have i2 : Inv cycZ cyc1.round := by rw [round_eq]; exact (pass_ok cyc1.boxes _ i1).1
  have i3 : Inv cycZ cyc1.round.round := by rw [round_eq cyc1.round]; exact (pass_ok cyc1.round.boxes _ i2).1
  have key := settle_never i3 cyc_moves3 (by rw [← round_eq]; exact cyc_moves4) (by rw [← round_eq cyc1.round.round, ← round_eq cyc1.round.round.round]; exact cyc_again)
  have step : ∀ w : World, (pass w.boxes w).2 = true → (∀ f, settle f w.round = none) → ∀ f, settle f w = none := fun w h ih f => by
    cases f with
    | zero => rfl
    | succ f => unfold settle; dsimp only; rw [ite_eq_left h, ← round_eq]; exact ih f
  rw [cyc_step, step cyc1 cyc_moves1 (step cyc1.round cyc_moves2 fun f => (key f).1) f]
  rfl

end SvelteElements.Pkg22CustomRenderers08
