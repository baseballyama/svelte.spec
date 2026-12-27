/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-10: the hypotheses of the theorems can be satisfied (sec-getinterpolator, sec-tween-set).
-/
import SvelteStdlib.Pkg21StdlibMotion10Tween
import SvelteStdlib.Pkg21StdlibMotion10Command

namespace SvelteStdlib
namespace Pkg21StdlibMotion10

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion09 (runFrame runTask)

/-- A Number of the examples. (sec-stdlib-motion-conventions) -/
def exN (n : Nat) : V := .num (litD n 0)
/-- A Date object of the examples. (sec-getinterpolator) -/
def exDate (id n : Nat) : V := .obj (.user id) (.date (litD n 0)) [] []

/-- `{ x: [0, 'a', date], y: s }`, the first value. (sec-getinterpolator) -/
def exA : V := .obj (.user 1) .plain [(.name "x", .obj (.user 2) (.arr 3) [(.idx 0, exN 0), (.idx 1, .str "a"), (.idx 2, exDate 3 0)] []), (.name "y", .sym 1)] []
/-- `{ y: s, x: [10, 'b', date, true] }`, the second value. (sec-getinterpolator) -/
def exB : V := .obj (.user 4) .plain [(.name "y", .sym 1),
  (.name "x", .obj (.user 5) (.arr 4) [(.idx 0, exN 10), (.idx 1, .str "b"), (.idx 2, exDate 6 100), (.idx 3, .bool true)] [])] []
/-- `{ x: [0, null] }`, a second value that is rejected at a nested position when the first is `exN2`. (sec-getinterpolator) -/
def exN1 : V := .obj (.user 7) .plain [(.name "x", .obj (.user 8) (.arr 2) [(.idx 0, exN 1), (.idx 1, .null)] [])] []
/-- `{ x: ['0', date] }`. (sec-getinterpolator) -/
def exN2 : V := .obj (.user 9) .plain [(.name "x", .obj (.user 10) (.arr 2) [(.idx 0, .str "0"), (.idx 1, exDate 11 0)] [])] []

/-- The two values can be interpolated. -/
theorem exSome : ∃ f, getInterpolator exA exB = some f := Option.isSome_iff_exists.1 (by decide +kernel)

theorem exObjects : Objects exA exB := ⟨_, _, _, _, _, _, _, _, rfl, rfl, by decide, rfl, rfl, .inl rfl⟩
theorem exArrays : Arrays (exA.get (.name "x")) (exB.get (.name "x")) := ⟨_, _, _, _, _, _, _, _, rfl, rfl, by decide⟩

theorem exX : Reached exA exB [.name "x"] (exA.get (.name "x")) (exB.get (.name "x")) := .down (.inr exObjects) rfl (.here _ _)

/-- Every kind of position is reached: a kept Symbol, two Arrays, two Numbers, two Strings, two Date objects, and an element that the first Array
    does not have. (lib.motion.interpolate.same, .array, .object, .number, .snap, .date) -/
theorem exReached :
    (Reached exA exB [.name "y"] (.sym 1) (.sym 1) ∧ Kept (.sym 1) (.sym 1)) ∧
    (Reached exA exB [.name "x", .idx 0] (exN 0) (exN 10) ∧ ¬ Kept (exN 0) (exN 10)) ∧
    (Reached exA exB [.name "x", .idx 1] (.str "a") (.str "b") ∧ ¬ Kept (.str "a") (.str "b")) ∧
    (Reached exA exB [.name "x", .idx 2] (exDate 3 0) (exDate 6 100) ∧ ¬ Kept (exDate 3 0) (exDate 6 100)) ∧
    Reached exA exB [.name "x", .idx 3] .undef (.bool true) := by
  refine ⟨⟨.down (.inr exObjects) rfl (.here _ _), .inl rfl⟩, ⟨reached_snoc exX (.inl exArrays) rfl, ?_⟩, ⟨reached_snoc exX (.inl exArrays) rfl, ?_⟩,
    ⟨reached_snoc exX (.inl exArrays) rfl, ?_⟩, reached_snoc exX (.inl exArrays) rfl⟩
  all_goals (rw [kept_iff]; decide +kernel)

/-- lib.motion.interpolate.type-mismatch and .null: nested positions with a String and a Number, and with a Date object and `null`. -/
theorem exRejected : (∃ p x y, Reached exN2 exN1 p x y ∧ Mismatch x y) ∧ (∃ p x y, Reached exN2 exN1 p x y ∧ ToNull x y) := by
  have h : Objects exN2 exN1 := ⟨_, _, _, _, _, _, _, _, rfl, rfl, by decide, rfl, rfl, .inl rfl⟩
  have a : Arrays (exN2.get (.name "x")) (exN1.get (.name "x")) := ⟨_, _, _, _, _, _, _, _, rfl, rfl, by decide⟩
  have r : Reached exN2 exN1 [.name "x"] (exN2.get (.name "x")) (exN1.get (.name "x")) := .down (.inr h) rfl (.here _ _)
  refine ⟨⟨_, _, _, reached_snoc (k := .idx 0) r (.inl a) rfl, ?_⟩, ⟨_, _, _, reached_snoc (k := .idx 1) r (.inl a) rfl, ⟨_, _, _, _, rfl⟩, rfl⟩⟩
  exact ⟨by rw [kept_iff]; decide +kernel, (by intro e; cases e), (by intro e; cases e), .inl (by decide)⟩

/-- lib.motion.interpolate.same: two equal infinities, and NaN before a String. -/
theorem exKept : Kept (.num (.inf false)) (.num (.inf false)) ∧ Kept (.num .nan) (.str "x") := ⟨.inl rfl, .inr rfl⟩

/-- Options with a delay of 10 ms and a duration of 100 ms. (sec-tween-options) -/
def exO : Opts := ⟨litD 10 0, litD 100 0, id⟩

/-- `tween_throws`, `tween_first` and `tween_snap`: a new Tween, a frame during the delay, and one at the start time. -/
theorem exTween : Idle (construct exA) ∧ immediate exO (construct exA).obj.cur = false ∧ exB.distinct = true ∧
    (∀ f ∈ [(litD 5 0, [0])], f.1.lt ((litD 0 0).add exO.delay) = true) ∧ (litD 10 0).lt ((litD 0 0).add exO.delay) = false ∧
    (construct exA).tasks.length ∈ [0] ∧ ¬ Rejected exA exB := by
  refine ⟨idle_construct _, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, fun h => ?_⟩
  obtain ⟨f, e⟩ := exSome
  rw [rejected_throws h] at e; cases e

/-- `tween_throws`: the frame at the start time throws for the rejected values. -/
theorem exTweenThrows : ∃ w', frames (set (construct exN2) (litD 0 0) exN1 exO) [(litD 5 0, [0])] = some w' ∧
    runFrame callback (litD 10 0) [0] w' = none := by
  obtain ⟨w', e, _, _, h⟩ := tween_throws (idle_construct exN2) (v := exN1) (t0 := litD 0 0) (o := exO) (by decide +kernel) (by decide +kernel)
    (fs := [(litD 5 0, [0])]) (by decide +kernel)
  obtain ⟨p, x, y, r, m⟩ := exRejected.1
  exact ⟨w', e, (h (litD 10 0) [0] (by decide +kernel) (by decide)).2 ⟨p, x, y, r, .inl m⟩⟩

/-- A Tween at "a" with a movement to "b" that waits for its start time, and a second `set` to "c". -/
def exTwo : St := set (set (construct (.str "a")) (litD 0 0) (.str "b") exO) (litD 5 0) (.str "c") exO

/-- `start_snap`: the second movement starts while the first is running, and `current` is "c" right after its callback. -/
theorem exStartSnap : ∃ h h', frames exTwo [(litD 12 0, [0, 1])] = some h ∧ h.obj.cur.at [] = some (.str "b") ∧
    runTask callback (litD 15 0) h 1 = some h' ∧ h'.obj.cur.at [] = some (.str "c") := by
  have e : ∃ h, frames exTwo [(litD 12 0, [0, 1])] = some h := Option.isSome_iff_exists.1 (by decide +kernel)
  obtain ⟨h, e⟩ := e
  have q : ((frames exTwo [(litD 12 0, [0, 1])]).map fun h => (h.obj.cur.same (.str "b"), (h.tasks[1]?).map fun t =>
      (t.active, (litD 15 0).lt t.cb.start, t.cb.go.isNone, t.cb.value.same (.str "c")))) = some (true, some (true, false, true, true)) := by
    decide +kernel
  rw [e] at q
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at q
  obtain ⟨q1, t, ht, ha, hs, hg, hv⟩ := q
  have str : ∀ (v : V) (s : String), v.same (.str s) = true → v = .str s := by
    intro v s c; cases v <;> simp [V.same] at c; rw [c]
  have c1 := str _ _ q1
  have c2 := str _ _ hv
  have hg := Option.isNone_iff_eq_none.1 hg
  have e2 : ∃ h', runTask callback (litD 15 0) h 1 = some h' := by
    cases c : runTask callback (litD 15 0) h 1 with
    | some h' => exact ⟨h', rfl⟩
    | none =>
      obtain ⟨t', ht', _, _, _, c⟩ := runTask_none.1 c
      rw [ht] at ht'; cases ht'
      rw [c1, c2] at c
      exact absurd c (by decide +kernel)
  obtain ⟨h', e2⟩ := e2
  refine ⟨h, h', e, by rw [c1]; rfl, e2, start_snap ht ha hs hg e2 (x := .str "b") ?_ ?_ rfl (by decide)⟩
  · rw [c1, c2]; exact .here _ _
  · rw [kept_iff]; decide +kernel

end Pkg21StdlibMotion10
end SvelteStdlib
