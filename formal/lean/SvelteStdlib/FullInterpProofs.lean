/-
  Annex D (SvelteStdlib, area "full"): the theorems on GetInterpolator (sec-getinterpolator).
-/
import SvelteStdlib.FullInterp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullInterp

open Lean.Grind Motion JV

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

theorem seq_eq (a b : JV F) (h : seq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [seq]

theorem plain_getIdx (a : JV F) (i : Nat) (h : plain a = true) : plain (getIdx a i) = true := by
  cases a with
  | arr xs =>
    simp only [getIdx]
    simp only [plain] at h
    induction xs generalizing i with
    | nil => simp [plain]
    | cons x xs ih =>
      simp only [plains, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using ih i h.2
  | _ => simp [getIdx, plain]

theorem plain_getKey (a : JV F) (k : String) (h : plain a = true) : plain (getKey a k) = true := by
  cases a with
  | obj kvs =>
    simp only [getKey]
    simp only [plain] at h
    induction kvs with
    | nil => simp [plain]
    | cons p kvs ih =>
      obtain ⟨k', x⟩ := p
      simp only [plainKV, Bool.and_eq_true] at h
      by_cases hk : k' = k
      · simp [List.find?, hk, h.1]
      · have : (k' == k) = false := by simp [hk]
        simp [List.find?, this, ih h.2]
  | _ => simp [getKey, plain]

mutual
/-- lib.motion.interpolate.number, lib.motion.interpolate.array, lib.motion.interpolate.object
    and lib.motion.interpolate.snap: when GetInterpolator(a, b) does not throw, its interpolator
    returns b at t = 1 (as a new array or object, component by component), when a and b contain
    neither NaN (an interpolator from NaN is constant, step 1) nor Date objects (a Date object and a
    plain object are interpolated as objects over the keys of the second, and a Date object has
    none: `interp_date_obj`). -/
theorem interp_one (a b : JV F) (ha : plain a = true) (hb : plain b = true) (f : F → JV F)
    (h : interp a b = some f) : f 1 = b := by
  unfold interp at h
  by_cases h1 : (seq a b || isNaN a) = true
  · simp only [h1, ite_true, Option.some.injEq] at h
    subst h
    have : seq a b = true := by cases a <;> simp_all [isNaN, plain]
    exact seq_eq a b this
  · simp only [h1, Bool.false_eq_true, ite_false] at h
    by_cases h2 : (typeOf a != typeOf b || isArr a != isArr b) = true
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ite_false] at h
      cases b with
      | arr bs =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨fs, hfs, rfl⟩ := h
        simp only [plain] at hb
        have := interpArr_one a 0 bs ha hb fs hfs
        simp only [List.map_map]
        rw [← this]
      | obj kvs =>
        simp only [plain] at hb
        cases a
        case null => simp at h
        all_goals
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨fs, hfs, rfl⟩ := h
          have := interpObj_one _ kvs ha hb fs hfs
          rw [← this]
      | num y =>
        cases a
        case num x =>
          simp only [Option.some.injEq] at h; subst h
          simp only [lerp, JV.num.injEq]; grind
        all_goals (simp only [Option.some.injEq] at h; subst h; rfl)
      | undef => simp only [Option.some.injEq] at h; subst h; rfl
      | str _ => simp only [Option.some.injEq] at h; subst h; rfl
      | bool _ => simp only [Option.some.injEq] at h; subst h; rfl
      | null => simp at h
      | nan => simp [plain] at hb
      | date _ => simp [plain] at hb
theorem interpArr_one (a : JV F) (i : Nat) (bs : List (JV F)) (ha : plain a = true)
    (hb : plains bs = true) (fs : List (F → JV F)) (h : interpArr a i bs = some fs) :
    fs.map (fun f => f 1) = bs := by
  match bs, hb, fs, h with
  | [], _, fs, h => simp [interpArr] at h; subst h; rfl
  | b :: bs, hb, fs, h =>
    simp only [plains, Bool.and_eq_true] at hb
    simp only [interpArr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    simp only [List.map_cons, interp_one _ b (plain_getIdx a i ha) hb.1 f hf,
      interpArr_one a (i + 1) bs ha hb.2 fs' hfs]
theorem interpObj_one (a : JV F) (kvs : List (String × JV F)) (ha : plain a = true)
    (hb : plainKV kvs = true) (fs : List (String × (F → JV F))) (h : interpObj a kvs = some fs) :
    fs.map (fun p => (p.1, p.2 1)) = kvs := by
  match kvs, hb, fs, h with
  | [], _, fs, h => simp [interpObj] at h; subst h; rfl
  | (k, b) :: kvs, hb, fs, h =>
    simp only [plainKV, Bool.and_eq_true] at hb
    simp only [interpObj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    simp only [List.map_cons, interp_one _ b (plain_getKey a k ha) hb.1 f hf,
      interpObj_one a kvs ha hb.2 fs' hfs]
end

/-- lib.motion.interpolate.same: GetInterpolator of two IsStrictlyEqual values, or from NaN,
    returns the first value for every t (step 1). -/
theorem interp_same (a b : JV F) (h : seq a b = true ∨ isNaN a = true) : interp a b = some (fun _ => a) := by
  unfold interp; rcases h with h | h <;> simp [h]

/-- lib.motion.interpolate.type-mismatch: GetInterpolator throws when the types differ (by
    `typeof`, or one is an array and the other not), unless step 1 applies. -/
theorem interp_type_mismatch (a b : JV F) (h1 : seq a b = false) (h2 : isNaN a = false)
    (h : typeOf a ≠ typeOf b ∨ isArr a ≠ isArr b) : interp a b = none := by
  unfold interp
  have : (typeOf a != typeOf b || isArr a != isArr b) = true := by
    rcases h with h | h <;> simp [h]
  simp [h1, h2, this]

/-- lib.motion.interpolate.null: GetInterpolator throws when both values are objects (not
    arrays) and one is `null`, unless both are `null` (step 1). -/
theorem interp_null (a b : JV F) (ho : typeOf a = "object" ∧ typeOf b = "object")
    (hn : (a = .null ∨ b = .null) ∧ ¬ (a = .null ∧ b = .null)) : interp a b = none := by
  rcases hn with ⟨hn | hn, hnn⟩ <;> subst hn
  · cases b <;> simp_all [interp, seq, isNaN, typeOf, isArr]
  · cases a <;> simp_all [interp, seq, isNaN, typeOf, isArr]

/-- lib.motion.interpolate.date: two Date objects are interpolated by time value. -/
theorem interp_date (x y : F) : interp (.date x) (.date y) = some (fun t => .date (x + t * (y - x))) := by
  simp [interp, seq, isNaN, typeOf, isArr]

/-- A Date object and a plain object are interpolated as objects over the own enumerable keys of
    the second (step 4.c): from a plain object to a Date object, the interpolator returns a new
    object without properties. -/
theorem interp_date_obj (kvs : List (String × JV F)) (y : F) :
    interp (.obj kvs) (.date y) = some (fun _ => .obj []) := by
  simp [interp, seq, isNaN, typeOf, isArr]

/-- lib.motion.interpolate.snap: strings, Booleans and `undefined` that are not the same are not
    interpolated: the interpolator returns the second value for every t. -/
theorem interp_snap (a b : JV F) (hs : seq a b = false)
    (ht : (∃ x y, a = .str x ∧ b = .str y) ∨ (∃ x y, a = .bool x ∧ b = .bool y)) :
    interp a b = some (fun _ => b) := by
  rcases ht with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;> simp_all [interp, isNaN, typeOf, isArr]

/-- lib.motion.interpolate.number: two numbers are interpolated linearly. -/
theorem interp_number (x y : F) (h : x ≠ y) : interp (.num x) (.num y) = some (fun t => .num (lerp x y t)) := by
  simp [interp, seq, isNaN, typeOf, isArr, h]

end FullInterp
end SvelteStdlib
