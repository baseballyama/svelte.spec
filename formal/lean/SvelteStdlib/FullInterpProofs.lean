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
    by_cases h0 : isNullish a = true
    · simp only [h0, ite_true, Option.some.injEq] at h; subst h; rfl
    simp only [h0, Bool.false_eq_true, ite_false] at h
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
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨fs, hfs, rfl⟩ := h
        have := interpObj_one a kvs ha hb fs hfs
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
    `typeof`, or one is an array and the other not), unless step 1 applies (the first value is
    `undefined`, `null` or NaN, or the same as the second). -/
theorem interp_type_mismatch (a b : JV F) (h1 : seq a b = false) (h2 : isNaN a = false) (h3 : isNullish a = false)
    (h : typeOf a ≠ typeOf b ∨ isArr a ≠ isArr b) : interp a b = none := by
  unfold interp
  have : (typeOf a != typeOf b || isArr a != isArr b) = true := by
    rcases h with h | h <;> simp [h]
  simp [h1, h2, h3, this]

/-- lib.motion.interpolate.null: GetInterpolator throws when the first value is an object (a Date
    object, an array or a plain object) and the second is `null`. -/
theorem interp_null (a : JV F) (ho : typeOf a = "object") (hn : a ≠ .null) :
    interp a .null = none := by
  cases a <;> simp_all [interp, seq, isNaN, isNullish, typeOf, isArr]

/-- lib.motion.interpolate.new-entries (step 1): from `undefined` or `null`, the interpolator
    returns the second value for every t, whatever its type. -/
theorem interp_nullish (a b : JV F) (h : isNullish a = true) : interp a b = some (fun _ => b) := by
  cases a <;> cases b <;> simp_all [interp, seq, isNaN, isNullish]

theorem interpArr_get (a : JV F) (i : Nat) (bs : List (JV F)) (fs : List (F → JV F))
    (h : interpArr a i bs = some fs) : fs.length = bs.length ∧
      ∀ j b, bs[j]? = some b → ∃ g, interp (getIdx a (i + j)) b = some g ∧ fs[j]? = some g := by
  induction bs generalizing i fs with
  | nil => simp [interpArr] at h; subst h; simp
  | cons b bs ih =>
    simp only [interpArr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    obtain ⟨hl, hg⟩ := ih (i + 1) fs' hfs
    refine ⟨by simp [hl], fun j b' hj => ?_⟩
    cases j with
    | zero => simp at hj; subst hj; exact ⟨f, hf, rfl⟩
    | succ j =>
      obtain ⟨g, h1, h2⟩ := hg j b' (by simpa using hj)
      exact ⟨g, by rw [show i + (j + 1) = i + 1 + j by omega]; exact h1, by simpa using h2⟩

theorem interpArr_none (a : JV F) (i : Nat) (bs : List (JV F)) (h : interpArr a i bs = none) :
    ∃ j b, bs[j]? = some b ∧ interp (getIdx a (i + j)) b = none := by
  induction bs generalizing i with
  | nil => simp [interpArr] at h
  | cons b bs ih =>
    cases hb : interp (getIdx a i) b with
    | none => exact ⟨0, b, rfl, hb⟩
    | some f =>
      cases hr : interpArr a (i + 1) bs with
      | none =>
        obtain ⟨j, b', h1, h2⟩ := ih (i + 1) hr
        exact ⟨j + 1, b', by simpa using h1, by rw [show i + (j + 1) = i + 1 + j by omega]; exact h2⟩
      | some fs => simp [interpArr, hb, hr] at h

/-- lib.motion.interpolate.array and lib.motion.interpolate.new-entries: between two arrays,
    GetInterpolator throws only when it throws for a pair of elements; otherwise the value at t has
    as many elements as the second array, and element i is the value at t of the interpolator from
    element i of the first array (`undefined` when it has none), which for an element that the first
    array does not have, or that is `undefined` or `null` there, is the target element itself. -/
theorem interp_arr (as bs : List (JV F)) :
    (interp (.arr as) (.arr bs) = none →
      ∃ i b, bs[i]? = some b ∧ interp (as.getD i .undef) b = none) ∧
    ∀ f, interp (.arr as) (.arr bs) = some f → ∀ t, ∃ cs, f t = .arr cs ∧ cs.length = bs.length ∧
      ∀ i b, bs[i]? = some b →
        (∃ g, interp (as.getD i .undef) b = some g ∧ cs[i]? = some (g t)) ∧
        (isNullish (as.getD i .undef) = true → cs[i]? = some b) := by
  have e : interp (.arr as) (.arr bs) = (interpArr (.arr as) 0 bs).map (fun fs t => .arr (fs.map (fun f => f t))) := by
    simp [interp, seq, isNaN, isNullish, typeOf, isArr]
  rw [e]
  refine ⟨fun h => ?_, fun f h t => ?_⟩
  · obtain ⟨j, b, h1, h2⟩ := interpArr_none _ 0 bs (by simpa using h)
    exact ⟨j, b, h1, by simpa [getIdx] using h2⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨fs, hfs, rfl⟩ := h
    obtain ⟨hl, hg⟩ := interpArr_get _ 0 bs fs hfs
    refine ⟨_, rfl, by simp [hl], fun i b hb => ?_⟩
    obtain ⟨g, h1, h2⟩ := hg i b hb
    have h1' : interp (as.getD i .undef) b = some g := by simpa [getIdx] using h1
    refine ⟨⟨g, h1', by simp [h2]⟩, fun hn => ?_⟩
    rw [interp_nullish _ b hn] at h1'
    simp only [Option.some.injEq] at h1'; subst h1'; simp [h2]

theorem interpObj_get (a : JV F) (kvs : List (String × JV F)) (fs : List (String × (F → JV F)))
    (h : interpObj a kvs = some fs) : fs.map Prod.fst = kvs.map Prod.fst ∧
      ∀ (j : Nat) (k : String) (b : JV F), kvs[j]? = some (k, b) → ∃ g, interp (getKey a k) b = some g ∧ fs[j]? = some (k, g) := by
  induction kvs generalizing fs with
  | nil => simp [interpObj] at h; subst h; simp
  | cons p kvs ih =>
    obtain ⟨k, b⟩ := p
    simp only [interpObj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    obtain ⟨hl, hg⟩ := ih fs' hfs
    refine ⟨by simp [hl], fun j k' b' hj => ?_⟩
    cases j with
    | zero => simp at hj; obtain ⟨rfl, rfl⟩ := hj; exact ⟨f, hf, rfl⟩
    | succ j => simpa using hg j k' b' (by simpa using hj)

theorem interpObj_none (a : JV F) (kvs : List (String × JV F)) (h : interpObj a kvs = none) :
    ∃ k b, (k, b) ∈ kvs ∧ interp (getKey a k) b = none := by
  induction kvs with
  | nil => simp [interpObj] at h
  | cons p kvs ih =>
    obtain ⟨k, b⟩ := p
    cases hb : interp (getKey a k) b with
    | none => exact ⟨k, b, by simp, hb⟩
    | some f =>
      cases hr : interpObj a kvs with
      | none =>
        obtain ⟨k', b', h1, h2⟩ := ih hr
        exact ⟨k', b', by simp [h1], h2⟩
      | some fs => simp [interpObj, hb, hr] at h

/-- lib.motion.interpolate.object and lib.motion.interpolate.new-entries: between two plain
    objects, GetInterpolator throws only when it throws for the values of a key of the second;
    otherwise the value at t has the keys of the second object, in order, and the value of key k is
    the value at t of the interpolator from the property k of the first object (`undefined` when it
    has none), which for a property that the first object does not have, or that is `undefined` or
    `null` there, is the target value itself. -/
theorem interp_obj (a : List (String × JV F)) (kvs : List (String × JV F)) :
    (interp (.obj a) (.obj kvs) = none →
      ∃ k b, (k, b) ∈ kvs ∧ interp (getKey (.obj a) k) b = none) ∧
    ∀ f, interp (.obj a) (.obj kvs) = some f → ∀ t, ∃ cs, f t = .obj cs ∧ cs.map Prod.fst = kvs.map Prod.fst ∧
      ∀ (i : Nat) (k : String) (b : JV F), kvs[i]? = some (k, b) →
        (∃ g, interp (getKey (.obj a) k) b = some g ∧ cs[i]? = some (k, g t)) ∧
        (isNullish (getKey (.obj a) k) = true → cs[i]? = some (k, b)) := by
  have e : interp (.obj a) (.obj kvs) = (interpObj (.obj a) kvs).map (fun fs t => .obj (fs.map (fun p => (p.1, p.2 t)))) := by
    simp [interp, seq, isNaN, isNullish, typeOf, isArr]
  rw [e]
  refine ⟨fun h => interpObj_none _ kvs (by simpa using h), fun f h t => ?_⟩
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨fs, hfs, rfl⟩ := h
  obtain ⟨hl, hg⟩ := interpObj_get _ kvs fs hfs
  refine ⟨_, rfl, by rw [← hl]; simp [Function.comp_def], fun i k b hb => ?_⟩
  obtain ⟨g, h1, h2⟩ := hg i k b hb
  refine ⟨⟨g, h1, by simp [h2]⟩, fun hn => ?_⟩
  rw [interp_nullish _ b hn] at h1
  simp only [Option.some.injEq] at h1; subst h1; simp [h2]

/-- lib.motion.interpolate.date: two Date objects are interpolated by time value. -/
theorem interp_date (x y : F) : interp (.date x) (.date y) = some (fun t => .date (x + t * (y - x))) := by
  simp [interp, seq, isNaN, isNullish, typeOf, isArr]

/-- A Date object and a plain object are interpolated as objects over the own enumerable keys of
    the second (step 4.c): from a plain object to a Date object, the interpolator returns a new
    object without properties. -/
theorem interp_date_obj (kvs : List (String × JV F)) (y : F) :
    interp (.obj kvs) (.date y) = some (fun _ => .obj []) := by
  simp [interp, seq, isNaN, isNullish, typeOf, isArr]

/-- lib.motion.interpolate.snap: strings, Booleans and `undefined` that are not the same are not
    interpolated: the interpolator returns the second value for every t. -/
theorem interp_snap (a b : JV F) (hs : seq a b = false)
    (ht : (∃ x y, a = .str x ∧ b = .str y) ∨ (∃ x y, a = .bool x ∧ b = .bool y)) :
    interp a b = some (fun _ => b) := by
  rcases ht with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;> simp_all [interp, isNaN, isNullish, typeOf, isArr]

/-- lib.motion.interpolate.number: two numbers are interpolated linearly. -/
theorem interp_number (x y : F) (h : x ≠ y) : interp (.num x) (.num y) = some (fun t => .num (lerp x y t)) := by
  simp [interp, seq, isNaN, isNullish, typeOf, isArr, h]

end FullInterp
end SvelteStdlib
