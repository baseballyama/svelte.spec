/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-10: the theorems on GetInterpolator (sec-getinterpolator). Each speaks about
  every position that the recursion reaches (`Reached`), with the empty path for the two arguments themselves.
-/
import SvelteStdlib.Pkg21StdlibMotion10

namespace SvelteStdlib
namespace Pkg21StdlibMotion10

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (timeClip)

/-! ### Entries -/

theorem find_mem {α : Type} {k : Key} {l : List (Key × α)} {v : α} (h : find k l = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [find] at h
    split at h
    · next e => cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem find_filter {α : Type} (kind : Kind) (k : Key) (l : List (Key × α)) :
    find k (l.filter fun p => kind.takes p.1) = if kind.takes k = true then find k l else none := by
  induction l with
  | nil => simp [find]
  | cons p l ih =>
    simp only [List.filter_cons, find]
    by_cases e : p.1 = k
    · subst e; by_cases t : kind.takes p.1 = true <;> simp [t, find, ih]
    · by_cases t : kind.takes p.1 = true <;> simp [t, find, ih, e]

theorem find_keys {α β : Type} {k : Key} {l : List (Key × α)} {l' : List (Key × β)} (h : l.map Prod.fst = l'.map Prod.fst) :
    (find k l).isSome = (find k l').isSome := by
  induction l generalizing l' with
  | nil => cases l' with | nil => rfl | cons _ _ => cases h
  | cons p l ih =>
    cases l' with
    | nil => cases h
    | cons q l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [find, h.1]
      split
      · rfl
      · exact ih h.2

/-! ### The steps without the recursion -/

theorem kept_iff (a b : V) : Kept a b ↔ (a.same b || a.isNaN) = true := by
  unfold Kept
  rw [Bool.or_eq_true]
  refine or_congr Iff.rfl ?_
  cases a with
  | num x => cases x <;> simp [V.isNaN]
  | _ => simp [V.isNaN]

theorem nullish_iff (a : V) : a.nullish = true ↔ a = .undef ∨ a = .null := by cases a <;> simp [V.nullish]

theorem head_kept {a b : V} (h : Kept a b) : head a b = .done (.const a) := by
  unfold head; rw [ite_eq_left ((kept_iff a b).1 h)]

theorem head_nullish {a b : V} (h : ¬ Kept a b) (hn : a = .undef ∨ a = .null) : head a b = .done (.const b) := by
  unfold head; rw [ite_eq_right (fun c => h ((kept_iff a b).2 c)), ite_eq_left ((nullish_iff a).2 hn)]

theorem arrays_objects_kept {a b : V} (h : Arrays a b ∨ Objects a b) : ¬ Kept a b := by
  rintro (k | k)
  · rcases h with ⟨i, l, o, r, j, m, o', r', rfl, rfl, e⟩ | ⟨i, l, o, r, j, m, o', r', rfl, rfl, e, _⟩ <;>
      exact e (by simpa [V.same] using k)
  · rcases h with ⟨i, l, o, r, j, m, o', r', rfl, rfl, e⟩ | ⟨i, l, o, r, j, m, o', r', rfl, rfl, e, _⟩ <;> cases k

theorem head_arrays {a b : V} (h : Arrays a b) : ∃ m, head a b = .walk (.arr m) ∧ ∃ j own rest, b = .obj j (.arr m) own rest := by
  have k := arrays_objects_kept (.inl h)
  obtain ⟨i, l, o, r, j, m, o', r', rfl, rfl, e⟩ := h
  refine ⟨m, ?_, _, _, _, rfl⟩
  unfold head; rw [ite_eq_right (fun c => k ((kept_iff _ _).2 c))]
  simp [headKinds, V.nullish, V.typeOf, V.isArr]

theorem head_objects {a b : V} (h : Objects a b) : head a b = .walk .plain := by
  have k := arrays_objects_kept (.inr h)
  obtain ⟨i, l, o, r, j, m, o', r', rfl, rfl, e, h1, h2, h3⟩ := h
  unfold head; rw [ite_eq_right (fun c => k ((kept_iff _ _).2 c))]
  cases l <;> cases m <;> simp_all [headKinds, V.nullish, V.typeOf, V.isArr, V.time]

/-- Every pair of values is of one of the kinds that the requirements name, and `head` does what they say. -/
theorem head_cases (a b : V) :
    (Kept a b ∧ head a b = .done (.const a)) ∨
    (¬ Kept a b ∧ (a = .undef ∨ a = .null) ∧ head a b = .done (.const b)) ∨
    ((Mismatch a b ∨ ToNull a b) ∧ head a b = .throws) ∨
    (Arrays a b ∧ ∃ m, head a b = .walk (.arr m) ∧ ∃ j own rest, b = .obj j (.arr m) own rest) ∨
    (Objects a b ∧ head a b = .walk .plain) ∨
    (¬ Kept a b ∧ (∃ x y, a.time = some x ∧ b.time = some y ∧ head a b = .done (.date x (y.sub x)))) ∨
    (¬ Kept a b ∧ (∃ x y, a = .num x ∧ b = .num y ∧ head a b = .done (.num x (y.sub x)))) ∨
    (¬ Kept a b ∧ a.typeOf = b.typeOf ∧ a.typeOf ∉ ["object", "number", "undefined"] ∧ head a b = .done (.const b)) := by
  by_cases hk : Kept a b
  · exact .inl ⟨hk, head_kept hk⟩
  by_cases hn : a = .undef ∨ a = .null
  · exact .inr (.inl ⟨hk, hn, head_nullish hk hn⟩)
  have h1 : ¬ (a.same b || a.isNaN) = true := fun c => hk ((kept_iff _ _).2 c)
  have h2 : ¬ a.nullish = true := fun c => hn ((nullish_iff _).1 c)
  refine .inr (.inr ?_)
  by_cases hm : a.typeOf ≠ b.typeOf ∨ a.isArr ≠ b.isArr
  · refine .inl ⟨.inl ⟨hk, fun c => hn (.inl c), fun c => hn (.inr c), hm⟩, ?_⟩
    unfold head; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by simpa using hm)]
  have e : head a b = headKinds a b := by
    unfold head; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simpa using hm)]
  have hm1 : a.typeOf = b.typeOf := Classical.byContradiction fun c => hm (.inl c)
  have hm2 : a.isArr = b.isArr := Classical.byContradiction fun c => hm (.inr c)
  cases a with
  | undef => exact absurd (.inl rfl) hn
  | null => exact absurd (.inr rfl) hn
  | num x =>
    cases b <;> first | (simp [V.typeOf] at hm1; done) | skip
    exact .inr (.inr (.inr (.inr (.inl ⟨hk, _, _, rfl, rfl, e⟩))))
  | obj i k own rest =>
    cases b <;> first | (simp [V.typeOf] at hm1; done) | skip
    · refine .inl ⟨.inr ⟨⟨_, _, _, _, rfl⟩, rfl⟩, ?_⟩
      rw [e]; cases k <;> first | rfl | (simp [V.isArr] at hm2; done)
    · next j k' own' rest' =>
      have hid : i ≠ j := by
        intro c; subst c; exact hk (.inl (by simp [V.same]))
      cases k with
      | arr l =>
        cases k' <;> first | (simp [V.isArr] at hm2; done) | skip
        rename_i m
        have ha : Arrays (.obj i (.arr l) own rest) (.obj j (.arr m) own' rest') := ⟨_, _, _, _, _, _, _, _, rfl, rfl, hid⟩
        exact .inr (.inl ⟨ha, head_arrays ha⟩)
      | plain =>
        cases k' <;> first | (simp [V.isArr] at hm2; done) | skip
        all_goals exact .inr (.inr (.inl ⟨⟨_, _, _, _, _, _, _, _, rfl, rfl, hid, rfl, rfl, .inl rfl⟩, e⟩))
      | date x =>
        cases k' <;> first | (simp [V.isArr] at hm2; done) | skip
        · exact .inr (.inr (.inl ⟨⟨_, _, _, _, _, _, _, _, rfl, rfl, hid, rfl, rfl, .inr rfl⟩, e⟩))
        · exact .inr (.inr (.inr (.inl ⟨hk, _, _, rfl, rfl, e⟩)))
  | _ =>
    cases b <;> first | (simp [V.typeOf] at hm1; done) | skip
    exact .inr (.inr (.inr (.inr (.inr ⟨hk, rfl, by simp [V.typeOf], e⟩))))

/-- The entries of b that the recursion takes. -/
theorem entries_arr {j : Id} {m : Nat} {own rest : List (Key × V)} :
    (V.obj j (.arr m) own rest).entries = own.filter fun p => (Kind.arr m).takes p.1 := rfl

theorem getInterpolator_leaf (a b : V) (hb : ∀ j k own rest, b ≠ .obj j k own rest) : getInterpolator a b = match head a b with
    | .done f => some f
    | _ => none := by
  cases b with
  | obj j k own rest => exact absurd rfl (hb j k own rest)
  | _ => simp only [getInterpolator]; split <;> simp_all

theorem getInterpolator_eq (a b : V) : getInterpolator a b = match head a b with
    | .throws => none
    | .done f => some f
    | .walk k => (getInterpolators a k b.entries).map (.obj k) := by
  have key : ∀ (k : Kind) (l : List (Key × V)),
      getInterpolators a k (l.filter fun p => k.takes p.1) = getInterpolators a k l := by
    intro k l
    induction l with
    | nil => rfl
    | cons p l ih =>
      by_cases t : k.takes p.1 = true
      · simp only [List.filter_cons, t, ite_true, getInterpolators, ih]
      · simp [t, getInterpolators, ih]
  by_cases hb : ∃ j k own rest, b = .obj j k own rest
  · obtain ⟨j, k, own, rest, rfl⟩ := hb
    unfold getInterpolator
    rcases head_cases a (.obj j k own rest) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, m, h, _, _, _, e⟩ | ⟨ho, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp only [h]
    · cases e; rw [entries_arr, key]
    · have : (V.obj j k own rest).entries = own.filter fun p => Kind.plain.takes p.1 := by
        obtain ⟨i, l, o, r, j, m, o', r', rfl, e, _, _, h2, _⟩ := ho
        cases e
        simp only [V.entries]
        congr 1; funext p
        cases k with
        | arr m => cases h2
        | _ => cases p.1 <;> rfl
      rw [this, key]
  · rw [getInterpolator_leaf a b fun j k own rest e => hb ⟨_, _, _, _, e⟩]
    rcases head_cases a b with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, m, h, _, _, _, e⟩ | ⟨ho, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩
    all_goals first
      | (exact absurd ⟨_, _, _, _, ‹_ = V.obj _ _ _ _›⟩ hb)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, e, _⟩ := ho; exact absurd ⟨_, _, _, _, e⟩ hb)
      | (simp only [h])

/-- For two Arrays or two objects, b is walked for a new Array of its length, or for a new ordinary object. -/
theorem walk_of {a b : V} (h : Arrays a b ∨ Objects a b) :
    ∃ k, getInterpolator a b = (getInterpolators a k b.entries).map (.obj k) ∧
      (∀ m, k = .arr m → ∃ j own rest, b = .obj j (.arr m) own rest) ∧ (Objects a b → k = .plain) ∧ (Arrays a b → ∃ m, k = .arr m) ∧
      ∀ p ∈ b.entries, k.takes p.1 = true := by
  rcases h with h | h
  · obtain ⟨m, e, j, own, rest, hb⟩ := head_arrays h
    refine ⟨.arr m, by rw [getInterpolator_eq, e], fun m' e => by cases e; exact ⟨_, _, _, hb⟩, fun ho => ?_, fun _ => ⟨m, rfl⟩, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, e, _, _, h2, _⟩ := ho
      rw [hb] at h2; cases h2
    · rw [hb, entries_arr]; intro p hp; exact (List.mem_filter.1 hp).2
  · have ht : ∀ p ∈ b.entries, Kind.plain.takes p.1 = true := fun p _ => by cases p.1 <;> rfl
    refine ⟨.plain, by rw [getInterpolator_eq, head_objects h], ?_, fun _ => rfl, fun ha => ?_, ht⟩
    · intro m e; cases e
    · obtain ⟨_, _, _, _, _, _, _, _, e, _⟩ := ha
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := h
      rw [e] at h1; cases h1

/-! ### Lists of interpolators -/

theorem interpolators_none {a : V} {kind : Kind} {l : List (Key × V)} (ht : ∀ p ∈ l, kind.takes p.1 = true) :
    getInterpolators a kind l = none ↔ ∃ p ∈ l, getInterpolator (a.get p.1) p.2 = none := by
  induction l with
  | nil => simp [getInterpolators]
  | cons p l ih =>
    have ih := ih fun q hq => ht q (List.mem_cons_of_mem _ hq)
    simp only [getInterpolators]
    rw [ite_eq_left (ht p List.mem_cons_self)]
    cases e : getInterpolator (a.get p.1) p.2 with
    | none => simp [e]
    | some f => simp [ih, e]

theorem interpolators_some {a : V} {kind : Kind} {l : List (Key × V)} {fs : List (Key × Interp)} (ht : ∀ p ∈ l, kind.takes p.1 = true)
    (h : getInterpolators a kind l = some fs) : fs.map Prod.fst = l.map Prod.fst ∧
      ∀ k y, find k l = some y → ∃ f, getInterpolator (a.get k) y = some f ∧ find k fs = some f := by
  induction l generalizing fs with
  | nil => simp only [getInterpolators, Option.some.injEq] at h; subst h; exact ⟨rfl, fun k y h => by cases h⟩
  | cons p l ih =>
    simp only [getInterpolators] at h
    rw [ite_eq_left (ht p List.mem_cons_self)] at h
    cases e : getInterpolator (a.get p.1) p.2 with
    | none => rw [e] at h; cases h
    | some f =>
      rw [e] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨gs, hg, rfl⟩ := h
      have ih := ih (fun q hq => ht q (List.mem_cons_of_mem _ hq)) hg
      refine ⟨by simp [ih.1], fun k y hk => ?_⟩
      simp only [find] at hk ⊢
      split at hk
      · next e1 => cases hk; subst e1; exact ⟨f, e, by simp⟩
      · next e1 => rw [ite_eq_right e1]; exact ih.2 k y hk

mutual
theorem call_mono (t : Dbl) : ∀ (f : Interp) (n : Nat), n ≤ (call t f n).2
  | .const _, n => by simp [call]
  | .num _ _, n => by simp [call]
  | .date _ _, n => by simp [call]
  | .obj _ l, n => by have := calls_mono t l (n + 1); simp only [call]; omega
theorem calls_mono (t : Dbl) : ∀ (l : List (Key × Interp)) (n : Nat), n ≤ (calls t l n).2
  | [], n => by simp [calls]
  | (_, f) :: l, n => by
    have h1 := call_mono t f n
    have h2 := calls_mono t l (call t f n).2
    simp only [calls]; omega
end

theorem calls_keys (t : Dbl) (l : List (Key × Interp)) (n : Nat) : (calls t l n).1.map Prod.fst = l.map Prod.fst := by
  induction l generalizing n with
  | nil => rfl
  | cons p l ih => simp only [calls, List.map_cons, ih]

theorem calls_find (t : Dbl) {l : List (Key × Interp)} {k : Key} {f : Interp} (h : find k l = some f) (n : Nat) :
    ∃ m, n ≤ m ∧ (call t f m).2 ≤ (calls t l n).2 ∧ find k (calls t l n).1 = some (call t f m).1 := by
  induction l generalizing n with
  | nil => cases h
  | cons p l ih =>
    simp only [find] at h
    simp only [calls, find]
    split at h
    · next e => cases h; exact ⟨n, Nat.le_refl _, calls_mono _ _ _, by rw [ite_eq_left e]⟩
    · next e =>
      obtain ⟨m, h1, h2, h3⟩ := ih h (call t p.2 n).2
      have := call_mono t p.2 n
      exact ⟨m, by omega, h2, by rw [ite_eq_right e]; exact h3⟩

/-! ### The walk -/

theorem reached_at {a b : V} {p : List Key} {x y : V} (r : Reached a b p x y) : b.at p = some y := by
  induction r with
  | here => rfl
  | down _ hk _ ih => simp only [V.at, hk, Option.bind_some, ih]

theorem reached_snoc {a b : V} {p : List Key} {x y y' : V} {k : Key} (r : Reached a b p x y) (h : Arrays x y ∨ Objects x y)
    (hk : find k y.entries = some y') : Reached a b (p ++ [k]) (x.get k) y' := by
  induction r with
  | here => exact .down h hk (.here _ _)
  | down h' hk' _ ih => exact .down h' hk' (ih h hk)

theorem at_append (v : V) (p q : List Key) : v.at (p ++ q) = (v.at p).bind fun w => w.at q := by
  induction p generalizing v with
  | nil => rfl
  | cons k p ih =>
    simp only [List.cons_append, V.at]
    cases find k v.entries with
    | none => rfl
    | some w => exact ih w

/-- What an interpolator gives at a reached position is what the interpolator of the two values there gives, for a number of
    objects between those before and after the call. -/
theorem reached_call {a b : V} {p : List Key} {x y : V} (r : Reached a b p x y) :
    ∀ {f : Interp}, getInterpolator a b = some f → ∃ g, getInterpolator x y = some g ∧
      ∀ t n, ∃ m, n ≤ m ∧ (call t g m).2 ≤ (call t f n).2 ∧ (call t f n).1.at p = some (call t g m).1 := by
  induction r with
  | here a b => exact fun {f} h => ⟨f, h, fun t n => ⟨n, Nat.le_refl _, Nat.le_refl _, rfl⟩⟩
  | @down a b y x' y' k p h hk _ ih =>
    intro f hf
    obtain ⟨kind, e, _, _, _, ht⟩ := walk_of h
    rw [e, Option.map_eq_some_iff] at hf
    obtain ⟨fs, hfs, rfl⟩ := hf
    obtain ⟨g0, h0, hg0⟩ := (interpolators_some ht hfs).2 k y hk
    obtain ⟨g, hg, hc⟩ := ih h0
    refine ⟨g, hg, fun t n => ?_⟩
    obtain ⟨m0, l0, u0, e0⟩ := calls_find t hg0 (n + 1)
    obtain ⟨m, l1, u1, e1⟩ := hc t m0
    refine ⟨m, by omega, by simp only [call]; omega, ?_⟩
    have tk : kind.takes k = true := ht _ (find_mem hk)
    simp only [call, V.at, V.entries, find_filter, tk, ite_true, e0, Option.bind_some, e1]

/-! ### Errors -/

/-- At every position that the recursion reaches, and nowhere else, GetInterpolator can throw. -/
def Rejected (a b : V) : Prop := ∃ p x y, Reached a b p x y ∧ (Mismatch x y ∨ ToNull x y)

theorem head_throws {a b : V} (h : Mismatch a b ∨ ToNull a b) : head a b = .throws := by
  have nk : ¬ Kept a b := by
    rcases h with h | ⟨⟨_, _, _, _, rfl⟩, rfl⟩
    · exact h.1
    · rintro (k | k) <;> cases k
  have nn : ¬ (a = .undef ∨ a = .null) := by
    rcases h with h | ⟨⟨_, _, _, _, rfl⟩, rfl⟩
    · rintro (k | k); exact h.2.1 k; exact h.2.2.1 k
    · rintro (k | k) <;> cases k
  unfold head
  rw [ite_eq_right (fun c => nk ((kept_iff _ _).2 c)), ite_eq_right (fun c => nn ((nullish_iff _).1 c))]
  rcases h with h | ⟨⟨i, k, own, rest, rfl⟩, rfl⟩
  · rw [ite_eq_left]; simpa using h.2.2.2
  · cases k <;> simp [headKinds, V.typeOf, V.isArr]

theorem rejected_throws {a b : V} (h : Rejected a b) : getInterpolator a b = none := by
  obtain ⟨p, x, y, r, h⟩ := h
  induction r with
  | here a b => rw [getInterpolator_eq, head_throws h]
  | @down a b y x' y' k p h' hk _ ih =>
    obtain ⟨kind, e, _, _, _, ht⟩ := walk_of h'
    rw [e, (interpolators_none ht).2 ⟨_, find_mem hk, ih h⟩]; rfl

theorem find_of_mem {l : List (Key × V)} (hd : distincts l = true) {k : Key} {v : V} (h : (k, v) ∈ l) :
    find k l = some v ∧ v.distinct = true := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨j, w⟩ := p
    simp only [distincts, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hd
    rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨by simp [find], hd.1.1⟩
    · have := ih hd.2 h
      exact ⟨by simp only [find]; rw [ite_eq_right (fun e => hd.1.2 _ h e.symm)]; exact this.1, this.2⟩

theorem size_mem {l : List (Key × V)} {k : Key} {v : V} (h : (k, v) ∈ l) : sizeOf v < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  have : sizeOf (k, v) = 1 + sizeOf k + sizeOf v := rfl
  omega

theorem throws_rejected (n : Nat) : ∀ (a b : V), sizeOf b ≤ n → b.distinct = true → getInterpolator a b = none → Rejected a b := by
  induction n with
  | zero => intro a b h; cases b <;> simp at h; all_goals omega
  | succ n ih =>
    intro a b hs hd e
    have go : (Arrays a b ∨ Objects a b) → Rejected a b := by
      intro h
      obtain ⟨kind, e', _, _, _, ht⟩ := walk_of h
      rw [e', Option.map_eq_none_iff, interpolators_none ht] at e
      obtain ⟨⟨k, y⟩, hm, e⟩ := e
      have hb : ∃ j kb own rest, b = .obj j kb own rest := by
        rcases h with ⟨_, _, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, _, e, _⟩ <;> exact ⟨_, _, _, _, e⟩
      obtain ⟨j, kb, own, rest, rfl⟩ := hb
      have hm' := List.mem_filter.1 hm
      have hf := find_of_mem (by simpa only [V.distinct] using hd) hm'.1
      have hz := size_mem hm'.1
      have : sizeOf (V.obj j kb own rest) = 1 + sizeOf j + sizeOf kb + sizeOf own + sizeOf rest := by simp
      obtain ⟨p, x', y', r, w⟩ := ih (a.get k) y (by omega) hf.2 e
      refine ⟨k :: p, x', y', .down h ?_ r, w⟩
      simp only [V.entries, find_filter]; rw [ite_eq_left hm'.2]; exact hf.1
    rw [getInterpolator_eq] at e
    rcases head_cases a b with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hr, h⟩ | ⟨ha, _⟩ | ⟨ho, _⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩
    all_goals first
      | (exact go (.inl ‹_›))
      | (exact go (.inr ‹_›))
      | (exact ⟨[], a, b, .here _ _, hr⟩)
      | (rw [h] at e; cases e)

/-- lib.motion.interpolate.type-mismatch and lib.motion.interpolate.null: GetInterpolator throws exactly if its recursion reaches two values of
    different types of which the first is neither `undefined`, `null` nor NaN and that are not the same, or an object and `null`. -/
theorem interpolate_throws (a b : V) (hd : b.distinct = true) : getInterpolator a b = none ↔ Rejected a b :=
  ⟨throws_rejected _ a b (Nat.le_refl _) hd, rejected_throws⟩

/-- lib.motion.interpolate.type-mismatch: different types, at any position that the recursion reaches, make GetInterpolator throw. -/
theorem interpolate_type_mismatch {a b x y : V} {p : List Key} (r : Reached a b p x y) (h : Mismatch x y) : getInterpolator a b = none :=
  rejected_throws ⟨p, x, y, r, .inl h⟩

/-- lib.motion.interpolate.null: an object and `null`, at any position that the recursion reaches, make GetInterpolator throw. -/
theorem interpolate_null {a b x y : V} {p : List Key} (r : Reached a b p x y) (h : ToNull x y) : getInterpolator a b = none :=
  rejected_throws ⟨p, x, y, r, .inr h⟩

/-! ### Values -/

/-- What an interpolator that is a constant at a position returns there. -/
theorem const_at {a b x y v : V} {p : List Key} {f : Interp} (hf : getInterpolator a b = some f) (r : Reached a b p x y)
    (h : head x y = .done (.const v)) (t : Dbl) (n : Nat) : (call t f n).1.at p = some v := by
  obtain ⟨g, hg, hc⟩ := reached_call r hf
  rw [getInterpolator_eq, h] at hg; cases hg
  obtain ⟨m, _, _, e⟩ := hc t n
  exact e

/-- lib.motion.interpolate.same: at every position that the recursion reaches with the same value on both sides, or with NaN first, the
    interpolator returns the first value (that same object, if it is one) for every t; and for such arguments there is always one. -/
theorem interpolate_same {a b : V} :
    (Kept a b → ∃ f, getInterpolator a b = some f ∧ ∀ t n, (call t f n).1 = a) ∧
    ∀ {f x y p}, getInterpolator a b = some f → Reached a b p x y → Kept x y → ∀ t n, (call t f n).1.at p = some x :=
  ⟨fun h => ⟨.const a, by rw [getInterpolator_eq, head_kept h], fun _ _ => rfl⟩,
   fun hf r h t n => const_at hf r (head_kept h) t n⟩

/-- lib.motion.interpolate.number: at every position that the recursion reaches with two Numbers that are not the same and of which the first
    is not NaN, the value for t is `a + t * (b - a)`, in the arithmetic of ECMAScript; and two such Numbers do not throw. -/
theorem interpolate_number {x y : Dbl} (hs : ¬ Kept (.num x) (.num y)) :
    (∃ f, getInterpolator (.num x) (.num y) = some f) ∧
    ∀ {a b f p}, getInterpolator a b = some f → Reached a b p (.num x) (.num y) →
      ∀ t n, (call t f n).1.at p = some (.num (x.add (t.mul (y.sub x)))) := by
  have h : head (.num x) (.num y) = .done (.num x (y.sub x)) := by
    unfold head
    rw [ite_eq_right (fun c => hs ((kept_iff _ _).2 c))]
    simp [headKinds, V.nullish, V.typeOf, V.isArr]
  refine ⟨⟨_, by rw [getInterpolator_eq, h]⟩, fun hf r t n => ?_⟩
  obtain ⟨g, hg, hc⟩ := reached_call r hf
  rw [getInterpolator_eq, h] at hg; cases hg
  obtain ⟨m, _, _, e⟩ := hc t n
  exact e

/-- lib.motion.interpolate.snap: at every position that the recursion reaches with two values of one other type (String, Boolean, BigInt,
    Symbol, function) that are not the same, the interpolator returns the second value for every t; and two such values do not throw. -/
theorem interpolate_snap {x y : V} (hs : ¬ Kept x y) (ht : x.typeOf = y.typeOf)
    (ho : x.typeOf ∈ ["string", "boolean", "bigint", "symbol", "function"]) :
    (∃ f, getInterpolator x y = some f) ∧
    ∀ {a b f p}, getInterpolator a b = some f → Reached a b p x y → ∀ t n, (call t f n).1.at p = some y := by
  have h : head x y = .done (.const y) := by
    unfold head
    rw [ite_eq_right (fun c => hs ((kept_iff _ _).2 c))]
    cases x <;> simp [V.typeOf] at ho <;> cases y <;> simp [V.typeOf] at ht <;> simp [headKinds, V.nullish, V.typeOf, V.isArr]
  exact ⟨⟨_, by rw [getInterpolator_eq, h]⟩, fun hf r t n => const_at hf r h t n⟩

/-- An object with an identity that no earlier call has given: the `m`-th object that interpolators made, in the call that starts with
    `n` such objects and ends with `n'`. (sec-getinterpolator) -/
def New (n n' : Nat) (i : Id) : Prop := ∃ m, i = .made m ∧ n ≤ m ∧ m < n'

/-- The objects that two calls make are different. -/
theorem new_ne {n n' m m' : Nat} {i j : Id} (h : n' ≤ m) (hi : New n n' i) (hj : New m m' j) : i ≠ j := by
  obtain ⟨a, rfl, _, _⟩ := hi
  obtain ⟨b, rfl, _, _⟩ := hj
  exact fun e => by cases e; omega

/-- An object that an interpolator makes is no object of the program. -/
theorem new_user {n n' : Nat} {i : Id} (hi : New n n' i) (u : Nat) : i ≠ .user u := by
  obtain ⟨a, rfl, _, _⟩ := hi
  exact fun e => by cases e

/-- lib.motion.interpolate.date: at every position that the recursion reaches with two Date objects that are not the same object, the value for
    t is a Date object with the time value `an + t * (bn - an)` (as `new Date` makes it), and it is a new one in each call. -/
theorem interpolate_date {x y : V} {an bn : Dbl} (hs : ¬ Kept x y) (hx : x.time = some an) (hy : y.time = some bn) :
    (∃ f, getInterpolator x y = some f) ∧
    ∀ {a b f p}, getInterpolator a b = some f → Reached a b p x y → ∀ t n, ∃ i, New n (call t f n).2 i ∧
      (call t f n).1.at p = some (.obj i (.date (timeClip (an.add (t.mul (bn.sub an))))) [] []) := by
  have h : head x y = .done (.date an (bn.sub an)) := by
    unfold head
    rw [ite_eq_right (fun c => hs ((kept_iff _ _).2 c))]
    unfold V.time at hx hy
    split at hx <;> cases hx
    split at hy <;> cases hy
    simp [headKinds, V.nullish, V.typeOf, V.isArr]
  refine ⟨⟨_, by rw [getInterpolator_eq, h]⟩, fun hf r t n => ?_⟩
  obtain ⟨g, hg, hc⟩ := reached_call r hf
  rw [getInterpolator_eq, h] at hg; cases hg
  obtain ⟨m, l, u, e⟩ := hc t n
  exact ⟨.made m, ⟨m, rfl, l, by simp only [call] at u; omega⟩, e⟩

/-- What the interpolator of two Arrays or two objects returns: a new one, with an entry for each entry of the second, in order. -/
theorem walk_value {a b x y : V} {p : List Key} {f : Interp} (hf : getInterpolator a b = some f) (r : Reached a b p x y)
    (h : Arrays x y ∨ Objects x y) (t : Dbl) (n : Nat) : ∃ i kind own, New n (call t f n).2 i ∧
      (call t f n).1.at p = some (.obj i kind own []) ∧ own.map Prod.fst = y.entries.map Prod.fst ∧
      (∀ m, kind = .arr m → ∃ j own' rest', y = .obj j (.arr m) own' rest') ∧ (Objects x y → kind = .plain) ∧
      (Arrays x y → ∃ m, kind = .arr m) ∧
      ∀ k y', find k y.entries = some y' → ∃ g m, getInterpolator (x.get k) y' = some g ∧ n ≤ m ∧ (call t g m).2 ≤ (call t f n).2 ∧
        find k own = some (call t g m).1 := by
  obtain ⟨g, hg, hc⟩ := reached_call r hf
  obtain ⟨kind, e, k1, k2, k3, ht⟩ := walk_of h
  rw [e, Option.map_eq_some_iff] at hg
  obtain ⟨fs, hfs, rfl⟩ := hg
  obtain ⟨m, l, u, e1⟩ := hc t n
  have mono := calls_mono t fs (m + 1)
  simp only [call] at u e1
  refine ⟨.made m, kind, (calls t fs (m + 1)).1, ⟨m, rfl, l, by omega⟩, e1, ?_, k1, k2, k3, fun k y' hk => ?_⟩
  · rw [calls_keys]; exact (interpolators_some ht hfs).1
  · obtain ⟨g, g1, g2⟩ := (interpolators_some ht hfs).2 k y' hk
    obtain ⟨m', l', u', e'⟩ := calls_find t g2 (m + 1)
    exact ⟨g, m', g1, by omega, by omega, e'⟩

/-- lib.motion.interpolate.array: at every position that the recursion reaches with two Arrays that are not the same, the value for t is a new
    Array with the length of the second and an element at the same indices, and each element is the value for t of the interpolator from
    the element of the first (what Get finds there) to that of the second. -/
theorem interpolate_array {a b y : V} {p : List Key} {f : Interp} {i j : Id} {l len : Nat} {ownx restx own rest : List (Key × V)}
    (hf : getInterpolator a b = some f) (hy : y = .obj j (.arr len) own rest) (hij : i ≠ j)
    (r : Reached a b p (.obj i (.arr l) ownx restx) y) (t : Dbl) (n : Nat) :
    ∃ i' own', New n (call t f n).2 i' ∧ (call t f n).1.at p = some (.obj i' (.arr len) own' []) ∧
      own'.map Prod.fst = y.entries.map Prod.fst ∧
      ∀ k y', find (.idx k) own = some y' → ∃ g m, getInterpolator (V.get (.obj i (.arr l) ownx restx) (.idx k)) y' = some g ∧
        n ≤ m ∧ (call t g m).2 ≤ (call t f n).2 ∧ find (.idx k) own' = some (call t g m).1 := by
  subst hy
  have h : Arrays (.obj i (.arr l) ownx restx) (.obj j (.arr len) own rest) := ⟨_, _, _, _, _, _, _, _, rfl, rfl, hij⟩
  obtain ⟨i', kind, own', h1, h2, h3, h4, _, h6, h7⟩ := walk_value hf r (.inl h) t n
  obtain ⟨m, rfl⟩ := h6 h
  obtain ⟨_, _, _, e⟩ := h4 m rfl
  cases e
  refine ⟨i', own', h1, h2, h3, fun k y' hk => h7 _ _ ?_⟩
  simp only [V.entries, find_filter]; exact hk

/-- lib.motion.interpolate.object: at every position that the recursion reaches with two objects that are not the same, not Arrays and not both
    Date objects, the value for t is a new ordinary object with the own enumerable String keys of the second, in their order, and each
    property is the value for t of the interpolator from that property of the first (what Get finds) to that of the second. -/
theorem interpolate_object {a b x y : V} {p : List Key} {f : Interp} (hf : getInterpolator a b = some f) (r : Reached a b p x y)
    (h : Objects x y) (t : Dbl) (n : Nat) : ∃ i j kind own rest own', y = .obj j kind own rest ∧ New n (call t f n).2 i ∧
      (call t f n).1.at p = some (.obj i .plain own' []) ∧ own'.map Prod.fst = own.map Prod.fst ∧
      ∀ k y', find k own = some y' → ∃ g m, getInterpolator (x.get k) y' = some g ∧
        n ≤ m ∧ (call t g m).2 ≤ (call t f n).2 ∧ find k own' = some (call t g m).1 := by
  obtain ⟨i, kind, own', h1, h2, h3, _, h5, _, h7⟩ := walk_value hf r (.inr h) t n
  cases h5 h
  obtain ⟨_, _, _, _, j, k', own, rest, _, rfl, _, _, hn, _⟩ := h
  have he : (V.obj j k' own rest).entries = own := by
    simp only [V.entries]
    refine List.filter_eq_self.2 fun p _ => ?_
    cases k' with
    | arr m => cases hn
    | _ => cases p.1 <;> rfl
  rw [he] at h3 h7
  exact ⟨i, j, k', own, rest, own', rfl, h1, h2, h3, h7⟩

/-- lib.motion.interpolate.date, .array and .object, "for each t": at every position that the recursion reaches with two Date objects, two
    Arrays or two other objects, two calls of the interpolator, one after the other, return objects that are not the same, also when
    t is the same, and neither is an object of the program. -/
theorem interpolate_new_each {a b x y : V} {p : List Key} {f : Interp} (hf : getInterpolator a b = some f) (r : Reached a b p x y)
    (h : Arrays x y ∨ Objects x y ∨ (¬ Kept x y ∧ x.time.isSome = true ∧ y.time.isSome = true)) (t t' : Dbl) {n n' : Nat}
    (hn : (call t f n).2 ≤ n') : ∃ v w, (call t f n).1.at p = some v ∧ (call t' f n').1.at p = some w ∧ v.same w = false ∧
      ∀ u k own rest, v.same (.obj (.user u) k own rest) = false ∧ w.same (.obj (.user u) k own rest) = false := by
  have key : ∀ t n, ∃ i k own, New n (call t f n).2 i ∧ (call t f n).1.at p = some (.obj i k own []) := by
    intro t n
    have go : (Arrays x y ∨ Objects x y) → ∃ i k own, New n (call t f n).2 i ∧ (call t f n).1.at p = some (.obj i k own []) := fun h => by
      obtain ⟨i, k, own, h1, h2, _⟩ := walk_value hf r h t n
      exact ⟨i, k, own, h1, h2⟩
    rcases h with h | h | ⟨hs, hx, hy⟩
    · exact go (.inl h)
    · exact go (.inr h)
    · obtain ⟨an, hx⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨bn, hy⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨i, h1, h2⟩ := (interpolate_date hs hx hy).2 hf r t n
      exact ⟨i, _, _, h1, h2⟩
  obtain ⟨i, k, own, hi, e1⟩ := key t n
  obtain ⟨j, k', own', hj, e2⟩ := key t' n'
  exact ⟨_, _, e1, e2, by simpa [V.same] using new_ne hn hi hj, fun u _ _ _ =>
    ⟨by simpa [V.same] using new_user hi u, by simpa [V.same] using new_user hj u⟩⟩

end Pkg21StdlibMotion10
end SvelteStdlib
