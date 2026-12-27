/-
  Annex D.6 (SvelteRender), work package 02-markup-11: Clsx without a bound (sec-toclassvalue), as the relation
  `Clsx C v s` ("Clsx(v) is s"), and its agreement with the computation `clsx` that the executable runs.
-/
import SvelteRender.Pkg02Markup11

namespace SvelteRender.Pkg02Markup11

open SvelteCore

variable {V : Type} {C : Vals V}

/-- The result of a computation that ends normally. -/
theorem bind_ok {α β : Type} {x : R V α} {f : α → R V β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem pure_ok {α : Type} {a b : α} (h : (pure a : R V α) = .ok b) : a = b := by cases h; rfl

mutual
/-- Clsx(value) is the String (sec-toclassvalue): a String or a Number as itself (step 1), an array by its elements
    (step 2, `Parts`), another object by the keys of its truthy properties (step 3), and the empty String for
    every other value (step 4). -/
inductive Clsx (C : Vals V) : V → String → Prop
  | text {v s} : C.shape v = .ok .text → C.text v = .ok s → Clsx C v s
  | arr {v xs ps} : C.shape v = .ok (.arr xs) → Parts C xs ps → Clsx C v (joined ps)
  | obj {v es} : C.shape v = .ok (.obj es) → Clsx C v (keysText (truthyKeys C.toRCtx es))
  | nullish {v} : C.shape v = .ok .nullish → Clsx C v ""
  | prim {v} : C.shape v = .ok .prim → Clsx C v ""
  | fn {v} : C.shape v = .ok .fn → Clsx C v ""
/-- The parts that the elements of an array give (sec-toclassvalue, Clsx step 2.b): a falsy element gives none
    (`falsy`), a truthy one its own Clsx if that is not the empty String. -/
inductive Parts (C : Vals V) : List V → List String → Prop
  | nil : Parts C [] []
  | falsy {x xs ps} : C.truthy x = false → Parts C xs ps → Parts C (x :: xs) ps
  | empty {x xs ps} : C.truthy x = true → Clsx C x "" → Parts C xs ps → Parts C (x :: xs) ps
  | part {x xs s ps} : C.truthy x = true → Clsx C x s → s ≠ "" → Parts C xs ps → Parts C (x :: xs) (s :: ps)
end

theorem parts_of (n : Nat) (ih : ∀ v s, clsx C n v = .ok s → Clsx C v s) : ∀ (xs : List V) (ps : List String),
    mapR (fun x => if C.truthy x then clsx C n x else pure "") xs = .ok ps → Parts C xs (ps.filter (· ≠ ""))
  | [], ps, h => by cases h; exact .nil
  | x :: xs, ps, h => by
    unfold mapR at h
    obtain ⟨p, h1, h⟩ := bind_ok h
    obtain ⟨qs, h2, h⟩ := bind_ok h
    cases h
    have hr := parts_of n ih xs qs h2
    by_cases ht : C.truthy x = true
    · rw [ite_eq_left ht] at h1
      have hx := ih x p h1
      by_cases hp : p = ""
      · subst hp; simpa using Parts.empty ht hx hr
      · rw [List.filter_cons_of_pos (by simpa using hp)]
        exact .part ht hx hp hr
    · rw [ite_eq_right ht] at h1
      cases h1
      simpa using Parts.falsy (by simpa using ht) hr

/-- **What `clsx` computes is Clsx(value)**, whatever the bound is. -/
theorem clsx_sound : ∀ (n : Nat) (v : V) (s : String), clsx C n v = .ok s → Clsx C v s
  | 0, _, _, h => by cases h
  | n + 1, v, s, h => by
    unfold clsx at h
    obtain ⟨sh, h1, h⟩ := bind_ok h
    cases sh with
    | text => exact .text h1 h
    | arr xs =>
      obtain ⟨ps, h2, h⟩ := bind_ok h
      cases h
      exact .arr h1 (parts_of n (clsx_sound n) xs ps h2)
    | obj es => cases h; exact .obj h1
    | nullish => cases h; exact .nullish h1
    | prim => cases h; exact .prim h1
    | fn => cases h; exact .fn h1

mutual
/-- **Every Clsx(value) is computed with a bound that is large enough**, and with every larger one. -/
theorem clsx_complete {v : V} {s : String} : Clsx C v s → ∃ n, ∀ m, n ≤ m → clsx C m v = .ok s
  | .text h1 h2 => ⟨1, fun m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [clsx, h1]; exact h2⟩
  | .arr h1 h2 => by
    obtain ⟨n, hn⟩ := parts_complete h2
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hm)
    obtain ⟨qs, h3, h4⟩ := hn m (by omega)
    rw [clsx, h1]
    simp only [bind, Except.bind, h3, h4]
    rfl
  | .obj h1 => ⟨1, fun m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [clsx, h1]; rfl⟩
  | .nullish h1 => ⟨1, fun m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [clsx, h1]; rfl⟩
  | .prim h1 => ⟨1, fun m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [clsx, h1]; rfl⟩
  | .fn h1 => ⟨1, fun m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [clsx, h1]; rfl⟩
/-- The parts of the elements of an array are computed with a bound that is large enough. -/
theorem parts_complete {xs : List V} {ps : List String} : Parts C xs ps → ∃ n, ∀ m, n ≤ m →
    ∃ qs, mapR (fun x => if C.truthy x then clsx C m x else pure "") xs = .ok qs ∧ qs.filter (· ≠ "") = ps
  | .nil => ⟨0, fun _ _ => ⟨[], rfl, rfl⟩⟩
  | .falsy ht hr => by
    obtain ⟨n, hn⟩ := parts_complete hr
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨qs, h1, h2⟩ := hn m hm
    refine ⟨"" :: qs, ?_, by simpa using h2⟩
    simp only [mapR, ht, h1]; rfl
  | .empty ht hx hr => by
    obtain ⟨n, hn⟩ := parts_complete hr
    obtain ⟨k, hk⟩ := clsx_complete hx
    refine ⟨max n k, fun m hm => ?_⟩
    obtain ⟨qs, h1, h2⟩ := hn m (by omega)
    refine ⟨"" :: qs, ?_, by simpa using h2⟩
    simp only [mapR, ht, h1, hk m (by omega)]; rfl
  | .part (s := s) ht hx hs hr => by
    obtain ⟨n, hn⟩ := parts_complete hr
    obtain ⟨k, hk⟩ := clsx_complete hx
    refine ⟨max n k, fun m hm => ?_⟩
    obtain ⟨qs, h1, h2⟩ := hn m (by omega)
    refine ⟨s :: qs, ?_, by rw [List.filter_cons_of_pos (by simpa using hs), h2]⟩
    simp only [mapR, ht, h1, hk m (by omega)]; rfl
end

/-- Clsx(value) is one String. -/
theorem clsx_unique {v : V} {s t : String} (h1 : Clsx C v s) (h2 : Clsx C v t) : s = t := by
  obtain ⟨n, hn⟩ := clsx_complete h1
  obtain ⟨k, hk⟩ := clsx_complete h2
  have := (hn (max n k) (by omega)).symm.trans (hk (max n k) (by omega))
  exact Except.ok.inj this

/-- Clsx of an array is the parts of its elements, joined with single spaces. -/
theorem clsx_arr {v : V} {xs : List V} (h : C.shape v = .ok (.arr xs)) (s : String) :
    Clsx C v s ↔ ∃ ps, Parts C xs ps ∧ s = joined ps := by
  constructor
  · intro hc
    cases hc with
    | arr h1 h2 => rw [h] at h1; cases h1; exact ⟨_, h2, rfl⟩
    | text h1 | obj h1 | nullish h1 | prim h1 | fn h1 => rw [h] at h1; cases h1
  · rintro ⟨ps, h1, rfl⟩; exact .arr h h1

/-- The String of the keys is the keys without the empty ones at the start, joined with single spaces; without an empty
    key before the first other one, it is the keys joined with single spaces. -/
theorem keysText_eq (ks : List String) : keysText ks = joined (ks.dropWhile (· == "")) ∧
    (ks.head? ≠ some "" → keysText ks = joined ks) := by
  have hstep : ∀ (ks : List String) (s : String), s ≠ "" →
      ks.foldl (fun s k => (if s = "" then s else s ++ " ") ++ k) s = joined (s :: ks) := by
    intro ks
    induction ks with
    | nil => intro s _; rfl
    | cons k ks ih =>
      intro s hs
      have hne : (s ++ " ") ++ k ≠ "" := by
        intro h
        have := congrArg String.length h
        simp at this
      rw [List.foldl_cons, ite_eq_right hs, ih _ hne]
      rfl
  have h1 : keysText ks = joined (ks.dropWhile (· == "")) := by
    unfold keysText
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      by_cases hk : k = ""
      · subst hk
        simpa using ih
      · rw [List.dropWhile_cons_of_neg (by simpa using hk), List.foldl_cons]
        simpa using hstep ks k hk
  refine ⟨h1, fun h => ?_⟩
  rw [h1]
  cases ks with
  | nil => rfl
  | cons k ks => rw [List.dropWhile_cons_of_neg (by simpa using h)]

/-- Clsx of another object is the String of the keys of its truthy properties. -/
theorem clsx_obj {v : V} {es : List (String × V)} (h : C.shape v = .ok (.obj es)) (s : String) :
    Clsx C v s ↔ s = keysText (truthyKeys C.toRCtx es) := by
  constructor
  · intro hc
    cases hc with
    | obj h1 => rw [h] at h1; cases h1; rfl
    | text h1 | arr h1 | nullish h1 | prim h1 | fn h1 => rw [h] at h1; cases h1
  · rintro rfl; exact .obj h

/-- Clsx of a String or a Number is the String of it. -/
theorem clsx_text {v : V} (h : C.shape v = .ok .text) (s : String) : Clsx C v s ↔ C.text v = .ok s := by
  constructor
  · intro hc
    cases hc with
    | text h1 h2 => exact h2
    | obj h1 | arr h1 | nullish h1 | prim h1 | fn h1 => rw [h] at h1; cases h1
  · exact .text h

/-- No part of an array is empty. -/
theorem parts_ne {xs : List V} {ps : List String} : Parts C xs ps → ∀ p ∈ ps, p ≠ ""
  | .nil => by simp
  | .falsy _ hr | .empty _ _ hr => parts_ne hr
  | .part _ _ hs hr => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hs
    · exact parts_ne hr p hp

end SvelteRender.Pkg02Markup11
