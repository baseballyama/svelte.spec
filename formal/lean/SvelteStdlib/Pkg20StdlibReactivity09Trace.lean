/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: what follows for the logs of programs
  from the conditions of their events (`Legal`).
-/
import SvelteStdlib.Pkg20StdlibReactivity09Queue

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)

theorem Legal.left {a c : List Ev} (h : Legal (a ++ c)) : Legal a := fun x e y hs => h x e (y ++ c) (by rw [hs]; simp)

theorem Legal.at {l a c : List Ev} {e : Ev} (h : Legal l) (hs : l = a ++ e :: c) : Allowed a e := h a e c hs

/-- Two positions of a list. -/
theorem split_two {α : Type} {a b c d : List α} {x y : α} (h : a ++ x :: b = c ++ y :: d) : (a = c ∧ x = y ∧ b = d) ∨ (∃ m, c = a ++ x :: m) ∨ (∃ m, a = c ++ y :: m) := by
  rcases List.append_eq_append_iff.1 h with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
  · cases m with
    | nil => simp at h1 h2; exact .inl ⟨h1.symm, h2.1, h2.2⟩
    | cons z m => simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inr (.inl ⟨m, h1⟩)
  · cases m with
    | nil => simp at h1 h2; exact .inl ⟨h1, h2.1.symm, h2.2.symm⟩
    | cons z m => simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inr (.inr ⟨m, h1⟩)

theorem look_app (a c : List Ev) (s : Nat) : look (a ++ c) s = c.foldl (View.next s) (look a s) := by simp [look]

theorem look_cons (a c : List Ev) (e : Ev) (s : Nat) : look (a ++ e :: c) s = look ((a ++ [e]) ++ c) s := by simp

/-- [[Value]] changes only by `made` and `wrote`. -/
theorem look_val {c : List Ev} {s : Nat} (h1 : ∀ v, Ev.wrote s v ∉ c) (h2 : ∀ v x y z, Ev.made s v x y z ∉ c) (a : List Ev) : (look (a ++ c) s).val = (look a s).val := by
  induction c generalizing a with
  | nil => simp
  | cons e c ih =>
    rw [look_cons, ih (fun v h => h1 v (List.mem_cons_of_mem _ h)) (fun v x y z h => h2 v x y z (List.mem_cons_of_mem _ h)), look_snoc]
    cases e <;> simp only [View.next]
    case made s' v x y z => split; (next e => subst e; exact absurd List.mem_cons_self (h2 v x y z)); (next => rfl)
    case wrote s' v => split; (next e => subst e; exact absurd List.mem_cons_self (h1 v)); (next => rfl)
    case call y f args => cases y <;> (try simp only []) <;> (try split) <;> rfl
    all_goals first | rfl | (split <;> rfl)

/-- [[Subscribers]] changes only by `join` and `leave`. -/
theorem look_subs {c : List Ev} {s : Nat} (h1 : ∀ sid f i, Ev.join s sid f i ∉ c) (h2 : ∀ sid, Ev.leave s sid ∉ c) (a : List Ev) : (look (a ++ c) s).subs = (look a s).subs := by
  induction c generalizing a with
  | nil => simp
  | cons e c ih =>
    rw [look_cons, ih (fun v x y h => h1 v x y (List.mem_cons_of_mem _ h)) (fun v h => h2 v (List.mem_cons_of_mem _ h)), look_snoc]
    cases e <;> simp only [View.next]
    case join s' v x y => split; (next e => subst e; exact absurd List.mem_cons_self (h1 v x y)); (next => rfl)
    case leave s' v => split; (next e => subst e; exact absurd List.mem_cons_self (h2 v)); (next => rfl)
    case call y f args => cases y <;> (try simp only []) <;> (try split) <;> rfl
    all_goals first | rfl | (split <;> rfl)

/-- [[Stop]] is set only by `started`. -/
theorem look_stop {c : List Ev} {s : Nat} (h1 : ∀ sid f, Ev.started s sid f ∉ c) (a : List Ev) (h : (look a s).stop = none) : (look (a ++ c) s).stop = none := by
  induction c generalizing a with
  | nil => simpa using h
  | cons e c ih =>
    rw [look_cons]
    refine ih (fun v x h => h1 v x (List.mem_cons_of_mem _ h)) _ ?_
    rw [look_snoc]
    cases e <;> simp only [View.next]
    case started s' v x => split; (next e => subst e; exact absurd List.mem_cons_self (h1 v x)); (next => exact h)
    case call y f args => cases y <;> (try simp only []) <;> (try split) <;> exact h
    all_goals first | exact h | (split <;> first | exact h | rfl)

/-- A subscriber stays until it leaves. -/
theorem stays {c : List Ev} {s sid : Nat} (h1 : Ev.leave s sid ∉ c) (a : List Ev) (h : sid ∈ (look a s).subs) : sid ∈ (look (a ++ c) s).subs := by
  induction c generalizing a with
  | nil => simpa using h
  | cons e c ih =>
    rw [look_cons]
    refine ih (fun h => h1 (List.mem_cons_of_mem _ h)) _ ?_
    rw [look_snoc]
    cases e <;> simp only [View.next]
    case join s' v x y => split; (next e => exact List.mem_append_left _ h); (next => exact h)
    case leave s' v =>
      split
      · next e =>
        subst e
        have : sid ≠ v := by rintro rfl; exact h1 List.mem_cons_self
        exact List.mem_filter.2 ⟨h, by simpa using this⟩
      · exact h
    case call y f args => cases y <;> (try simp only []) <;> (try split) <;> exact h
    all_goals first | exact h | (split <;> exact h)

theorem next_subs {x : View} {s sid : Nat} {e : Ev} (h : sid ∈ (x.next s e).subs) : sid ∈ x.subs ∨ ∃ f i, e = .join s sid f i := by
  unfold View.next at h
  split at h <;> (try split at h) <;> simp_all
  grind

/-- A subscriber has joined. -/
theorem has_joined {s sid : Nat} (l : List Ev) : sid ∈ (look l s).subs → ∃ f i, Ev.join s sid f i ∈ l := by
  suffices ∀ (c a : List Ev), sid ∈ (look (a ++ c) s).subs → sid ∈ (look a s).subs ∨ ∃ f i, Ev.join s sid f i ∈ c by
    intro h; have := this l [] h; simpa [look_nil] using this
  intro c
  induction c with
  | nil => intro a h; left; simpa using h
  | cons e c ih =>
    intro a h
    rw [look_cons] at h
    rcases ih _ h with h | ⟨f, i, h⟩
    · rw [look_snoc] at h
      rcases next_subs h with h | ⟨f, i, rfl⟩
      · exact .inl h
      · exact .inr ⟨f, i, List.mem_cons_self⟩
    · exact .inr ⟨f, i, List.mem_cons_of_mem _ h⟩

/-- A record joins once. -/
theorem join_once {l a c : List Ev} {s sid : Nat} {f i : Val} (L : Legal l) (h : l = a ++ .join s sid f i :: c) {s' : Nat} {f' i' : Val} : Ev.join s' sid f' i' ∉ a ∧ Ev.join s' sid f' i' ∉ c := by
  refine ⟨fun hm => Nat.lt_irrefl _ (L.at h _ _ _ _ hm), fun hm => ?_⟩
  obtain ⟨a', c', rfl⟩ := List.append_of_mem hm
  exact Nat.lt_irrefl _ (L.at (a := a ++ .join s sid f i :: a') (e := .join s' sid f' i') (c := c') (by rw [h]; simp) s sid f i (by simp))

/-- What is known of a record from its event `join`. -/
theorem join_unique {l : List Ev} {s s' sid : Nat} {f i f' i' : Val} (L : Legal l) (h : Ev.join s sid f i ∈ l) (h' : Ev.join s' sid f' i' ∈ l) : s = s' ∧ f = f' ∧ i = i' := by
  obtain ⟨a, c, e⟩ := List.append_of_mem h
  have := join_once L e (s' := s') (f' := f') (i' := i')
  rw [e] at h'
  rcases List.mem_append.1 h' with h' | h'
  · exact absurd h' this.1
  · rcases List.mem_cons.1 h' with h' | h'
    · cases h'; exact ⟨rfl, rfl, rfl⟩
    · exact absurd h' this.2

/-- A record that is not subscribed any more never comes back. -/
theorem no_return {a : List Ev} {s sid : Nat} {f i : Val} (hj : Ev.join s sid f i ∈ a) (h : sid ∉ (look a s).subs) (c : List Ev) (L : Legal (a ++ c)) : sid ∉ (look (a ++ c) s).subs := by
  induction c generalizing a with
  | nil => simpa using h
  | cons e c ih =>
    rw [look_cons]
    refine ih (List.mem_append_left _ hj) ?_ (by simpa using L)
    rw [look_snoc]
    cases e <;> simp only [View.next]
    case join s' v x y =>
      split
      · have := L.at (a := a) (e := .join s' v x y) rfl _ _ _ _ hj
        intro h'; rcases List.mem_append.1 h' with h' | h'
        · exact h h'
        · simp at h'; omega
      · exact h
    case leave s' v => split; exact fun h' => h (List.mem_filter.1 h').1; exact h
    case call y f args => cases y <;> (try simp only []) <;> (try split) <;> exact h
    all_goals first | exact h | (split <;> exact h)

/-- `made` occurs once for each store. -/
theorem made_once {l a c : List Ev} {s : Nat} {v x y z : Val} (L : Legal l) (h : l = a ++ c) (hm : Ev.made s v x y z ∈ a) : ∀ v' x' y' z', Ev.made s v' x' y' z' ∉ c := by
  intro v' x' y' z' hc
  obtain ⟨c1, c2, rfl⟩ := List.append_of_mem hc
  exact L.at (a := a ++ c1) (e := .made s v' x' y' z') (c := c2) (by rw [h]; simp) v x y z (List.mem_append_left _ hm)

/-! ## The events of one set -/

/-- The notifications of the set `t`: subscriber records and values. -/
def ofSet (t : Nat) (q : List (Nat × Nat × Val)) : List (Nat × Val) := (q.filter (·.1 = t)).map (·.2)

@[simp] theorem ofSet_append (t : Nat) (p q : List (Nat × Nat × Val)) : ofSet t (p ++ q) = ofSet t p ++ ofSet t q := by simp [ofSet]
theorem mem_ofSet {t sid : Nat} {v : Val} {q : List (Nat × Nat × Val)} : (sid, v) ∈ ofSet t q ↔ (t, sid, v) ∈ q := by
  simp only [ofSet, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨t', s', v'⟩, ⟨h1, h2⟩, h3⟩; simp at h2 h3; obtain ⟨rfl, rfl⟩ := h3; subst h2; exact h1
  · intro h; exact ⟨_, ⟨h, by simp⟩, rfl⟩

theorem ofSet_nil {t : Nat} {q : List (Nat × Nat × Val)} (h : ∀ sid v, (t, sid, v) ∉ q) : ofSet t q = [] := by
  rw [ofSet, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro ⟨t', s, v⟩ hm e; simp at e; subst e; exact h _ _ hm

/-- lib.store.writable.order: a set notifies the subscribers in the order in which they subscribed, each at most once. -/
theorem notified_sorted {l : List Ev} (L : Legal l) (t : Nat) : ((ofSet t (enqs l)).map (·.1)).Pairwise (· < ·) := by
  suffices ∀ (c a : List Ev), Legal (a ++ c) → ((ofSet t (enqs a)).map (·.1)).Pairwise (· < ·) → ((ofSet t (enqs (a ++ c))).map (·.1)).Pairwise (· < ·) by
    exact this l [] L (by simp [ofSet, enqs])
  intro c
  induction c with
  | nil => intro a _ h; simpa using h
  | cons e c ih =>
    intro a L h
    have : a ++ e :: c = (a ++ [e]) ++ c := by simp
    rw [this]
    refine ih _ (by rw [← this]; exact L) ?_
    rw [enqs_append, ofSet_append, List.map_append]
    by_cases he : ∃ sid x, e = .enq t sid x
    · obtain ⟨sid, x, rfl⟩ := he
      obtain ⟨_, _, _, _, _, _, h4⟩ := L.at (a := a) (e := .enq t sid x) rfl
      have : (ofSet t (enqs [.enq t sid x])).map (·.1) = [sid] := by simp [ofSet, enqs]
      rw [this]
      refine pairwise_snoc h fun y hy => ?_
      obtain ⟨⟨y', v⟩, hy2, rfl⟩ := List.mem_map.1 hy
      exact h4 _ _ (mem_enqs.1 (mem_ofSet.1 hy2))
    · have : ofSet t (enqs [e]) = [] := ofSet_nil fun sid v hm => he ⟨sid, v, by simpa [eq_comm] using mem_enqs.1 hm⟩
      rw [this]; simpa using h

/-- Two increasing lists with the same elements. -/
theorem sorted_eq : ∀ {l m : List Nat}, l.Pairwise (· < ·) → m.Pairwise (· < ·) → (∀ x, x ∈ l ↔ x ∈ m) → l = m
  | [], [], _, _, _ => rfl
  | [], y :: m, _, _, h => absurd ((h y).2 List.mem_cons_self) (by simp)
  | x :: l, [], _, _, h => absurd ((h x).1 List.mem_cons_self) (by simp)
  | x :: l, y :: m, hl, hm, h => by
    rw [List.pairwise_cons] at hl hm
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 List.mem_cons_self) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 List.mem_cons_self) with e' | e'
        · exact e'.symm
        · have := hm.1 _ e; have := hl.1 _ e'; omega
    subst e
    congr 1
    refine sorted_eq hl.2 hm.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
      · subst e; exact absurd (hl.1 _ hz) (Nat.lt_irrefl _)
      · exact e
    · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
      · subst e; exact absurd (hm.1 _ hz) (Nat.lt_irrefl _)
      · exact e

/-- The chain of a delivery: a delivery of the set `t` to `sid` is that of a notification, whose value was the value of the store when it was enqueued; before that, the set called
    the invalidate callback of `sid`, a subscriber of the store that the set `t` wrote; and that store was started when the set began. -/
theorem delivery_origin {l a c : List Ev} {t sid : Nat} {f : Val} {args : List Val} (L : Legal l) (h : l = a ++ .call (.deliver t sid) f args :: c) :
    ∃ s i v a1 a2 a3 w, a = a1 ++ .call (.inv t sid) i [] :: a2 ++ .enq t sid v :: a3 ∧ .join s sid f i ∈ a1 ∧ args = [v] ∧ v = (look (a1 ++ .call (.inv t sid) i [] :: a2) s).val ∧
      sid ∈ (look a1 s).subs ∧ a1[t]? = some (.wrote s w) ∧ (look (a1.take t) s).stop ≠ none := by
  obtain ⟨s, i, v, h1, h2, rfl⟩ := L.at h
  obtain ⟨b, a3, rfl⟩ := List.append_of_mem h2
  have L' : Legal (b ++ .enq t sid v :: a3) := by rw [h] at L; exact L.left
  obtain ⟨s', r, i', h3, h4, h5, _⟩ := L'.at rfl
  obtain ⟨a1, a2, rfl⟩ := List.append_of_mem h4
  obtain ⟨_, s2, r2, w, h6, h7, h8, h9, _⟩ := L'.left.at rfl
  obtain ⟨rfl, rfl, rfl⟩ := join_unique L' h1 (List.mem_append_left _ h3)
  obtain ⟨rfl, _, _⟩ := join_unique L' h1 (List.mem_append_left _ (List.mem_append_left _ h6))
  exact ⟨s, i, v, a1, a2, a3, w, rfl, by have := (join_unique L' h1 (List.mem_append_left _ (List.mem_append_left _ h6))).2.1; subst this; exact h6, rfl, h5, h7, h8, h9⟩

end Pkg20StdlibReactivity09
end SvelteStdlib
