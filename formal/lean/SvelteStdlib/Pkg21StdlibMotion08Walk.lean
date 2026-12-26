/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: SpringStep component by component (sec-springstep): the result at every
  path that SpringStep comes to, why a step does not settle or fails, and the identities of the objects of the result.
-/
import SvelteStdlib.Pkg21StdlibMotion08Erase

namespace SvelteStdlib
namespace Pkg21StdlibMotion08

open Motion
open Pkg21StdlibMotion01 (Dbl litD)
open Pkg21StdlibMotion07 (Val Js Arg Fail Ctx St Task Slot settles stepD timeClip Inv)

/-- An Array or an object, or `null`: a value that SpringStep animates by its components. (sec-springstep steps 2 and 3) -/
def Ref.container : Ref → Prop
  | .arr _ _ | .obj _ _ | .null => True
  | _ => False

/-- The property of a list of properties with a key, as `Ref.key?`. -/
def lookup (kvs : List (String × Ref)) (k : String) : Option Ref := (kvs.find? (fun p => p.1 == k)).map (·.2)

theorem lookup_cons (k k' : String) (v : Ref) (kvs : List (String × Ref)) :
    lookup ((k', v) :: kvs) k = if k' = k then some v else lookup kvs k := by
  simp only [lookup, List.find?_cons]
  by_cases h : k' = k
  · simp [h]
  · have : (k' == k) = false := by simpa using h
    simp [this, h]

theorem lookup_mem {kvs : List (String × Ref)} {k : String} {v : Ref} (h : lookup kvs k = some v) : k ∈ kvs.map (·.1) := by
  induction kvs with
  | nil => cases h
  | cons p kvs ih =>
    obtain ⟨k', v'⟩ := p
    rw [lookup_cons] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-! ### The result at a path -/

theorem ok_map {α β : Type} {x : Except Fail α} {g : α → β} {b : β} (h : x.map g = .ok b) : ∃ a, x = .ok a ∧ g a = b := by
  cases x with
  | error e => cases h
  | ok a => simp only [Except.map, Except.ok.injEq] at h; exact ⟨a, rfl, h⟩

theorem stepRA_get {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c : Ref} (ts : List Ref) (i : Nat) (ns : List Ref) (s : Bool)
    (h : stepRA J x f q l c i ts = .ok (ns, s)) : ns.length = ts.length ∧ ∀ (j : Nat) t, ts[j]? = some t →
      (c.idx? (i + j) = none → ns[j]? = some t) ∧
      (∀ a, c.idx? (i + j) = some a → ∃ n s', stepR J x f (q ++ [.idx (i + j)]) ((l.idx? (i + j)).getD a) a t = .ok (n, s') ∧
        ns[j]? = some n ∧ (s = true → s' = true)) := by
  induction ts generalizing i ns s with
  | nil => simp only [stepRA] at h; injection h with h; injection h with h _; subst h; exact ⟨rfl, fun j t h => by simp at h⟩
  | cons t ts ih =>
    simp only [stepRA] at h
    have key : ∃ n s' ns' s'', stepRA J x f q l c (i + 1) ts = .ok (ns', s'') ∧ ns = n :: ns' ∧ s = (s' && s'') ∧ (c.idx? i = none → n = t) ∧
        ∀ a, c.idx? i = some a → stepR J x f (q ++ [.idx i]) ((l.idx? i).getD a) a t = .ok (n, s') := by
      split at h
      · rename_i hc
        obtain ⟨⟨ns', s''⟩, h1, h2⟩ := ok_map h
        injection h2 with h2 h3
        exact ⟨t, true, ns', s'', h1, h2.symm, by simp [← h3], fun _ => rfl, fun a ha => by simp [hc] at ha⟩
      · rename_i a hc
        split at h
        · cases h
        · rename_i v hv
          obtain ⟨⟨ns', s''⟩, h1, h2⟩ := ok_map h
          injection h2 with h2 h3
          exact ⟨v.1, v.2, ns', s'', h1, h2.symm, h3.symm, fun hn => by simp [hc] at hn, fun a' ha => by
            rw [hc] at ha; injection ha with ha; subst ha; exact hv⟩
    obtain ⟨n, s', ns', s'', h1, rfl, rfl, h2, h3⟩ := key
    obtain ⟨a, b⟩ := ih (i + 1) ns' s'' h1
    refine ⟨by simp [a], fun j t' hj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
      exact ⟨fun hn => by simp [h2 hn], fun a ha => ⟨n, s', h3 a ha, rfl, fun hs => by simp at hs; exact hs.1⟩⟩
    | succ j =>
      have := b j t' (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega]
      refine ⟨fun hn => by simpa using this.1 hn, fun a ha => ?_⟩
      obtain ⟨n, s', p1, p2, p3⟩ := this.2 a ha
      exact ⟨n, s', p1, by simpa using p2, fun hs => p3 (by simp at hs; exact hs.2)⟩

theorem stepRO_get {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c : Ref} (ts : List (String × Ref)) (ns : List (String × Ref)) (s : Bool)
    (h : stepRO J x f q l c ts = .ok (ns, s)) : ns.map (·.1) = ts.map (·.1) ∧ ∀ k t, lookup ts k = some t →
      (c.key? k = none → lookup ns k = some t) ∧
      (∀ a, c.key? k = some a → ∃ n s', stepR J x f (q ++ [.key k]) ((l.key? k).getD a) a t = .ok (n, s') ∧
        lookup ns k = some n ∧ (s = true → s' = true)) := by
  induction ts generalizing ns s with
  | nil => simp only [stepRO] at h; injection h with h; injection h with h _; subst h; exact ⟨rfl, fun j t h => by cases h⟩
  | cons p ts ih =>
    obtain ⟨k0, t⟩ := p
    simp only [stepRO] at h
    have key : ∃ n s' ns' s'', stepRO J x f q l c ts = .ok (ns', s'') ∧ ns = (k0, n) :: ns' ∧ s = (s' && s'') ∧ (c.key? k0 = none → n = t) ∧
        ∀ a, c.key? k0 = some a → stepR J x f (q ++ [.key k0]) ((l.key? k0).getD a) a t = .ok (n, s') := by
      split at h
      · rename_i hc
        obtain ⟨⟨ns', s''⟩, h1, h2⟩ := ok_map h
        injection h2 with h2 h3
        exact ⟨t, true, ns', s'', h1, h2.symm, by simp [← h3], fun _ => rfl, fun a ha => by simp [hc] at ha⟩
      · rename_i a hc
        split at h
        · cases h
        · rename_i v hv
          obtain ⟨⟨ns', s''⟩, h1, h2⟩ := ok_map h
          injection h2 with h2 h3
          exact ⟨v.1, v.2, ns', s'', h1, h2.symm, h3.symm, fun hn => by simp [hc] at hn, fun a' ha => by
            rw [hc] at ha; injection ha with ha; subst ha; exact hv⟩
    obtain ⟨n, s', ns', s'', h1, rfl, rfl, h2, h3⟩ := key
    obtain ⟨a, b⟩ := ih ns' s'' h1
    refine ⟨by simp [a], fun k t' hj => ?_⟩
    rw [lookup_cons] at hj ⊢
    split at hj
    · rename_i hk
      subst hk; injection hj with hj; subst hj
      simp only [ite_true]
      exact ⟨fun hn => by rw [h2 hn], fun a ha => ⟨n, s', h3 a ha, rfl, fun hs => by simp at hs; exact hs.1⟩⟩
    · rename_i hk
      simp only [hk, ite_false]
      have := b k t' hj
      refine ⟨this.1, fun a ha => ?_⟩
      obtain ⟨n, s', p1, p2, p3⟩ := this.2 a ha
      exact ⟨n, s', p1, p2, fun hs => p3 (by simp at hs; exact hs.2)⟩

/-- A result of SpringStep for an Array: a new Array, and the target is one. (sec-springstep step 2) -/
theorem stepR_arr {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l t n : Ref} {i : Id} {cs : List Ref} {s : Bool}
    (h : stepR J x f q l (.arr i cs) t = .ok (n, s)) :
    ∃ j ts ns, t = .arr j ts ∧ n = .arr (.made f q) ns ∧ stepRA J x f q l (.arr i cs) 0 ts = .ok (ns, s) := by
  cases t <;> simp only [stepR, leafR] at h <;> first | (cases h; done) | skip
  obtain ⟨⟨ns, s'⟩, h1, h2⟩ := ok_map h
  injection h2 with h2 h3; subst h2; subst h3
  exact ⟨_, _, _, rfl, rfl, h1⟩

/-- A result of SpringStep for an object or `null`: a new object, and the target is an object. (sec-springstep step 3) -/
theorem stepR_obj {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t n : Ref} {s : Bool} (hc : c = .null ∨ ∃ i cs, c = .obj i cs)
    (h : stepR J x f q l c t = .ok (n, s)) :
    ∃ j ts ns, t = .obj j ts ∧ n = .obj (.made f q) ns ∧ stepRO J x f q l c ts = .ok (ns, s) := by
  rcases hc with rfl | ⟨i, cs, rfl⟩
  all_goals
    cases t <;> simp only [stepR, leafR] at h <;> first | (cases h; done) | skip
    obtain ⟨⟨ns, s'⟩, h1, h2⟩ := ok_map h
    injection h2 with h2 h3; subst h2; subst h3
    exact ⟨_, _, _, rfl, rfl, h1⟩

/-- One key: the component of the result is the SpringStep of the components of the three values, with the same context, or the
    component of the target if the current value has none. (sec-springstep steps 2 and 3) -/
theorem stepR_sub {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t n : Ref} {s : Bool} (h : stepR J x f q l c t = .ok (n, s)) (k : Key) (t' : Ref)
    (ht : t.sub? k = some t') :
    (∀ c', c.sub? k = some c' → ∃ n' s', n.sub? k = some n' ∧ stepR J x f (q ++ [k]) ((l.sub? k).getD c') c' t' = .ok (n', s') ∧ (s = true → s' = true)) ∧
    (c.container → c.sub? k = none → n.sub? k = some t') := by
  have ho : (c = .null ∨ ∃ i cs, c = .obj i cs) →
    (∀ c', c.sub? k = some c' → ∃ n' s', n.sub? k = some n' ∧ stepR J x f (q ++ [k]) ((l.sub? k).getD c') c' t' = .ok (n', s') ∧ (s = true → s' = true)) ∧
    (c.container → c.sub? k = none → n.sub? k = some t') := by
    intro hc
    obtain ⟨j, ts, ns, rfl, rfl, h1⟩ := stepR_obj hc h
    cases k with
    | idx i => cases ht
    | key k =>
      have := (stepRO_get ts ns s h1).2 k t' ht
      refine ⟨fun c' h2 => ?_, fun _ => this.1⟩
      obtain ⟨n', s', a, b, d⟩ := this.2 c' h2
      exact ⟨n', s', b, a, d⟩
  cases c with
  | arr i cs =>
    obtain ⟨j, ts, ns, rfl, rfl, h1⟩ := stepR_arr h
    cases k with
    | key k => cases ht
    | idx i =>
      have := (stepRA_get ts 0 ns s h1).2 i t' ht
      rw [Nat.zero_add] at this
      refine ⟨fun c' h2 => ?_, fun _ => this.1⟩
      obtain ⟨n', s', a, b, d⟩ := this.2 c' h2
      exact ⟨n', s', b, a, d⟩
  | obj i cs => exact ho (.inr ⟨_, _, rfl⟩)
  | null => exact ho (.inl rfl)
  | _ => exact ⟨fun c' h2 => (by cases k <;> cases h2), fun h => h.elim⟩

/-- The component of the result at every path that SpringStep comes to is SpringStep of the components of the three values, with the
    same context. (lib.motion.spring.compound) -/
theorem stepR_walk {J : Js} {x : Ctx} {f : Nat} (p : List Key) {q : List Key} {l c t n : Ref} {s : Bool} (h : stepR J x f q l c t = .ok (n, s))
    {l' c' t' : Ref} (hw : walk l c t p = some (l', c', t')) :
    ∃ n' s', n.at? p = some n' ∧ stepR J x f (q ++ p) l' c' t' = .ok (n', s') ∧ (s = true → s' = true) := by
  induction p generalizing q l c t n s with
  | nil =>
    simp only [walk] at hw; injection hw with hw; injection hw with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
    exact ⟨n, s, rfl, by simpa using h, id⟩
  | cons k p ih =>
    simp only [walk] at hw
    split at hw
    · rename_i c1 t1 hc1 ht1
      obtain ⟨n1, s1, a, b, d⟩ := (stepR_sub h k t1 ht1).1 c1 hc1
      obtain ⟨n', s', a', b', d'⟩ := ih b hw
      exact ⟨n', s', by simp [Ref.at?, a, a'], by simpa using b', fun hs => d' (d hs)⟩
    · cases hw

/-! ### Why a step does not settle -/

/-- What is wrong with a component when the outcome of SpringStep is `r`: it moves on, it cannot be animated, or its target has another
    kind. (sec-springstep) -/
def Cause (J : Js) (x : Ctx) (r : Except Fail Bool) (l c t : Ref) : Prop :=
  match r with
  | .ok true => False
  | .ok false => ∃ a, c.number? = some a ∧ settles J x (J.num l.erase) a (J.num t.erase) = false
  | .error .throws => c.invalid
  | .error .shape => mismatch c t

/-- Some component that SpringStep comes to is the cause of the outcome `r`. (sec-springstep) -/
def Caused (J : Js) (x : Ctx) (r : Except Fail Bool) (l c t : Ref) : Prop :=
  ∃ p l' c' t', walk l c t p = some (l', c', t') ∧ Cause J x r l' c' t'

theorem Caused.sub {J : Js} {x : Ctx} {r : Except Fail Bool} {l c t c' t' : Ref} (k : Key) (hc : c.sub? k = some c') (ht : t.sub? k = some t')
    (h : Caused J x r ((l.sub? k).getD c') c' t') : Caused J x r l c t := by
  obtain ⟨p, l1, c1, t1, a, b⟩ := h
  exact ⟨k :: p, l1, c1, t1, by simp only [walk, hc, ht]; exact a, b⟩

theorem outcome_map {α β : Type} (r : Except Fail (α × Bool)) (g : α → β) :
    (r.map (fun r => (g r.1, r.2))).map (·.2) = r.map (·.2) := by cases r <;> rfl

theorem leafR_cause {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t : Ref} (h : ∀ i cs, c = .arr i cs → ∀ i ts, t ≠ .arr i ts)
    (h' : (c = .null ∨ ∃ i cs, c = .obj i cs) → ∀ i ts, t ≠ .obj i ts)
    (hr : (leafR J x f q l c t).map (·.2) ≠ .ok true) : Caused J x ((leafR J x f q l c t).map (·.2)) l c t := by
  refine ⟨[], l, c, t, rfl, ?_⟩
  cases c with
  | num a =>
    simp only [leafR] at hr ⊢
    cases hs : settles J x (J.num l.erase) a (J.num t.erase)
    · exact ⟨a, rfl, hs⟩
    · simp [hs, Except.map] at hr
  | date i a =>
    simp only [leafR] at hr ⊢
    cases hs : settles J x (J.num l.erase) a (J.num t.erase)
    · exact ⟨a, rfl, hs⟩
    · simp [hs, Except.map] at hr
  | arr i cs => exact h i cs rfl
  | obj i cs => exact h' (.inr ⟨_, _, rfl⟩)
  | null => exact h' (.inl rfl)
  | _ => trivial

mutual
/-- A step that does not settle has a component that is the cause: a Number or Date object that has not arrived, a value that cannot be
    animated if it throws, or a target of another kind. (sec-springstep) -/
theorem stepR_cause (J : Js) (x : Ctx) (f : Nat) : ∀ (t : Ref) (q : List Key) (l c : Ref), t.wf →
    (stepR J x f q l c t).map (·.2) ≠ .ok true → Caused J x ((stepR J x f q l c t).map (·.2)) l c t
  | .arr i ts, q, l, c, hw, h => by
    cases c with
    | arr j cs =>
      simp only [stepR, outcome_map] at h ⊢
      obtain ⟨n, t', a, h1, h2, h3⟩ := stepRA_cause J x f ts q l (.arr j cs) 0 hw h
      rw [Nat.zero_add] at h2 h3
      exact Caused.sub (.idx n) h2 h1 h3
    | _ => simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .obj i ts, q, l, c, hw, h => by
    have key : ∀ c, (stepRO J x f q l c ts).map (·.2) ≠ .ok true → Caused J x ((stepRO J x f q l c ts).map (·.2)) l c (.obj i ts) := by
      intro c h
      obtain ⟨k, t', a, h1, h2, h3⟩ := stepRO_cause J x f ts q l c hw.1 hw.2 h
      exact Caused.sub (.key k) h2 h1 h3
    cases c with
    | obj j cs => simp only [stepR, outcome_map] at h ⊢; exact key _ h
    | null => simp only [stepR, outcome_map] at h ⊢; exact key _ h
    | _ => simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .undef, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .null, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .bool _, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .num _, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .str _, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .other _ _, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h
  | .date _ _, q, l, c, _, h => by simp only [stepR] at h ⊢; exact leafR_cause (by simp) (by simp) h

theorem stepRA_cause (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List Ref) (q : List Key) (l c : Ref) (i : Nat), wfL ts →
    (stepRA J x f q l c i ts).map (·.2) ≠ .ok true → ∃ (j : Nat) (t a : Ref), ts[j]? = some t ∧ c.idx? (i + j) = some a ∧
      Caused J x ((stepRA J x f q l c i ts).map (·.2)) ((l.idx? (i + j)).getD a) a t
  | [], q, l, c, i, _, h => absurd rfl h
  | t :: ts, q, l, c, i, hw, h => by
    have ih := stepRA_cause J x f ts q l c (i + 1) hw.2
    have tail : (stepRA J x f q l c (i + 1) ts).map (·.2) ≠ .ok true → ∃ (j : Nat) (t' a : Ref), (t :: ts)[j]? = some t' ∧ c.idx? (i + j) = some a ∧
        Caused J x ((stepRA J x f q l c (i + 1) ts).map (·.2)) ((l.idx? (i + j)).getD a) a t' := by
      intro hn
      obtain ⟨j, t', a, h1, h2, h3⟩ := ih hn
      rw [show i + 1 + j = i + (j + 1) by omega] at h2 h3
      exact ⟨j + 1, t', a, by simpa using h1, h2, h3⟩
    simp only [stepRA] at h ⊢
    cases hc : c.idx? i with
    | none => simp only [hc, outcome_map] at h ⊢; exact tail h
    | some a =>
      have hd := stepR_cause J x f t (q ++ [.idx i]) ((l.idx? i).getD a) a hw.1
      simp only [hc] at h ⊢
      cases hv : stepR J x f (q ++ [.idx i]) ((l.idx? i).getD a) a t with
      | error e => rw [hv] at hd; exact ⟨0, t, a, rfl, hc, hd (by simp [Except.map])⟩
      | ok v =>
        obtain ⟨n, s⟩ := v
        rw [hv] at hd
        simp only [hv] at h ⊢
        cases hr : stepRA J x f q l c (i + 1) ts with
        | error e => rw [hr] at tail; exact tail (by simp [Except.map])
        | ok r =>
          rw [hr] at h tail
          obtain ⟨ns, s'⟩ := r
          cases s
          · exact ⟨0, t, a, rfl, hc, hd (by simp [Except.map])⟩
          · simp only [Except.map, Bool.true_and] at h ⊢ tail
            exact tail h

theorem stepRO_cause (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List (String × Ref)) (q : List Key) (l c : Ref), (ts.map (·.1)).Nodup → wfO ts →
    (stepRO J x f q l c ts).map (·.2) ≠ .ok true → ∃ (k : String) (t a : Ref), lookup ts k = some t ∧ c.key? k = some a ∧
      Caused J x ((stepRO J x f q l c ts).map (·.2)) ((l.key? k).getD a) a t
  | [], q, l, c, _, _, h => absurd rfl h
  | (k0, t) :: ts, q, l, c, hn, hw, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := stepRO_cause J x f ts q l c hn.2 hw.2
    have tail : (stepRO J x f q l c ts).map (·.2) ≠ .ok true → ∃ (k : String) (t' a : Ref), lookup ((k0, t) :: ts) k = some t' ∧ c.key? k = some a ∧
        Caused J x ((stepRO J x f q l c ts).map (·.2)) ((l.key? k).getD a) a t' := by
      intro h
      obtain ⟨k, t', a, h1, h2, h3⟩ := ih h
      refine ⟨k, t', a, ?_, h2, h3⟩
      rw [lookup_cons, ite_eq_right]
      · exact h1
      · rintro rfl; exact absurd (lookup_mem h1) hn.1
    have head : lookup ((k0, t) :: ts) k0 = some t := by simp [lookup_cons]
    simp only [stepRO] at h ⊢
    cases hc : c.key? k0 with
    | none => simp only [hc, outcome_map] at h ⊢; exact tail h
    | some a =>
      have hd := stepR_cause J x f t (q ++ [.key k0]) ((l.key? k0).getD a) a hw.1
      simp only [hc] at h ⊢
      cases hv : stepR J x f (q ++ [.key k0]) ((l.key? k0).getD a) a t with
      | error e => rw [hv] at hd; exact ⟨k0, t, a, head, hc, hd (by simp [Except.map])⟩
      | ok v =>
        obtain ⟨n, s⟩ := v
        rw [hv] at hd
        simp only [hv] at h ⊢
        cases hr : stepRO J x f q l c ts with
        | error e => rw [hr] at tail; exact tail (by simp [Except.map])
        | ok r =>
          rw [hr] at h tail
          obtain ⟨ns, s'⟩ := r
          cases s
          · exact ⟨k0, t, a, head, hc, hd (by simp [Except.map])⟩
          · simp only [Except.map, Bool.true_and] at h ⊢ tail
            exact tail h
end

/-- SpringStep throws an Error for a value that cannot be animated, whatever the target. (sec-springstep step 4) -/
theorem stepR_invalid {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t : Ref} (h : c.invalid) : stepR J x f q l c t = .error .throws := by
  cases c <;> first | exact h.elim | (cases t <;> simp only [stepR, leafR])

theorem stepR_mismatch {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t : Ref} (h : mismatch c t) : stepR J x f q l c t = .error .shape := by
  cases c <;> first | exact h.elim | (cases t <;> first | exact absurd rfl (h _ _) | simp only [stepR, leafR])

/-- When SpringStep settles: every component that it comes to can be animated, has a target of its kind, and, if it is a Number or a Date
    object, has arrived. (lib.motion.spring.compound) -/
theorem stepR_settles_iff {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t : Ref} (hw : t.wf) :
    (∃ n, stepR J x f q l c t = .ok (n, true)) ↔ ∀ p l' c' t', walk l c t p = some (l', c', t') →
      ¬ c'.invalid ∧ ¬ mismatch c' t' ∧ ∀ a, c'.number? = some a → settles J x (J.num l'.erase) a (J.num t'.erase) = true := by
  constructor
  · rintro ⟨n, h⟩ p l' c' t' hp
    obtain ⟨n', s', _, h1, h2⟩ := stepR_walk p h hp
    rw [h2 rfl] at h1
    refine ⟨fun hi => ?_, fun hm => ?_, fun a ha => ?_⟩
    · rw [stepR_invalid hi] at h1; cases h1
    · rw [stepR_mismatch hm] at h1; cases h1
    have key : leafR J x f (q ++ p) l' c' t' = .ok (n', true) := by
      cases c' <;> first | (cases ha; done) | (cases t' <;> exact h1)
    cases c' <;> first | (cases ha; done) | skip
    all_goals
      injection ha with ha; subst ha
      simp only [leafR] at key
      split at key
      · assumption
      · injection key with key; injection key with _ key; cases key
  · intro h
    have := stepR_cause J x f t q l c hw
    cases hr : stepR J x f q l c t with
    | error e =>
      rw [hr] at this
      obtain ⟨p, l', c', t', h1, h2⟩ := this (by simp [Except.map])
      have hg := h p l' c' t' h1
      cases e
      · exact absurd h2 hg.1
      · exact absurd h2 hg.2.1
    | ok r =>
      obtain ⟨n, s⟩ := r
      cases s
      · rw [hr] at this
        obtain ⟨p, l', c', t', h1, a, h2, h3⟩ := this (by simp [Except.map])
        rw [(h p l' c' t' h1).2.2 a h2] at h3; cases h3
      · exact ⟨n, rfl⟩

/-! ### The value and the identities of the result -/

mutual
/-- The result of a step that settles is the target, up to identities. (lib.motion.spring.settle) -/
theorem stepR_settled (J : Js) (x : Ctx) (f : Nat) : ∀ (t : Ref) (q : List Key) (l c n : Ref),
    stepR J x f q l c t = .ok (n, true) → n.erase = t.erase
  | .arr i ts, q, l, c, n, h => by
    cases c with
    | arr j cs =>
      simp only [stepR] at h
      obtain ⟨⟨ns, s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2; subst h3
      simp only [Ref.erase, stepRA_settled J x f ts q l _ 0 ns h1]
    | _ => simp only [stepR] at h; exact leafR_settled h
  | .obj i ts, q, l, c, n, h => by
    cases c with
    | obj j cs =>
      simp only [stepR] at h
      obtain ⟨⟨ns, s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2; subst h3
      simp only [Ref.erase, stepRO_settled J x f ts q l _ ns h1]
    | null =>
      simp only [stepR] at h
      obtain ⟨⟨ns, s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2; subst h3
      simp only [Ref.erase, stepRO_settled J x f ts q l _ ns h1]
    | _ => simp only [stepR] at h; exact leafR_settled h
  | .undef, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
  | .null, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
  | .bool _, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
  | .num _, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
  | .str _, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
  | .other _ _, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
  | .date _ _, q, l, c, n, h => by simp only [stepR] at h; exact leafR_settled h
where
  leafR_settled {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t n : Ref} (h : leafR J x f q l c t = .ok (n, true)) : n.erase = t.erase := by
    cases c <;> simp only [leafR] at h <;> first | (cases h; done) | skip
    all_goals
      split at h
      · injection h with h; injection h with h _; rw [h]
      · injection h with h; injection h with _ h; cases h

theorem stepRA_settled (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List Ref) (q : List Key) (l c : Ref) (i : Nat) (ns : List Ref),
    stepRA J x f q l c i ts = .ok (ns, true) → eraseL ns = eraseL ts
  | [], q, l, c, i, ns, h => by simp only [stepRA] at h; injection h with h; injection h with h _; rw [← h]
  | t :: ts, q, l, c, i, ns, h => by
    simp only [stepRA] at h
    split at h
    · obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2; subst h3
      simp only [eraseL, stepRA_settled J x f ts q l c (i + 1) ns' h1]
    · split at h
      · cases h
      · rename_i v hv
        obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
        obtain ⟨v, s'⟩ := v
        injection h2 with h2 h3; subst h2
        simp only [Bool.and_eq_true] at h3
        obtain ⟨rfl, rfl⟩ := h3
        simp only [eraseL, stepRA_settled J x f ts q l c (i + 1) ns' h1, stepR_settled J x f t _ _ _ _ hv]

theorem stepRO_settled (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List (String × Ref)) (q : List Key) (l c : Ref) (ns : List (String × Ref)),
    stepRO J x f q l c ts = .ok (ns, true) → eraseO ns = eraseO ts
  | [], q, l, c, ns, h => by simp only [stepRO] at h; injection h with h; injection h with h _; rw [← h]
  | (k, t) :: ts, q, l, c, ns, h => by
    simp only [stepRO] at h
    split at h
    · obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2; subst h3
      simp only [eraseO, stepRO_settled J x f ts q l c ns' h1]
    · split at h
      · cases h
      · rename_i v hv
        obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
        obtain ⟨v, s'⟩ := v
        injection h2 with h2 h3; subst h2
        simp only [Bool.and_eq_true] at h3
        obtain ⟨rfl, rfl⟩ := h3
        simp only [eraseO, stepRO_settled J x f ts q l c ns' h1, stepR_settled J x f t _ _ _ _ hv]
end

mutual
/-- Every object of a result is one of the target or one that this frame has created. (sec-springstep) -/
theorem stepR_ids (J : Js) (x : Ctx) (f : Nat) : ∀ (t : Ref) (q : List Key) (l c n : Ref) (s : Bool),
    stepR J x f q l c t = .ok (n, s) → ∀ i ∈ n.ids, i ∈ t.ids ∨ ∃ p, i = .made f p
  | .arr i ts, q, l, c, n, s, h => by
    cases c with
    | arr j cs =>
      simp only [stepR] at h
      obtain ⟨⟨ns, s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2
      intro a ha
      simp only [Ref.ids, List.mem_cons] at ha ⊢
      rcases ha with rfl | ha
      · exact .inr ⟨_, rfl⟩
      · exact (stepRA_ids J x f ts q l _ 0 ns _ h1 a ha).imp .inr id
    | _ => simp only [stepR] at h; exact leafR_ids h
  | .obj i ts, q, l, c, n, s, h => by
    have key : ∀ c, (stepRO J x f q l c ts).map (fun r => (Ref.obj (.made f q) r.1, r.2)) = .ok (n, s) →
        ∀ a ∈ n.ids, a ∈ (Ref.obj i ts).ids ∨ ∃ p, a = .made f p := by
      intro c h
      obtain ⟨⟨ns, s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2
      intro a ha
      simp only [Ref.ids, List.mem_cons] at ha ⊢
      rcases ha with rfl | ha
      · exact .inr ⟨_, rfl⟩
      · exact (stepRO_ids J x f ts q l _ ns _ h1 a ha).imp .inr id
    cases c with
    | obj j cs => simp only [stepR] at h; exact key _ h
    | null => simp only [stepR] at h; exact key _ h
    | _ => simp only [stepR] at h; exact leafR_ids h
  | .undef, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
  | .null, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
  | .bool _, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
  | .num _, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
  | .str _, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
  | .other _ _, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
  | .date _ _, q, l, c, n, s, h => by simp only [stepR] at h; exact leafR_ids h
where
  leafR_ids {J : Js} {x : Ctx} {f : Nat} {q : List Key} {l c t n : Ref} {s : Bool} (h : leafR J x f q l c t = .ok (n, s)) :
      ∀ i ∈ n.ids, i ∈ t.ids ∨ ∃ p, i = .made f p := by
    cases c <;> simp only [leafR] at h <;> first | (cases h; done) | skip
    all_goals
      split at h
      · injection h with h; injection h with h _; subst h; exact fun i hi => .inl hi
      · injection h with h; injection h with h _; subst h; intro i hi; simp [Ref.ids] at hi <;> exact .inr ⟨_, hi⟩

theorem stepRA_ids (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List Ref) (q : List Key) (l c : Ref) (i : Nat) (ns : List Ref) (s : Bool),
    stepRA J x f q l c i ts = .ok (ns, s) → ∀ a ∈ idsL ns, a ∈ idsL ts ∨ ∃ p, a = .made f p
  | [], q, l, c, i, ns, s, h => by
    simp only [stepRA] at h; injection h with h; injection h with h _; subst h; exact fun a ha => by cases ha
  | t :: ts, q, l, c, i, ns, s, h => by
    simp only [stepRA] at h
    intro a ha
    simp only [idsL, List.mem_append]
    split at h
    · obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2
      simp only [idsL, List.mem_append] at ha
      exact ha.elim (fun h => .inl (.inl h)) fun h => (stepRA_ids J x f ts q l c (i + 1) ns' _ h1 a h).imp .inr id
    · split at h
      · cases h
      · rename_i v hv
        obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
        injection h2 with h2 h3; subst h2
        simp only [idsL, List.mem_append] at ha
        exact ha.elim (fun h => (stepR_ids J x f t _ _ _ _ _ hv a h).imp .inl id)
          fun h => (stepRA_ids J x f ts q l c (i + 1) ns' _ h1 a h).imp .inr id

theorem stepRO_ids (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List (String × Ref)) (q : List Key) (l c : Ref) (ns : List (String × Ref)) (s : Bool),
    stepRO J x f q l c ts = .ok (ns, s) → ∀ a ∈ idsO ns, a ∈ idsO ts ∨ ∃ p, a = .made f p
  | [], q, l, c, ns, s, h => by
    simp only [stepRO] at h; injection h with h; injection h with h _; subst h; exact fun a ha => by cases ha
  | (k, t) :: ts, q, l, c, ns, s, h => by
    simp only [stepRO] at h
    intro a ha
    simp only [idsO, List.mem_append]
    split at h
    · obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
      injection h2 with h2 h3; subst h2
      simp only [idsO, List.mem_append] at ha
      exact ha.elim (fun h => .inl (.inl h)) fun h => (stepRO_ids J x f ts q l c ns' _ h1 a h).imp .inr id
    · split at h
      · cases h
      · rename_i v hv
        obtain ⟨⟨ns', s⟩, h1, h2⟩ := ok_map h
        injection h2 with h2 h3; subst h2
        simp only [idsO, List.mem_append] at ha
        exact ha.elim (fun h => (stepR_ids J x f t _ _ _ _ _ hv a h).imp .inl id)
          fun h => (stepRO_ids J x f ts q l c ns' _ h1 a h).imp .inr id
end

end Pkg21StdlibMotion08
end SvelteStdlib
