/-
  Annex D.7 (SvelteSSR), package 06-props-10: the values of `$props.id()` on the client (props.id.string,
  props.id.hydration, sec-props-id-client), on the hydration model of `Pkg18SsrHydration05.lean`.
-/
import SvelteSSR.Pkg18SsrHydration05Reqs

namespace SvelteSSR.Pkg06Props10.Client

open SvelteSSR.Pkg18SsrHydration05

mutual
/-- The node of a template at a path (the paths of `IT.at_`). -/
def tmAt : Tm → List Nat → Option Tm
  | t, [] => some t
  | .el _ _ _ kids, p => tmAtL kids p
  | .ifb _ a b, c :: p => if c = branchIx true then tmAtL a p else if c = branchIx false then tmAtL b p else none
  | .comp _ _ _ body, p => tmAtL body p
  | _, _ => none
/-- The node at a path that starts with a position in a list. -/
def tmAtL : List Tm → List Nat → Option Tm
  | [], _ => none
  | _ :: _, [] => none
  | t :: _, 0 :: p => tmAt t p
  | _ :: ts, (n + 1) :: p => tmAtL ts (n :: p)
end

/-- What `$props.id()` returns in the instance `it` (`none`: `it` is not an instance of a component). It is the
    value of every `$props.id()` expression of its template (`Ex.res`). -/
def idValue : IT → Option Val
  | .comp _ u _ _ => some (match u with | some u => .str u | none => .undef)
  | _ => none

/-- The instance `it` is an instance of the node `t`: a component that calls `$props.id()` has a value, which is
    a String, and the expressions of a text have the value `u` of the component that contains it. -/
def Has : Tm → IT → Prop
  | .comp n id _ _, .comp n' u _ _ => n' = n ∧ u.isSome = id
  | .comp _ _ _ _, _ => False
  | _, .comp _ _ _ _ => False
  | _, _ => True

theorem bindR_ok {α β : Type} {x : Res α} {f : α → S → Res β} {s' : S} {b : β} (h : bindR x f = (s', some b)) :
    ∃ a s1, x = (s1, some a) ∧ f a s1 = (s', some b) := by
  unfold bindR at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

mutual
/-- `Has` at every path of an instance and its template. -/
theorem inst_has (ρ : Env) (dev : Bool) : ∀ (t : Tm) (u : Option Str) (c : Cur) (s s' : S) (it : IT) (c' : Cur),
    inst ρ dev u t c s = (s', some (it, c')) → ∀ p y, it.at_ p = some y → ∃ t', tmAt t p = some t' ∧ Has t' y
  | .text ps, u, c, s, s', it, c', h, p, y, hy => by
    have : ∃ i d q, it = .text i d q := by
      simp only [inst] at h
      split at h <;> (simp only [Prod.mk.injEq, Option.some.injEq] at h; exact ⟨_, _, _, h.2.1.symm⟩)
    obtain ⟨i, d, q, rfl⟩ := this
    cases p with
    | nil => simp only [IT.at_, Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, trivial⟩
    | cons => simp [IT.at_] at hy
  | .html e, u, c, s, s', it, c', h, p, y, hy => by
    have : ∃ i d, it = .html i d := by
      simp only [inst] at h
      split at h
      · simp only [Prod.mk.injEq, Option.some.injEq] at h; exact ⟨_, _, h.2.1.symm⟩
      · split at h
        · simp at h
        · simp only [Prod.mk.injEq, Option.some.injEq] at h; exact ⟨_, _, h.2.1.symm⟩
    obtain ⟨i, d, rfl⟩ := this
    cases p with
    | nil => simp only [IT.at_, Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, trivial⟩
    | cons => simp [IT.at_] at hy
  | .el tag as use kids, u, c, s, s', it, c', h, p, y, hy => by
    have : ∃ i t st as' k s0 c0 s1 c1, it = .el i t st as' use k ∧ instL ρ dev u kids c0 s0 = (s1, some (k, c1)) := by
      simp only [inst] at h
      split at h
      · obtain ⟨a, s1, h1, h⟩ := bindR_ok h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact ⟨_, _, _, _, a.1, _, _, s1, a.2, h.2.1.symm, h1⟩
      · obtain ⟨a, s1, h1, h⟩ := bindR_ok h
        split at h
        · simp only [Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨_, _, _, _, a.1, _, _, s1, a.2, h.2.1.symm, h1⟩
        · simp at h
      · simp at h
    obtain ⟨i, t, st, as', k, s0, c0, s1, c1, rfl, h1⟩ := this
    cases p with
    | nil => simp only [IT.at_, Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, trivial⟩
    | cons n p =>
      simp only [IT.at_] at hy
      simpa only [tmAt] using instL_has ρ dev kids u c0 s0 s1 k c1 h1 (n :: p) y hy
  | .ifb n a b, u, c, s, s', it, c', h, p, y, hy => by
    have : ∃ k s0 c0 s1 c1, it = .ifb (ρ.val n).truthy k ∧ (if (ρ.val n).truthy then instL ρ dev u a c0 s0 else instL ρ dev u b c0 s0) = (s1, some (k, c1)) := by
      simp only [inst] at h
      split at h
      · obtain ⟨r, s1, h1, h⟩ := bindR_ok h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact ⟨r.1, _, _, s1, r.2, h.2.1.symm, h1⟩
      · split at h
        · obtain ⟨r, s1, h1, h⟩ := bindR_ok h
          simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h
          obtain ⟨_, c2, _, h⟩ := h
          exact ⟨r.1, _, _, s1, r.2, h.1.symm, h1⟩
        · split at h
          · simp at h
          · obtain ⟨r, s1, h1, h⟩ := bindR_ok h
            simp only [Prod.mk.injEq, Option.some.injEq] at h
            exact ⟨r.1, _, _, s1, r.2, h.2.1.symm, h1⟩
      · simp at h
    obtain ⟨k, s0, c0, s1, c1, rfl, h1⟩ := this
    cases p with
    | nil => simp only [IT.at_, Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, trivial⟩
    | cons m p =>
      simp only [IT.at_] at hy
      split at hy
      · rename_i hm
        subst hm
        cases hc : (ρ.val n).truthy <;> rw [hc] at h1
        · obtain ⟨t', e, k⟩ := instL_has ρ dev b u c0 s0 s1 k c1 (by simpa using h1) p y hy
          exact ⟨t', by simpa [tmAt, branchIx] using e, k⟩
        · obtain ⟨t', e, k⟩ := instL_has ρ dev a u c0 s0 s1 k c1 (by simpa using h1) p y hy
          exact ⟨t', by simpa [tmAt, branchIx] using e, k⟩
      · cases hy
  | .comp name id effs body, u, c, s, s', it, c', h, p, y, hy => by
    have : ∃ u' k s0 c0 s1 c1, it = .comp name u' effs k ∧ u'.isSome = id ∧ instL ρ dev u' body c0 s0 = (s1, some (k, c1)) := by
      simp only [inst] at h
      split at h
      · simp at h
      · obtain ⟨a, s1, h1, h⟩ := bindR_ok h
        simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h
        obtain ⟨_, c2, _, h⟩ := h
        exact ⟨_, a.1, _, _, s1, a.2, h.1.symm, by cases id <;> rfl, h1⟩
    obtain ⟨u', k, s0, c0, s1, c1, rfl, hu, h1⟩ := this
    cases p with
    | nil => simp only [IT.at_, Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, rfl, hu⟩
    | cons n p =>
      simp only [IT.at_] at hy
      simpa only [tmAt] using instL_has ρ dev body u' c0 s0 s1 k c1 h1 (n :: p) y hy
theorem instL_has (ρ : Env) (dev : Bool) : ∀ (ts : List Tm) (u : Option Str) (c : Cur) (s s' : S) (its : List IT) (c' : Cur),
    instL ρ dev u ts c s = (s', some (its, c')) → ∀ p y, atL its p = some y → ∃ t', tmAtL ts p = some t' ∧ Has t' y
  | [], u, c, s, s', its, c', h, p, y, hy => by
    simp only [instL, Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.2.1] at hy; simp [atL] at hy
  | t :: ts, u, c, s, s', its, c', h, p, y, hy => by
    simp only [instL] at h
    obtain ⟨a, s1, h1, h⟩ := bindR_ok h
    obtain ⟨b, s2, h2, h⟩ := bindR_ok h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.2.1] at hy
    match p, hy with
    | [], hy => simp [atL] at hy
    | 0 :: p, hy =>
      simp only [atL] at hy
      simpa only [tmAtL] using inst_has ρ dev t u c s s1 a.1 a.2 h1 p y hy
    | (n + 1) :: p, hy =>
      simp only [atL] at hy
      simpa only [tmAtL] using instL_has ρ dev ts u a.2 s1 s2 b.1 b.2 h2 (n :: p) y hy
end

/-- **props.id.string, on the client**: after `mount` and after `hydrate`, for every template, values and
    target, an instance of a component that calls `$props.id()` (the node of the template at the same path,
    `tmAt`) has a String as the value of the call. -/
theorem client_id_string {ρ : Env} {dev : Bool} {r : Root} {D : List DN} {s : S} {x : App}
    (h : mount ρ dev r s = some x ∨ Pkg18SsrHydration05.hydrate ρ dev r D s = some x) {p : List Nat} {n : Str} {effs : List (Bool × Str)} {body : List Tm} {y : IT}
    (ht : tmAt r.tm p = some (.comp n true effs body)) (hy : x.root.at_ p = some y) : ∃ u, idValue y = some (.str u) := by
  have key : ∃ c s1 c1, inst ρ dev none r.tm c s = (s1, some (x.root, c1)) := by
    rcases h with h | h
    · unfold mount at h
      split at h
      · rename_i s1 a e; cases h; exact ⟨_, _, a.2, e⟩
      · cases h
    · unfold Pkg18SsrHydration05.hydrate at h
      split at h
      · cases h
      · split at h
        · rename_i e; cases h; exact ⟨_, _, _, e⟩
        · cases h
  obtain ⟨c, s1, c1, h⟩ := key
  obtain ⟨t', e, k⟩ := inst_has ρ dev r.tm none c s s1 x.root c1 h p y hy
  rw [ht] at e; cases e
  cases y <;> simp only [Has] at k
  rename_i u _ _
  cases u with
  | none => simp at k
  | some u => exact ⟨u, rfl⟩

/-- **props.id.hydration**: hydration of a server output, with any values `σ` on the server and `ρ` on the client,
    any `idPrefix`, in a target where texts may be split. For every instance of the server output and the
    instance of the client at the same place, the value of `$props.id()` is the same; and every instance of
    the server output has such an instance, unless it is in a block for which the two sides chose different
    branches. -/
theorem hydrated_id {σ ρ : Env} {sdev cdev : Bool} {pre : Str} {r : Root} {s0 s : S} {D : List DN} (hw : wfL r.body = true)
    (hD : Holds sdev (render σ pre r s0).2 D) :
    ∃ x, Pkg18SsrHydration05.hydrate ρ cdev r D s = some x ∧ ∀ p a, (render σ pre r s0).2.at_ p = some a → idValue a ≠ none →
      (∀ b, x.root.at_ p = some b → idValue b = idValue a) ∧
      ((∃ b, x.root.at_ p = some b) ∨ ∃ q c q' b ks b' ks', p = q ++ c :: q' ∧ b ≠ b' ∧
        (render σ pre r s0).2.at_ q = some (.ifb b ks) ∧ x.root.at_ q = some (.ifb b' ks')) := by
  obtain ⟨x, h, k⟩ := props_id σ ρ sdev cdev pre r s0 s D hw hD
  refine ⟨x, h, fun p a ha hn => ?_⟩
  cases a <;> simp only [idValue, ne_eq, not_true_eq_false] at hn
  rename_i n u effs ks
  obtain ⟨k1, k2⟩ := k p n u effs ks ha
  refine ⟨fun b hb => ?_, k2⟩
  obtain ⟨ks', rfl⟩ := k1 b hb
  rfl

end SvelteSSR.Pkg06Props10.Client
