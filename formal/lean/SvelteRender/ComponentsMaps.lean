/-
  Annex D.6 (SvelteRender), components: the laws of context maps (sec-getcontextmap,
  sec-setcontext, sec-getcontext, sec-hascontext, sec-getallcontexts). A sequence of
  `setContext` calls applied to a map gives, for each key, the value of the last call for that
  key, or the value of the map (`cget_applySets`); a key is present exactly when some call set it
  or the map had it (`has_applySets`); the keys are those of the map followed by the new keys in the
  order of their first call (`ckeys_applySets`).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.ComponentsTree

namespace SvelteRender.Comp

variable {K V : Type} [DecidableEq K]

/-- The value of the last `setContext` call for `k` in a list of calls (sec-setcontext). -/
def lastSet (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: xs => match lastSet k xs with
    | some w => some w
    | none => if k' = k then some v else none

/-- The keys of `ks` added in order to `acc`, each one only if it is not already there
    (`Map.prototype.set` keeps the position of a key, context.all). -/
def addKeys : List K → List K → List K
  | acc, [] => acc
  | acc, k :: ks => addKeys (if k ∈ acc then acc else acc ++ [k]) ks

theorem cget_cset (k k' : K) (v : V) (m : CMap K V) :
    cget k (cset k' v m) = if k' = k then some v else cget k m := by
  induction m with
  | nil => simp [cset, cget]
  | cons kv m ih =>
    obtain ⟨k₁, v₁⟩ := kv
    by_cases h1 : k₁ = k'
    · subst h1
      by_cases h2 : k₁ = k
      · subst h2; simp [cset, cget]
      · simp [cset, cget, h2]
    · simp only [cset, h1, ite_false, cget]
      by_cases h2 : k₁ = k
      · subst h2
        have : k' ≠ k₁ := fun h => h1 h.symm
        simp [this]
      · simp [h2, ih]

theorem ckeys_cset (k : K) (v : V) (m : CMap K V) :
    ckeys (cset k v m) = if k ∈ ckeys m then ckeys m else ckeys m ++ [k] := by
  induction m with
  | nil => simp [cset, ckeys]
  | cons kv m ih =>
    obtain ⟨k₁, v₁⟩ := kv
    by_cases h1 : k₁ = k
    · subst h1; simp [cset, ckeys]
    · simp only [ckeys] at ih
      simp only [cset, h1, ite_false, ckeys, List.map_cons, List.mem_cons, ih]
      by_cases h2 : k ∈ List.map Prod.fst m
      · simp [h2]
      · have : ¬ (k = k₁) := fun h => h1 h.symm
        simp [h2, this]

theorem applySets_append (xs ys : List (K × V)) (m : CMap K V) :
    applySets (xs ++ ys) m = applySets ys (applySets xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons kv xs ih => obtain ⟨k, v⟩ := kv; exact ih _

/-- getContext after a sequence of `setContext` calls (context.get, context.get.nearest,
    context.set.own-component): the value of the last call for the key, or else the value that
    the map had. -/
theorem cget_applySets (k : K) (xs : List (K × V)) (m : CMap K V) :
    cget k (applySets xs m) = match lastSet k xs with
      | some v => some v
      | none => cget k m := by
  induction xs generalizing m with
  | nil => rfl
  | cons kv xs ih =>
    obtain ⟨k', v⟩ := kv
    simp only [applySets, lastSet, ih, cget_cset]
    cases lastSet k xs with
    | some w => rfl
    | none => by_cases h : k' = k <;> simp [h]

/-- The nearest setting wins (context.get.nearest): when the later calls `ys` set the key, the
    earlier calls `xs` and the map do not matter. -/
theorem cget_nearest (k : K) (xs ys : List (K × V)) (m : CMap K V) (v : V)
    (h : lastSet k ys = some v) : cget k (applySets (xs ++ ys) m) = some v := by
  rw [cget_applySets]
  have : lastSet k (xs ++ ys) = some v := by
    induction xs with
    | nil => simpa using h
    | cons kv xs ih =>
      obtain ⟨k', w⟩ := kv
      simp [lastSet, ih]
  rw [this]

/-- Calls that do not set the key do not change getContext (context.set.no-effect-on-ancestors:
    only calls for the same key matter). -/
theorem lastSet_none_iff (k : K) (xs : List (K × V)) : lastSet k xs = none ↔ ∀ v, (k, v) ∉ xs := by
  induction xs with
  | nil => simp [lastSet]
  | cons kv xs ih =>
    obtain ⟨k', w⟩ := kv
    simp only [lastSet, List.mem_cons, Prod.mk.injEq, not_or]
    cases h : lastSet k xs with
    | some u =>
      simp only [reduceCtorEq, false_iff, Classical.not_forall, not_and, Classical.not_not]
      have := (not_congr ih).mp (by simp [h])
      simp only [Classical.not_forall, Classical.not_not] at this
      obtain ⟨v, hv⟩ := this
      exact ⟨v, fun _ => hv⟩
    | none =>
      have hx := ih.mp h
      by_cases hk : k' = k
      · subst hk
        simp only [ite_true, reduceCtorEq, false_iff, Classical.not_forall, not_and,
          Classical.not_not]
        exact ⟨w, fun h => absurd h (by simp)⟩
      · simp [hk, hx, Ne.symm hk]

/-- getContext of a key that no call set is the value of the map (context.get.missing when the map
    has none). -/
theorem cget_applySets_unset (k : K) (xs : List (K × V)) (m : CMap K V)
    (h : ∀ v, (k, v) ∉ xs) : cget k (applySets xs m) = cget k m := by
  rw [cget_applySets, (lastSet_none_iff k xs).mpr h]

/-- hasContext after a sequence of calls (context.has): true exactly when some call set the key,
    whatever the value, or the map had it. -/
theorem has_applySets (k : K) (xs : List (K × V)) (m : CMap K V) :
    (cget k (applySets xs m)).isSome = true ↔ (∃ v, (k, v) ∈ xs) ∨ (cget k m).isSome = true := by
  rw [cget_applySets]
  cases h : lastSet k xs with
  | some w =>
    simp only [Option.isSome_some, true_iff]
    left
    have := (not_congr (lastSet_none_iff k xs)).mp (by simp [h])
    simpa using this
  | none =>
    have := (lastSet_none_iff k xs).mp h
    simp [this]

/-- getAllContexts after a sequence of calls (context.all): the keys of the map, then the keys
    first set by the calls, in the order of their first call. -/
theorem ckeys_applySets (xs : List (K × V)) (m : CMap K V) :
    ckeys (applySets xs m) = addKeys (ckeys m) (xs.map Prod.fst) := by
  induction xs generalizing m with
  | nil => rfl
  | cons kv xs ih =>
    obtain ⟨k, v⟩ := kv
    simp only [applySets, ih, ckeys_cset, List.map_cons, addKeys]

/-- `addKeys` keeps the keys it starts with as a prefix (context.all: the inherited entries come
    first). -/
theorem addKeys_prefix (acc ks : List K) : ∃ rest, addKeys acc ks = acc ++ rest := by
  induction ks generalizing acc with
  | nil => exact ⟨[], by simp [addKeys]⟩
  | cons k ks ih =>
    simp only [addKeys]
    split
    · exact ih acc
    · obtain ⟨r, hr⟩ := ih (acc ++ [k])
      exact ⟨k :: r, by simp [hr]⟩

end SvelteRender.Comp
