/-
  Annex D (SvelteStdlib): association lists, the [[MapData]] of a `Map` and the mappings of the
  classes of `svelte/reactivity` ([[KeySources]], [[ValueSources]]), with keys compared by an
  equality that stands for SameValueZero (sec-sveltemap, sec-svelteset).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib

variable {K β : Type} [DecidableEq K]

/-- The value of the entry with key `k`, or `none` (the steps "the value of the entry of
    map.[[MapData]] whose key is SameValueZero to key" of sec-sveltemap-get). -/
def alookup : List (K × β) → K → Option β
  | [], _ => none
  | (k', b) :: l, k => if k' = k then some b else alookup l k

/-- The keys of an association list, in order. -/
def akeys (l : List (K × β)) : List K := l.map Prod.fst

/-- `Map.prototype.set` on [[MapData]] (ECMA-262 Map.prototype.set): the value of an existing
    entry is replaced in place; otherwise a new entry is appended. -/
def aset : List (K × β) → K → β → List (K × β)
  | [], k, v => [(k, v)]
  | (k', b) :: l, k, v => if k' = k then (k', v) :: l else (k', b) :: aset l k v

/-- `Map.prototype.delete` on [[MapData]]: the entries with key `k` are removed. -/
def aerase : List (K × β) → K → List (K × β)
  | [], _ => []
  | (k', b) :: l, k => if k' = k then aerase l k else (k', b) :: aerase l k

@[simp] theorem alookup_nil (k : K) : alookup ([] : List (K × β)) k = none := rfl

theorem alookup_cons (k k' : K) (b : β) (l : List (K × β)) :
    alookup ((k', b) :: l) k = if k' = k then some b else alookup l k := rfl

@[simp] theorem akeys_nil : akeys ([] : List (K × β)) = [] := rfl
@[simp] theorem akeys_cons (k : K) (b : β) (l : List (K × β)) : akeys ((k, b) :: l) = k :: akeys l := rfl
theorem akeys_append (l l' : List (K × β)) : akeys (l ++ l') = akeys l ++ akeys l' := by
  simp [akeys]

theorem alookup_eq_none {l : List (K × β)} {k : K} : alookup l k = none ↔ k ∉ akeys l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k', b⟩ := p
    by_cases h : k' = k
    · subst h; simp [alookup_cons]
    · have h2 : ¬ k = k' := fun e => h e.symm
      simp [alookup_cons, h, h2, ih]

theorem alookup_isSome {l : List (K × β)} {k : K} : (∃ b, alookup l k = some b) ↔ k ∈ akeys l := by
  constructor
  · intro ⟨b, hb⟩
    exact Classical.byContradiction fun hn => by rw [alookup_eq_none.mpr hn] at hb; cases hb
  · intro hk
    cases h : alookup l k with
    | none => exact absurd hk (alookup_eq_none.mp h)
    | some b => exact ⟨b, rfl⟩

theorem mem_akeys_of_alookup {l : List (K × β)} {k : K} {b : β} (h : alookup l k = some b) :
    k ∈ akeys l := alookup_isSome.mp ⟨b, h⟩

theorem alookup_append (l l' : List (K × β)) (k : K) :
    alookup (l ++ l') k = (alookup l k).or (alookup l' k) := by
  induction l with
  | nil => simp [Option.or]
  | cons p l ih =>
    obtain ⟨k', b⟩ := p
    by_cases h : k' = k <;> simp [alookup_cons, h, ih]

theorem alookup_aset_self (l : List (K × β)) (k : K) (v : β) : alookup (aset l k v) k = some v := by
  induction l with
  | nil => simp [aset, alookup_cons]
  | cons p l ih =>
    obtain ⟨k', b⟩ := p
    by_cases h : k' = k <;> simp [aset, alookup_cons, h, ih]

theorem alookup_aset_other (l : List (K × β)) {k k' : K} (v : β) (hk : k' ≠ k) :
    alookup (aset l k v) k' = alookup l k' := by
  induction l with
  | nil => simp [aset, alookup_cons, Ne.symm hk]
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    by_cases h : j = k
    · subst h; simp [aset, alookup_cons, Ne.symm hk]
    · simp [aset, alookup_cons, h, ih]

theorem akeys_aset_mem (l : List (K × β)) {k : K} (v : β) (hk : k ∈ akeys l) :
    akeys (aset l k v) = akeys l := by
  induction l with
  | nil => simp at hk
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    by_cases h : j = k
    · simp [aset, h]
    · have : k ∈ akeys l := by simp at hk; rcases hk with hk | hk; exact absurd hk.symm h; exact hk
      simp [aset, h, ih this]

theorem akeys_aset_not_mem (l : List (K × β)) {k : K} (v : β) (hk : k ∉ akeys l) :
    akeys (aset l k v) = akeys l ++ [k] := by
  induction l with
  | nil => simp [aset]
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    have hj : j ≠ k := by intro e; subst e; simp at hk
    have : k ∉ akeys l := by intro h; exact hk (by simp [h])
    simp [aset, hj, ih this]

theorem length_aset_mem (l : List (K × β)) {k : K} (v : β) (hk : k ∈ akeys l) :
    (aset l k v).length = l.length := by
  have := congrArg List.length (akeys_aset_mem l v hk); simpa [akeys] using this

theorem length_aset_not_mem (l : List (K × β)) {k : K} (v : β) (hk : k ∉ akeys l) :
    (aset l k v).length = l.length + 1 := by
  have := congrArg List.length (akeys_aset_not_mem l v hk); simpa [akeys] using this

theorem nodup_aset (l : List (K × β)) (k : K) (v : β) (hn : (akeys l).Nodup) :
    (akeys (aset l k v)).Nodup := by
  by_cases hk : k ∈ akeys l
  · rw [akeys_aset_mem l v hk]; exact hn
  · rw [akeys_aset_not_mem l v hk]
    exact List.nodup_append.mpr ⟨hn, by simp, by intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hk ha⟩

theorem aerase_not_mem (l : List (K × β)) {k : K} (hk : k ∉ akeys l) : aerase l k = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    have hj : j ≠ k := by intro e; subst e; simp at hk
    have : k ∉ akeys l := by intro h; exact hk (by simp [h])
    simp [aerase, hj, ih this]

theorem alookup_aerase_self (l : List (K × β)) (k : K) : alookup (aerase l k) k = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    by_cases h : j = k <;> simp [aerase, alookup_cons, h, ih]

theorem alookup_aerase_other (l : List (K × β)) {k k' : K} (hk : k' ≠ k) :
    alookup (aerase l k) k' = alookup l k' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    by_cases h : j = k
    · subst h; simp [aerase, alookup_cons, Ne.symm hk, ih]
    · by_cases h' : j = k'
      · subst h'; simp [aerase, alookup_cons, h]
      · simp [aerase, alookup_cons, h, h', ih]

theorem akeys_aerase_sub (l : List (K × β)) (k j : K) (hj : j ∈ akeys (aerase l k)) : j ∈ akeys l ∧ j ≠ k := by
  induction l with
  | nil => simp [aerase] at hj
  | cons p l ih =>
    obtain ⟨i, b⟩ := p
    by_cases h : i = k
    · simp [aerase, h] at hj; have := ih hj; exact ⟨by simp [this.1], this.2⟩
    · simp [aerase, h] at hj
      rcases hj with e | hj
      · subst e; exact ⟨by simp, h⟩
      · have := ih hj; exact ⟨by simp [this.1], this.2⟩

theorem nodup_aerase (l : List (K × β)) (k : K) (hn : (akeys l).Nodup) : (akeys (aerase l k)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    obtain ⟨i, b⟩ := p
    simp only [akeys_cons, List.nodup_cons] at hn
    by_cases h : i = k
    · simp [aerase, h]; exact ih hn.2
    · simp only [aerase, h, ite_false, akeys_cons, List.nodup_cons]
      exact ⟨fun hm => hn.1 (akeys_aerase_sub l k i hm).1, ih hn.2⟩

theorem length_aerase_mem (l : List (K × β)) {k : K} (hk : k ∈ akeys l) (hn : (akeys l).Nodup) :
    (aerase l k).length + 1 = l.length := by
  induction l with
  | nil => simp at hk
  | cons p l ih =>
    obtain ⟨i, b⟩ := p
    simp only [akeys_cons, List.nodup_cons] at hn
    by_cases h : i = k
    · subst h; simp [aerase, aerase_not_mem l hn.1]
    · have : k ∈ akeys l := by simp at hk; rcases hk with hk | hk; exact absurd hk.symm h; exact hk
      simp [aerase, h, ih this hn.2]

theorem mem_akeys_aerase (l : List (K × β)) {k j : K} (hj : j ∈ akeys l) (hne : j ≠ k) :
    j ∈ akeys (aerase l k) := by
  obtain ⟨b, hb⟩ := alookup_isSome.mpr hj
  exact alookup_isSome.mp ⟨b, by rw [alookup_aerase_other l hne]; exact hb⟩

end SvelteStdlib
