/-
  Annex D (SvelteStdlib): the requirements of `SvelteMap` (sec-sveltemap) on which reactions a
  write notifies, as theorems of the model.
-/
import SvelteStdlib.MapTrack

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace SMap

variable {K V : Type} [DecidableEq K]

theorem keySource_ver (m : St K V) (k : K) (i : Nat) (hi : i < m.heap.next) :
    (keySource m k).2.heap.ver i = m.heap.ver i := by
  unfold keySource; split
  · rfl
  · split
    · simp [Nat.ne_of_lt hi]
    · rfl

theorem ensureKeys_ver (m : St K V) (l : List K) (i : Nat) (hi : i < m.heap.next) :
    (ensureKeys m l).heap.ver i = m.heap.ver i := by
  induction l generalizing m with
  | nil => rfl
  | cons k l ih =>
    simp only [ensureKeys]
    rw [ih _ (Nat.lt_of_lt_of_le hi (keySource_le m k).1), keySource_ver m k i hi]

/-- The dependencies that a read records are current right after the read. -/
theorem read_valid (m : St K V) (hi : Inv m) (r : Read K) : Valid (read m r).2.2.heap (read m r).2.1 := by
  cases r with
  | get k | has k => simp only [read]; split <;> (intro d hd; simp at hd; subst hd; rfl)
  | keys | size => intro d hd; simp [read] at hd; subst hd; rfl
  | values =>
    intro d hd
    simp only [read] at hd ⊢
    rcases List.mem_cons.mp hd with e | hd
    · subst e; simp only [Heap.dep]; exact ensureKeys_ver m _ _ hi.verA
    · obtain ⟨_, _, e⟩ := List.mem_map.mp hd; subst e; rfl

/-- A read of a key that is present records exactly its key source. -/
theorem read_present (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) (k : K)
    (hr : r = .get k ∨ r = .has k) (hk : k ∈ akeys m.data) :
    ∃ s, (read m r).2.1 = [⟨s, (read m r).2.2.heap.ver s⟩] ∧ alookup (read m r).2.2.ks k = some s := by
  have hf := facts_read seq m hi r
  have hd := (read_props m r).1
  rcases hr with hr | hr <;> subst hr <;> simp only [Facts] at hf
  all_goals
    rcases hf with ⟨s, n, h1, h2, _⟩ | ⟨n, h1, h2, _⟩
    · refine ⟨s, ?_, h2⟩
      rw [h1]
      have := read_valid m hi _ ⟨s, n⟩ (by rw [h1]; simp)
      simp at this; rw [this]
    · rw [hd] at h2; exact absurd hk (alookup_eq_none.mp h2)

/-- The sources that `set(k, v)` does not change: every source other than [[VersionSource]],
    [[SizeSource]] and the key source of `k`. -/
theorem set_frame (seq : V → V → Bool) (m : St K V) (k : K) (v : V) (b : Bool)
    (i : Nat) (hi1 : i ≠ m.verS) (hi2 : i ≠ m.sizeS) (hi3 : alookup m.ks k ≠ some i)
    (hi4 : i < m.heap.next) : (write seq m (.set k v b)).heap.ver i = m.heap.ver i := by
  have hin : i ≠ m.heap.next := Nat.ne_of_lt hi4
  simp only [write]
  split
  · split <;> simp [hi1, hi2, hin]
  · rename_i s hs
    have his : i ≠ s := fun e => hi3 (e ▸ hs)
    split
    · rfl
    · simp only; split <;> simp [hi1, his]

/-- The sources that `delete(k)` does not change: every source other than [[VersionSource]],
    [[SizeSource]] and the key source of `k`. -/
theorem delete_frame (seq : V → V → Bool) (m : St K V) (k : K)
    (i : Nat) (hi1 : i ≠ m.verS) (hi2 : i ≠ m.sizeS) (hi3 : alookup m.ks k ≠ some i) :
    (write seq m (.delete k)).heap.ver i = m.heap.ver i := by
  simp only [write]
  split
  · split
    · rename_i s hs; have his : i ≠ s := fun e => hi3 (e ▸ hs); simp [hi1, hi2, his]
    · simp [hi1, hi2]
  · split
    · rename_i s hs; have his : i ≠ s := fun e => hi3 (e ▸ hs); simp [his]
    · rfl

/-- lib.reactivity.map.get-present-isolated: a reaction that only read `get(k)` or `has(k)`
    while `k` was a key is not notified when another key is added, deleted or changed. -/
theorem get_present_isolated (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) (k : K)
    (hr : r = .get k ∨ r = .has k) (hk : k ∈ akeys m.data) (j : K) (hj : j ≠ k) (v : V) (b : Bool) :
    Valid (write seq (read m r).2.2 (.set j v b)).heap (read m r).2.1 ∧
    Valid (write seq (read m r).2.2 (.delete j)).heap (read m r).2.1 := by
  obtain ⟨s, hD, hs⟩ := read_present seq m hi r k hr hk
  have hi' := read_inv m hi r
  have ⟨a, b'⟩ := hi'.ksV k s hs
  have hne : alookup (read m r).2.2.ks j ≠ some s := fun e => hj (hi'.inj j k s e hs)
  rw [hD]
  constructor
  · intro d hd; simp at hd; subst hd
    exact set_frame seq _ j v b s a b' hne (hi'.ksA k s hs)
  · intro d hd; simp at hd; subst hd
    exact delete_frame seq _ j s a b' hne

/-- lib.reactivity.map.size: a reaction that read `size` is not notified when only the value of
    an existing key changes. -/
theorem size_value_change (seq : V → V → Bool) (m : St K V) (hi : Inv m) (k : K) (v : V) (b : Bool)
    (hk : k ∈ akeys m.data) :
    Valid (write seq (read m .size).2.2 (.set k v b)).heap (read m .size).2.1 := by
  intro d hd
  simp only [read] at hd ⊢; simp at hd; subst hd
  simp only [Heap.dep, write]
  have hsn : m.sizeS ≠ m.heap.next := Nat.ne_of_lt hi.sizeA
  split
  · have hsz := hi.sizeVal
    have hl := length_aset_mem m.data v hk
    split <;> simp [hsn, Ne.symm hi.vs, hsz, hl]
  · rename_i s hs
    have := (hi.ksV k s hs).2
    split
    · rfl
    · simp only; split <;> simp [Ne.symm hi.vs, Ne.symm this]

/-- lib.reactivity.map.set-same: `set(k, v)` where the value of `k` is IsStrictlyEqual to `v`
    notifies no reaction that read `get(k)`, `has(k)`, `size`, `values()` or `entries()`. -/
theorem set_same (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) (k : K) (p v : V) (b : Bool)
    (hr : r = .get k ∨ r = .has k ∨ r = .size ∨ r = .values)
    (hp : alookup m.data k = some p) (hs : seq p v = true) :
    Valid (write seq (read m r).2.2 (.set k v b)).heap (read m r).2.1 := by
  have hk : k ∈ akeys m.data := mem_akeys_of_alookup hp
  have hd := (read_props m r).1
  have hsame : sameVal seq (read m r).2.2.data k v = true := by simp [sameVal, hd, hp, hs]
  rcases hr with hr | hr | hr | hr
  · obtain ⟨s, hD, hks⟩ := read_present seq m hi r k (Or.inl hr) hk
    have : write seq (read m r).2.2 (.set k v b) = { (read m r).2.2 with data := aset (read m r).2.2.data k v } := by
      simp only [write, hks, hsame, ite_true]
    rw [this, hD]; intro d hd; simp at hd; subst hd; rfl
  · obtain ⟨s, hD, hks⟩ := read_present seq m hi r k (Or.inr hr) hk
    have : write seq (read m r).2.2 (.set k v b) = { (read m r).2.2 with data := aset (read m r).2.2.data k v } := by
      simp only [write, hks, hsame, ite_true]
    rw [this, hD]; intro d hd; simp at hd; subst hd; rfl
  · subst hr; exact size_value_change seq m hi k v b hk
  · subst hr
    have hf := facts_read seq m hi .values
    obtain ⟨n, D', _, h2, _⟩ := hf
    obtain ⟨s, hks, _⟩ := h2 k (by rw [hd]; exact hk)
    have : write seq (read m .values).2.2 (.set k v b) = { (read m .values).2.2 with data := aset (read m .values).2.2.data k v } := by
      simp only [write, hks, hsame, ite_true]
    rw [this]; exact read_valid m hi .values

/-- lib.reactivity.map.delete-absent and lib.reactivity.map.clear-empty: `delete(k)` of a key
    that is not a key, and `clear()` of an empty map, change nothing, so they notify no reaction. -/
theorem delete_absent_clear_empty (seq : V → V → Bool) (m : St K V) (hi : Inv m) (k : K) :
    (k ∉ akeys m.data → write seq m (.delete k) = m) ∧ (m.data = [] → write seq m .clear = m) := by
  constructor
  · intro hk
    have hs : alookup m.ks k = none := by
      cases h : alookup m.ks k with
      | none => rfl
      | some s => exact absurd (hi.ksSub k s h) hk
    simp only [write, hs, hk, decide_false, Bool.false_eq_true, ite_false]
    rw [aerase_not_mem _ hk]
  · intro he; simp only [write, he, ite_true]

/-- lib.reactivity.map.get-present and lib.reactivity.map.set-nan: a reaction that read `get(k)`
    or `has(k)` while `k` was a key is notified when `set` gives `k` a value that is not
    IsStrictlyEqual to its value (in particular `NaN` over `NaN`), when `k` is deleted, and when
    the map is cleared. -/
theorem get_present_notified (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) (k : K)
    (hr : r = .get k ∨ r = .has k) (hk : k ∈ akeys m.data) (v : V) (b : Bool) :
    (sameVal seq m.data k v = false → Notified (write seq (read m r).2.2 (.set k v b)).heap (read m r).2.1) ∧
    Notified (write seq (read m r).2.2 (.delete k)).heap (read m r).2.1 ∧
    Notified (write seq (read m r).2.2 .clear).heap (read m r).2.1 := by
  obtain ⟨s, hD, hks⟩ := read_present seq m hi r k hr hk
  have hi' := read_inv m hi r
  have hd := (read_props m r).1
  have hv := read_valid m hi r
  have hmem : (⟨s, (read m r).2.2.heap.ver s⟩ : Dep) ∈ (read m r).2.1 := by rw [hD]; simp
  refine ⟨fun hne => ?_, ?_, ?_⟩
  · exact not_valid_of_bumped hmem hv (set_src_bumps seq _ hi' k v b s hks (by rw [hd]; exact hne))
  · exact not_valid_of_bumped hmem hv ((delete_bumps seq _ hi' k (by rw [hd]; exact hk)).2.2 s hks)
  · have hne : (read m r).2.2.data ≠ [] := by
      rw [hd]; intro e; rw [e] at hk; simp at hk
    exact not_valid_of_bumped hmem hv ((clear_bumps seq _ hi' hne).2.2 k s hks)

/-- lib.reactivity.map.get-absent: a reaction that read `get(k)` or `has(k)` while `k` was not a
    key is notified when a key is added. -/
theorem get_absent_notified (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K) (k : K)
    (hr : r = .get k ∨ r = .has k) (hk : k ∉ akeys m.data) (j : K) (hj : j ∉ akeys m.data) (v : V) (b : Bool) :
    Notified (write seq (read m r).2.2 (.set j v b)).heap (read m r).2.1 := by
  have hf := facts_read seq m hi r
  have hi' := read_inv m hi r
  have ⟨hd, hver, _, _, _⟩ := read_props m r
  have hjn : alookup (read m r).2.2.ks j = none := by
    cases h : alookup (read m r).2.2.ks j with
    | none => rfl
    | some s => exact absurd (hd ▸ hi'.ksSub j s h) hj
  have hb := (set_new_bumps seq _ hi' j v b hjn (by rw [hd]; exact hj)).1
  have hv := read_valid m hi r
  rcases hr with hr | hr <;> subst hr <;> simp only [Facts] at hf
  all_goals
    rcases hf with ⟨s, n, h1, h2, _⟩ | ⟨n, h1, h2, _⟩
    · exact absurd (hd ▸ hi'.ksSub k s h2) hk
    · exact not_valid_of_bumped (n := n) (by rw [h1]; simp) hv hb

/-- lib.reactivity.map.keys, lib.reactivity.map.values and lib.reactivity.map.size: a reaction
    that read `keys()`, `values()`, `entries()`, `forEach` or `size` is notified when a key is
    added, when a key is deleted, and when a non-empty map is cleared; one that read `values()`
    is also notified when the value of a key changes (to a value that is not IsStrictlyEqual). -/
theorem whole_notified (seq : V → V → Bool) (m : St K V) (hi : Inv m) (r : Read K)
    (hr : r = .keys ∨ r = .values ∨ r = .size) (k : K) (v : V) (b : Bool) :
    (k ∉ akeys m.data → Notified (write seq (read m r).2.2 (.set k v b)).heap (read m r).2.1) ∧
    (k ∈ akeys m.data → Notified (write seq (read m r).2.2 (.delete k)).heap (read m r).2.1) ∧
    (m.data ≠ [] → Notified (write seq (read m r).2.2 .clear).heap (read m r).2.1) ∧
    (r = .values → k ∈ akeys m.data → sameVal seq m.data k v = false →
      Notified (write seq (read m r).2.2 (.set k v b)).heap (read m r).2.1) := by
  have hi' := read_inv m hi r
  have ⟨hd, hver, hsz, _, _⟩ := read_props m r
  have hf := facts_read seq m hi r
  have hv := read_valid m hi r
  rcases hr with hr | hr | hr
  all_goals subst hr
  · obtain ⟨n, h1, _⟩ := hf
    have hm : (⟨(read m .keys).2.2.verS, n⟩ : Dep) ∈ (read m .keys).2.1 := by rw [h1]; simp
    refine ⟨fun hk => ?_, fun hk => ?_, fun hne => ?_, fun h => by cases h⟩
    · have hjn : alookup (read m .keys).2.2.ks k = none := by
        cases h : alookup (read m .keys).2.2.ks k with
        | none => rfl
        | some s => exact absurd (hd ▸ hi'.ksSub k s h) hk
      exact not_valid_of_bumped hm hv (set_new_bumps seq _ hi' k v b hjn (by rw [hd]; exact hk)).1
    · exact not_valid_of_bumped hm hv (delete_bumps seq _ hi' k (by rw [hd]; exact hk)).1
    · exact not_valid_of_bumped hm hv (clear_bumps seq _ hi' (by rw [hd]; exact hne)).1
  · obtain ⟨n, D', h1, h2, _⟩ := hf
    have hm : (⟨(read m .values).2.2.verS, n⟩ : Dep) ∈ (read m .values).2.1 := by rw [h1]; simp
    refine ⟨fun hk => ?_, fun hk => ?_, fun hne => ?_, fun _ hk hne => ?_⟩
    · have hjn : alookup (read m .values).2.2.ks k = none := by
        cases h : alookup (read m .values).2.2.ks k with
        | none => rfl
        | some s => exact absurd (hd ▸ hi'.ksSub k s h) hk
      exact not_valid_of_bumped hm hv (set_new_bumps seq _ hi' k v b hjn (by rw [hd]; exact hk)).1
    · exact not_valid_of_bumped hm hv (delete_bumps seq _ hi' k (by rw [hd]; exact hk)).1
    · exact not_valid_of_bumped hm hv (clear_bumps seq _ hi' (by rw [hd]; exact hne)).1
    · obtain ⟨s, hks, n', hm'⟩ := h2 k (by rw [hd]; exact hk)
      have hm'' : (⟨s, n'⟩ : Dep) ∈ (read m .values).2.1 := by rw [h1]; exact List.mem_cons_of_mem _ hm'
      exact not_valid_of_bumped hm'' hv (set_src_bumps seq _ hi' k v b s hks (by rw [hd]; exact hne))
  · obtain ⟨n, h1, _⟩ := hf
    have hm : (⟨(read m .size).2.2.sizeS, n⟩ : Dep) ∈ (read m .size).2.1 := by rw [h1]; simp
    refine ⟨fun hk => ?_, fun hk => ?_, fun hne => ?_, fun h => by cases h⟩
    · have hjn : alookup (read m .size).2.2.ks k = none := by
        cases h : alookup (read m .size).2.2.ks k with
        | none => rfl
        | some s => exact absurd (hd ▸ hi'.ksSub k s h) hk
      exact not_valid_of_bumped hm hv (set_new_bumps seq _ hi' k v b hjn (by rw [hd]; exact hk)).2
    · exact not_valid_of_bumped hm hv (delete_bumps seq _ hi' k (by rw [hd]; exact hk)).2.1
    · exact not_valid_of_bumped hm hv (clear_bumps seq _ hi' (by rw [hd]; exact hne)).2.1

end SMap
end SvelteStdlib
