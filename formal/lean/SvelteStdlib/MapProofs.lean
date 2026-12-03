/-
  Annex D (SvelteStdlib): proofs about `SvelteMap` (sec-sveltemap): the invariant, and that a
  reaction is notified of every observable change of what it read.
-/
import SvelteStdlib.Map

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib

theorem alookup_mem {K β : Type} [DecidableEq K] {l : List (K × β)} {k : K} {b : β}
    (h : alookup l k = some b) : (k, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨j, c⟩ := p
    by_cases hj : j = k
    · subst hj; simp [alookup_cons] at h; subst h; simp
    · simp [alookup_cons, hj] at h; exact List.mem_cons_of_mem _ (ih h)

theorem alookup_of_mem {K β : Type} [DecidableEq K] {l : List (K × β)} {k : K} {b : β}
    (hn : (akeys l).Nodup) (h : (k, b) ∈ l) : alookup l k = some b := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨j, c⟩ := p
    simp only [akeys_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with e | h
    · cases e; simp [alookup_cons]
    · have hj : j ≠ k := by
        intro e; subst e; exact hn.1 (by simp [akeys]; exact ⟨b, h⟩)
      simp [alookup_cons, hj, ih hn.2 h]

namespace SMap

variable {K V : Type} [DecidableEq K]

/-! ### Reads -/

theorem keySource_data (m : St K V) (k : K) :
    (keySource m k).2.data = m.data ∧ (keySource m k).2.verS = m.verS ∧ (keySource m k).2.sizeS = m.sizeS := by
  unfold keySource; split
  · simp
  · split <;> simp

theorem keySource_le (m : St K V) (k : K) : Heap.Le m.heap (keySource m k).2.heap := by
  unfold keySource; split
  · exact Heap.Le.refl _
  · split
    · exact Heap.alloc_le _ _
    · exact Heap.Le.refl _

theorem keySource_mono (m : St K V) (k j : K) (s : Nat) (h : alookup m.ks j = some s) :
    alookup (keySource m k).2.ks j = some s := by
  unfold keySource; split
  · exact h
  · split
    · simp [alookup_append, h, Option.or]
    · exact h

theorem keySource_some (m : St K V) (k : K) (s : Nat) (h : (keySource m k).1 = some s) :
    alookup (keySource m k).2.ks k = some s := by
  unfold keySource at h ⊢
  cases hn : alookup m.ks k with
  | some s' => simp [hn] at h ⊢; exact h
  | none =>
    by_cases hk : k ∈ akeys m.data
    · simp [hn, hk] at h ⊢; subst h; simp [alookup_append, hn, Option.or, alookup_cons, Heap.alloc]
    · simp [hn, hk] at h

theorem keySource_none (m : St K V) (k : K) (h : (keySource m k).1 = none) :
    k ∉ akeys m.data ∧ (keySource m k).2 = m := by
  unfold keySource at h ⊢; split at h
  · simp at h
  · rename_i hn
    split at h
    · simp at h
    · rename_i hk; simp [hk]

theorem keySource_inv (m : St K V) (hi : Inv m) (k : K) : Inv (keySource m k).2 := by
  unfold keySource; split
  · exact hi
  · rename_i hn
    split
    · rename_i hk
      have hne : ∀ j s, alookup m.ks j = some s → s ≠ m.heap.next := fun j s h e => by
        have := hi.ksA j s h; omega
      refine ⟨hi.nodup, ?_, ?_, ?_, ?_, ?_, hi.vs, ?_, ?_, ?_, ?_⟩
      · simp only [akeys_append, akeys_cons, akeys_nil]
        exact List.nodup_append.mpr ⟨hi.ksNodup, by simp, by
          intro a ha b hb; simp at hb; subst hb; intro e; subst e
          exact absurd (alookup_eq_none.mp hn) (by simp [ha])⟩
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' => exact hi.ksSub j s' hj
        | none =>
          simp [hj, Option.or, alookup_cons] at h
          exact h.1 ▸ hk
      · simp; have := hi.verA; omega
      · simp; have := hi.sizeA; omega
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' => simp [hj, Option.or] at h; subst h; have := hi.ksA j _ hj; simp; omega
        | none => simp [hj, Option.or, alookup_cons] at h; obtain ⟨_, h2⟩ := h; subst h2; simp
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' => simp [hj, Option.or] at h; subst h; exact hi.ksV j _ hj
        | none =>
          simp [hj, Option.or, alookup_cons] at h; obtain ⟨_, h2⟩ := h; subst h2
          have := hi.verA; have := hi.sizeA; simp; omega
      · intro j j' s h h'
        rw [alookup_append] at h h'
        cases hj : alookup m.ks j with
        | some s1 =>
          cases hj' : alookup m.ks j' with
          | some s2 =>
            simp [hj, hj', Option.or] at h h'; subst h; subst h'
            exact hi.inj j j' _ hj hj'
          | none =>
            simp [hj, hj', Option.or, alookup_cons] at h h'
            subst h; exact absurd h'.2.symm (hne j _ hj)
        | none =>
          cases hj' : alookup m.ks j' with
          | some s2 =>
            simp [hj, hj', Option.or, alookup_cons] at h h'
            subst h'; exact absurd h.2.symm (hne j' _ hj')
          | none =>
            simp [hj, hj', Option.or, alookup_cons] at h h'
            exact h.1.symm.trans h'.1
      · have := hi.sizeVal
        simp [Heap.val, Heap.alloc] at this ⊢
        have hs : m.sizeS ≠ m.heap.next := by have := hi.sizeA; omega
        simp [hs]; exact this
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' =>
          simp [hj, Option.or] at h; subst h
          have := hi.keyNonneg j _ hj
          have hs : s' ≠ m.heap.next := hne j _ hj
          simp [Heap.val, Heap.alloc, hs] at this ⊢; exact this
        | none =>
          simp [hj, Option.or, alookup_cons] at h; obtain ⟨_, h2⟩ := h; subst h2; simp [Heap.val, Heap.alloc]
    · exact hi

theorem ensureKeys_props (m : St K V) (l : List K) :
    (ensureKeys m l).data = m.data ∧ (ensureKeys m l).verS = m.verS ∧ (ensureKeys m l).sizeS = m.sizeS ∧
    Heap.Le m.heap (ensureKeys m l).heap ∧
    (∀ j s, alookup m.ks j = some s → alookup (ensureKeys m l).ks j = some s) := by
  induction l generalizing m with
  | nil => exact ⟨rfl, rfl, rfl, Heap.Le.refl _, fun _ _ h => h⟩
  | cons k l ih =>
    have ⟨a, b, c, d, e⟩ := ih (keySource m k).2
    have ⟨a', b', c'⟩ := keySource_data m k
    exact ⟨a.trans a', b.trans b', c.trans c', Heap.Le.trans (keySource_le m k) d,
      fun j s h => e j s (keySource_mono m k j s h)⟩

theorem ensureKeys_inv (m : St K V) (hi : Inv m) (l : List K) : Inv (ensureKeys m l) := by
  induction l generalizing m with
  | nil => exact hi
  | cons k l ih => exact ih _ (keySource_inv m hi k)

theorem ensureKeys_covers (m : St K V) (hi : Inv m) (l : List K) (j : K) (hj : j ∈ l)
    (hd : j ∈ akeys m.data) : ∃ s, alookup (ensureKeys m l).ks j = some s := by
  induction l generalizing m with
  | nil => cases hj
  | cons k l ih =>
    simp only [ensureKeys]
    rcases List.mem_cons.mp hj with e | hj
    · subst e
      cases h1 : (keySource m j).1 with
      | none => exact absurd hd (keySource_none m j h1).1
      | some s =>
        have := keySource_some m j s h1
        exact ⟨s, (ensureKeys_props _ l).2.2.2.2 j s this⟩
    · exact ih _ (keySource_inv m hi k) hj (by rw [(keySource_data m k).1]; exact hd)

theorem read_props (m : St K V) (r : Read K) :
    (read m r).2.2.data = m.data ∧ (read m r).2.2.verS = m.verS ∧ (read m r).2.2.sizeS = m.sizeS ∧
    Heap.Le m.heap (read m r).2.2.heap ∧
    (∀ j s, alookup m.ks j = some s → alookup (read m r).2.2.ks j = some s) := by
  cases r with
  | get k | has k =>
    simp only [read]
    have ⟨a, b, c⟩ := keySource_data m k
    split <;> (rename_i heq; rw [heq] at a b c; have hl := keySource_le m k; rw [heq] at hl
               have hm := keySource_mono m k; rw [heq] at hm; exact ⟨a, b, c, hl, hm⟩)
  | keys | size => exact ⟨rfl, rfl, rfl, Heap.Le.refl _, fun _ _ h => h⟩
  | values => exact ensureKeys_props m _

theorem read_inv (m : St K V) (hi : Inv m) (r : Read K) : Inv (read m r).2.2 := by
  cases r with
  | get k | has k =>
    simp only [read]
    have := keySource_inv m hi k
    split <;> (rename_i heq; rw [heq] at this; exact this)
  | keys | size => exact hi
  | values => exact ensureKeys_inv m hi _

/-- The result of every read is the result of the built-in `Map.prototype` method on [[MapData]]
    (lib.reactivity.builtins.subclass, lib.reactivity.builtins.untracked). -/
theorem read_builtin (m : St K V) (hi : Inv m) (r : Read K) : (read m r).1 = builtin r m.data := by
  cases r with
  | get k =>
    simp only [read, builtin]
    have ⟨a, _, _⟩ := keySource_data m k
    split
    · rename_i heq; rw [heq] at a; simp at a; simp [a]
    · rename_i heq
      have := keySource_none m k (by rw [heq])
      simp [alookup_eq_none.mpr this.1]
  | has k =>
    simp only [read, builtin]
    split
    · rename_i s m' heq
      have h1 := keySource_some m k s (by rw [heq])
      have hi' := keySource_inv m hi k
      rw [heq] at h1 hi'
      have := hi'.ksSub k s h1
      have ⟨a, _, _⟩ := keySource_data m k; rw [heq] at a; rw [a] at this
      simp [this]
    · rename_i heq
      have := keySource_none m k (by rw [heq])
      simp [this.1]
  | keys | size => rfl
  | values => simp [read, builtin, (ensureKeys_props m _).1]

/-! ### Writes -/

theorem write_le (seq : V → V → Bool) (m : St K V) (w : Write K V) : Heap.Le m.heap (write seq m w).heap := by
  cases w with
  | set k v bump =>
    simp only [write]
    split
    · have h1 := Heap.Le.trans (Heap.alloc_le m.heap 0) (Heap.iset_le _ m.sizeS (((aset m.data k v).length : Nat) : Int))
      split
      · exact h1
      · exact Heap.Le.trans h1 (incr_le _ _)
    · split
      · exact Heap.Le.refl _
      · split
        · exact Heap.Le.trans (incr_le _ _) (incr_le _ _)
        · exact incr_le _ _
  | delete k =>
    simp only [write]
    have h0 : Heap.Le m.heap (match alookup m.ks k with
        | some s => (aerase m.ks k, m.heap.iset s (-1))
        | none => (m.ks, m.heap) : List (K × Nat) × Heap Int).2 := by
      split
      · exact Heap.iset_le _ _ _
      · exact Heap.Le.refl _
    split
    · exact Heap.Le.trans h0 (Heap.Le.trans (Heap.iset_le _ _ _) (incr_le _ _))
    · exact h0
  | clear =>
    simp only [write]
    split
    · exact Heap.Le.refl _
    · exact Heap.Le.trans (Heap.iset_le _ _ _) (Heap.Le.trans (isetAll_le _ _ _) (incr_le _ _))

theorem step_le (seq : V → V → Bool) (m : St K V) (o : Op K V) : Heap.Le m.heap (step seq m o).heap := by
  cases o with
  | read r => exact (read_props m r).2.2.2.1
  | write w => exact write_le seq m w

theorem ks_ids_mem {m : St K V} {k : K} {s : Nat} (h : alookup m.ks k = some s) : s ∈ m.ks.map Prod.snd :=
  List.mem_map.mpr ⟨(k, s), alookup_mem h, rfl⟩

theorem ks_of_id_mem {m : St K V} {s : Nat} (h : s ∈ m.ks.map Prod.snd) (hn : (akeys m.ks).Nodup) :
    ∃ k, alookup m.ks k = some s := by
  obtain ⟨⟨k, s'⟩, hm, e⟩ := List.mem_map.mp h
  simp at e; subst e
  exact ⟨k, alookup_of_mem hn hm⟩

theorem write_inv (seq : V → V → Bool) (m : St K V) (hi : Inv m) (w : Write K V) : Inv (write seq m w) := by
  have hne : ∀ j s, alookup m.ks j = some s → s ≠ m.heap.next := fun j s h e => by
    have := hi.ksA j s h; omega
  cases w with
  | set k v bump =>
    simp only [write]
    split
    · rename_i hn
      have hv := hi.verA; have hs := hi.sizeA
      have hvn : m.verS ≠ m.heap.next := by omega
      have hsn : m.sizeS ≠ m.heap.next := by omega
      refine ⟨nodup_aset _ _ _ hi.nodup, ?_, ?_, ?_, ?_, ?_, hi.vs, ?_, ?_, ?_, ?_⟩
      · simp only [akeys_append, akeys_cons, akeys_nil]
        exact List.nodup_append.mpr ⟨hi.ksNodup, by simp, by
          intro a ha b hb; simp at hb; subst hb; intro e; subst e
          exact absurd (alookup_eq_none.mp hn) (by simp [ha])⟩
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' =>
          have := hi.ksSub j s' hj
          by_cases hk : k ∈ akeys m.data
          · rw [akeys_aset_mem _ _ hk]; exact this
          · rw [akeys_aset_not_mem _ _ hk]; simp [this]
        | none =>
          simp [hj, Option.or, alookup_cons] at h
          obtain ⟨h1, _⟩ := h; subst h1
          exact mem_akeys_of_alookup (alookup_aset_self _ _ v)
      · split <;> simp <;> omega
      · split <;> simp <;> omega
      · intro j s h
        rw [alookup_append] at h
        have hr : s < m.heap.next + 1 := by
          cases hj : alookup m.ks j with
          | some s' => simp [hj, Option.or] at h; subst h; have := hi.ksA j _ hj; omega
          | none => simp [hj, Option.or, alookup_cons] at h; obtain ⟨_, h2⟩ := h; subst h2; simp
        split <;> simpa using hr
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' => simp [hj, Option.or] at h; subst h; exact hi.ksV j _ hj
        | none =>
          simp [hj, Option.or, alookup_cons] at h; obtain ⟨_, h2⟩ := h; subst h2
          exact ⟨Ne.symm hvn, Ne.symm hsn⟩
      · intro j j' s h h'
        rw [alookup_append] at h h'
        cases hj : alookup m.ks j with
        | some s1 =>
          cases hj' : alookup m.ks j' with
          | some s2 =>
            simp [hj, hj', Option.or] at h h'; subst h; subst h'
            exact hi.inj j j' _ hj hj'
          | none =>
            simp [hj, hj', Option.or, alookup_cons] at h h'
            subst h; exact absurd h'.2.symm (hne j _ hj)
        | none =>
          cases hj' : alookup m.ks j' with
          | some s2 =>
            simp [hj, hj', Option.or, alookup_cons] at h h'
            subst h'; exact absurd h.2.symm (hne j' _ hj')
          | none =>
            simp [hj, hj', Option.or, alookup_cons] at h h'
            exact h.1.symm.trans h'.1
      · have hvs := hi.vs
        split <;> simp [Ne.symm hvs, hsn]
      · intro j s h
        rw [alookup_append] at h
        cases hj : alookup m.ks j with
        | some s' =>
          simp [hj, Option.or] at h; subst h
          have h0 := hi.keyNonneg j _ hj
          have ⟨a, b⟩ := hi.ksV j _ hj
          have c := hne j _ hj
          split <;> simp [a, b, c] <;> exact h0
        | none =>
          simp [hj, Option.or, alookup_cons] at h; obtain ⟨_, h2⟩ := h; subst h2
          split <;> simp [hvn.symm, hsn.symm]
    · rename_i s hs
      have hk : k ∈ akeys m.data := hi.ksSub k s hs
      have hd : (akeys (aset m.data k v)) = akeys m.data := akeys_aset_mem _ _ hk
      have common : ∀ h : Heap Int, h.next = m.heap.next → h.val m.sizeS = m.heap.val m.sizeS →
          (∀ j s, alookup m.ks j = some s → 0 ≤ h.val s) →
          Inv { m with data := aset m.data k v, heap := h } := by
        intro h hn hsz hnn
        refine ⟨by rw [hd]; exact hi.nodup, hi.ksNodup, fun j s h => hd ▸ hi.ksSub j s h,
          hn ▸ hi.verA, hn ▸ hi.sizeA, fun j s h => hn ▸ hi.ksA j s h, hi.vs, hi.ksV, hi.inj, ?_, hnn⟩
        simp only; rw [hsz, hi.sizeVal, length_aset_mem _ _ hk]
      have ⟨a, b⟩ := hi.ksV k s hs
      split
      · exact common m.heap rfl rfl hi.keyNonneg
      · apply common
        · split <;> simp
        · split <;> simp [Ne.symm b, Ne.symm hi.vs]
        · intro j s' h
          have h0 := hi.keyNonneg j _ h
          split
          · simp; by_cases e : s' = s
            · subst e; simp [Ne.symm a] ; omega
            · simp [e]; by_cases e2 : s' = m.verS
              · simp [e2]; have := (hi.ksV j s' h).1; exact absurd e2 this
              · simp [e2]; exact h0
          · simp; by_cases e : s' = s
            · subst e; simp; omega
            · simp [e]; exact h0
  | delete k =>
    simp only [write]
    by_cases hk : k ∈ akeys m.data
    · -- the key is present
      have hlen := length_aerase_mem m.data hk hi.nodup
      cases hs : alookup m.ks k with
      | none =>
        simp only [hs, hk, decide_true, ite_true]
        refine ⟨nodup_aerase _ _ hi.nodup, hi.ksNodup, ?_, by simpa using hi.verA, by simpa using hi.sizeA,
          fun j s h => by simpa using hi.ksA j s h, hi.vs, hi.ksV, hi.inj, ?_, ?_⟩
        · intro j s h
          have hj : j ≠ k := by intro e; subst e; rw [hs] at h; cases h
          exact mem_akeys_aerase _ (hi.ksSub j s h) hj
        · simp [Ne.symm hi.vs]
        · intro j s h
          have ⟨a, b⟩ := hi.ksV j s h
          simp [a, b]; exact hi.keyNonneg j s h
      | some s =>
        simp only [hs, hk, decide_true, ite_true]
        have ⟨a, b⟩ := hi.ksV k s hs
        refine ⟨nodup_aerase _ _ hi.nodup, nodup_aerase _ _ hi.ksNodup, ?_, by simpa using hi.verA,
          by simpa using hi.sizeA, ?_, hi.vs, ?_, ?_, ?_, ?_⟩
        · intro j s' h
          have hj : j ≠ k := by intro e; subst e; rw [alookup_aerase_self] at h; cases h
          rw [alookup_aerase_other _ hj] at h
          exact mem_akeys_aerase _ (hi.ksSub j s' h) hj
        · intro j s' h
          have hj : j ≠ k := by intro e; subst e; rw [alookup_aerase_self] at h; cases h
          rw [alookup_aerase_other _ hj] at h; simpa using hi.ksA j s' h
        · intro j s' h
          have hj : j ≠ k := by intro e; subst e; rw [alookup_aerase_self] at h; cases h
          rw [alookup_aerase_other _ hj] at h; exact hi.ksV j s' h
        · intro j j' s' h h'
          have hj : j ≠ k := by intro e; subst e; rw [alookup_aerase_self] at h; cases h
          have hj' : j' ≠ k := by intro e; subst e; rw [alookup_aerase_self] at h'; cases h'
          rw [alookup_aerase_other _ hj] at h; rw [alookup_aerase_other _ hj'] at h'
          exact hi.inj j j' s' h h'
        · simp [Ne.symm hi.vs]
        · intro j s' h
          have hj : j ≠ k := by intro e; subst e; rw [alookup_aerase_self] at h; cases h
          rw [alookup_aerase_other _ hj] at h
          have ⟨a', b'⟩ := hi.ksV j s' h
          have hss : s' ≠ s := fun e => hj (hi.inj j k s' h (e ▸ hs))
          simp [a', b', hss]; exact hi.keyNonneg j s' h
    · -- the key is absent: nothing changes
      have hs : alookup m.ks k = none := by
        cases h : alookup m.ks k with
        | none => rfl
        | some s => exact absurd (hi.ksSub k s h) hk
      simp only [hs, hk, decide_false]
      rw [aerase_not_mem _ hk]; simpa using hi
  | clear =>
    simp only [write]
    split
    · exact hi
    · refine ⟨List.nodup_nil, List.nodup_nil, (fun _ _ h => by cases h), (by simpa using hi.verA),
        (by simpa using hi.sizeA), (fun _ _ h => by cases h), hi.vs, (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), ?_, (fun _ _ h => by cases h)⟩
      have hsz : m.sizeS ∉ m.ks.map Prod.snd := by
        intro hm; obtain ⟨j, hj⟩ := ks_of_id_mem hm hi.ksNodup; exact (hi.ksV j _ hj).2 rfl
      show (incr (isetAll (m.heap.iset m.sizeS 0) (m.ks.map Prod.snd) (-1)) m.verS).val m.sizeS = (([] : List (K × V)).length : Int)
      rw [val_incr]; simp only [Ne.symm hi.vs, ite_false]
      have := Heap.val_iset m.heap m.sizeS 0 m.sizeS
      simp only [Heap.val] at this ⊢; rw [isetAll_cell_other _ _ _ _ hsz]; simpa using this

theorem step_inv (seq : V → V → Bool) (m : St K V) (hi : Inv m) (o : Op K V) : Inv (step seq m o) := by
  cases o with
  | read r => exact read_inv m hi r
  | write w => exact write_inv seq m hi w

end SMap
end SvelteStdlib
