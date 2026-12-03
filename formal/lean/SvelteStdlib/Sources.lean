/-
  Annex D (SvelteStdlib): the internal sources of the classes of `svelte/reactivity`
  (sec-reactive-builtins), at the level of observation of the reactivity model.

  A class instance owns sources (CreateSource, sec-createsource; CreateInstanceSource,
  sec-createinstancesource) that its reading methods read with Get (sec-get) and its writing
  methods write with InternalSet (sec-internalset) or IncrementSource (sec-incrementsource). A
  reaction that reads an instance records, for each source it reads, the version it saw
  (AddDependency, sec-adddependency; CommitDependencies, sec-commitdependencies). The reaction is
  invalidated, and re-runs, exactly when one of these versions has changed: this is what the
  theorems of the reactivity model establish for any acyclic graph (Annex D.1,
  sec-annex-d-lean-theorems: `propagation_effects`, `no_lost_updates`, `effects_tracked`). This
  library therefore observes the classes through the versions of their sources: a reaction is
  **notified** by a sequence of writes when a version it recorded has changed.
-/

set_option linter.unusedSimpArgs false

namespace SvelteStdlib

/-- A source of the reactivity model (sec-reactivity-sources), observed through its [[Value]]
    and its [[Version]]. -/
structure Cell (β : Type) where
  val : β
  ver : Nat

/-- The sources of one instance (or of several instances that share an agent): `cell i` is the
    source with id `i`; ids from `next` on are not allocated yet. -/
structure Heap (β : Type) where
  cell : Nat → Cell β
  next : Nat

namespace Heap

variable {β : Type}

/-- An empty heap; every cell is unallocated. -/
def empty (d : β) : Heap β := { cell := fun _ => ⟨d, 0⟩, next := 0 }

/-- CreateSource(v) (sec-createsource) and CreateUnownedSource(v) (sec-createunownedsource):
    a new source with [[Value]] v. Returns the heap and the id of the new source. -/
def alloc (h : Heap β) (v : β) : Heap β × Nat :=
  ({ cell := fun i => if i = h.next then ⟨v, 0⟩ else h.cell i, next := h.next + 1 }, h.next)

/-- InternalSet(source, v) (sec-internalset) with [[Equals]] StrictEquals on the internal values
    of the classes (numbers and Booleans, compared by `=`): if the value is equal nothing
    happens; otherwise the value is stored and the version changes (NewVersion,
    sec-newversion; a per-source counter is enough to observe that it changed). -/
def iset [DecidableEq β] (h : Heap β) (s : Nat) (v : β) : Heap β :=
  if (h.cell s).val = v then h
  else { h with cell := fun i => if i = s then ⟨v, (h.cell s).ver + 1⟩ else h.cell i }

/-- The version of a source. -/
def ver (h : Heap β) (s : Nat) : Nat := (h.cell s).ver

/-- The value of a source. -/
def val (h : Heap β) (s : Nat) : β := (h.cell s).val

/-- The heap `h'` is a later state of `h`: no allocated source has lost its version, and a source
    whose version has not changed has kept its value. -/
def Le (h h' : Heap β) : Prop :=
  h.next ≤ h'.next ∧ ∀ s, s < h.next → h.ver s ≤ h'.ver s ∧ (h.ver s = h'.ver s → h.val s = h'.val s)

theorem Le.refl (h : Heap β) : Le h h := ⟨Nat.le_refl _, fun _ _ => ⟨Nat.le_refl _, fun _ => rfl⟩⟩

theorem Le.trans {h1 h2 h3 : Heap β} (a : Le h1 h2) (b : Le h2 h3) : Le h1 h3 := by
  refine ⟨Nat.le_trans a.1 b.1, fun s hs => ?_⟩
  have ha := a.2 s hs
  have hb := b.2 s (Nat.lt_of_lt_of_le hs a.1)
  refine ⟨Nat.le_trans ha.1 hb.1, fun he => ?_⟩
  have e1 : h1.ver s = h2.ver s := Nat.le_antisymm ha.1 (he ▸ hb.1)
  have e2 : h2.ver s = h3.ver s := by omega
  exact (ha.2 e1).trans (hb.2 e2)

theorem alloc_le (h : Heap β) (v : β) : Le h (h.alloc v).1 := by
  refine ⟨by simp [alloc], fun s hs => ?_⟩
  have : s ≠ h.next := Nat.ne_of_lt hs
  simp [alloc, ver, val, this]

theorem iset_le [DecidableEq β] (h : Heap β) (s : Nat) (v : β) : Le h (h.iset s v) := by
  unfold iset
  split
  · exact Le.refl h
  · refine ⟨Nat.le_refl _, fun i _ => ?_⟩
    by_cases hi : i = s
    · subst hi; simp [ver, val]
    · simp [ver, val, hi]

@[simp] theorem alloc_next (h : Heap β) (v : β) : (h.alloc v).1.next = h.next + 1 := rfl
@[simp] theorem alloc_id (h : Heap β) (v : β) : (h.alloc v).2 = h.next := rfl
@[simp] theorem iset_next [DecidableEq β] (h : Heap β) (s : Nat) (v : β) :
    (h.iset s v).next = h.next := by unfold iset; split <;> rfl

theorem alloc_val_new (h : Heap β) (v : β) : (h.alloc v).1.val h.next = v := by simp [alloc, val]
theorem alloc_ver_new (h : Heap β) (v : β) : (h.alloc v).1.ver h.next = 0 := by simp [alloc, ver]
theorem alloc_cell_old (h : Heap β) (v : β) (i : Nat) (hi : i ≠ h.next) :
    (h.alloc v).1.cell i = h.cell i := by simp [alloc, hi]

theorem iset_cell_other [DecidableEq β] (h : Heap β) (s : Nat) (v : β) (i : Nat) (hi : i ≠ s) :
    (h.iset s v).cell i = h.cell i := by unfold iset; split <;> simp [hi]

theorem iset_val_self [DecidableEq β] (h : Heap β) (s : Nat) (v : β) : (h.iset s v).val s = v := by
  unfold iset; split
  · rename_i hv; exact hv
  · simp [val]

/-- InternalSet changes the version exactly when it changes the value. -/
theorem iset_ver_self [DecidableEq β] (h : Heap β) (s : Nat) (v : β) :
    (h.iset s v).ver s = if h.val s = v then h.ver s else h.ver s + 1 := by
  unfold iset; split <;> simp_all [ver, val]

@[simp] theorem val_iset [DecidableEq β] (h : Heap β) (s : Nat) (v : β) (i : Nat) :
    (h.iset s v).val i = if i = s then v else h.val i := by
  unfold iset; by_cases hv : (h.cell s).val = v
  · simp only [hv, ite_true]; by_cases hi : i = s
    · subst hi; simp [val, hv]
    · simp [hi]
  · simp only [hv, ite_false]; by_cases hi : i = s <;> simp [val, hi]

@[simp] theorem ver_iset [DecidableEq β] (h : Heap β) (s : Nat) (v : β) (i : Nat) :
    (h.iset s v).ver i = if i = s ∧ h.val s ≠ v then h.ver s + 1 else h.ver i := by
  unfold iset; by_cases hv : (h.cell s).val = v
  · simp only [hv, ite_true]; by_cases hi : i = s
    · subst hi; simp [val, hv]
    · simp [hi]
  · simp only [hv, ite_false]; by_cases hi : i = s <;> simp [ver, val, hi, hv]

@[simp] theorem val_alloc (h : Heap β) (v : β) (i : Nat) :
    (h.alloc v).1.val i = if i = h.next then v else h.val i := by
  by_cases hi : i = h.next <;> simp [alloc, val, hi]

@[simp] theorem ver_alloc (h : Heap β) (v : β) (i : Nat) :
    (h.alloc v).1.ver i = if i = h.next then 0 else h.ver i := by
  by_cases hi : i = h.next <;> simp [alloc, ver, hi]

end Heap

/-- A dependency recorded by a read (AddDependency, sec-adddependency): the source and the
    version that the read saw. -/
structure Dep where
  src : Nat
  ver : Nat
  deriving DecidableEq, Repr

/-- Get(s) (sec-get) as a dependency: the version of the source now. -/
def Heap.dep {β : Type} (h : Heap β) (s : Nat) : Dep := ⟨s, h.ver s⟩

/-- The recorded dependencies are all current: a reaction with these dependencies is not
    notified (IsDirty is false, sec-isdirty). -/
def Valid {β : Type} (h : Heap β) (D : List Dep) : Prop := ∀ d ∈ D, h.ver d.src = d.ver

/-- A reaction with these dependencies is notified: a version it recorded has changed. -/
def Notified {β : Type} (h : Heap β) (D : List Dep) : Prop := ¬ Valid h D

/-- The recorded dependencies were recorded at this heap or an earlier one: their sources are
    allocated and their versions have not decreased. -/
def Recorded {β : Type} (h : Heap β) (D : List Dep) : Prop := ∀ d ∈ D, d.src < h.next ∧ d.ver ≤ h.ver d.src

theorem Recorded.mono {β : Type} {h h' : Heap β} {D : List Dep} (hr : Recorded h D) (hl : Heap.Le h h') :
    Recorded h' D := fun d hd =>
  ⟨Nat.lt_of_lt_of_le (hr d hd).1 hl.1, Nat.le_trans (hr d hd).2 ((hl.2 _ (hr d hd).1).1)⟩

/-- Dependencies that are valid in a later heap were valid in every earlier heap in which they
    were already recorded (versions never decrease). -/
theorem Valid.back {β : Type} {h h' : Heap β} {D : List Dep} (hr : Recorded h D) (hl : Heap.Le h h')
    (hv : Valid h' D) : Valid h D := fun d hd => by
  have h1 := (hr d hd).2
  have h2 := (hl.2 _ (hr d hd).1).1
  have h3 := hv d hd
  omega

/-- A source whose recorded version is still current has kept its value. -/
theorem Valid.val_eq {β : Type} {h h' : Heap β} {D : List Dep} (hr : Recorded h D) (hl : Heap.Le h h')
    (hv : Valid h D) (hv' : Valid h' D) {d : Dep} (hd : d ∈ D) : h.val d.src = h'.val d.src :=
  (hl.2 _ (hr d hd).1).2 ((hv d hd).trans (hv' d hd).symm)

theorem Valid.nil {β : Type} (h : Heap β) : Valid h [] := fun _ hd => nomatch hd

theorem Valid.cons {β : Type} {h : Heap β} {d : Dep} {D : List Dep} :
    Valid h (d :: D) ↔ h.ver d.src = d.ver ∧ Valid h D := by
  constructor
  · intro hv; exact ⟨hv d (List.mem_cons_self ..), fun e he => hv e (List.mem_cons_of_mem _ he)⟩
  · intro ⟨h1, h2⟩ e he
    cases List.mem_cons.mp he with
    | inl h => subst h; exact h1
    | inr h => exact h2 e h

end SvelteStdlib
