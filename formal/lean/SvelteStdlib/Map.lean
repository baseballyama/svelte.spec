/-
  Annex D (SvelteStdlib): `SvelteMap` (sec-sveltemap) in the client variant, observed through
  the versions of its sources (SvelteStdlib/Sources.lean).
-/
import SvelteStdlib.Sources
import SvelteStdlib.Assoc

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib

/-- IncrementSource(source) (sec-incrementsource) for a source holding an integer counter. -/
def incr (h : Heap Int) (s : Nat) : Heap Int := h.iset s (h.val s + 1)

theorem incr_le (h : Heap Int) (s : Nat) : Heap.Le h (incr h s) := Heap.iset_le ..

@[simp] theorem incr_next (h : Heap Int) (s : Nat) : (incr h s).next = h.next := by simp [incr]

/-- IncrementSource always changes the version of the source. -/
theorem incr_ver (h : Heap Int) (s : Nat) : (incr h s).ver s = h.ver s + 1 := by
  simp [incr, Heap.iset_ver_self]; omega

@[simp] theorem val_incr (h : Heap Int) (s i : Nat) : (incr h s).val i = if i = s then h.val s + 1 else h.val i := by
  simp [incr]

@[simp] theorem ver_incr (h : Heap Int) (s i : Nat) : (incr h s).ver i = if i = s then h.ver s + 1 else h.ver i := by
  simp [incr]; by_cases hi : i = s <;> simp [hi]; omega

theorem incr_cell_other (h : Heap Int) (s i : Nat) (hi : i ≠ s) : (incr h s).cell i = h.cell i :=
  Heap.iset_cell_other _ _ _ _ hi

/-- `veq seq a b`: `a` and `b` are the same value or are IsStrictlyEqual (`seq`, the pure test of
    the runtime oracle, sec-annex-d-core-javascript). This is the equality under which a reaction
    of a `SvelteMap` may miss a change: `set` compares with IsStrictlyEqual
    (lib.reactivity.map.set-same). -/
def veq {V : Type} (seq : V → V → Bool) (a b : V) : Prop := a = b ∨ seq a b = true

theorem veq_refl {V : Type} (seq : V → V → Bool) (a : V) : veq seq a a := Or.inl rfl

/-- `veq` is transitive when IsStrictlyEqual is (ECMA-262 IsStrictlyEqual is transitive). -/
theorem veq_trans {V : Type} {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    {a b c : V} (h1 : veq seq a b) (h2 : veq seq b c) : veq seq a c := by
  rcases h1 with h1 | h1
  · subst h1; exact h2
  · rcases h2 with h2 | h2
    · subst h2; exact Or.inr h1
    · exact Or.inr (htr _ _ _ h1 h2)

/-- Heaps after a run of InternalSet operations on a list of sources. -/
def isetAll (h : Heap Int) (l : List Nat) (v : Int) : Heap Int := l.foldl (fun h s => h.iset s v) h

theorem isetAll_le (h : Heap Int) (l : List Nat) (v : Int) : Heap.Le h (isetAll h l v) := by
  induction l generalizing h with
  | nil => exact Heap.Le.refl h
  | cons s l ih => exact Heap.Le.trans (Heap.iset_le h s v) (ih _)

@[simp] theorem isetAll_next (h : Heap Int) (l : List Nat) (v : Int) : (isetAll h l v).next = h.next := by
  induction l generalizing h with
  | nil => rfl
  | cons s l ih => simp [isetAll, List.foldl] at ih ⊢; rw [ih]; simp

theorem isetAll_cell_other (h : Heap Int) (l : List Nat) (v : Int) (i : Nat) (hi : i ∉ l) :
    (isetAll h l v).cell i = h.cell i := by
  induction l generalizing h with
  | nil => rfl
  | cons s l ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [isetAll, List.foldl] at ih ⊢
    rw [ih _ hi.2, Heap.iset_cell_other _ _ _ _ hi.1]

/-- Every allocated source of the list whose value is not `v` gets a new version. -/
theorem isetAll_changes (h : Heap Int) (l : List Nat) (v : Int) (s : Nat) (hs : s ∈ l)
    (ha : s < h.next) (hv : h.val s ≠ v) : h.ver s < (isetAll h l v).ver s := by
  induction l generalizing h with
  | nil => cases hs
  | cons t l ih =>
    simp only [isetAll, List.foldl] at ih ⊢
    have hle := isetAll_le (h.iset t v) l v
    by_cases hst : s = t
    · subst hst
      have h1 : (h.iset s v).ver s = h.ver s + 1 := by rw [Heap.iset_ver_self]; simp [hv]
      have h2 := (hle.2 s (by simpa using ha)).1
      simp only [isetAll] at h2; omega
    · have hm : s ∈ l := by simp [hst] at hs; exact hs
      have hc : (h.iset t v).cell s = h.cell s := Heap.iset_cell_other _ _ _ _ hst
      have := ih (h.iset t v) hm (by simpa using ha) (by simp [Heap.val, hc] at hv ⊢; exact hv)
      simp [Heap.ver, hc] at this ⊢; exact this

namespace SMap

variable {K V : Type} [DecidableEq K]

/-- A `SvelteMap` in the client variant (sec-sveltemap): [[MapData]] (`data`), [[KeySources]]
    (`ks`, from keys to source ids), [[VersionSource]] (`verS`), [[SizeSource]] (`sizeS`), and
    the sources (`heap`). [[CreationRun]] is not modelled (sec-annex-d-stdlib-simplifications). -/
structure St (K V : Type) where
  data : List (K × V)
  ks : List (K × Nat)
  verS : Nat
  sizeS : Nat
  heap : Heap Int

/-- `new SvelteMap(entries)` (sec-sveltemap-constructor), for an iterable of entries: the entries
    are added with the built-in `Map.prototype.set`, and the size source is created holding the
    number of entries (steps 5, 6 and 9). -/
def create (entries : List (K × V)) : St K V :=
  let data := entries.foldl (fun d p => aset d p.1 p.2) []
  let (h1, verS) := (Heap.empty (0 : Int)).alloc 0
  let (h2, sizeS) := h1.alloc data.length
  { data, ks := [], verS, sizeS, heap := h2 }

/-- KeySource(map, key) (sec-sveltemap-keysource). -/
def keySource (m : St K V) (k : K) : Option Nat × St K V :=
  match alookup m.ks k with
  | some s => (some s, m)
  | none =>
    if k ∈ akeys m.data then
      ((m.heap.alloc 0).2, { m with heap := (m.heap.alloc 0).1, ks := m.ks ++ [(k, (m.heap.alloc 0).2)] })
    else (none, m)

/-- The reads of a `SvelteMap`: `get(k)` (sec-sveltemap-get), `has(k)` (sec-sveltemap-has),
    `keys()` (sec-sveltemap-keys), `values()`, `entries()`, `forEach` and iteration
    (sec-sveltemap-values, sec-sveltemap-entries, sec-sveltemap-foreach,
    sec-sveltemap-iterator: they read the same sources and return the entries), and `size`
    (sec-sveltemap-size). -/
inductive Read (K : Type) where
  | get (k : K)
  | has (k : K)
  | keys
  | values
  | size
  deriving Repr

/-- The result of a read. -/
inductive Res (K V : Type) where
  | opt (o : Option V)
  | bool (b : Bool)
  | keys (l : List K)
  | entries (l : List (K × V))
  | num (n : Nat)
  deriving Repr

/-- The result of the built-in method of `Map.prototype` on [[MapData]] (ECMA-262 Map objects),
    with `get` of an absent key as `none`. -/
def builtin : Read K → List (K × V) → Res K V
  | .get k, d => .opt (alookup d k)
  | .has k, d => .bool (decide (k ∈ akeys d))
  | .keys, d => .keys (akeys d)
  | .values, d => .entries d
  | .size, d => .num d.length

/-- Step 2 of ReadAllEntries (sec-sveltemap-readall): a key source for every key. -/
def ensureKeys (m : St K V) : List K → St K V
  | [] => m
  | k :: l => ensureKeys (keySource m k).2 l

/-- A read: its result, the dependencies it records (the Get operations of its steps), and the
    state after it (KeySource creates key sources). -/
def read (m : St K V) : Read K → Res K V × List Dep × St K V
  | .get k =>
    match keySource m k with
    | (some s, m') => (.opt (alookup m'.data k), [m'.heap.dep s], m')
    | (none, m') => (.opt none, [m'.heap.dep m'.verS], m')
  | .has k =>
    match keySource m k with
    | (some s, m') => (.bool true, [m'.heap.dep s], m')
    | (none, m') => (.bool false, [m'.heap.dep m'.verS], m')
  | .keys => (.keys (akeys m.data), [m.heap.dep m.verS], m)
  | .values =>
    let m' := ensureKeys m (akeys m.data)
    (.entries m'.data, m.heap.dep m.verS :: m'.ks.map (fun p => m'.heap.dep p.2), m')
  | .size => (.num m.data.length, [m.heap.dep m.sizeS], m)

/-- The writes of a `SvelteMap`: `set(k, v)` (sec-sveltemap-set), `delete(k)`
    (sec-sveltemap-delete) and `clear()` (sec-sveltemap-clear). The flag `bump` resolves the
    implementation-defined choice of `set`: whether [[VersionSource]] is incremented in step 8.b,
    and in step 7 when the key is already a key of the map. -/
inductive Write (K V : Type) where
  | set (k : K) (v : V) (bump : Bool)
  | delete (k : K)
  | clear

/-- IsStrictlyEqual(previous, value) in step 8 of `set` (sec-sveltemap-set): `previous` is the
    value of the key (undefined, so not equal, if there is none). -/
def sameVal (seq : V → V → Bool) (data : List (K × V)) (k : K) (v : V) : Bool :=
  match alookup data k with
  | some p => seq p v
  | none => false

/-- The writes; `seq` is IsStrictlyEqual. CheckMutation is not modelled. -/
def write (seq : V → V → Bool) (m : St K V) : Write K V → St K V
  | .set k v bump =>
    let present := decide (k ∈ akeys m.data)
    let data := aset m.data k v
    match alookup m.ks k with
    | none =>
      let h := (m.heap.alloc 0).1.iset m.sizeS data.length
      let h := if present && !bump then h else incr h m.verS
      { m with data, ks := m.ks ++ [(k, (m.heap.alloc 0).2)], heap := h }
    | some s =>
      if sameVal seq m.data k v then { m with data }
      else
        let h := incr m.heap s
        { m with data, heap := if bump then incr h m.verS else h }
  | .delete k =>
    let deleted := decide (k ∈ akeys m.data)
    let data := aerase m.data k
    let ksh : List (K × Nat) × Heap Int := match alookup m.ks k with
      | some s => (aerase m.ks k, m.heap.iset s (-1))
      | none => (m.ks, m.heap)
    { m with data, ks := ksh.1,
             heap := if deleted then incr (ksh.2.iset m.sizeS data.length) m.verS else ksh.2 }
  | .clear =>
    if m.data = [] then m
    else
      { m with data := [], ks := [],
               heap := incr (isetAll (m.heap.iset m.sizeS 0) (m.ks.map Prod.snd) (-1)) m.verS }

/-- An operation on the map. -/
inductive Op (K V : Type) where
  | read (r : Read K)
  | write (w : Write K V)

/-- The state after an operation. -/
def step (seq : V → V → Bool) (m : St K V) : Op K V → St K V
  | .read r => (read m r).2.2
  | .write w => write seq m w

/-- The state after a sequence of operations. -/
def run (seq : V → V → Bool) (m : St K V) : List (Op K V) → St K V
  | [] => m
  | o :: os => run seq (step seq m o) os

/-- The invariant of a `SvelteMap`: [[MapData]] has distinct keys; every key of [[KeySources]] is
    a key of [[MapData]] (sec-sveltemap); the sources are allocated and pairwise distinct; the
    size source holds the number of entries; a key source holds a counter (not negative). -/
structure Inv (m : St K V) : Prop where
  nodup : (akeys m.data).Nodup
  ksNodup : (akeys m.ks).Nodup
  ksSub : ∀ k s, alookup m.ks k = some s → k ∈ akeys m.data
  verA : m.verS < m.heap.next
  sizeA : m.sizeS < m.heap.next
  ksA : ∀ k s, alookup m.ks k = some s → s < m.heap.next
  vs : m.verS ≠ m.sizeS
  ksV : ∀ k s, alookup m.ks k = some s → s ≠ m.verS ∧ s ≠ m.sizeS
  inj : ∀ k k' s, alookup m.ks k = some s → alookup m.ks k' = some s → k = k'
  sizeVal : m.heap.val m.sizeS = m.data.length
  keyNonneg : ∀ k s, alookup m.ks k = some s → 0 ≤ m.heap.val s

end SMap
end SvelteStdlib
