/-
  Annex D (SvelteStdlib): `SvelteSet` (sec-svelteset). Its sources behave as those of a
  `SvelteMap` whose values are all `undefined`: [[ValueSources]] are the key sources, `has`
  reads the value source of a present element and [[VersionSource]] otherwise
  (sec-svelteset-has), the whole-set reads read [[VersionSource]] (sec-svelteset-values,
  sec-svelteset-read-methods) and `size` reads [[SizeSource]] (sec-svelteset-size); `add`
  (sec-svelteset-add), `delete` (sec-svelteset-delete) and `clear` (sec-svelteset-clear) write
  the same sources as `set`, `delete` and `clear` of a map. The one difference (`add` of a new
  element does not create its value source) is listed in sec-annex-d-stdlib-simplifications.
-/
import SvelteStdlib.MapReq

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace SSet

open SMap

variable {K : Type} [DecidableEq K]

/-- A `SvelteSet` in the client variant (sec-svelteset): a map from the elements to `undefined`. -/
abbrev St (K : Type) := SMap.St K Unit

/-- SameValueZero of two `undefined` values. -/
def useq : Unit → Unit → Bool := fun _ _ => true

/-- `new SvelteSet(iterable)` (sec-svelteset-constructor) for a list of elements. -/
def create (l : List K) : St K := SMap.create (l.map (fun k => (k, ())))

/-- The reads: `has(v)` (sec-svelteset-has), the whole-set reads `values()`, `keys()`,
    `entries()`, iteration and the methods of sec-svelteset-read-methods (they read
    [[VersionSource]]), and `size` (sec-svelteset-size). -/
inductive Read (K : Type) where
  | has (k : K)
  | values
  | size

/-- The map read with the same Get operations. -/
def Read.toMap : Read K → SMap.Read K
  | .has k => .has k
  | .values => .keys
  | .size => .size

/-- A read of the set. -/
def read (m : St K) (r : Read K) : SMap.Res K Unit × List Dep × St K := SMap.read m r.toMap

/-- The writes: `add(v)` (sec-svelteset-add), `delete(v)` (sec-svelteset-delete), `clear()`
    (sec-svelteset-clear). -/
inductive Write (K : Type) where
  | add (k : K)
  | delete (k : K)
  | clear

/-- The map write with the same InternalSet and IncrementSource operations: `add` of an element
    writes [[SizeSource]] and increments [[VersionSource]] only when it is new (step 4). -/
def Write.toMap : Write K → SMap.Write K Unit
  | .add k => .set k () false
  | .delete k => .delete k
  | .clear => .clear

/-- A write to the set. -/
def write (m : St K) (w : Write K) : St K := SMap.write useq m w.toMap

/-- The elements of the set ([[SetData]]). -/
def elems (m : St K) : List K := akeys m.data

/-- lib.reactivity.set.has-present: a reaction that called `has(v)` while `v` was an element is
    notified when `v` is deleted and when the set is cleared, and is not notified when another
    element is added or deleted. -/
theorem has_present (m : St K) (hi : Inv m) (k : K) (hk : k ∈ elems m) :
    (∀ j, j ≠ k → Valid (write (read m (.has k)).2.2 (.add j)).heap (read m (.has k)).2.1 ∧
      Valid (write (read m (.has k)).2.2 (.delete j)).heap (read m (.has k)).2.1) ∧
    Notified (write (read m (.has k)).2.2 (.delete k)).heap (read m (.has k)).2.1 ∧
    Notified (write (read m (.has k)).2.2 .clear).heap (read m (.has k)).2.1 := by
  refine ⟨fun j hj => get_present_isolated useq m hi (.has k) k (Or.inr rfl) hk j hj () false, ?_⟩
  have := get_present_notified useq m hi (.has k) k (Or.inr rfl) hk () false
  exact ⟨this.2.1, this.2.2⟩

/-- lib.reactivity.set.has-absent: a reaction that called `has(v)` while `v` was not an element
    is notified when an element is added. -/
theorem has_absent (m : St K) (hi : Inv m) (k : K) (hk : k ∉ elems m) (j : K) (hj : j ∉ elems m) :
    Notified (write (read m (.has k)).2.2 (.add j)).heap (read m (.has k)).2.1 :=
  get_absent_notified useq m hi (.has k) k (Or.inr rfl) hk j hj () false

/-- lib.reactivity.set.iterate and lib.reactivity.set.size: a reaction that iterated the set or
    read `size` is notified when an element is added, when an element is deleted, and when a
    non-empty set is cleared. -/
theorem whole_notified (m : St K) (hi : Inv m) (r : Read K) (hr : r = .values ∨ r = .size) (k : K) :
    (k ∉ elems m → Notified (write (read m r).2.2 (.add k)).heap (read m r).2.1) ∧
    (k ∈ elems m → Notified (write (read m r).2.2 (.delete k)).heap (read m r).2.1) ∧
    (elems m ≠ [] → Notified (write (read m r).2.2 .clear).heap (read m r).2.1) := by
  have hr' : r.toMap = .keys ∨ r.toMap = .values ∨ r.toMap = .size := by
    rcases hr with h | h <;> subst h <;> simp [Read.toMap]
  have := SMap.whole_notified useq m hi r.toMap hr' k () false
  refine ⟨this.1, this.2.1, fun h => this.2.2.1 ?_⟩
  intro e; apply h; simp [elems, e, akeys]

/-- `add(v)` of an element changes the version of no allocated source. -/
theorem add_present_ver (m : St K) (hi : Inv m) (k : K) (hk : k ∈ akeys m.data) (i : Nat) (hn : i < m.heap.next) :
    (write m (.add k)).heap.ver i = m.heap.ver i := by
  have hin : i ≠ m.heap.next := Nat.ne_of_lt hn
  have hsn : m.sizeS ≠ m.heap.next := Nat.ne_of_lt hi.sizeA
  simp only [write, Write.toMap, SMap.write]
  split
  · have hl := length_aset_mem m.data () hk
    have hsz := hi.sizeVal
    simp [hk, hl, hsz, hin, hsn]
  · rename_i s _
    obtain ⟨p, hp⟩ := alookup_isSome.mpr hk
    have : sameVal useq m.data k () = true := by simp [sameVal, hp, useq]
    simp [this]

/-- The sources that a read of a set records are allocated. -/
theorem read_deps_alloc (m : St K) (hi : Inv m) (r : Read K) :
    ∀ d ∈ (read m r).2.1, d.src < (read m r).2.2.heap.next := by
  have hf := facts_read useq m hi r.toMap
  have hi' := read_inv m hi r.toMap
  intro d hd
  cases r with
  | has k =>
    simp only [Read.toMap, Facts] at hf
    rcases hf with ⟨s, n, h1, h2, _⟩ | ⟨n, h1, _, _⟩
    · simp only [read, Read.toMap] at hd; rw [h1] at hd; simp at hd; subst hd; exact hi'.ksA k s h2
    · simp only [read, Read.toMap] at hd; rw [h1] at hd; simp at hd; subst hd; exact hi'.verA
  | values =>
    simp only [Read.toMap, Facts] at hf
    obtain ⟨n, h1, _⟩ := hf
    simp only [read, Read.toMap] at hd; rw [h1] at hd; simp at hd; subst hd; exact hi'.verA
  | size =>
    simp only [Read.toMap, Facts] at hf
    obtain ⟨n, h1, _⟩ := hf
    simp only [read, Read.toMap] at hd; rw [h1] at hd; simp at hd; subst hd; exact hi'.sizeA

/-- lib.reactivity.set.add-present: `add(v)` where `v` is already an element notifies no
    reaction, whatever it read. -/
theorem add_present (m : St K) (hi : Inv m) (r : Read K) (k : K) (hk : k ∈ elems m) :
    Valid (write (read m r).2.2 (.add k)).heap (read m r).2.1 := by
  have hv := read_valid m hi r.toMap
  have hi' := read_inv m hi r.toMap
  have hda : ∀ d ∈ (SMap.read m r.toMap).2.1, d.src < (SMap.read m r.toMap).2.2.heap.next := read_deps_alloc m hi r
  have hk' : k ∈ akeys (SMap.read m r.toMap).2.2.data := by rw [(read_props m r.toMap).1]; exact hk
  show Valid (write (SMap.read m r.toMap).2.2 (.add k)).heap (SMap.read m r.toMap).2.1
  intro d hd
  rw [add_present_ver _ hi' k hk' d.src (hda d hd)]
  exact hv d hd

/-- lib.reactivity.set.delete-absent: `delete(v)` where `v` is not an element, and `clear()` of
    an empty set, change nothing. -/
theorem delete_absent_clear_empty (m : St K) (hi : Inv m) (k : K) :
    (k ∉ elems m → write m (.delete k) = m) ∧ (elems m = [] → write m .clear = m) := by
  have := SMap.delete_absent_clear_empty useq m hi k
  refine ⟨this.1, fun h => this.2 ?_⟩
  cases e : m.data with
  | nil => rfl
  | cons a l => simp [elems, akeys, e] at h

end SSet
end SvelteStdlib
