/-
  Annex D (SvelteStdlib, area "ext"): the server variants of `SvelteSet` and `SvelteDate`
  (lib.reactivity.variants.server-builtins), and the iterator objects that `values()`, `keys()`,
  `entries()` and `[Symbol.iterator]()` of `SvelteSet` return (sec-svelteset-values,
  sec-svelteset-keys, sec-svelteset-entries, sec-svelteset-iterator), on the models of
  SvelteStdlib/SetReq.lean, SvelteStdlib/FullMap.lean and SvelteStdlib/Date.lean.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-ext).

  The built-in `Set` and its iterators are ECMA-262 (Set objects, CreateSetIterator), an external
  standard: their algorithms on [[SetData]] are transcribed here as the server variant, and the
  host's `Date` stays the oracle of `Date.lean`.
-/
import SvelteStdlib.SetReq
import SvelteStdlib.FullMapProofs
import SvelteStdlib.Date

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace SSet
namespace Ext

open SMap

variable {K : Type} [DecidableEq K]

/-! ### The server variant of SvelteSet -/

/-- `Set.prototype.add` on the elements (ECMA-262): an element that is not present is appended. -/
def bAdd (l : List K) (k : K) : List K := if k ∈ l then l else l ++ [k]

/-- The built-in writing methods of `Set.prototype` on the elements in insertion order: the server
    variant, in which `SvelteSet` behaves as `Set` (lib.reactivity.variants.server-builtins). -/
def bWrite (l : List K) : Write K → List K
  | .add k => bAdd l k
  | .delete k => l.filter (· ≠ k)
  | .clear => []

/-- The result of a built-in reading method of `Set.prototype`: `has`, the elements in insertion
    order (`values()`, `keys()`, `entries()`, iteration, after draining the iterator right away), and
    `size`. -/
def bRead (l : List K) : Read K → SMap.Res K Unit
  | .has k => .bool (decide (k ∈ l))
  | .values => .keys l
  | .size => .num l.length

/-- An operation on a set. -/
inductive SOp (K : Type) where
  | read (r : Read K)
  | write (w : Write K)

/-- The map operation with the same steps (sec-svelteset). -/
def SOp.toMap : SOp K → SMap.Op K Unit
  | .read r => .read r.toMap
  | .write w => .write w.toMap

/-- The server variant of a sequence of operations: the results of the reads. -/
def serverRun : List K → List (SOp K) → List (SMap.Res K Unit)
  | _, [] => []
  | l, .read r :: os => bRead l r :: serverRun l os
  | l, .write w :: os => serverRun (bWrite l w) os

theorem akeys_aerase (d : List (K × Unit)) (k : K) : akeys (aerase d k) = (akeys d).filter (· ≠ k) := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨j, b⟩ := p
    by_cases h : j = k
    · simp only [akeys] at ih ⊢; simp [aerase, h, ih]
    · simp only [akeys] at ih ⊢; simp [aerase, h, ih]

theorem builtin_toMap (d : List (K × Unit)) (r : Read K) :
    SMap.builtin r.toMap d = bRead (akeys d) r := by
  cases r <;> simp [SMap.builtin, Read.toMap, bRead, akeys]

theorem builtinWrite_toMap (d : List (K × Unit)) (w : Write K) :
    akeys (builtinWrite d w.toMap) = bWrite (akeys d) w := by
  cases w with
  | add k =>
    simp only [Write.toMap, builtinWrite, bWrite, bAdd]
    split
    · rename_i h; exact akeys_aset_mem d () h
    · rename_i h; exact akeys_aset_not_mem d () h
  | delete k => simp only [Write.toMap, builtinWrite, bWrite]; exact akeys_aerase d k
  | clear => rfl

theorem serverRun_toMap (d : List (K × Unit)) (os : List (SOp K)) :
    SMap.serverRun d (os.map SOp.toMap) = serverRun (akeys d) os := by
  induction os generalizing d with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | read r => simp only [List.map, SOp.toMap, SMap.serverRun, serverRun, ih, builtin_toMap]
    | write w =>
      simp only [List.map, SOp.toMap, SMap.serverRun, serverRun]
      rw [ih, builtinWrite_toMap]

/-- lib.reactivity.variants.server-builtins with lib.reactivity.builtins.subclass, for `SvelteSet`:
    for any sequence of reads and writes, the reads of the client variant return what the server
    variant, the built-in `Set`, returns for the same sequence on the same elements. -/
theorem set_client_server_agree (m : St K) (hi : Inv m) (os : List (SOp K)) :
    SMap.clientRun useq m (os.map SOp.toMap) = serverRun (elems m) os := by
  rw [SMap.client_server_agree useq m hi, serverRun_toMap]; rfl

/-! ### Iterator objects (ECMA-262 CreateSetIterator over [[SetData]]) -/

/-- [[SetData]] as ECMA-262 has it: a list whose deleted elements are replaced by ~empty~
    (`none`); `Set.prototype.delete` and `clear` replace elements, `add` appends. -/
abbrev SD (K : Type) := List (Option K)

/-- The elements of [[SetData]], in order. -/
def compact (s : SD K) : List K := s.filterMap id

/-- `Set.prototype.add`, `delete` and `clear` on [[SetData]] (ECMA-262). -/
def sdWrite (s : SD K) : Write K → SD K
  | .add k => if k ∈ compact s then s else s ++ [some k]
  | .delete k => s.map fun x => if x = some k then none else x
  | .clear => s.map fun _ => none

/-- A Set iterator (ECMA-262 CreateSetIterator): the index of its closure, and whether its
    generator has returned. -/
structure It where
  idx : Nat
  done : Bool

/-- The iterator returned by `values()` (sec-svelteset-values step 4): a new built-in iterator
    over [[SetData]]. -/
def It.new : It := ⟨0, false⟩

/-- `%SetIteratorPrototype%.next()` (ECMA-262 CreateSetIterator, step 2 of its closure): from the
    index, the first element that is not ~empty~ is yielded and the index moves past it; when the
    end of [[SetData]] (as it is now) is reached, the generator returns, and every later call
    returns done. -/
def nextAux (s : SD K) : Nat → Nat → Option K × Nat
  | 0, i => (none, i)
  | f + 1, i =>
    match s[i]? with
    | none => (none, i)
    | some none => nextAux s f (i + 1)
    | some (some k) => (some k, i + 1)

def next (s : SD K) (it : It) : Option K × It :=
  if it.done then (none, it)
  else
    let r := nextAux s (s.length - it.idx) it.idx
    match r.1 with
    | none => (none, ⟨r.2, true⟩)
    | some k => (some k, ⟨r.2, false⟩)

/-- The elements that the iterator yields from now on if it is drained right away. -/
def remaining (s : SD K) (it : It) : List K := if it.done then [] else compact (s.drop it.idx)

theorem nextAux_spec (s : SD K) (f i : Nat) (hf : s.length - i ≤ f) :
    match (nextAux s f i).1 with
    | none => compact (s.drop i) = [] ∧ (nextAux s f i).2 ≥ i
    | some k => compact (s.drop i) = k :: compact (s.drop (nextAux s f i).2) ∧ (nextAux s f i).2 > i := by
  induction f generalizing i with
  | zero =>
    simp only [nextAux]
    have : s.length ≤ i := by omega
    simp [compact, List.drop_eq_nil_of_le this]
  | succ f ih =>
    simp only [nextAux]
    cases h : s[i]? with
    | none =>
      have : s.length ≤ i := by
        rcases Nat.lt_or_ge i s.length with hl | hl
        · simp [List.getElem?_eq_getElem hl] at h
        · exact hl
      simp [compact, List.drop_eq_nil_of_le this]
    | some x =>
      have hl : i < s.length := by
        rcases Nat.lt_or_ge i s.length with hl | hl
        · exact hl
        · simp [List.getElem?_eq_none hl] at h
      have hd : s.drop i = x :: s.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hl]; simp [List.getElem?_eq_getElem hl] at h; rw [h]
      cases x with
      | none =>
        have := ih (i + 1) (by omega)
        simp only at this ⊢
        split at this
        · rw [hd]; simp [compact] at this ⊢; exact ⟨this.1, by omega⟩
        · rw [hd]; simp [compact] at this ⊢; exact ⟨this.1, by omega⟩
      | some k => simp [hd, compact]

/-- A drained iterator: the elements yielded by `n` calls of `next` with no write in between. -/
def drain (s : SD K) : Nat → It → List K
  | 0, _ => []
  | n + 1, it =>
    match next s it with
    | (none, _) => []
    | (some k, it') => k :: drain s n it'

theorem next_remaining (s : SD K) (it : It) :
    match next s it with
    | (none, it') => remaining s it = [] ∧ it'.done = true ∨ (it.done = true ∧ it' = it)
    | (some k, it') => remaining s it = k :: remaining s it' := by
  unfold next remaining
  by_cases hd : it.done = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ite_false]
    have := nextAux_spec s (s.length - it.idx) it.idx (Nat.le_refl _)
    revert this
    generalize nextAux s (s.length - it.idx) it.idx = r
    intro this
    rcases r with ⟨o, j⟩
    cases o with
    | none => simp only at this ⊢; left; exact ⟨this.1, trivial⟩
    | some k => simp only at this ⊢; exact this.1

/-- ECMA-262 CreateSetIterator, as seen from `SvelteSet.prototype.values()`: an iterator drained
    with no write in between yields the elements of the set in insertion order, that is what the
    read `values` returns (`bRead`). -/
theorem drain_all (s : SD K) (it : It) (n : Nat) (hn : (remaining s it).length < n) :
    drain s n it = remaining s it := by
  induction n generalizing it with
  | zero => omega
  | succ n ih =>
    have h := next_remaining s it
    simp only [drain]
    revert h
    generalize next s it = r
    rcases r with ⟨o, it'⟩
    cases o with
    | none =>
      intro h; simp only at h ⊢
      rcases h with ⟨h, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · simp [remaining, h1]
    | some k =>
      intro h; simp only at h ⊢
      rw [h] at hn ⊢
      rw [ih it' (by simp at hn; omega)]

theorem compact_drop_append (s t : SD K) (i : Nat) (hi : i ≤ s.length) :
    compact ((s ++ t).drop i) = compact (s.drop i) ++ compact t := by
  simp [compact, List.drop_append_of_le_length hi]

theorem compact_map_del (s : SD K) (k : K) :
    compact (s.map fun x => if x = some k then none else x) = (compact s).filter (· ≠ k) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | none => simp [compact] at ih ⊢; exact ih
    | some j =>
      by_cases h : j = k
      · subst h; simp [compact] at ih ⊢; exact ih
      · simp [compact, h] at ih ⊢; exact ih

theorem drop_map {α β : Type} (f : α → β) (l : List α) (i : Nat) : (l.map f).drop i = (l.drop i).map f := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.map_cons, List.drop_succ_cons]; exact ih i

/-- An iterator whose index is within [[SetData]] (every iterator is: `next` moves the index at most
    to the length, and writes never shorten [[SetData]]). -/
def ItOk (s : SD K) (it : It) : Prop := it.idx ≤ s.length

/-- ECMA-262 Set iterators are live (`values()` of sec-svelteset-values returns the built-in
    iterator, step 4): a write between two calls of `next` changes what the iterator yields from
    then on exactly as it changes the set: a new element is yielded at the end, a deleted element is
    no longer yielded, and after `clear()` nothing is yielded; an iterator that has returned
    yields nothing more. -/
theorem remaining_write (s : SD K) (it : It) (hok : ItOk s it) (w : Write K) :
    remaining (sdWrite s w) it =
      if it.done then []
      else match w with
        | .add k => if k ∈ compact s then remaining s it else remaining s it ++ [k]
        | .delete k => (remaining s it).filter (· ≠ k)
        | .clear => [] := by
  unfold remaining
  by_cases hd : it.done = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ite_false]
    cases w with
    | add k =>
      simp only [sdWrite]
      split
      · rfl
      · rw [compact_drop_append _ _ _ hok]; simp [compact]
    | delete k =>
      simp only [sdWrite]; rw [drop_map, compact_map_del]
    | clear =>
      simp only [sdWrite]; simp [compact]
      intro a ha; obtain ⟨_, _, h⟩ := List.mem_map.mp (List.mem_of_mem_drop ha); exact h.symm

theorem next_ok (s : SD K) (it : It) (hok : ItOk s it) : ItOk s (next s it).2 := by
  unfold next ItOk
  by_cases hd : it.done = true
  · simp [hd]; exact hok
  · simp only [hd, Bool.false_eq_true, ite_false]
    have key : ∀ f i, i ≤ s.length → (nextAux s f i).2 ≤ s.length := by
      intro f
      induction f with
      | zero => intro i hi; simpa [nextAux] using hi
      | succ f ih =>
        intro i hi
        simp only [nextAux]
        cases h : s[i]? with
        | none => simpa using hi
        | some x =>
          have hl : i < s.length := by
            rcases Nat.lt_or_ge i s.length with hl | hl
            · exact hl
            · simp [List.getElem?_eq_none hl] at h
          cases x with
          | none => exact ih (i + 1) hl
          | some k => simp; omega
    have := key (s.length - it.idx) it.idx hok
    split <;> simpa using this

theorem write_ok (s : SD K) (it : It) (hok : ItOk s it) (w : Write K) : ItOk (sdWrite s w) it := by
  unfold ItOk at *
  cases w with
  | add k =>
    simp only [sdWrite]; split
    · exact hok
    · simp only [List.length_append, List.length_singleton]; omega
  | delete k => simp only [sdWrite, List.length_map]; exact hok
  | clear => simp only [sdWrite, List.length_map]; exact hok

/-- [[SetData]] with ~empty~ elements refines the elements of the model of `SetReq.lean`: its
    writes act on the elements as the built-in writes (`bWrite`), which are those of the client
    variant (`builtinWrite_toMap`, `SMap.write_data`). -/
theorem compact_write (s : SD K) (w : Write K) : compact (sdWrite s w) = bWrite (compact s) w := by
  cases w with
  | add k =>
    simp only [sdWrite, bWrite, bAdd]
    split
    · rfl
    · simp [compact]
  | delete k => simp only [sdWrite, bWrite]; exact compact_map_del s k
  | clear => simp only [sdWrite, bWrite]; induction s <;> simp_all [compact]

/-- The iterator of a client `SvelteSet` (sec-svelteset-values) is the built-in iterator over the
    same [[SetData]], which the client and the server variant write alike (`compact_write` with
    `SMap.write_data`): for every sequence of writes, the client's elements are those of the server
    [[SetData]]. -/
theorem client_setdata (m : St K) (s : SD K) (hs : compact s = elems m) (w : Write K) :
    compact (sdWrite s w) = elems (write m w) := by
  rw [compact_write, hs]
  simp only [elems, write]
  rw [SMap.write_data, builtinWrite_toMap]

/-- lib.reactivity.set.iterate with sec-svelteset-values: `values()` reads [[VersionSource]] once,
    when it is called (step 3), and the reads of `next` read no source; so a reaction that only
    iterated is notified by the writes that change the set (`whole_notified`), whether it iterated
    before or after them, and a fresh iterator drained right away yields the elements of the set. -/
theorem values_iterator (m : St K) (hi : Inv m) (s : SD K) (hs : compact s = elems m) (n : Nat)
    (hn : (elems m).length < n) :
    drain s n It.new = elems m ∧ (read m .values).1 = .keys (elems m) := by
  refine ⟨?_, ?_⟩
  · have : remaining s It.new = elems m := by simp [remaining, It.new, hs]
    rw [drain_all s It.new n (by rw [this]; exact hn), this]
  · simp only [read, Read.toMap]
    rw [SMap.read_builtin m hi]; rfl

end Ext
end SSet

/-! ### The server variant of SvelteDate -/

namespace SDate
namespace Ext

variable {T R M : Type} [DecidableEq M]

/-- The server variant of a sequence of operations on a date (lib.reactivity.variants.server-builtins):
    a built-in `Date`, whose writing methods leave the time value given and whose reading method
    `m` returns the host's result on the current time value. Returns the results of the reads. -/
def serverRun (O : Oracle T R M) : T → List (Op T M) → List R
  | _, [] => []
  | _, .write t' :: os => serverRun O t' os
  | t, .read m :: os => O.res m t :: serverRun O t os

/-- The client variant: the results of the reading methods called without arguments
    (sec-sveltedate-reading). -/
def clientRun (O : Oracle T R M) : St T R M → List (Op T M) → List R
  | _, [] => []
  | σ, .write t' :: os => clientRun O (write O σ t') os
  | σ, .read m :: os => (readNo O σ m).1 :: clientRun O (readNo O σ m).2.2 os

/-- Two lists related pointwise. -/
inductive Pw {α : Type} (P : α → α → Prop) : List α → List α → Prop where
  | nil : Pw P [] []
  | cons {a b : α} {l l' : List α} : P a b → Pw P l l' → Pw P (a :: l) (b :: l')

/-- A value returned by the client is the host's result or IsStrictlyEqual to it. -/
def Agree (O : Oracle T R M) (a b : R) : Prop := a = b ∨ O.seqR a b = true

/-- lib.reactivity.variants.server-builtins with lib.reactivity.builtins.subclass, for
    `SvelteDate`: when IsStrictlyEqual on time values implies identity (time values are integral
    Numbers or NaN, never -0), for any sequence of writing methods and reading methods called
    without arguments, every read of the client variant returns the result of the server variant,
    the built-in `Date`, or a value IsStrictlyEqual to it (UpdateDerived keeps an old value that is
    StrictEquals to the new one, sec-reactivity-equality). -/
theorem date_client_server_agree (O : Oracle T R M) (hT : ∀ a b, O.seqT a b = true → a = b)
    (σ : St T R M) (hg : Good O σ) (os : List (Op T M)) :
    Pw (Agree O) (clientRun O σ os) (serverRun O σ.time os) := by
  induction os generalizing σ with
  | nil => exact .nil
  | cons o os ih =>
    cases o with
    | write t' =>
      simp only [clientRun, serverRun]
      have e : (write O σ t').time = t' := by unfold write; split <;> rfl
      have := ih (write O σ t') (good_write O hT σ t' hg)
      rwa [e] at this
    | read m =>
      simp only [clientRun, serverRun]
      have g2 := good_refresh O σ m hg
      have ⟨hcell, hseen⟩ := refresh_cell O σ m
      have h := (g2.2 m _ hcell).2 (by rw [refresh_tver]; exact hseen)
      rw [refresh_time] at h
      refine .cons h ?_
      have e : (readNo O σ m).2.2.time = σ.time := refresh_time O σ m
      have := ih (readNo O σ m).2.2 g2
      rwa [e] at this

end Ext
end SDate
end SvelteStdlib
