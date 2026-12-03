/-
  Annex D.10 (SvelteStdlib), area "r20": `getAll`, `forEach`, `keys`, `values`, `entries` and
  iteration of `SvelteURLSearchParams` over the heap model of `ELIntURL.lean`
  (sec-svelteurlsearchparams-reading, sec-annex-d-stdlib-r20).

  The heap of `ELIntURL.lean` is extended with the iterator objects that `keys()`, `values()`,
  `entries()` and `[Symbol.iterator]()` return (`IHeap`). The operations of `ELIntURL.lean` run on
  the heap unchanged (`IOp.base`), so every theorem of that file and of `R20URL.lean` applies.
  `[Symbol.iterator]` is Invoke(params, "entries") (sec-svelteurlsearchparams-reading), so on a
  built-in `URLSearchParams` it calls the built-in `entries` and does not throw, while `keys`,
  `values`, `entries`, `getAll` and `forEach` of `SvelteURLSearchParams.prototype` throw there
  (step 2, RequireInternalSlot). The iterators are those of Web IDL
  ([Web IDL, default iterator objects](https://webidl.spec.whatwg.org/#es-default-iterator-object),
  an external standard, transcribed): an iterator has a target, a kind and an index, and `next()`
  reads the current list of the target at the index, so it sees the writes made after its
  creation and is not done for ever once it returned done.

  Main theorems, for every program from the empty heap: `next_follows_url` (an iterator over the
  `searchParams` of a `SvelteURL` yields the pairs of the query of the current URL record, after
  any setters and writing methods), `iter_drain` (without writes, the iterator yields the list
  and then done; `keys()` the names, `values()` the values), `iter_after_done` (an iterator that
  returned done yields a pair appended afterwards), `sym_iter` (the brand behaviour of
  `[Symbol.iterator]`), `brand_read_ext` (`getAll`, `forEach`, `keys`, `values`, `entries` on an
  object without [[VersionSource]] throw a TypeError and change nothing; on the `searchParams` of
  a `SvelteURL` they read the query of its URL record).

  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-r20).
-/
import SvelteStdlib.R20URL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace R20Iter

open FullURL ELIntURL R20URL

variable {U : Type}

/-- The kind of an iterator (Web IDL default iterator objects): `keys()`, `values()` or
    `entries()` (and `[Symbol.iterator]()`, which is `entries()`, sec-svelteurlsearchparams-reading). -/
inductive IKind where
  | keys
  | values
  | entries
  deriving DecidableEq, Repr

/-- An iterator object: its target (an index of the heap), its kind and its index. -/
structure Iter where
  obj : Nat
  kind : IKind
  idx : Nat

/-- The heap of `ELIntURL.lean` with the iterator objects (sec-annex-d-stdlib-r20). -/
structure IHeap (U : Type) where
  base : ELIntURL.Heap U
  iters : List Iter

def IHeap.empty : IHeap U := ⟨ELIntURL.Heap.empty, []⟩

/-- An operation (sec-svelteurlsearchparams-reading): an operation of `ELIntURL.lean`, the
    methods `getAll(name)`, `forEach(callback)` (with a callback that writes nothing), `keys()`,
    `values()`, `entries()` and `[Symbol.iterator]()` of `SvelteURLSearchParams.prototype` with
    the object at index `i` as this value, and `next()` of an iterator. -/
inductive IOp where
  | base (o : HOp)
  | getAll (i : Nat) (n : String)
  | forEach (i : Nat)
  | iter (i : Nat) (k : IKind)
  | symIter (i : Nat)
  | next (t : Nat)

/-- What an operation returns: a result of `ELIntURL.lean`, the list of `getAll`, the pairs that
    `forEach` passes to its callback, a new iterator, a key or value, a pair, the done result of
    `next()`, or a thrown TypeError. -/
inductive IRes where
  | base (r : ELIntURL.Res)
  | strs (l : List String)
  | pairs (l : PList)
  | iter (t : Nat)
  | str (s : String)
  | pair (p : String × String)
  | done
  | typeError
  deriving DecidableEq

/-- The list read by the reading methods of `SvelteURLSearchParams.prototype` on the object at
    index `i` (sec-svelteurlsearchparams-reading steps 2 to 4): the list of a `searchParams` object
    (held with its `SvelteURL` in this model) or of a standalone `SvelteURLSearchParams`; none for
    an object without [[VersionSource]]. -/
def slist (h : ELIntURL.Heap U) (i : Nat) : Option PList :=
  match h.objs[i]? with
  | some (.params j) => match h.objs[j]? with
    | some (.surl σ) => some σ.list
    | _ => none
  | some (.sparams σ) => some σ.list
  | _ => none

/-- The list of any object that has one: those of `slist`, and that of a built-in
    `URLSearchParams` (the target of the built-in `entries`). -/
def blist (h : ELIntURL.Heap U) (i : Nat) : Option PList :=
  match h.objs[i]? with
  | some (.bparams L) => some L
  | _ => slist h i

/-- The value of an iteration result for a pair and a kind (Web IDL: the key, the value, or the
    pair). -/
def item (k : IKind) (p : String × String) : IRes :=
  match k with
  | .keys => .str p.1
  | .values => .str p.2
  | .entries => .pair p

variable (O : FullURL.Oracle U) (P : Parser U) (u0 : U)

/-- One operation (sec-svelteurlsearchparams-reading, sec-annex-d-stdlib-r20):

  * the operations of `ELIntURL.lean` on the heap;
  * `getAll`, `forEach`, `keys`, `values`, `entries`: steps 2 to 4 (RequireInternalSlot, then the
    built-in method on the list);
  * `[Symbol.iterator]`: Invoke(params, "entries"): Svelte's `entries` on an object with
    [[VersionSource]], the built-in `entries` on a built-in `URLSearchParams`, and a TypeError on
    a `URL`, a `SvelteURL` and another object (none of them has a method `entries`);
  * `next()` (Web IDL default iterator objects): the pair at the index of the current list of the
    target, and the index moves on, or done when the index is past the end. -/
def istep (h : IHeap U) : IOp → IHeap U × IRes
  | .base o => let r := hstep O P u0 h.base o; ({ h with base := r.1 }, .base r.2)
  | .getAll i n => match slist h.base i with
    | some L => (h, .strs (pGetAll L n))
    | none => (h, .typeError)
  | .forEach i => match slist h.base i with
    | some L => (h, .pairs L)
    | none => (h, .typeError)
  | .iter i k => match slist h.base i with
    | some _ => ({ h with iters := h.iters ++ [⟨i, k, 0⟩] }, .iter h.iters.length)
    | none => (h, .typeError)
  | .symIter i => match blist h.base i with
    | some _ => ({ h with iters := h.iters ++ [⟨i, .entries, 0⟩] }, .iter h.iters.length)
    | none => (h, .typeError)
  | .next t => match h.iters[t]? with
    | none => (h, .typeError)
    | some it => match blist h.base it.obj with
      | none => (h, .typeError)
      | some L => match L[it.idx]? with
        | some p => ({ h with iters := h.iters.set t { it with idx := it.idx + 1 } }, item it.kind p)
        | none => (h, .done)

/-- Run a program; returns the final heap and the results. -/
def irun : IHeap U → List IOp → IHeap U × List IRes
  | h, [] => (h, [])
  | h, o :: os =>
    let r := istep O P u0 h o
    let r' := irun r.1 os
    (r'.1, r.2 :: r'.2)

/-! ## The invariant -/

/-- The invariant of a reachable heap: that of `ELIntURL.lean` for the objects, and every iterator
    has a target with a list. -/
structure IInv (h : IHeap U) : Prop where
  base : HInv O h.base
  iters : ∀ it ∈ h.iters, (blist h.base it.obj).isSome

theorem slist_keeps {h h' : ELIntURL.Heap U} (hk : Keeps h h') (i : Nat) (hs : (slist h i).isSome) :
    (slist h' i).isSome := by
  unfold slist at hs ⊢
  split at hs
  · next j h0 =>
    split at hs
    · next σ h1 =>
      obtain ⟨o', ho', he⟩ := hk i _ h0
      simp only [Same] at he; subst he
      obtain ⟨o1, ho1, σ', rfl, _⟩ := hk j _ h1
      simp [ho', ho1]
    · simp at hs
  · next σ h0 =>
    obtain ⟨o', ho', σ', rfl, _⟩ := hk i _ h0
    simp [ho']
  · simp at hs

theorem blist_keeps {h h' : ELIntURL.Heap U} (hk : Keeps h h') (i : Nat) (hs : (blist h i).isSome) :
    (blist h' i).isSome := by
  unfold blist at hs ⊢
  split at hs
  · next L h0 =>
    obtain ⟨o', ho', he⟩ := hk i _ h0
    simp only [Same] at he; subst he
    simp [ho']
  · have hs' := slist_keeps hk i hs
    split
    · simp
    · exact hs'

theorem slist_blist (h : ELIntURL.Heap U) (i : Nat) (L : PList) (hs : slist h i = some L) :
    blist h i = some L := by
  unfold blist
  split
  · next L' h0 => simp [slist, h0] at hs
  · exact hs

theorem istep_inv (hl : Laws O) (hrp : Reparse O P) (h : IHeap U) (hi : IInv O h) (op : IOp) :
    IInv O (istep O P u0 h op).1 := by
  cases op with
  | base o =>
    refine ⟨hstep_inv O P u0 hl hrp h.base hi.base o, fun it hit => ?_⟩
    exact blist_keeps (hstep_keeps O P u0 h.base hi.base.cons o) it.obj (hi.iters it hit)
  | getAll i n => simp only [istep]; split <;> exact hi
  | forEach i => simp only [istep]; split <;> exact hi
  | iter i k =>
    simp only [istep]
    split
    · next L hL =>
      refine ⟨hi.base, fun it hit => ?_⟩
      rcases List.mem_append.mp hit with h1 | h1
      · exact hi.iters it h1
      · simp at h1; subst h1; simp [slist_blist _ _ _ hL]
    · exact hi
  | symIter i =>
    simp only [istep]
    split
    · next L hL =>
      refine ⟨hi.base, fun it hit => ?_⟩
      rcases List.mem_append.mp hit with h1 | h1
      · exact hi.iters it h1
      · simp at h1; subst h1; simp [hL]
    · exact hi
  | next t =>
    simp only [istep]
    split
    · exact hi
    · next it hit =>
      split
      · exact hi
      · next L hL =>
        split
        · refine ⟨hi.base, fun it' hit' => ?_⟩
          rcases List.mem_or_eq_of_mem_set hit' with h1 | h1
          · exact hi.iters it' h1
          · subst h1; simp [hL]
        · exact hi

theorem irun_inv (hl : Laws O) (hrp : Reparse O P) :
    ∀ (os : List IOp) (h : IHeap U), IInv O h → IInv O (irun O P u0 h os).1
  | [], _, hi => hi
  | o :: os, h, hi => irun_inv hl hrp os _ (istep_inv O P u0 hl hrp h hi o)

theorem iinv_empty : IInv O (IHeap.empty : IHeap U) :=
  ⟨hinv_empty O, fun _ h => by simp [IHeap.empty] at h⟩

/-- The invariant holds in every heap that a program reaches from the empty heap. -/
theorem iheap_inv (hl : Laws O) (hrp : Reparse O P) (os : List IOp) :
    IInv O (irun O P u0 IHeap.empty os).1 :=
  irun_inv O P u0 hl hrp os _ (iinv_empty O)

/-! ## Reading methods -/

/-- **The other reading methods** (sec-svelteurlsearchparams-reading steps 2 to 4,
    lib.reactivity.url.search-params-identity). In every reachable heap, `getAll`, `forEach`,
    `keys`, `values` and `entries` of `SvelteURLSearchParams.prototype`:

  * called on an object without [[VersionSource]] (a built-in `URLSearchParams`, a `URL`, a
    `SvelteURL`, another object) throw a TypeError and change nothing;
  * called on the `searchParams` object of a `SvelteURL`, read the list of the query of the current
    URL record of that `SvelteURL` (`getAll` returns its values for the name, `forEach` passes its
    pairs). -/
theorem brand_read_ext (hl : Laws O) (hrp : Reparse O P) (os : List IOp) (i : Nat) (n : String)
    (k : IKind) :
    let h := (irun O P u0 IHeap.empty os).1
    (slist h.base i = none →
      istep O P u0 h (.getAll i n) = (h, .typeError) ∧ istep O P u0 h (.forEach i) = (h, .typeError) ∧
      istep O P u0 h (.iter i k) = (h, .typeError)) ∧
    (∀ j, h.base.objs[i]? = some (.params j) →
      ∃ σ, h.base.objs[j]? = some (.surl σ) ∧
        istep O P u0 h (.getAll i n) = (h, .strs (pGetAll (O.params σ.url) n)) ∧
        istep O P u0 h (.forEach i) = (h, .pairs (O.params σ.url))) := by
  intro h
  have hi : HInv O h.base := (iheap_inv O P u0 hl hrp os).base
  refine ⟨fun hn => ?_, fun j hj => ?_⟩
  · simp [istep, hn]
  · obtain ⟨_, σ, hσ⟩ := hi.params i j hj
    obtain ⟨hs, hlk, _⟩ := hi.surl j σ hσ
    have hsl : slist h.base i = some (O.params σ.url) := by
      simp only [slist, hj, hσ]; rw [hs.params hlk]
    exact ⟨σ, hσ, by simp [istep, hsl], by simp [istep, hsl]⟩

/-! ## Iterators -/

/-- **Iterators follow the URL** (sec-svelteurlsearchparams-reading, sec-svelteurlsearchparams-replace
    step 5, lib.reactivity.url.search-params-identity). In every reachable heap, `next()` of an
    iterator over the `searchParams` object of a `SvelteURL` returns the entry at its index of the
    list of the query of the current URL record of that `SvelteURL`, or done past its end: whatever
    setters (`search`, `href`) and writing methods ran since the iterator was created, it reads
    the list as it is now (ReplaceParams replaces the list of the same object). -/
theorem next_follows_url (hl : Laws O) (hrp : Reparse O P) (os : List IOp) (t : Nat) (it : Iter)
    (j : Nat) :
    let h := (irun O P u0 IHeap.empty os).1
    h.iters[t]? = some it → h.base.objs[it.obj]? = some (.params j) →
      ∃ σ, h.base.objs[j]? = some (.surl σ) ∧
        (istep O P u0 h (.next t)).2 =
          match (O.params σ.url)[it.idx]? with
          | some p => item it.kind p
          | none => .done := by
  intro h hit hj
  have hi : HInv O h.base := (iheap_inv O P u0 hl hrp os).base
  obtain ⟨_, σ, hσ⟩ := hi.params it.obj j hj
  obtain ⟨hs, hlk, _⟩ := hi.surl j σ hσ
  have hb : blist h.base it.obj = some (O.params σ.url) := by
    simp only [blist, slist, hj, hσ]; rw [hs.params hlk]
  refine ⟨σ, hσ, ?_⟩
  simp only [istep, hit, hb]
  split <;> rfl

/-- `n` calls of `next()` on iterator `t` with nothing in between. -/
def nexts (t : Nat) (n : Nat) : List IOp := List.replicate n (.next t)

theorem drain_aux (h : IHeap U) (t : Nat) (it : Iter) (L : PList) (hit : h.iters[t]? = some it)
    (hb : blist h.base it.obj = some L) :
    ∀ (m : Nat), it.idx + m = L.length →
      (irun O P u0 h (nexts t (m + 1))).2 = (L.drop it.idx).map (item it.kind) ++ [.done]
  | 0, hm => by
    have : L[it.idx]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp [nexts, irun, istep, hit, hb, this]
    omega
  | m + 1, hm => by
    have hlt : it.idx < L.length := by omega
    have hp : L[it.idx]? = some L[it.idx] := List.getElem?_eq_getElem hlt
    have hit' : (h.iters.set t { it with idx := it.idx + 1 })[t]? = some { it with idx := it.idx + 1 } := by
      rw [List.getElem?_set_self (getElem?_lt hit)]
    have ih := drain_aux { h with iters := h.iters.set t { it with idx := it.idx + 1 } } t
      { it with idx := it.idx + 1 } L hit' hb m (by simp; omega)
    simp only [nexts] at ih
    have hs : istep O P u0 h (.next t) =
        ({ h with iters := h.iters.set t { it with idx := it.idx + 1 } }, item it.kind L[it.idx]) := by
      simp only [istep, hit, hb, hp]
    show (irun O P u0 h (.next t :: nexts t (m + 1))).2 = _
    simp only [irun]
    rw [hs]
    simp only [nexts]
    rw [ih, List.drop_eq_getElem_cons hlt]
    simp only [List.map_cons, List.cons_append]

/-- **Iteration without writes** (sec-svelteurlsearchparams-reading, Web IDL default iterator
    objects). In every reachable heap, `keys()`, `values()` or `entries()` (or
    `[Symbol.iterator]()`) on an object with [[VersionSource]] returns a new iterator, and `n + 1`
    calls of `next()` on it, where `n` is the number of pairs, return the names, the values or the
    pairs of the list in order, then done. -/
theorem iter_drain (os : List IOp) (i : Nat) (k : IKind) (L : PList)
    (hL : slist (irun O P u0 IHeap.empty os).1.base i = some L) :
    let h := (irun O P u0 IHeap.empty os).1
    let r := istep O P u0 h (.iter i k)
    r.2 = .iter h.iters.length ∧
    (irun O P u0 r.1 (nexts h.iters.length (L.length + 1))).2 = L.map (item k) ++ [.done] := by
  intro h r
  have hL' : slist h.base i = some L := hL
  have hr : r = ({ h with iters := h.iters ++ [⟨i, k, 0⟩] }, .iter h.iters.length) := by
    simp only [r, istep, hL']
  refine ⟨by rw [hr], ?_⟩
  rw [hr]
  have hit : (h.iters ++ [⟨i, k, 0⟩])[h.iters.length]? = some ⟨i, k, 0⟩ := by simp
  have := drain_aux O P u0 { h with iters := h.iters ++ [⟨i, k, 0⟩] } h.iters.length ⟨i, k, 0⟩ L hit
    (slist_blist _ _ _ hL') L.length (by simp)
  simpa using this

/-- After `append`, the list of the object ends with the pair (sec-svelteurlsearchparams-append
    steps 4 and 5: UpdateURL does not change the list, `updateURL_pv_list`). -/
theorem slist_append (h : ELIntURL.Heap U) (i : Nat) (L : PList) (hL : slist h i = some L)
    (n v : String) :
    slist (hstep O P u0 h (.pmethod i (.append n v))).1 i = some (L ++ [(n, v)]) := by
  unfold slist at hL
  split at hL
  · next j hj =>
    split at hL
    · next σ hσ =>
      cases hL
      have hne : j ≠ i := by
        intro e; subst e; rw [hj] at hσ; cases hσ
      simp only [hstep, hj, hσ]
      simp only [slist, List.getElem?_set_ne hne, hj, List.getElem?_set_self (getElem?_lt hσ)]
      simp [pStep, bump, (updateURL_pv_list O _).2]
    · cases hL
  · next σ hσ =>
    cases hL
    simp only [hstep, hσ]
    simp only [slist, List.getElem?_set_self (getElem?_lt hσ)]
    simp [pStep, bump, (updateURL_pv_list O _).2]
  · cases hL

/-- **An iterator is not done for ever** (Web IDL default iterator objects, `next()` steps 6 to
    9, sec-svelteurlsearchparams-append). In every reachable heap, an iterator over an object
    with [[VersionSource]] whose index is the length of the list (it returned every pair, and
    `next()` now returns done) returns, after `append(name, value)` on that object, the appended
    pair (its name, its value, or the pair, by its kind). An iterator whose index is past the end
    (pairs were removed after it read them) stays done. -/
theorem iter_after_done (hl : Laws O) (hrp : Reparse O P) (os : List IOp) (t : Nat) (it : Iter)
    (L : PList) (n v : String) :
    let h := (irun O P u0 IHeap.empty os).1
    h.iters[t]? = some it → slist h.base it.obj = some L →
    (istep O P u0 h (.next t)).2 = (if it.idx < L.length then (istep O P u0 h (.next t)).2 else .done) ∧
    (istep O P u0 (istep O P u0 h (.base (.pmethod it.obj (.append n v)))).1 (.next t)).2 =
      (if it.idx = L.length then item it.kind (n, v)
       else if L.length < it.idx then .done else (istep O P u0 h (.next t)).2) := by
  intro h hit hL
  have hi : IInv O h := iheap_inv O P u0 hl hrp os
  have hb := slist_blist _ _ _ hL
  have hb' := slist_blist _ _ _ (slist_append O P u0 h.base it.obj L hL n v)
  have h1 : (istep O P u0 h (.next t)).2 =
      match L[it.idx]? with | some p => item it.kind p | none => .done := by
    simp only [istep, hit, hb]; split <;> rfl
  have h2 : (istep O P u0 (istep O P u0 h (.base (.pmethod it.obj (.append n v)))).1 (.next t)).2 =
      match (L ++ [(n, v)])[it.idx]? with | some p => item it.kind p | none => .done := by
    simp only [istep, hit, hb']; split <;> rfl
  refine ⟨?_, ?_⟩
  · split
    · rfl
    · next hn => rw [h1, List.getElem?_eq_none_iff.mpr (by omega)]
  · rw [h2, h1]
    by_cases e : it.idx = L.length
    · simp [e, List.getElem?_append_right]
    · simp only [e, ↓reduceIte]
      by_cases g : L.length < it.idx
      · simp only [g, ↓reduceIte]
        rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]
      · simp only [g, ↓reduceIte]
        have hlt : it.idx < L.length := by omega
        rw [List.getElem?_append_left hlt]

/-- **`[Symbol.iterator]` is Invoke(params, "entries")** (sec-svelteurlsearchparams-reading). In
    every reachable heap, `SvelteURLSearchParams.prototype[Symbol.iterator]` called on:

  * an object with [[VersionSource]] does what `entries()` does;
  * a built-in `URLSearchParams` does not throw: it returns an iterator over its list (the built-in
    `entries`), although `entries()` of `SvelteURLSearchParams.prototype` throws there;
  * an object without a list (a `URL`, a `SvelteURL`, another object) throws a TypeError and
    changes nothing. -/
theorem sym_iter (os : List IOp) (i : Nat) :
    let h := (irun O P u0 IHeap.empty os).1
    ((slist h.base i).isSome → istep O P u0 h (.symIter i) = istep O P u0 h (.iter i .entries)) ∧
    (∀ L, h.base.objs[i]? = some (.bparams L) →
      istep O P u0 h (.symIter i) = ({ h with iters := h.iters ++ [⟨i, .entries, 0⟩] }, .iter h.iters.length) ∧
      istep O P u0 h (.iter i .entries) = (h, .typeError)) ∧
    (blist h.base i = none → istep O P u0 h (.symIter i) = (h, .typeError)) := by
  intro h
  refine ⟨fun hs => ?_, fun L hL => ?_, fun hn => by simp [istep, hn]⟩
  · obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hs
    simp [istep, hL, slist_blist _ _ _ hL]
  · have hs : slist h.base i = none := by simp [slist, hL]
    have hb : blist h.base i = some L := by simp [blist, hL]
    exact ⟨by simp [istep, hb], by simp [istep, hs]⟩

end R20Iter
end SvelteStdlib
