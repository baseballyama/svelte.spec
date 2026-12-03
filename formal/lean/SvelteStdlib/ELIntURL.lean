/-
  Annex D.10 (SvelteStdlib), area "el-int": the constructors and the brand checks of `SvelteURL`
  and `SvelteURLSearchParams` (sec-svelteurl-constructor, sec-svelteurl-getters,
  sec-svelteurl-setters, sec-svelteurlsearchparams-constructor, sec-svelteurlsearchparams-reading,
  sec-svelteurlsearchparams-writing),
  over a heap of objects (sec-annex-d-stdlib-el-int).

  `FullURL.lean` models one `SvelteURL` with its `searchParams` (`St`). Here a program creates any
  number of objects: built-in `URL` objects, `SvelteURL` objects (`new SvelteURL(url, base)` with a
  String or an object as url), standalone `SvelteURLSearchParams`, and calls the getters, setters
  and writing methods of the prototypes with any object as the this value (as
  `Reflect.apply(Object.getOwnPropertyDescriptor(SvelteURL.prototype, 'pathname').get, obj, [])`
  does). The constructor is modelled step by step, with ConstructingURL: step 3 parses the `href`
  of the record of step 2 again, and step 6 constructs the `searchParams` object, whose step 4
  links it to ConstructingURL. The reading methods of `SvelteURLSearchParams.prototype`, calls
  without `new`, and built-in `URLSearchParams` objects (whose ToString is their serialization)
  are part of the programs. The URL Standard stays an oracle (`FullURL.Oracle`, `Laws`, the parser
  `parse` and `Reparse`), never an axiom.

  Main theorems, for every program from the empty heap (`hrun`), under the hypothesis `Reparse` of
  the URL Standard (the serialization of a URL record parses to a record with the same
  components): `heap_inv` (ConstructingURL is null between operations; every `SvelteURL`
  satisfies `Sync`: its component sources hold the built-in getters and its list is the list of
  its query; its `searchParams` object is the object created with it and no other object is linked
  to it; every `SvelteURLSearchParams` that a program constructs is unlinked); `brand_get` and
  `brand_read` (a getter of `SvelteURL.prototype` or a reading method of
  `SvelteURLSearchParams.prototype` called on an object without the internal slot throws a
  TypeError, and on the right object returns the URL Standard's value, for `url.searchParams` the
  value on the query of the URL record); `foreign_stable` (no program changes a built-in `URL`, a
  built-in `URLSearchParams` or another object through these prototypes); `ctor_copy` and
  `copy_independent` (`new SvelteURL(x)` of a `SvelteURL` has its components, and keeps them
  whatever a later program does to `x`). `brand_set`, `brand_write` and `ctor_errors` unfold one
  step of `hstep`.

  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-el-int).
-/
import SvelteStdlib.FullURLProofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace ELIntURL

open FullURL

variable {U : Type}

/-- An object of the heap (sec-annex-d-stdlib-el-int): a built-in `URL`; a `SvelteURL`, with the
    state of `FullURL.lean` (its URL record, its component sources and the list of its
    `searchParams`); the `searchParams` object of the `SvelteURL` at index `j`
    ([[URLObject]]); a `SvelteURLSearchParams` whose [[URLObject]] is null, with its list; a
    built-in `URLSearchParams` with its list; any other object, with the result of ToString of
    it (user code decides it, for example with its own `toString`). -/
inductive HObj (U : Type) where
  | url (u : U)
  | surl (σ : St U)
  | params (j : Nat)
  | sparams (σ : St U)
  | bparams (L : PList)
  | other (s : String)

/-- The heap and ConstructingURL (sec-svelteurl-constructor). -/
structure Heap (U : Type) where
  objs : List (HObj U)
  constructing : Option Nat

def Heap.empty : Heap U := { objs := [], constructing := none }

/-- The first argument of the constructor: a String, or an object of the heap, which the URL
    constructor converts with ToString (for a `URL` or a `SvelteURL`, its `href`). -/
inductive Arg where
  | str (s : String)
  | obj (i : Nat)

/-- The URL parser of the URL Standard, an oracle: the URL record of a String with an optional
    base, or none when it cannot be parsed. -/
structure Parser (U : Type) where
  parse : String → Option String → Option U

/-- A reading method of `SvelteURLSearchParams.prototype` (sec-svelteurlsearchparams-reading):
    `get(name)`, `has(name)`, `toString()` and the getter `size`. -/
inductive RMeth where
  | get (n : String)
  | has (n : String)
  | toString
  | size

/-- An operation of a program (sec-annex-d-stdlib-el-int). -/
inductive HOp where
  /-- `new SvelteURL(url, base)` (sec-svelteurl-constructor). -/
  | newURL (a : Arg) (base : Option String)
  /-- `SvelteURL(url, base)` without `new` (step 1). -/
  | callURL (a : Arg) (base : Option String)
  /-- `new URL(url, base)`. -/
  | newBuiltin (a : Arg) (base : Option String)
  /-- `new SvelteURLSearchParams(init)`, with the list that `new URLSearchParams(init)` creates
      (sec-svelteurlsearchparams-constructor). -/
  | newParams (L : PList)
  /-- `new URLSearchParams(init)`, the built-in, with the list it creates. -/
  | newBParams (L : PList)
  /-- `SvelteURLSearchParams(init)` without `new` (step 1 of
      sec-svelteurlsearchparams-constructor). -/
  | callParams (L : PList)
  /-- An object that is none of these, whose ToString is `s`. -/
  | newOther (s : String)
  /-- The getter of component `c` of `SvelteURL.prototype` with this value object `i`. -/
  | get (i : Nat) (c : Comp)
  /-- A setter of `SvelteURL.prototype` with this value object `i`. -/
  | set (i : Nat) (s : Setter) (v : String)
  /-- A writing method of `SvelteURLSearchParams.prototype` with this value object `i`. -/
  | pmethod (i : Nat) (p : POp)
  /-- A reading method of `SvelteURLSearchParams.prototype` with this value object `i`. -/
  | pread (i : Nat) (m : RMeth)

/-- What an operation returns: nothing, a String, null, a Boolean, a number, or a thrown
    TypeError. -/
inductive Res where
  | ok
  | val (s : String)
  | nul
  | bool (b : Bool)
  | num (n : Nat)
  | typeError
deriving DecidableEq, Repr

variable (O : FullURL.Oracle U) (P : Parser U) (u0 : U)

/-- ToString of the argument (the URL constructor, URL Standard): the String itself; the `href` of a
    `URL` or of a `SvelteURL` (its `toString`, sec-svelteurl-getters); the serialization of the
    list of a `URLSearchParams` or of a `SvelteURLSearchParams` (its `toString`,
    sec-svelteurlsearchparams-reading; for the `searchParams` object of a `SvelteURL`, the list is
    held by that `SvelteURL`); the String of another object. An index that names no object is not
    a program of JavaScript; it gives the empty String. -/
def argStr (h : Heap U) : Arg → String
  | .str s => s
  | .obj i => match h.objs[i]? with
    | some (.url u) => O.href u
    | some (.surl σ) => O.href σ.url
    | some (.params j) => match h.objs[j]? with
      | some (.surl σ) => O.ser σ.list
      | _ => ""
    | some (.sparams σ) => O.ser σ.list
    | some (.bparams L) => O.ser L
    | some (.other s) => s
    | none => ""

/-- Steps 2 to 6 of the SvelteURLSearchParams constructor (sec-svelteurlsearchparams-constructor)
    with the list `L`: a new object whose [[URLObject]] is ConstructingURL (step 4). A linked object
    becomes the list of the `SvelteURL` (whose own state holds the list in this model). -/
def newParamsCore (h : Heap U) (L : PList) : Heap U :=
  match h.constructing with
  | some j =>
    { h with objs := (h.objs.modify j fun (o : HObj U) => match o with
        | HObj.surl σ => HObj.surl { σ with list := L, linked := true }
        | o => o) ++ [HObj.params j] }
  | none => { h with objs := h.objs ++ [.sparams (createParams O u0 L)] }

/-- The SvelteURL constructor (sec-svelteurl-constructor): step 2 parses (a TypeError when the URL
    cannot be parsed, and nothing is created); step 3 constructs O as a `URL` from the parsed `URL`
    object, whose ToString is its `href`, so the URL Standard parses that String again without a
    base; step 4 creates the component sources from the built-in getters of O; step 5 sets
    ConstructingURL; step 6 constructs the `searchParams` object from the built-in `searchParams`
    of the parsed URL (of step 2); step 7 sets ConstructingURL to null. -/
def newURL (h : Heap U) (a : Arg) (base : Option String) : Heap U × Res :=
  match P.parse (argStr O h a) base with
  | none => (h, .typeError)
  | some parsed =>
    match P.parse (O.href parsed) none with
    | none => (h, .typeError)
    | some u =>
      let n := h.objs.length
      let h4 := { h with objs := h.objs ++ [HObj.surl { create O u with list := [], linked := false }] }
      let h5 := { h4 with constructing := some n }
      let h6 := newParamsCore O u0 h5 (O.params parsed)
      ({ h6 with constructing := none }, .ok)

/-- A reading method on a list (the built-in methods of `URLSearchParams.prototype`, URL
    Standard): the first value of the name or null, whether a pair has the name, the
    serialization, the number of pairs. -/
def readL (m : RMeth) (L : PList) : Res :=
  match m with
  | .get n => match L.lookup n with
    | some v => .val v
    | none => .nul
  | .has n => .bool (pHas L n none)
  | .toString => .val (O.ser L)
  | .size => .num L.length

/-- One operation (sec-annex-d-stdlib-el-int). The getters and setters perform
    RequireInternalSlot (step 2 of sec-svelteurl-getters, step 3 of sec-svelteurl-setters), and the
    reading and writing methods of `SvelteURLSearchParams.prototype` that of step 2 of
    sec-svelteurlsearchparams-reading and of each writing method ([[VersionSource]]: the
    `searchParams` of a `SvelteURL` and a standalone `SvelteURLSearchParams` have it). -/
def hstep (h : Heap U) : HOp → Heap U × Res
  | .newURL a base => newURL O P u0 h a base
  | .callURL _ _ => (h, .typeError)
  | .newBuiltin a base =>
    match P.parse (argStr O h a) base with
    | none => (h, .typeError)
    | some u => ({ h with objs := h.objs ++ [.url u] }, .ok)
  | .newParams L => (newParamsCore O u0 h L, .ok)
  | .newBParams L => ({ h with objs := h.objs ++ [.bparams L] }, .ok)
  | .callParams _ => (h, .typeError)
  | .newOther s => ({ h with objs := h.objs ++ [.other s] }, .ok)
  | .get i c =>
    match h.objs[i]? with
    | some (.surl σ) => (h, .val (σ.cs c).val)
    | _ => (h, .typeError)
  | .set i s v =>
    match h.objs[i]? with
    | some (.surl σ) => ({ h with objs := h.objs.set i (.surl (urlSet O σ s v)) }, .ok)
    | _ => (h, .typeError)
  | .pmethod i p =>
    match h.objs[i]? with
    | some (.params j) =>
      match h.objs[j]? with
      | some (.surl σ) => ({ h with objs := h.objs.set j (.surl (pStep O σ p)) }, .ok)
      | _ => (h, .typeError)
    | some (.sparams σ) => ({ h with objs := h.objs.set i (.sparams (pStep O σ p)) }, .ok)
    | _ => (h, .typeError)
  | .pread i m =>
    match h.objs[i]? with
    | some (.params j) =>
      match h.objs[j]? with
      | some (.surl σ) => (h, readL O m σ.list)
      | _ => (h, .typeError)
    | some (.sparams σ) => (h, readL O m σ.list)
    | _ => (h, .typeError)

/-- Run a program; returns the final heap and the results. -/
def hrun : Heap U → List HOp → Heap U × List Res
  | h, [] => (h, [])
  | h, o :: os =>
    let r := hstep O P u0 h o
    let r' := hrun r.1 os
    (r'.1, r.2 :: r'.2)

/-! ## The invariant of the heap -/

/-- The invariant of the heap between operations (sec-svelteurl-constructor,
    sec-svelteurlsearchparams-constructor, lib.reactivity.url.search-params-identity):

  * ConstructingURL is null;
  * every `SvelteURL` at index `j` satisfies `Sync` of `FullURL.lean` (its component sources hold
    the built-in getters of its URL record, and the list of its `searchParams` is the list of its
    query), is linked, and its `searchParams` object is at index `j + 1`;
  * every `searchParams` object at index `k` belongs to the `SvelteURL` at `k - 1`;
  * every `SvelteURLSearchParams` constructed by the program is unlinked and satisfies `Sync`. -/
structure HInv (h : Heap U) : Prop where
  cons : h.constructing = none
  surl : ∀ (j : Nat) (σ : St U), h.objs[j]? = some (HObj.surl σ) → Sync O σ ∧ σ.linked = true ∧
    h.objs[j + 1]? = some (HObj.params j)
  params : ∀ (k j : Nat), h.objs[k]? = some (HObj.params j) → k = j + 1 ∧ ∃ σ, h.objs[j]? = some (HObj.surl σ)
  sparams : ∀ (k : Nat) (σ : St U), h.objs[k]? = some (HObj.sparams σ) → σ.linked = false ∧ Sync O σ

theorem hinv_empty : HInv O (Heap.empty : Heap U) :=
  ⟨rfl, fun _ _ h => by simp [Heap.empty] at h, fun _ _ h => by simp [Heap.empty] at h,
    fun _ _ h => by simp [Heap.empty] at h⟩

theorem createParams_sync (L : PList) : Sync O (createParams O u0 L) :=
  ⟨rfl, fun _ => rfl, fun h => by simp [createParams] at h⟩

theorem getElem?_append_last {α : Type} (l : List α) (x : α) : (l ++ [x])[l.length]? = some x := by
  simp

theorem getElem?_append_lt {α : Type} (l : List α) (x : α) (k : Nat) (hk : k < l.length) :
    (l ++ [x])[k]? = l[k]? := by
  rw [List.getElem?_append_left hk]

theorem getElem?_append_cases {α : Type} (l : List α) (x : α) (k : Nat) (y : α)
    (h : (l ++ [x])[k]? = some y) : (k < l.length ∧ l[k]? = some y) ∨ (k = l.length ∧ y = x) := by
  by_cases hk : k < l.length
  · left; exact ⟨hk, by rw [← getElem?_append_lt l x k hk]; exact h⟩
  · right
    have hk' : k < l.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
    have : k = l.length := by omega
    subst this
    simp at h; exact ⟨rfl, h.symm⟩

theorem modify_last {α : Type} (l : List α) (x : α) (f : α → α) :
    (l ++ [x]).modify l.length f = l ++ [f x] := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem getElem?_lt {α : Type} {l : List α} {k : Nat} {y : α} (h : l[k]? = some y) : k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- The property of the URL Standard that step 3 of sec-svelteurl-constructor relies on (a
    hypothesis, never an axiom): the serialization of a URL record parses, without a base, to a
    record with the same components. -/
def Reparse : Prop := ∀ u, ∃ u', P.parse (O.href u) none = some u' ∧ ∀ c, O.get u' c = O.get u c

/-- `newURL` keeps the invariant. -/
theorem newURL_inv (hrp : Reparse O P) (h : Heap U) (hi : HInv O h) (a : Arg) (base : Option String) :
    HInv O (newURL O P u0 h a base).1 := by
  unfold newURL
  cases hp : P.parse (argStr O h a) base with
  | none => exact hi
  | some parsed =>
    simp only
    cases hq : P.parse (O.href parsed) none with
    | none => exact hi
    | some u =>
    obtain ⟨u', hu', hg⟩ := hrp parsed
    rw [hq] at hu'; cases hu'
    have hpar : O.params parsed = O.params u := by simp [Oracle.params, hg]
    simp only [newParamsCore, hpar]
    have hn : h.objs.length < (h.objs ++ [HObj.surl { create O u with list := [], linked := false }]).length := by
      simp
    -- the objects after the construction
    have hmod : (h.objs ++ [HObj.surl { create O u with list := [], linked := false }]).modify h.objs.length
        (fun o => match o with
          | .surl σ => .surl { σ with list := O.params u, linked := true }
          | o => o) = h.objs ++ [HObj.surl (create O u)] := by
      rw [modify_last]
      rfl
    simp only [hmod]
    obtain ⟨c0, s0, p0, sp0⟩ := hi
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro j σ hj
      rcases getElem?_append_cases _ _ j _ hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · rcases getElem?_append_cases _ _ j _ hj2 with ⟨hj3, hj4⟩ | ⟨hj3, hj4⟩
        · obtain ⟨a1, a2, a3⟩ := s0 j σ hj4
          refine ⟨a1, a2, ?_⟩
          have : j + 1 < h.objs.length := getElem?_lt a3
          rw [getElem?_append_lt _ _ _ (by simp; omega), getElem?_append_lt _ _ _ this]; exact a3
        · cases hj4
          subst hj3
          refine ⟨create_sync O u, rfl, ?_⟩
          simp
      · cases hj2
    · intro k j hk
      rcases getElem?_append_cases _ _ k _ hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
      · rcases getElem?_append_cases _ _ k _ hk2 with ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩
        · obtain ⟨e, σ, hσ⟩ := p0 k j hk4
          refine ⟨e, σ, ?_⟩
          rw [getElem?_append_lt _ _ _ (by simp; have := getElem?_lt hσ; omega),
            getElem?_append_lt _ _ _ (getElem?_lt hσ)]; exact hσ
        · cases hk4
      · cases hk2
        simp only [List.length_append, List.length_singleton] at hk1
        refine ⟨hk1, create O u, ?_⟩
        rw [getElem?_append_lt _ _ _ (by simp)]; simp
    · intro k σ hk
      rcases getElem?_append_cases _ _ k _ hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
      · rcases getElem?_append_cases _ _ k _ hk2 with ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩
        · exact sp0 k σ hk4
        · cases hk4
      · cases hk2

theorem hinv_append (h : Heap U) (hi : HInv O h) (o : HObj U)
    (ho1 : ∀ σ, o ≠ .surl σ) (ho2 : ∀ j, o ≠ .params j) (ho3 : ∀ σ, o ≠ .sparams σ) :
    HInv O { h with objs := h.objs ++ [o] } := by
  obtain ⟨c0, s0, p0, sp0⟩ := hi
  refine ⟨c0, ?_, ?_, ?_⟩
  · intro j σ hj
    rcases getElem?_append_cases _ _ j _ hj with ⟨_, hj2⟩ | ⟨_, hj2⟩
    · obtain ⟨a1, a2, a3⟩ := s0 j σ hj2
      exact ⟨a1, a2, by simp only; rw [getElem?_append_lt _ _ _ (getElem?_lt a3)]; exact a3⟩
    · exact absurd hj2.symm (ho1 σ)
  · intro k j hk
    rcases getElem?_append_cases _ _ k _ hk with ⟨_, hk2⟩ | ⟨_, hk2⟩
    · obtain ⟨e, σ, hσ⟩ := p0 k j hk2
      exact ⟨e, σ, by simp only; rw [getElem?_append_lt _ _ _ (getElem?_lt hσ)]; exact hσ⟩
    · exact absurd hk2.symm (ho2 j)
  · intro k σ hk
    rcases getElem?_append_cases _ _ k _ hk with ⟨_, hk2⟩ | ⟨_, hk2⟩
    · exact sp0 k σ hk2
    · exact absurd hk2.symm (ho3 σ)

theorem hstep_inv (hl : Laws O) (hrp : Reparse O P) (h : Heap U) (hi : HInv O h) (o : HOp) :
    HInv O (hstep O P u0 h o).1 := by
  cases o with
  | newURL a base => exact newURL_inv O P u0 hrp h hi a base
  | callURL => exact hi
  | callParams => exact hi
  | newBParams L => exact hinv_append O h hi _ (by simp) (by simp) (by simp)
  | newOther s => exact hinv_append O h hi _ (by simp) (by simp) (by simp)
  | pread i m => simp only [hstep]; split <;> (try split) <;> exact hi
  | newBuiltin a base =>
    simp only [hstep]
    cases hp : P.parse (argStr O h a) base with
    | none => exact hi
    | some u =>
      obtain ⟨c0, s0, p0, sp0⟩ := hi
      refine ⟨c0, ?_, ?_, ?_⟩
      · intro j σ hj
        rcases getElem?_append_cases _ _ j _ hj with ⟨_, hj2⟩ | ⟨_, hj2⟩
        · obtain ⟨a1, a2, a3⟩ := s0 j σ hj2
          exact ⟨a1, a2, by rw [getElem?_append_lt _ _ _ (getElem?_lt a3)]; exact a3⟩
        · cases hj2
      · intro k j hk
        rcases getElem?_append_cases _ _ k _ hk with ⟨_, hk2⟩ | ⟨_, hk2⟩
        · obtain ⟨e, σ, hσ⟩ := p0 k j hk2
          exact ⟨e, σ, by rw [getElem?_append_lt _ _ _ (getElem?_lt hσ)]; exact hσ⟩
        · cases hk2
      · intro k σ hk
        rcases getElem?_append_cases _ _ k _ hk with ⟨_, hk2⟩ | ⟨_, hk2⟩
        · exact sp0 k σ hk2
        · cases hk2
  | newParams L =>
    obtain ⟨c0, s0, p0, sp0⟩ := hi
    simp only [hstep, newParamsCore, c0]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro j σ hj
      rcases getElem?_append_cases _ _ j _ hj with ⟨_, hj2⟩ | ⟨_, hj2⟩
      · obtain ⟨a1, a2, a3⟩ := s0 j σ hj2
        exact ⟨a1, a2, by rw [getElem?_append_lt _ _ _ (getElem?_lt a3)]; exact a3⟩
      · cases hj2
    · intro k j hk
      rcases getElem?_append_cases _ _ k _ hk with ⟨_, hk2⟩ | ⟨_, hk2⟩
      · obtain ⟨e, σ, hσ⟩ := p0 k j hk2
        exact ⟨e, σ, by rw [getElem?_append_lt _ _ _ (getElem?_lt hσ)]; exact hσ⟩
      · cases hk2
    · intro k σ hk
      rcases getElem?_append_cases _ _ k _ hk with ⟨_, hk2⟩ | ⟨_, hk2⟩
      · exact sp0 k σ hk2
      · cases hk2
        exact ⟨rfl, createParams_sync O u0 L⟩
  | get i c =>
    simp only [hstep]; split <;> exact hi
  | set i s v =>
    simp only [hstep]
    split
    · rename_i σ hσ
      obtain ⟨c0, s0, p0, sp0⟩ := hi
      have hlt := getElem?_lt hσ
      refine ⟨c0, ?_, ?_, ?_⟩
      · intro j σ' hj
        by_cases e : j = i
        · subst e
          rw [List.getElem?_set_self hlt] at hj
          cases hj
          obtain ⟨a1, a2, a3⟩ := s0 j σ hσ
          refine ⟨urlSet_sync O hl σ a1 s v, ?_, ?_⟩
          · have := (urlSet_le O σ s v)
            unfold urlSet; dsimp only
            split
            · rw [(replaceParams_flags O _ _).1]; exact a2
            · exact a2
          · rw [List.getElem?_set_ne (by omega)]; exact a3
        · rw [List.getElem?_set_ne (Ne.symm e)] at hj
          obtain ⟨a1, a2, a3⟩ := s0 j σ' hj
          refine ⟨a1, a2, ?_⟩
          by_cases e2 : j + 1 = i
          · subst e2; rw [hσ] at a3; cases a3
          · rw [List.getElem?_set_ne (Ne.symm e2)]; exact a3
      · intro k j hk
        by_cases e : k = i
        · subst e; rw [List.getElem?_set_self hlt] at hk; cases hk
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk
          obtain ⟨e1, σ', hσ'⟩ := p0 k j hk
          refine ⟨e1, ?_⟩
          by_cases e2 : j = i
          · subst e2; exact ⟨_, List.getElem?_set_self hlt⟩
          · exact ⟨σ', by rw [List.getElem?_set_ne (Ne.symm e2)]; exact hσ'⟩
      · intro k σ' hk
        by_cases e : k = i
        · subst e; rw [List.getElem?_set_self hlt] at hk; cases hk
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk; exact sp0 k σ' hk
    · exact hi
  | pmethod i p =>
    simp only [hstep]
    split
    · rename_i j hj
      split
      · rename_i σ hσ
        obtain ⟨c0, s0, p0, sp0⟩ := hi
        have hlt := getElem?_lt hσ
        refine ⟨c0, ?_, ?_, ?_⟩
        · intro k σ' hk
          by_cases e : k = j
          · subst e
            rw [List.getElem?_set_self hlt] at hk
            cases hk
            obtain ⟨a1, a2, a3⟩ := s0 k σ hσ
            refine ⟨pStep_sync O hl σ a1 p, ?_, ?_⟩
            · have hlk : ∀ σ0 : St U, (bump O σ0).linked = σ0.linked := by
                intro σ0
                unfold bump updateURL
                split
                · rfl
                · simp only [urlSet]; split <;> simp [replaceParams_flags]
              cases p <;> simp only [pStep] <;> (try split) <;> simp [hlk, a2]
            · rw [List.getElem?_set_ne (by omega)]; exact a3
          · rw [List.getElem?_set_ne (Ne.symm e)] at hk
            obtain ⟨a1, a2, a3⟩ := s0 k σ' hk
            refine ⟨a1, a2, ?_⟩
            by_cases e2 : k + 1 = j
            · subst e2; rw [hσ] at a3; cases a3
            · rw [List.getElem?_set_ne (Ne.symm e2)]; exact a3
        · intro k j' hk
          by_cases e : k = j
          · subst e; rw [List.getElem?_set_self hlt] at hk; cases hk
          · rw [List.getElem?_set_ne (Ne.symm e)] at hk
            obtain ⟨e1, σ', hσ'⟩ := p0 k j' hk
            refine ⟨e1, ?_⟩
            by_cases e2 : j' = j
            · subst e2; exact ⟨_, List.getElem?_set_self hlt⟩
            · exact ⟨σ', by rw [List.getElem?_set_ne (Ne.symm e2)]; exact hσ'⟩
        · intro k σ' hk
          by_cases e : k = j
          · subst e; rw [List.getElem?_set_self hlt] at hk; cases hk
          · rw [List.getElem?_set_ne (Ne.symm e)] at hk; exact sp0 k σ' hk
      · exact hi
    · rename_i σ hσ
      obtain ⟨c0, s0, p0, sp0⟩ := hi
      have hlt := getElem?_lt hσ
      refine ⟨c0, ?_, ?_, ?_⟩
      · intro k σ' hk
        by_cases e : k = i
        · subst e; rw [List.getElem?_set_self hlt] at hk; cases hk
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk
          obtain ⟨a1, a2, a3⟩ := s0 k σ' hk
          refine ⟨a1, a2, ?_⟩
          by_cases e2 : k + 1 = i
          · subst e2; rw [hσ] at a3; cases a3
          · rw [List.getElem?_set_ne (Ne.symm e2)]; exact a3
      · intro k j hk
        by_cases e : k = i
        · subst e; rw [List.getElem?_set_self hlt] at hk; cases hk
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk
          obtain ⟨e1, σ', hσ'⟩ := p0 k j hk
          refine ⟨e1, ?_⟩
          by_cases e2 : j = i
          · subst e2; rw [hσ] at hσ'; cases hσ'
          · exact ⟨σ', by rw [List.getElem?_set_ne (Ne.symm e2)]; exact hσ'⟩
      · intro k σ' hk
        by_cases e : k = i
        · subst e
          rw [List.getElem?_set_self hlt] at hk
          cases hk
          obtain ⟨a1, a2⟩ := sp0 _ σ hσ
          refine ⟨?_, pStep_sync O hl σ a2 p⟩
          have hlk : ∀ σ0 : St U, (bump O σ0).linked = σ0.linked := by
            intro σ0
            unfold bump updateURL
            split
            · rfl
            · simp only [urlSet]; split <;> simp [replaceParams_flags]
          cases p <;> simp only [pStep] <;> (try split) <;> simp [hlk, a1]
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk; exact sp0 k σ' hk
    · exact hi

theorem hrun_inv (hl : Laws O) (hrp : Reparse O P) :
    ∀ (os : List HOp) (h : Heap U), HInv O h → HInv O (hrun O P u0 h os).1
  | [], _, hi => hi
  | o :: os, h, hi => hrun_inv hl hrp os _ (hstep_inv O P u0 hl hrp h hi o)

/-- The invariant of every heap that a program reaches from the empty heap
    (sec-svelteurl-constructor, sec-svelteurlsearchparams-constructor,
    lib.reactivity.url.search-params-identity, lib.reactivity.url.component): ConstructingURL is
    null between operations; the `searchParams` object of every `SvelteURL` is the one created with
    it, and no other object is linked to it; the component sources of every `SvelteURL` hold the
    URL Standard's getters of its URL record and its list is the list of its query; and every
    `SvelteURLSearchParams` that the program constructs itself is unlinked, whatever the program
    did before (step 4 of sec-svelteurlsearchparams-constructor reads ConstructingURL, which only
    the SvelteURL constructor sets). -/
theorem heap_inv (hl : Laws O) (hrp : Reparse O P) (os : List HOp) :
    HInv O (hrun O P u0 Heap.empty os).1 :=
  hrun_inv O P u0 hl hrp os _ (hinv_empty O)

/-! ## Brand checks -/

/-- Step 2 of sec-svelteurl-getters (RequireInternalSlot) in every reachable heap: the getter of a
    component called on an object that is not a `SvelteURL` (a built-in `URL`, a
    `SvelteURLSearchParams`, any other object) throws a TypeError and changes nothing; on a
    `SvelteURL` it returns the URL Standard's getter of its current URL record. -/
theorem brand_get (hl : Laws O) (hrp : Reparse O P) (os : List HOp) (i : Nat) (c : Comp) :
    let h := (hrun O P u0 Heap.empty os).1
    (hstep O P u0 h (.get i c)).1 = h ∧
    ((∀ σ, h.objs[i]? ≠ some (.surl σ)) → (hstep O P u0 h (.get i c)).2 = .typeError) ∧
    (∀ σ, h.objs[i]? = some (.surl σ) → (hstep O P u0 h (.get i c)).2 = .val (O.get σ.url c)) := by
  intro h
  have hi := heap_inv O P u0 hl hrp os
  refine ⟨?_, fun hn => ?_, fun σ hσ => ?_⟩
  · simp only [hstep]; split <;> rfl
  · cases hx : h.objs[i]? with
    | none => simp [hstep, hx]
    | some o => cases o <;> simp_all [hstep]
  · simp only [hstep, hσ]
    rw [(hi.surl i σ hσ).1.comps c]

/-- Steps 3 and 5 of sec-svelteurl-setters, for one operation: a setter called on an object that is
    not a `SvelteURL` throws a TypeError before the built-in setter, so no object changes. This
    unfolds `hstep`; `foreign_stable` is the statement over whole programs. -/
theorem brand_set (os : List HOp) (i : Nat) (s : Setter) (v : String)
    (hn : ∀ σ, (hrun O P u0 Heap.empty os).1.objs[i]? ≠ some (.surl σ)) :
    hstep O P u0 (hrun O P u0 Heap.empty os).1 (.set i s v) =
      ((hrun O P u0 Heap.empty os).1, .typeError) := by
  cases hx : (hrun O P u0 Heap.empty os).1.objs[i]? with
  | none => simp [hstep, hx]
  | some o => cases o <;> simp_all [hstep]

/-- Step 2 of sec-svelteurlsearchparams-reading (RequireInternalSlot of [[VersionSource]]) in every
    reachable heap: a reading method of `SvelteURLSearchParams.prototype` called on an object
    without [[VersionSource]] (a built-in `URLSearchParams`, a `URL`, a `SvelteURL`, any other
    object) throws a TypeError, and every call changes nothing; on the `searchParams` object of a
    `SvelteURL` it returns the built-in method on the list of the query of the URL record of that
    `SvelteURL` (its list is always that list, `heap_inv`), and on a standalone
    `SvelteURLSearchParams` the built-in method on its list. -/
theorem brand_read (hl : Laws O) (hrp : Reparse O P) (os : List HOp) (i : Nat) (m : RMeth) :
    let h := (hrun O P u0 Heap.empty os).1
    (hstep O P u0 h (.pread i m)).1 = h ∧
    ((∀ j, h.objs[i]? ≠ some (.params j)) → (∀ σ, h.objs[i]? ≠ some (.sparams σ)) →
      (hstep O P u0 h (.pread i m)).2 = .typeError) ∧
    (∀ j, h.objs[i]? = some (.params j) →
      ∃ σ, h.objs[j]? = some (.surl σ) ∧ (hstep O P u0 h (.pread i m)).2 = readL O m (O.params σ.url)) ∧
    (∀ σ, h.objs[i]? = some (.sparams σ) → (hstep O P u0 h (.pread i m)).2 = readL O m σ.list) := by
  intro h
  have hi := heap_inv O P u0 hl hrp os
  refine ⟨?_, fun h1 h2 => ?_, fun j hj => ?_, fun σ hσ => ?_⟩
  · simp only [hstep]; split <;> (try split) <;> rfl
  · cases hx : h.objs[i]? with
    | none => simp [hstep, hx]
    | some o =>
      cases o with
      | params j => exact absurd hx (h1 j)
      | sparams σ => exact absurd hx (h2 σ)
      | _ => simp [hstep, hx]
  · obtain ⟨_, σ, hσ⟩ := hi.params i j hj
    obtain ⟨hs, hlk, _⟩ := hi.surl j σ hσ
    refine ⟨σ, hσ, ?_⟩
    have hσ' : h.objs[j]? = some (.surl σ) := hσ
    simp only [hstep, hj, hσ']
    rw [hs.params hlk]
  · simp only [hstep, hσ]

/-- The writing methods of `SvelteURLSearchParams.prototype` (step 2 of each,
    sec-svelteurlsearchparams-writing), for one operation: called on an object without
    [[VersionSource]], they throw a TypeError and change nothing. This unfolds `hstep`. -/
theorem brand_write (os : List HOp) (i : Nat) (p : POp)
    (h1 : ∀ j, (hrun O P u0 Heap.empty os).1.objs[i]? ≠ some (.params j))
    (h2 : ∀ σ, (hrun O P u0 Heap.empty os).1.objs[i]? ≠ some (.sparams σ)) :
    hstep O P u0 (hrun O P u0 Heap.empty os).1 (.pmethod i p) =
      ((hrun O P u0 Heap.empty os).1, .typeError) := by
  cases hx : (hrun O P u0 Heap.empty os).1.objs[i]? with
  | none => simp [hstep, hx]
  | some o =>
    cases o with
    | params j => exact absurd hx (h1 j)
    | sparams σ => exact absurd hx (h2 σ)
    | _ => simp [hstep, hx]

/-- Step 1 of sec-svelteurl-constructor and of sec-svelteurlsearchparams-constructor, and
    lib.reactivity.url.constructor, for one operation: calling `SvelteURL` or
    `SvelteURLSearchParams` without `new`, or `new SvelteURL` with a URL that cannot be parsed,
    throws a TypeError and creates no object. This unfolds `hstep`. -/
theorem ctor_errors (os : List HOp) (a : Arg) (base : Option String) (L : PList) :
    let h := (hrun O P u0 Heap.empty os).1
    hstep O P u0 h (.callURL a base) = (h, .typeError) ∧
    hstep O P u0 h (.callParams L) = (h, .typeError) ∧
    (P.parse (argStr O h a) base = none → hstep O P u0 h (.newURL a base) = (h, .typeError)) := by
  intro h
  refine ⟨rfl, rfl, fun hp => ?_⟩
  simp only [hstep, newURL, hp]

/-- lib.reactivity.url.constructor ("including a `URL` or `SvelteURL` object as url"): in every
    reachable heap, `new SvelteURL(x)` of a `SvelteURL` `x` creates a `SvelteURL` whose getters
    return the values of the getters of `x`: step 2 parses the `href` of `x` and step 3 parses the
    `href` of that record again, each giving the same components (`Reparse`, a hypothesis). -/
theorem ctor_copy (hl : Laws O) (hrp : Reparse O P) (os : List HOp) (a : Nat) (σ : St U)
    (ha : (hrun O P u0 Heap.empty os).1.objs[a]? = some (.surl σ)) (c : Comp) :
    let h := (hrun O P u0 Heap.empty os).1
    let h' := (hstep O P u0 h (.newURL (.obj a) none)).1
    (hstep O P u0 h' (.get h.objs.length c)).2 = (hstep O P u0 h (.get a c)).2 := by
  intro h h'
  obtain ⟨u1, hp1, hg1⟩ := hrp σ.url
  obtain ⟨u2, hp2, hg2⟩ := hrp u1
  have hpa : P.parse (argStr O h (.obj a)) none = some u1 := by
    simp only [argStr]; rw [ha]; exact hp1
  have hpar : O.params u1 = O.params u2 := by simp [Oracle.params, hg2]
  have hobj : h'.objs[h.objs.length]? = some (.surl (create O u2)) := by
    simp only [h', hstep, newURL, hpa, hp2, newParamsCore]
    rw [modify_last]
    simp [create, hpar]
  rw [(brand_get O P u0 hl hrp os a c).2.2 σ ha]
  simp only [hstep, hobj]
  rw [show ((create O u2).cs c).val = O.get u2 c from rfl, hg2 c, hg1 c]

/-! ## Whole programs -/

/-- An object that no method of `SvelteURL.prototype` or `SvelteURLSearchParams.prototype` can
    change: a built-in `URL`, a built-in `URLSearchParams`, any other object. -/
def Foreign : HObj U → Prop
  | .url _ => True
  | .bparams _ => True
  | .other _ => True
  | _ => False

theorem getElem?_modify_foreign (l : List (HObj U)) (j k : Nat) (f : HObj U → HObj U)
    (hf : ∀ o, Foreign o → f o = o) (o : HObj U) (ho : Foreign o) (hk : l[k]? = some o) :
    (l.modify j f)[k]? = some o := by
  rw [List.getElem?_modify]
  by_cases e : j = k
  · subst e; rw [hk]; simp [hf o ho]
  · simp [e, hk]

theorem hstep_foreign (h : Heap U) (op : HOp) (k : Nat) (o : HObj U) (ho : Foreign o)
    (hk : h.objs[k]? = some o) : (hstep O P u0 h op).1.objs[k]? = some o := by
  have hlt := getElem?_lt hk
  have happ : ∀ x : HObj U, (h.objs ++ [x])[k]? = some o := fun x => by
    rw [getElem?_append_lt _ _ _ hlt]; exact hk
  have hpc : ∀ (h1 : Heap U) (L : PList), h1.objs[k]? = some o → (newParamsCore O u0 h1 L).objs[k]? = some o := by
    intro h1 L h1k
    have hlt1 := getElem?_lt h1k
    unfold newParamsCore
    split
    · simp only
      rw [getElem?_append_lt _ _ _ (by simp; exact hlt1)]
      exact getElem?_modify_foreign _ _ _ _ (by intro o' ho'; cases o' <;> simp_all [Foreign]) o ho h1k
    · simp only; rw [getElem?_append_lt _ _ _ hlt1]; exact h1k
  cases op with
  | newURL a base =>
    simp only [hstep, newURL]
    split
    · exact hk
    · split
      · exact hk
      · exact hpc _ _ (happ _)
  | callURL => exact hk
  | newBuiltin a base => simp only [hstep]; split; exact hk; exact happ _
  | newParams L => exact hpc _ _ hk
  | newBParams L => exact happ _
  | callParams => exact hk
  | newOther s => exact happ _
  | get i c => simp only [hstep]; split <;> exact hk
  | set i s v =>
    simp only [hstep]
    split
    · rename_i σ hσ
      have hne : k ≠ i := by intro e; subst e; rw [hk] at hσ; cases hσ; exact ho
      simp only; rw [List.getElem?_set_ne (Ne.symm hne)]; exact hk
    · exact hk
  | pmethod i p =>
    simp only [hstep]
    cases hi1 : h.objs[i]? with
    | none => exact hk
    | some oi =>
      cases oi with
      | params j =>
        simp only
        cases hj : h.objs[j]? with
        | none => exact hk
        | some oj =>
          cases oj with
          | surl σ =>
            have hne : k ≠ j := by intro e; subst e; rw [hk] at hj; cases hj; exact ho
            simp only; rw [List.getElem?_set_ne (Ne.symm hne)]; exact hk
          | _ => exact hk
      | sparams σ =>
        have hne : k ≠ i := by intro e; subst e; rw [hk] at hi1; cases hi1; exact ho
        simp only; rw [List.getElem?_set_ne (Ne.symm hne)]; exact hk
      | _ => exact hk
  | pread i m => simp only [hstep]; split <;> (try split) <;> exact hk

theorem hrun_foreign (k : Nat) (o : HObj U) (ho : Foreign o) :
    ∀ (os : List HOp) (h : Heap U), h.objs[k]? = some o → (hrun O P u0 h os).1.objs[k]? = some o
  | [], _, hk => hk
  | op :: os, h, hk => hrun_foreign k o ho os _ (hstep_foreign O P u0 h op k o ho hk)

/-- The brand checks over whole programs (step 2 of sec-svelteurl-getters, step 3 of
    sec-svelteurl-setters, step 2 of the methods of sec-svelteurlsearchparams-reading and
    sec-svelteurlsearchparams-writing, step 4 of sec-svelteurlsearchparams-constructor): a built-in
    `URL`, a built-in `URLSearchParams` or any other object in a reachable heap stays the same
    object with the same state after every later program, whichever getters, setters and methods
    of `SvelteURL.prototype` and `SvelteURLSearchParams.prototype` it calls with it as the this
    value, and however many `SvelteURL` objects it constructs from it. -/
theorem foreign_stable (os1 os2 : List HOp) (k : Nat) (o : HObj U) (ho : Foreign o)
    (hk : (hrun O P u0 Heap.empty os1).1.objs[k]? = some o) :
    (hrun O P u0 (hrun O P u0 Heap.empty os1).1 os2).1.objs[k]? = some o :=
  hrun_foreign O P u0 k o ho os2 _ hk

/-- Whether an operation calls a setter on object `k` or a writing method on object `k + 1` (the
    `searchParams` object of a `SvelteURL` at `k`, `heap_inv`). -/
def Targets (k : Nat) : HOp → Prop
  | .set i _ _ => i = k
  | .pmethod i _ => i = k + 1
  | _ => False

theorem hstep_frame (h : Heap U) (hi : HInv O h) (op : HOp) (k : Nat) (σ : St U)
    (hk : h.objs[k]? = some (.surl σ)) (hn : ¬ Targets k op) :
    (hstep O P u0 h op).1.objs[k]? = some (.surl σ) := by
  have hlt := getElem?_lt hk
  have happ : ∀ x : HObj U, (h.objs ++ [x])[k]? = some (.surl σ) := fun x => by
    rw [getElem?_append_lt _ _ _ hlt]; exact hk
  cases op with
  | newURL a base =>
    simp only [hstep, newURL]
    split
    · exact hk
    · split
      · exact hk
      · simp only [newParamsCore]
        rw [getElem?_append_lt _ _ _ (by simp; omega), modify_last, getElem?_append_lt _ _ _ hlt]
        exact hk
  | callURL => exact hk
  | newBuiltin a base => simp only [hstep]; split; exact hk; exact happ _
  | newParams L =>
    simp only [hstep, newParamsCore, hi.cons]
    exact happ _
  | newBParams L => exact happ _
  | callParams => exact hk
  | newOther s => exact happ _
  | get i c => simp only [hstep]; split <;> exact hk
  | set i s v =>
    simp only [Targets] at hn
    simp only [hstep]
    split
    · simp only; rw [List.getElem?_set_ne hn]; exact hk
    · exact hk
  | pmethod i p =>
    simp only [Targets] at hn
    simp only [hstep]
    split
    · rename_i j hj
      split
      · have hne : j ≠ k := by
          intro e; subst e
          exact hn (hi.params i j hj).1
        simp only; rw [List.getElem?_set_ne hne]; exact hk
      · exact hk
    · rename_i σ' hσ'
      have hne : i ≠ k := by intro e; subst e; rw [hk] at hσ'; cases hσ'
      simp only; rw [List.getElem?_set_ne hne]; exact hk
    · exact hk
  | pread i m => simp only [hstep]; split <;> (try split) <;> exact hk

theorem hrun_frame (hl : Laws O) (hrp : Reparse O P) (k : Nat) (σ : St U) :
    ∀ (os : List HOp) (h : Heap U), HInv O h → h.objs[k]? = some (.surl σ) →
      (∀ op ∈ os, ¬ Targets k op) → (hrun O P u0 h os).1.objs[k]? = some (.surl σ)
  | [], _, _, hk, _ => hk
  | op :: os, h, hi, hk, hn =>
    hrun_frame hl hrp k σ os _ (hstep_inv O P u0 hl hrp h hi op)
      (hstep_frame O P u0 h hi op k σ hk (hn op (List.mem_cons_self ..)))
      (fun op' h' => hn op' (List.mem_cons_of_mem _ h'))

/-- lib.reactivity.url.constructor with lib.reactivity.url.component, over whole programs: in
    every reachable heap, the `SvelteURL` that `new SvelteURL(x)` creates from a `SvelteURL` `x` is
    independent of `x`. After any later program that calls no setter on the copy and no writing
    method on its `searchParams` (it may call any of them on `x` and on every other object, and
    construct further objects), every getter of the copy returns what the getter of `x` returned
    when the copy was made (`ctor_copy`), under `Reparse`. -/
theorem copy_independent (hl : Laws O) (hrp : Reparse O P) (os1 : List HOp) (a : Nat) (σ : St U)
    (ha : (hrun O P u0 Heap.empty os1).1.objs[a]? = some (.surl σ)) (os2 : List HOp)
    (hn : ∀ op ∈ os2, ¬ Targets (hrun O P u0 Heap.empty os1).1.objs.length op) (c : Comp) :
    let h := (hrun O P u0 Heap.empty os1).1
    let h' := (hstep O P u0 h (.newURL (.obj a) none)).1
    (hstep O P u0 (hrun O P u0 h' os2).1 (.get h.objs.length c)).2 = (hstep O P u0 h (.get a c)).2 := by
  intro h h'
  have hcopy := ctor_copy O P u0 hl hrp os1 a σ ha c
  simp only at hcopy
  -- the copy is a `SvelteURL` in h'
  have hi' : HInv O h' := hstep_inv O P u0 hl hrp h (heap_inv O P u0 hl hrp os1) _
  obtain ⟨u1, hp1, _⟩ := hrp σ.url
  obtain ⟨u2, hp2, hg2⟩ := hrp u1
  have hpa : P.parse (argStr O h (.obj a)) none = some u1 := by
    simp only [argStr]; rw [ha]; exact hp1
  have hpar : O.params u1 = O.params u2 := by simp [Oracle.params, hg2]
  have hex : ∃ τ, h'.objs[h.objs.length]? = some (.surl τ) := by
    refine ⟨create O u2, ?_⟩
    simp only [h', hstep, newURL, hpa, hp2, newParamsCore]
    rw [modify_last]
    simp [create, hpar]
  obtain ⟨τ, hτ⟩ := hex
  have hfin := hrun_frame O P u0 hl hrp h.objs.length τ os2 h' hi' hτ hn
  rw [← hcopy]
  have hτ' : (newURL O P u0 (hrun O P u0 Heap.empty os1).1 (.obj a) none).1.objs[
      (hrun O P u0 Heap.empty os1).1.objs.length]? = some (.surl τ) := hτ
  simp only [hstep, hfin, hτ']

end ELIntURL
end SvelteStdlib
