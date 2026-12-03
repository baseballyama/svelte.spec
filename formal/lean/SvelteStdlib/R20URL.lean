/-
  Annex D.10 (SvelteStdlib), area "r20": `SvelteURL` and `SvelteURLSearchParams` over whole
  programs of the heap model of `ELIntURL.lean` (sec-annex-d-stdlib-r20).

  `ELIntURL.lean` proves the invariant of every reachable heap (`heap_inv`) and the brand checks
  of the getters and reading methods there; the setters, the writing methods and the constructors
  were stated for one step. Here every statement is about runs of the heap machine:

  * `same_run`: every object of a reachable heap keeps its kind in every later heap of the
    program (a `SvelteURL` stays a `SvelteURL` with versions that only grow, a `searchParams`
    object stays linked to the same `SvelteURL`, a built-in object stays unchanged);
  * `insert_set_fail`, `insert_write_fail`, `insert_call_fail`, `insert_bad_url`: once an object
    without the internal slot exists, a setter of `SvelteURL.prototype` or a writing method of
    `SvelteURLSearchParams.prototype` called on it anywhere later in any program, `SvelteURL` or
    `SvelteURLSearchParams` called without `new` anywhere, and `new SvelteURL(s)` of a String
    that does not parse anywhere, throws a TypeError and leaves every later result of the program
    unchanged (sec-svelteurl-setters steps 3 and 5, sec-svelteurlsearchparams-writing step 2,
    sec-svelteurl-constructor steps 1 and 2, sec-svelteurlsearchparams-constructor step 1);
  * `erase_errors`: every operation that throws a TypeError can be removed from any program
    without changing the final heap or any other result;
  * `surl_count`: the number of `SvelteURL` objects of a reachable heap is the number of calls of
    `new SvelteURL` that returned normally (sec-svelteurl-constructor);
  * `heap_no_lost_change`: a reaction that read a `SvelteURL` or its `searchParams` in a
    reachable heap, and whose recorded versions are unchanged in a later heap, reads the same
    value there, whatever objects the program between them created or wrote
    (lib.reactivity.params.read, lib.reactivity.url.component, sec-svelteurl-getters).

  The URL Standard stays an oracle (`FullURL.Oracle`, `Laws`, `Parser`, `Reparse`).
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-r20).
-/
import SvelteStdlib.ELIntURL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace R20URL

open FullURL ELIntURL

variable {U : Type}

/-! ## Objects keep their kind -/

/-- The later object `o'` at the index of `o` (sec-annex-d-stdlib-r20): a built-in `URL`, a
    built-in `URLSearchParams` and another object are unchanged (no method of the prototypes of
    sec-svelteurl and sec-svelteurlsearchparams changes them); a `SvelteURL` and a standalone
    `SvelteURLSearchParams` stay what they are, with versions that only grow and a value that is
    unchanged while its version is (`FullURL.Le`, sec-internalset, sec-incrementsource); a
    `searchParams` object stays linked to the same `SvelteURL`
    (lib.reactivity.url.search-params-identity). -/
def Same : HObj U → HObj U → Prop
  | .url u, o' => o' = .url u
  | .surl σ, o' => ∃ σ', o' = .surl σ' ∧ Le σ σ'
  | .params j, o' => o' = .params j
  | .sparams σ, o' => ∃ σ', o' = .sparams σ' ∧ Le σ σ'
  | .bparams L, o' => o' = .bparams L
  | .other s, o' => o' = .other s

theorem Same.refl (o : HObj U) : Same o o := by
  cases o <;> simp [Same] <;> exact Le.refl _

theorem Same.trans {a b c : HObj U} (h1 : Same a b) (h2 : Same b c) : Same a c := by
  cases a with
  | url u => simp only [Same] at h1; subst h1; exact h2
  | surl σ =>
    obtain ⟨σ', rfl, hl⟩ := h1
    obtain ⟨σ'', rfl, hl'⟩ := h2
    exact ⟨σ'', rfl, Le.trans hl hl'⟩
  | params j => simp only [Same] at h1; subst h1; exact h2
  | sparams σ =>
    obtain ⟨σ', rfl, hl⟩ := h1
    obtain ⟨σ'', rfl, hl'⟩ := h2
    exact ⟨σ'', rfl, Le.trans hl hl'⟩
  | bparams L => simp only [Same] at h1; subst h1; exact h2
  | other s => simp only [Same] at h1; subst h1; exact h2

/-- Every object of `h` is, in `h'`, an object `Same` as it. -/
def Keeps (h h' : ELIntURL.Heap U) : Prop :=
  ∀ (k : Nat) (o : HObj U), h.objs[k]? = some o → ∃ o', h'.objs[k]? = some o' ∧ Same o o'

theorem Keeps.refl (h : ELIntURL.Heap U) : Keeps h h := fun _ o ho => ⟨o, ho, Same.refl o⟩

theorem Keeps.trans {a b c : ELIntURL.Heap U} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c := by
  intro k o ho
  obtain ⟨o1, h1', s1⟩ := h1 k o ho
  obtain ⟨o2, h2', s2⟩ := h2 k o1 h1'
  exact ⟨o2, h2', Same.trans s1 s2⟩

theorem keeps_append (h : ELIntURL.Heap U) (l : List (HObj U)) (c : Option Nat) :
    Keeps h { objs := h.objs ++ l, constructing := c } := by
  intro k o ho
  refine ⟨o, ?_, Same.refl o⟩
  simp only
  rw [List.getElem?_append_left (getElem?_lt ho)]; exact ho

theorem keeps_set (h : ELIntURL.Heap U) (i : Nat) (o o' : HObj U) (hi : h.objs[i]? = some o)
    (hs : Same o o') (c : Option Nat) :
    Keeps h { objs := h.objs.set i o', constructing := c } := by
  intro k p hp
  by_cases e : i = k
  · subst e
    rw [hi] at hp; cases hp
    refine ⟨o', ?_, hs⟩
    simp only
    rw [List.getElem?_set_self (getElem?_lt hi)]
  · refine ⟨p, ?_, Same.refl p⟩
    simp only
    rw [List.getElem?_set_ne e]; exact hp

variable (O : FullURL.Oracle U) (P : Parser U) (u0 : U)

/-- One operation keeps every object of a heap whose ConstructingURL is null (every reachable
    heap, `heap_inv`): the constructors append objects, and the setters and writing methods
    replace a `SvelteURL` or a `SvelteURLSearchParams` by its state after `urlSet` or `pStep`,
    whose versions only grow (`urlSet_le`, `pStep_le`). -/
theorem hstep_keeps (h : ELIntURL.Heap U) (hc : h.constructing = none) (op : HOp) :
    Keeps h (hstep O P u0 h op).1 := by
  cases op with
  | newURL a base =>
    simp only [hstep, newURL]
    split
    · exact Keeps.refl h
    · split
      · exact Keeps.refl h
      · simp only [newParamsCore]
        intro k o ho
        refine ⟨o, ?_, Same.refl o⟩
        have hk := getElem?_lt ho
        simp only
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_modify]
        have : ¬ h.objs.length = k := by omega
        simp only [this, ↓reduceIte]
        rw [List.getElem?_append_left hk]; simpa using ho
  | callURL => exact Keeps.refl h
  | newBuiltin a base =>
    simp only [hstep]
    split
    · exact Keeps.refl h
    · exact keeps_append h _ _
  | newParams L =>
    simp only [hstep, newParamsCore, hc]
    exact keeps_append h _ _
  | newBParams L => exact keeps_append h _ _
  | callParams => exact Keeps.refl h
  | newOther s => exact keeps_append h _ _
  | get i c => simp only [hstep]; split <;> exact Keeps.refl h
  | set i s v =>
    simp only [hstep]
    split
    · next σ hσ => exact keeps_set h i _ _ hσ ⟨_, rfl, urlSet_le O σ s v⟩ _
    · exact Keeps.refl h
  | pmethod i p =>
    simp only [hstep]
    split
    · next j hj =>
      split
      · next σ hσ => exact keeps_set h j _ _ hσ ⟨_, rfl, pStep_le O σ p⟩ _
      · exact Keeps.refl h
    · next σ hσ => exact keeps_set h i _ _ hσ ⟨_, rfl, pStep_le O σ p⟩ _
    · exact Keeps.refl h
  | pread i m =>
    simp only [hstep]
    split
    · split <;> exact Keeps.refl h
    · exact Keeps.refl h
    · exact Keeps.refl h

theorem hrun_keeps (hl : Laws O) (hrp : Reparse O P) :
    ∀ (os : List HOp) (h : ELIntURL.Heap U), HInv O h → Keeps h (hrun O P u0 h os).1
  | [], h, _ => Keeps.refl h
  | op :: os, h, hi =>
    Keeps.trans (hstep_keeps O P u0 h hi.cons op)
      (hrun_keeps hl hrp os _ (hstep_inv O P u0 hl hrp h hi op))

/-- **Objects keep their kind** (sec-annex-d-stdlib-r20): every object of a heap that a program
    reaches from the empty heap is, in the heap that any continuation of the program reaches, an
    object of the same kind (`Same`). -/
theorem same_run (hl : Laws O) (hrp : Reparse O P) (os1 os2 : List HOp) (k : Nat) (o : HObj U)
    (ho : (hrun O P u0 ELIntURL.Heap.empty os1).1.objs[k]? = some o) :
    ∃ o', (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).1.objs[k]? = some o' ∧ Same o o' :=
  hrun_keeps O P u0 hl hrp os2 _ (heap_inv O P u0 hl hrp os1) k o ho

/-! ## Runs and operations without effect -/

theorem hrun_append (h : ELIntURL.Heap U) :
    ∀ (os1 os2 : List HOp),
      hrun O P u0 h (os1 ++ os2) =
        ((hrun O P u0 (hrun O P u0 h os1).1 os2).1,
          (hrun O P u0 h os1).2 ++ (hrun O P u0 (hrun O P u0 h os1).1 os2).2)
  | [], os2 => by simp [hrun]
  | o :: os1, os2 => by
    simp only [List.cons_append, hrun]
    rw [hrun_append _ os1 os2]

/-- An operation that returns `r` and leaves the heap unchanged can be inserted anywhere: the
    final heap is that of the program without it, and its result is inserted among the others. -/
theorem insert_noop (os1 os2 : List HOp) (op : HOp) (r : ELIntURL.Res)
    (hop : hstep O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 op = ((hrun O P u0 ELIntURL.Heap.empty os1).1, r)) :
    hrun O P u0 ELIntURL.Heap.empty (os1 ++ op :: os2) =
      ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1,
        (hrun O P u0 ELIntURL.Heap.empty os1).2 ++ r :: (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).2) := by
  rw [hrun_append, hrun_append]
  simp only [hrun, hop]

/-- Every operation that throws a TypeError leaves the heap unchanged (sec-svelteurl-getters,
    sec-svelteurl-setters, sec-svelteurl-constructor, sec-svelteurlsearchparams-constructor,
    sec-svelteurlsearchparams-reading, sec-svelteurlsearchparams-writing: each check precedes
    every write). -/
theorem hstep_error (h : ELIntURL.Heap U) (op : HOp) (he : (hstep O P u0 h op).2 = .typeError) :
    (hstep O P u0 h op).1 = h := by
  cases op with
  | newURL a base =>
    revert he; simp only [hstep, newURL]
    split
    · intro; rfl
    · split
      · intro; rfl
      · intro he; cases he
  | callURL => rfl
  | newBuiltin a base =>
    revert he; simp only [hstep]; split
    · intro; rfl
    · intro he; cases he
  | newParams => cases he
  | newBParams => cases he
  | callParams => rfl
  | newOther => cases he
  | get i c => simp only [hstep]; split <;> rfl
  | set i s v =>
    revert he; simp only [hstep]; split
    · intro he; cases he
    · intro; rfl
  | pmethod i p =>
    revert he; simp only [hstep]; split
    · split
      · intro he; cases he
      · intro; rfl
    · intro he; cases he
    · intro; rfl
  | pread i m => simp only [hstep]; split <;> (try split) <;> rfl

/-- The operations of a program whose results are not a TypeError. -/
def keepOk : List HOp → List ELIntURL.Res → List HOp
  | o :: os, r :: rs => if r = .typeError then keepOk os rs else o :: keepOk os rs
  | _, _ => []

theorem hrun_length (h : ELIntURL.Heap U) : ∀ (os : List HOp), (hrun O P u0 h os).2.length = os.length
  | [] => rfl
  | o :: os => by simp [hrun, hrun_length _ os]

/-- **TypeErrors have no effect** (sec-annex-d-stdlib-r20): removing from any program every
    operation that threw a TypeError gives the same final heap and the same other results, in
    order. -/
theorem erase_errors (h : ELIntURL.Heap U) : ∀ (os : List HOp),
    hrun O P u0 h (keepOk os (hrun O P u0 h os).2) =
      ((hrun O P u0 h os).1, (hrun O P u0 h os).2.filter (· ≠ .typeError))
  | [] => by simp [hrun, keepOk]
  | o :: os => by
    simp only [hrun, keepOk]
    by_cases he : (hstep O P u0 h o).2 = .typeError
    · have h1 := hstep_error O P u0 h o he
      simp only [he, ↓reduceIte, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true]
      rw [h1]
      exact erase_errors h os
    · simp only [he, ↓reduceIte, List.filter_cons, ne_eq, not_false_eq_true, decide_true]
      simp only [hrun]
      rw [erase_errors _ os]

/-! ## Brand checks over programs -/

/-- An object without [[URLObject]]'s owner slot, the `SvelteURL` brand (sec-svelteurl-getters
    step 2, sec-svelteurl-setters step 3). -/
def NotURL (o : HObj U) : Prop := ∀ σ, o ≠ .surl σ

/-- An object without [[VersionSource]] (sec-svelteurlsearchparams-writing step 2). -/
def NoVersion (o : HObj U) : Prop := (∀ j, o ≠ .params j) ∧ ∀ σ, o ≠ .sparams σ

theorem same_notURL {o o' : HObj U} (hs : Same o o') (hn : NotURL o) : NotURL o' := by
  intro σ' he; subst he
  cases o with
  | surl σ => exact hn σ rfl
  | url u => simp [Same] at hs
  | params j => simp [Same] at hs
  | sparams σ => obtain ⟨_, h, _⟩ := hs; cases h
  | bparams L => simp [Same] at hs
  | other s => simp [Same] at hs

theorem same_noVersion {o o' : HObj U} (hs : Same o o') (hn : NoVersion o) : NoVersion o' := by
  refine ⟨fun j he => ?_, fun σ' he => ?_⟩ <;> subst he
  · cases o with
    | params j' => exact hn.1 j' rfl
    | surl σ => obtain ⟨_, h, _⟩ := hs; cases h
    | sparams σ => obtain ⟨_, h, _⟩ := hs; cases h
    | url u => simp [Same] at hs
    | bparams L => simp [Same] at hs
    | other s => simp [Same] at hs
  · cases o with
    | sparams σ => exact hn.2 σ rfl
    | surl σ => obtain ⟨_, h, _⟩ := hs; cases h
    | params j' => simp [Same] at hs
    | url u => simp [Same] at hs
    | bparams L => simp [Same] at hs
    | other s => simp [Same] at hs

/-- **Setters on objects that are not `SvelteURL`s, over programs** (sec-svelteurl-setters steps 3
    and 5, lib.reactivity.url.component). Once a program has created an object that is not a
    `SvelteURL`, a setter of `SvelteURL.prototype` called on it at any later point of any program
    throws a TypeError, and the program behaves as without that call: the final heap is the same
    and so is every other result. -/
theorem insert_set_fail (hl : Laws O) (hrp : Reparse O P) (os1 os2 os3 : List HOp) (i : Nat)
    (o : HObj U) (ho : (hrun O P u0 ELIntURL.Heap.empty os1).1.objs[i]? = some o) (hn : NotURL o)
    (s : Setter) (v : String) :
    hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2 ++ .set i s v :: os3) =
      ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2 ++ os3)).1,
        (hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).2 ++ .typeError ::
          (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1 os3).2) := by
  apply insert_noop
  obtain ⟨o', ho', hs⟩ := same_run O P u0 hl hrp os1 os2 i o ho
  have hn' := same_notURL hs hn
  rw [hrun_append] at *
  simp only at ho' ⊢
  simp only [hstep, ho']
  cases o' with
  | surl σ => exact absurd rfl (hn' σ)
  | _ => rfl

/-- **Writing methods on objects without [[VersionSource]], over programs**
    (sec-svelteurlsearchparams-writing step 2 of `append`, `delete`, `set` and `sort`). Once a
    program has created an object without [[VersionSource]] (a built-in `URLSearchParams`, a
    `URL`, a `SvelteURL`, another object), a writing method of `SvelteURLSearchParams.prototype`
    called on it at any later point throws a TypeError and changes nothing else. -/
theorem insert_write_fail (hl : Laws O) (hrp : Reparse O P) (os1 os2 os3 : List HOp) (i : Nat)
    (o : HObj U) (ho : (hrun O P u0 ELIntURL.Heap.empty os1).1.objs[i]? = some o) (hn : NoVersion o)
    (p : POp) :
    hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2 ++ .pmethod i p :: os3) =
      ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2 ++ os3)).1,
        (hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).2 ++ .typeError ::
          (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1 os3).2) := by
  apply insert_noop
  obtain ⟨o', ho', hs⟩ := same_run O P u0 hl hrp os1 os2 i o ho
  have hn' := same_noVersion hs hn
  rw [hrun_append] at *
  simp only at ho' ⊢
  simp only [hstep, ho']
  cases o' with
  | params j => exact absurd rfl (hn'.1 j)
  | sparams σ => exact absurd rfl (hn'.2 σ)
  | _ => rfl

/-- **Constructors called without `new`, over programs** (step 1 of sec-svelteurl-constructor and
    of sec-svelteurlsearchparams-constructor). At any point of any program, `SvelteURL(url, base)`
    and `SvelteURLSearchParams(init)` throw a TypeError and the rest of the program behaves as
    without the call (in particular ConstructingURL is untouched, so a later
    `new SvelteURLSearchParams` is still unlinked). -/
theorem insert_call_fail (os1 os2 : List HOp) (a : Arg) (base : Option String) (L : PList) :
    hrun O P u0 ELIntURL.Heap.empty (os1 ++ .callURL a base :: os2) =
      ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1,
        (hrun O P u0 ELIntURL.Heap.empty os1).2 ++ .typeError :: (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).2) ∧
    hrun O P u0 ELIntURL.Heap.empty (os1 ++ .callParams L :: os2) =
      ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1,
        (hrun O P u0 ELIntURL.Heap.empty os1).2 ++ .typeError :: (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).2) :=
  ⟨insert_noop O P u0 os1 os2 _ _ rfl, insert_noop O P u0 os1 os2 _ _ rfl⟩

/-- **A URL that does not parse, over programs** (sec-svelteurl-constructor step 2,
    lib.reactivity.url.constructor). `new SvelteURL(s, base)` with a String that the URL parser
    rejects throws a TypeError at any point of any program and creates no object. -/
theorem insert_bad_url (os1 os2 : List HOp) (s : String) (base : Option String)
    (hp : P.parse s base = none) :
    hrun O P u0 ELIntURL.Heap.empty (os1 ++ .newURL (.str s) base :: os2) =
      ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1,
        (hrun O P u0 ELIntURL.Heap.empty os1).2 ++ .typeError :: (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).2) := by
  apply insert_noop
  simp only [hstep, newURL, argStr, hp]

/-! ## The number of `SvelteURL` objects -/

/-- Whether an object is a `SvelteURL`. -/
def isURL : HObj U → Bool
  | .surl _ => true
  | _ => false

/-- The number of calls of `new SvelteURL` of a program that returned normally. -/
def okNew : List HOp → List ELIntURL.Res → Nat
  | .newURL _ _ :: os, r :: rs => (if r = .ok then 1 else 0) + okNew os rs
  | _ :: os, _ :: rs => okNew os rs
  | _, _ => 0

theorem countP_set_same (l : List (HObj U)) (i : Nat) (o o' : HObj U) (hi : l[i]? = some o)
    (he : isURL o = isURL o') :
    (l.set i o').countP (fun x => isURL x) = l.countP (fun x => isURL x) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp at hi; subst hi; simp [List.countP_cons, he]
    | succ i => simp only [List.set_cons_succ, List.countP_cons]; rw [ih i (by simpa using hi)]

theorem countP_modify_same (l : List (HObj U)) (i : Nat) (f : HObj U → HObj U)
    (he : ∀ x, isURL (f x) = isURL x) :
    (l.modify i f).countP (fun x => isURL x) = l.countP (fun x => isURL x) := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp [List.countP_cons, he]
    | succ i => simp only [List.modify_succ_cons, List.countP_cons]; rw [ih i]

/-- One operation adds a `SvelteURL` exactly when it is a call of `new SvelteURL` that returns
    normally (steps 2 to 7 of sec-svelteurl-constructor), in a heap whose ConstructingURL is null. -/
theorem hstep_count (h : ELIntURL.Heap U) (hc : h.constructing = none) (op : HOp) :
    (hstep O P u0 h op).1.objs.countP (fun x => isURL x) =
      h.objs.countP (fun x => isURL x) +
        (match op with
         | .newURL _ _ => if (hstep O P u0 h op).2 = .ok then 1 else 0
         | _ => 0) := by
  cases op with
  | newURL a base =>
    rcases Option.eq_none_or_eq_some (P.parse (argStr O h a) base) with hp | ⟨parsed, hp⟩
    · simp [hstep, newURL, hp]
    · rcases Option.eq_none_or_eq_some (P.parse (O.href parsed) none) with hq | ⟨u, hq⟩
      · simp [hstep, newURL, hp, hq]
      · simp only [hstep, newURL, hp, hq, newParamsCore, ↓reduceIte]
        rw [List.countP_append, modify_last]
        simp [List.countP_append, isURL]
  | callURL => simp [hstep]
  | newBuiltin a base =>
    simp only [hstep]; split
    · simp
    · simp [List.countP_append, isURL]
  | newParams L =>
    simp only [hstep, newParamsCore, hc]
    simp [List.countP_append, isURL]
  | newBParams L => simp [hstep, List.countP_append, isURL]
  | callParams => simp [hstep]
  | newOther s => simp [hstep, List.countP_append, isURL]
  | get i c => simp only [hstep]; split <;> simp
  | set i s v =>
    simp only [hstep]; split
    · next σ hσ => simp only [Nat.add_zero]; exact countP_set_same _ _ _ _ hσ rfl
    · simp
  | pmethod i p =>
    simp only [hstep]; split
    · next j hj =>
      split
      · next σ hσ => simp only [Nat.add_zero]; exact countP_set_same _ _ _ _ hσ rfl
      · simp
    · next σ hσ => simp only [Nat.add_zero]; exact countP_set_same _ _ _ _ hσ rfl
    · simp
  | pread i m => simp only [hstep]; split <;> (try split) <;> simp

theorem hrun_count (hl : Laws O) (hrp : Reparse O P) :
    ∀ (os : List HOp) (h : ELIntURL.Heap U), HInv O h →
      (hrun O P u0 h os).1.objs.countP (fun x => isURL x) =
        h.objs.countP (fun x => isURL x) + okNew os (hrun O P u0 h os).2
  | [], h, _ => by simp [hrun, okNew]
  | op :: os, h, hi => by
    simp only [hrun]
    rw [hrun_count hl hrp os _ (hstep_inv O P u0 hl hrp h hi op), hstep_count O P u0 h hi.cons op]
    cases op <;> simp [okNew] <;> omega

/-- **Constructions** (sec-svelteurl-constructor, lib.reactivity.url.constructor). In every heap
    that a program reaches from the empty heap, the number of `SvelteURL` objects is the number of
    calls of `new SvelteURL` that returned normally: a call that throws (a URL that does not
    parse, step 2) creates none, and no other operation creates or removes one. -/
theorem surl_count (hl : Laws O) (hrp : Reparse O P) (os : List HOp) :
    (hrun O P u0 ELIntURL.Heap.empty os).1.objs.countP (fun x => isURL x) = okNew os (hrun O P u0 ELIntURL.Heap.empty os).2 := by
  rw [hrun_count O P u0 hl hrp os _ (hinv_empty O)]
  simp [ELIntURL.Heap.empty]

/-! ## Reactions over programs -/

/-- The state of the `SvelteURL` that holds the sources read through the object at index `k`: the
    object itself for a `SvelteURL` and for a standalone `SvelteURLSearchParams`, and the
    `SvelteURL` it belongs to for a `searchParams` object (whose [[VersionSource]] and list are
    held with that `SvelteURL` in this model, sec-svelteurlsearchparams-reading step 3). -/
def holder (h : ELIntURL.Heap U) (k : Nat) : Option (St U) :=
  match h.objs[k]? with
  | some (.surl σ) => some σ
  | some (.sparams σ) => some σ
  | some (.params j) => match h.objs[j]? with
    | some (.surl σ) => some σ
    | _ => none
  | _ => none

theorem holder_le (hl : Laws O) (hrp : Reparse O P) (os1 os2 : List HOp) (k : Nat) (σ : St U)
    (hσ : holder (hrun O P u0 ELIntURL.Heap.empty os1).1 k = some σ) :
    ∃ σ', holder (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).1 k = some σ' ∧ Le σ σ' := by
  have hk := hrun_keeps O P u0 hl hrp os2 _ (heap_inv O P u0 hl hrp os1)
  unfold holder at hσ ⊢
  split at hσ
  · next σ0 h0 =>
    cases hσ
    obtain ⟨o', ho', σ', rfl, hle⟩ := hk k _ h0
    exact ⟨σ', by rw [ho'], hle⟩
  · next σ0 h0 =>
    cases hσ
    obtain ⟨o', ho', σ', rfl, hle⟩ := hk k _ h0
    exact ⟨σ', by rw [ho'], hle⟩
  · next j h0 =>
    split at hσ
    · next σ0 h1 =>
      cases hσ
      obtain ⟨o', ho', ho'e⟩ := hk k _ h0
      simp only [Same] at ho'e; subst ho'e
      obtain ⟨o1, ho1, σ', rfl, hle⟩ := hk j _ h1
      exact ⟨σ', by simp only [ho', ho1], hle⟩
    · cases hσ
  · cases hσ

/-- **No lost change in the heap** (lib.reactivity.params.read, lib.reactivity.url.component,
    sec-svelteurl-getters step 3, sec-svelteurlsearchparams-reading step 3). A reaction that, in a
    heap a program reaches, read a component getter of a `SvelteURL` or read the list of a
    `searchParams` object or of a standalone `SvelteURLSearchParams` (`r`) recorded the versions of
    the sources it read (`deps`). In the heap that any continuation of the program reaches, if none
    of these versions changed (the reaction is not notified), the read returns the same value: a
    change of what it read always notifies it, whichever object the continuation wrote through (a
    setter of the `SvelteURL`, a writing method of its `searchParams`, a copy constructed from it)
    and whatever objects it created. -/
theorem heap_no_lost_change (hl : Laws O) (hrp : Reparse O P) (os1 os2 : List HOp) (k : Nat)
    (σ : St U) (hσ : holder (hrun O P u0 ELIntURL.Heap.empty os1).1 k = some σ) (r : FullURL.Read)
    (hr : r = .params ∨ ∃ c, r = .comp c) :
    ∃ σ', holder (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty os1).1 os2).1 k = some σ' ∧
      (¬ FullURL.Notified σ' (FullURL.deps σ r) → FullURL.result O σ' r = FullURL.result O σ r) := by
  obtain ⟨σ', h', hle⟩ := holder_le O P u0 hl hrp os1 os2 k σ hσ
  refine ⟨σ', h', fun hn => ?_⟩
  rcases hr with rfl | ⟨c, rfl⟩
  · have hv := not_notified_ver hn .params (by simp [srcs])
    simp only [ver] at hv
    simp [FullURL.result, hle.2.2 hv.symm]
  · have hv := not_notified_ver hn (.comp c) (by simp [srcs])
    simp only [ver] at hv
    simp [FullURL.result, (hle.1 c).2 hv.symm]

end R20URL
end SvelteStdlib
