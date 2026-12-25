/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: the arguments of the constructors of
  `SvelteURLSearchParams` and `SvelteURL` (sec-svelteurlsearchparams-constructor,
  sec-svelteurl-constructor).

  Programs are those of `ELIntURL.lean` with four more operations: `new SvelteURLSearchParams(init)`,
  `new URLSearchParams(init)`, `new SvelteURL(url, base)` and `new URL(url, base)`, whose arguments are
  any ECMAScript values of the program (`Val`) or objects of the heap of URLs and search params,
  also as `base`. ToString and the iteration protocol are those of the host
  (`Host` of Pkg20StdlibReactivity02.lean), with the state of the program.

  The built-in constructor of `URLSearchParams` is a parameter (`Env.initList`): the theorem that both
  constructors create the same list holds for every host. `stdInit` transcribes it from Web IDL (the
  conversion to `(sequence<sequence<USVString>> or record<USVString, USVString> or USVString)`) and the
  URL Standard; the parser of application/x-www-form-urlencoded stays the parameter `parse`, and the
  theorems about the forms of init of lib.reactivity.params.constructor are about it.

  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-constructors).
-/
import SvelteStdlib.Pkg20StdlibReactivity02Table
import SvelteStdlib.ELIntURL

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity02

open FullURL (PList)
open ELIntURL (HObj HOp RMeth)

/-! ### The constructor of URLSearchParams -/

variable {S U : Type}

/-- Step 1 of the constructor of `URLSearchParams` for a String: a leading "?" is removed. -/
def stripQ (s : String) : String :=
  match s.toList with
  | '?' :: r => String.ofList r
  | _ => s

/-- The conversion of an element to `sequence<USVString>` (Web IDL): a TypeError unless it is an Object that is
    iterable; the values of its iteration, each converted with ToString. An exception does not close
    the iterator (Web IDL, "create a sequence from an iterable"). -/
def strSeq (H : Host S) (fuel : Nat) (s : S) (v : Val) : Option (S × Except Err (List String)) :=
  if v.isObject then
    match getIterator H s v with
    | (s, .error e) => some (s, .error e)
    | (s, .ok it) => loop H (fun s v => some (H.toStr s v)) (fun s _ => s) (fun l x => l ++ [x]) fuel s it []
  else some (s, .error .typeError)

/-- The pairs of a sequence of sequences: none unless each has two items (URL Standard: a TypeError). -/
def toPairs : List (List String) → Option PList
  | [] => some []
  | [n, v] :: l => (toPairs l).map ((n, v) :: ·)
  | _ :: _ => none

/-- An entry of an ordered map of Web IDL is replaced in place. -/
def recordAdd (l : PList) (n v : String) : PList := aset l n v

/-- The conversion to `record<USVString, USVString>` (Web IDL): the own enumerable properties in order, the
    key converted first (a Symbol key is a TypeError), then the value. -/
def recordOf (H : Host S) (v : Val) : S → List Key → PList → S × Except Err PList
  | s, [], acc => (s, .ok acc)
  | s, k :: ks, acc =>
    match H.enumerable s v k with
    | (s, .error e) => (s, .error e)
    | (s, .ok false) => recordOf H v s ks acc
    | (s, .ok true) =>
      match k with
      | .sym _ => (s, .error .typeError)
      | .str n =>
        match H.get s v k with
        | (s, .error e) => (s, .error e)
        | (s, .ok x) =>
          match H.toStr s x with
          | (s, .error e) => (s, .error e)
          | (s, .ok x) => recordOf H v s ks (recordAdd acc n x)

/-- The list of `new URLSearchParams(init)` (Web IDL, URL Standard) for a value of the program; no
    argument and `undefined` are the default value, the empty String. `fi` and `fo` bound the steps of the
    iterations of the elements and of `init`. -/
def initVal (H : Host S) (parse : String → PList) (fi fo : Nat) (s : S) (init : Option Val) : Option (S × Except Err PList) :=
  match init.getD .undef with
  | .undef => some (s, .ok (parse (stripQ "")))
  | .obj i =>
    match H.getIter s (.obj i) with
    | (s, .throws e) => some (s, .error e)
    | (s, .notIterable) =>
      match H.ownKeys s (.obj i) with
      | (s, .error e) => some (s, .error e)
      | (s, .ok ks) => some (recordOf H (.obj i) s ks [])
    | (s, .iter it) =>
      (loop H (strSeq H fi) (fun s _ => s) (fun l x => l ++ [x]) fo s it []).map fun r => (r.1, match r.2 with
        | .error e => .error e
        | .ok l => match toPairs l with
          | some L => .ok L
          | none => .error .typeError)
  | v => match H.toStr s v with
    | (s, .error e) => some (s, .error e)
    | (s, .ok x) => some (s, .ok (parse (stripQ x)))

/-! ### Programs -/

/-- A value of a program: an ECMAScript value, or the object number `i` of the heap of `ELIntURL.lean`. -/
inductive UVal where
  | val (v : Val)
  | hobj (i : Nat)
deriving DecidableEq, Repr

/-- The environment of a program: user code, the URL Standard (`FullURL.Oracle`, the parser), and the
    built-in constructor of `URLSearchParams`. -/
structure Env (S U : Type) where
  H : Host S
  O : FullURL.Oracle U
  P : ELIntURL.Parser U
  u0 : U
  initList : ELIntURL.Heap U → S → Option UVal → Option (S × Except Err PList)

/-- The list of an object of the heap as init: the pairs that the iterator of a `URLSearchParams` or a
    `SvelteURLSearchParams` gives; no pair for the other objects, which are not iterable and have no own
    enumerable property. -/
def heapList (h : ELIntURL.Heap U) (i : Nat) : PList :=
  match h.objs[i]? with
  | some (.params j) => match h.objs[j]? with
    | some (.surl σ) => σ.list
    | _ => []
  | some (.sparams σ) => σ.list
  | some (.bparams L) => L
  | _ => []

/-- The built-in constructor of the standards. -/
def stdInit (H : Host S) (parse : String → PList) (fi fo : Nat) (h : ELIntURL.Heap U) (s : S) : Option UVal → Option (S × Except Err PList)
  | some (.hobj i) => some (s, .ok (heapList h i))
  | some (.val v) => initVal H parse fi fo s (some v)
  | none => initVal H parse fi fo s none

/-- The class of the svelte/reactivity module, or the built-in class. -/
inductive Side where
  | svelte
  | builtin
deriving DecidableEq, Repr

/-- An operation: one of `ELIntURL.lean`, or a construction with any arguments. For URLs, `none` as base is
    no argument; a missing url is `undefined` for `SvelteURL` (which passes both parameters on). -/
inductive UOp where
  | base (o : HOp)
  | newParams (c : Side) (init : Option UVal)
  | newURL (c : Side) (url : UVal) (base : Option UVal)

/-- The result of an operation: that of `ELIntURL.lean`, or an exception of user code or of a conversion. -/
inductive URes where
  | res (r : ELIntURL.Res)
  | throws (e : Err)
deriving DecidableEq, Repr

/-- ToString of an argument: for an object of the heap, `ELIntURL.argStr` (for a `URL` or a `SvelteURL`, its
    `href`). -/
def argString (E : Env S U) (h : ELIntURL.Heap U) (s : S) : UVal → S × Except Err String
  | .val v => E.H.toStr s v
  | .hobj i => (s, .ok (ELIntURL.argStr E.O h (.obj i)))

/-- The conversion of the arguments of `new URL(url, base)` (Web IDL): url, then base; `undefined` as base is a
    missing argument. -/
def urlArgs (E : Env S U) (h : ELIntURL.Heap U) (s : S) (url : UVal) (base : Option UVal) : S × Except Err (String × Option String) :=
  match argString E h s url with
  | (s, .error e) => (s, .error e)
  | (s, .ok a) =>
    match base with
    | none | some (.val .undef) => (s, .ok (a, none))
    | some b => match argString E h s b with
      | (s, .error e) => (s, .error e)
      | (s, .ok b) => (s, .ok (a, some b))

/-- One operation. `new SvelteURL(url, base)` is that of `ELIntURL.lean` on the converted arguments: step 2 of
    sec-svelteurl-constructor converts them once, and the steps after it get the `URL` object
    that it created. `new SvelteURLSearchParams(init)` creates the list of the built-in constructor
    (step 2 of sec-svelteurlsearchparams-constructor) in an instance linked to ConstructingURL. -/
def ustep (E : Env S U) (w : ELIntURL.Heap U × S) : UOp → Option ((ELIntURL.Heap U × S) × URes)
  | .base o => let r := ELIntURL.hstep E.O E.P E.u0 w.1 o; some ((r.1, w.2), .res r.2)
  | .newParams c init => (E.initList w.1 w.2 init).map fun
    | (s, .error e) => ((w.1, s), .throws e)
    | (s, .ok L) =>
      let r := ELIntURL.hstep E.O E.P E.u0 w.1 (match c with | .svelte => .newParams L | .builtin => .newBParams L)
      ((r.1, s), .res r.2)
  | .newURL c url base => match urlArgs E w.1 w.2 url base with
    | (s, .error e) => some ((w.1, s), .throws e)
    | (s, .ok (a, b)) =>
      let r := ELIntURL.hstep E.O E.P E.u0 w.1 (match c with | .svelte => .newURL (.str a) b | .builtin => .newBuiltin (.str a) b)
      some ((r.1, s), .res r.2)

/-- A program: the state after it and the results, if every operation ends. -/
def urun (E : Env S U) : ELIntURL.Heap U × S → List UOp → Option ((ELIntURL.Heap U × S) × List URes)
  | w, [] => some (w, [])
  | w, o :: os => match ustep E w o with
    | none => none
    | some (w, r) => (urun E w os).map fun x => (x.1, r :: x.2)

/-! ### ConstructingURL -/

theorem newParamsCore_cons (O : FullURL.Oracle U) (u0 : U) (h : ELIntURL.Heap U) (L : PList) :
    (ELIntURL.newParamsCore O u0 h L).constructing = h.constructing := by
  unfold ELIntURL.newParamsCore; split <;> simp_all

theorem hstep_cons (O : FullURL.Oracle U) (P : ELIntURL.Parser U) (u0 : U) (h : ELIntURL.Heap U) (o : HOp)
    (hc : h.constructing = none) : (ELIntURL.hstep O P u0 h o).1.constructing = none := by
  cases o <;> simp only [ELIntURL.hstep, ELIntURL.newURL]
  case newParams => rw [newParamsCore_cons]; exact hc
  all_goals (repeat' split) <;> first | rfl | exact hc

/-- ConstructingURL is null between the operations of every program, for every environment (no law of the URL
    Standard is needed). -/
theorem urun_cons (E : Env S U) : ∀ (os : List UOp) (w : ELIntURL.Heap U × S), w.1.constructing = none →
    ∀ w' rs, urun E w os = some (w', rs) → w'.1.constructing = none
  | [], w, hc, w', rs, h => by simp only [urun, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hc
  | o :: os, w, hc, w', rs, h => by
    simp only [urun] at h
    split at h
    · cases h
    · rename_i w1 r hs
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨w2, rs2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine urun_cons E os w1 ?_ w2 rs2 h2
      cases o with
      | base o => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact hstep_cons _ _ _ _ _ hc
      | newParams c init =>
        simp only [ustep, Option.map_eq_some_iff] at hs
        obtain ⟨⟨s1, x⟩, _, he⟩ := hs
        cases x <;> simp only [Prod.mk.injEq] at he <;> rw [← he.1]
        · exact hc
        · exact hstep_cons _ _ _ _ _ hc
      | newURL c url base =>
        simp only [ustep] at hs
        split at hs <;> simp only [Option.some.injEq, Prod.mk.injEq] at hs <;> rw [← hs.1]
        · exact hc
        · exact hstep_cons _ _ _ _ _ hc

/-! ### lib.reactivity.params.constructor -/

/-- lib.reactivity.params.constructor, for every program, every init and every built-in constructor `initList`:
    `new SvelteURLSearchParams(init)` and `new URLSearchParams(init)`, made in the same state, both do not end,
    or throw the same exception, creating nothing, with the same effects on the program, or both
    create the object with the next number, the built-in one with a list `L` and the `SvelteURLSearchParams` with
    the same list, linked to no URL: every reading method (`get`, `has`, `toString`, `size`) of the new instance
    returns what the built-in method returns on `L`. -/
theorem params_constructor (E : Env S U) (s0 : S) (os : List UOp) (w : ELIntURL.Heap U × S) (rs : List URes)
    (hw : urun E (ELIntURL.Heap.empty, s0) os = some (w, rs)) (init : Option UVal) :
    let sv := ustep E w (.newParams .svelte init)
    let bi := ustep E w (.newParams .builtin init)
    (sv = none ∧ bi = none) ∨
    (∃ s e, sv = some ((w.1, s), .throws e) ∧ bi = some ((w.1, s), .throws e)) ∨
    (∃ s L, sv = some (({ w.1 with objs := w.1.objs ++ [.sparams (FullURL.createParams E.O E.u0 L)] }, s), .res .ok) ∧
      bi = some (({ w.1 with objs := w.1.objs ++ [.bparams L] }, s), .res .ok) ∧
      ∀ w' r, sv = some (w', r) → heapList w'.1 w.1.objs.length = L ∧
        ∀ m, ustep E w' (.base (.pread w.1.objs.length m)) = some (w', .res (ELIntURL.readL E.O m L))) := by
  have hc : w.1.constructing = none := urun_cons E os _ rfl w rs hw
  simp only [ustep]
  cases E.initList w.1 w.2 init with
  | none => exact .inl ⟨rfl, rfl⟩
  | some x =>
    obtain ⟨s, x⟩ := x
    cases x with
    | error e => exact .inr (.inl ⟨s, e, rfl, rfl⟩)
    | ok L =>
      refine .inr (.inr ⟨s, L, ?_, rfl, ?_⟩)
      · simp only [Option.map_some, ELIntURL.hstep, ELIntURL.newParamsCore, hc]
      · intro w' r h
        simp only [Option.map_some, ELIntURL.hstep, ELIntURL.newParamsCore, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨by simp [heapList, FullURL.createParams], fun m => by simp [ELIntURL.hstep, FullURL.createParams]⟩

/-- lib.reactivity.params.constructor, "a string with or without a leading `?`": both give the list of the parser
    on the String without it; only one "?" is removed. -/
theorem init_string (H : Host S) (parse : String → PList) (fi fo : Nat) (s : S) (x : String)
    (hs : H.toStr s (.str x) = (s, .ok x)) (hq : H.toStr s (.str ("?" ++ x)) = (s, .ok ("?" ++ x))) (hx : x.toList.head? ≠ some '?') :
    initVal H parse fi fo s (some (.str x)) = some (s, .ok (parse x)) ∧
    initVal H parse fi fo s (some (.str ("?" ++ x))) = some (s, .ok (parse x)) := by
  have h1 : stripQ x = x := by
    unfold stripQ; split
    · rename_i h; rw [h] at hx; exact absurd rfl hx
    · rfl
  have h2 : stripQ ("?" ++ x) = x := by
    unfold stripQ
    have : ("?" ++ x).toList = '?' :: x.toList := by rw [String.toList_append]; rfl
    rw [this]; simp
  simp [initVal, hs, hq, h1, h2]

/-- lib.reactivity.params.constructor, "or nothing": no argument and `undefined` give the empty list, when the parser gives
    it for the empty String; no user code runs. -/
theorem init_nothing (H : Host S) (parse : String → PList) (hp : parse "" = []) (fi fo : Nat) (s : S) (init : Option Val)
    (hi : init = none ∨ init = some .undef) : initVal H parse fi fo s init = some (s, .ok []) := by
  have : stripQ "" = "" := by decide
  rcases hi with rfl | rfl <;> simp [initVal, this, hp]

theorem foldl_snoc {α : Type} (l acc : List α) : l.foldl (fun l x => l ++ [x]) acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih]

/-- An element that is an iterable Object whose values have the Strings `l`. -/
theorem strSeq_iterates (H : Host S) {s s' : S} {v : Val} {l : List String} (hv : v.isObject = true)
    (h : Iterates H (fun s v => some (H.toStr s v)) s v l s') (fuel : Nat) (hf : l.length < fuel) :
    strSeq H fuel s v = some (s', .ok l) := by
  obtain ⟨s1, it, s2, h1, h2, h3⟩ := h
  unfold strSeq
  rw [ite_eq_left hv, (getIterator_iter H).mpr h1]
  simp only [loop_done H h2 h3 fuel hf, foldl_snoc, List.nil_append]

theorem toPairs_map (L : PList) : toPairs (L.map fun p => [p.1, p.2]) = some L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [toPairs, ih]

theorem toPairs_none {l : List (List String)} (h : ∃ x ∈ l, x.length ≠ 2) : toPairs l = none := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := h; cases hx
  | cons y l ih =>
    match y with
    | [n, v] =>
      obtain ⟨x, hx, hl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd rfl hl
      · simp [toPairs, ih ⟨x, hx, hl⟩]
    | [] | [_] | _ :: _ :: _ :: _ => rfl

/-- lib.reactivity.params.constructor, "a sequence of pairs": when `init` is an iterable Object whose elements convert to
    two Strings each, the list is these pairs, in order, with repeated names; an element with another
    number of values is a TypeError. -/
theorem init_sequence (H : Host S) (parse : String → PList) (fi fo : Nat) {s s' : S} {i : Nat} {l : List (List String)}
    (h : Iterates H (strSeq H fi) s (.obj i) l s') (hf : l.length < fo) :
    (∀ L : PList, l = L.map (fun p => [p.1, p.2]) → initVal H parse fi fo s (some (.obj i)) = some (s', .ok L)) ∧
    ((∃ x ∈ l, x.length ≠ 2) → initVal H parse fi fo s (some (.obj i)) = some (s', .error .typeError)) := by
  obtain ⟨s1, it, s2, h1, h2, h3⟩ := h
  have hl := loop_done H (onErr := fun s _ => s) (add := fun (l : List (List String)) x => l ++ [x]) h2 h3 fo hf []
  simp only [foldl_snoc, List.nil_append] at hl
  constructor
  · rintro L rfl
    simp only [initVal, Option.getD_some, h1, hl, Option.map_some, toPairs_map]
  · intro hx
    simp only [initVal, Option.getD_some, h1, hl, Option.map_some, toPairs_none hx]

/-- The properties `ps` (names and Strings) that a record gives: the keys `ks` in order, one after the other,
    those that are not enumerable left out. -/
inductive Props (H : Host S) (v : Val) : S → List Key → PList → S → Prop where
  | nil (s : S) : Props H v s [] [] s
  | skip {s s1 s2 : S} {k : Key} {ks : List Key} {ps : PList} (he : H.enumerable s v k = (s1, .ok false))
      (ht : Props H v s1 ks ps s2) : Props H v s (k :: ks) ps s2
  | cons {s s1 s2 s3 s4 : S} {n x : String} {y : Val} {ks : List Key} {ps : PList} (he : H.enumerable s v (.str n) = (s1, .ok true))
      (hg : H.get s1 v (.str n) = (s2, .ok y)) (hx : H.toStr s2 y = (s3, .ok x))
      (ht : Props H v s3 ks ps s4) : Props H v s (.str n :: ks) ((n, x) :: ps) s4

theorem recordOf_props (H : Host S) (v : Val) {s s' : S} {ks : List Key} {ps : PList} (h : Props H v s ks ps s') :
    ∀ acc, recordOf H v s ks acc = (s', .ok (ps.foldl (fun l p => aset l p.1 p.2) acc)) := by
  induction h with
  | nil s => intro acc; rfl
  | skip he _ ih => intro acc; simp only [recordOf, he, ih]
  | cons he hg hx _ ih => intro acc; simp only [recordOf, he, hg, hx, ih]; rfl

theorem props_keys (H : Host S) (v : Val) {s s' : S} {ks : List Key} {ps : PList} (h : Props H v s ks ps s') :
    List.Sublist (ps.map fun p => Key.str p.1) ks := by
  induction h with
  | nil => exact .slnil
  | skip _ _ ih => exact ih.cons _
  | cons _ _ _ _ ih => exact ih.cons_cons _

/-- lib.reactivity.params.constructor, "a record": when `init` is an Object that is not iterable, the list is its own
    enumerable properties with their values converted to Strings, in the order of its keys (which are distinct, as
    those of every Object, ECMA-262 [[OwnPropertyKeys]]). -/
theorem init_record (H : Host S) (parse : String → PList) (fi fo : Nat) {s s1 s2 s' : S} {i : Nat} {ks : List Key} {ps : PList}
    (hn : H.getIter s (.obj i) = (s1, .notIterable)) (hk : H.ownKeys s1 (.obj i) = (s2, .ok ks)) (hd : ks.Nodup)
    (hp : Props H (.obj i) s2 ks ps s') : initVal H parse fi fo s (some (.obj i)) = some (s', .ok ps) := by
  have hnd : (akeys ps).Nodup := by
    have h := (props_keys H _ hp).nodup hd
    rw [show (ps.map fun p => Key.str p.1) = (akeys ps).map Key.str by simp [akeys, List.map_map, Function.comp_def]] at h
    exact h.of_map Key.str fun a b hab e => hab (e ▸ rfl)
  have hf := foldl_aset_nodup ps [] (by simpa using hnd)
  simp only [initVal, Option.getD_some, hn, hk, recordOf_props H _ hp, hf, List.nil_append]

/-- `new SvelteURLSearchParams(init)` in the state `w` creates one object, a `SvelteURLSearchParams` that is linked to no URL and
    has the list `L` (all reading methods return what the built-in ones return on `L`), and leaves the program in the state `s`. -/
def Creates (E : Env S U) (w : ELIntURL.Heap U × S) (init : Option UVal) (s : S) (L : PList) : Prop :=
  ∃ h', ustep E w (.newParams .svelte init) = some ((h', s), .res .ok) ∧
    h'.objs = w.1.objs ++ [.sparams (FullURL.createParams E.O E.u0 L)] ∧ heapList h' w.1.objs.length = L ∧
    ∀ m, ustep E (h', s) (.base (.pread w.1.objs.length m)) = some ((h', s), .res (ELIntURL.readL E.O m L))

/-- The list that the built-in constructor gives for `init` is that of the new `SvelteURLSearchParams`, and its exception is
    propagated: the link between `params_constructor` and the theorems about the forms of init. -/
theorem params_creates (E : Env S U) (s0 : S) (os : List UOp) (w : ELIntURL.Heap U × S) (rs : List URes)
    (hw : urun E (ELIntURL.Heap.empty, s0) os = some (w, rs)) (init : Option UVal) (s : S) :
    (∀ L, E.initList w.1 w.2 init = some (s, .ok L) → Creates E w init s L) ∧
    (∀ e, E.initList w.1 w.2 init = some (s, .error e) → ustep E w (.newParams .svelte init) = some ((w.1, s), .throws e)) := by
  have hc : w.1.constructing = none := urun_cons E os _ rfl w rs hw
  refine ⟨fun L h => ⟨{ w.1 with objs := w.1.objs ++ [.sparams (FullURL.createParams E.O E.u0 L)] }, ?_, rfl, ?_, fun m => ?_⟩,
    fun e h => by simp only [ustep, h, Option.map_some]⟩
  · simp only [ustep, h, Option.map_some, ELIntURL.hstep, ELIntURL.newParamsCore, hc]
  · simp [heapList, FullURL.createParams]
  · simp [ustep, ELIntURL.hstep, FullURL.createParams]

/-- lib.reactivity.params.constructor, the listed forms of init, with the built-in constructor of the standards (`stdInit`), after
    every program: what `new SvelteURLSearchParams(init)` creates for a String with or without a leading "?", for no
    argument and `undefined`, for a sequence of pairs, for a record, and for a `URLSearchParams` or `SvelteURLSearchParams`. -/
theorem params_forms (E : Env S U) (parse : String → PList) (fi fo : Nat) (hE : E.initList = stdInit E.H parse fi fo)
    (s0 : S) (os : List UOp) (w : ELIntURL.Heap U × S) (rs : List URes)
    (hw : urun E (ELIntURL.Heap.empty, s0) os = some (w, rs)) :
    (∀ x : String, x.toList.head? ≠ some '?' → (∀ y, E.H.toStr w.2 (.str y) = (w.2, .ok y)) →
      Creates E w (some (.val (.str x))) w.2 (parse x) ∧ Creates E w (some (.val (.str ("?" ++ x)))) w.2 (parse x)) ∧
    (parse "" = [] → Creates E w none w.2 [] ∧ Creates E w (some (.val .undef)) w.2 []) ∧
    (∀ (s' : S) (i : Nat) (L : PList), Iterates E.H (strSeq E.H fi) w.2 (.obj i) (L.map fun p => [p.1, p.2]) s' → L.length < fo →
      Creates E w (some (.val (.obj i))) s' L) ∧
    (∀ (s1 s2 s' : S) (i : Nat) (ks : List Key) (ps : PList), E.H.getIter w.2 (.obj i) = (s1, .notIterable) →
      E.H.ownKeys s1 (.obj i) = (s2, .ok ks) → ks.Nodup → Props E.H (.obj i) s2 ks ps s' →
      Creates E w (some (.val (.obj i))) s' ps) ∧
    (∀ i, Creates E w (some (.hobj i)) w.2 (heapList w.1 i)) := by
  have key := fun init s L => (params_creates E s0 os w rs hw init s).1 L
  rw [hE] at key
  refine ⟨fun x hx ht => ?_, fun hp => ?_, fun s' i L h hf => ?_, fun s1 s2 s' i ks ps hn hk hd hp => ?_, fun i => key _ _ _ rfl⟩
  · have h := init_string E.H parse fi fo w.2 x (ht _) (ht _) hx
    exact ⟨key _ _ _ h.1, key _ _ _ h.2⟩
  · exact ⟨key _ _ _ (init_nothing E.H parse hp fi fo w.2 none (.inl rfl)), key _ _ _ (init_nothing E.H parse hp fi fo w.2 _ (.inr rfl))⟩
  · exact key _ _ _ ((init_sequence E.H parse fi fo h (by simpa using hf)).1 L rfl)
  · exact key _ _ _ (init_record E.H parse fi fo hn hk hd hp)

/-! ### lib.reactivity.url.constructor -/

/-- The property of the URL Standard that step 3 of sec-svelteurl-constructor relies on, for the records that the
    parser returns (a hypothesis, never an axiom): the serialization of such a record parses, without a
    base, to a record with the same getters. -/
def Roundtrip (O : FullURL.Oracle U) (P : ELIntURL.Parser U) : Prop :=
  ∀ s b u, P.parse s b = some u → ∃ u', P.parse (O.href u) none = some u' ∧ (∀ c, O.get u' c = O.get u c) ∧
    O.host u' = O.host u ∧ O.origin u' = O.origin u ∧ O.href u' = O.href u

/-- The built-in getters of a URL record, `searchParams` as its list (`FullURL.builtin`). -/
def urlRead (O : FullURL.Oracle U) (u : U) : FullURL.Read → FullURL.Res
  | .comp c => .str (O.get u c)
  | .host => .str (O.host u)
  | .origin => .str (O.origin u)
  | .href => .str (O.href u)
  | .params => .list (O.params u)

/-- lib.reactivity.url.constructor, for every program and all arguments (Strings, `URL`, `SvelteURL` and other objects of
    the program and any other values, as url and as base): `new SvelteURL(url, base)` and `new URL(url, base)`, made in
    the same state,
    - throw the same exception when the conversion of an argument throws;
    - otherwise throw a TypeError exactly when the parser rejects the converted arguments;
    - otherwise create objects of which every getter (the components, `host`, `origin`, `href`) returns the
      same, and the `searchParams` of the `SvelteURL` (the object after it) has the list of the built-in one.
    A constructor that throws creates nothing. -/
theorem url_constructor (E : Env S U) (hrt : Roundtrip E.O E.P) (s0 : S) (os : List UOp) (w : ELIntURL.Heap U × S) (rs : List URes)
    (hw : urun E (ELIntURL.Heap.empty, s0) os = some (w, rs)) (url : UVal) (base : Option UVal) :
    let sv := ustep E w (.newURL .svelte url base)
    let bi := ustep E w (.newURL .builtin url base)
    let n := w.1.objs.length
    (∀ s e, urlArgs E w.1 w.2 url base = (s, .error e) →
      sv = some ((w.1, s), .throws e) ∧ bi = some ((w.1, s), .throws e)) ∧
    (∀ s a b, urlArgs E w.1 w.2 url base = (s, .ok (a, b)) →
      (E.P.parse a b = none ↔ sv = some ((w.1, s), .res .typeError)) ∧
      (E.P.parse a b = none ↔ bi = some ((w.1, s), .res .typeError)) ∧
      ∀ u, E.P.parse a b = some u →
        bi = some (({ w.1 with objs := w.1.objs ++ [.url u] }, s), .res .ok) ∧
        ∃ h' σ, sv = some ((h', s), .res .ok) ∧ h'.objs[n]? = some (.surl σ) ∧ h'.objs[n + 1]? = some (.params n) ∧
          h'.objs.length = n + 2 ∧
          (∀ c, ustep E (h', s) (.base (.get n c)) = some ((h', s), .res (.val (E.O.get u c)))) ∧
          (∀ r : FullURL.Read, FullURL.result E.O σ r = urlRead E.O u r) ∧
          ∀ m, ustep E (h', s) (.base (.pread (n + 1) m)) = some ((h', s), .res (ELIntURL.readL E.O m (E.O.params u)))) := by
  have hc : w.1.constructing = none := urun_cons E os _ rfl w rs hw
  refine ⟨fun s e h => ?_, fun s a b h => ?_⟩
  · simp only [ustep, h, and_self]
  · cases hp : E.P.parse a b with
    | none => simp [ustep, h, ELIntURL.hstep, ELIntURL.newURL, ELIntURL.argStr, hp]
    | some u =>
      obtain ⟨u', hu, hg, hho, hor, hhr⟩ := hrt a b u hp
      have hpar : E.O.params u' = E.O.params u := by simp [FullURL.Oracle.params, hg]
      have hw1 : ({ w.1 with constructing := none } : ELIntURL.Heap U) = w.1 := by rw [← hc]
      have hsv : ustep E w (.newURL .svelte url base) =
          some (({ objs := w.1.objs ++ [HObj.surl (FullURL.create E.O u')] ++ [HObj.params w.1.objs.length],
                   constructing := none }, s), .res .ok) := by
        simp only [ustep, h, ELIntURL.hstep, ELIntURL.newURL, ELIntURL.argStr, hp, hu, ELIntURL.newParamsCore,
          ELIntURL.modify_last]
        simp [FullURL.create, hpar]
      have hbi : ustep E w (.newURL .builtin url base) =
          some (({ w.1 with objs := w.1.objs ++ [.url u] }, s), .res .ok) := by
        simp only [ustep, h, ELIntURL.hstep, ELIntURL.argStr, hp]
      rw [hsv, hbi]
      refine ⟨by simp, by simp, fun v hv => ?_⟩
      cases hv
      refine ⟨rfl, _, FullURL.create E.O u', rfl, by simp, ?_, by simp, fun c => ?_, fun r => ?_, fun m => ?_⟩
      · rw [show w.1.objs.length + 1 = (w.1.objs ++ [HObj.surl (FullURL.create E.O u')]).length by simp]; exact get_last _ _
      · simp [ustep, ELIntURL.hstep, FullURL.create, hg]
      · cases r <;> simp [FullURL.result, urlRead, FullURL.create, hg, hho, hor, hhr, hpar]
      · have h1 : (w.1.objs ++ [HObj.surl (FullURL.create E.O u')] ++ [HObj.params w.1.objs.length])[w.1.objs.length + 1]? =
            some (HObj.params w.1.objs.length) := by
          rw [show w.1.objs.length + 1 = (w.1.objs ++ [HObj.surl (FullURL.create E.O u')]).length by simp]; exact get_last _ _
        have h2 : (w.1.objs ++ [HObj.surl (FullURL.create E.O u')] ++ [HObj.params w.1.objs.length])[w.1.objs.length]? =
            some (HObj.surl (FullURL.create E.O u')) := by simp
        simp only [ustep, ELIntURL.hstep, h1, h2]
        rw [show (FullURL.create E.O u').list = E.O.params u from hpar]

/-- lib.reactivity.url.constructor, "including a `URL` or `SvelteURL` object as url": the String of such an argument, as url or
    as base, is the `href` of the object. -/
theorem url_object_arg (E : Env S U) (h : ELIntURL.Heap U) (s : S) (i : Nat) :
    (∀ u, h.objs[i]? = some (.url u) → argString E h s (.hobj i) = (s, .ok (E.O.href u))) ∧
    (∀ σ, h.objs[i]? = some (.surl σ) → argString E h s (.hobj i) = (s, .ok (E.O.href σ.url))) :=
  ⟨fun u hu => by simp [argString, ELIntURL.argStr, hu], fun σ hσ => by simp [argString, ELIntURL.argStr, hσ]⟩

/-- `new SvelteURL(x)` of a `URL` or of a `SvelteURL` `x` that a program holds at number `i` and whose record the parser
    returned: the new `SvelteURL` has the same getters as `x` (`url_constructor` with `url_object_arg`). -/
theorem url_copy (E : Env S U) (hrt : Roundtrip E.O E.P) (s0 : S) (os : List UOp) (w : ELIntURL.Heap U × S) (rs : List URes)
    (hw : urun E (ELIntURL.Heap.empty, s0) os = some (w, rs)) (i : Nat) (u : U)
    (hi : w.1.objs[i]? = some (.url u) ∨ ∃ σ, w.1.objs[i]? = some (.surl σ) ∧ σ.url = u)
    (hu : ∃ a b, E.P.parse a b = some u) :
    ∃ h' σ', ustep E w (.newURL .svelte (.hobj i) none) = some ((h', w.2), .res .ok) ∧
      h'.objs[w.1.objs.length]? = some (.surl σ') ∧ ∀ r : FullURL.Read, FullURL.result E.O σ' r = urlRead E.O u r := by
  have ha : urlArgs E w.1 w.2 (.hobj i) none = (w.2, .ok (E.O.href u, none)) := by
    have : argString E w.1 w.2 (.hobj i) = (w.2, .ok (E.O.href u)) := by
      rcases hi with h | ⟨σ, h, rfl⟩
      · exact (url_object_arg E w.1 w.2 i).1 u h
      · exact (url_object_arg E w.1 w.2 i).2 σ h
    simp only [urlArgs, this]
  obtain ⟨a, b, hab⟩ := hu
  obtain ⟨u', hu', hg, hho, hor, hhr⟩ := hrt a b u hab
  obtain ⟨_, h', σ, h1, h2, _, _, _, h3, _⟩ := ((url_constructor E hrt s0 os w rs hw (.hobj i) none).2 _ _ _ ha).2.2 u' hu'
  refine ⟨h', σ, h1, h2, fun r => ?_⟩
  rw [h3]
  cases r <;> simp [urlRead, FullURL.Oracle.params, hg, hho, hor, hhr]

end Pkg20StdlibReactivity02
end SvelteStdlib
