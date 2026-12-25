/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: a host given by a table of objects,
  on which the command `reactive-ctor` runs the constructors of Pkg20StdlibReactivity02.lean and
  Pkg20StdlibReactivity02URL.lean, and the theorems about arrays of pairs and String elements on it
  (lib.reactivity.map.constructor, lib.reactivity.map.constructor-unvalidated).
-/
import SvelteStdlib.Pkg20StdlibReactivity02Proofs

namespace SvelteStdlib
namespace Pkg20StdlibReactivity02

/-- The method `return` of an iterator: absent; it ends the iterator (as for a generator); it throws. -/
inductive Ret where
  | absent
  | finish
  | throws (e : Err)
deriving DecidableEq, Repr

/-- The method `@@iterator` of an object: the values of its iterator, the exception with which it ends
    (if any), its method `return`, whether every call returns the same iterator (a generator object,
    an iterator), the name under which the calls of its methods are logged. -/
structure IterD where
  items : List Val
  fin : Option Err := none
  ret : Ret := .absent
  shared : Bool := false
  log : Option String := none

/-- An object of a program: its iterator, or an exception of GetIterator, or neither; its properties in
    order, with their attribute [[Enumerable]] and the value or the exception of their getter; the
    result of ToString, and the name under which the calls of its method `toString` are logged. -/
structure ObjD where
  iter : Option (Except Err IterD) := none
  props : List (Key × Bool × Except Err Val) := []
  toStr : Except Err String := .ok "[object Object]"
  strLog : Option String := none

/-- An iterator: what it still gives. -/
structure Cur where
  rest : List Val
  fin : Option Err := none
  ret : Ret := .absent
  log : Option String := none

/-- The state of a program: its iterators, the iterators of the objects that return the same one, the
    log. -/
structure TS where
  iters : List Cur := []
  shared : List (Nat × Nat) := []
  log : List String := []

def TS.say (s : TS) (tag : Option String) (ev : String) : TS :=
  match tag with
  | some t => { s with log := s.log ++ [t ++ "." ++ ev] }
  | none => s

/-- The code points of a String, which its iterator gives (code points; the model has no lone
    surrogates). -/
def codePoints (s : String) : List Val := s.toList.map fun c => .str (String.singleton c)

def TS.push (s : TS) (c : Cur) : TS × GetIter := ({ s with iters := s.iters ++ [c] }, .iter s.iters.length)

/-- GetIterator: Strings, and the objects of the table. -/
def tGetIter (objs : List ObjD) (s : TS) : Val → TS × GetIter
  | .str x => s.push ⟨codePoints x, none, .absent, none⟩
  | .obj i => match (objs[i]?).bind ObjD.iter with
    | none => (s, .notIterable)
    | some (.error e) => (s, .throws e)
    | some (.ok d) =>
      let s := s.say d.log "iterator"
      match if d.shared then alookup s.shared i else none with
      | some it => (s, .iter it)
      | none =>
        let r := s.push ⟨d.items, d.fin, d.ret, d.log⟩
        ({ r.1 with shared := if d.shared then s.shared ++ [(i, s.iters.length)] else s.shared }, r.2)
  | _ => (s, .notIterable)

def tNext (s : TS) (it : Nat) : TS × Step :=
  match s.iters[it]? with
  | none => (s, .done)
  | some c =>
    let s := s.say c.log "next"
    match c.rest, c.fin with
    | v :: r, _ => ({ s with iters := s.iters.set it { c with rest := r } }, .value v)
    | [], some e => ({ s with iters := s.iters.set it { c with fin := none } }, .throws e)
    | [], none => (s, .done)

def tClose (s : TS) (it : Nat) : TS × Option Err :=
  match s.iters[it]? with
  | none => (s, none)
  | some c => match c.ret with
    | .absent => (s, none)
    | .finish => ({ s.say c.log "return" with iters := s.iters.set it { c with rest := [], fin := none } }, none)
    | .throws e => (s.say c.log "return", some e)

/-- ToString of a Number is given for the integers. -/
def tToStr (objs : List ObjD) : Val → Except Err String
  | .undef => .ok "undefined" | .null => .ok "null" | .bool b => .ok (toString b) | .num n => .ok (toString n)
  | .negZero => .ok "0" | .nan => .ok "NaN" | .bigint n => .ok (toString n) | .str s => .ok s
  | .sym _ => .error .typeError
  | .obj i => match objs[i]? with
    | some d => d.toStr
    | none => .ok ""

def propsOf (objs : List ObjD) : Val → List (Key × Bool × Except Err Val)
  | .obj i => ((objs[i]?).map ObjD.props).getD []
  | _ => []

/-- The log after ToString: the method of an object is called once. -/
def sayStr (objs : List ObjD) (s : TS) : Val → TS
  | .obj i => s.say ((objs[i]?).bind ObjD.strLog) "toString"
  | _ => s

/-- The host of a table of objects. -/
def tableHost (objs : List ObjD) : Host TS where
  getIter := tGetIter objs
  next := tNext
  close := tClose
  get s v k := (s, match alookup (propsOf objs v) k with
    | some p => p.2
    | none => .ok .undef)
  toStr s v := (sayStr objs s v, tToStr objs v)
  ownKeys s v := (s, .ok (akeys (propsOf objs v)))
  enumerable s v k := (s, .ok (((alookup (propsOf objs v) k).map (·.1)).getD false))

/-! ### String elements -/

theorem get_last {α : Type} (l : List α) (x : α) : (l ++ [x])[l.length]? = some x := by simp

/-- lib.reactivity.map.constructor-unvalidated: in production mode a String of two or more code points as an
    element adds the first one as the key and the second one as the value (`'ab'` adds the key
    `'a'` with the value `'b'`), for every program of the table and every String. -/
theorem string_element (objs : List ObjD) (s : TS) (x : String) (a b : Char) (r : List Char) (hx : x.toList = a :: b :: r) :
    ∃ s', destructure (tableHost objs) s (.str x) =
      (s', .ok (.str (String.singleton a), .str (String.singleton b))) := by
  simp only [destructure, getIterator, tableHost, tGetIter, TS.push, tNext, get_last, codePoints, hx, List.map_cons,
    TS.say, List.getElem?_set_self (show s.iters.length < (s.iters ++ [_]).length by simp), tClose]
  simp

/-- The built-in constructor, and so development mode, rejects every element that is a String. -/
theorem string_element_native {S : Type} (H : Host S) (s : S) (x : String) :
    entryOf H s (.str x) = (s, .error .typeError) := rfl

/-! ### Arrays of pairs -/

/-- An object of the table that is an array: its elements are its iteration (a new iterator for each call,
    without a method `return`) and its properties "0", "1", .... -/
def IsArray (d : ObjD) (l : List Val) : Prop :=
  d.iter = some (.ok { items := l }) ∧
    ∀ (n : Nat) (v : Val), l[n]? = some v → alookup d.props (.str (toString n)) = some (true, .ok v)

/-- An array of two elements is read as the same entry by step 9.a.i and by the built-in constructor. -/
theorem pair_read (objs : List ObjD) (m : Mode) (s : TS) (i : Nat) (d : ObjD) (k v : Val) (hi : objs[i]? = some d)
    (hd : IsArray d [k, v]) :
    ∃ s', readerOf (entryOf (tableHost objs)) (destructure (tableHost objs)) m s (.obj i) = (s', .ok (k, v)) ∧
      ∀ (j : Nat) (c : Cur), s.iters[j]? = some c → s'.iters[j]? = some c := by
  have h0 : alookup d.props (.str "0") = some (true, .ok k) := hd.2 0 k rfl
  have h1 : alookup d.props (.str "1") = some (true, .ok v) := hd.2 1 v rfl
  have hn : entryOf (tableHost objs) s (.obj i) = (s, .ok (k, v)) := by
    simp [entryOf, Val.isObject, tableHost, propsOf, hi, h0, h1]
  cases m
  case prod =>
    refine ⟨{ s with iters := s.iters ++ [{ rest := [] }] }, ?_, fun j c hj => ?_⟩
    · simp [readerOf, destructure, getIterator, tableHost, tGetIter, hi, hd.1, TS.push, TS.say, tNext, tClose]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj
  all_goals exact ⟨s, hn, fun _ _ h => h⟩

theorem pairs_items (objs : List ObjD) (m : Mode) (it : Nat) : ∀ (is : List Nat) (L : List (Val × Val)) (s : TS),
    is.length = L.length →
    (∀ (n i : Nat) (p : Val × Val), is[n]? = some i → L[n]? = some p → ∃ d, objs[i]? = some d ∧ IsArray d [p.1, p.2]) →
    s.iters[it]? = some { rest := is.map Val.obj } →
    ∃ s1, Items (tableHost objs) (fun s v => some (readerOf (entryOf (tableHost objs)) (destructure (tableHost objs)) m s v)) it s L s1 ∧
      s1.iters[it]? = some { rest := [] }
  | [], [], s, _, _, h => ⟨s, .nil s, h⟩
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | i :: is, p :: L, s, hl, hp, h => by
    obtain ⟨d, hd, ha⟩ := hp 0 i p rfl rfl
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    have hn : (tableHost objs).next s it =
        ({ s with iters := s.iters.set it { rest := is.map Val.obj } }, .value (.obj i)) := by
      simp only [tableHost, tNext, h, List.map_cons, TS.say]
    obtain ⟨s2, hr, hk⟩ := pair_read objs m { s with iters := s.iters.set it { rest := is.map Val.obj } } i d p.1 p.2 hd ha
    have h2 := hk it _ (List.getElem?_set_self hlt)
    obtain ⟨s3, h3, h4⟩ := pairs_items objs m it is L s2 (by simpa using hl)
      (fun n j q hn hq => hp (n + 1) j q (by simpa using hn) (by simpa using hq)) h2
    exact ⟨s3, .cons hn (by rw [hr]) h3, h4⟩

/-- lib.reactivity.map.constructor for `new SvelteMap([[k1, v1], [k2, v2], ...])`, for all lists of pairs, whatever else
    the program contains, in both variants and both modes: the map has the entries of the array, in order (`contents`:
    a repeated key keeps its place and takes the last value). -/
theorem map_of_arrays (objs : List ObjD) (m : Mode) (s : TS) (i : Nat) (d : ObjD) (is : List Nat) (L : List (Val × Val))
    (hi : objs[i]? = some d) (hd : IsArray d (is.map Val.obj)) (hl : is.length = L.length)
    (hp : ∀ (n j : Nat) (p : Val × Val), is[n]? = some j → L[n]? = some p → ∃ d, objs[j]? = some d ∧ IsArray d [p.1, p.2]) :
    ∃ s' o, (∀ fuel, L.length < fuel → newMap (tableHost objs) m fuel s (some (.obj i)) = some (s', .ok o)) ∧
      ∀ r, o.read r = SMap.builtin r (contents L) := by
  have hg : (tableHost objs).getIter s (.obj i) = ({ s with iters := s.iters ++ [{ rest := is.map Val.obj }] }, .iter s.iters.length) := by
    simp only [tableHost, tGetIter, hi, Option.bind_some, hd.1, TS.push, TS.say, Bool.false_eq_true, ite_false]
  obtain ⟨s1, h1, h2⟩ := pairs_items objs m s.iters.length is L { s with iters := s.iters ++ [{ rest := is.map Val.obj }] }
    hl hp (get_last _ _)
  have hn : (tableHost objs).next s1 s.iters.length = (s1, .done) := by
    simp only [tableHost, tNext, h2, TS.say]
  have hs : ¬ Skipped m (some (.obj i)) := by cases m <;> simp [Skipped, Val.truthy]
  obtain ⟨o, ho, hr, _⟩ := (map_constructor (tableHost objs) (m := m) (s := s) (s' := s1) (arg := some (.obj i))).1 L
    (by unfold MapGives Gives; rw [ite_eq_right hs]; exact ⟨_, _, _, hg, h1, hn⟩)
  exact ⟨s1, o, ho, hr⟩

/-! ### Arrays of any elements -/

/-- The iteration of an array whose elements `vs` are read as `L`, by a reader that leaves the other iterators. -/
theorem array_items {β : Type} (objs : List ObjD) (rd : Reader TS β) (it : Nat) : ∀ (vs : List Val) (L : List (Val × β)) (s : TS),
    vs.length = L.length →
    (∀ (n : Nat) (v : Val) (p : Val × β), vs[n]? = some v → L[n]? = some p → ∀ s : TS, ∃ s', rd s v = (s', .ok p) ∧
      ∀ (j : Nat) (c : Cur), s.iters[j]? = some c → s'.iters[j]? = some c) →
    s.iters[it]? = some { rest := vs } →
    ∃ s1, Items (tableHost objs) (fun s v => some (rd s v)) it s L s1 ∧ s1.iters[it]? = some { rest := [] }
  | [], [], s, _, _, h => ⟨s, .nil s, h⟩
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | v :: vs, p :: L, s, hl, hp, h => by
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    have hn : (tableHost objs).next s it = ({ s with iters := s.iters.set it { rest := vs } }, .value v) := by
      simp only [tableHost, tNext, h, TS.say]
    obtain ⟨s2, hr, hk⟩ := hp 0 v p rfl rfl { s with iters := s.iters.set it { rest := vs } }
    have h2 := hk it _ (List.getElem?_set_self hlt)
    obtain ⟨s3, h3, h4⟩ := array_items objs rd it vs L s2 (by simpa using hl)
      (fun n v q hn hq => hp (n + 1) v q (by simpa using hn) (by simpa using hq)) h2
    exact ⟨s3, .cons hn (by rw [hr]) h3, h4⟩

theorem array_iterates {β : Type} (objs : List ObjD) (rd : Reader TS β) (s : TS) (i : Nat) (d : ObjD) (vs : List Val)
    (L : List (Val × β)) (hi : objs[i]? = some d) (hd : d.iter = some (.ok { items := vs })) (hl : vs.length = L.length)
    (hp : ∀ (n : Nat) (v : Val) (p : Val × β), vs[n]? = some v → L[n]? = some p → ∀ s : TS, ∃ s', rd s v = (s', .ok p) ∧
      ∀ (j : Nat) (c : Cur), s.iters[j]? = some c → s'.iters[j]? = some c) :
    ∃ s1, Iterates (tableHost objs) (fun s v => some (rd s v)) s (.obj i) L s1 := by
  have hg : (tableHost objs).getIter s (.obj i) = ({ s with iters := s.iters ++ [{ rest := vs }] }, .iter s.iters.length) := by
    simp only [tableHost, tGetIter, hi, Option.bind_some, hd, TS.push, TS.say, Bool.false_eq_true, ite_false]
  obtain ⟨s1, h1, h2⟩ := array_items objs rd s.iters.length vs L { s with iters := s.iters ++ [{ rest := vs }] } hl hp (get_last _ _)
  exact ⟨s1, _, _, _, hg, h1, by simp only [tableHost, tNext, h2, TS.say]⟩

/-- lib.reactivity.set.constructor for `new SvelteSet([v1, v2, ...])`, for all arrays of any values, in both variants and
    both modes: the distinct values in order of first occurrence. -/
theorem set_of_array (objs : List ObjD) (m : Mode) (s : TS) (i : Nat) (d : ObjD) (vs : List Val)
    (hi : objs[i]? = some d) (hd : d.iter = some (.ok { items := vs })) :
    ∃ s' o, (∀ fuel, vs.length < fuel → newSet (tableHost objs) m fuel s (some (.obj i)) = some (s', .ok o)) ∧
      o.read .keys = .keys (firstOcc (vs.map Val.canon)) ∧
      (∀ k, o.read (.has k) = .bool (decide (k ∈ firstOcc (vs.map Val.canon)))) ∧
      o.read .size = .num (firstOcc (vs.map Val.canon)).length := by
  obtain ⟨s1, h1⟩ := array_iterates objs (element (tableHost objs)) s i d vs (vs.map fun v => (v, ())) hi hd (by simp)
    (fun n v p hv hp s => ⟨s, by simp [hv] at hp; subst hp; rfl, fun _ _ h => h⟩)
  have hs : ¬ Skipped m (some (.obj i)) := by cases m <;> simp [Skipped, Val.truthy]
  have hr : readerOf (element (tableHost objs)) (element (tableHost objs)) m = element (tableHost objs) := by cases m <;> rfl
  obtain ⟨o, ho, h2, h3, h4, _⟩ := (set_constructor (tableHost objs) (m := m) (s := s) (s' := s1) (arg := some (.obj i))).1 vs
    (by unfold SetGives Gives; rw [ite_eq_right hs, hr]; exact h1)
  exact ⟨s1, o, ho, h2, h3, h4⟩

/-- lib.reactivity.map.constructor-unvalidated, `new SvelteMap(['ab', ...])` in production mode, for all arrays of Strings
    of two or more code points: the map has the first code point of every element as a key, with the second one as its value. -/
theorem map_prod_of_strings (objs : List ObjD) (s : TS) (i : Nat) (d : ObjD) (xs : List (Char × Char × List Char))
    (hi : objs[i]? = some d)
    (hd : d.iter = some (.ok { items := xs.map fun x => .str (String.ofList (x.1 :: x.2.1 :: x.2.2)) })) :
    ∃ s' o, (∀ fuel, xs.length < fuel → newMap (tableHost objs) .prod fuel s (some (.obj i)) = some (s', .ok o)) ∧
      ∀ r, o.read r = SMap.builtin r (contents (xs.map fun x => (.str (String.singleton x.1), .str (String.singleton x.2.1)))) := by
  obtain ⟨s1, h1⟩ := array_iterates objs (destructure (tableHost objs)) s i d _
    (xs.map fun x => (Val.str (String.singleton x.1), Val.str (String.singleton x.2.1))) hi hd (by simp)
    (fun n v p hv hp s => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hv hp
      obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨y, hy, rfl⟩ := hp
      rw [hx] at hy; cases hy
      refine ⟨{ s with iters := s.iters ++ [⟨x.2.2.map fun c => .str (String.singleton c), none, .absent, none⟩] }, ?_, fun j c hj => ?_⟩
      · simp [destructure, getIterator, tableHost, tGetIter, TS.push, tNext, codePoints, TS.say, tClose]
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj)
  obtain ⟨o, ho, h2, _⟩ := (map_constructor (tableHost objs) (m := .prod) (s := s) (s' := s1) (arg := some (.obj i))).1 _
    ((map_prod_gives (tableHost objs) s s1 (.obj i) rfl _).mpr h1)
  exact ⟨s1, o, fun fuel hf => ho fuel (by simpa using hf), h2⟩

end Pkg20StdlibReactivity02
end SvelteStdlib
