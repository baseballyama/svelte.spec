/-
  Annex D.6 (SvelteRender): the list that an each block iterates over (EachCollectionToList,
  sec-eachcollectiontolist), for every class of values of `Pkg09ControlFlow05Values.lean`:
  arrays and state proxies of arrays (each.collection.array), `null` and `undefined`
  (each.collection.nullish), iterables (each.collection.iterable), array-like objects
  (each.collection.array-like) and all other values (each.collection.other); and what
  the block does with the list. The list is the one that `mount` and `update` use: the field
  `list` of `ctxOf oracle E`, in production mode and in development mode.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow05Values

namespace SvelteRender.Pkg09ControlFlow05

open SvelteCore

set_option linter.unusedSimpArgs false

variable (E : Env JV JHeap)

/-- An exception of a pure computation as an abrupt completion of rendering
    (sec-algorithm-completions). -/
def lift {α : Type} : Except JV α → R JV α
  | .ok a => .ok a
  | .error e => .error (.js e)

/-! ## Auxiliary facts -/

theorem mapM_ok {ε α β : Type} (f : α → Except ε β) (g : α → β) (l : List α)
    (h : ∀ a ∈ l, f a = .ok (g a)) : l.mapM f = .ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem toLength_nat (n : Nat) (h : n ≤ maxSafe) : toLength (.num (.fin (n : Nat))) = .ok n := by
  have : ((n : Nat) : Rat).floor = (n : Int) := Rat.floor_intCast (n : Int)
  simp only [toLength, toNum, Except.map, JNum.toLength, this, Int.toNat_natCast]
  rw [Nat.min_eq_left h]

theorem getV_ok {v : JV} (h : nullish v = false) (k : PKey) : getV v k = .ok (prop v k) := by
  simp [getV, h]

/-- Reading a value as an array-like (LengthOfArrayLike, then the properties at the indices below
    the length). -/
theorem readArrayLike_ok {v : JV} {n : Nat} (h : nullish v = false)
    (hn : toLength (prop v (.name "length")) = .ok n) :
    readArrayLike v = .ok ((List.range n).map fun i => prop v (.idx i)) := by
  simp only [readArrayLike, getV_ok h, bind, Except.bind, hn]
  exact mapM_ok _ _ _ (fun i _ => rfl)

theorem range_map_get (xs : List JV) :
    ((List.range xs.length).map fun i => xs[i]?.getD .undef) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [h2]

theorem readArrayLike_arr (i : Nat) (xs : List JV) (h : xs.length ≤ maxLen) :
    readArrayLike (.arr i xs) = .ok xs := by
  rw [readArrayLike_ok (n := xs.length) rfl]
  · simp only [prop]
    rw [range_map_get]
  · simp only [prop, ite_true]
    exact toLength_nat _ (Nat.le_trans h (by decide))

theorem arrayFrom_length {h : JHeap} {v : JV} {xs : List JV} (hx : arrayFrom h v = .ok xs) :
    xs.length ≤ maxLen := by
  unfold arrayFrom at hx
  split at hx
  · cases hx
  · rename_i hv
    split at hx
    · rename_i it _
      cases hr : it.run with
      | error e => rw [hr] at hx; cases hx
      | ok ys =>
        rw [hr] at hx
        simp only [bind, Except.bind] at hx
        split at hx
        · cases hx
        · cases hx; omega
    · have hv' : nullish v = false := by simpa using hv
      rw [getV_ok hv'] at hx
      simp only [bind, Except.bind] at hx
      cases hl : toLength (prop v (.name "length")) with
      | error e => rw [hl] at hx; cases hx
      | ok n =>
        rw [hl] at hx
        simp only at hx
        split at hx
        · cases hx
        · rw [mapM_ok _ (fun i => prop v (.idx i)) _ (fun i _ => getV_ok hv' _)] at hx
          cases hx
          simp; omega

/-! ## EachCollectionToList -/

/-- **EachCollectionToList** (sec-eachcollectiontolist) on the values of the model: the elements
    of an array read by index, no element for a nullish value, and otherwise the elements of
    `%Array.from%`. This is what the oracle computation of `ctxOf`, with its new array and its
    second pass over that array, amounts to. -/
theorem list_eq (v : JV) : (ctxOf oracle E).list v =
    lift (if isArray v then readArrayLike v
      else if nullish v then .ok [] else arrayFrom E.heap v) := by
  have hnull : ∀ v : JV, isNullish oracle v = nullish v := by intro v; cases v <;> rfl
  have hnarr : ∀ v : JV, isArray v = true → nullish v = false := by
    intro v; cases v <;> simp [isArray, nullish]
  have harr : oracle.isArray E.heap v = isArray v := rfl
  have hread : ∀ (w : JV) (hp : JHeap), (oracle.listFromArrayLike (m := OM JV JHeap) (host []) w) hp =
      (lift (readArrayLike w)).map (fun xs => (xs, hp)) := by
    intro w hp
    show (liftE (readArrayLike w) : OM JV JHeap (List JV)) hp = _
    cases readArrayLike w <;> rfl
  have hcall : oracle.call (m := OM JV JHeap) (host []) (oracle.intrinsic "%Array.from%")
        (oracle.intrinsic "%Array%") [v] E.heap =
      (lift (arrayFrom E.heap v)).map
        (fun xs => (.arr E.heap.fresh xs, { E.heap with fresh := E.heap.fresh + 1 })) := by
    show ((do
      let xs ← liftE (arrayFrom E.heap v)
      pure (.arr (← alloc (host [])) xs)) : OM JV JHeap JV) E.heap = _
    cases arrayFrom E.heap v <;> rfl
  have hget : (host (V := JV) (H := JHeap) []).getHeap = get := rfl
  have hbind : ∀ {α β : Type} (x : OM JV JHeap α) (f : α → OM JV JHeap β) (hp : JHeap),
      StateT.bind x f hp = (x hp).bind (fun r => f r.1 r.2) := by
    intro α β x f hp; rfl
  simp only [ctxOf, runO, hget, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, Except.bind, harr, hnull]
  have hfin : ∀ (w : JV) (hp : JHeap), Except.map Prod.fst
      ((if nullish w = true then StateT.pure [] else oracle.listFromArrayLike (host []) w :
        OM JV JHeap (List JV)) hp) = lift (if nullish w then .ok [] else readArrayLike w) := by
    intro w hp
    cases hw : nullish w with
    | true => rfl
    | false =>
      show Except.map Prod.fst (oracle.listFromArrayLike (m := OM JV JHeap) (host []) w hp) = _
      rw [hread]
      cases readArrayLike w <;> rfl
  cases ha : isArray v with
  | true =>
    refine (hfin v E.heap).trans ?_
    rw [hnarr v ha]; rfl
  | false =>
    cases hn : nullish v with
    | true =>
      refine (hfin v E.heap).trans ?_
      rw [hn]; rfl
    | false =>
      show Except.map Prod.fst ((oracle.call (m := OM JV JHeap) (host [])
        (oracle.intrinsic "%Array.from%") (oracle.intrinsic "%Array%") [v] E.heap).bind _) = _
      rw [hcall]
      cases hx : arrayFrom E.heap v with
      | error e => rfl
      | ok xs =>
        refine (hfin (.arr E.heap.fresh xs) _).trans ?_
        show lift (readArrayLike _) = _
        rw [readArrayLike_arr _ xs (arrayFrom_length hx)]
        rfl

/-- The list does not depend on the mode (sec-eachcollectiontolist). -/
theorem list_mode (dev : Bool) (v : JV) :
    (modeCtx oracle E dev).list v = (ctxOf oracle E).list v := by cases dev <;> rfl

/-! ### Arrays -/

/-- **each.collection.array**, for an Array with the elements `xs`: the list is `xs`, its elements
    at the indices 0 to `length - 1`, in order. (`maxLen`, 2^32 - 1, is the largest length that an
    Array can have, ECMA-262 10.4.2.) -/
theorem list_array (i : Nat) (xs : List JV) (h : xs.length ≤ maxLen) :
    (ctxOf oracle E).list (.arr i xs) = .ok xs := by
  rw [list_eq]
  simp only [isArray, ite_true, readArrayLike_arr i xs h, lift]

theorem readArrayLike_arrOwn (i : Nat) (xs : List JV) (it : Option Nat) :
    readArrayLike (.arrOwn i xs it) = readArrayLike (.arr i xs) := by
  simp only [readArrayLike, getV_ok (v := .arr i xs) rfl, getV_ok (v := .arrOwn i xs it) rfl, prop]

/-- **each.collection.array**, for an Array whose `@@iterator` property is replaced by another method
    or by undefined: the elements are still those at the indices, not the values of the iterator. -/
theorem list_array_own (i : Nat) (xs : List JV) (it : Option Nat) (h : xs.length ≤ maxLen) :
    (ctxOf oracle E).list (.arrOwn i xs it) = .ok xs := by
  rw [list_eq]
  simp only [isArray, ite_true, readArrayLike_arrOwn, readArrayLike_arr i xs h, lift]

theorem readArrayLike_proxy (i : Nat) (v : JV) (h : nullish v = false) :
    readArrayLike (.proxy i v) = readArrayLike v := by
  simp only [readArrayLike, getV_ok h, getV_ok (v := .proxy i v) rfl, prop]

/-- **each.collection.array**, for a state proxy: the list of a proxy of an array (of a proxy, and
    so on) is the list of its target. -/
theorem list_proxy_array (i : Nat) (v : JV) (h : isArray v = true) :
    (ctxOf oracle E).list (.proxy i v) = (ctxOf oracle E).list v := by
  rw [list_eq, list_eq]
  have hn : nullish v = false := by cases v <;> simp_all [isArray, nullish]
  simp only [isArray, h, ite_true, readArrayLike_proxy i v hn]

/-- The elements of an array, possibly behind state proxies (each.collection.array). -/
def elements : JV → List JV
  | .arr _ xs => xs
  | .arrOwn _ xs _ => xs
  | .proxy _ t => elements t
  | _ => []

/-- **each.collection.array**: for every value that IsArray accepts, an Array or a state proxy of
    one, the list has `length` elements, and the element at each position `j` below `length` is
    the property `j` of the collection. -/
theorem list_isArray : ∀ (v : JV), isArray v = true → (elements v).length ≤ maxLen →
    ∃ n : Nat, prop v (.name "length") = .num (.fin (n : Nat)) ∧
      (ctxOf oracle E).list v = .ok ((List.range n).map fun j => prop v (.idx j)) ∧
      (ctxOf oracle E).list v = .ok (elements v)
  | .arr i xs, _, hl => by
    refine ⟨xs.length, by simp [prop], ?_, list_array E i xs hl⟩
    rw [list_array E i xs hl]
    simp only [prop, range_map_get]
  | .arrOwn i xs it, _, hl => by
    refine ⟨xs.length, by simp [prop], ?_, list_array_own E i xs it hl⟩
    rw [list_array_own E i xs it hl]
    simp only [prop, range_map_get]
  | .proxy i t, h, hl => by
    simp only [isArray] at h
    obtain ⟨n, h1, h2, h3⟩ := list_isArray t h hl
    exact ⟨n, h1, by rw [list_proxy_array E i t h, h2]; rfl,
      by rw [list_proxy_array E i t h, h3]; rfl⟩

/-! ### Nullish values -/

/-- **each.collection.nullish**: the list of `null` and of `undefined` is empty. -/
theorem list_nullish (v : JV) (h : v = .null ∨ v = .undef) : (ctxOf oracle E).list v = .ok [] := by
  rw [list_eq]
  rcases h with rfl | rfl <;> rfl

/-! ### Iterables -/

/-- What the loop over an iterator gives: the values of the calls from `i` on that produce a
    value, up to the call that ends the iteration (ECMA-262 23.1.2.1 step 6.e). -/
theorem collect_ok (it : JIter) (i : {i : Nat // it.Ends i}) (xs : List JV) :
    it.collect i = .ok xs ↔
      (∀ j (h : j < xs.length), it.next (i.1 + j) = .yield xs[j]) ∧
        it.next (i.1 + xs.length) = .done := by
  induction i using JIter.collect.induct (it := it) generalizing xs with
  | case1 i v hv ih =>
    rw [JIter.collect]
    split
    · rename_i w hw
      rw [hv] at hw; cases hw
      cases xs with
      | nil =>
        constructor
        · intro h
          simp only [bind, Except.bind] at h
          split at h <;> cases h
        · rintro ⟨-, h⟩
          simp only [List.length_nil, Nat.add_zero] at h
          rw [hv] at h; cases h
      | cons x xs =>
        constructor
        · intro h
          simp only [bind, Except.bind] at h
          split at h
          · cases h
          · rename_i vs hvs
            cases h
            obtain ⟨h1, h2⟩ := (ih xs).1 hvs
            refine ⟨fun j hj => ?_, ?_⟩
            · cases j with
              | zero => simpa using hv
              | succ j =>
                have := h1 j (by simpa using hj)
                simp only at this
                rw [show i.1 + (j + 1) = i.1 + 1 + j from by omega, this]
                rfl
            · simp only at h2
              rw [show i.1 + (v :: xs).length = i.1 + 1 + xs.length from by simp; omega]
              exact h2
        · rintro ⟨h1, h2⟩
          have hx := h1 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at hx
          rw [hv] at hx; cases hx
          have := (ih xs).2 ⟨fun j hj => by
              have := h1 (j + 1) (by simpa using hj)
              simp only
              rw [show i.1 + 1 + j = i.1 + (j + 1) from by omega, this]
              rfl, by
              simp only
              rw [show i.1 + 1 + xs.length = i.1 + (v :: xs).length from by simp; omega]
              exact h2⟩
          rw [this]; rfl
    · rename_i hw; rw [hv] at hw; cases hw
    · rename_i e hw; rw [hv] at hw; cases hw
  | case2 i hv =>
    rw [JIter.collect]
    split
    · rename_i w hw; rw [hv] at hw; cases hw
    · constructor
      · intro h; cases h
        exact ⟨fun j hj => by simp at hj, by simpa using hv⟩
      · rintro ⟨h1, h2⟩
        cases xs with
        | nil => rfl
        | cons x xs =>
          have := h1 0 (by simp)
          rw [Nat.add_zero, hv] at this; cases this
    · rename_i e hw; rw [hv] at hw; cases hw
  | case3 i e hv =>
    rw [JIter.collect]
    split
    · rename_i w hw; rw [hv] at hw; cases hw
    · rename_i hw; rw [hv] at hw; cases hw
    · constructor
      · intro h; cases h
      · rintro ⟨h1, h2⟩
        cases xs with
        | nil => rw [List.length_nil, Nat.add_zero, hv] at h2; cases h2
        | cons x xs =>
          have := h1 0 (by simp)
          rw [Nat.add_zero, hv] at this; cases this

/-- The values that an iterator produces: `run` gives `xs` exactly when the calls 0 to
    `xs.length - 1` of `next` produce the elements of `xs` and the next call ends the iteration
    (ECMA-262 7.4, each.collection.iterable). -/
theorem run_ok (it : JIter) (xs : List JV) :
    it.run = .ok xs ↔ (∀ j (h : j < xs.length), it.next j = .yield xs[j]) ∧
      it.next xs.length = .done := by
  simp only [JIter.run, collect_ok, Nat.zero_add]

/-- `run` throws `e` exactly when some call of `next` throws `e` after calls that all produced a
    value (ECMA-262 7.4, each.collection.iterable). -/
theorem collect_error (it : JIter) (i : {i : Nat // it.Ends i}) (e : JV) :
    it.collect i = .error e ↔
      ∃ n, it.next (i.1 + n) = .throw e ∧ ∀ j, j < n → (it.next (i.1 + j)).goesOn = true := by
  induction i using JIter.collect.induct (it := it) with
  | case1 i v hv ih =>
    rw [JIter.collect]
    split
    · rename_i w hw
      rw [hv] at hw; cases hw
      have : (do let vs ← it.collect ⟨i.1 + 1, i.2.succ (by rw [hv]; rfl)⟩; pure (v :: vs) :
          Except JV (List JV)) = .error e ↔
          it.collect ⟨i.1 + 1, i.2.succ (by rw [hv]; rfl)⟩ = .error e := by
        cases it.collect ⟨i.1 + 1, i.2.succ (by rw [hv]; rfl)⟩ <;>
          simp [bind, Except.bind, pure, Except.pure]
      rw [this, ih]
      constructor
      · rintro ⟨n, h1, h2⟩
        refine ⟨n + 1, by rw [← h1]; congr 1; simp only; omega, fun j hj => ?_⟩
        cases j with
        | zero => rw [Nat.add_zero, hv]; rfl
        | succ j =>
          have := h2 j (by omega)
          rw [← this]; congr 2; simp only; omega
      · rintro ⟨n, h1, h2⟩
        cases n with
        | zero => rw [Nat.add_zero, hv] at h1; cases h1
        | succ n =>
          refine ⟨n, by rw [← h1]; congr 1; simp only; omega, fun j hj => ?_⟩
          have := h2 (j + 1) (by omega)
          rw [← this]; congr 2; simp only; omega
    · rename_i hw; rw [hv] at hw; cases hw
    · rename_i e hw; rw [hv] at hw; cases hw
  | case2 i hv =>
    rw [JIter.collect]
    split
    · rename_i w hw; rw [hv] at hw; cases hw
    · constructor
      · intro h; cases h
      · rintro ⟨n, h1, h2⟩
        cases n with
        | zero => rw [Nat.add_zero, hv] at h1; cases h1
        | succ n => have := h2 0 (by omega); rw [Nat.add_zero, hv] at this; cases this
    · rename_i e hw; rw [hv] at hw; cases hw
  | case3 i e' hv =>
    rw [JIter.collect]
    split
    · rename_i w hw; rw [hv] at hw; cases hw
    · rename_i hw; rw [hv] at hw; cases hw
    · rename_i e'' hw
      rw [hv] at hw; cases hw
      constructor
      · intro h; cases h
        exact ⟨0, hv, fun j hj => by omega⟩
      · rintro ⟨n, h1, h2⟩
        cases n with
        | zero => rw [Nat.add_zero, hv] at h1; cases h1; rfl
        | succ n => have := h2 0 (by omega); rw [Nat.add_zero, hv] at this; cases this

theorem ofList_run (xs : List JV) : (JIter.ofList xs).run = .ok xs := by
  rw [run_ok]
  exact ⟨fun j h => by simp [JIter.ofList, h], by simp [JIter.ofList]⟩

/-- EachCollectionToList of an iterable is what the loop over its iterator gives. -/
theorem list_iter {v : JV} {it : JIter} (ha : isArray v = false)
    (hi : iteratorOf E.heap v = some it) :
    (ctxOf oracle E).list v =
      lift (it.run.bind fun xs => if maxLen < xs.length then .error (err "RangeError") else .ok xs) := by
  have hn : nullish v = false := by cases v <;> simp_all [iteratorOf, nullish]
  rw [list_eq]
  simp only [ha, hn, Bool.false_eq_true, ite_false, arrayFrom, hi]
  rfl

/-- **each.collection.iterable**: when the collection is not an array and has an iterator, the list
    is `xs` exactly when the successive calls of `next` of the iterator produce the elements of
    `xs`, in order, and then end the iteration (and `xs` is not longer than an Array can be). -/
theorem list_iterable {v : JV} {it : JIter} (ha : isArray v = false)
    (hi : iteratorOf E.heap v = some it) (xs : List JV) :
    (ctxOf oracle E).list v = .ok xs ↔
      (∀ j (h : j < xs.length), it.next j = .yield xs[j]) ∧ it.next xs.length = .done ∧
        xs.length ≤ maxLen := by
  rw [list_iter E ha hi, ← and_assoc, ← run_ok]
  cases hr : it.run with
  | error e => simp [Except.bind, lift]
  | ok ys =>
    simp only [Except.bind]
    split
    · simp only [lift, Except.ok.injEq, reduceCtorEq, false_iff, not_and]
      rintro rfl; omega
    · simp only [lift, Except.ok.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, by omega⟩
      · exact fun h => h.1

/-- An exception thrown by a call of `next` is the exception of the block (the `?` of
    sec-eachcollectiontolist step 3; each.collection.iterable). -/
theorem list_iterable_throw {v : JV} {it : JIter} (ha : isArray v = false)
    (hi : iteratorOf E.heap v = some it) {n : Nat} {e : JV} (hn : it.next n = .throw e)
    (hb : ∀ j, j < n → (it.next j).goesOn = true) :
    (ctxOf oracle E).list v = .error (.js e) := by
  rw [list_iter E ha hi]
  have : it.run = .error e := by
    rw [JIter.run, collect_error]
    exact ⟨n, by simpa using hn, fun j hj => by simpa using hb j hj⟩
  rw [this]; rfl

/-- **each.collection.iterable**, for a Set: its elements in insertion order. -/
theorem list_set (i : Nat) (xs : List JV) (h : xs.length ≤ maxLen) :
    (ctxOf oracle E).list (.set i xs) = .ok xs := by
  rw [list_iter E rfl rfl, ofList_run]
  simp [Except.bind, lift, Nat.not_lt.2 h]

/-- **each.collection.iterable**, for a Map: one array `[key, value]` per entry, in insertion
    order. -/
theorem list_map (i : Nat) (kvs : List (JV × JV)) (h : kvs.length ≤ maxLen) :
    ∃ xs, (ctxOf oracle E).list (.map i kvs) = .ok xs ∧ xs.length = kvs.length ∧
      ∀ (j : Nat) (hj : j < kvs.length), ∃ id, xs[j]? = some (.arr id [(kvs[j]).1, (kvs[j]).2]) := by
  have key : ∀ (kvs : List (JV × JV)) (n : Nat), (entryArrays n kvs).length = kvs.length ∧
      ∀ (j : Nat) (hj : j < kvs.length),
        ∃ id, (entryArrays n kvs)[j]? = some (.arr id [(kvs[j]).1, (kvs[j]).2]) := by
    intro kvs
    induction kvs with
    | nil => intro n; exact ⟨rfl, fun j hj => by simp at hj⟩
    | cons kv kvs ih =>
      intro n
      obtain ⟨h1, h2⟩ := ih (n + 1)
      refine ⟨by simp [entryArrays, h1], fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨n, rfl⟩
      | succ j =>
        obtain ⟨id, h⟩ := h2 j (by simpa using hj)
        exact ⟨id, by simpa [entryArrays] using h⟩
  obtain ⟨h1, h2⟩ := key kvs E.heap.fresh
  refine ⟨_, ?_, h1, h2⟩
  rw [list_iter E rfl rfl, ofList_run]
  simp [Except.bind, lift, h1, Nat.not_lt.2 h]

theorem codePoints_encode (c : Char) (rest : List UInt16) :
    codePoints (encodeChar c ++ rest) = encodeChar c :: codePoints rest := by
  have hv := c.valid
  have hc : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
    simpa [UInt32.isValidChar, Nat.isValidChar] using hv
  unfold encodeChar
  split
  · rename_i h
    have hu : (UInt16.ofNat c.toNat).toNat = c.toNat := by
      simp only [UInt16.toNat_ofNat']; omega
    have hl : isLead (UInt16.ofNat c.toNat) = false := by
      simp only [isLead, hu, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    cases rest with
    | nil => rfl
    | cons r rest => simp [codePoints, hl]
  · rename_i h
    have h1 : isLead (UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400)) = true := by
      simp only [isLead, UInt16.toNat_ofNat', Bool.and_eq_true, decide_eq_true_eq]; omega
    have h2 : isTrail (UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)) = true := by
      simp only [isTrail, UInt16.toNat_ofNat', Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [List.cons_append, List.nil_append, codePoints, h1, h2, Bool.and_self, ite_true]

theorem codePoints_units (s : List Char) : codePoints (units s) = s.map encodeChar := by
  induction s with
  | nil => rfl
  | cons c s ih => simp only [units, List.flatMap_cons, List.map_cons] at ih ⊢
                   rw [codePoints_encode, ih]

/-- The pieces of a String are a partition of its code units into code points (ECMA-262 11.1.4):
    concatenated they are the String; each is one code unit, or a surrogate pair. -/
theorem codePoints_spec (u : List UInt16) : (codePoints u).flatten = u ∧
    ∀ p ∈ codePoints u, (∃ a, p = [a]) ∨
      ∃ a b, p = [a, b] ∧ isLead a = true ∧ isTrail b = true := by
  induction u using codePoints.induct with
  | case1 => exact ⟨rfl, fun p hp => by simp [codePoints] at hp⟩
  | case2 u => exact ⟨rfl, fun p hp => .inl ⟨u, by simpa [codePoints] using hp⟩⟩
  | case3 u v rest h ih =>
    simp only [codePoints, h, ite_true, List.flatten_cons, ih.1, List.mem_cons]
    refine ⟨rfl, fun p hp => ?_⟩
    rcases hp with rfl | hp
    · exact .inr ⟨u, v, rfl, by simpa using h⟩
    · exact ih.2 p hp
  | case4 u v rest h ih =>
    simp only [codePoints, h, List.flatten_cons, ih.1, List.mem_cons, ite_false, Bool.false_eq_true]
    refine ⟨rfl, fun p hp => ?_⟩
    rcases hp with rfl | hp
    · exact .inl ⟨u, rfl⟩
    · exact ih.2 p hp

/-- **each.collection.iterable**, for a String: the elements are the Strings of its code points
    (`codePoints_spec`), in order. -/
theorem list_string (u : List UInt16) (h : (codePoints u).length ≤ maxLen) :
    (ctxOf oracle E).list (.str u) = .ok ((codePoints u).map .str) := by
  rw [list_iter E rfl rfl, ofList_run]
  simp [Except.bind, lift, Nat.not_lt.2 h]

/-- **each.collection.iterable**, for a String given as the text `s`: one element per character
    (Unicode scalar value) of `s`, also for a character outside the Basic Multilingual Plane,
    which is two code units. -/
theorem list_string_chars (s : List Char) (h : s.length ≤ maxLen) :
    (ctxOf oracle E).list (.str (units s)) = .ok (s.map fun c => .str (encodeChar c)) := by
  rw [list_string E _ (by simpa [codePoints_units] using h), codePoints_units, List.map_map]
  rfl

/-! ### Array-like objects and other values -/

/-- EachCollectionToList of a value without an iterator, whose `length` converts to `n`. -/
theorem list_noIter {v : JV} {n : Nat} (ha : isArray v = false) (hv : nullish v = false)
    (hi : iteratorOf E.heap v = none) (hn : toLength (prop v (.name "length")) = .ok n) :
    (ctxOf oracle E).list v = if maxLen < n then .error (.js (err "RangeError"))
      else .ok ((List.range n).map fun j => prop v (.idx j)) := by
  rw [list_eq]
  simp only [ha, hv, Bool.false_eq_true, ite_false, arrayFrom, hi, getV_ok hv, bind, Except.bind, hn]
  split
  · rfl
  · rw [mapM_ok _ (fun i => prop v (.idx i)) _ (fun i _ => rfl)]; rfl

/-- **each.collection.array-like**: when the collection is a non-iterable object whose `length`
    property is the number `n`, the list has `n` elements, and the element at each index `j` below
    `n` is the property `j` of the object, `undefined` when it has none. -/
theorem list_arrayLike (i : Nat) (props : List (PKey × JV)) (n : Nat) (h : n ≤ maxLen)
    (hn : props.lookup (.name "length") = some (.num (.fin (n : Nat)))) :
    (ctxOf oracle E).list (.plain i props none) =
      .ok ((List.range n).map fun j => (props.lookup (.idx j)).getD .undef) := by
  rw [list_noIter E (n := n) rfl rfl rfl, ite_eq_right (Nat.not_lt.2 h)]
  · rfl
  · simp only [prop, hn, Option.getD_some]
    exact toLength_nat n (Nat.le_trans h (by decide))

/-- each.collection.array-like, for any value that is not an array, not nullish and not iterable (a
    function, a state proxy of an array-like object, ...) and any `length` that ToLength converts
    to `n`: the list has the properties at the indices 0 to `n - 1`; a length above 2^32 - 1, the
    largest length of an Array, is a RangeError. -/
theorem list_arrayLike_any {v : JV} {n : Nat} (ha : isArray v = false) (hv : nullish v = false)
    (hi : iteratorOf E.heap v = none) (hn : toLength (prop v (.name "length")) = .ok n) :
    (n ≤ maxLen → ∃ xs, (ctxOf oracle E).list v = .ok xs ∧ xs.length = n ∧
      ∀ j, j < n → xs[j]? = some (prop v (.idx j))) ∧
    (maxLen < n → (ctxOf oracle E).list v = .error (.js (err "RangeError"))) := by
  rw [list_noIter E ha hv hi hn]
  constructor
  · intro h
    rw [ite_eq_right (Nat.not_lt.2 h)]
    exact ⟨_, rfl, by simp, fun j hj => by simp [hj]⟩
  · intro h
    rw [ite_eq_left h]

/-- each.collection.array-like, the abrupt case: when ToLength of the `length` of a value that is not an
    array, not nullish and not iterable throws (a BigInt or a Symbol), that exception is the exception
    of the block (the `?` of sec-eachcollectiontolist step 3). -/
theorem list_arrayLike_throw {v e : JV} (ha : isArray v = false) (hv : nullish v = false)
    (hi : iteratorOf E.heap v = none) (hn : toLength (prop v (.name "length")) = .error e) :
    (ctxOf oracle E).list v = .error (.js e) := by
  rw [list_eq]
  simp only [ha, hv, Bool.false_eq_true, ite_false, arrayFrom, hi, getV_ok hv, bind, Except.bind, hn]
  rfl

/-- The primitive values other than Strings, `null` and `undefined` (each.collection.other). -/
def isPrimitive : JV → Bool
  | .bool _ | .num _ | .big _ | .sym _ => true
  | _ => false

/-- **each.collection.other**: the list of a number, a Boolean, a BigInt or a Symbol, and of an
    object that is not an array, has no iterator and no `length` property (or an undefined one), is
    empty. -/
theorem list_other (v : JV) (ha : isArray v = false) (hi : iteratorOf E.heap v = none)
    (h : isPrimitive v = true ∨ (typeOf v = .object ∧ prop v (.name "length") = .undef)) :
    (ctxOf oracle E).list v = .ok [] := by
  have hv : nullish v = false := by
    cases v <;> simp_all [isPrimitive, nullish, typeOf]
  have hl : prop v (.name "length") = .undef := by
    rcases h with h | h
    · cases v <;> simp_all [isPrimitive, prop]
    · exact h.2
  rw [list_noIter E (n := 0) ha hv hi (by rw [hl]; rfl)]
  rfl

/-- The hypotheses of the theorems above cover every value (sec-each-block-collections): a value is
    an array, nullish, iterable, or none of these; in the last case it is a primitive, or it has a
    `length`, or `length` is undefined. -/
theorem collection_cases (hp : JHeap) (v : JV) :
    isArray v = true ∨ (v = .null ∨ v = .undef) ∨ (isArray v = false ∧ (iteratorOf hp v).isSome) ∨
      (isArray v = false ∧ nullish v = false ∧ iteratorOf hp v = none ∧
        (isPrimitive v = true ∨ typeOf v = .object)) := by
  cases ha : isArray v with
  | true => exact .inl rfl
  | false =>
    cases hi : iteratorOf hp v with
    | some it => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | none =>
      cases v <;>
        first
          | exact .inr (.inl (.inl rfl))
          | exact .inr (.inl (.inr rfl))
          | exact .inr (.inr (.inr ⟨rfl, rfl, rfl, .inl rfl⟩))
          | exact .inr (.inr (.inr ⟨rfl, rfl, rfl, .inr rfl⟩))
          | (simp [iteratorOf] at hi)

end SvelteRender.Pkg09ControlFlow05
