/-
  Annex D.6 (SvelteRender): truthiness of the test of an if block (if.truthiness), and the keys of
  each blocks: duplicate keys (each.key.duplicate), keys that are not stable in development mode
  (each.key.volatile), and which each blocks are keyed (each.keyed-determination).

  The theorems are about `rNode`, `mNode` and `uNode` (`SvelteRender/Semantics.lean`), the
  functions with which `render`, `mount` and `update` instantiate and update a block, for every
  program, position, scope and content; those about keys also hold for every oracle.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow05Collections
import SvelteRender.UnifyLower

namespace SvelteRender.Pkg09ControlFlow05

open SvelteCore

set_option linter.unusedSimpArgs false

/-! ## Truthiness -/

/-- The falsy values, as if.truthiness lists them: `false`, `0`, `-0`, `0n`, `NaN`, the empty
    String, `null` and `undefined`. -/
def falsyValues : List JV :=
  [.bool false, .num (.fin 0), .num .negZero, .big 0, .num .nan, .str [], .null, .undef]

/-- **if.truthiness**, ToBoolean on the values of the model: it is false exactly for the values that
    the requirement lists. -/
theorem toBool_false_iff (v : JV) : toBool v = false ↔ v ∈ falsyValues := by
  cases v with
  | num x => cases x <;> simp [toBool, falsyValues]
  | str u => cases u <;> simp [toBool, falsyValues]
  | _ => simp [toBool, falsyValues]

/-- **if.truthiness**: every object (an empty array, a function, a state proxy, ...) is truthy. -/
theorem toBool_object (v : JV) (h : typeOf v = .object) : toBool v = true := by
  cases v <;> simp_all [typeOf, toBool]

section ifblock
variable (P : Prog) (E : Env JV JHeap) (dev : Bool)

theorem truthy_eq (v : JV) : (modeCtx oracle E dev).truthy v = toBool v := by cases dev <;> rfl

/-- **if.truthiness** in the denotation (sec-createifblock): when the test evaluates to `v`, the
    block is its consequent when `v` is not one of the falsy values, and otherwise its alternative
    (the else fragment, or the rest of an `{:else if}` chain). -/
theorem if_truthiness_render (call : Scope JV → List RNode → R JV (List (Tree JV)))
    (sc : Scope JV) (t : Js) (c a : List RNode) (v : JV)
    (hv : (modeCtx oracle E dev).eval sc t = .ok v) :
    (v ∉ falsyValues → rNode P (modeCtx oracle E dev) call sc (.ifb t c a) =
      (fragScope (modeCtx oracle E dev) sc c >>= fun s => rList P (modeCtx oracle E dev) call s c)) ∧
    (v ∈ falsyValues → rNode P (modeCtx oracle E dev) call sc (.ifb t c a) =
      (fragScope (modeCtx oracle E dev) sc a >>= fun s => rList P (modeCtx oracle E dev) call s a)) := by
  rw [← toBool_false_iff]
  simp only [rNode, hv, bind, Except.bind, truthy_eq]
  cases toBool v <;> simp

/-- **if.truthiness** when the block is instantiated: it shows its consequent exactly when the value
    of the test is not falsy, and the content is that of the selected fragment. -/
theorem if_truthiness_mount (g : Nat)
    (callM : List Nat → Scope JV → List RNode → R JV (List (Inst JV))) (p : List Nat)
    (sc : Scope JV) (t : Js) (c a : List RNode) (v : JV) (x : Inst JV)
    (hv : (modeCtx oracle E dev).eval sc t = .ok v)
    (hx : mNode P (modeCtx oracle E dev) g callM p sc (.ifb t c a) = .ok x) :
    ∃ taken k s, x = .ifb taken k ∧ (taken = true ↔ v ∉ falsyValues) ∧
      fragScope (modeCtx oracle E dev) sc (if taken then c else a) = .ok s ∧
      mList P (modeCtx oracle E dev) g callM p 0 s (if taken then c else a) = .ok k := by
  rw [← toBool_false_iff]
  simp only [mNode, hv, bind, Except.bind, truthy_eq] at hx
  cases hb : toBool v <;> rw [hb] at hx
  · simp only [Bool.false_eq_true, ite_false] at hx
    split at hx
    · cases hx
    · rename_i s hs
      split at hx
      · cases hx
      · rename_i k hk
        cases hx
        exact ⟨false, k, s, rfl, by simp, by simpa using hs, by simpa using hk⟩
  · simp only [ite_true] at hx
    split at hx
    · cases hx
    · rename_i s hs
      split at hx
      · cases hx
      · rename_i k hk
        cases hx
        exact ⟨true, k, s, rfl, by simp, by simpa using hs, by simpa using hk⟩

/-- **if.truthiness** when the block is updated: whatever it showed before, it then shows its
    consequent exactly when the new value of the test is not falsy; the content is updated in place
    when the selected fragment stays, and instantiated when it changes. -/
theorem if_truthiness_update (g : Nat)
    (callM : List Nat → Scope JV → List RNode → R JV (List (Inst JV)))
    (callU : List Nat → Scope JV → List RNode → List (Inst JV) → R JV (List (Inst JV)))
    (p : List Nat) (sc : Scope JV) (t : Js) (c a : List RNode) (v : JV) (old : Bool)
    (k0 : List (Inst JV)) (x : Inst JV)
    (hv : (modeCtx oracle E dev).eval sc t = .ok v)
    (hx : uNode P (modeCtx oracle E dev) g callM callU p sc (.ifb t c a) (.ifb old k0) = .ok x) :
    ∃ taken k s, x = .ifb taken k ∧ (taken = true ↔ v ∉ falsyValues) ∧
      fragScope (modeCtx oracle E dev) sc (if taken then c else a) = .ok s ∧
      (if taken = old then
        uList P (modeCtx oracle E dev) g callM callU p 0 s (if taken then c else a) k0
       else mList P (modeCtx oracle E dev) g callM p 0 s (if taken then c else a)) = .ok k := by
  rw [← toBool_false_iff]
  simp only [uNode, hv, bind, Except.bind, truthy_eq] at hx
  cases hb : toBool v <;> cases old <;> rw [hb] at hx <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hx <;>
    (split at hx
     · cases hx
     · rename_i s hs
       split at hx
       · cases hx
       · rename_i k hk
         cases hx
         exact ⟨_, k, s, rfl, by simp, by simpa using hs, by simpa using hk⟩)

end ifblock

/-! ## Equality of keys -/

/-- SameValueZero of two Numbers (ECMA-262 7.2.11; each.key.equality): they are the same Number, or
    one is `+0` and the other `-0`. In particular `NaN` is equal to `NaN`. -/
theorem sameValueZero_num (x y : JNum) : sameValueZero (.num x) (.num y) = true ↔
    x = y ∨ (x = .fin 0 ∧ y = .negZero) ∨ (x = .negZero ∧ y = .fin 0) := by
  cases x <;> cases y <;> simp [sameValueZero, JNum.eqv]

/-- IsStrictlyEqual of two Numbers (ECMA-262 7.2.14): as SameValueZero, but `NaN` is not equal to
    `NaN` (each.key.volatile). -/
theorem strictEq_num (x y : JNum) : strictEq (.num x) (.num y) = true ↔
    x ≠ .nan ∧ sameValueZero (.num x) (.num y) = true := by
  cases x <;> cases y <;> simp [sameValueZero, strictEq, JNum.eqv]

/-- Two values that are not both Numbers are strictly equal exactly when they are SameValueZero
    (ECMA-262 7.2.14). -/
theorem strictEq_nonNum (a b : JV) (h : ∀ x, a ≠ .num x) :
    strictEq a b = sameValueZero a b := by
  cases a <;> first | exact absurd rfl (h _) | (cases b <;> rfl)

/-- Objects are equal only to themselves: SameValueZero of an object and any value holds exactly when
    the value is an object with the same identity (each.key.equality). -/
theorem sameValueZero_object (a b : JV) (i : Nat) (h : objId a = some i) :
    sameValueZero a b = true ↔ objId b = some i := by
  cases a <;> simp [objId] at h <;> subst h <;>
    (cases b <;> simp only [sameValueZero, eqNonNum, objId, beq_iff_eq, Option.some.injEq,
      reduceCtorEq, Bool.false_eq_true] <;> exact eq_comm)

/-! ## Duplicate keys -/

/-- `hasDup` is the existence of two positions with equal keys (sec-createeachblock step 3.e,
    each.key.duplicate). -/
theorem hasDup_iff {V : Type} (eq : V → V → Bool) (ks : List V) :
    hasDup eq ks = true ↔
      ∃ (i j : Nat) (a b : V), i < j ∧ ks[i]? = some a ∧ ks[j]? = some b ∧ eq a b = true := by
  induction ks with
  | nil => simp [hasDup]
  | cons k ks ih =>
    simp only [hasDup, Bool.or_eq_true, List.any_eq_true, ih]
    constructor
    · rintro (⟨b, hb, he⟩ | ⟨i, j, a, b, hij, ha, hb, he⟩)
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
        exact ⟨0, j + 1, k, b, by omega, rfl, by simpa using hj, he⟩
      · exact ⟨i + 1, j + 1, a, b, by omega, by simpa using ha, by simpa using hb, he⟩
    · rintro ⟨i, j, a, b, hij, ha, hb, he⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [List.getElem?_cons_succ] at hb
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact .inl ⟨b, List.mem_of_getElem? hb, he⟩
      | succ i =>
        exact .inr ⟨i, j, a, b, by omega, by simpa using ha, hb, he⟩

section each
variable {V : Type} (P : Prog) (C : RCtx V)

/-- What an each block does before its items: the list, the scope of each element, the keys and the
    check for duplicate keys (sec-createeachblock steps 3.a to 3.e). -/
def eachHead (sc : Scope V) (coll : Js) (ctx : Option Js) (idx : Option String) (key : Option Js) :
    R V (List V × List (Scope V) × List V) := do
  let v ← C.eval sc coll
  let xs ← C.list v
  let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i)
  let keys ← eachKeys C key scs
  if hasDup C.sameValueZero keys then throw (.js C.duplicateKey) else pure (xs, scs, keys)

/-- What instantiating an each block does with the list, the scopes and the keys: the items in list
    order, or the else fragment when the list is empty (sec-createeachblock steps 3.d.vi, 3.g and
    3.h). -/
def mountItems (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (body fb : List RNode) :
    List V × List (Scope V) × List V → R V (Inst V)
  | (xs, scs, keys) =>
    if xs.isEmpty then do
      let s ← fragScope C sc fb
      let f ← mList P C g callM (0 :: p) 0 s fb
      pure (.each [] true f)
    else do
      let items ← mapR (fun (s0, j) => do
        let s ← fragScope C s0 body
        let c ← mList P C g callM (j :: 1 :: p) 0 s body
        pure (Inst.item ((keys[j]?).getD (C.index j)) c)) (indexed scs 0)
      pure (.each items false [])

/-- What updating an each block does with the list, the scopes and the keys
    (sec-createeachblock steps 3.d.v to 3.i). -/
def updateItems (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (keyed : Bool) (body fb : List RNode) (items : List (Inst V))
    (fbOn : Bool) (fbI : List (Inst V)) : List V × List (Scope V) × List V → R V (Inst V)
  | (xs, scs, keys) =>
    if xs.isEmpty then do
      let s ← fragScope C sc fb
      if fbOn then do
        let f ← uList P C g callM callU (0 :: p) 0 s fb fbI
        pure (.each [] true f)
      else do
        let f ← mList P C g callM (0 :: p) 0 s fb
        pure (.each [] true f)
    else do
      let items' ← mapR (fun (s0, j) => do
        let s ← fragScope C s0 body
        let k := (keys[j]?).getD (C.index j)
        match reuse C keyed items k j with
        | some (k0, c) => do
          let c' ← uList P C g callM callU (j :: 1 :: p) 0 s body c
          pure (Inst.item k0 c')
        | none => do
          let c' ← mList P C g callM (j :: 1 :: p) 0 s body
          pure (Inst.item k c')) (indexed scs 0)
      pure (.each items' false [])

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (p : List Nat) (sc : Scope V) (coll : Js) (ctx : Option Js) (idx : Option String)
  (body fb : List RNode) (items fbI : List (Inst V)) (fbOn : Bool)

/-- Instantiating an each block is `eachHead`, then `mountItems` (sec-createeachblock). -/
theorem mNode_each (key : Option Js) : mNode P C g callM p sc (.each coll ctx idx key body fb) =
    (eachHead C sc coll ctx idx key).bind (mountItems P C g callM p sc body fb) := by
  simp only [mNode, eachHead, bind]
  cases C.eval sc coll with
  | error e => rfl
  | ok v =>
    simp only [Except.bind]
    cases C.list v with
    | error e => rfl
    | ok xs =>
      simp only
      cases (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i) with
      | error e => rfl
      | ok scs =>
        simp only
        cases eachKeys C key scs with
        | error e => rfl
        | ok keys =>
          simp only
          cases hasDup C.sameValueZero keys <;> rfl

/-- Updating an each block is `eachHead`, then `updateItems` (sec-createeachblock). -/
theorem uNode_each (key : Option Js) :
    uNode P C g callM callU p sc (.each coll ctx idx key body fb) (.each items fbOn fbI) =
    (eachHead C sc coll ctx idx key).bind
      (updateItems P C g callM callU p sc key.isSome body fb items fbOn fbI) := by
  simp only [uNode, eachHead, bind]
  cases C.eval sc coll with
  | error e => rfl
  | ok v =>
    simp only [Except.bind]
    cases C.list v with
    | error e => rfl
    | ok xs =>
      simp only
      cases (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i) with
      | error e => rfl
      | ok scs =>
        simp only
        cases eachKeys C key scs with
        | error e => rfl
        | ok keys =>
          simp only
          cases hasDup C.sameValueZero keys <;> rfl

/-- The elements `xs` of the list of an each block, each with its scope: `S i` is the scope of the
    element at position `i`, with the context and the index bound (sec-eachitemkey step 2). -/
structure Elements (xs : List V) (S : Nat → Scope V) : Prop where
  list : eachListOf C sc coll = .ok xs
  scope : ∀ i x, xs[i]? = some x → itemScope C sc ctx idx x i = .ok (S i)

theorem mapM_indexed {β : Type} (f : V × Nat → R V β) (S : Nat → β) : ∀ (xs : List V) (k : Nat),
    (∀ i x, xs[i]? = some x → f (x, k + i) = .ok (S (k + i))) →
    (indexed xs k).mapM f = .ok ((List.range xs.length).map fun i => S (k + i))
  | [], _, _ => rfl
  | x :: xs, k, h => by
    have h0 := h 0 x rfl
    rw [Nat.add_zero] at h0
    have ih := mapM_indexed f S xs (k + 1) (fun i y hy => by
      have := h (i + 1) y (by simpa using hy)
      rwa [show k + 1 + i = k + (i + 1) from by omega])
    simp only [indexed, List.mapM_cons, h0, ih, bind, Except.bind, pure, Except.pure,
      List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    congr 1; omega

theorem Elements.head {xs : List V} {S : Nat → Scope V} (h : Elements C sc coll ctx idx xs S)
    (key : Option Js) : eachHead C sc coll ctx idx key = (do
      let keys ← eachKeys C key ((List.range xs.length).map S)
      if hasDup C.sameValueZero keys then throw (.js C.duplicateKey)
      else pure (xs, (List.range xs.length).map S, keys)) := by
  have h1 := h.list
  have h2 := mapM_indexed (fun (x, i) => itemScope C sc ctx idx x i) S xs 0
    (fun i x hx => by simpa using h.scope i x hx)
  simp only [Nat.zero_add] at h2
  simp only [eachListOf, bind, Except.bind] at h1
  simp only [eachHead, bind, Except.bind]
  split at h1
  · cases h1
  · rename_i v hv
    simp only [hv, h1, h2]

theorem mapR_map {ι β : Type} (f : Scope V → R V β) (S : Nat → Scope V) (st : Nat → Bool)
    (a : Nat → β) (e : Err V) : ∀ l : List Nat,
    (∀ i ∈ l, f (S i) = if st i then .ok (a i) else .error e) →
    mapR f (l.map S) = if l.all st then .ok (l.map a) else .error e
  | [], _ => rfl
  | i :: l, h => by
    have h0 := h i (by simp)
    have ih := mapR_map (ι := ι) f S st a e l (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, mapR, h0, ih, List.all_cons, bind, Except.bind]
    cases st i <;> cases l.all st <;> rfl

theorem dup_range (eq : V → V → Bool) (n : Nat) (key : Nat → V) :
    hasDup eq ((List.range n).map key) = true ↔ ∃ i j, i < j ∧ j < n ∧ eq (key i) (key j) = true := by
  rw [hasDup_iff]
  constructor
  · rintro ⟨i, j, a, b, hij, ha, hb, he⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj he
    exact ⟨i, j, hij, hj, he⟩
  · rintro ⟨i, j, hij, hj, he⟩
    exact ⟨i, j, key i, key j, hij, by simp [show i < n by omega], by simp [hj], he⟩

/-- **each.key.duplicate**, for every evaluation of JavaScript `C` (so in production mode, `ctxOf`,
    and in development mode, `devCtx`). `key i` is the key of the element at position `i` of the
    list `xs`. When the keys of two elements at different positions are SameValueZero, both
    instantiating the block and updating it (from any state) throw each_key_duplicate; when no two
    are, the block throws no such error of its own: it goes on to its items with these keys. -/
theorem each_key_duplicate {xs : List V} {S : Nat → Scope V} (k : Js) (key : Nat → V)
    (h : Elements C sc coll ctx idx xs S) (hk : ∀ i, i < xs.length → C.eval (S i) k = .ok (key i)) :
    ((∃ i j, i < j ∧ j < xs.length ∧ C.sameValueZero (key i) (key j) = true) →
      mNode P C g callM p sc (.each coll ctx idx (some k) body fb) = .error (.js C.duplicateKey) ∧
      uNode P C g callM callU p sc (.each coll ctx idx (some k) body fb) (.each items fbOn fbI) =
        .error (.js C.duplicateKey)) ∧
    ((¬ ∃ i j, i < j ∧ j < xs.length ∧ C.sameValueZero (key i) (key j) = true) →
      mNode P C g callM p sc (.each coll ctx idx (some k) body fb) =
        mountItems P C g callM p sc body fb
          (xs, (List.range xs.length).map S, (List.range xs.length).map key) ∧
      uNode P C g callM callU p sc (.each coll ctx idx (some k) body fb) (.each items fbOn fbI) =
        updateItems P C g callM callU p sc true body fb items fbOn fbI
          (xs, (List.range xs.length).map S, (List.range xs.length).map key)) := by
  have hkeys : eachKeys C (some k) ((List.range xs.length).map S) =
      .ok ((List.range xs.length).map key) := by
    have := mapR_map (ι := Nat) (fun s => C.eval s k) S (fun _ => true) key (.model "") (List.range xs.length)
      (fun i hi => by simpa using hk i (List.mem_range.1 hi))
    simpa [eachKeys] using this
  rw [← dup_range, mNode_each, uNode_each, h.head, hkeys]
  simp only [bind, Except.bind]
  constructor
  · intro hd; simp only [hd, ite_true]; exact ⟨rfl, rfl⟩
  · intro hd; simp only [hd]; exact ⟨rfl, rfl⟩

/-- An unkeyed each block never throws each_key_duplicate: it has no keys to compare
    (sec-eachitemkey step 1, each.key.duplicate). -/
theorem each_unkeyed_no_duplicate {xs : List V} {S : Nat → Scope V}
    (h : Elements C sc coll ctx idx xs S) :
    mNode P C g callM p sc (.each coll ctx idx none body fb) =
        mountItems P C g callM p sc body fb (xs, (List.range xs.length).map S, []) ∧
      uNode P C g callM callU p sc (.each coll ctx idx none body fb) (.each items fbOn fbI) =
        updateItems P C g callM callU p sc false body fb items fbOn fbI
          (xs, (List.range xs.length).map S, []) := by
  rw [mNode_each, uNode_each, h.head]
  exact ⟨rfl, rfl⟩

end each

/-! ## Keys in development mode -/

theorem unmark_mark (k : Js) : unmarkKey (markKey k) = some k := by
  simp [unmarkKey, markKey, String.toList_ofList, String.ofList_toList]

section volatile
variable {V H : Type} (O : JsOracle V H) (E : Env V H)

/-- The key of an element in development mode: the first of the two values of the key expression,
    or each_key_volatile when they are not strictly equal (sec-createeachblock step 3.d.iii). -/
theorem devCtx_key (k : Js) (sc : Scope V) (a b : V) (h : keyTwice O E k sc = .ok (a, b)) :
    (devCtx O E).eval sc (markKey k) =
      if O.isStrictlyEqual a b then .ok a else .error (.js (volatileError O)) := by
  simp only [devCtx, unmark_mark, h, bind, Except.bind]
  cases O.isStrictlyEqual a b <;> rfl

/-- Every expression that is not a marked key is evaluated as in production mode
    (sec-createeachblock step 3.d.iii). -/
theorem devCtx_other (e : Js) (sc : Scope V) (h : unmarkKey e = none) :
    (devCtx O E).eval sc e = (ctxOf O E).eval sc e := by
  simp only [devCtx, h]

variable (P : Prog) (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (p : List Nat) (sc : Scope V) (coll : Js) (ctx : Option Js) (idx : Option String)
  (body fb : List RNode) (items fbI : List (Inst V)) (fbOn : Bool)

/-- **each.key.volatile**: when the two evaluations of the key expression for the element at position
    `i` give values that are not strictly equal, instantiating and updating the block throw
    each_key_volatile, whatever the keys of the later elements are (their evaluation may throw) and
    whichever keys are duplicates. -/
theorem each_key_volatile {xs : List V} {S : Nat → Scope V} (k : Js) (a b : Nat → V) (i : Nat)
    (h : Elements (devCtx O E) sc coll ctx idx xs S) (hi : i < xs.length)
    (hk : ∀ j, j ≤ i → keyTwice O E k (S j) = .ok (a j, b j))
    (hv : O.isStrictlyEqual (a i) (b i) = false) :
    mNode P (devCtx O E) g callM p sc (.each coll ctx idx (some (markKey k)) body fb) =
        .error (.js (volatileError O)) ∧
      uNode P (devCtx O E) g callM callU p sc (.each coll ctx idx (some (markKey k)) body fb)
        (.each items fbOn fbI) = .error (.js (volatileError O)) := by
  have hpre : ∀ (l r : List (Scope V)) (f : Scope V → R V V) (e : Err V),
      mapR f l = .error e → mapR f (l ++ r) = .error e := by
    intro l r f e
    induction l with
    | nil => intro h; cases h
    | cons x l ih =>
      simp only [List.cons_append, mapR, bind, Except.bind]
      cases f x with
      | error e' => exact id
      | ok y =>
        simp only
        cases hl : mapR f l with
        | error e' => intro h; rw [ih (by rw [hl]; exact h)]
        | ok ys => intro h; cases h
  have hsplit : List.range xs.length = List.range (i + 1) ++
      (List.range (xs.length - (i + 1))).map (i + 1 + ·) := by
    rw [← List.range_add, Nat.add_sub_cancel' hi]
  have hkeys : eachKeys (devCtx O E) (some (markKey k)) ((List.range xs.length).map S) =
      .error (.js (volatileError O)) := by
    rw [hsplit, List.map_append]
    apply hpre
    rw [mapR_map (ι := Nat) _ S (fun j => O.isStrictlyEqual (a j) (b j)) a _ (List.range (i + 1))
      (fun j hj => devCtx_key O E k (S j) (a j) (b j) (hk j (by simp at hj; omega)))]
    rw [ite_eq_right]
    simp only [List.all_eq_true, List.mem_range, Classical.not_forall]
    exact ⟨i, by omega, by simp [hv]⟩
  rw [mNode_each, uNode_each, h.head, hkeys]
  exact ⟨rfl, rfl⟩

/-- **each.key.volatile** and **each.key.duplicate** in development mode. The key expression of the
    element at position `i` gives `a i`, then `b i`, when it is evaluated twice in succession.
    Instantiating the block, and updating it from any state,

    * throws each_key_volatile if for some element the two values are not strictly equal, also when
      two keys are duplicates;
    * otherwise throws each_key_duplicate if two keys are SameValueZero;
    * otherwise goes on to the items, as in production mode, with the keys `a i`. -/
theorem each_key_dev {xs : List V} {S : Nat → Scope V} (k : Js) (a b : Nat → V)
    (h : Elements (devCtx O E) sc coll ctx idx xs S)
    (hk : ∀ i, i < xs.length → keyTwice O E k (S i) = .ok (a i, b i)) :
    let M := mNode P (devCtx O E) g callM p sc (.each coll ctx idx (some (markKey k)) body fb)
    let U := uNode P (devCtx O E) g callM callU p sc
      (.each coll ctx idx (some (markKey k)) body fb) (.each items fbOn fbI)
    let Volatile := ∃ i, i < xs.length ∧ O.isStrictlyEqual (a i) (b i) = false
    let Duplicate := ∃ i j, i < j ∧ j < xs.length ∧ O.sameValueZero (a i) (a j) = true
    (Volatile → M = .error (.js (volatileError O)) ∧ U = .error (.js (volatileError O))) ∧
    (¬ Volatile → Duplicate →
      M = .error (.js (O.intrinsic "each_key_duplicate")) ∧
      U = .error (.js (O.intrinsic "each_key_duplicate"))) ∧
    (¬ Volatile → ¬ Duplicate →
      M = mountItems P (devCtx O E) g callM p sc body fb
        (xs, (List.range xs.length).map S, (List.range xs.length).map a) ∧
      U = updateItems P (devCtx O E) g callM callU p sc true body fb items fbOn fbI
        (xs, (List.range xs.length).map S, (List.range xs.length).map a)) := by
  intro M U Volatile Duplicate
  have hstable : ¬ Volatile → ∀ i, i < xs.length →
      (devCtx O E).eval (S i) (markKey k) = .ok (a i) := by
    intro hn i hi
    rw [devCtx_key O E k (S i) (a i) (b i) (hk i hi), ite_eq_left]
    cases he : O.isStrictlyEqual (a i) (b i) with
    | true => rfl
    | false => exact absurd ⟨i, hi, he⟩ hn
  refine ⟨fun hv => ?_, fun hn hd => ?_, fun hn hd => ?_⟩
  · have hkeys : eachKeys (devCtx O E) (some (markKey k)) ((List.range xs.length).map S) =
        .error (.js (volatileError O)) := by
      simp only [eachKeys]
      rw [mapR_map (ι := Nat) _ S (fun j => O.isStrictlyEqual (a j) (b j)) a _
        (List.range xs.length)
        (fun j hj => devCtx_key O E k (S j) (a j) (b j) (hk j (List.mem_range.1 hj)))]
      rw [ite_eq_right]
      simp only [List.all_eq_true, List.mem_range, Classical.not_forall]
      obtain ⟨i, hi, he⟩ := hv
      exact ⟨i, hi, by simp [he]⟩
    show mNode _ _ _ _ _ _ _ = _ ∧ uNode _ _ _ _ _ _ _ _ _ = _
    rw [mNode_each, uNode_each, h.head, hkeys]
    exact ⟨rfl, rfl⟩
  · exact (each_key_duplicate P (devCtx O E) g callM callU p sc coll ctx idx body fb items fbI fbOn
      (markKey k) a h (hstable hn)).1 hd
  · exact (each_key_duplicate P (devCtx O E) g callM callU p sc coll ctx idx body fb items fbI fbOn
      (markKey k) a h (hstable hn)).2 hd

end volatile

end SvelteRender.Pkg09ControlFlow05
