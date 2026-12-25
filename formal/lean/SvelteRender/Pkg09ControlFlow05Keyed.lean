/-
  Annex D.6 (SvelteRender): which each blocks are keyed (IsKeyedEachBlock, sec-iskeyedeachblock,
  each.keyed-determination), and the preparation of a lowered program for one of the two modes.

  The lowering of `UnifyLower.lean` keeps the key expression of an each block as it is written.
  `prepL` removes the key of the blocks that are not keyed, and marks the others for development
  mode (`markKey`); the command `each-values` runs the prepared program. The theorems say that a
  block whose key is its index is, after this step, the block without a key; and, for the
  runtime alone, that such a key makes no difference even where it is kept.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow05Blocks

namespace SvelteRender.Pkg09ControlFlow05

open SvelteCore

set_option linter.unusedSimpArgs false

/-! ## IsKeyedEachBlock -/

/-- The name of an expression that, without its enclosing parentheses and after TypeScript erasure,
    is an IdentifierReference, from the oracle of the syntax of JavaScript; `n` bounds the number of
    parentheses (sec-iskeyedeachblock step 2, sec-typescript-erasure). -/
def shapeName (S : JsSyntax) : Nat → Js → Option String
  | 0, _ => none
  | n + 1, k => match S.shape k with
    | .identifier x => some x
    | .paren e | .tsWrapper e => shapeName S n e
    | _ => none

/-- The same for the expressions of the tiny language, whose parser removes parentheses
    (sec-annex-d-render-tiny). -/
def tinyName (k : Js) : Option String :=
  match Tiny.parseExpr k.text with
  | some (.var x) => some x
  | _ => none

/-- `IsRef S k x`: the expression `k` is the IdentifierReference `x`, possibly in parentheses or in
    TypeScript wrappers (sec-iskeyedeachblock step 2). -/
inductive IsRef (S : JsSyntax) : Js → String → Prop where
  | ident {k : Js} {x : String} : S.shape k = .identifier x → IsRef S k x
  | paren {k e : Js} {x : String} : S.shape k = .paren e → IsRef S e x → IsRef S k x
  | tsWrapper {k e : Js} {x : String} : S.shape k = .tsWrapper e → IsRef S e x → IsRef S k x

/-- A larger bound does not change the name that `shapeName` finds (sec-iskeyedeachblock step 2). -/
theorem shapeName_mono (S : JsSyntax) (x : String) : ∀ (n : Nat) (k : Js) (m : Nat), n ≤ m →
    shapeName S n k = some x → shapeName S m k = some x
  | 0, _, _, _, h => by cases h
  | n + 1, k, 0, hm, _ => by omega
  | n + 1, k, m + 1, hm, h => by
    simp only [shapeName] at h ⊢
    split at h <;> simp_all
    all_goals exact shapeName_mono S x n _ m hm h

/-- An expression is a reference to one name only (sec-iskeyedeachblock step 2). -/
theorem IsRef.unique {S : JsSyntax} {k : Js} {x y : String} (hx : IsRef S k x) (hy : IsRef S k y) :
    x = y := by
  induction hx with
  | ident h => cases hy <;> simp_all
  | paren h _ ih => cases hy <;> simp_all
  | tsWrapper h _ ih => cases hy <;> simp_all

/-- `shapeName` finds the name of exactly the references (sec-iskeyedeachblock step 2), when the
    bound is large enough. -/
theorem shapeName_iff (S : JsSyntax) (k : Js) (x : String) :
    IsRef S k x ↔ ∃ n, shapeName S n k = some x := by
  constructor
  · intro h
    induction h with
    | ident h => exact ⟨1, by simp [shapeName, h]⟩
    | paren h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by simp [shapeName, h, hn]⟩
    | tsWrapper h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by simp [shapeName, h, hn]⟩
  · rintro ⟨n, h⟩
    induction n generalizing k with
    | zero => cases h
    | succ n ih =>
      simp only [shapeName] at h
      split at h
      · cases h; exact .ident ‹_›
      · exact .paren ‹_› (ih _ h)
      · exact .tsWrapper ‹_› (ih _ h)
      · cases h

section
variable (nameOf : Js → Option String) (dev : Bool)

/-- IsKeyedEachBlock (sec-iskeyedeachblock) for a block with the key expression `key` and the index
    `idx`; `nameOf` gives the name of a key expression that is an IdentifierReference. -/
def isKeyed (key : Option Js) (idx : Option String) : Bool :=
  match key with
  | none => false
  | some k => match idx with
    | none => true
    | some i => nameOf k != some i

/-- **each.keyed-determination**, the condition (sec-iskeyedeachblock): a block is keyed if and only
    if it has a key expression that is not an IdentifierReference to its index. -/
theorem isKeyed_iff (key : Option Js) (idx : Option String) :
    isKeyed nameOf key idx = true ↔ ∃ k, key = some k ∧ ¬ ∃ i, idx = some i ∧ nameOf k = some i := by
  cases key <;> cases idx <;> simp [isKeyed]

/-- **each.keyed-determination** in terms of the syntax alone: for every parser `S` of JavaScript and
    every bound `n` that is large enough for the parentheses and TypeScript wrappers of the key, a
    block is keyed if and only if it has a key expression that is not an IdentifierReference, in
    parentheses or TypeScript wrappers, whose name is that of the index (sec-iskeyedeachblock). -/
theorem isKeyed_ref (S : JsSyntax) (key : Option Js) (idx : Option String) :
    ∃ n₀, ∀ n, n₀ ≤ n → (isKeyed (shapeName S n) key idx = true ↔
      ∃ k, key = some k ∧ ¬ ∃ i, idx = some i ∧ IsRef S k i) := by
  cases key with
  | none => exact ⟨0, fun n _ => by simp [isKeyed]⟩
  | some k =>
    by_cases hr : ∃ x, IsRef S k x
    · obtain ⟨x, hx⟩ := hr
      obtain ⟨n₀, h0⟩ := (shapeName_iff S k x).1 hx
      refine ⟨n₀, fun n hn => ?_⟩
      have hs := shapeName_mono S x n₀ k n hn h0
      rw [isKeyed_iff]
      simp only [Option.some.injEq, exists_eq_left', hs]
      constructor
      · rintro h ⟨i, hi, hk⟩; exact h ⟨i, hi, hx.unique hk⟩
      · rintro h ⟨i, hi, rfl⟩; exact h ⟨_, hi, hx⟩
    · refine ⟨0, fun n _ => ?_⟩
      rw [isKeyed_iff]
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · rintro - ⟨i, _, hk⟩; exact hr ⟨i, hk⟩
      · rintro - ⟨i, _, hk⟩; exact hr ⟨i, (shapeName_iff S k i).2 ⟨n, hk⟩⟩

/-- The key of a block in the program that runs: none when the block is not keyed
    (sec-eachitemkey step 1), and otherwise the key expression, marked in development mode
    (sec-createeachblock step 3.d.iii). -/
def prepKey (idx : Option String) (key : Option Js) : Option Js :=
  if isKeyed nameOf key idx then key.map (fun k => if dev then markKey k else k) else none

mutual
/-- Prepare the each blocks of a node (`prepKey`; each.keyed-determination, each.key.volatile). -/
def prep : RNode → RNode
  | .element ns tag as cs => .element ns tag as (prepL cs)
  | .dynamic ns te as cs => .dynamic ns te as (prepL cs)
  | .ifb t c a => .ifb t (prepL c) (prepL a)
  | .each coll ctx idx key body fb =>
    .each coll ctx idx (prepKey nameOf dev idx key) (prepL body) (prepL fb)
  | .key e body => .key e (prepL body)
  | .await e pend tp tb cp cb hc => .await e (prepL pend) tp (prepL tb) cp (prepL cb) hc
  | .boundary f cs => .boundary f (prepL cs)
  | .text ps => .text ps
  | .html e => .html e
  | .snippet n sid => .snippet n sid
  | .constTag p i => .constTag p i
  | .render f args opt => .render f args opt
  | .comp n ps sn => .comp n ps sn
/-- `prep` for a list of nodes. -/
def prepL : List RNode → List RNode
  | [] => []
  | n :: ns => prep n :: prepL ns
end

/-- Prepare a program: its snippets and components (`prep`). -/
def prepProg (P : Prog) : Prog where
  snippets := P.snippets.map fun (i, d) => (i, { d with body := prepL nameOf dev d.body })
  comps := P.comps.map fun (n, d) => (n, { d with body := prepL nameOf dev d.body })

theorem prepKey_isSome (idx : Option String) (key : Option Js) :
    (prepKey nameOf dev idx key).isSome = isKeyed nameOf key idx := by
  cases key <;> simp only [prepKey, isKeyed] <;> cases idx <;> simp
  split <;> simp_all

/-! ## Keyed and unkeyed blocks -/

theorem stBind {σ ε α β : Type} (x : StateT σ (Except ε) α) (f : α → StateT σ (Except ε) β) (s : σ) :
    StateT.bind x f s = (x s).bind (fun r => f r.1 r.2) := rfl

/-- Lowering an each block and preparing it (sec-iskeyedeachblock, sec-eachitemkey): the block of
    the running program has a key exactly when IsKeyedEachBlock is true, and it is then the key
    expression of the block. -/
theorem lower_each (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (f : Unify.FCtx) (fns : Ns) (b : EachBlock) (s s' : Lower.LState) (r : List RNode)
    (h : Unify.lowerNodeU comps rc (n + 1) f fns (.eachBlock b) s = .ok (r, s')) :
    ∃ body fb, prepL nameOf dev r =
      [.each b.expression b.context (b.index.map (·.name))
        (if isKeyed nameOf b.key (b.index.map (·.name)) then
          b.key.map (fun k => if dev then markKey k else k) else none) body fb] := by
  simp only [Unify.lowerNodeU, bind, StateT.bind, Except.bind] at h
  cases h1 : Unify.lowerFragU comps rc n f .block b.body s with
  | error e => rw [h1] at h; cases h
  | ok r1 =>
    rw [h1] at h
    simp only at h
    cases hf : b.fallback with
    | none => rw [hf] at h; cases h; exact ⟨_, _, rfl⟩
    | some x =>
      rw [hf] at h
      simp only [stBind] at h
      cases h2 : Unify.lowerFragU comps rc n f .block x r1.2 with
      | error e => rw [h2] at h; cases h
      | ok r2 => rw [h2] at h; cases h; exact ⟨_, _, rfl⟩

/-- **each.keyed-determination**, the consequence: an each block that is not keyed, so one without a
    key expression or whose key expression is its index, gives the same running program as the
    block without the key expression, in both modes. Hence everything that `render`, `mount` and
    `update` do with it is what they do with that block. -/
theorem unkeyed_lower (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (f : Unify.FCtx) (fns : Ns) (b : EachBlock)
    (h : isKeyed nameOf b.key (b.index.map (·.name)) = false) :
    prepL nameOf dev <$> Unify.lowerNodeU comps rc n f fns (.eachBlock b) =
      prepL nameOf dev <$> Unify.lowerNodeU comps rc n f fns (.eachBlock { b with key := none }) := by
  have hsame : ∀ body fb, prepL nameOf dev
      [.each b.expression b.context (b.index.map (·.name)) b.key body fb] =
      prepL nameOf dev [.each b.expression b.context (b.index.map (·.name)) none body fb] := by
    intro body fb
    simp only [prepL, prep, prepKey, h]
    rfl
  cases n with
  | zero => rfl
  | succ n =>
    funext s
    simp only [Unify.lowerNodeU, Functor.map, StateT.map, bind, StateT.bind, Except.bind]
    cases Unify.lowerFragU comps rc n f .block b.body s with
    | error e => rfl
    | ok r1 =>
      simp only
      cases b.fallback with
      | none => exact congrArg (fun l => Except.ok (l, r1.2)) (hsame r1.1 [])
      | some x =>
        simp only [stBind]
        cases Unify.lowerFragU comps rc n f .block x r1.2 with
        | error e => rfl
        | ok r2 => exact congrArg (fun l => Except.ok (l, r2.2)) (hsame r1.1 r2.1)

end

/-! ## A key that is the index, at runtime -/

section runtime
variable {V : Type} (P : Prog) (C : RCtx V) (g : Nat)
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (p : List Nat) (sc : Scope V) (coll : Js) (ctx : Option Js) (idx : Option String)
  (body fb : List RNode) (fbI : List (Inst V)) (fbOn : Bool)

/-- The items of an instance have their positions as keys (sec-eachitemkey step 1), from position
    `i` on. -/
def Numbered : Nat → List (Inst V) → Prop
  | _, [] => True
  | i, .item k _ :: rest => k = C.index i ∧ Numbered (i + 1) rest
  | _, _ :: _ => False

theorem lookupKey_numbered (hsv : ∀ a b, C.sameValueZero (C.index a) (C.index b) = (a == b)) :
    ∀ (items : List (Inst V)) (i j : Nat), Numbered C i items →
      lookupKey C.sameValueZero (C.index (i + j)) items = itemAt j items
  | [], i, j, _ => by simp [lookupKey, itemAt]
  | .item k c :: rest, i, j, h => by
    obtain ⟨rfl, h⟩ := h
    cases j with
    | zero => simp [lookupKey, hsv, itemAt]
    | succ j =>
      have := lookupKey_numbered hsv rest (i + 1) j h
      rw [show i + 1 + j = i + (j + 1) from by omega] at this
      simp only [lookupKey, hsv, this]
      rw [ite_eq_right (by simp)]
      simp [itemAt]

theorem mapR_congr {α β : Type} {f f' : α → R V β} : ∀ (l : List α), (∀ a ∈ l, f a = f' a) →
    mapR f l = mapR f' l
  | [], _ => rfl
  | a :: l, h => by
    simp only [mapR, h a (by simp), mapR_congr l (fun b hb => h b (by simp [hb]))]

theorem indexed_mem {α : Type} : ∀ (l : List α) (i : Nat) (a : α × Nat), a ∈ indexed l i →
    i ≤ a.2 ∧ a.2 < i + l.length
  | [], _, _, h => by simp [indexed] at h
  | x :: l, i, a, h => by
    simp only [indexed, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := indexed_mem l (i + 1) a h
      simp only [List.length_cons]; omega

/-- **each.keyed-determination** for the runtime alone: a block that is given the key expression `k`
    and whose key is, for every element, its index, instantiates to the same instance as the block
    without a key, whose items are numbered by their positions; and updating such an instance gives
    the same result with and without the key. So the determination changes no result; it only saves
    the evaluation of the keys. -/
theorem index_key_unkeyed {xs : List V} {S : Nat → Scope V} (k : Js)
    (h : Elements C sc coll ctx idx xs S) (hk : ∀ i, i < xs.length → C.eval (S i) k = .ok (C.index i))
    (hsv : ∀ a b, C.sameValueZero (C.index a) (C.index b) = (a == b)) :
    mNode P C g callM p sc (.each coll ctx idx (some k) body fb) =
        mNode P C g callM p sc (.each coll ctx idx none body fb) ∧
      ∀ items, Numbered C 0 items →
        uNode P C g callM callU p sc (.each coll ctx idx (some k) body fb) (.each items fbOn fbI) =
          uNode P C g callM callU p sc (.each coll ctx idx none body fb) (.each items fbOn fbI) := by
  have hnd : ¬ ∃ i j, i < j ∧ j < xs.length ∧ C.sameValueZero (C.index i) (C.index j) = true := by
    rintro ⟨i, j, hij, -, he⟩
    rw [hsv] at he
    have := beq_iff_eq.1 he
    omega
  have hget : ∀ j, j < xs.length →
      (((List.range xs.length).map C.index)[j]?).getD (C.index j) = C.index j := by
    intro j hj
    simp [hj]
  constructor
  · rw [((each_key_duplicate P C g callM callU p sc coll ctx idx body fb [] fbI fbOn k C.index h hk).2
      hnd).1, (each_unkeyed_no_duplicate P C g callM callU p sc coll ctx idx body fb [] fbI fbOn h).1]
    simp only [mountItems]
    congr 1
    refine congrArg (fun r => r >>= _) (mapR_congr _ (fun a ha => ?_))
    have hj := (indexed_mem _ _ a ha).2
    simp only [List.length_map, List.length_range, Nat.zero_add] at hj
    simp only [hget a.2 hj, List.getElem?_nil, Option.getD_none]
  · intro items hn
    rw [((each_key_duplicate P C g callM callU p sc coll ctx idx body fb items fbI fbOn k C.index h
      hk).2 hnd).2,
      (each_unkeyed_no_duplicate P C g callM callU p sc coll ctx idx body fb items fbI fbOn h).2]
    simp only [updateItems]
    congr 1
    refine congrArg (fun r => r >>= _) (mapR_congr _ (fun a ha => ?_))
    have hj := (indexed_mem _ _ a ha).2
    simp only [List.length_map, List.length_range, Nat.zero_add] at hj
    have hl := lookupKey_numbered C hsv items 0 a.2 hn
    rw [Nat.zero_add] at hl
    simp only [hget a.2 hj, List.getElem?_nil, Option.getD_none, reuse, ite_true,
      Bool.false_eq_true, ite_false, hl]

end runtime

/-- The indices of the values of the model are SameValueZero only when they are equal, as
    `index_key_unkeyed` needs (each.key.equality). -/
theorem index_sameValueZero (E : Env JV JHeap) (dev : Bool) (a b : Nat) :
    (modeCtx oracle E dev).sameValueZero ((modeCtx oracle E dev).index a)
      ((modeCtx oracle E dev).index b) = (a == b) := by
  have : (modeCtx oracle E dev).sameValueZero ((modeCtx oracle E dev).index a)
      ((modeCtx oracle E dev).index b) = ((a : Rat) == (b : Rat)) := by cases dev <;> rfl
  rw [this]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => Rat.natCast_inj.1 h, fun h => by rw [h]⟩

end SvelteRender.Pkg09ControlFlow05
