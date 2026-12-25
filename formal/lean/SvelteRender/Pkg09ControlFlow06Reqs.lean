/-
  Annex D.6 (SvelteRender): binding patterns in the blocks, and bindings to members of each items.

  * `each_scope`, `each_elements`, `each_mount_update`, `each_render`, `each_pattern_throws`: the content of an each block with a destructuring context, for
    `render`, `mount` and `update` (each.context-pattern, each.context-pattern.tdz).
  * `await_then`, `await_catch`: the then and catch clauses with a destructuring pattern
    (await.value-pattern).
  * `write_frame`, `bind_member`, `bind_context`, `bind_index`, `bind_context_shows`,
    `bind_index_shows`: a `bind:` directive writes exactly the member of the element that it names
    (each.bind-member).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Client
import SvelteRender.Pkg09ControlFlow05Blocks
import Std.Data.String.ToNat

namespace SvelteRender.Pkg09ControlFlow06

set_option linter.unusedSectionVars false

open SvelteCore
open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-! ## The scope of an item -/

/-- The binding of a context pattern, or of a pattern of a clause, by the operations of rendering
    (each.context-pattern, await.value-pattern). -/
theorem ctx_bind (W : World) (l : Late) (st : Bool) (sc : Scope Val) (p : Js) (q : Pat) (v : Val)
    (hq : parsePat p.text = some q) :
    (ctxW W l st).bind sc p v = liftR (serverBind (W.answers (valsOf sc) l v) q) := by
  simp only [ctxW, hq]

/-- The variable of the index of an each block (each.render). -/
def indexBind (C : RCtx Val) (idx : Option String) (i : Nat) : Scope Val := match idx with
  | none => []
  | some n => [(n, .val (C.index i))]

/-- **each.context-pattern**: the scope of the item for the element `x` at position `i` is that of the
    block with the index and, in front, the identifiers of the pattern with the values `E` that
    BindingInitialization gives them (`server_bind_eq`), which are the parts of `x` (`parts`). -/
theorem each_scope (W : World) (l : Late) (st : Bool) (sc : Scope Val) (p : Js) (q : Pat)
    (idx : Option String) (x : Val) (i : Nat) (E : Env) (hq : parsePat p.text = some q)
    (h : serverBind (W.answers (valsOf sc) l x) q = .ok E) :
    itemScope (ctxW W l st) sc (some p) idx x i =
        .ok (valBinds E ++ indexBind (ctxW W l st) idx i ++ sc) ∧
      E.map (fun e => (e.1, (Except.ok e.2 : Except Val Val))) =
        (q.paths [] 0).map (fun r => (r.1, follow (W.answers (valsOf sc) l x) q.names E r.2 x)) := by
  refine ⟨?_, (parts _ q x E rfl h).2⟩
  simp only [itemScope, ctx_bind W l st sc p q x hq, h, liftR, bind, Except.bind, pure, Except.pure]
  cases idx <;> rfl

/-- The scopes of the items of the list `xs`, when every element can be bound: `each_scope` for each
    (each.context-pattern). -/
theorem each_elements (W : World) (l : Late) (st : Bool) (sc : Scope Val) (coll p : Js) (q : Pat)
    (idx : Option String) (xs : List Val) (E : Nat → Env) (hq : parsePat p.text = some q)
    (hxs : eachListOf (ctxW W l st) sc coll = .ok xs)
    (h : ∀ i x, xs[i]? = some x → serverBind (W.answers (valsOf sc) l x) q = .ok (E i)) :
    Pkg09ControlFlow05.Elements (ctxW W l st) sc coll (some p) idx xs
      (fun i => valBinds (E i) ++ indexBind (ctxW W l st) idx i ++ sc) :=
  ⟨hxs, fun i x hx => (each_scope W l st sc p q idx x i (E i) hq (h i x hx)).1⟩

section blocks
variable (P : SvelteRender.Prog) (W : World) (l : Late) (st : Bool)

/-- **each.context-pattern** for `mount` and `update`: an unkeyed each block with a destructuring
    context instantiates, and updates from any state, its items in the scopes of `each_scope`: for
    the element at position `i`, the identifiers `E i` with the parts of the element. -/
theorem each_mount_update (g : Nat) (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (coll p : Js) (q : Pat) (idx : Option String) (body fb : List RNode)
    (items fbI : List (Inst Val)) (fbOn : Bool) (xs : List Val) (E : Nat → Env)
    (hq : parsePat p.text = some q) (hxs : eachListOf (ctxW W l st) sc coll = .ok xs)
    (h : ∀ i x, xs[i]? = some x → serverBind (W.answers (valsOf sc) l x) q = .ok (E i)) :
    let scopes := (List.range xs.length).map
      (fun i => valBinds (E i) ++ indexBind (ctxW W l st) idx i ++ sc)
    mNode P (ctxW W l st) g callM path sc (.each coll (some p) idx none body fb) =
        Pkg09ControlFlow05.mountItems P (ctxW W l st) g callM path sc body fb (xs, scopes, []) ∧
      uNode P (ctxW W l st) g callM callU path sc (.each coll (some p) idx none body fb)
          (.each items fbOn fbI) =
        Pkg09ControlFlow05.updateItems P (ctxW W l st) g callM callU path sc false body fb items fbOn fbI
          (xs, scopes, []) :=
  Pkg09ControlFlow05.each_unkeyed_no_duplicate P (ctxW W l st) g callM callU path sc coll (some p) idx
    body fb items fbI fbOn (each_elements W l st sc coll p q idx xs E hq hxs h)

/-- **each.context-pattern** for `render` (server rendering, each.server): the content of an unkeyed
    each block with a destructuring context is that of the body in the scopes of `each_scope`, in
    list order. -/
theorem each_render (call : Scope Val → List RNode → R Val (List (Tree Val))) (sc : Scope Val) (coll p : Js)
    (q : Pat) (idx : Option String) (body fb : List RNode) (xs : List Val) (E : Nat → Env)
    (hq : parsePat p.text = some q) (hxs : eachListOf (ctxW W l st) sc coll = .ok xs) (hne : xs ≠ [])
    (h : ∀ i x, xs[i]? = some x → serverBind (W.answers (valsOf sc) l x) q = .ok (E i)) :
    rNode P (ctxW W l st) call sc (.each coll (some p) idx none body fb) = (do
      let trees ← mapR (fun s0 => do
        let s ← fragScope (ctxW W l st) s0 body
        rList P (ctxW W l st) call s body)
        ((List.range xs.length).map (fun i => valBinds (E i) ++ indexBind (ctxW W l st) idx i ++ sc))
      pure trees.flatten) := by
  have he := each_elements W l st sc coll p q idx xs E hq hxs h
  have h2 := Pkg09ControlFlow05.mapM_indexed
    (fun (x, i) => itemScope (ctxW W l st) sc (some p) idx x i) _ xs 0
    (fun i x hx => by simpa using he.scope i x hx)
  simp only [Nat.zero_add] at h2
  have h1 := hxs
  simp only [eachListOf, bind, Except.bind] at h1
  split at h1
  · cases h1
  · rename_i v hv
    have hemp : xs.isEmpty = false := by cases xs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    simp only [rNode, bind, Except.bind, hv, h1, h2, eachKeys, pure, Except.pure, hasDup, hemp,
      Bool.false_eq_true, ite_false, List.append_assoc]

/-- **each.context-pattern.tdz**, and every other exception of the binding: when the pattern cannot be
    bound to the element at position `i`, and those before it can, the exception is that of the each
    block, for `render`, `mount` and `update`, whatever its body and its key are. By `tdz` it is a
    ReferenceError when an evaluated default value refers to a later identifier. -/
theorem each_pattern_throws (call : Scope Val → List RNode → R Val (List (Tree Val))) (g : Nat)
    (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (coll p : Js) (q : Pat) (idx : Option String) (key : Option Js)
    (body fb : List RNode) (items fbI : List (Inst Val)) (fbOn : Bool) (pre : List Val) (x : Val)
    (post : List Val) (e : Val) (hq : parsePat p.text = some q)
    (hxs : eachListOf (ctxW W l st) sc coll = .ok (pre ++ x :: post))
    (hpre : ∀ y ∈ pre, ∃ E, serverBind (W.answers (valsOf sc) l y) q = .ok E)
    (hx : serverBind (W.answers (valsOf sc) l x) q = .error e) :
    rNode P (ctxW W l st) call sc (.each coll (some p) idx key body fb) = .error (.js e) ∧
    mNode P (ctxW W l st) g callM path sc (.each coll (some p) idx key body fb) = .error (.js e) ∧
    uNode P (ctxW W l st) g callM callU path sc (.each coll (some p) idx key body fb)
      (.each items fbOn fbI) = .error (.js e) := by
  have hm : ∀ (pre : List Val) (k : Nat),
      (∀ y ∈ pre, ∃ E, serverBind (W.answers (valsOf sc) l y) q = .ok E) →
      (indexed (pre ++ x :: post) k).mapM
        (fun (x, i) => itemScope (ctxW W l st) sc (some p) idx x i) = .error (.js e) := by
    intro pre
    induction pre with
    | nil =>
      intro k _
      simp only [List.nil_append, indexed, List.mapM_cons, bind, Except.bind]
      have : itemScope (ctxW W l st) sc (some p) idx x k = .error (.js e) := by
        simp only [itemScope, ctx_bind W l st sc p q x hq, hx, liftR, bind, Except.bind]
      rw [this]
    | cons y pre ih =>
      intro k hy
      obtain ⟨E, hE⟩ := hy y (by simp)
      simp only [List.cons_append, indexed, List.mapM_cons, bind, Except.bind]
      rw [(each_scope W l st sc p q idx y k E hq hE).1]
      simp only [ih (k + 1) (fun z hz => hy z (by simp [hz]))]
  have h2 := hm pre 0 hpre
  have h1 := hxs
  simp only [eachListOf, bind, Except.bind] at h1
  split at h1
  · cases h1
  · rename_i v hv
    refine ⟨?_, ?_, ?_⟩ <;> simp only [rNode, mNode, uNode, bind, Except.bind, hv, h1, h2]

/-! ## Await blocks -/

/-- **await.value-pattern** for the then clause. When the value of the expression is not a thenable, or
    is a fulfilled promise, with the then value `w`, the then clause is rendered (`render`),
    instantiated (`mount`) and updated (`update`) in the scope of the block with the identifiers `E`
    of the value pattern in front: those that BindingInitialization of the pattern with `w` gives
    (`server_bind_eq`), each with its part of `w` (`parts`). When it throws, so does the block. -/
theorem await_then (call : Scope Val → List RNode → R Val (List (Tree Val))) (g : Nat)
    (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (e p : Js) (q : Pat) (pend tb cb : List RNode) (cp : Option Js)
    (hc : Bool) (is : List (Inst Val)) (v w : Val) (hq : parsePat p.text = some q)
    (hv : (ctxW W l st).eval sc e = .ok v) (hs : (ctxW W l st).awaitState v = .ok (.value w)) :
    (∀ E, serverBind (W.answers (valsOf sc) l w) q = .ok E →
      rNode P (ctxW W l st) call sc (.await e pend (some p) tb cp cb hc) = (do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) tb
        rList P (ctxW W l st) call s tb) ∧
      mNode P (ctxW W l st) g callM path sc (.await e pend (some p) tb cp cb hc) = (do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) tb
        let c ← mList P (ctxW W l st) g callM path 0 s tb
        pure (.await 1 c)) ∧
      uNode P (ctxW W l st) g callM callU path sc (.await e pend (some p) tb cp cb hc) (.await 1 is) = (do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) tb
        let c ← uList P (ctxW W l st) g callM callU path 0 s tb is
        pure (.await 1 c))) ∧
    (∀ x, serverBind (W.answers (valsOf sc) l w) q = .error x →
      rNode P (ctxW W l st) call sc (.await e pend (some p) tb cp cb hc) = .error (.js x) ∧
      mNode P (ctxW W l st) g callM path sc (.await e pend (some p) tb cp cb hc) = .error (.js x) ∧
      uNode P (ctxW W l st) g callM callU path sc (.await e pend (some p) tb cp cb hc) (.await 1 is) =
        .error (.js x)) := by
  constructor
  · intro E hE
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [rNode, mNode, uNode, hv, hs, bind, Except.bind, ctx_bind W l st sc p q w hq, hE, liftR,
        ite_true]
  · intro x hE
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [rNode, mNode, uNode, hv, hs, bind, Except.bind, ctx_bind W l st sc p q w hq, hE, liftR]

/-- **await.value-pattern** for the catch clause: as `await_then`, with the error pattern and the
    rejection reason `w` of the promise. -/
theorem await_catch (call : Scope Val → List RNode → R Val (List (Tree Val))) (g : Nat)
    (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (e p : Js) (q : Pat) (pend tb cb : List RNode) (tp : Option Js)
    (is : List (Inst Val)) (v w : Val) (hq : parsePat p.text = some q)
    (hv : (ctxW W l st).eval sc e = .ok v) (hs : (ctxW W l st).awaitState v = .ok (.rejected w)) :
    (∀ E, serverBind (W.answers (valsOf sc) l w) q = .ok E →
      rNode P (ctxW W l st) call sc (.await e pend tp tb (some p) cb true) = (do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) cb
        rList P (ctxW W l st) call s cb) ∧
      mNode P (ctxW W l st) g callM path sc (.await e pend tp tb (some p) cb true) = (do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) cb
        let c ← mList P (ctxW W l st) g callM path 0 s cb
        pure (.await 2 c)) ∧
      uNode P (ctxW W l st) g callM callU path sc (.await e pend tp tb (some p) cb true) (.await 2 is) = (do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) cb
        let c ← uList P (ctxW W l st) g callM callU path 0 s cb is
        pure (.await 2 c))) ∧
    (∀ x, serverBind (W.answers (valsOf sc) l w) q = .error x →
      rNode P (ctxW W l st) call sc (.await e pend tp tb (some p) cb true) = .error (.js x) ∧
      mNode P (ctxW W l st) g callM path sc (.await e pend tp tb (some p) cb true) = .error (.js x) ∧
      uNode P (ctxW W l st) g callM callU path sc (.await e pend tp tb (some p) cb true) (.await 2 is) =
        .error (.js x)) := by
  constructor
  · intro E hE
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [rNode, mNode, uNode, hv, hs, bind, Except.bind, ctx_bind W l st sc p q w hq, hE, liftR,
        ite_true]
  · intro x hE
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [rNode, mNode, uNode, hv, hs, bind, Except.bind, ctx_bind W l st sc p q w hq, hE, liftR,
        ite_true]
end blocks

/-! ## Bindings to members -/

theorem lookup_map_replace (k : PKey) (v : Val) (j : PKey) : ∀ ps : List (PKey × Val),
    (ps.map (fun e => if e.1 = k then (k, v) else e)).lookup j =
      if j = k then (ps.lookup k).map (fun _ => v) else ps.lookup j
  | [] => by simp
  | (i, x) :: ps => by
    have ih := lookup_map_replace k v j ps
    simp only [List.map_cons, List.lookup_cons]
    by_cases hi : i = k
    · subst hi
      simp only [ite_true]
      by_cases hj : j = i
      · subst hj; simp
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 hj, ih, hj, ite_false]
    · simp only [hi, ite_false, beq_eq_false_iff_ne.2 (Ne.symm hi)]
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 hj, ih]

theorem lookup_append_none {k j : PKey} (v : Val) : ∀ ps : List (PKey × Val), ps.lookup k = none →
    (ps ++ [(k, v)]).lookup j = if j = k then some v else ps.lookup j
  | [], _ => by
    by_cases hj : j = k
    · subst hj; simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.2 hj, hj]
  | (i, x) :: ps, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h
    · rename_i hki
      have ih := lookup_append_none (j := j) v ps h
      simp only [List.cons_append, List.lookup_cons, ih]
      by_cases hj : j = i
      · subst hj
        have : j ≠ k := fun hh => by subst hh; simp at hki
        simp [this]
      · simp only [beq_eq_false_iff_ne.2 hj]

/-- A write to a property changes this property only (each.bind-member). -/
theorem setProp_get {c c' : Val} {k : PKey} {v : Val} (h : setProp c k v = some c') (j : PKey) :
    propOf c' j = if j = k then v else propOf c j := by
  cases c
  case obj ps =>
    simp only [setProp, Option.some.injEq] at h
    subst h
    simp only [propOf]
    split
    · rename_i hs
      rw [lookup_map_replace]
      by_cases hj : j = k
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        simp [hj, hw]
      · simp [hj]
    · rename_i hs
      rw [lookup_append_none v ps (Option.not_isSome_iff_eq_none.1 hs)]
      by_cases hj : j = k <;> simp [hj]
  case arr xs =>
    cases k with
    | name s => simp [setProp] at h
    | idx n =>
      simp only [setProp] at h
      split at h
      · rename_i hn
        simp only [Option.some.injEq] at h
        subst h
        cases j with
        | idx m =>
          simp only [propOf, List.getElem?_set, PKey.idx.injEq]
          by_cases hm : n = m
          · subst hm; simp [hn]
          · simp [hm, Ne.symm hm]
        | name s => simp [propOf]
      · cases h
  all_goals simp [setProp] at h

/-- **A write changes exactly one property of one object** (each.bind-member): after the write of `v` to
    the property `k` of the object at `a`, this property is `v`; every other property of the object,
    every other object of the heap and every variable is as before. -/
theorem write_frame {W W' : World} {a : Nat} {k : PKey} {v : Val} (h : W.write a k v = some W') :
    propOf (W'.at a) k = v ∧ (∀ j, j ≠ k → propOf (W'.at a) j = propOf (W.at a) j) ∧
      (∀ b, b ≠ a → W'.at b = W.at b) ∧ W'.vars = W.vars := by
  unfold World.write at h
  split at h
  · rename_i ha
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have h1 : World.at { W with heap := W.heap.set a c } a = c := by
      simp [World.at, ha]
    refine ⟨by rw [h1, setProp_get hc]; simp, fun j hj => by rw [h1, setProp_get hc]; simp [hj],
      fun b hb => ?_, rfl⟩
    simp only [World.at, List.getElem?_set]
    simp [Ne.symm hb]
  · cases h

/-- Every property of an ordinary object of the heap can be written (each.bind-member). -/
theorem write_object (W : World) (a : Nat) (k : PKey) (v : Val) (ps : List (PKey × Val))
    (h : W.heap[a]? = some (.obj ps)) : ∃ W', W.write a k v = some W' := by
  have ha := (List.getElem?_eq_some_iff.1 h).1
  simp only [World.write, ha, ite_true, World.at, h, Option.getD_some, setProp, Option.map_some]
  exact ⟨_, rfl⟩

/-- `memberOf` splits a member expression into its object and its key (each.bind-member): the member
    expression reads the property that the set function writes. -/
theorem memberOf_eval (A : Answers) (look : String → Prog Val) (t e k : TE) (h : memberOf t = some (e, k))
    (a : Nat) (j : Val) (he : out A (evalE look e) = .ok (.ref a)) (hk : out A (evalE look k) = .ok j) :
    out A (evalE look t) = A (.get a (toKey (toText j))) := by
  cases t <;> simp only [memberOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case mem e' s opt =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [evalE, out_ret, Except.ok.injEq] at hk
    subst hk
    simp only [evalE, out_bind, he, ebind_ok, nullish, Bool.and_false, Bool.false_eq_true, ite_false,
      getP, out_askQ, ofTiny, toText]
  case idx e' i =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [evalE, out_bind, he, hk, ebind_ok, getP, out_askQ]

/-- The set function of a `bind:` directive with the member expression `t = e.k` (or `e[k]`), in an
    item with any cells: when the object `e` is the object at `a`, the value is written to the
    property `k` of this object, and nothing else changes (each.bind-member, `write_frame`). `E` are
    the identifiers of the context pattern, so `e` may start at any of them. -/
theorem bind_member (b : Block) (W : World) (l : Late) (it : Item) (t e k : TE) (v : Val) (E : Env)
    (a : Nat) (j : Val) (W' : World) (hc : Inv b.pat.names (codeOf b.pat).1 it.cache)
    (hE : serverBind (b.answers W l it) b.pat = .ok E) (ht : memberOf t = some (e, k))
    (he : out (b.answers W l it) (evalE (lookE b.pat.names E) e) = .ok (.ref a))
    (hk : out (b.answers W l it) (evalE (lookE b.pat.names E) k) = .ok j)
    (hw : W.write a (toKey (toText j)) v = some W') : (b.setMember W l it t v).1 = .ok W' := by
  have h1 := client_reads (b.answers W l it) b.pat it.elem E rfl hE it.cache hc e
  have h2 := (bodyC_agrees (b.answers W l it) b.pat.names (codeOf b.pat).1
    (evalE (lookN b.pat.names (codeOf b.pat).2) e) it.cache hc).2.2
  have h3 := client_reads (b.answers W l it) b.pat it.elem E rfl hE _ h2 k
  simp only [Block.setMember, ht, runAll, Block.expr, h1, he, h3, hk, Except.map, hw]

/-! ### The items of a block have the elements of its list -/

/-- Item number `n` of a block is bound to element number `n` of the list and has this position
    (each.render, each.keyed.index, each.unkeyed.positional). -/
theorem items_elem (b : Block) (W : World) (l : Late) (old : List Item) : ∀ (xs : List Val) (i : Nat)
    (its : List (Item × Bool)), b.items W l old xs i = .ok its → its.length = xs.length ∧
    ∀ n it nw, its[n]? = some (it, nw) → xs[n]? = some it.elem ∧ it.index = i + n
  | [], i, its, h => by
    simp only [Block.items, Except.ok.injEq] at h; subst h
    exact ⟨rfl, fun n it nw h => by simp at h⟩
  | x :: xs, i, its, h => by
    simp only [Block.items, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i k _ rest hr
        obtain ⟨h1, h2⟩ := items_elem b W l old xs (i + 1) rest hr
        have key : ∀ (it0 : Item) (nw0 : Bool), it0.elem = x → it0.index = i → its = (it0, nw0) :: rest →
            its.length = (x :: xs).length ∧ ∀ n it nw, its[n]? = some (it, nw) →
              (x :: xs)[n]? = some it.elem ∧ it.index = i + n := by
          intro it0 nw0 he hi hs
          subst hs
          refine ⟨by simp [h1], fun n it nw hn => ?_⟩
          cases n with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn
            obtain ⟨rfl, _⟩ := hn
            exact ⟨by simp [he], by simp [hi]⟩
          | succ n =>
            simp only [List.getElem?_cons_succ] at hn ⊢
            obtain ⟨g1, g2⟩ := h2 n it nw hn
            exact ⟨g1, by omega⟩
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          exact key _ _ rfl rfl h.symm
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          exact key _ _ rfl rfl h.symm

/-- The cells of an item that a block takes over are consistent if those of the old items are, so the
    hypothesis `Inv` of `client_reads` and `bind_member` holds for every item that `flush` creates
    or updates (each.context-pattern.default-once). -/
theorem items_inv (b : Block) (W : World) (l : Late) (old : List Item)
    (ho : ∀ it ∈ old, Inv b.pat.names (codeOf b.pat).1 it.cache) : ∀ (xs : List Val) (i : Nat)
    (its : List (Item × Bool)), b.items W l old xs i = .ok its →
    ∀ q ∈ its, Inv b.pat.names (codeOf b.pat).1 q.1.cache
  | [], i, its, h, q, hq => by
    simp only [Block.items, Except.ok.injEq] at h; subst h; simp at hq
  | x :: xs, i, its, h, q, hq => by
    simp only [Block.items, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i k _ rest hr
        split at h
        · rename_i it hf
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ho it (List.mem_of_find?_eq_some hf)
          · exact items_inv b W l old ho xs _ rest hr q hq
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Inv.nil _ _
          · exact items_inv b W l old ho xs _ rest hr q hq

theorem runItems_inv (b : Block) (W : World) (l : Late) (dev : Bool) : ∀ (its : List (Item × Bool)),
    (∀ q ∈ its, Inv b.pat.names (codeOf b.pat).1 q.1.cache) → ∀ r, (b.runItems W l dev its).1 = .ok r →
    r.map (fun q => (q.1.elem, q.1.index)) = its.map (fun q => (q.1.elem, q.1.index)) ∧
    ∀ q ∈ r, Inv b.pat.names (codeOf b.pat).1 q.1.cache
  | [], _, r, h => by
    simp only [Block.runItems, Except.ok.injEq] at h; subst h; exact ⟨rfl, fun q hq => by simp at hq⟩
  | (it, nw) :: rest, hi, r, h => by
    have hc := (runAll_once b.pat.names (codeOf b.pat).1 0 (fun _ => False) (fun _ _ _ h => h.elim)
      (b.answers W l it))
    have hinv : ∀ (ms : List (Prog Val)) (c : Cache), Inv b.pat.names (codeOf b.pat).1 c →
        Inv b.pat.names (codeOf b.pat).1 (runAll (b.answers W l it) b.pat.names (codeOf b.pat).1 ms c).2.1 := by
      intro ms
      induction ms with
      | nil => intro c h; exact h
      | cons m ms ih =>
        intro c h
        have h2 := (bodyC_agrees (b.answers W l it) b.pat.names (codeOf b.pat).1 m c h).2.2
        simp only [runAll]
        split
        · exact h2
        · exact ih _ h2
    simp only [Block.runItems] at h
    split at h
    · cases h
    · rename_i vs hv
      cases hr : (b.runItems W l dev rest).1 with
      | error e => rw [hr] at h; cases h
      | ok r' =>
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := runItems_inv b W l dev rest (fun q hq => hi q (by simp [hq])) r' hr
        refine ⟨by simp only [List.map_cons, h1]; rfl, fun q hq => ?_⟩
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hinv _ _ (hi (it, nw) (by simp))
        · exact h2 q hq

/-- After a flush of a block, item number `n` is bound to element number `n` of its list, at position
    `n`, and its cells are consistent, if those of the old items were (each.render, each.bind-member).
    So every item that a run of the block reaches satisfies the hypotheses of `bind_context` and
    `bind_index`. -/
theorem flush_items (b : Block) (W : World) (l : Late) (dev : Bool) (old : List Item)
    (r : List (Item × List Val)) (xs : List Val)
    (ho : ∀ it ∈ old, Inv b.pat.names (codeOf b.pat).1 it.cache) (hxs : b.list W = .ok xs)
    (h : (b.flush W l dev old).1 = .ok r) : r.length = xs.length ∧ ∀ (n : Nat) (it : Item) (vs : List Val),
      r[n]? = some (it, vs) → xs[n]? = some it.elem ∧ it.index = n ∧
        Inv b.pat.names (codeOf b.pat).1 it.cache := by
  simp only [Block.flush, hxs, ebind_ok] at h
  split at h
  · cases h
  · rename_i its hi
    obtain ⟨h1, h2⟩ := items_elem b W l old xs 0 its hi
    obtain ⟨h3, h4⟩ := runItems_inv b W l dev its (items_inv b W l old ho xs 0 its hi) r h
    have hl : r.length = its.length := by simpa using congrArg List.length h3
    refine ⟨by omega, fun n it vs hn => ?_⟩
    have h5 := congrArg (·[n]?) h3
    simp only [List.getElem?_map, hn, Option.map_some] at h5
    cases hq : its[n]? with
    | none => rw [hq] at h5; cases h5
    | some q =>
      rw [hq] at h5
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
      obtain ⟨g1, g2⟩ := h2 n q.1 q.2 hq
      exact ⟨by rw [h5.1]; exact g1, by rw [h5.2, g2]; omega, h4 _ (List.mem_of_getElem? hn)⟩

/-! ### The two forms of the requirement -/

theorem serverBind_id (A : Answers) (x : String) (v : Val) (hv : A .elem = .ok v) :
    serverBind A (.id x) = .ok [(x, v)] := by
  rw [server_bind_eq A _ v hv]; rfl

/-- **each.bind-member**, a member of the context, as `bind:value={item.name}`: in the item bound to the
    object at `a`, which is the element at its position (`flush_items`), the set function writes the
    value to the property `name` of this object; by `write_frame` no other property and no other
    element changes. -/
theorem bind_context (b : Block) (W : World) (l : Late) (it : Item) (item name : String) (opt : Bool)
    (v : Val) (a : Nat) (W' : World) (hp : b.pat = .id item)
    (hc : Inv b.pat.names (codeOf b.pat).1 it.cache) (ha : it.elem = .ref a)
    (hw : W.write a (toKey name) v = some W') :
    (b.setMember W l it (.mem (.var item) name opt) v).1 = .ok W' := by
  refine bind_member b W l it _ (.var item) (.lit (.str name)) v [(item, .ref a)] a (.str name) W' hc
    (by rw [hp]; exact serverBind_id _ _ _ (by rw [← ha]; rfl)) rfl ?_ rfl hw
  simp [evalE, lookE, out_ret]

/-- each.bind-member, a member of an identifier of a destructuring context, as `bind:value={address.city}`
    with the context `{ address }`: the value is written to the property of the part of the element that
    the identifier refers to (`parts`). -/
theorem bind_context_part (b : Block) (W : World) (l : Late) (it : Item) (x name : String) (opt : Bool)
    (v : Val) (a : Nat) (W' : World) (E : Env) (hc : Inv b.pat.names (codeOf b.pat).1 it.cache)
    (hE : serverBind (b.answers W l it) b.pat = .ok E) (ha : E.lookup x = some (.ref a))
    (hw : W.write a (toKey name) v = some W') :
    (b.setMember W l it (.mem (.var x) name opt) v).1 = .ok W' := by
  refine bind_member b W l it _ (.var x) (.lit (.str name)) v E a (.str name) W' hc hE rfl ?_ rfl hw
  simp [evalE, lookE, ha, out_ret]

theorem toKey_index (i : Nat) : toKey (toText (.int i)) = .idx i := by
  have h1 : toText (.int i) = toString i := rfl
  have h2 : (toString i).toNat? = some i := Nat.toNat?_repr i
  rw [h1]
  simp only [toKey, h2, ite_true]

/-- The object of `items[i].name` in the item at position `it.index` is the element at this position of
    the collection (each.bind-member). -/
theorem index_object (b : Block) (W : World) (l : Late) (it : Item) (items i : String) (E : Env)
    (h : Nat) (xs : List Val) (hi : b.idx = some i) (hn : items ≠ i)
    (hE : E.map Prod.fst = b.pat.names) (h1 : items ∉ b.pat.names) (h2 : i ∉ b.pat.names)
    (hl : W.vars.lookup items = some (.ref h)) (hh : W.at h = .arr xs) (x : Val)
    (hx : xs[it.index]? = some x) :
    out (b.answers W l it) (evalE (lookE b.pat.names E) (.idx (.var items) (.var i))) = .ok x := by
  have hlook : ∀ y, y ∉ b.pat.names → lookE b.pat.names E y = askQ (.glob y) := by
    intro y hy
    have : E.lookup y = none := by
      cases hq : E.lookup y with
      | none => rfl
      | some w => rw [← hE] at hy; exact absurd (List.mem_map_of_mem (f := Prod.fst) (lookup_mem hq)) hy
    simp [lookE, this, hy]
  have e1 : b.answers W l it (.glob items) = .ok (.ref h) := by
    simp [Block.answers, Block.indexVars, hi, World.answers, List.lookup_cons, beq_eq_false_iff_ne.2 hn, hl]
  have e2 : b.answers W l it (.glob i) = .ok (.int it.index) := by
    simp [Block.answers, Block.indexVars, hi, World.answers]
  simp only [evalE, out_bind, hlook _ h1, hlook _ h2, out_askQ, e1, e2, ebind_ok, toKey_index, getP]
  simp [Block.answers, World.answers, hh, propOf, hx]

/-- **each.bind-member**, a member of the collection accessed through the index, as
    `bind:value={items[i].name}`: when `items` is the array at `h`, the set function in the item at
    position `it.index` writes the value to the property `name` of the object at `a`, the element of the
    array at this position; by `write_frame` nothing else changes. The context may be any pattern that
    does not declare the names `items` and `i`. -/
theorem bind_index (b : Block) (W : World) (l : Late) (it : Item) (items i name : String) (opt : Bool)
    (v : Val) (a h : Nat) (xs : List Val) (W' : World) (E : Env) (hi : b.idx = some i) (hn : items ≠ i)
    (hc : Inv b.pat.names (codeOf b.pat).1 it.cache) (hE : serverBind (b.answers W l it) b.pat = .ok E)
    (h1 : items ∉ b.pat.names) (h2 : i ∉ b.pat.names) (hl : W.vars.lookup items = some (.ref h))
    (hh : W.at h = .arr xs) (hx : xs[it.index]? = some (.ref a))
    (hw : W.write a (toKey name) v = some W') :
    (b.setMember W l it (.mem (.idx (.var items) (.var i)) name opt) v).1 = .ok W' :=
  bind_member b W l it _ (.idx (.var items) (.var i)) (.lit (.str name)) v E a (.str name) W' hc hE rfl
    (index_object b W l it items i E h xs hi hn (parts _ _ _ E rfl hE).1 h1 h2 hl hh _ hx) rfl hw

/-- After the write, every item that is bound to the same object shows the new value of the member
    (each.bind-member, each.item.reactive). -/
theorem bind_context_shows (b : Block) (W W' : World) (l : Late) (it : Item) (item name : String)
    (v : Val) (a : Nat) (hp : b.pat = .id item) (hc : Inv b.pat.names (codeOf b.pat).1 it.cache)
    (ha : it.elem = .ref a) (hw : W.write a (toKey name) v = some W') :
    (bodyC (b.answers W' l it) b.pat.names (codeOf b.pat).1
      (b.expr (codeOf b.pat).2 (.mem (.var item) name false)) it.cache).out = .ok v := by
  have hE : serverBind (b.answers W' l it) b.pat = .ok [(item, .ref a)] := by
    rw [hp]; exact serverBind_id _ _ _ (by rw [← ha]; rfl)
  rw [Block.expr, client_reads (b.answers W' l it) b.pat it.elem _ rfl hE it.cache hc]
  rw [memberOf_eval _ _ _ (.var item) (.lit (.str name)) rfl a (.str name)
    (by simp [evalE, lookE, out_ret]) rfl]
  simp only [Block.answers, World.answers, toText, (write_frame hw).1]

/-- After the write, `items[i].name` shows the new value in the item, unless the element is the collection
    itself (each.bind-member, each.item.reactive). -/
theorem bind_index_shows (b : Block) (W W' : World) (l : Late) (it : Item) (items i name : String)
    (v : Val) (a h : Nat) (xs : List Val) (E : Env) (hi : b.idx = some i) (hn : items ≠ i)
    (hc : Inv b.pat.names (codeOf b.pat).1 it.cache) (hE : serverBind (b.answers W' l it) b.pat = .ok E)
    (h1 : items ∉ b.pat.names) (h2 : i ∉ b.pat.names) (hl : W.vars.lookup items = some (.ref h))
    (hh : W.at h = .arr xs) (hx : xs[it.index]? = some (.ref a)) (hah : h ≠ a)
    (hw : W.write a (toKey name) v = some W') :
    (bodyC (b.answers W' l it) b.pat.names (codeOf b.pat).1
      (b.expr (codeOf b.pat).2 (.mem (.idx (.var items) (.var i)) name false)) it.cache).out = .ok v := by
  obtain ⟨g1, _, g3, g4⟩ := write_frame hw
  rw [Block.expr, client_reads (b.answers W' l it) b.pat it.elem _ rfl hE it.cache hc]
  rw [memberOf_eval _ _ _ (.idx (.var items) (.var i)) (.lit (.str name)) rfl a (.str name)
    (index_object b W' l it items i E h xs hi hn (parts _ _ _ E rfl hE).1 h1 h2 (by rw [g4]; exact hl)
      (by rw [g3 h hah]; exact hh) _ hx) rfl]
  simp only [Block.answers, World.answers, toText, g1]

end SvelteRender.Pkg09ControlFlow06
