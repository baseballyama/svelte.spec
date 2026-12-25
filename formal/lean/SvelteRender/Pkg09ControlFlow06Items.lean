/-
  Annex D.6 (SvelteRender): binding patterns in keyed each blocks and in clauses that an await block
  switches to, and what the runs of a whole each block show, evaluate and throw on the client.

  * `each_keyed_mount_update`, `each_keyed_render`: keyed each blocks (each.context-pattern).
  * `await_then_switch`, `await_catch_switch`: the update in which the promise settles
    (await.value-pattern).
  * `runItem_shows`, `flush_shows`, `flush_total`: the values that a run of a block shows are those
    of the expressions of the body with the identifiers of BindingInitialization, in development and
    in production mode, whatever the items hold from earlier runs (each.context-pattern,
    each.bind-member).
  * `block_default_once`: over any sequence of runs of a block, for an element value that stays bound
    to an item, which may move (each.context-pattern.default-once).
  * `dev_first`, `dev_tdz`, `flush_dev_tdz`: the exception of the block in development mode is a
    ReferenceError (each.context-pattern.tdz).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Reqs

namespace SvelteRender.Pkg09ControlFlow06

set_option linter.unusedSectionVars false

open SvelteCore
open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-! ## Keyed each blocks, and await blocks that switch their clause -/

section blocks
variable (P : SvelteRender.Prog) (W : World) (l : Late) (st : Bool)

/-- **each.context-pattern** for `mount` and `update` of a keyed each block, from any items: the keys
    are evaluated, and the items are instantiated and updated, in the scopes of `each_scope`: for the
    element at position `i`, the identifiers `E i` with the parts of the element. -/
theorem each_keyed_mount_update (g : Nat)
    (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (coll p k : Js) (q : Pat) (idx : Option String) (body fb : List RNode)
    (items fbI : List (Inst Val)) (fbOn : Bool) (xs : List Val) (E : Nat → Env) (key : Nat → Val)
    (hq : parsePat p.text = some q) (hxs : eachListOf (ctxW W l st) sc coll = .ok xs)
    (h : ∀ i x, xs[i]? = some x → serverBind (W.answers (valsOf sc) l x) q = .ok (E i))
    (hk : ∀ i, i < xs.length →
      (ctxW W l st).eval (valBinds (E i) ++ indexBind (ctxW W l st) idx i ++ sc) k = .ok (key i))
    (hd : ¬ ∃ i j, i < j ∧ j < xs.length ∧ strictEq (key i) (key j) = true) :
    let scopes := (List.range xs.length).map
      (fun i => valBinds (E i) ++ indexBind (ctxW W l st) idx i ++ sc)
    let keys := (List.range xs.length).map key
    mNode P (ctxW W l st) g callM path sc (.each coll (some p) idx (some k) body fb) =
        Pkg09ControlFlow05.mountItems P (ctxW W l st) g callM path sc body fb (xs, scopes, keys) ∧
      uNode P (ctxW W l st) g callM callU path sc (.each coll (some p) idx (some k) body fb)
          (.each items fbOn fbI) =
        Pkg09ControlFlow05.updateItems P (ctxW W l st) g callM callU path sc true body fb items fbOn fbI
          (xs, scopes, keys) :=
  (Pkg09ControlFlow05.each_key_duplicate P (ctxW W l st) g callM callU path sc coll (some p) idx
    body fb items fbI fbOn k key (each_elements W l st sc coll p q idx xs E hq hxs h) hk).2 hd

/-- **each.context-pattern** for `render` of a keyed each block: its content is that of the body in the
    scopes of `each_scope`, in list order, as for an unkeyed one (`each_render`). -/
theorem each_keyed_render (call : Scope Val → List RNode → R Val (List (Tree Val))) (sc : Scope Val)
    (coll p k : Js) (q : Pat) (idx : Option String) (body fb : List RNode) (xs : List Val) (E : Nat → Env)
    (key : Nat → Val) (hq : parsePat p.text = some q)
    (hxs : eachListOf (ctxW W l st) sc coll = .ok xs) (hne : xs ≠ [])
    (h : ∀ i x, xs[i]? = some x → serverBind (W.answers (valsOf sc) l x) q = .ok (E i))
    (hk : ∀ i, i < xs.length →
      (ctxW W l st).eval (valBinds (E i) ++ indexBind (ctxW W l st) idx i ++ sc) k = .ok (key i))
    (hd : ¬ ∃ i j, i < j ∧ j < xs.length ∧ strictEq (key i) (key j) = true) :
    rNode P (ctxW W l st) call sc (.each coll (some p) idx (some k) body fb) = (do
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
  simp only [List.append_assoc] at h2 hk ⊢
  have hkeys : eachKeys (ctxW W l st) (some k) ((List.range xs.length).map
      (fun i => valBinds (E i) ++ (indexBind (ctxW W l st) idx i ++ sc))) =
      .ok ((List.range xs.length).map key) := by
    have := Pkg09ControlFlow05.mapR_map (ι := Nat) (fun s => (ctxW W l st).eval s k)
      (fun i => valBinds (E i) ++ (indexBind (ctxW W l st) idx i ++ sc)) (fun _ => true) key (.model "")
      (List.range xs.length) (fun i hi => by simpa using hk i (List.mem_range.1 hi))
    simpa [eachKeys] using this
  have hdup : hasDup (ctxW W l st).sameValueZero ((List.range xs.length).map key) = false := by
    rw [← Bool.not_eq_true, Pkg09ControlFlow05.dup_range]; exact hd
  have h1 := hxs
  simp only [eachListOf, bind, Except.bind] at h1
  split at h1
  · cases h1
  · rename_i v hv
    have hemp : xs.isEmpty = false := by cases xs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    simp only [rNode, bind, Except.bind, hv, h1, h2, hkeys, hdup, pure, Except.pure, hemp,
      Bool.false_eq_true, ite_false]

/-- **await.value-pattern** when an update brings the then clause: the block showed another branch (the
    pending fragment or the catch clause), and the new value is not a thenable or a fulfilled promise
    with the then value `w`. The then clause is instantiated in the scope with the identifiers of the
    pattern (as in `await_then`), or the block throws the exception of the binding. -/
theorem await_then_switch (g : Nat) (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (e p : Js) (q : Pat) (pend tb cb : List RNode) (cp : Option Js)
    (hc : Bool) (br : Nat) (hbr : br ≠ 1) (is : List (Inst Val)) (v w : Val) (hq : parsePat p.text = some q)
    (hv : (ctxW W l st).eval sc e = .ok v) (hs : (ctxW W l st).awaitState v = .ok (.value w)) :
    uNode P (ctxW W l st) g callM callU path sc (.await e pend (some p) tb cp cb hc) (.await br is) =
      (match serverBind (W.answers (valsOf sc) l w) q with
      | .ok E => do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) tb
        let c ← mList P (ctxW W l st) g callM path 0 s tb
        pure (.await 1 c)
      | .error x => .error (.js x)) := by
  cases hE : serverBind (W.answers (valsOf sc) l w) q <;>
    simp only [uNode, hv, hs, bind, Except.bind, ctx_bind W l st sc p q w hq, hE, liftR, hbr, ite_false]

/-- **await.value-pattern** when an update brings the catch clause: as `await_then_switch`, with the
    error pattern and the rejection reason `w`. -/
theorem await_catch_switch (g : Nat) (callM : List Nat → Scope Val → List RNode → R Val (List (Inst Val)))
    (callU : List Nat → Scope Val → List RNode → List (Inst Val) → R Val (List (Inst Val)))
    (path : List Nat) (sc : Scope Val) (e p : Js) (q : Pat) (pend tb cb : List RNode) (tp : Option Js)
    (br : Nat) (hbr : br ≠ 2) (is : List (Inst Val)) (v w : Val) (hq : parsePat p.text = some q)
    (hv : (ctxW W l st).eval sc e = .ok v) (hs : (ctxW W l st).awaitState v = .ok (.rejected w)) :
    uNode P (ctxW W l st) g callM callU path sc (.await e pend tp tb (some p) cb true) (.await br is) =
      (match serverBind (W.answers (valsOf sc) l w) q with
      | .ok E => do
        let s ← fragScope (ctxW W l st) (valBinds E ++ sc) cb
        let c ← mList P (ctxW W l st) g callM path 0 s cb
        pure (.await 2 c)
      | .error x => .error (.js x)) := by
  cases hE : serverBind (W.answers (valsOf sc) l w) q <;>
    simp only [uNode, hv, hs, bind, Except.bind, ctx_bind W l st sc p q w hq, hE, liftR, hbr, ite_false,
      ite_true]
end blocks

/-! ## What a run of an item shows -/

/-- The values of expressions of the body, one after the other until one throws, when the identifiers
    of the pattern have the values `E` (each.render, sec-algorithm-runtime-semantics). -/
def evalsIn (A : Answers) (all : List String) (E : Env) : List TE → Except Val (List Val)
  | [] => .ok []
  | e :: es => (out A (evalE (lookE all E) e)).bind fun v => (evalsIn A all E es).map (v :: ·)

section run
variable (A : Answers) (all : List String) (code : Code)

/-- A run of computations keeps the cells consistent (each.context-pattern.default-once). -/
theorem runAll_inv : ∀ (ms : List (Prog Val)) (c : Cache), Inv all code c →
    Inv all code (runAll A all code ms c).2.1
  | [], _, h => h
  | m :: ms, c, h => by
    have h2 := (bodyC_agrees A all code m c h).2.2
    simp only [runAll]
    split
    · exact h2
    · exact runAll_inv ms _ h2

/-- Computations that have values without cells have values (each.context-pattern). -/
theorem runAll_ok : ∀ (ms : List (Prog Val)) (c : Cache), Inv all code c →
    (∀ m ∈ ms, ∃ v, (interpD A (den A all code) m).1 = .ok v) →
    ∃ vs, (runAll A all code ms c).1 = .ok vs ∧ vs.length = ms.length
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | m :: ms, c, h, hm => by
    obtain ⟨h1, _, h2⟩ := bodyC_agrees A all code m c h
    obtain ⟨v, hv⟩ := hm m (by simp)
    obtain ⟨vs, g1, g2⟩ := runAll_ok ms _ h2 (fun m h => hm m (by simp [h]))
    refine ⟨v :: vs, ?_, by simp [g2]⟩
    simp only [runAll, h1, hv, g1, Except.map]

/-- Computations that run after others that have values (each.context-pattern). -/
theorem runAll_append (ms2 : List (Prog Val)) : ∀ (ms1 : List (Prog Val)) (c : Cache) (vs : List Val),
    (runAll A all code ms1 c).1 = .ok vs → (runAll A all code (ms1 ++ ms2) c).1 =
      (runAll A all code ms2 (runAll A all code ms1 c).2.1).1.map (vs ++ ·)
  | [], c, vs, h => by
    simp only [runAll, Except.ok.injEq] at h
    subst h
    simp only [List.nil_append, runAll]
    cases (runAll A all code ms2 c).1 <;> rfl
  | m :: ms1, c, vs, h => by
    simp only [runAll] at h
    simp only [List.cons_append, runAll]
    split at h
    · cases h
    · rename_i v hv
      cases h1 : (runAll A all code ms1 (bodyC A all code m c).cache).1 with
      | error e => rw [h1] at h; cases h
      | ok ws =>
        rw [h1] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        simp only [runAll_append ms2 ms1 _ ws h1]
        cases (runAll A all code ms2 (runAll A all code ms1 (bodyC A all code m c).cache).2.1).1 <;> rfl
end run

/-- The expressions of the body have the values that they have with the identifiers of
    BindingInitialization (each.context-pattern). -/
theorem runAll_exprs (A : Answers) (b : Block) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A b.pat = .ok E) : ∀ (es : List TE) (c : Cache),
    Inv b.pat.names (codeOf b.pat).1 c →
    (runAll A b.pat.names (codeOf b.pat).1 (es.map (b.expr (codeOf b.pat).2)) c).1 =
      evalsIn A b.pat.names E es
  | [], _, _ => rfl
  | e :: es, c, hc => by
    have h1 := client_reads A b.pat v E hv h c hc e
    have h2 := (bodyC_agrees A b.pat.names (codeOf b.pat).1 (b.expr (codeOf b.pat).2 e) c hc).2.2
    have ih := runAll_exprs A b v E hv h es _ h2
    simp only [List.map_cons, runAll, evalsIn, Block.expr] at ih ⊢
    rw [h1]
    cases out A (evalE (lookE b.pat.names E) e) with
    | error e => rfl
    | ok w => simp only [ebind_ok, ih]

/-- When the pattern can be bound, every identifier has a value (each.context-pattern). -/
theorem den_names (A : Answers) (p : Pat) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A p = .ok E) : ∀ e ∈ (codeOf p).2, ∃ w, (den A p.names (codeOf p).1 e.2).1 = .ok w := by
  intro e he
  obtain ⟨vs, h1, _, h3⟩ := codeOf_values A p v E hv h
  refine ⟨vs[e.2]'(h3 e he), ?_⟩
  rw [den_exec A p.names (codeOf p).1 h1 e.2]
  simp [withSlots, h3 e he]

theorem interpD_slot (A : Answers) (sl : Nat → Den) (j : Nat) :
    (interpD A sl (askQ (.slot j))).1 = (sl j).1 := by
  simp only [askQ, interpD]
  cases (sl j).1 <;> rfl

/-- **each.context-pattern** for a run of an item on the client, in development mode when the item is
    created (`touch`) and otherwise, with any consistent cells: the values that the body and its
    `bind:` directives show, or the exception, are those of their expressions when the identifiers
    of the pattern have the values `E` of BindingInitialization with the element. In particular a
    reference to a later identifier in a default value that is not evaluated has no effect, also
    not in development mode (each.context-pattern.tdz). -/
theorem runItem_shows (b : Block) (W : World) (l : Late) (touch : Bool) (it : Item) (E : Env)
    (hc : Inv b.pat.names (codeOf b.pat).1 it.cache)
    (hE : serverBind (b.answers W l it) b.pat = .ok E) :
    (b.runItem W l touch it).1 = evalsIn (b.answers W l it) b.pat.names E (b.body ++ b.binds) := by
  cases touch with
  | false =>
    simp only [Block.runItem, Block.work, Bool.false_eq_true, ite_false, List.nil_append,
      runAll_exprs _ b it.elem E rfl hE _ _ hc]
    cases evalsIn (b.answers W l it) b.pat.names E (b.body ++ b.binds) <;> simp [Except.map]
  | true =>
    obtain ⟨vs, h1, h2⟩ := runAll_ok (b.answers W l it) b.pat.names (codeOf b.pat).1
      ((codeOf b.pat).2.map (fun e => askQ (.slot e.2))) it.cache hc (by
        intro m hm
        simp only [List.mem_map] at hm
        obtain ⟨e, he, rfl⟩ := hm
        rw [interpD_slot]
        exact den_names _ b.pat it.elem E rfl hE e he)
    have h3 := runAll_inv (b.answers W l it) b.pat.names (codeOf b.pat).1
      ((codeOf b.pat).2.map (fun e => askQ (.slot e.2))) it.cache hc
    simp only [Block.runItem, Block.work, ite_true]
    rw [runAll_append _ _ _ _ _ _ vs h1, runAll_exprs _ b it.elem E rfl hE _ _ h3]
    simp only [List.length_map] at h2
    cases evalsIn (b.answers W l it) b.pat.names E (b.body ++ b.binds) <;>
      simp [Except.map, ← h2]

/-! ## The runs of a block -/

/-- The default values that the item at position `p` evaluated in a run of a block
    (each.context-pattern.default-once). -/
def logAt (p : Nat) (log : List (Nat × Nat)) : List Nat := (log.filter (fun e => e.1 == p)).map (·.2)

theorem logAt_append (p : Nat) (a b : List (Nat × Nat)) : logAt p (a ++ b) = logAt p a ++ logAt p b := by
  simp [logAt]

theorem logAt_self (p : Nat) (a : List Nat) : logAt p (a.map (fun n => (p, n))) = a := by
  induction a with
  | nil => rfl
  | cons n a ih => simpa [logAt] using ih

theorem logAt_other {p q : Nat} (h : q ≠ p) (a : List Nat) : logAt p (a.map (fun n => (q, n))) = [] := by
  simp [logAt, h]

section items
variable (b : Block) (W : World) (l : Late)

theorem runItems_log_ge (dev : Bool) : ∀ (its : List (Item × Bool)) (i p : Nat),
    (∀ q ∈ its, i ≤ q.1.index) → p < i → logAt p (b.runItems W l dev its).2 = []
  | [], _, _, _, _ => rfl
  | (it, nw) :: rest, i, p, h, hp => by
    have h0 : it.index ≠ p := by have := h (it, nw) (by simp); simp only at this; omega
    have ih := runItems_log_ge dev rest i p (fun q hq => h q (by simp [hq])) hp
    simp only [Block.runItems]
    split
    · exact logAt_other h0 _
    · simp only [logAt_append, logAt_other h0, ih, List.append_nil]

/-- What a run of a block does with the item at a position (sec-createeachblock step 3.d): an earlier
    item throws, and then it does not run; or it runs (`runItem`). When the block does not throw, it
    ran, and its new state and its values are those of `runItem`. -/
theorem runItems_at (dev : Bool) : ∀ (its : List (Item × Bool)) (i : Nat),
    (∀ n it nw, its[n]? = some (it, nw) → it.index = i + n) → ∀ n it nw, its[n]? = some (it, nw) →
    (logAt (i + n) (b.runItems W l dev its).2 = (b.runItem W l (dev && nw) it).2.2 ∨
      logAt (i + n) (b.runItems W l dev its).2 = [] ∧ ∃ e, (b.runItems W l dev its).1 = .error e) ∧
    ∀ r, (b.runItems W l dev its).1 = .ok r →
      ∃ vs, (b.runItem W l (dev && nw) it).1 = .ok vs ∧ r[n]? = some ((b.runItem W l (dev && nw) it).2.1, vs)
  | [], _, _, n, it, nw, h => by simp at h
  | (it0, nw0) :: rest, i, hi, n, it, nw, h => by
    have h0 : it0.index = i := by simpa using hi 0 it0 nw0 rfl
    have hi' : ∀ n it nw, rest[n]? = some (it, nw) → it.index = i + 1 + n := fun n it nw hn => by
      have := hi (n + 1) it nw (by simpa using hn); omega
    have hge : ∀ q ∈ rest, i + 1 ≤ q.1.index := by
      intro q hq
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
      have := hi' n q.1 q.2 hn; omega
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Nat.add_zero, Block.runItems, h0]
      cases hr : (b.runItem W l (dev && nw0) it0).1 with
      | error e => exact ⟨.inl (logAt_self _ _), fun r h => by cases h⟩
      | ok vs =>
        refine ⟨.inl ?_, fun r h => ⟨vs, rfl, ?_⟩⟩
        · simp only [logAt_append, logAt_self, runItems_log_ge b W l dev rest (i + 1) i hge (by omega),
            List.append_nil]
        · simp only at h
          cases hr' : (b.runItems W l dev rest).1 with
          | error e => rw [hr'] at h; cases h
          | ok r' =>
            rw [hr'] at h
            simp only [Except.map, Except.ok.injEq] at h
            subst h; rfl
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨g1, g2⟩ := runItems_at dev rest (i + 1) hi' n it nw h
      have e1 : i + (n + 1) = i + 1 + n := by omega
      have hne : i ≠ i + 1 + n := by omega
      simp only [Block.runItems, h0, e1]
      cases hr : (b.runItem W l (dev && nw0) it0).1 with
      | error e => exact ⟨.inr ⟨logAt_other hne _, e, rfl⟩, fun r h => by cases h⟩
      | ok vs =>
        simp only [logAt_append, logAt_other hne, List.nil_append]
        cases hr' : (b.runItems W l dev rest).1 with
        | error e =>
          refine ⟨?_, fun r h => by cases h⟩
          rcases g1 with g1 | ⟨g1, _⟩
          · exact .inl g1
          · exact .inr ⟨g1, e, rfl⟩
        | ok r' =>
          rw [hr'] at g1
          refine ⟨.inl ?_, fun r h => ?_⟩
          · rcases g1 with g1 | ⟨_, e, he⟩
            · exact g1
            · cases he
          · simp only [Except.map, Except.ok.injEq] at h
            subst h
            simpa using g2 r' hr'

/-- The item for the element at each position (sec-createeachblock steps 3.d.v and 3.d.vi): the old item
    with its key, which keeps its cells, or a new item. -/
theorem items_at (old : List Item) : ∀ (xs : List Val) (i : Nat) (its : List (Item × Bool)),
    b.items W l old xs i = .ok its → ∀ n it nw, its[n]? = some (it, nw) →
    ∃ x k, xs[n]? = some x ∧ b.keyOf W l x (i + n) = .ok k ∧
      ((∃ o, old.find? (fun o => strictEq o.key k) = some o ∧ it = { o with elem := x, index := i + n } ∧
          nw = false) ∨
        (old.find? (fun o => strictEq o.key k) = none ∧ it = ⟨k, x, i + n, []⟩ ∧ nw = true))
  | [], i, its, h, n, it, nw, hn => by
    simp only [Block.items, Except.ok.injEq] at h; subst h; simp at hn
  | x :: xs, i, its, h, n, it, nw, hn => by
    simp only [Block.items, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i k hk
      split at h
      · cases h
      · rename_i rest hr
        have tail : ∀ h0 : Item × Bool, its = h0 :: rest → ∀ m, n = m + 1 →
            ∃ x' k', (x :: xs)[n]? = some x' ∧ b.keyOf W l x' (i + n) = .ok k' ∧
              ((∃ o, old.find? (fun o => strictEq o.key k') = some o ∧
                  it = { o with elem := x', index := i + n } ∧ nw = false) ∨
                (old.find? (fun o => strictEq o.key k') = none ∧ it = ⟨k', x', i + n, []⟩ ∧ nw = true)) := by
          rintro h0 rfl m rfl
          have := items_at old xs (i + 1) rest hr m it nw (by simpa using hn)
          simpa [show i + 1 + m = i + (m + 1) from by omega] using this
        split at h
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases n with
          | zero =>
            subst h
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn
            exact ⟨x, k, rfl, hk, .inl ⟨o, ho, hn.1.symm, hn.2.symm⟩⟩
          | succ m => exact tail _ h.symm m rfl
        · rename_i ho
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases n with
          | zero =>
            subst h
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn
            exact ⟨x, k, rfl, hk, .inr ⟨ho, hn.1.symm, hn.2.symm⟩⟩
          | succ m => exact tail _ h.symm m rfl

/-- **each.context-pattern** and each.bind-member for a run of the whole block on the client, from any
    items of earlier runs, in development and in production mode: item number `n` shows the values of
    the expressions of the body and of the `bind:` directives, when the index is `n` and the
    identifiers of the pattern have the values `E` that BindingInitialization with element number `n`
    gives them (`server_bind_eq`, `parts`). -/
theorem flush_shows (dev : Bool) (old : List Item) (r : List (Item × List Val)) (xs : List Val)
    (ho : ∀ it ∈ old, Inv b.pat.names (codeOf b.pat).1 it.cache) (hxs : b.list W = .ok xs)
    (h : (b.flush W l dev old).1 = .ok r) : r.length = xs.length ∧
    ∀ (n : Nat) (x : Val) (E : Env), xs[n]? = some x →
      serverBind (W.answers (b.indexVars n) l x) b.pat = .ok E →
      ∃ it vs, r[n]? = some (it, vs) ∧
        evalsIn (W.answers (b.indexVars n) l x) b.pat.names E (b.body ++ b.binds) = .ok vs := by
  refine ⟨(flush_items b W l dev old r xs ho hxs h).1, fun n x E hx hE => ?_⟩
  simp only [Block.flush, hxs, ebind_ok] at h
  split at h
  · cases h
  · rename_i its hi
    obtain ⟨h1, h2⟩ := items_elem b W l old xs 0 its hi
    have hn : n < its.length := by rw [h1]; exact (List.getElem?_eq_some_iff.1 hx).1
    rcases hq : its[n] with ⟨it, nw⟩
    have hq' : its[n]? = some (it, nw) := by rw [List.getElem?_eq_getElem hn, hq]
    obtain ⟨g1, g2⟩ := h2 n it nw hq'
    rw [hx] at g1
    simp only [Option.some.injEq] at g1
    obtain ⟨vs, g3, g4⟩ := (runItems_at b W l dev its 0 (fun n it nw h => (h2 n it nw h).2) n it nw hq').2 r h
    have hans : b.answers W l it = W.answers (b.indexVars n) l x := by
      simp only [Block.answers, g2, ← g1, Nat.zero_add]
    rw [runItem_shows b W l _ it E (items_inv b W l old ho xs 0 its hi _ (List.mem_of_getElem? hq'))
      (by rw [hans]; exact hE), hans] at g3
    exact ⟨_, vs, g4, g3⟩

theorem items_total (old : List Item) : ∀ (xs : List Val) (i : Nat),
    (∀ n x, xs[n]? = some x → ∃ k, b.keyOf W l x (i + n) = .ok k) → ∃ its, b.items W l old xs i = .ok its
  | [], _, _ => ⟨[], rfl⟩
  | x :: xs, i, h => by
    obtain ⟨k, hk⟩ := h 0 x rfl
    obtain ⟨its, hi⟩ := items_total old xs (i + 1) (fun n y hy => by
      obtain ⟨k, hk⟩ := h (n + 1) y (by simpa using hy)
      exact ⟨k, by rw [← hk]; congr 1; omega⟩)
    simp only [Nat.add_zero] at hk
    simp only [Block.items, hk, hi, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩

theorem runItems_total (dev : Bool) : ∀ its : List (Item × Bool),
    (∀ q ∈ its, ∃ vs, (b.runItem W l (dev && q.2) q.1).1 = .ok vs) → ∃ r, (b.runItems W l dev its).1 = .ok r
  | [], _ => ⟨[], rfl⟩
  | (it, nw) :: rest, h => by
    obtain ⟨vs, hv⟩ := h (it, nw) (by simp)
    obtain ⟨r, hr⟩ := runItems_total dev rest (fun q hq => h q (by simp [hq]))
    simp only at hv
    exact ⟨_, by simp only [Block.runItems, hv, hr]; rfl⟩

/-- A run of a block does not throw, in development mode either, when the keys can be evaluated, the
    pattern can be bound to every element, and the expressions of the body can be evaluated with its
    identifiers: a default value that is not evaluated has no effect (each.context-pattern.tdz). -/
theorem flush_total (dev : Bool) (old : List Item) (xs : List Val)
    (ho : ∀ it ∈ old, Inv b.pat.names (codeOf b.pat).1 it.cache) (hxs : b.list W = .ok xs)
    (h : ∀ n x, xs[n]? = some x → (∃ k, b.keyOf W l x n = .ok k) ∧
      ∃ E vs, serverBind (W.answers (b.indexVars n) l x) b.pat = .ok E ∧
        evalsIn (W.answers (b.indexVars n) l x) b.pat.names E (b.body ++ b.binds) = .ok vs) :
    ∃ r, (b.flush W l dev old).1 = .ok r := by
  obtain ⟨its, hi⟩ := items_total b W l old xs 0 (fun n x hx => by simpa using (h n x hx).1)
  obtain ⟨_, h2⟩ := items_elem b W l old xs 0 its hi
  simp only [Block.flush, hxs, ebind_ok, hi]
  refine runItems_total b W l dev its (fun q hq => ?_)
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
  obtain ⟨g1, g2⟩ := h2 n q.1 q.2 hn
  obtain ⟨_, E, vs, hE, hvs⟩ := h n q.1.elem g1
  have hans : b.answers W l q.1 = W.answers (b.indexVars n) l q.1.elem := by
    simp only [Block.answers, g2, Nat.zero_add]
  exact ⟨vs, by rw [runItem_shows b W l _ q.1 E (items_inv b W l old ho xs 0 its hi q hq)
    (by rw [hans]; exact hE), hans, hvs]⟩
end items

/-! ## Default values over the runs of a block -/

/-- The default values that the runs of a block in the states `Ws`, one after the other from the items
    `old`, evaluate, until one throws (sec-createeachblock). -/
def Block.flushes (b : Block) (l : Late) (dev : Bool) : List World → List Item → List (List (Nat × Nat))
  | [], _ => []
  | W :: Ws, old =>
    let r := b.flush W l dev old
    r.2 :: match r.1 with
      | .ok its => b.flushes l dev Ws (its.map (·.1))
      | .error _ => []

/-- The default values that one item evaluated in several runs; `ps` are its positions in them
    (each.context-pattern.default-once). -/
def logsAt : List Nat → List (List (Nat × Nat)) → List Nat
  | p :: ps, log :: logs => logAt p log ++ logsAt ps logs
  | _, _ => []

/-- In the state `W`, the element at position `p` of the list is `x`, its key is `k`, and no other element
    has this key (sec-eachitemkey, each.key.duplicate). -/
def Block.At (b : Block) (l : Late) (k : Val) (W : World) (p : Nat) (x : Val) : Prop :=
  ∃ xs, b.list W = .ok xs ∧ xs[p]? = some x ∧ b.keyOf W l x p = .ok k ∧
    ∀ q y k', q ≠ p → xs[q]? = some y → b.keyOf W l y q = .ok k' → k' ≠ k

theorem strictEq_eq {a b : Val} (h : strictEq a b = true) : a = b := by
  cases a <;> first | exact Val.beq_eq _ _ h | cases h

theorem find_at {α : Type} (f : α → Bool) : ∀ (xs : List α) (p : Nat) (a : α), xs[p]? = some a → f a = true →
    (∀ q y, q ≠ p → xs[q]? = some y → f y = false) → xs.find? f = some a
  | [], p, a, h, _, _ => by simp at h
  | x :: xs, 0, a, h, ha, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [ha]
  | x :: xs, p + 1, a, h, ha, hn => by
    have h0 := hn 0 x (by omega) rfl
    rw [List.find?_cons, h0]
    exact find_at f xs p a (by simpa using h) ha (fun q y hq hy => hn (q + 1) y (by omega) (by simpa using hy))

/-- One run of a block, for the element with the key `k`: it runs in the item that has this key, with
    the cells of this item, or in a new item; and the block then has one item with this key. -/
theorem flush_track (b : Block) (l : Late) (dev : Bool) (k : Val) (hk : strictEq k k = true) (W : World)
    (p : Nat) (x : Val) (hat : b.At l k W p x) (old : List Item) (c : Cache) (nw : Bool)
    (hold : (nw = false ∧ ∃ o, old.find? (fun o => strictEq o.key k) = some o ∧ o.cache = c) ∨
      (nw = true ∧ old.find? (fun o => strictEq o.key k) = none ∧ c = [])) :
    (logAt p (b.flush W l dev old).2 = (b.runItem W l (dev && nw) ⟨k, x, p, c⟩).2.2 ∨
      logAt p (b.flush W l dev old).2 = [] ∧ ∃ e, (b.flush W l dev old).1 = .error e) ∧
    ∀ r, (b.flush W l dev old).1 = .ok r → ∃ vs, (b.runItem W l (dev && nw) ⟨k, x, p, c⟩).1 = .ok vs ∧
      ∃ o, (r.map (·.1)).find? (fun o => strictEq o.key k) = some o ∧
        o.cache = (b.runItem W l (dev && nw) ⟨k, x, p, c⟩).2.1.cache := by
  obtain ⟨xs, hxs, hx, hkey, huniq⟩ := hat
  simp only [Block.flush, hxs, ebind_ok]
  cases hi : b.items W l old xs 0 with
  | error e => exact ⟨.inr ⟨rfl, e, rfl⟩, fun r h => by cases h⟩
  | ok its =>
    simp only
    obtain ⟨h1, h2⟩ := items_elem b W l old xs 0 its hi
    have hidx : ∀ n it nw, its[n]? = some (it, nw) → it.index = 0 + n := fun n it nw h => (h2 n it nw h).2
    have hp : p < its.length := by rw [h1]; exact (List.getElem?_eq_some_iff.1 hx).1
    -- the key of every item is that of its element
    have hkeys : ∀ n it nw, its[n]? = some (it, nw) → ∃ y, xs[n]? = some y ∧ b.keyOf W l y n = .ok it.key := by
      intro n it nw hn
      obtain ⟨y, k', g1, g2, g3⟩ := items_at b W l old xs 0 its hi n it nw hn
      rw [Nat.zero_add] at g2
      refine ⟨y, g1, ?_⟩
      rcases g3 with ⟨o, ho, rfl, _⟩ | ⟨_, rfl, _⟩
      · have : o.key = k' := strictEq_eq (by simpa using List.find?_some ho)
        simpa [this] using g2
      · exact g2
    have hit : its[p]? = some (⟨k, x, p, c⟩, nw) := by
      rcases hq : its[p] with ⟨it, nw'⟩
      have hq' : its[p]? = some (it, nw') := by rw [List.getElem?_eq_getElem hp, hq]
      obtain ⟨y, k', g1, g2, g3⟩ := items_at b W l old xs 0 its hi p it nw' hq'
      rw [hx] at g1
      simp only [Option.some.injEq] at g1
      subst g1
      rw [Nat.zero_add, hkey] at g2
      simp only [Except.ok.injEq] at g2
      subst g2
      rw [hq']
      rcases hold with ⟨rfl, o, ho, rfl⟩ | ⟨rfl, ho, rfl⟩
      · rcases g3 with ⟨o', ho', rfl, rfl⟩ | ⟨ho', _⟩
        · rw [ho] at ho'
          simp only [Option.some.injEq] at ho'
          subst ho'
          have : o.key = k := strictEq_eq (by simpa using List.find?_some ho)
          simp [this]
        · rw [ho] at ho'; cases ho'
      · rcases g3 with ⟨o', ho', _⟩ | ⟨_, rfl, rfl⟩
        · rw [ho] at ho'; cases ho'
        · simp
    obtain ⟨g1, g2⟩ := runItems_at b W l dev its 0 hidx p _ nw hit
    rw [Nat.zero_add] at g1
    refine ⟨g1, fun r hr => ?_⟩
    obtain ⟨vs, g3, g4⟩ := g2 r hr
    refine ⟨vs, g3, _, find_at _ _ p _ (by simp [g4]) hk ?_, rfl⟩
    intro q o hq ho
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ho
    obtain ⟨⟨o, ws⟩, ho, rfl⟩ := ho
    have hlen : r.length = its.length := by
      have : ∀ (its : List (Item × Bool)) r, (b.runItems W l dev its).1 = .ok r → r.length = its.length := by
        intro its
        induction its with
        | nil => intro r h; simp only [Block.runItems, Except.ok.injEq] at h; subst h; rfl
        | cons a its ih =>
          intro r h
          obtain ⟨it, nw⟩ := a
          simp only [Block.runItems] at h
          split at h
          · cases h
          · cases hr : (b.runItems W l dev its).1 with
            | error e => rw [hr] at h; cases h
            | ok r' =>
              rw [hr] at h
              simp only [Except.map, Except.ok.injEq] at h
              subst h; simp [ih r' hr]
      exact this its r hr
    have hq2 : q < its.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 ho).1
    rcases hqq : its[q] with ⟨it, nw'⟩
    have hq' : its[q]? = some (it, nw') := by rw [List.getElem?_eq_getElem hq2, hqq]
    obtain ⟨ws', _, g6⟩ := (runItems_at b W l dev its 0 hidx q it nw' hq').2 r hr
    rw [ho] at g6
    simp only [Option.some.injEq, Prod.mk.injEq] at g6
    obtain ⟨y, hy, hky⟩ := hkeys q it nw' hq'
    have hne := huniq q y it.key hq hy hky
    have : o.key = it.key := by rw [g6.1]; rfl
    simp only [this]
    cases hs : strictEq it.key k with
    | false => rfl
    | true => exact absurd (strictEq_eq hs) hne

/-- The default values that an item evaluates in several runs of a block are among those of the runs of
    this item (`Block.history`), whose cells it keeps from run to run. -/
theorem flushes_history (b : Block) (l : Late) (dev : Bool) (k : Val) (hk : strictEq k k = true) (n : Nat) :
    ∀ (runs : List (World × Nat × Val)), (∀ r ∈ runs, b.At l k r.1 r.2.1 r.2.2) →
    ∀ (old : List Item) (o : Item), old.find? (fun o => strictEq o.key k) = some o →
    (logsAt (runs.map (·.2.1)) (b.flushes l dev (runs.map (·.1)) old)).count n ≤
      (b.history l (runs.map (fun r => (r.1, false, r.2.2, r.2.1))) k o.cache).count n
  | [], _, _, _, _ => Nat.le_refl _
  | (W, p, x) :: runs, h, old, o, ho => by
    obtain ⟨g1, g2⟩ := flush_track b l dev k hk W p x (h _ List.mem_cons_self) old o.cache false
      (.inl ⟨rfl, o, ho, rfl⟩)
    simp only [Bool.and_false] at g1 g2
    simp only [List.map_cons, Block.flushes, logsAt, Block.history, List.count_append]
    cases hr : (b.flush W l dev old).1 with
    | error e =>
      have h0 : ∀ ps, logsAt ps [] = [] := fun ps => by cases ps <;> rfl
      simp only [h0, List.count_nil, Nat.add_zero]
      rcases g1 with g1 | ⟨g1, _⟩ <;> rw [g1]
      · omega
      · simp
    | ok r =>
      obtain ⟨vs, hv, o', ho', hc⟩ := g2 r hr
      have ih := flushes_history b l dev k hk n runs (fun r hr => h r (by simp [hr])) _ o' ho'
      rw [hc] at ih
      simp only [hv]
      rcases g1 with g1 | ⟨_, e, he⟩
      · rw [g1]; omega
      · rw [hr] at he; cases he

/-- **each.context-pattern.default-once** for a whole each block on the client, in development and in
    production mode, keyed or not. Take any sequence of runs of the block from its creation or from any
    later moment, where the element with the key `k` gets a new item in the first run and is in the list
    in all of them; `p` is its position and `x` its value in each run, so the item may move, and items
    may be added and removed around it. If the answers that the default value of step `n` depends on
    (the element value `x`, and the properties and variables that were read to evaluate it) are the
    same in all these runs, then the item evaluates this default value at most once in all of them
    together, however often the body reads the identifiers. -/
theorem block_default_once (b : Block) (l : Late) (dev : Bool) (k : Val) (hk : strictEq k k = true) (n : Nat)
    (runs : List (World × Nat × Val)) (h : ∀ r ∈ runs, b.At l k r.1 r.2.1 r.2.2) (old : List Item)
    (hold : old.find? (fun o => strictEq o.key k) = none)
    (hS : ∀ r ∈ runs, ∀ r' ∈ runs, ∀ v,
      (den (r.1.answers (b.indexVars r.2.1) l r.2.2) b.pat.names (codeOf b.pat).1 n).1 = .ok v →
      Same (r'.1.answers (b.indexVars r'.2.1) l r'.2.2)
        (den (r.1.answers (b.indexVars r.2.1) l r.2.2) b.pat.names (codeOf b.pat).1 n).2) :
    (logsAt (runs.map (·.2.1)) (b.flushes l dev (runs.map (·.1)) old)).count n ≤ 1 := by
  cases runs with
  | nil => simp [logsAt]
  | cons r0 runs =>
    obtain ⟨W, p, x⟩ := r0
    obtain ⟨g1, g2⟩ := flush_track b l dev k hk W p x (h _ List.mem_cons_self) old [] true
      (.inr ⟨rfl, hold, rfl⟩)
    simp only [Bool.and_true] at g1 g2
    have key := default_once b l
      ((W, dev, x, p) :: runs.map (fun r => (r.1, false, r.2.2, r.2.1))) k n (by
        have hm : ∀ r ∈ (W, dev, x, p) :: runs.map (fun r => (r.1, false, r.2.2, r.2.1)),
            (r.1, r.2.2.2, r.2.2.1) ∈ (W, p, x) :: runs := by
          intro r hr
          simp only [List.mem_cons, List.mem_map] at hr
          rcases hr with rfl | ⟨r, hr, rfl⟩
          · simp
          · simp [hr]
        exact fun r hr r' hr' v hv => hS _ (hm r hr) _ (hm r' hr') v hv)
    refine Nat.le_trans ?_ key
    simp only [List.map_cons, Block.flushes, logsAt, Block.history, List.count_append]
    cases hr : (b.flush W l dev old).1 with
    | error e =>
      have h0 : ∀ ps, logsAt ps [] = [] := fun ps => by cases ps <;> rfl
      simp only [h0, List.count_nil, Nat.add_zero]
      rcases g1 with g1 | ⟨g1, _⟩ <;> rw [g1]
      · omega
      · simp
    | ok r =>
      obtain ⟨vs, hv, o', ho', hc⟩ := g2 r hr
      have ih := flushes_history b l dev k hk n runs (fun r hr => h r (by simp [hr])) _ o' ho'
      rw [hc] at ih
      simp only [hv]
      rcases g1 with g1 | ⟨_, e, he⟩
      · rw [g1]; omega
      · rw [hr] at he; cases he

/-! ## Identifiers that are not initialized, in development mode -/

/-- Computations throw the exception of the first one that throws (sec-algorithm-completions). -/
theorem runAll_error (A : Answers) (all : List String) (code : Code) (m : Prog Val) (ms2 : List (Prog Val))
    (e : Val) (hm : (interpD A (den A all code) m).1 = .error e) : ∀ (ms1 : List (Prog Val)) (c : Cache),
    Inv all code c → (∀ m ∈ ms1, ∃ v, (interpD A (den A all code) m).1 = .ok v) →
    (runAll A all code (ms1 ++ m :: ms2) c).1 = .error e
  | [], c, hc, _ => by
    simp only [List.nil_append, runAll, (bodyC_agrees A all code m c hc).1, hm]
  | m1 :: ms1, c, hc, h => by
    obtain ⟨h1, _, h2⟩ := bodyC_agrees A all code m1 c hc
    obtain ⟨v, hv⟩ := h m1 (by simp)
    simp only [List.cons_append, runAll, h1, hv,
      runAll_error A all code m ms2 e hm ms1 _ h2 (fun m hm => h m (by simp [hm])), Except.map]

/-- In development mode an item that is created throws the exception of the first identifier of the
    pattern that has no value, whatever its body reads (each.context-pattern.tdz). -/
theorem dev_first (b : Block) (W : World) (l : Late) (it : Item)
    (hc : Inv b.pat.names (codeOf b.pat).1 it.cache) (pre post : Names) (x : String) (j : Nat) (e : Val)
    (hn : (codeOf b.pat).2 = pre ++ (x, j) :: post)
    (hpre : ∀ q ∈ pre, ∃ v, (den (b.answers W l it) b.pat.names (codeOf b.pat).1 q.2).1 = .ok v)
    (h : (den (b.answers W l it) b.pat.names (codeOf b.pat).1 j).1 = .error e) :
    (b.runItem W l true it).1 = .error e := by
  have := runAll_error (b.answers W l it) b.pat.names (codeOf b.pat).1 (askQ (.slot j))
    (post.map (fun e => askQ (.slot e.2)) ++ (b.body ++ b.binds).map (b.expr (codeOf b.pat).2)) e
    (by rw [interpD_slot]; exact h) (pre.map (fun e => askQ (.slot e.2))) it.cache hc (by
      intro m hm
      simp only [List.mem_map] at hm
      obtain ⟨q, hq, rfl⟩ := hm
      rw [interpD_slot]; exact hpre q hq)
  have hw : b.work (codeOf b.pat).2 true = pre.map (fun e => askQ (.slot e.2)) ++ askQ (.slot j) ::
      (post.map (fun e => askQ (.slot e.2)) ++ (b.body ++ b.binds).map (b.expr (codeOf b.pat).2)) := by
    simp [Block.work, hn]
  simp only [Block.runItem, hw, this, Except.map]

/-- **each.context-pattern.tdz** for an item that is created on the client in development mode, also when
    the body does not read the identifier: when `x = e` is a part of the pattern with a default value
    (its step is `i`), the identifiers before `x` have values, the part is undefined, and the evaluation
    of `e` reads an identifier that is declared later (or `x` itself), the item throws a
    ReferenceError. -/
theorem dev_tdz (b : Block) (W : World) (it : Item) (hc : Inv b.pat.names (codeOf b.pat).1 it.cache)
    (pre post : Names) (x : String) (i s : Nat) (e : TE) (env : Names) (L : String → Val)
    (hn : (codeOf b.pat).2 = pre ++ (x, i) :: post)
    (hpre : ∀ q ∈ pre, ∃ v, (den (b.answers W .strict it) b.pat.names (codeOf b.pat).1 q.2).1 = .ok v)
    (hi : (codeOf b.pat).1[i]? = some ⟨.dflt s e, env⟩)
    (hs : before (b.answers W .strict it) b.pat.names (codeOf b.pat).1 i (.slot s) = .ok .undef)
    (hx : ∃ y, .late y ∈ asks (leniently (before (b.answers W .strict it) b.pat.names (codeOf b.pat).1 i) L)
      (evalE (lookN b.pat.names env) e)) :
    (b.runItem W .strict true it).1 = .error referenceError := by
  refine dev_first b W .strict it hc pre post x i _ hn hpre ?_
  rw [← (slotC_agrees _ _ _ i it.cache hc).1]
  exact client_tdz (b.answers W .strict it) (fun _ => rfl) _ _ L i s e env hi hs hx it.cache hc

theorem runItems_error (b : Block) (W : World) (l : Late) (dev : Bool) (it : Item) (nw : Bool)
    (post : List (Item × Bool)) (e : Val) (h : (b.runItem W l (dev && nw) it).1 = .error e) :
    ∀ pre : List (Item × Bool), (∀ q ∈ pre, ∃ vs, (b.runItem W l (dev && q.2) q.1).1 = .ok vs) →
    (b.runItems W l dev (pre ++ (it, nw) :: post)).1 = .error e
  | [], _ => by simp only [List.nil_append, Block.runItems, h]
  | q :: pre, hp => by
    obtain ⟨vs, hv⟩ := hp q (by simp)
    have ih := runItems_error b W l dev it nw post e h pre (fun q hq => hp q (by simp [hq]))
    simp only [List.cons_append, Block.runItems, hv, ih, Except.map]

/-- **each.context-pattern.tdz** for the block: when an item that it creates throws in development mode
    (`dev_tdz`: a ReferenceError), and the items before it do not, the run of the block throws this
    exception. -/
theorem flush_dev_tdz (b : Block) (W : World) (l : Late) (old : List Item) (xs : List Val)
    (pre post : List (Item × Bool)) (it : Item) (e : Val) (hxs : b.list W = .ok xs)
    (hi : b.items W l old xs 0 = .ok (pre ++ (it, true) :: post))
    (hpre : ∀ q ∈ pre, ∃ vs, (b.runItem W l q.2 q.1).1 = .ok vs)
    (h : (b.runItem W l true it).1 = .error e) : (b.flush W l true old).1 = .error e := by
  simp only [Block.flush, hxs, ebind_ok, hi]
  exact runItems_error b W l true it true post e (by simpa using h) pre (by simpa using hpre)

end SvelteRender.Pkg09ControlFlow06
