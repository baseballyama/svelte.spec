/-
  Annex D.6 (SvelteRender): what an update does to unkeyed each blocks, await blocks and
  boundaries. An unkeyed each block updates in place the item at each position that the old list
  already had and creates the items at the new positions; it has as many items as the new list
  (`each_unkeyed_reuse`, `each_unkeyed_new`, `each_unkeyed_length`). An await block keeps its
  branch while the state of its value is the same and creates the other branch otherwise
  (`await_same_state_keeps`, `await_switch_new`). A boundary that has failed stays failed and
  shows its `failed` snippet with the last exception it handled (`boundary_failed_stays`,
  `boundary_failed_view`); a boundary whose content throws during an update shows the `failed`
  snippet with new nodes (`boundary_catch_new`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Fresh
import SvelteRender.UpdateProofs

namespace SvelteRender

open SvelteCore

set_option linter.unusedSectionVars false

variable {V : Type} (P : Prog) (C : RCtx V)

/-! ## Lemmas -/

theorem mapM_except_length {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bs hbs
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [mapM_except_length f l bs hbs]

theorem mapM_except_getElem {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ (j : Nat) (a : α), l[j]? = some a →
      ∃ b, f a = .ok b ∧ r[j]? = some b
  | [], _, _, j, a, hj => by simp at hj
  | x :: l, r, h, j, a, hj => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact ⟨b, hb, rfl⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj ⊢
          exact mapM_except_getElem f l bs hbs j a hj

theorem indexed_length {α : Type} : ∀ (l : List α) (i : Nat), (indexed l i).length = l.length
  | [], _ => rfl
  | _ :: l, i => by simp [indexed, indexed_length l (i + 1)]

/-- The list of an each block in scope `sc`: Evaluate the collection, then
    EachCollectionToList (sec-createeachblock steps 1-2, sec-eachcollectiontolist). -/
def eachListOf (sc : Scope V) (coll : Js) : R V (List V) := do
  let v ← C.eval sc coll
  C.list v

/-- At a position below the length of the items of a well-formed each block there is an item. -/
theorem itemAt_some {body : List RNode} :
    ∀ {items : List (Inst V)}, WFItems P body items → ∀ (j : Nat), j < items.length →
      ∃ k c, itemAt j items = some (k, c)
  | _, .nil, j, hj => by simp at hj
  | _, .cons (k := k) (c := c) _ hrest, j, hj => by
    cases j with
    | zero => exact ⟨k, c, rfl⟩
    | succ j =>
      obtain ⟨k', c', h⟩ := itemAt_some hrest j (by simpa using hj)
      exact ⟨k', c', by simpa [itemAt, List.getElem?_cons_succ] using h⟩

/-- At a position from the length of the items on there is no item. -/
theorem itemAt_none : ∀ (j : Nat) (items : List (Inst V)), items.length ≤ j → itemAt j items = none
  | j, items, h => by
    unfold itemAt
    rw [List.getElem?_eq_none h]

section update
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))

/-- The shape of the update of an each block whose list is not empty (sec-createeachblock step 3):
    the items after the update are the result of the per-item step on the indexed item scopes. -/
theorem each_update_items (p : List Nat) (sc : Scope V) {coll : Js} {ctx : Option Js}
    {idx : Option String} {key : Option Js} {body fb : List RNode} {items fbI : List (Inst V)}
    {fbOn : Bool} {x' : Inst V} {xs : List V}
    (h : uNode P C g callM callU p sc (.each coll ctx idx key body fb) (.each items fbOn fbI) = .ok x')
    (hxs : eachListOf C sc coll = .ok xs) (hne : xs ≠ []) :
    ∃ scs keys items', (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i) = .ok scs ∧
      eachKeys C key scs = .ok keys ∧ x' = .each items' false [] ∧
      mapR (fun (s0, j) => do
          let s ← fragScope C s0 body
          let k := (keys[j]?).getD (C.index j)
          match reuse C key.isSome items k j with
          | some (k0, c) => do
            let c' ← uList P C g callM callU (j :: 1 :: p) 0 s body c
            pure (Inst.item k0 c')
          | none => do
            let c' ← mList P C g callM (j :: 1 :: p) 0 s body
            pure (Inst.item k c')) (indexed scs 0) = .ok items' := by
  simp only [uNode] at h
  obtain ⟨v, hv, h⟩ := E.bind_ok h
  obtain ⟨xs', hxs', h⟩ := E.bind_ok h
  have hx : xs' = xs := by
    simp only [eachListOf, hv, hxs', bind, Except.bind] at hxs
    cases hxs; rfl
  subst hx
  obtain ⟨scs, hscs, h⟩ := E.bind_ok h
  obtain ⟨keys, hkeys, h⟩ := E.bind_ok h
  split at h
  · cases h
  · split at h
    · rename_i hempty
      exact absurd (List.isEmpty_iff.mp hempty) hne
    · obtain ⟨items', hitems, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact ⟨scs, keys, items', hscs, hkeys, rfl, hitems⟩

/-- **Unkeyed each blocks have one item per element** (each.unkeyed.grow, each.unkeyed.shrink,
    sec-createeachblock step 3): after an update with a non-empty list, an unkeyed each block has
    exactly as many items as the list has elements, and no fallback. -/
theorem each_unkeyed_length (p : List Nat) (sc : Scope V) {coll : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {xs : List V}
    (h : uNode P C g callM callU p sc (.each coll ctx idx none body fb) (.each items fbOn fbI) = .ok x')
    (hxs : eachListOf C sc coll = .ok xs) (hne : xs ≠ []) :
    ∃ items', x' = .each items' false [] ∧ items'.length = xs.length := by
  obtain ⟨scs, keys, items', hscs, -, rfl, hitems⟩ := each_update_items P C g callM callU p sc h hxs hne
  refine ⟨items', rfl, ?_⟩
  rw [mapR_length _ _ _ hitems, indexed_length, mapM_except_length _ _ _ hscs, indexed_length]

/-- **Unkeyed each blocks update items in place** (each.unkeyed.positional, each.item.reactive,
    sec-createeachblock, sec-eachitemkey): the item at position `j` of the new list, when the
    current instance has an item at position `j`, is that item: its content `c'` is the update in
    place (`uList`) of the old content `c` in the scope of the body for the element at position
    `j` of the new list (`itemScope`, then `fragScope`), and the text nodes and elements that the
    content owns directly keep their identities. -/
theorem each_unkeyed_reuse (p : List Nat) (sc : Scope V) {coll : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {xs : List V} {j : Nat} {k0 : V} {c : List (Inst V)}
    (hw : WF P (.each coll ctx idx none body fb) (.each items fbOn fbI))
    (h : uNode P C g callM callU p sc (.each coll ctx idx none body fb) (.each items fbOn fbI) = .ok x')
    (hxs : eachListOf C sc coll = .ok xs) (hj : j < xs.length)
    (hr : itemAt j items = some (k0, c)) :
    ∃ items' c', x' = .each items' false [] ∧ items'[j]? = some (.item k0 c') ∧
      (∃ s0 s, itemScope C sc ctx idx (xs[j]'hj) j = .ok s0 ∧ fragScope C s0 body = .ok s ∧
        uList P C g callM callU (j :: 1 :: p) 0 s body c = .ok c') ∧
      Inst.ownIdsL c' = Inst.ownIdsL c := by
  have hwi : WFItems P body items := by cases hw <;> assumption
  have hne : xs ≠ [] := by intro h0; subst h0; simp at hj
  obtain ⟨scs, keys, items', hscs, -, rfl, hitems⟩ := each_update_items P C g callM callU p sc h hxs hne
  have hjl : j < scs.length := by rw [mapM_except_length _ _ _ hscs, indexed_length]; exact hj
  obtain ⟨b, hb, hbj⟩ := mapR_getElem _ _ _ hitems j _
    (indexed_getElem scs 0 j _ (List.getElem?_eq_getElem hjl))
  simp only [Nat.zero_add] at hb
  obtain ⟨s, hs, hb⟩ := E.bind_ok hb
  simp only [reuse, Option.isSome_none, Bool.false_eq_true, ite_false, hr] at hb
  obtain ⟨c', hc', hb⟩ := E.bind_ok hb
  cases E.pure_ok hb
  obtain ⟨s0, hs0, hsj⟩ := mapM_except_getElem _ _ _ hscs j _
    (by rw [indexed_getElem xs 0 j _ (List.getElem?_eq_getElem hj), Nat.zero_add])
  rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hsj
  subst hsj
  exact ⟨items', c', rfl, hbj, ⟨_, s, hs0, hs, hc'⟩,
    uList_ownIds P C g callM callU body _ 0 s c c' (itemAt_wfs P j hwi hr) hc'⟩

end update

section fresh
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → NewIds g (Inst.idsL is))
include HM

/-- **Unkeyed each blocks create the items of new positions** (each.unkeyed.grow): the item at a
    position `j` that the current instance does not have (`j` is at least the old number of
    items) is created by this update: every DOM node of its content is new. -/
theorem each_unkeyed_new (p : List Nat) (sc : Scope V) {coll : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {xs : List V} {j : Nat}
    (h : uNode P C g callM callU p sc (.each coll ctx idx none body fb) (.each items fbOn fbI) = .ok x')
    (hxs : eachListOf C sc coll = .ok xs) (hj : j < xs.length) (hold : items.length ≤ j) :
    ∃ items' c', x' = .each items' false [] ∧ items'[j]? = some (.item (C.index j) c') ∧
      NewIds g (Inst.idsL c') := by
  have hne : xs ≠ [] := by intro h0; subst h0; simp at hj
  obtain ⟨scs, keys, items', hscs, hkeys, rfl, hitems⟩ :=
    each_update_items P C g callM callU p sc h hxs hne
  have hk : keys = [] := by simp only [eachKeys, pure, Except.pure, Except.ok.injEq] at hkeys; exact hkeys.symm
  subst hk
  have hjl : j < scs.length := by rw [mapM_except_length _ _ _ hscs, indexed_length]; exact hj
  obtain ⟨b, hb, hbj⟩ := mapR_getElem _ _ _ hitems j _
    (indexed_getElem scs 0 j _ (List.getElem?_eq_getElem hjl))
  simp only [Nat.zero_add] at hb
  obtain ⟨s, -, hb⟩ := E.bind_ok hb
  simp only [reuse, Option.isSome_none, Bool.false_eq_true, ite_false, itemAt_none j items hold,
    List.getElem?_nil, Option.getD_none] at hb
  obtain ⟨c', hc', hb⟩ := E.bind_ok hb
  cases E.pure_ok hb
  exact ⟨items', c', rfl, hbj, mList_gen P C g callM HM body _ 0 s c' hc'⟩

end fresh

/-! ## Await blocks -/

/-- The branch of an await block for a state of its value (sec-createawaitblock): 0 for pending,
    1 for the then clause, 2 for the catch clause. -/
def AwaitState.branch {V : Type} : AwaitState V → Nat
  | .pending => 0
  | .value _ => 1
  | .rejected _ => 2

/-- The fragment that branch `b` of an await block shows (sec-createawaitblock): the pending
    fragment (0), the then clause (1) or the catch clause (2). -/
def awaitBody (b : Nat) (pend tb cb : List RNode) : List RNode :=
  match b with
  | 0 => pend
  | 1 => tb
  | _ => cb

section await
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))

/-- **An await block keeps its branch while the state is the same** (await.pending-kept,
    await.then-update, sec-createawaitblock): when the value of the expression is in the state
    whose branch is shown (pending, fulfilled or not a thenable, rejected), the content is the
    update in place (`uList`) of the old content with the fragment of that branch
    (`awaitBody`), and keeps every text node and element it owns directly. -/
theorem await_same_state_keeps (p : List Nat) (sc : Scope V) {e : Js} {pend tb cb : List RNode}
    {tp cp : Option Js} {hc : Bool} {b : Nat} {c : List (Inst V)} {x' : Inst V} {v : V}
    {st : AwaitState V}
    (hw : WF P (.await e pend tp tb cp cb hc) (.await b c))
    (h : uNode P C g callM callU p sc (.await e pend tp tb cp cb hc) (.await b c) = .ok x')
    (hv : C.eval sc e = .ok v) (hs : C.awaitState v = .ok st) (hb : st.branch = b) :
    ∃ c', x' = .await b c' ∧
      (∃ s, uList P C g callM callU p 0 s (awaitBody b pend tb cb) c = .ok c') ∧
      Inst.ownIdsL c' = Inst.ownIdsL c := by
  simp only [uNode] at h
  obtain ⟨v', hv', h⟩ := E.bind_ok h
  rw [hv] at hv'; cases hv'
  obtain ⟨st', hs', h⟩ := E.bind_ok h
  rw [hs] at hs'; cases hs'
  cases hw with
  | await0 hcw =>
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h
      simp only [↓reduceIte] at h
      obtain ⟨c', hc', h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact ⟨c', rfl, ⟨s, hc'⟩, uList_ownIds P C g callM callU pend p 0 s c c' hcw hc'⟩
    | value w => simp [AwaitState.branch] at hb
    | rejected w => simp [AwaitState.branch] at hb
  | await1 hcw =>
    cases st with
    | value w =>
      cases tp <;> simp only at h <;>
      (obtain ⟨bs, -, h⟩ := E.bind_ok h
       obtain ⟨s, -, h⟩ := E.bind_ok h
       simp only [↓reduceIte] at h
       obtain ⟨c', hc', h⟩ := E.bind_ok h
       cases E.pure_ok h
       exact ⟨c', rfl, ⟨s, hc'⟩, uList_ownIds P C g callM callU tb p 0 s c c' hcw hc'⟩)
    | pending => simp [AwaitState.branch] at hb
    | rejected w => simp [AwaitState.branch] at hb
  | await2 hcw =>
    cases st with
    | rejected w =>
      cases hc
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · cases cp <;> simp only [ite_true] at h <;>
        (obtain ⟨bs, -, h⟩ := E.bind_ok h
         obtain ⟨s, -, h⟩ := E.bind_ok h
         try simp only [↓reduceIte] at h
         obtain ⟨c', hc', h⟩ := E.bind_ok h
         cases E.pure_ok h
         exact ⟨c', rfl, ⟨s, hc'⟩, uList_ownIds P C g callM callU cb p 0 s c c' hcw hc'⟩)
    | pending => simp [AwaitState.branch] at hb
    | value w => simp [AwaitState.branch] at hb

variable (HM : ∀ p sc ns is, callM p sc ns = .ok is → NewIds g (Inst.idsL is))
include HM in
/-- **An await block switches its branch with new nodes** (await.pending, await.fulfilled,
    await.rejected, sec-createawaitblock): when the state of the value selects another branch than
    the one shown, the instance after the update shows that branch, and every DOM node of its
    content is created by this update. -/
theorem await_switch_new (p : List Nat) (sc : Scope V) {e : Js} {pend tb cb : List RNode}
    {tp cp : Option Js} {hc : Bool} {b : Nat} {c : List (Inst V)} {x' : Inst V} {v : V}
    {st : AwaitState V}
    (h : uNode P C g callM callU p sc (.await e pend tp tb cp cb hc) (.await b c) = .ok x')
    (hv : C.eval sc e = .ok v) (hs : C.awaitState v = .ok st) (hb : st.branch ≠ b) :
    ∃ c', x' = .await st.branch c' ∧ NewIds g (Inst.idsL c') := by
  simp only [uNode] at h
  obtain ⟨v', hv', h⟩ := E.bind_ok h
  rw [hv] at hv'; cases hv'
  obtain ⟨st', hs', h⟩ := E.bind_ok h
  rw [hs] at hs'; cases hs'
  cases st with
  | pending =>
    simp only [AwaitState.branch] at hb ⊢
    simp only at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    simp only [Ne.symm hb, ite_false] at h
    obtain ⟨c', hc', h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨c', rfl, mList_gen P C g callM HM pend p 0 s c' hc'⟩
  | value w =>
    simp only [AwaitState.branch] at hb ⊢
    cases tp <;> simp only at h <;>
    (obtain ⟨bs, -, h⟩ := E.bind_ok h
     obtain ⟨s, -, h⟩ := E.bind_ok h
     simp only [Ne.symm hb, ite_false] at h
     obtain ⟨c', hc', h⟩ := E.bind_ok h
     cases E.pure_ok h
     exact ⟨c', rfl, mList_gen P C g callM HM tb p 0 s c' hc'⟩)
  | rejected w =>
    simp only [AwaitState.branch] at hb ⊢
    cases hc
    · simp only [Bool.false_eq_true, ite_false] at h; cases h
    · cases cp <;> simp only [ite_true] at h <;>
      (obtain ⟨bs, -, h⟩ := E.bind_ok h
       obtain ⟨s, -, h⟩ := E.bind_ok h
       simp only [Ne.symm hb, ite_false] at h
       obtain ⟨c', hc', h⟩ := E.bind_ok h
       cases E.pure_ok h
       exact ⟨c', rfl, mList_gen P C g callM HM cb p 0 s c' hc'⟩)

end await

/-! ## Boundaries -/

section boundary
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))

/-- **A failed boundary stays failed** (svelte-boundary.reset, svelte-boundary.failed-effect-error):
    an update of a boundary that shows its `failed` snippet gives a boundary that shows it, with
    the exception it handled last; only the reset function, which the model does not call, creates
    the content again. -/
theorem boundary_failed_stays (p : List Nat) (sc : Scope V) {f : Option Nat} {cs : List RNode}
    {e0 : V} {c : List (Inst V)} {x' : Inst V}
    (h : uNode P C g callM callU p sc (.boundary f cs) (.boundary (some e0) c) = .ok x') :
    ∃ e c', x' = .boundary (some e) c' := by
  simp only [uNode] at h
  cases f with
  | none => cases h
  | some sid =>
    simp only at h
    cases hd : P.snip sid with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h
      cases hu : callU (1 :: p) s d.body c with
      | ok c' =>
        rw [hu] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, _, h.symm⟩
      | error err =>
        rw [hu] at h
        cases err with
        | model m => cases h
        | js e =>
          simp only at h
          obtain ⟨s', -, h⟩ := E.bind_ok h
          obtain ⟨c', -, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact ⟨_, _, rfl⟩

variable (HM : ∀ p sc ns is, callM p sc ns = .ok is → NewIds g (Inst.idsL is))
include HM in
/-- **A boundary that catches during an update shows its `failed` snippet with new nodes**
    (svelte-boundary.catch.update, svelte-boundary.remove-content, svelte-boundary.failed): when
    the update of the content of a boundary that has not failed throws a JavaScript exception `e`
    and the boundary has a `failed` snippet, the boundary is failed with `e`, and every DOM node
    of what it shows is created by this update. -/
theorem boundary_catch_new (p : List Nat) (sc : Scope V) {sid : Nat} {cs : List RNode}
    {c : List (Inst V)} {x' : Inst V} {e : V}
    (h : uNode P C g callM callU p sc (.boundary (some sid) cs) (.boundary none c) = .ok x')
    (hthrow : (do let s ← fragScope C sc cs; uList P C g callM callU p 0 s cs c :
      R V (List (Inst V))) = .error (.js e)) :
    ∃ c', x' = .boundary (some e) c' ∧ NewIds g (Inst.idsL c') := by
  simp only [uNode] at h
  rw [hthrow] at h
  simp only at h
  cases hd : P.snip sid with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨c', hc', h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨c', rfl, HM _ _ _ c' hc'⟩

end boundary

section boundaryView
variable (call : Scope V → List RNode → R V (List (Tree V)))
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HM : ∀ p sc ns, (callM p sc ns).map Inst.viewL = call sc ns)
  (HU : ∀ p sc ns is, WFs P ns is → Inst.healthyL is = true →
    (callU p sc ns is).map Inst.viewL = call sc ns)
  (g : Nat)
include HM HU

/-- **A failed boundary shows its `failed` snippet** (svelte-boundary.failed,
    svelte-boundary.failed-effect-error): after an update of a boundary that shows its `failed`
    snippet `d` (whose content has no failed boundary), the DOM of the boundary is the DOM of the
    body of `d` rendered with the arguments `e` and the reset function, where `e` is the exception
    the boundary handled last: the one it had, or a new one thrown by the update of the snippet,
    which the boundary handles again. -/
theorem boundary_failed_view (p : List Nat) (sc : Scope V) {sid : Nat} {d : SnipDef}
    {cs : List RNode} {e0 : V} {c : List (Inst V)} {x' : Inst V}
    (hw : WF P (.boundary (some sid) cs) (.boundary (some e0) c)) (hd : P.snip sid = some d)
    (hh : Inst.healthyL c = true)
    (h : uNode P C g callM callU p sc (.boundary (some sid) cs) (.boundary (some e0) c) = .ok x') :
    ∃ e c', x' = .boundary (some e) c' ∧ ∃ s, snippetScope C sc d [e, C.reset] = .ok s ∧
      call s d.body = .ok (Inst.viewL c') := by
  have hwc : WFs P d.body c := by
    cases hw with
    | boundaryFailed hc => exact hc sid d rfl hd
  simp only [uNode, hd] at h
  obtain ⟨s, hs, h⟩ := E.bind_ok h
  cases hu : callU (1 :: p) s d.body c with
  | ok c' =>
    rw [hu] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := HU (1 :: p) s d.body c hwc hh
    rw [hu] at this
    exact ⟨e0, c', rfl, s, hs, this.symm⟩
  | error err =>
    rw [hu] at h
    cases err with
    | model m => cases h
    | js e =>
      simp only at h
      obtain ⟨s', hs', h⟩ := E.bind_ok h
      obtain ⟨c', hc', h⟩ := E.bind_ok h
      cases E.pure_ok h
      have := HM (1 :: p) s' d.body
      rw [hc'] at this
      exact ⟨e, c', rfl, s', hs', this.symm⟩

end boundaryView

end SvelteRender
