/-
  Annex D.12 (SvelteElements): hydration of custom renderer components, the teardown of a
  crossing, and boundaries that catch renderer errors, as programs of `XProg` on the node store
  (sec-annex-d-elements-rext).

  `RendererExtHydrate.lean` is a list model of hydration in which the node of a crossing is
  written between the markers of its component, and unmounting the root drops the nodes of the
  root by definition. This file derives both from the calls of the implementation, on the store
  of `RendererExt.lean`, where nodes have identities (the variables):

  * the target is a node `t` whose children are `pre ++ o :: mid ++ c :: post`: the opening and
    closing markers `o` and `c` of the root and the server's nodes `mid` between them
    (sec-hydrateroot);
  * for each custom renderer component, hydration runs steps 3 to 7 of CrossRenderers
    (sec-crossrenderers) with the renderer: `embed` or `host` (`connect`), then the node of the
    connection or a new marker (renderer.cross.no-node) is inserted, with `insert`, before the
    anchor, "as if it were mounted" (renderer.server.hydrate): `crossAll`;
  * `unmount` removes the nodes of the root, from its first node to its last, following
    `getNextSibling` (sec-unmount, renderer.mount.unmount): `walkRemove`; the same walk is step
    14b of CrossRenderers, which removes start, end and every node between them from the
    container of the guest (renderer.cross.teardown);
  * `svBoundary` is a boundary whose handler removes the content (every node the content
    created, among them the node of each crossing) and then renders the `failed` snippet
    (renderer.construct.boundary, renderer.cross.boundary).

  The theorems are proved on the reference store (`execRefX`) and hold for every renderer that
  satisfies the contract, by `x_exec_corr` (`x_children_corr`).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-rext).
-/
import SvelteElements.RendererExtTemplates
import SvelteElements.RendererExtHydrate

namespace SvelteElements.Ext

open SvelteElements

set_option linter.unusedSectionVars false

variable {V E : Type}

/-! ## Facts on the store -/

section store

theorem upd_at (st : Store Nat V) (n : Nat) (f : Rec Nat V → Rec Nat V) :
    st.upd n f n = (st n).map f := by simp [Store.upd]

theorem upd_ne (st : Store Nat V) (n m : Nat) (f : Rec Nat V → Rec Nat V) (h : m ≠ n) :
    st.upd n f m = st m := by simp [Store.upd, h]

theorem alloc_ne (st : Store Nat V) (n m : Nat) (k : Kind V) (h : m ≠ n) :
    st.alloc n k m = st m := by simp [Store.alloc, h]

theorem hasType_all {st : Store Nat V} {x : Nat} {r : Rec Nat V} (h : st x = some r) :
    st.hasType x [.fragment, .element, .text, .comment] = true := by
  obtain ⟨k, _, _⟩ := r
  simp only [Store.hasType, h]
  cases k <;> rfl

theorem eraseN_mid {x : Nat} : ∀ (pre post : List Nat), x ∉ pre → eraseN x (pre ++ x :: post) = pre ++ post
  | [], post, _ => by simp [eraseN]
  | p :: pre, post, h => by
    have hp : p ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [List.cons_append, eraseN, hp, ite_false, eraseN_mid pre post (fun m => h (List.mem_cons_of_mem _ m))]

theorem nextAfter_mid {x y : Nat} : ∀ (pre rest : List Nat), x ∉ pre →
    nextAfter x (pre ++ x :: y :: rest) = some y
  | [], rest, _ => by simp [nextAfter]
  | p :: pre, rest, h => by
    have hp : p ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := nextAfter_mid (y := y) pre rest (fun m => h (List.mem_cons_of_mem _ m))
    cases hq : pre ++ x :: y :: rest with
    | nil => simp at hq
    | cons b bs =>
      rw [hq] at ih
      simp only [List.cons_append, hq, nextAfter, hp, ite_false, ih]

/-- The children of node `t` are `L` (sec-renderer-objects: "a tree of nodes in which each node
    has at most one parent, and in which children are ordered"; sec-annex-d-elements-rext): `t`
    has the children `L`, each of them is a node whose parent is `t`, they are distinct and `t`
    is not one of them. -/
structure Kids (st : Store Nat V) (t : Nat) (L : List Nat) : Prop where
  self : ∃ r, st t = some r ∧ r.children = L
  par : ∀ x ∈ L, ∃ r, st x = some r ∧ r.parent = some t
  nodup : L.Nodup
  notin : t ∉ L

/-- `remove(node)` of a child (sec-renderer-objects): the parent loses it, its parent becomes
    null, and no other node changes. -/
theorem kids_remove {st : Store Nat V} {t x : Nat} {pre post : List Nat}
    (hk : Kids st t (pre ++ x :: post)) :
    Kids (st.remove x) t (pre ++ post) ∧ (∃ r, st.remove x x = some r ∧ r.parent = none) ∧
      ∀ z, z ≠ x → z ≠ t → st.remove x z = st z := by
  obtain ⟨rx, hx, hpx⟩ := hk.par x (by simp)
  have hxt : x ≠ t := fun e => hk.notin (e ▸ by simp)
  have hnd := hk.nodup
  have hxpre : x ∉ pre := by
    intro m
    have := List.nodup_append.mp hnd
    exact this.2.2 x m x (List.mem_cons_self ..) rfl
  have hd : st.remove x = (st.upd t fun r => { r with children := eraseN x r.children }).upd x
      fun r => { r with parent := none } := by
    simp only [Store.remove, Store.detach]
    obtain ⟨k, cs, p⟩ := rx
    simp only at hpx
    subst hpx
    simp [hx]
  obtain ⟨rt, ht, hct⟩ := hk.self
  have other : ∀ z, z ≠ x → z ≠ t → st.remove x z = st z := by
    intro z hzx hzt
    rw [hd, upd_ne _ _ _ _ hzx, upd_ne _ _ _ _ hzt]
  refine ⟨⟨⟨{ rt with children := eraseN x rt.children }, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨{ rx with parent := none }, ?_, rfl⟩, other⟩
  · rw [hd, upd_ne _ _ _ _ hxt.symm, upd_at, ht]; rfl
  · simp [hct, eraseN_mid pre post hxpre]
  · intro z hz
    have hz' : z ∈ pre ++ x :: post := by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hzx : z ≠ x := by
      intro e; subst e
      rcases List.mem_append.mp hz with h | h
      · exact hxpre h
      · exact (List.perm_middle.nodup_iff.mp hnd |> List.nodup_cons.mp).1 (List.mem_append_right _ h)
    have hzt : z ≠ t := fun e => hk.notin (e ▸ hz')
    rw [other z hzx hzt]
    exact hk.par z hz'
  · exact (List.perm_middle.nodup_iff.mp hnd |> List.nodup_cons.mp).2
  · intro m
    exact hk.notin (by
      rcases List.mem_append.mp m with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · rw [hd, upd_at, upd_ne _ _ _ _ hxt, hx]; rfl

/-- `getNextSibling` of a child that is followed by `y` (sec-renderer-objects). -/
theorem kids_next {st : Store Nat V} {t x y : Nat} {pre rest : List Nat}
    (hk : Kids st t (pre ++ x :: y :: rest)) : st.nextSibling x = some y := by
  obtain ⟨rx, hx, hpx⟩ := hk.par x (by simp)
  obtain ⟨rt, ht, hct⟩ := hk.self
  have hxpre : x ∉ pre := by
    intro m
    exact (List.nodup_append.mp hk.nodup).2.2 x m x (List.mem_cons_self ..) rfl
  simp [Store.nextSibling, hx, hpx, ht, hct, nextAfter_mid pre rest hxpre]

end store

/-! ## Removing the nodes of a range: unmount, and the teardown of a crossing -/

/-- Remove the nodes from `x` to `e`, following `getNextSibling` (sec-unmount,
    renderer.mount.unmount: the nodes of the root, from its first to its last; step 14b of
    sec-crossrenderers, renderer.cross.teardown: start, end and every node between them). The
    next sibling is read before the node is removed; `fuel` bounds the number of nodes. -/
def walkRemove : Nat → Nat → Nat → XProg V E
  | 0, _, _ => .done
  | f + 1, x, e => .getNextSibling x (fun nx => .remove x
      (if x = e then .done else match nx with
        | some y => walkRemove f y e
        | none => .done))

/-- **The walk removes exactly the range** (renderer.mount.unmount, renderer.cross.teardown;
    sec-annex-d-elements-rext): when the children of `t` are `pre ++ seg ++ e :: post`, the walk
    from the first node of `seg ++ [e]` to `e` completes, binds nothing and calls nothing that
    may throw, leaves `pre ++ post` as the children of `t`, detaches every node of `seg ++ [e]`
    and changes no other node. -/
theorem walk_spec (t e : Nat) (pre post : List Nat) : ∀ (seg : List Nat) (f : Nat)
    (st : Store Nat V) (lis : List (Reg Nat)) (len : Nat) (τ : List (Out V E)),
    seg.length < f → Kids st t (pre ++ seg ++ e :: post) →
    ∃ st', execRefX (walkRemove f ((seg ++ [e]).headD 0) e) (st, lis) len τ =
        some ((st', lis), len, none, τ) ∧ Kids st' t (pre ++ post) ∧
      (∀ y ∈ seg ++ [e], ∃ r, st' y = some r ∧ r.parent = none) ∧
      ∀ z, z ∉ seg ++ [e] → z ≠ t → st' z = st z
  | [], 0, _, _, _, _, hf, _ => absurd hf (by simp)
  | [], f + 1, st, lis, len, τ, _, hk => by
    obtain ⟨rx, hx, -⟩ := hk.par e (by simp)
    simp only [List.append_nil] at hk
    obtain ⟨h1, h2, h3⟩ := kids_remove hk
    refine ⟨st.remove e, ?_, h1, by simpa using h2, fun z hz hzt => h3 z (by simpa using hz) hzt⟩
    simp [walkRemove, execRefX, hx, hasType_all hx]
  | x :: seg, 0, _, _, _, _, hf, _ => absurd hf (by simp)
  | x :: seg, f + 1, st, lis, len, τ, hf, hk => by
    obtain ⟨rx, hx, -⟩ := hk.par x (by simp)
    have hk' : Kids st t (pre ++ x :: (seg ++ e :: post)) := by simpa using hk
    have hxe : x ≠ e := by
      intro h; subst h
      have := (List.perm_middle.nodup_iff.mp hk'.nodup |> List.nodup_cons.mp).1
      exact this (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)))
    have hnext : st.nextSibling x = some ((seg ++ [e]).headD 0) := by
      cases seg with
      | nil => exact kids_next (rest := post) (by simpa using hk')
      | cons z seg' => exact kids_next (rest := seg' ++ e :: post) (by simpa using hk')
    obtain ⟨h1, h2, h3⟩ := kids_remove hk'
    have h1' : Kids (st.remove x) t (pre ++ seg ++ e :: post) := by simpa using h1
    obtain ⟨st', e1, e2, e3, e4⟩ :=
      walk_spec t e pre post seg f (st.remove x) lis len τ (by simp at hf; omega) h1'
    have hxs : x ∉ seg ++ [e] := by
      intro m
      have := (List.perm_middle.nodup_iff.mp hk'.nodup |> List.nodup_cons.mp).1
      rcases List.mem_append.mp m with m | m
      · exact this (List.mem_append_right _ (List.mem_append_left _ m))
      · simp at m; exact hxe m
    have hxt : x ≠ t := fun h => hk'.notin (h ▸ by simp)
    refine ⟨st', ?_, e2, ?_, ?_⟩
    · simp only [List.cons_append, List.headD_cons, walkRemove, execRefX, hx, hnext,
        hasType_all hx, ite_true, hxe, ite_false]
      exact e1
    · intro y hy
      rcases List.mem_cons.mp (by simpa using hy : y ∈ x :: (seg ++ [e])) with rfl | hy
      · rw [e4 y hxs hxt]; exact h2
      · exact e3 y hy
    · intro z hz hzt
      have hzx : z ≠ x := fun h => hz (h ▸ by simp)
      rw [e4 z (fun m => hz (List.mem_cons_of_mem x m)) hzt, h3 z hzx hzt]

/-! ## Inserting the node of a crossing before its anchor -/

theorem insBefore_skip {n a : Nat} : ∀ (pre rest : List Nat), a ∉ pre →
    insBefore n (some a) (pre ++ rest) = pre ++ insBefore n (some a) rest
  | [], _, _ => rfl
  | p :: pre, rest, h => by
    have hp : p ≠ a := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [List.cons_append, insBefore, Option.some.injEq, hp, ite_false,
      insBefore_skip pre rest (fun m => h (List.mem_cons_of_mem _ m))]

theorem insBefore_mid {n a c : Nat} (post : List Nat) : ∀ (mid : List Nat), a ∈ mid ++ [c] →
    ∃ mid', insBefore n (some a) (mid ++ c :: post) = mid' ++ c :: post ∧ mid'.Perm (n :: mid)
  | [], h => by
    simp at h; subst h
    exact ⟨[n], by simp [insBefore], List.Perm.refl _⟩
  | m :: mid, h => by
    by_cases hm : m = a
    · subst hm
      exact ⟨n :: m :: mid, by simp [insBefore], List.Perm.refl _⟩
    · have h' : a ∈ mid ++ [c] := by
        rcases List.mem_cons.mp (by simpa using h : a ∈ m :: (mid ++ [c])) with e | e
        · exact absurd e.symm hm
        · exact e
      obtain ⟨mid', e1, e2⟩ := insBefore_mid (n := n) post mid h'
      refine ⟨m :: mid', ?_, ?_⟩
      · simp only [List.cons_append, insBefore, Option.some.injEq, hm, ite_false, e1]
      · exact (e2.cons m).trans (List.Perm.swap n m mid)

/-- The validity of the insertion of a crossing node (sec-renderer-objects, "Called with"). -/
theorem okInsertX_cross {st : Store Nat V} {t n a : Nat} {L : List Nat} (hk : Kids st t L)
    (ht : st.hasType t [.element, .fragment] = true) (k : Kind V)
    (hn : st n = some ⟨k, [], none⟩) (hnt : n ≠ t) (ha : a ∈ L) :
    st.okInsertX t n (some a) = true := by
  obtain ⟨rt, hrt, hct⟩ := hk.self
  have h2 : st.hasType n [.fragment, .element, .text, .comment] = true := hasType_all hn
  simp only [Store.okInsertX, ht, h2, Bool.true_and, Bool.and_true, Store.fragOK, hn,
    Store.anchorOK, hrt, hct, ha, decide_true, hnt, decide_false, Bool.not_false]
  cases k <;> simp

/-- **The node of a crossing, inserted before an anchor of the range, lands in the range**
    (renderer.cross.node, renderer.cross.no-node, sec-crossrenderers step 7, renderer.server.hydrate
    "at its position"; sec-annex-d-elements-rext): when the children of `t` are
    `pre ++ o :: mid ++ c :: post` and the anchor is in `mid ++ [c]`, inserting a new node `n`
    (without parent or children) before the anchor gives children `pre ++ o :: mid' ++ c :: post`
    with `mid'` a permutation of `n :: mid` (a fragment inserts its children, here none, so then
    `mid' = mid`), `n` has the parent `t` when it is inserted, and no other node changes. -/
theorem insert_cross {st : Store Nat V} {t o c n a : Nat} {pre mid post : List Nat} (k : Kind V)
    (hk : Kids st t (pre ++ o :: mid ++ c :: post)) (hn : st n = some ⟨k, [], none⟩) (hnt : n ≠ t)
    (hnL : n ∉ pre ++ o :: mid ++ c :: post) (ha : a ∈ mid ++ [c]) :
    ∃ mid', Kids (st.insertX t n (some a)) t (pre ++ o :: mid' ++ c :: post) ∧
      (mid'.Perm (n :: mid) ∨ mid' = mid ∧ ∃ r, st.insertX t n (some a) n = some r ∧ r.parent = none) ∧
      (∀ z, z ≠ n → z ≠ t → st.insertX t n (some a) z = st z) ∧
      ∀ ts, (st.insertX t n (some a)).hasType t ts = st.hasType t ts := by
  have hnd := hk.nodup
  have hapre : a ∉ pre := by
    intro m
    have hm : a ∈ o :: mid ++ c :: post := by
      rcases List.mem_append.mp ha with h | h
      · simp [h]
      · simp at h; simp [h]
    exact (List.nodup_append.mp (by simpa using hnd : (pre ++ (o :: mid ++ c :: post)).Nodup)).2.2 a m a hm rfl
  have hao : a ≠ o := by
    intro e; subst e
    have := (List.perm_middle.nodup_iff.mp (by simpa using hnd : (pre ++ a :: (mid ++ c :: post)).Nodup) |>
      List.nodup_cons.mp).1
    rcases List.mem_append.mp ha with h | h
    · exact this (List.mem_append_right _ (List.mem_append_left _ h))
    · simp at h; exact this (List.mem_append_right _ (List.mem_append_right _ (by simp [h])))
  have han : a ≠ n := fun e => hnL (e ▸ by
    rcases List.mem_append.mp ha with h | h
    · simp [h]
    · simp at h; simp [h])
  cases k with
  | fragment =>
    have e : st.insertX t n (some a) = st := by simp [Store.insertX, hn]
    refine ⟨mid, by rw [e]; exact hk, Or.inr ⟨rfl, ⟨_, by rw [e]; exact hn, rfl⟩⟩,
      fun z _ _ => by rw [e], fun _ => by rw [e]⟩
  | _ =>
    all_goals
    have e : st.insertX t n (some a) =
        ((st.upd t fun r => { r with children := insBefore n (some a) r.children }).upd n
          fun r => { r with parent := some t }) := by
      simp [Store.insertX, hn, Option.some.injEq, han, Store.insert, Store.detach]
    obtain ⟨mid', e1, e2⟩ := insBefore_mid (n := n) post mid ha
    obtain ⟨rt, hrt, hct⟩ := hk.self
    have hL : insBefore n (some a) (pre ++ o :: mid ++ c :: post) = pre ++ o :: mid' ++ c :: post := by
      have : pre ++ o :: mid ++ c :: post = pre ++ (o :: (mid ++ c :: post)) := by simp
      rw [this, insBefore_skip pre _ hapre]
      simp [insBefore, Option.some.injEq, Ne.symm hao, e1]
    have hperm : (pre ++ o :: mid' ++ c :: post).Perm (n :: (pre ++ o :: mid ++ c :: post)) := by
      have h1 : (pre ++ o :: mid' ++ c :: post) = pre ++ (o :: (mid' ++ c :: post)) := by simp
      have h2 : (pre ++ o :: mid ++ c :: post) = pre ++ (o :: (mid ++ c :: post)) := by simp
      rw [h1, h2]
      refine ((((e2.append_right (c :: post)).cons o).trans (List.Perm.swap n o _)).append_left pre).trans ?_
      exact List.perm_middle
    have other : ∀ z, z ≠ n → z ≠ t → st.insertX t n (some a) z = st z := by
      intro z hzn hzt; rw [e, upd_ne _ _ _ _ hzn, upd_ne _ _ _ _ hzt]
    have hty : ∀ ts, (st.insertX t n (some a)).hasType t ts = st.hasType t ts := by
      intro ts
      simp only [Store.hasType]
      rw [e, upd_ne _ _ _ _ hnt.symm, upd_at, hrt]; rfl
    refine ⟨mid', ⟨⟨{ rt with children := insBefore n (some a) rt.children }, ?_, ?_⟩, ?_, ?_, ?_⟩,
      Or.inl e2, other, hty⟩
    · rw [e, upd_ne _ _ _ _ hnt.symm, upd_at, hrt]; rfl
    · rw [hct, hL]
    · intro y hy
      rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with rfl | hy'
      · exact ⟨_, by rw [e, upd_at, upd_ne _ _ _ _ hnt, hn]; rfl, rfl⟩
      · have hyn : y ≠ n := fun h => hnL (h ▸ hy')
        have hyt : y ≠ t := fun h => hk.notin (h ▸ hy')
        rw [other y hyn hyt]; exact hk.par y hy'
    · exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnL, hnd⟩)
    · intro m
      rcases List.mem_cons.mp (hperm.mem_iff.mp m) with h | h
      · exact hnt h.symm
      · exact hk.notin h


/-! ## Hydration: the crossings, then unmount -/

/-- No node at or after `len` (sec-annex-d-elements-rext): the variables still to be bound are
    new nodes. -/
def Fresh (st : Store Nat V) (len : Nat) : Prop := ∀ j, len ≤ j → st j = none

/-- Steps 3 to 7 of CrossRenderers on the host side (sec-crossrenderers, renderer.cross.node,
    renderer.cross.no-node; sec-annex-d-elements-rext): `embed` or `host` with the parent `t` of
    the anchor `a` (step 2: the parent read with the host renderer) and the anchor; the node of
    the connection, or else a new marker `mk` (an empty text for the DOM, a comment for a custom
    renderer), becomes the variable `len` and is inserted into `t` before the anchor. -/
def crossAt (mk : NewKind) (t a len : Nat) (next : XProg V E) : XProg V E :=
  .connect (some t) a (fun b => if b then .insert t len (some a) next
    else .create mk (.insert t len (some a) next))

/-- The crossings of the custom renderer components of a hydrated root, in document order, each
    with its anchor (renderer.server.hydrate: "each custom renderer component MUST be created,
    across a crossing, at its position, as if it were mounted"); then `next`. -/
def crossAll (mk : NewKind) (t : Nat) : List Nat → Nat → XProg V E → XProg V E
  | [], _, next => next
  | a :: as, len, next => crossAt mk t a len (crossAll mk t as (len + 1) next)

theorem kids_alloc {st : Store Nat V} {t len : Nat} {L : List Nat} (k : Kind V) (hk : Kids st t L)
    (hf : st len = none) : Kids (st.alloc len k) t L ∧ len ∉ L ∧ len ≠ t := by
  obtain ⟨rt, hrt, hct⟩ := hk.self
  have hlt : len ≠ t := fun e => by rw [e, hrt] at hf; cases hf
  have hlL : len ∉ L := fun m => by
    obtain ⟨r, hr, -⟩ := hk.par len m
    rw [hr] at hf; cases hf
  refine ⟨⟨⟨rt, by rw [alloc_ne _ _ _ _ hlt.symm]; exact hrt, hct⟩, fun x hx => ?_, hk.nodup, hk.notin⟩, hlL, hlt⟩
  have hxl : x ≠ len := fun e => hlL (e ▸ hx)
  rw [alloc_ne _ _ _ _ hxl]; exact hk.par x hx

/-- One crossing (sec-crossrenderers steps 3 to 7; sec-annex-d-elements-rext): when the run of
    `crossAt` and what follows completes without exception, the renderer returned from `embed`
    or `host` (no node, or a node of some kind), the new node `len` was inserted before the
    anchor, and the run continues from a store with the properties of `insert_cross`. -/
theorem crossAt_step (mk : NewKind) (t o c a len : Nat) (pre mid post : List Nat)
    (st : Store Nat V) (lis : List (Reg Nat)) (τ : List (Out V E)) (next : XProg V E)
    (B' : XRef V) (len' : Nat) (τ' : List (Out V E))
    (hk : Kids st t (pre ++ o :: mid ++ c :: post)) (ht : st.hasType t [.element, .fragment] = true)
    (hf : Fresh st len) (ha : a ∈ mid ++ [c])
    (h : execRefX (crossAt mk t a len next) (st, lis) len τ = some (B', len', none, τ')) :
    ∃ st1 mid' τ1, execRefX next (st1, lis) (len + 1) τ1 = some (B', len', none, τ') ∧
      Kids st1 t (pre ++ o :: mid' ++ c :: post) ∧ st1.hasType t [.element, .fragment] = true ∧
      Fresh st1 (len + 1) ∧
      (mid'.Perm (len :: mid) ∨ mid' = mid ∧ ∃ r, st1 len = some r ∧ r.parent = none) ∧
      ∀ z, z ≠ len → z ≠ t → st1 z = st z := by
  have haL : a ∈ pre ++ o :: mid ++ c :: post := by
    rcases List.mem_append.mp ha with h | h
    · simp [h]
    · simp at h; simp [h]
  obtain ⟨ra, hra, -⟩ := hk.par a haL
  have hcon : okConnect st (some t) a = true := by
    simp [okConnect, hasType_all hra, ht]
  have key : ∀ (k : Kind V) (τ1 : List (Out V E)),
      (st.alloc len k).okInsertX t len (some a) = true ∧
        execRefX next ((st.alloc len k).insertX t len (some a), lis) (len + 1) τ1 =
          some (B', len', none, τ') →
      ∃ st1 mid' τ1, execRefX next (st1, lis) (len + 1) τ1 = some (B', len', none, τ') ∧
        Kids st1 t (pre ++ o :: mid' ++ c :: post) ∧ st1.hasType t [.element, .fragment] = true ∧
        Fresh st1 (len + 1) ∧
        (mid'.Perm (len :: mid) ∨ mid' = mid ∧ ∃ r, st1 len = some r ∧ r.parent = none) ∧
        ∀ z, z ≠ len → z ≠ t → st1 z = st z := by
    intro k τ1 h1
    obtain ⟨hk1, hlL, hlt⟩ := kids_alloc k hk (hf len (Nat.le_refl _))
    have hn : st.alloc len k len = some ⟨k, [], none⟩ := by simp [Store.alloc]
    have ht1 : (st.alloc len k).hasType t [.element, .fragment] = true := by
      simp only [Store.hasType] at ht ⊢; rw [alloc_ne _ _ _ _ hlt.symm]; exact ht
    replace h1 := h1.2
    obtain ⟨mid', i1, i2, i3, i4⟩ := insert_cross k hk1 hn hlt hlL ha
    refine ⟨_, mid', τ1, h1, i1, by rw [i4]; exact ht1, ?_, i2, ?_⟩
    · intro j hj
      have hjl : j ≠ len := by omega
      have hjt : j ≠ t := fun e => by
        obtain ⟨rt, hrt, -⟩ := hk.self
        rw [← e, hf j (by omega)] at hrt; cases hrt
      rw [i3 j hjl hjt, alloc_ne _ _ _ _ hjl]; exact hf j (by omega)
    · intro z hzl hzt
      rw [i3 z hzl hzt, alloc_ne _ _ _ _ hzl]
  simp only [crossAt, execRefX, hcon, ite_true] at h
  match τ, h with
  | .ok :: τ1, h => exact key mk.kind τ1 (by simpa [execRefX] using h)
  | .node k :: τ1, h => exact key k τ1 (by simpa [execRefX] using h)
  | .err _ :: _, h => simp at h
  | [], h => simp at h

/-- **Hydrated custom renderer components are removed with the root** (renderer.server.hydrate,
    renderer.cross.node, renderer.cross.no-node, renderer.mount.unmount; sec-annex-d-elements-rext):
    let the children of the target `t` be `pre ++ o :: mid ++ c :: post`, with the markers `o`
    and `c` of the root and the server's nodes `mid` between them, and let each custom renderer
    component have its anchor in `mid ++ [c]` (its position in the root). When the crossings
    (`crossAll`, any outcomes of `embed` and `host` that do not throw) and then the unmount of
    the root (`walkRemove` from `o` to `c`) complete, the target has exactly the children
    `pre ++ post`, one variable was bound per crossing, every node of a crossing is detached
    (none is left in the target), and no listener call was made. -/
theorem hydrate_cross_unmount (mk : NewKind) (t o c len0 : Nat) (pre post : List Nat) :
    ∀ (as mid : List Nat) (st : Store Nat V) (lis : List (Reg Nat)) (len f : Nat)
      (τ : List (Out V E)) (B' : XRef V) (len' : Nat) (τ' : List (Out V E)),
      Kids st t (pre ++ o :: mid ++ c :: post) → st.hasType t [.element, .fragment] = true →
      Fresh st len → len0 ≤ len → (∀ x ∈ pre ++ o :: mid ++ c :: post, x < len0 ∨ x ∈ mid) →
      t < len0 → (∀ a ∈ as, a ∈ mid ++ [c]) → mid.length + as.length + 1 < f →
      (∀ j, len0 ≤ j → j < len → j ∈ mid ∨ ∃ r, st j = some r ∧ r.parent = none) →
      execRefX (crossAll mk t as len (walkRemove f o c)) (st, lis) len τ = some (B', len', none, τ') →
      Kids B'.1 t (pre ++ post) ∧ len' = len + as.length ∧ B'.2 = lis ∧
        ∀ j, len0 ≤ j → j < len' → ∃ r, B'.1 j = some r ∧ r.parent = none
  | [], mid, st, lis, len, f, τ, B', len', τ', hk, _, _, hl0, hlt, ht0, _, hfl, hcr, h => by
    obtain ⟨st', e1, e2, e3, e4⟩ := walk_spec (E := E) t c pre post (o :: mid) f st lis len τ
      (by simp at hfl ⊢; omega) (by simpa using hk)
    simp only [List.cons_append, List.headD_cons] at e1
    simp only [crossAll] at h
    rw [e1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    refine ⟨e2, by simp, rfl, fun j hj1 hj2 => ?_⟩
    rcases hcr j hj1 hj2 with hm | ⟨r, hr, hp⟩
    · exact e3 j (by simp [hm])
    · have hjt : j ≠ t := by omega
      have hjs : j ∉ (o :: mid) ++ [c] := by
        intro m
        have hm' : j ∈ pre ++ o :: mid ++ c :: post := by
          simp at m ⊢; rcases m with m | m | m <;> simp [m]
        rcases hlt j hm' with h' | h'
        · omega
        · obtain ⟨r', hr', hp'⟩ := hk.par j hm'
          rw [hr] at hr'; cases hr'; rw [hp] at hp'; cases hp'
      exact ⟨r, by show st' j = some r; rw [e4 j hjs hjt, hr], hp⟩
  | a :: as, mid, st, lis, len, f, τ, B', len', τ', hk, ht, hf, hl0, hlt, ht0, has, hfl, hcr, h => by
    simp only [crossAll] at h
    obtain ⟨st1, mid', τ1, h1, k1, t1, f1, p1, o1⟩ :=
      crossAt_step mk t o c a len pre mid post st lis τ _ B' len' τ' hk ht hf (has a (by simp)) h
    have hmid : ∀ y ∈ mid, y ∈ mid' := by
      intro y hy
      rcases p1 with p | ⟨rfl, -⟩
      · exact p.mem_iff.mpr (List.mem_cons_of_mem _ hy)
      · exact hy
    have hlen' : mid'.length ≤ mid.length + 1 := by
      rcases p1 with p | ⟨rfl, -⟩
      · simp [p.length_eq]
      · omega
    obtain ⟨r1, r2, r3, r4⟩ := hydrate_cross_unmount mk t o c len0 pre post as mid' st1 lis (len + 1) f
      τ1 B' len' τ' k1 t1 f1 (by omega)
      (by
        intro x hx
        rcases p1 with p | ⟨rfl, -⟩
        · have : x ∈ len :: (pre ++ o :: mid ++ c :: post) := by
            have hperm : (pre ++ o :: mid' ++ c :: post).Perm (len :: (pre ++ o :: mid ++ c :: post)) := by
              have h1 : (pre ++ o :: mid' ++ c :: post) = pre ++ (o :: (mid' ++ c :: post)) := by simp
              have h2 : (pre ++ o :: mid ++ c :: post) = pre ++ (o :: (mid ++ c :: post)) := by simp
              rw [h1, h2]
              exact ((((p.append_right (c :: post)).cons o).trans (List.Perm.swap len o _)).append_left pre).trans
                List.perm_middle
            exact hperm.mem_iff.mp hx
          rcases List.mem_cons.mp this with rfl | hx'
          · exact Or.inr (p.mem_iff.mpr (List.mem_cons_self ..))
          · rcases hlt x hx' with h' | h'
            · exact Or.inl h'
            · exact Or.inr (hmid x h')
        · exact hlt x hx)
      ht0
      (fun a' ha' => by
        rcases List.mem_append.mp (has a' (List.mem_cons_of_mem _ ha')) with m | m
        · exact List.mem_append_left _ (hmid a' m)
        · exact List.mem_append_right _ m)
      (by simp at hfl; omega)
      (by
        intro j hj1 hj2
        by_cases hjl : j = len
        · subst hjl
          rcases p1 with p | ⟨rfl, hr⟩
          · exact Or.inl (p.mem_iff.mpr (List.mem_cons_self ..))
          · exact Or.inr hr
        · have hjt : j ≠ t := by omega
          rcases hcr j hj1 (by omega) with hm | hm
          · exact Or.inl (hmid j hm)
          · exact Or.inr (by rw [o1 j hjl hjt]; exact hm))
      h1
    exact ⟨r1, by rw [r2]; simp; omega, r3, r4⟩


/-- **A node inserted before the opening marker of the root stays after unmount**
    (renderer.server.hydrate and the NOTE after it; sec-annex-d-elements-rext): with the anchor
    of the crossing at the opening marker `o` of the root, outside the range of the root, as in
    the reference bug, the same unmount leaves the node of the crossing among the children of
    the target. So `hydrate_cross_unmount` depends on the position of the anchor: it is not built
    into the model. -/
theorem anchor_before_root_stays (mk : NewKind) (t o c len f : Nat) (pre mid post : List Nat)
    (st : Store Nat V) (lis : List (Reg Nat)) (τ : List (Out V E))
    (hk : Kids st t (pre ++ o :: mid ++ c :: post)) (ht : st.hasType t [.element, .fragment] = true)
    (hf : Fresh st len) (hmk : mk ≠ .fragment) (hfl : mid.length + 1 < f) :
    ∃ st', execRefX (.create mk (.insert t len (some o) (walkRemove f o c))) (st, lis) len τ =
        some ((st', lis), len + 1, none, τ) ∧ Kids st' t (pre ++ len :: post) := by
  obtain ⟨hk1, hlL, hlt⟩ := kids_alloc (mk.kind (V := V)) hk (hf len (Nat.le_refl _))
  have hn : st.alloc len mk.kind len = some ⟨mk.kind, [], none⟩ := by simp [Store.alloc]
  have ht1 : (st.alloc len (mk.kind (V := V))).hasType t [.element, .fragment] = true := by
    simp only [Store.hasType] at ht ⊢; rw [alloc_ne _ _ _ _ hlt.symm]; exact ht
  have hok := okInsertX_cross hk1 ht1 mk.kind hn hlt (L := pre ++ o :: mid ++ c :: post) (a := o) (by simp)
  generalize hst1 : st.alloc len (mk.kind (V := V)) = st1 at hk1 hn ht1 hok
  have hnf : ∀ (r : Rec Nat V), st1 len = some r → r.kind.type ≠ .fragment := by
    intro r hr; rw [hn] at hr; cases hr; cases mk <;> simp_all [NewKind.kind, Kind.type]
  have hon : o ≠ len := fun e => hlL (e ▸ by simp)
  have e : st1.insertX t len (some o) =
      ((st1.upd t fun r => { r with children := insBefore len (some o) r.children }).upd len
        fun r => { r with parent := some t }) := by
    have hk' : (mk.kind (V := V)).type ≠ .fragment := hnf _ hn
    cases mk with
    | fragment => exact absurd rfl hmk
    | _ => simp [Store.insertX, hn, Option.some.injEq, hon, Store.insert, Store.detach, NewKind.kind]
  obtain ⟨rt, hrt, hct⟩ := hk1.self
  have hopre : o ∉ pre := by
    intro m
    exact (List.nodup_append.mp (by simpa using hk1.nodup : (pre ++ (o :: (mid ++ c :: post))).Nodup)).2.2
      o m o (List.mem_cons_self ..) rfl
  have hL : insBefore len (some o) (pre ++ o :: mid ++ c :: post) = (pre ++ [len]) ++ o :: mid ++ c :: post := by
    have : pre ++ o :: mid ++ c :: post = pre ++ (o :: (mid ++ c :: post)) := by simp
    rw [this, insBefore_skip pre _ hopre]
    simp [insBefore]
  have hperm : ((pre ++ [len]) ++ o :: mid ++ c :: post).Perm (len :: (pre ++ o :: mid ++ c :: post)) := by
    have : (pre ++ [len]) ++ o :: mid ++ c :: post = pre ++ (len :: (o :: mid ++ c :: post)) := by simp
    rw [this]
    have : pre ++ o :: mid ++ c :: post = pre ++ (o :: mid ++ c :: post) := by simp
    rw [this]
    exact List.perm_middle
  have other : ∀ z, z ≠ len → z ≠ t → st1.insertX t len (some o) z = st1 z := by
    intro z hzn hzt; rw [e, upd_ne _ _ _ _ hzn, upd_ne _ _ _ _ hzt]
  have hk2 : Kids (st1.insertX t len (some o)) t ((pre ++ [len]) ++ o :: mid ++ c :: post) := by
    refine ⟨⟨{ rt with children := insBefore len (some o) rt.children }, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [e, upd_ne _ _ _ _ hlt.symm, upd_at, hrt]; rfl
    · rw [hct, hL]
    · intro y hy
      rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with rfl | hy'
      · exact ⟨_, by rw [e, upd_at, upd_ne _ _ _ _ hlt, hn]; rfl, rfl⟩
      · have hyn : y ≠ len := fun h => hlL (h ▸ hy')
        have hyt : y ≠ t := fun h => hk1.notin (h ▸ hy')
        rw [other y hyn hyt]; exact hk1.par y hy'
    · exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hlL, hk1.nodup⟩)
    · intro m
      rcases List.mem_cons.mp (hperm.mem_iff.mp m) with h | h
      · exact hlt h.symm
      · exact hk1.notin h
  obtain ⟨st', e1, e2, -, -⟩ := walk_spec (E := E) t c (pre ++ [len]) post (o :: mid) f
    (st1.insertX t len (some o)) lis (len + 1) τ (by simp; omega) (by simpa using hk2)
  simp only [List.cons_append, List.headD_cons] at e1
  refine ⟨st', ?_, by simpa using e2⟩
  simp only [execRefX]
  rw [hst1]
  simp only [hok, ite_true]
  exact e1

/-! ## The anchors of the custom renderer components in the server output -/

section anchors
open SvelteElements.Full SvelteElements.Ext.Hyd
variable (op cl : String)

mutual
/-- The positions, in the server output of a node laid out from position `h`
    (`Hyd.srvN`), of the closing markers of the custom renderer components that are not inside
    an element: the anchors of their crossings at the top level of the root
    (renderer.server.hydrate "at its position"; sec-annex-d-elements-rext). -/
def anchN : SNode → Nat → List Nat
  | .text _, _ => []
  | .el _ _, _ => []
  | .comp true _ _, h => [h + 1]
  | .comp false _ tpl, h => anchL tpl (h + 1)

/-- `anchN` of each node of a list (sec-annex-d-elements-rext). -/
def anchL : List SNode → Nat → List Nat
  | [], _ => []
  | n :: ns, h => anchN n h ++ anchL ns (h + (srvN op cl n).length)
end

theorem srvL_cons (n : SNode) (ns : List SNode) : srvL op cl (n :: ns) = srvN op cl n ++ srvL op cl ns := by
  simp [srvL]

mutual
/-- **The anchors are the closing markers of their components, inside the root**
    (renderer.server.hydrate, sec-hydration-markers; sec-annex-d-elements-rext): each anchor of
    `anchN` is a position of the server output of the node that holds a closing marker. -/
theorem anchN_marker : ∀ (n : SNode) (h : Nat), ∀ a ∈ anchN op cl n h,
    h ≤ a ∧ a < h + (srvN op cl n).length ∧ (srvN op cl n)[a - h]? = some (.comment cl)
  | .text _, _, a, ha => by simp [anchN] at ha
  | .el _ _, _, a, ha => by simp [anchN] at ha
  | .comp true _ _, h, a, ha => by
    simp [anchN] at ha; subst ha
    simp [srvN]
  | .comp false sc tpl, h, a, ha => by
    obtain ⟨h1, h2, h3⟩ := anchL_marker tpl (h + 1) a ha
    have e : srvN op cl (.comp false sc tpl) = .comment op :: (srvL op cl tpl ++ [.comment cl]) := by
      simp [srvN]
    rw [e]
    refine ⟨by omega, by simp; omega, ?_⟩
    have : a - h = (a - (h + 1)) + 1 := by omega
    rw [this, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
    exact h3

/-- `anchN_marker` for a list of nodes (sec-annex-d-elements-rext). -/
theorem anchL_marker : ∀ (ns : List SNode) (h : Nat), ∀ a ∈ anchL op cl ns h,
    h ≤ a ∧ a < h + (srvL op cl ns).length ∧ (srvL op cl ns)[a - h]? = some (.comment cl)
  | [], _, a, ha => by simp [anchL] at ha
  | n :: ns, h, a, ha => by
    rw [srvL_cons]
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨h1, h2, h3⟩ := anchN_marker n h a ha
      refine ⟨h1, by simp; omega, ?_⟩
      rw [List.getElem?_append_left (by omega)]
      exact h3
    · obtain ⟨h1, h2, h3⟩ := anchL_marker ns (h + (srvN op cl n).length) a ha
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [List.getElem?_append_right (by omega)]
      have : a - h - (srvN op cl n).length = a - (h + (srvN op cl n).length) := by omega
      rw [this]; exact h3
end

mutual
theorem anchN_nodup : ∀ (n : SNode) (h : Nat), (anchN op cl n h).Nodup
  | .text _, _ => by simp [anchN]
  | .el _ _, _ => by simp [anchN]
  | .comp true _ _, _ => by simp [anchN]
  | .comp false _ tpl, h => by simpa [anchN] using anchL_nodup tpl (h + 1)

theorem anchL_nodup : ∀ (ns : List SNode) (h : Nat), (anchL op cl ns h).Nodup
  | [], _ => by simp [anchL]
  | n :: ns, h => by
    simp only [anchL]
    refine List.nodup_append.mpr ⟨anchN_nodup n h, anchL_nodup ns _, ?_⟩
    intro a ha b hb e
    subst e
    have h1 := (anchN_marker op cl n h a ha).2.1
    have h2 := (anchL_marker op cl ns _ a hb).1
    omega
end

/-- **Hydration and unmount of a root with custom renderer components, on the store**
    (renderer.server.hydrate, renderer.mount.unmount; sec-annex-d-elements-rext): when the
    children of the target are `pre ++ o :: mid ++ c :: post` and the server's nodes of the root
    template `ns` are the handles `b, b+1, …` (`mid = List.range' b (srvL ns).length`), the
    anchors of the custom renderer components at the top level of the root (`anchL ns b`) are
    closing markers in `mid`, so the crossings, then unmount, leave exactly `pre ++ post`, with
    every node of a crossing detached. -/
theorem hydrate_root_unmount (mk : NewKind) (ns : List SNode) (t o c b len f : Nat)
    (pre post : List Nat) (st : Store Nat V) (lis : List (Reg Nat)) (τ : List (Out V E))
    (B' : XRef V) (len' : Nat) (τ' : List (Out V E))
    (hk : Kids st t (pre ++ o :: List.range' b (srvL op cl ns).length ++ c :: post))
    (ht : st.hasType t [.element, .fragment] = true) (hf : Fresh st len)
    (hlt : ∀ x ∈ pre ++ o :: List.range' b (srvL op cl ns).length ++ c :: post, x < len) (htl : t < len)
    (hfl : (srvL op cl ns).length + (anchL op cl ns b).length + 1 < f)
    (h : execRefX (crossAll mk t (anchL op cl ns b) len (walkRemove f o c)) (st, lis) len τ =
      some (B', len', none, τ')) :
    Kids B'.1 t (pre ++ post) ∧ len' = len + (anchL op cl ns b).length ∧ B'.2 = lis ∧
      ∀ j, len ≤ j → j < len' → ∃ r, B'.1 j = some r ∧ r.parent = none := by
  have hanc : ∀ a ∈ anchL op cl ns b, a ∈ List.range' b (srvL op cl ns).length ++ [c] := by
    intro a ha
    obtain ⟨h1, h2, -⟩ := anchL_marker op cl ns b a ha
    exact List.mem_append_left _ (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  exact hydrate_cross_unmount mk t o c len pre post (anchL op cl ns b) _ st lis len f τ B' len' τ'
    hk ht hf (Nat.le_refl _) (fun x hx => Or.inl (hlt x hx)) htl hanc (by simp; omega)
    (fun j hj1 hj2 => absurd hj2 (by omega)) h

end anchors


/-! ## The teardown of a crossing on the guest side -/

/-- **The teardown removes the content of the crossing** (renderer.cross.teardown, step 14b of
    sec-crossrenderers, renderer.server.hydrate "MUST remove the content of the crossing";
    sec-annex-d-elements-rext): when the container `g` of the guest holds
    `gpre ++ start :: content ++ end :: gpost` (step 10 appended `start` and `end`, step 12
    rendered the content before `end`), removing, with the guest renderer, start, end and every
    node between them leaves `gpre ++ gpost`, detaches start, end and every top-level node of the
    content, and changes no other node. -/
theorem teardown_removes_content (g start en len f : Nat) (gpre content gpost : List Nat)
    (st : Store Nat V) (lis : List (Reg Nat)) (τ : List (Out V E))
    (hk : Kids st g (gpre ++ start :: content ++ en :: gpost)) (hf : content.length + 1 < f) :
    ∃ st', execRefX (walkRemove f start en) (st, lis) len τ = some ((st', lis), len, none, τ) ∧
      Kids st' g (gpre ++ gpost) ∧
      (∀ y ∈ start :: content ++ [en], ∃ r, st' y = some r ∧ r.parent = none) ∧
      ∀ z, z ∉ start :: content ++ [en] → z ≠ g → st' z = st z := by
  obtain ⟨st', e1, e2, e3, e4⟩ := walk_spec (E := E) g en gpre gpost (start :: content) f st lis len τ
    (by simp; omega) (by simpa using hk)
  simp only [List.cons_append, List.headD_cons] at e1
  exact ⟨st', e1, e2, by simpa using e3, by simpa using e4⟩

/-! ## Every renderer that satisfies the contract -/

section lift
variable {S N : Type} [DecidableEq N]

/-- A node of the reference with its children `L` is, in a renderer whose abstraction
    corresponds to it, a node whose children are the nodes of the variables `L`, and a detached
    node of the reference is detached in the renderer (sec-annex-d-elements-rext). -/
theorem corr_kids {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {t : Nat}
    {L : List Nat} (hk : Kids B t L) :
    ∃ nt rA, env[t]? = some nt ∧ A nt = some rA ∧ LRel (Hd env) rA.children L := by
  obtain ⟨rt, hrt, hct⟩ := hk.self
  have hlt : t < env.length := (hc.dom t).mp (by rw [hrt]; simp)
  obtain ⟨nt, hnt⟩ : ∃ nt, env[t]? = some nt := ⟨env[t], by simp [hlt]⟩
  have hr := hc.rel t nt hnt
  rw [hrt] at hr
  cases hA : A nt with
  | none => rw [hA] at hr; cases hr
  | some rA =>
    rw [hA] at hr
    exact ⟨nt, rA, hnt, hA, hct ▸ hr.2.1⟩

theorem corr_detached {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {j : Nat}
    {r : Rec Nat V} (hj : B j = some r) (hp : r.parent = none) :
    ∃ n rA, env[j]? = some n ∧ A n = some rA ∧ rA.parent = none := by
  have hlt : j < env.length := (hc.dom j).mp (by rw [hj]; simp)
  obtain ⟨n, hn⟩ : ∃ n, env[j]? = some n := ⟨env[j], by simp [hlt]⟩
  have hr := hc.rel j n hn
  rw [hj] at hr
  cases hA : A n with
  | none => rw [hA] at hr; cases hr
  | some rA =>
    rw [hA] at hr
    obtain ⟨-, -, hpar⟩ := hr
    rw [hp] at hpar
    refine ⟨n, rA, hn, hA, ?_⟩
    cases h : rA.parent with
    | none => rfl
    | some _ => rw [h] at hpar; cases hpar

/-- **Hydration and unmount with any renderer** (renderer.server.hydrate, renderer.mount.unmount,
    renderer.interface.operations; sec-annex-d-elements-rext): for every host renderer that
    satisfies the contract, from a state that corresponds to the reference store with the target
    `t` and the root as in `hydrate_cross_unmount`, when the reference accepts the outcomes of the
    renderer and no call throws (a renderer may reject a position by throwing from `embed` or
    `host`, renderer.cross.connection-error), the run of the renderer throws nothing, the node of the target has
    exactly the nodes of `pre ++ post` as children, and the node of every crossing is detached. -/
theorem hydrate_cross_unmount_any (R : XRenderer V S N E) (L : XLawful R) (mk : NewKind)
    (t o c f : Nat) (pre mid post as : List Nat) (s : S) (env : List N) (lis : List (Reg Nat))
    (st : Store Nat V) (hs : L.inv s) (hc : XCorr env (L.abs s) (L.labs s) (st, lis))
    (hk : Kids st t (pre ++ o :: mid ++ c :: post)) (ht : st.hasType t [.element, .fragment] = true)
    (hf : Fresh st env.length)
    (hlt : ∀ x ∈ pre ++ o :: mid ++ c :: post, x < env.length) (htl : t < env.length)
    (has : ∀ a ∈ as, a ∈ mid ++ [c]) (hfl : mid.length + as.length + 1 < f)
    (B' : XRef V) (len' : Nat)
    (h : execRefX (crossAll mk t as env.length (walkRemove f o c)) (st, lis) env.length
      (execX R (koOf L) (crossAll mk t as env.length (walkRemove f o c)) s env).tr =
        some (B', len', none, [])) :
    let r := execX R (koOf L) (crossAll mk t as env.length (walkRemove f o c)) s env
    r.stop = none ∧
      (∃ nt rA, r.env[t]? = some nt ∧ L.abs r.st nt = some rA ∧ LRel (Hd r.env) rA.children (pre ++ post)) ∧
      ∀ j, env.length ≤ j → j < len' → ∃ n rA, r.env[j]? = some n ∧ L.abs r.st n = some rA ∧
        rA.parent = none := by
  intro r
  have h' : execRefX (crossAll mk t as env.length (walkRemove f o c)) (st, lis) env.length
      ((execX R (koOf L) (crossAll mk t as env.length (walkRemove f o c)) s env).tr ++ []) =
        some (B', len', none, []) := by rw [List.append_nil]; exact h
  obtain ⟨h1, -, -, h4, -⟩ := x_exec_corr R L _ s env (st, lis) [] B' len' none [] hs hc h'
  obtain ⟨r1, -, -, r4⟩ := hydrate_cross_unmount (E := E) mk t o c env.length pre post as mid st lis
    env.length f _ B' len' [] hk ht hf (Nat.le_refl _) (fun x hx => Or.inl (hlt x hx)) htl has hfl
    (fun j hj1 hj2 => absurd hj2 (by omega)) h
  refine ⟨by simpa using h1, corr_kids h4.corr r1, fun j hj1 hj2 => ?_⟩
  obtain ⟨rj, hrj, hpj⟩ := r4 j hj1 hj2
  exact corr_detached h4.corr hrj hpj

end lift

end SvelteElements.Ext
