/-
  Annex D.12 (SvelteElements): the tree that a derived mount program builds, compared with the
  client model (sec-annex-d-elements-rmount).

  `RendererInt.lean` derives the mount program of an instance of the client model
  (`mountList p (tOfInstL is)`) and proves its listener calls. This file runs it on the reference
  store (`execRefX`) and shows what it builds:

  * `mountList_ref`: on a store whose nodes from `len` on are new (`Fresh`), with a parent `p`
    that is an element or a fragment, the program appends the top-level nodes of the template to
    the children of `p` and leaves every other existing node as it was; each top-level node shows
    the tree of its template node (`aT`: the element names, the attributes as `setAttribute`
    leaves them, the texts and the nesting) (sec-custom-renderer-nodes, renderer.mount.target,
    renderer.tree.elements, renderer.attr.value-as-is).
  * `aT_tOfInst`: the trees of the template derived from an instance are the client model's DOM of
    the instance (`Inst.viewL`), without the markup of `{@html}` tags (which is not rendered
    through a renderer, sec-custom-renderer-static-semantics) and with each element's attributes
    as `setAttribute` leaves them (`setAll`, the attributes themselves when their names are
    distinct, `setAll_nodup`, as `attrsOf_nodup` shows for the attributes that the client model
    computes).
  * `mount_store_render`: end to end, for the instances that `SvelteRender.mount` creates, the
    store shows under `p` the DOM forest that `SvelteRender.render` gives
    (`SvelteRender.mount_view`) in this form.

  * `mount_update_store_render`: the mount program also lays the template out (`Lays`: each node
    of the template at the position the program allocated). When `SvelteRender.update` keeps every
    node (`sameL` of the templates before and after), the derived update program (`updTL`:
    `setText` on kept text nodes, `attrPatch` on kept elements) run after the mount leaves the
    store showing the DOM forest that `SvelteRender.render` gives in the new scope, up to the order
    of attributes (`AEqL`) (renderer.tree.text-update, markup.expression-tag.update,
    attr.runtime.update).

  The listener outcomes are all `ok`; renderers that throw from `addEventListener` are covered by
  `RendererExt*.lean`.
-/
import SvelteElements.RendererInt
import SvelteElements.RendererExtStore
import SvelteRender.Theorems
import SvelteRender.WFProofs

namespace SvelteElements.Ext

open SvelteElements

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {V E : Type}

/-! ## The trees of templates -/

/-- The attributes that `setAttribute`, called for each attribute of a list in order on an element
    without attributes, leaves (sec-custom-renderer-attributes, sec-renderer-objects). -/
def setAll (as : List (String × V)) : List (String × V) := as.foldl (fun l p => setAttr p.1 p.2 l) []

mutual
/-- The tree of a template node (sec-custom-renderer-nodes): a text, or an element with its name,
    the attributes that its `setAttribute` calls leave, and the trees of its children. -/
def aT : TNode V → ATree V
  | .text s => .text s
  | .elem n as _ cs => .elem n (setAll as) (aTL cs)

/-- `aT` of each node. -/
def aTL : List (TNode V) → List (ATree V)
  | [] => []
  | t :: ts => aT t :: aTL ts
end

/-- The number of event attributes of a template node (renderer.event.listener). -/
def evNT : TNode V → Nat
  | .text _ => 0
  | .elem _ _ evs cs => evs.length + evNL cs
where
  /-- `evNT` of a list. -/
  evNL : List (TNode V) → Nat
    | [] => 0
    | t :: ts => evNT t + evNL ts

/-! ## Facts on the store -/

/-- The nodes from `a` to `b` have their children among them (sec-annex-d-elements-rmount): the
    tree shown at such a node uses these nodes only. -/
def Closed (st : Store Nat V) (a b : Nat) : Prop :=
  ∀ x r, a ≤ x → x < b → st x = some r → ∀ c ∈ r.children, a ≤ c ∧ c < b

/-- Node `x` shows the tree `t` for every fuel from some bound on (sec-annex-d-elements-store). -/
def ViewIs (st : Store Nat V) (x : Nat) (t : ATree V) : Prop := ∃ d, ∀ f, d ≤ f → st.view f x = some t

theorem mapM_congr' {α β : Type} (f g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_congr' f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem view_frame (st st' : Store Nat V) (a b : Nat) (hc : Closed st a b)
    (heq : ∀ x, a ≤ x → x < b → st' x = st x) :
    ∀ (f x : Nat), a ≤ x → x < b → st'.view f x = st.view f x
  | 0, _, _, _ => rfl
  | f + 1, x, h1, h2 => by
    simp only [Store.view, heq x h1 h2]
    cases hx : st x with
    | none => rfl
    | some r =>
      have hk := hc x r h1 h2 hx
      have hm : r.children.mapM (st'.view f) = r.children.mapM (st.view f) :=
        mapM_congr' _ _ r.children
          (fun c hcm => view_frame st st' a b hc heq f c (hk c hcm).1 (hk c hcm).2)
      simp only [hm]

theorem viewIs_frame {st st' : Store Nat V} {a b x : Nat} {t : ATree V} (hc : Closed st a b)
    (heq : ∀ y, a ≤ y → y < b → st' y = st y) (h1 : a ≤ x) (h2 : x < b) (h : ViewIs st x t) :
    ViewIs st' x t := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun f hf => by rw [view_frame st st' a b hc heq f x h1 h2]; exact hd f hf⟩

theorem mapM_viewIs (st : Store Nat V) :
    ∀ (cs : List Nat) (ts : List (ATree V)), cs.length = ts.length →
      (∀ (i : Nat) (c : Nat) (t : ATree V), cs[i]? = some c → ts[i]? = some t → ViewIs st c t) →
      ∃ d, ∀ f, d ≤ f → cs.mapM (st.view f) = some ts
  | [], [], _, _ => ⟨0, fun _ _ => rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | c :: cs, t :: ts, hl, h => by
    obtain ⟨d1, h1⟩ := h 0 c t rfl rfl
    obtain ⟨d2, h2⟩ := mapM_viewIs st cs ts (by simpa using hl)
      (fun (i : Nat) (c : Nat) (t : ATree V) hc ht => h (i + 1) c t (by simpa using hc) (by simpa using ht))
    refine ⟨max d1 d2, fun f hf => ?_⟩
    simp [List.mapM_cons, h1 f (by omega), h2 f (by omega)]

theorem rep_add {α : Type} (a : α) (n m : Nat) :
    List.replicate (n + m) a = List.replicate n a ++ List.replicate m a :=
  List.replicate_append_replicate.symm

theorem hasType_of (st : Store Nat V) (x : Nat) (r : Rec Nat V) (h : st x = some r) (ts : List NodeType) :
    st.hasType x ts = ts.contains r.kind.type := by simp [Store.hasType, h]

/-- The record of a node after `insertX p c none`, for a node `c` that is not a fragment and has
    no parent (sec-renderer-objects: `insert` with a null anchor appends). -/
theorem insertX_new (st : Store Nat V) (p c : Nat) (rc : Rec Nat V) (hc : st c = some rc)
    (hk : rc.kind.type ≠ .fragment) (hpar : rc.parent = none) (hpc : c ≠ p) (m : Nat) :
    st.insertX p c none m =
      if m = c then some { rc with parent := some p }
      else if m = p then (st p).map (fun r => { r with children := r.children ++ [c] })
      else st m := by
  have hins : ∀ (l : List Nat), insBefore c none l = l ++ [c] := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [insBefore, ih]
  unfold Store.insertX
  rw [hc]
  simp only
  have hdet : st.detach c = st := by
    unfold Store.detach
    rw [hc]
    cases rc with
    | mk kd chs par => simp at hpar; subst hpar; rfl
  cases hkk : rc.kind with
  | fragment => rw [hkk] at hk; exact absurd rfl hk
  | element n as =>
    simp only [reduceCtorEq, ite_false, Store.insert, hdet, Store.upd]
    by_cases h1 : m = c
    · subst h1; simp [hpc, hc, hkk]
    · by_cases h2 : m = p
      · subst h2; simp [h1, hins]
      · simp [h1, h2]
  | text s =>
    simp only [reduceCtorEq, ite_false, Store.insert, hdet, Store.upd]
    by_cases h1 : m = c
    · subst h1; simp [hpc, hc, hkk]
    · by_cases h2 : m = p
      · subst h2; simp [h1, hins]
      · simp [h1, h2]
  | comment s =>
    simp only [reduceCtorEq, ite_false, Store.insert, hdet, Store.upd]
    by_cases h1 : m = c
    · subst h1; simp [hpc, hc, hkk]
    · by_cases h2 : m = p
      · subst h2; simp [h1, hins]
      · simp [h1, h2]

/-- `setAttribute` for each attribute of a list, on an element without parent
    (sec-custom-renderer-attributes): the element ends with the attributes `setAll` of the list
    appended by `setAttr` to its own, and no other node changes. -/
theorem attrsProg_ref (x : Nat) :
    ∀ (as : List (String × V)) (next : XProg V E) (B : XRef V) (len : Nat) (τ : List (Out V E))
      (name : String) (acc : List (String × V)) (cs : List Nat) (par : Option Nat),
      B.1 x = some ⟨.element name acc, cs, par⟩ →
      ∃ st', execRefX (attrsProg x as next) B len τ = execRefX next (st', B.2) len τ ∧
        st' x = some ⟨.element name (as.foldl (fun l p => setAttr p.1 p.2 l) acc), cs, par⟩ ∧
        ∀ m, m ≠ x → st' m = B.1 m
  | [], next, B, len, τ, name, acc, cs, par, hx => ⟨B.1, rfl, by simpa using hx, fun _ _ => rfl⟩
  | (k, v) :: as, next, B, len, τ, name, acc, cs, par, hx => by
    have ht : B.1.hasType x [.element] = true := by simp [Store.hasType, hx, Kind.type]
    have hx' : (B.1.setAttribute x k v) x = some ⟨.element name (setAttr k v acc), cs, par⟩ := by
      simp [Store.setAttribute, Store.upd, hx, Kind.withAttr]
    obtain ⟨st', h1, h2, h3⟩ := attrsProg_ref x as next (B.1.setAttribute x k v, B.2) len τ name
      (setAttr k v acc) cs par hx'
    refine ⟨st', ?_, by simpa using h2, fun m hm => ?_⟩
    · simp only [attrsProg, execRefX, ht, ite_true]; exact h1
    · rw [h3 m hm]; simp [Store.setAttribute, Store.upd, hm]

/-- `addEventListener` for each event attribute, with every outcome `ok`
    (renderer.event.listener): the listeners are registered and the store does not change. -/
theorem evsProg_ref (x : Nat) :
    ∀ (evs : List (String × Bool × Nat)) (next : XProg V E) (B : XRef V) (len : Nat)
      (τ : List (Out V E)),
      B.1.hasType x [.element] = true →
      ∃ regs, execRefX (evsProg x evs next) B len (List.replicate evs.length .ok ++ τ) =
        execRefX next (B.1, regs) len τ
  | [], next, B, len, τ, _ => ⟨B.2, rfl⟩
  | (t, c, l) :: evs, next, B, len, τ, h => by
    obtain ⟨regs, hr⟩ := evsProg_ref x evs next (B.1, B.2 ++ [(x, t, c, l)]) len τ h
    exact ⟨regs, by simp [evsProg, execRefX, h, List.replicate_succ, hr]⟩

/-! ## The layout of a template on the store -/

mutual
/-- Node `x` lays out the template node `t`, with the nodes of `t` at the positions that the mount
    program allocates (sec-custom-renderer-nodes, sec-annex-d-elements-rmount): a text node with
    the text of `t`, or an element with the name of `t`, the attribute value of each name that the
    `setAttribute` calls of `t` leave (`setAll`, sec-custom-renderer-attributes), and as children
    the top-level nodes of the children of `t` (`topsL`), which lay out those children. This is
    what an update program relies on: it addresses the nodes that the mount program created. -/
def Lays (st : Store Nat V) : Nat → TNode V → Prop
  | x, .text s => ∃ r, st x = some r ∧ r.kind = .text s
  | x, .elem n as _ cs => ∃ r as0, st x = some r ∧ r.kind = .element n as0 ∧
      (∀ j, getAttr j as0 = getAttr j (setAll as)) ∧ r.children = topsL cs (x + 1) ∧
      LaysL st (x + 1) cs
/-- `Lays` for the nodes of a template list, from position `x` (sec-annex-d-elements-rmount). -/
def LaysL (st : Store Nat V) : Nat → List (TNode V) → Prop
  | _, [] => True
  | x, t :: ts => Lays st x t ∧ LaysL st (x + sizeT t) ts
end

mutual
theorem lays_frame {st st' : Store Nat V} : ∀ (t : TNode V) (x : Nat), Lays st x t →
    (∀ y, x ≤ y → y < x + sizeT t → st' y = st y) → Lays st' x t
  | .text s, x, h, heq => by
    simp only [Lays] at h ⊢
    obtain ⟨r, h1, h2⟩ := h
    exact ⟨r, by rw [heq x (Nat.le_refl _) (by simp [sizeT])]; exact h1, h2⟩
  | .elem n as evs cs, x, h, heq => by
    simp only [Lays] at h ⊢
    obtain ⟨r, as0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨r, as0, by rw [heq x (Nat.le_refl _) (by simp [sizeT]; omega)]; exact h1, h2, h3, h4, ?_⟩
    exact laysL_frame cs (x + 1) h5 (fun y h1 h2 => heq y (by omega) (by simp [sizeT]; omega))

theorem laysL_frame {st st' : Store Nat V} : ∀ (ts : List (TNode V)) (x : Nat), LaysL st x ts →
    (∀ y, x ≤ y → y < x + sizeL ts → st' y = st y) → LaysL st' x ts
  | [], _, _, _ => by simp [LaysL]
  | t :: ts, x, h, heq => by
    simp only [LaysL] at h ⊢
    exact ⟨lays_frame t x h.1 (fun y a b => heq y a (by simp [sizeL]; omega)),
      laysL_frame ts _ h.2 (fun y a b => heq y (by omega) (by simp [sizeL]; omega))⟩
end

/-! ## The mount program on the reference store -/

/-- What mounting a template node or list leaves (sec-annex-d-elements-rmount), with parent `p`
    of record `r`, from `len` to `len'`: the children of `p` are extended with `tops`, the nodes
    before `len` other than `p` are unchanged, the nodes from `len'` on are new, the nodes from
    `len` to `len'` are closed, each top-level node shows the tree of its template node and has no
    parent other than `p`. -/
structure Mounted (B B' : Store Nat V) (p len len' : Nat) (r : Rec Nat V) (tops : List Nat)
    (trees : List (ATree V)) : Prop where
  parent : B' p = some { r with children := r.children ++ tops }
  others : ∀ x, x < len → x ≠ p → B' x = B x
  fresh : Fresh B' len'
  closed : Closed B' len len'
  range : ∀ c ∈ tops, len ≤ c ∧ c < len'
  length : tops.length = trees.length
  views : ∀ (i : Nat) (c : Nat) (t : ATree V), tops[i]? = some c → trees[i]? = some t → ViewIs B' c t

mutual
/-- **Mounting a template node** (sec-custom-renderer-nodes, renderer.mount.target): see
    `mountList_ref`. -/
theorem mountNode_ref (p : Nat) : ∀ (t : TNode V) (len : Nat) (k : Nat → XProg V E) (B : XRef V)
    (τ : List (Out V E)) (r : Rec Nat V),
    B.1 p = some r → r.kind.type = .element ∨ r.kind.type = .fragment → p < len → Fresh B.1 len →
    ∃ B', execRefX (mountNode p t len k) B len (List.replicate (evNT t) .ok ++ τ) =
        execRefX (k (len + sizeT t)) B' (len + sizeT t) τ ∧
      Mounted B.1 B'.1 p len (len + sizeT t) r [len] [aT t] ∧ Lays B'.1 len t
  | .text s, len, k, B, τ, r, hp, hpk, hpl, hf => by
    obtain ⟨st1, hS1⟩ : ∃ st1, B.1.alloc len (.text s) = st1 := ⟨_, rfl⟩
    have h1 : st1 len = some ⟨.text s, [], none⟩ := by rw [← hS1]; simp [Store.alloc]
    have hpne : p ≠ len := by omega
    have hp1 : st1 p = some r := by rw [← hS1]; simp [Store.alloc, hpne, hp]
    have hok : st1.okInsertX p len none = true := by
      have htp : st1.hasType p [.element, .fragment] = true := by
        rw [hasType_of _ _ _ hp1]; rcases hpk with h | h <;> rw [h] <;> decide
      have htl : st1.hasType len [.fragment, .element, .text, .comment] = true := by
        rw [hasType_of _ _ _ h1]; simp [Kind.type]
      simp [Store.okInsertX, htp, htl, h1, hpne.symm, Store.fragOK, Store.anchorOK]
    have hst2 := insertX_new st1 p len _ h1 (by simp [Kind.type]) rfl (Ne.symm hpne)
    refine ⟨(st1.insertX p len none, B.2), ?_, ?_, ?_⟩
    · simp only [mountNode, evNT, List.replicate_zero, List.nil_append, execRefX, NewKind.kind, hS1]
      simp [hok, sizeT]
    · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
      · simp only; rw [hst2]; simp [hpne, hp1]
      · intro x hx hxp
        simp only
        rw [hst2]
        have : x ≠ len := by omega
        simp [this, hxp, ← hS1, Store.alloc]
      · intro j hj
        simp only
        rw [hst2]
        have h1' : j ≠ len := by simp [sizeT] at hj; omega
        have h2' : j ≠ p := by simp [sizeT] at hj; omega
        simp [h1', h2', ← hS1, Store.alloc, hf j (by simp [sizeT] at hj; omega)]
      · intro x rx h1x h2x hx c hcm
        have : x = len := by simp [sizeT] at h2x; omega
        subst this
        simp only at hx
        rw [hst2] at hx; simp at hx; subst hx; simp at hcm
      · intro c hc; simp at hc; subst hc; simp [sizeT]
      · intro i c t hc ht
        cases i with
        | succ i => simp at hc
        | zero =>
          simp at hc ht; subst hc; subst ht
          refine ⟨1, fun f hf => ?_⟩
          obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          simp only
          simp [Store.view, hst2, aT]
    · simp only [Lays]
      exact ⟨{ kind := .text s, children := [], parent := some p }, by rw [hst2]; simp, rfl⟩
  | .elem name as evs cs, len, k, B, τ, r, hp, hpk, hpl, hf => by
    obtain ⟨st1, hS1⟩ : ∃ st1, B.1.alloc len (.element name []) = st1 := ⟨_, rfl⟩
    have h1 : st1 len = some ⟨.element name [], [], none⟩ := by rw [← hS1]; simp [Store.alloc]
    have hpne : p ≠ len := by omega
    obtain ⟨st2, ha1, ha2, ha3⟩ := attrsProg_ref (E := E) len as
      (evsProg len evs (mountList len cs (len + 1) (fun len' => .insert p len none (k len'))))
      (st1, B.2) (len + 1) _ name [] [] none h1
    have ht2 : st2.hasType len [.element] = true := by simp [Store.hasType, ha2, Kind.type]
    obtain ⟨regs, hev⟩ := evsProg_ref (E := E) len evs
      (mountList len cs (len + 1) (fun len' => .insert p len none (k len'))) (st2, B.2) (len + 1)
      (List.replicate (evNT.evNL cs) .ok ++ τ) ht2
    have hf2 : Fresh st2 (len + 1) := by
      intro j hj
      rw [ha3 j (by omega)]
      simp [← hS1, Store.alloc, show j ≠ len by omega, hf j (by omega)]
    obtain ⟨B3, hm3, hM, hL3⟩ := mountList_ref len cs (len + 1) (fun len' => .insert p len none (k len'))
      (st2, regs) τ _ ha2 (Or.inl rfl) (by omega) hf2
    -- the state after the children
    have hlen3 : B3.1 len = some ⟨.element name (setAll as), topsL cs (len + 1), none⟩ := by
      have := hM.parent; simpa [setAll] using this
    have hp3 : B3.1 p = some r := by
      rw [hM.others p (by omega) hpne]; simp only; rw [ha3 p hpne]; simp only
      rw [← hS1]; simp [Store.alloc, hpne, hp]
    have hok : B3.1.okInsertX p len none = true := by
      have htp : B3.1.hasType p [.element, .fragment] = true := by
        rw [hasType_of _ _ _ hp3]; rcases hpk with h | h <;> rw [h] <;> decide
      have htl : B3.1.hasType len [.fragment, .element, .text, .comment] = true := by
        rw [hasType_of _ _ _ hlen3]; simp [Kind.type]
      simp [Store.okInsertX, htp, htl, hlen3, hpne.symm, Store.fragOK, Store.anchorOK]
    have hst4 := insertX_new B3.1 p len _ hlen3 (by simp [Kind.type]) rfl (Ne.symm hpne)
    have hsz : len + sizeT (TNode.elem name as evs cs) = len + 1 + sizeL cs := by
      simp [sizeT]; omega
    refine ⟨(B3.1.insertX p len none, B3.2), ?_, ?_, ?_⟩
    · simp only [mountNode, evNT, execRefX, NewKind.kind, hS1]
      rw [rep_add, List.append_assoc, ha1, hev, hm3]
      simp only [execRefX, hok, ite_true, hsz]
    · rw [hsz]
      refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
      · simp only; rw [hst4]; simp [hpne, hp3]
      · intro x hx hxp
        simp only
        rw [hst4]
        have hxl : x ≠ len := by omega
        simp only [hxl, hxp, ite_false]
        rw [hM.others x (by omega) hxl]; simp only; rw [ha3 x hxl]; simp only
        simp [← hS1, Store.alloc, hxl]
      · intro j hj
        simp only
        rw [hst4]
        simp only [show j ≠ len by omega, show j ≠ p by omega, ite_false]
        exact hM.fresh j hj
      · intro x rx h1x h2x hx c hcm
        simp only at hx
        rw [hst4] at hx
        by_cases hxl : x = len
        · subst hxl
          simp at hx; subst hx
          have := hM.range c hcm
          omega
        · have hxp : x ≠ p := by omega
          simp only [hxl, hxp, ite_false] at hx
          have := hM.closed x rx (by omega) h2x hx c hcm
          omega
      · intro c hc; simp at hc; subst hc; omega
      · intro i c t hc ht
        cases i with
        | succ i => simp at hc
        | zero =>
          simp at hc ht; subst hc; subst ht
          -- the children show their trees in the final store
          have hkids : ∀ (i : Nat) (c : Nat) (t : ATree V), (topsL cs (len + 1))[i]? = some c → (aTL cs)[i]? = some t →
              ViewIs (B3.1.insertX p len none) c t := by
            intro i c t hc ht
            have hcr := hM.range c (List.mem_of_getElem? hc)
            refine viewIs_frame hM.closed (fun y h1y h2y => ?_) hcr.1 hcr.2 (hM.views i c t hc ht)
            rw [hst4]
            simp [show y ≠ len by omega, show y ≠ p by omega]
          obtain ⟨d, hd⟩ := mapM_viewIs (B3.1.insertX p len none) (topsL cs (len + 1)) (aTL cs)
            (by rw [hM.length]) hkids
          refine ⟨d + 1, fun f hf => ?_⟩
          obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          have hl4 : (B3.1.insertX p len none) len = some ⟨.element name (setAll as), topsL cs (len + 1), some p⟩ := by
            rw [hst4]; simp
          simp only
          simp [Store.view, hl4, hd f (by omega), aT]
    · have hl4 : (B3.1.insertX p len none) len =
          some ⟨.element name (setAll as), topsL cs (len + 1), some p⟩ := by
        rw [hst4]; simp
      simp only [Lays]
      refine ⟨_, setAll as, hl4, rfl, fun _ => rfl, rfl, ?_⟩
      refine laysL_frame cs (len + 1) hL3 (fun y h1y h2y => ?_)
      rw [hst4]
      simp [show y ≠ len by omega, show y ≠ p by omega]

/-- **Mounting a template** (sec-custom-renderer-nodes, renderer.mount.target,
    renderer.tree.elements, renderer.attr.value-as-is; sec-annex-d-elements-rmount): on the
    reference store, with a parent `p` that is an element or a fragment and only new nodes from
    `len` on, the mount program of a template, with an `ok` outcome for each listener, runs its
    continuation on a store in which the children of `p` are its old children followed by the
    top-level nodes of the template (`topsL`), every other existing node is unchanged, and each
    top-level node shows the tree of its template node. -/
theorem mountList_ref (p : Nat) : ∀ (ts : List (TNode V)) (len : Nat) (k : Nat → XProg V E)
    (B : XRef V) (τ : List (Out V E)) (r : Rec Nat V),
    B.1 p = some r → r.kind.type = .element ∨ r.kind.type = .fragment → p < len → Fresh B.1 len →
    ∃ B', execRefX (mountList p ts len k) B len (List.replicate (evNT.evNL ts) .ok ++ τ) =
        execRefX (k (len + sizeL ts)) B' (len + sizeL ts) τ ∧
      Mounted B.1 B'.1 p len (len + sizeL ts) r (topsL ts len) (aTL ts) ∧ LaysL B'.1 len ts
  | [], len, k, B, τ, r, hp, _, _, hf => by
    refine ⟨B, by simp [mountList, evNT.evNL, sizeL], ?_, by simp [LaysL]⟩
    refine ⟨by simp [topsL, hp], fun _ _ _ => rfl, by simpa [sizeL] using hf, ?_, ?_, rfl, ?_⟩
    · intro x rx h1 h2; simp [sizeL] at h2; omega
    · intro c hc; simp [topsL] at hc
    · intro i c t hc; simp [topsL] at hc
  | t :: ts, len, k, B, τ, r, hp, hpk, hpl, hf => by
    obtain ⟨B1, h1, hM1, hL1⟩ := mountNode_ref p t len (fun len' => mountList p ts len' k) B
      (List.replicate (evNT.evNL ts) .ok ++ τ) r hp hpk hpl hf
    have hp1 := hM1.parent
    obtain ⟨B2, h2, hM2, hL2⟩ := mountList_ref p ts (len + sizeT t) k B1 τ
      { r with children := r.children ++ [len] } hp1 hpk (by omega) hM1.fresh
    refine ⟨B2, ?_, ?_, ?_⟩
    · simp only [mountList, evNT.evNL]
      rw [rep_add, List.append_assoc, h1, h2]
      simp [sizeL, Nat.add_assoc]
    · have hsz : len + sizeL (t :: ts) = len + sizeT t + sizeL ts := by simp [sizeL]; omega
      rw [hsz]
      refine ⟨?_, ?_, hM2.fresh, ?_, ?_, ?_, ?_⟩
      · rw [hM2.parent]; simp [topsL]
      · intro x hx hxp
        rw [hM2.others x (by omega) hxp, hM1.others x hx hxp]
      · intro x rx h1x h2x hx c hcm
        by_cases hlt : x < len + sizeT t
        · have hx1 : B1.1 x = some rx := by rw [← hM2.others x hlt (by omega)]; exact hx
          have := hM1.closed x rx h1x hlt hx1 c hcm
          omega
        · have := hM2.closed x rx (by omega) h2x hx c hcm
          omega
      · intro c hc
        simp only [topsL, List.mem_cons] at hc
        rcases hc with rfl | hc
        · have : 0 < sizeT t := by cases t <;> simp [sizeT] <;> omega
          omega
        · have := hM2.range c hc; omega
      · simp [topsL, aTL, hM2.length]
      · intro i c u hc hu
        cases i with
        | zero =>
          simp [topsL] at hc; simp [aTL] at hu; subst hc; subst hu
          have hv := hM1.views 0 len (aT t) rfl rfl
          have : 0 < sizeT t := by cases t <;> simp [sizeT] <;> omega
          exact viewIs_frame hM1.closed (fun y h1y h2y => hM2.others y h2y (by omega)) (Nat.le_refl _)
            (by omega) hv
        | succ i =>
          simp [topsL] at hc; simp [aTL] at hu
          exact hM2.views i c u hc hu
    · simp only [LaysL]
      refine ⟨lays_frame t len hL1 (fun y h1y h2y => hM2.others y h2y (by omega)), hL2⟩
end

/-! ## The trees of the derived template are the client model's DOM -/

section client
variable {W : Type}

mutual
/-- The tree that a renderer receives for a tree of the client model's DOM
    (sec-custom-renderer-nodes, sec-annex-d-elements-rmount): texts and elements with the
    attributes that their `setAttribute` calls leave; the markup of `{@html}` is left out
    (sec-custom-renderer-static-semantics). -/
def aOfTree : SvelteRender.Tree W → List (ATree String)
  | .text s => [.text s]
  | .raw _ => []
  | .elem _ tag d cs => [.elem tag (setAll d.attrs) (aOfTreeL cs)]

/-- `aOfTree` of each tree, flattened. -/
def aOfTreeL : List (SvelteRender.Tree W) → List (ATree String)
  | [] => []
  | t :: ts => aOfTree t ++ aOfTreeL ts
end

theorem aTL_append (a b : List (TNode String)) : aTL (a ++ b) = aTL a ++ aTL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [aTL, ih]

theorem aOfTreeL_append (a b : List (SvelteRender.Tree W)) :
    aOfTreeL (a ++ b) = aOfTreeL a ++ aOfTreeL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [aOfTreeL, ih]

mutual
/-- **The derived template is the client model's DOM** (sec-custom-renderer-nodes,
    sec-annex-d-elements-rmount): the trees of the template that an instance compiles to are the
    client model's DOM of the instance (`Inst.viewL`), without `{@html}` markup. -/
theorem aT_tOfInst : ∀ (x : SvelteRender.Inst W), aTL (tOfInst x) = aOfTreeL (SvelteRender.Inst.view x)
  | .text _ s => by simp [tOfInst, aTL, aT, SvelteRender.Inst.view, aOfTreeL, aOfTree]
  | .raw _ _ _ => by simp [tOfInst, aTL, SvelteRender.Inst.view, aOfTreeL, aOfTree]
  | .elem _ _ tag d cs => by
    simp [tOfInst, aTL, aT, SvelteRender.Inst.view, aOfTreeL, aOfTree, aT_tOfInstL cs]
  | .none => by simp [tOfInst, aTL, SvelteRender.Inst.view, aOfTreeL]
  | .ifb _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .each items _ fb => by
    simp [tOfInst, SvelteRender.Inst.view, aTL_append, aOfTreeL_append, aT_tOfInstL items,
      aT_tOfInstL fb]
  | .item _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .key _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .await _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .call _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .comp c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .dyn _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]
  | .boundary _ c => by simp [tOfInst, SvelteRender.Inst.view, aT_tOfInstL c]

theorem aT_tOfInstL : ∀ (xs : List (SvelteRender.Inst W)),
    aTL (tOfInstL xs) = aOfTreeL (SvelteRender.Inst.viewL xs)
  | [] => by simp [tOfInstL, aTL, SvelteRender.Inst.viewL, aOfTreeL]
  | x :: xs => by
    simp [tOfInstL, SvelteRender.Inst.viewL, aTL_append, aOfTreeL_append, aT_tOfInst x,
      aT_tOfInstL xs]
end

end client

theorem setAttr_fresh (k : String) (v : V) :
    ∀ (l : List (String × V)), k ∉ l.map (·.1) → setAttr k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (k', v') :: l, h => by
    have hk : k' ≠ k := fun e => h (by simp [e])
    simp only [setAttr, hk, ite_false, List.cons_append]
    rw [setAttr_fresh k v l (fun hm => h (by simp [hm]))]

/-- **With distinct names, the attributes are those of the list** (sec-custom-renderer-attributes):
    `setAttribute` for each attribute of a list with distinct names, in order, leaves exactly that
    list, as `attrsOf_nodup` shows for the attributes that the client model computes. -/
theorem setAll_aux : ∀ (as acc : List (String × V)), (acc.map (·.1) ++ as.map (·.1)).Nodup →
    as.foldl (fun l p => setAttr p.1 p.2 l) acc = acc ++ as
  | [], acc, _ => by simp
  | a :: as, acc, hn => by
    simp only [List.foldl_cons]
    have ha : a.1 ∉ acc.map (·.1) := by
      intro hm
      have := (List.nodup_append.mp hn).2.2
      exact this a.1 hm a.1 (by simp) rfl
    rw [setAttr_fresh a.1 a.2 acc ha, setAll_aux as (acc ++ [(a.1, a.2)]) (by simpa using hn)]
    simp

/-- **With distinct names, the attributes are those of the list** (sec-custom-renderer-attributes):
    `setAttribute` for each attribute of a list with distinct names, in order, leaves exactly that
    list, as `attrsOf_nodup` shows for the attributes that the client model computes. -/
theorem setAll_nodup (as : List (String × V)) (h : (as.map (·.1)).Nodup) : setAll as = as := by
  unfold setAll
  simpa using setAll_aux as [] (by simpa using h)

/-! ## End to end -/

/-- **The store shows the client's render** (sec-custom-renderer-nodes, renderer.mount.target,
    sec-instantiatefragment; sec-annex-d-elements-rmount): for the instances that
    `SvelteRender.mount` creates for a fragment, the derived mount program, run on the reference
    store into a parent `p` with an `ok` outcome for each listener, leaves `p` with its old
    children followed by top-level nodes that show, in order, the DOM forest that
    `SvelteRender.render` gives for the fragment, without `{@html}` markup and with the attributes
    as `setAttribute` leaves them; every other existing node is unchanged. -/
theorem mount_store_render {W : Type} (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (g n : Nat)
    (path : List Nat) (sc : SvelteRender.Scope W) (ns : List SvelteRender.RNode)
    (is : List (SvelteRender.Inst W)) (hm : SvelteRender.mount P C g n path sc ns = .ok is)
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (r : Rec Nat String) (hp : B.1 p = some r) (hpk : r.kind.type = .element ∨ r.kind.type = .fragment)
    (hpl : p < len) (hf : Fresh B.1 len) :
    ∃ (B' : XRef String) (trees : List (SvelteRender.Tree W)),
      SvelteRender.render P C n sc ns = .ok trees ∧
      execRefX (mountList p (tOfInstL is) len k) B len
          (List.replicate (evNT.evNL (tOfInstL is)) .ok ++ τ) =
        execRefX (k (len + sizeL (tOfInstL is))) B' (len + sizeL (tOfInstL is)) τ ∧
      B'.1 p = some { r with children := r.children ++ topsL (tOfInstL is) len } ∧
      (∀ x, x < len → x ≠ p → B'.1 x = B.1 x) ∧
      ∃ d, ∀ f, d ≤ f → (topsL (tOfInstL is) len).mapM (B'.1.view f) = some (aOfTreeL trees) := by
  obtain ⟨B', h1, hM, -⟩ := mountList_ref p (tOfInstL is) len k B τ r hp hpk hpl hf
  have hr : SvelteRender.render P C n sc ns = .ok (SvelteRender.Inst.viewL is) := by
    rw [← SvelteRender.mount_view P C g n path sc ns, hm]; rfl
  refine ⟨B', _, hr, h1, hM.parent, hM.others, ?_⟩
  rw [← aT_tOfInstL is]
  exact mapM_viewIs B'.1 _ _ hM.length hM.views

/-! ## Updates of kept nodes as programs -/

section update

theorem getAttr_append {V : Type} (j : String) : ∀ (l r : List (String × V)),
    getAttr j (l ++ r) = (getAttr j l).or (getAttr j r)
  | [], r => by simp [getAttr]
  | (a, b) :: l, r => by
    by_cases h : a = j
    · simp [getAttr, h]
    · simp [getAttr, h, getAttr_append j l r]

theorem getAttr_foldl {V : Type} (j : String) : ∀ (l acc : List (String × V)),
    getAttr j (l.foldl (fun l p => setAttr p.1 p.2 l) acc) = (getAttr j l.reverse).or (getAttr j acc)
  | [], acc => by simp [getAttr]
  | (k, v) :: l, acc => by
    simp only [List.foldl_cons, List.reverse_cons]
    rw [getAttr_foldl j l (setAttr k v acc), getAttr_append, getAttr_setAttr]
    by_cases h : j = k
    · subst h; cases getAttr j l.reverse <;> simp [getAttr]
    · have h' : ¬ k = j := fun e => h e.symm
      cases getAttr j l.reverse <;> simp [getAttr, h, h']

/-- **The value that `setAttribute` calls leave for a name** (sec-custom-renderer-attributes,
    sec-renderer-objects `getAttribute`): after `setAttribute` for each attribute of a list, in
    order, the value of a name is that of its last occurrence in the list. -/
theorem getAttr_setAll {V : Type} (j : String) (l : List (String × V)) :
    getAttr j (setAll l) = getAttr j l.reverse := by
  simp [setAll, getAttr_foldl, getAttr]

theorem getAttr_none_iff {V : Type} (j : String) :
    ∀ (l : List (String × V)), getAttr j l = none ↔ ∀ p ∈ l, p.1 ≠ j
  | [] => by simp [getAttr]
  | (a, b) :: l => by
    by_cases h : a = j
    · simp [getAttr, h]
    · simp [getAttr, h, getAttr_none_iff j l]

theorem getAttr_isNone_reverse {V : Type} (j : String) (l : List (String × V)) :
    (getAttr j l.reverse).isNone = (getAttr j l).isNone := by
  cases h1 : getAttr j l.reverse with
  | none =>
    have : getAttr j l = none := by
      rw [getAttr_none_iff] at h1 ⊢
      exact fun p hp => h1 p (List.mem_reverse.mpr hp)
    simp [this]
  | some w =>
    cases h2 : getAttr j l with
    | some _ => rfl
    | none =>
      have : getAttr j l.reverse = none := by
        rw [getAttr_none_iff] at h2 ⊢
        exact fun p hp => h2 p (List.mem_reverse.mp hp)
      rw [this] at h1; cases h1

/-- **An attribute update as a program, for any attribute lists** (attr.runtime.update,
    renderer.attr.nullish, sec-custom-renderer-attributes; sec-annex-d-elements-rmount): on the
    reference store, when element `x` shows, for each name, the value of its last occurrence in
    `old`, the program `attrPatch x old new` of [[ref:sec-annex-d-elements-rint]] runs to its
    continuation with `x` showing, for each name, the value of its last occurrence in `new`, the
    value that the `setAttribute` calls of `new` leave on a new element. Unlike `attrPatch_ref`,
    the names of `new` need not be distinct. -/
theorem attrPatch_ref' {E : Type} (x : Nat) (old new : List (String × String)) (next : XProg String E)
    (B : XRef String) (len : Nat) (τ : List (Out String E)) (r : Rec Nat String) (name : String)
    (as : List (String × String)) (hx : B.1 x = some r) (hk : r.kind = .element name as)
    (hold : ∀ j, getAttr j as = getAttr j old.reverse) :
    ∃ as', execRefX (attrPatch x old new next) B len τ =
        execRefX next (B.1.upd x (fun r => { r with kind := .element name as' }), B.2) len τ ∧
      ∀ j, getAttr j as' = getAttr j new.reverse := by
  simp only [attrPatch]
  obtain ⟨as1, h1, h2⟩ := setAttrs_ref x new _ B len τ r name as hx hk
  have hx1 : (B.1.upd x (fun r => { r with kind := .element name as1 })) x =
      some { r with kind := .element name as1 } := by simp [Store.upd, hx]
  obtain ⟨as2, h3, h4⟩ := remsRef x (old.filter (fun p => (getAttr p.1 new).isNone)) next
    (B.1.upd x (fun r => { r with kind := .element name as1 }), B.2) len τ _ name as1 hx1 rfl
  refine ⟨as2, ?_, ?_⟩
  · rw [h1, h3]
    congr 2
    funext m
    simp only [Store.upd]
    split
    · rename_i hm; subst hm; simp [hx]
    · rfl
  · intro j
    rw [h4 j, h2 j, hold j]
    cases hn : getAttr j new.reverse with
    | some w =>
      have hn' : (getAttr j new).isNone = false := by rw [← getAttr_isNone_reverse, hn]; rfl
      have hrem : (old.filter (fun p => (getAttr p.1 new).isNone)).any (fun p => p.1 == j) = false := by
        rw [List.any_eq_false]
        intro p hp he
        rw [List.mem_filter] at hp
        have : p.1 = j := by simpa using he
        rw [this, hn'] at hp
        cases hp.2
      simp [hrem]
    | none =>
      have hn' : (getAttr j new).isNone = true := by rw [← getAttr_isNone_reverse, hn]; rfl
      by_cases hm : ∃ p ∈ old, p.1 = j
      · obtain ⟨p, hp, hpj⟩ := hm
        have : (old.filter (fun p => (getAttr p.1 new).isNone)).any (fun q => q.1 == j) = true := by
          rw [List.any_eq_true]
          exact ⟨p, List.mem_filter.mpr ⟨hp, by rw [hpj]; exact hn'⟩, by simp [hpj]⟩
        simp [this]
      · have ho : getAttr j old.reverse = none := by
          rw [getAttr_none_iff]; intro q hq e; exact hm ⟨q, List.mem_reverse.mp hq, e⟩
        simp [ho]

mutual
/-- Two templates have the same shape (sec-annex-d-elements-rmount): texts at the places of
    texts, and elements of the same name at the places of elements, with children of the same
    shape. The texts and the attributes may differ. When the template of the instance before an
    update and the one after it have the same shape, the update keeps every node of the DOM
    (markup.expression-tag.update, attr.runtime.update), as when no block changes the nodes that
    it shows. -/
def sameT : TNode V → TNode V → Bool
  | .text _, .text _ => true
  | .elem n _ _ cs, .elem n' _ _ cs' => n == n' && sameL cs cs'
  | _, _ => false
/-- `sameT` for lists (sec-annex-d-elements-rmount). -/
def sameL : List (TNode V) → List (TNode V) → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => sameT t t' && sameL ts ts'
  | _, _ => false
end

mutual
theorem sameT_size : ∀ (t t' : TNode V), sameT t t' = true → sizeT t = sizeT t'
  | .text _, .text _, _ => rfl
  | .elem n as evs cs, .elem n' as' evs' cs', h => by
    simp only [sameT, Bool.and_eq_true] at h
    simp [sizeT, sameL_size cs cs' h.2]
  | .text _, .elem _ _ _ _, h => by simp [sameT] at h
  | .elem _ _ _ _, .text _, h => by simp [sameT] at h
theorem sameL_size : ∀ (ts ts' : List (TNode V)), sameL ts ts' = true → sizeL ts = sizeL ts'
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by
    simp only [sameL, Bool.and_eq_true] at h
    simp [sizeL, sameT_size t t' h.1, sameL_size ts ts' h.2]
  | [], _ :: _, h => by simp [sameL] at h
  | _ :: _, [], h => by simp [sameL] at h
end

theorem sameL_tops : ∀ (ts ts' : List (TNode V)) (x : Nat), sameL ts ts' = true → topsL ts x = topsL ts' x
  | [], [], _, _ => rfl
  | t :: ts, t' :: ts', x, h => by
    simp only [sameL, Bool.and_eq_true] at h
    simp [topsL, sameT_size t t' h.1, sameL_tops ts ts' _ h.2]
  | [], _ :: _, _, h => by simp [sameL] at h
  | _ :: _, [], _, h => by simp [sameL] at h

mutual
/-- The update program of a template node laid out at `x`, to the template `t'` of the same shape
    (markup.expression-tag.update, attr.runtime.update, sec-renderer-objects `setText`;
    sec-annex-d-elements-rmount): `setText` with the new text on a text node, and the attribute
    update `attrPatch` of [[ref:sec-annex-d-elements-rint]] followed by the updates of the
    children on an element. No node is created, inserted or removed. -/
def updT {E : Type} : TNode String → TNode String → Nat → XProg String E → XProg String E
  | .text _, .text s', x, k => .setText x s' k
  | .elem _ as _ cs, .elem _ as' _ cs', x, k => attrPatch x as as' (updTL cs cs' (x + 1) k)
  | _, _, _, k => k
/-- `updT` for the nodes of a template list laid out from `x` (sec-annex-d-elements-rmount). -/
def updTL {E : Type} : List (TNode String) → List (TNode String) → Nat → XProg String E → XProg String E
  | t :: ts, t' :: ts', x, k => updT t t' x (updTL ts ts' (x + sizeT t) k)
  | _, _, _, k => k
end

mutual
/-- Trees equal up to the order of attributes (sec-renderer-objects `getAttribute`;
    sec-annex-d-elements-rmount): the same texts, element names and nesting, and for each element
    the same value for each attribute name. -/
def AEq : ATree V → ATree V → Prop
  | .text s, .text s' => s = s'
  | .elem n as cs, .elem n' as' cs' => n = n' ∧ (∀ j, getAttr j as = getAttr j as') ∧ AEqL cs cs'
  | _, _ => False
/-- `AEq` for lists of trees (sec-annex-d-elements-rmount). -/
def AEqL : List (ATree V) → List (ATree V) → Prop
  | [], [] => True
  | a :: as, b :: bs => AEq a b ∧ AEqL as bs
  | _, _ => False
end

mutual
/-- **A laid-out template shows its tree** (sec-annex-d-elements-store, sec-annex-d-elements-rmount):
    the node `x` that lays out `t` shows, for every fuel from some bound on, the tree `aT t` up to
    the order of attributes. -/
theorem lays_view (st : Store Nat V) : ∀ (t : TNode V) (x : Nat), Lays st x t →
    ∃ d, ∀ f, d ≤ f → ∃ a, st.view f x = some a ∧ AEq a (aT t)
  | .text s, x, h => by
    simp only [Lays] at h
    obtain ⟨r, h1, h2⟩ := h
    refine ⟨1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact ⟨.text s, by simp [Store.view, h1, h2], by simp [AEq, aT]⟩
  | .elem n as evs cs, x, h => by
    simp only [Lays] at h
    obtain ⟨r, as0, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨d, hd⟩ := laysL_view st cs (x + 1) h5
    refine ⟨d + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨as', hm, he⟩ := hd f (by omega)
    refine ⟨.elem n as0 as', by simp [Store.view, h1, h2, h4, hm], ?_⟩
    simp only [aT, AEq, true_and]
    exact ⟨h3, he⟩
/-- `lays_view` for the top-level nodes of a template list (sec-annex-d-elements-rmount). -/
theorem laysL_view (st : Store Nat V) : ∀ (ts : List (TNode V)) (x : Nat), LaysL st x ts →
    ∃ d, ∀ f, d ≤ f → ∃ as, (topsL ts x).mapM (st.view f) = some as ∧ AEqL as (aTL ts)
  | [], x, _ => ⟨0, fun f _ => ⟨[], by simp [topsL], by simp [AEqL, aTL]⟩⟩
  | t :: ts, x, h => by
    simp only [LaysL] at h
    obtain ⟨d1, h1⟩ := lays_view st t x h.1
    obtain ⟨d2, h2⟩ := laysL_view st ts _ h.2
    refine ⟨max d1 d2, fun f hf => ?_⟩
    obtain ⟨a, ha1, ha2⟩ := h1 f (by omega)
    obtain ⟨as, hb1, hb2⟩ := h2 f (by omega)
    refine ⟨a :: as, by simp [topsL, List.mapM_cons, ha1, hb1], ?_⟩
    simp only [aTL, AEqL]
    exact ⟨ha2, hb2⟩
end

mutual
/-- **The update of a laid-out node, on the reference store** (markup.expression-tag.update,
    attr.runtime.update, renderer.attr.nullish; sec-annex-d-elements-rmount): when node `x` lays
    out `t` and `t'` has the same shape, the program `updT t t' x` runs to its continuation with
    `x` laying out `t'`, every node outside the range of `t` unchanged, and the listeners
    unchanged. -/
theorem updT_ref {E : Type} : ∀ (t t' : TNode String) (x : Nat) (k : XProg String E) (B : XRef String)
    (len : Nat) (τ : List (Out String E)), sameT t t' = true → Lays B.1 x t →
    ∃ st', execRefX (updT t t' x k) B len τ = execRefX k (st', B.2) len τ ∧ Lays st' x t' ∧
      ∀ y, (y < x ∨ x + sizeT t ≤ y) → st' y = B.1 y
  | .text s, .text s', x, k, B, len, τ, _, hL => by
    simp only [Lays] at hL
    obtain ⟨r, h1, h2⟩ := hL
    have ht : B.1.hasType x [.text] = true := by rw [hasType_of _ _ _ h1, h2]; rfl
    refine ⟨B.1.setText x s', by simp [updT, execRefX, ht], ?_, ?_⟩
    · simp only [Lays]
      exact ⟨{ r with kind := .text s' }, by simp [Store.setText, Store.upd, h1, h2, Kind.withText], rfl⟩
    · intro y hy
      have : y ≠ x := by simp [sizeT] at hy; omega
      simp [Store.setText, Store.upd, this]
  | .elem n as evs cs, .elem n' as' evs' cs', x, k, B, len, τ, hs, hL => by
    simp only [sameT, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨hn, hs⟩ := hs
    subst hn
    simp only [Lays] at hL
    obtain ⟨r, as0, h1, h2, h3, h4, h5⟩ := hL
    obtain ⟨as1, ha1, ha2⟩ := attrPatch_ref' x as as' (updTL cs cs' (x + 1) k) B len τ r n as0 h1 h2
      (fun j => by rw [h3 j, getAttr_setAll])
    have hL1 : LaysL (B.1.upd x (fun r => { r with kind := .element n as1 })) (x + 1) cs :=
      laysL_frame cs (x + 1) h5 (fun y hy _ => by simp [Store.upd, show y ≠ x by omega])
    obtain ⟨st2, hb1, hb2, hb3⟩ := updTL_ref cs cs' (x + 1) k
      (B.1.upd x (fun r => { r with kind := .element n as1 }), B.2) len τ hs hL1
    refine ⟨st2, ?_, ?_, ?_⟩
    · simp only [updT]; rw [ha1, hb1]
    · simp only [Lays]
      have hx2 : st2 x = some { r with kind := .element n as1 } := by
        rw [hb3 x (Or.inl (by omega))]; simp [Store.upd, h1]
      refine ⟨_, as1, hx2, rfl, fun j => by rw [ha2 j, getAttr_setAll], ?_, hb2⟩
      simp [h4, sameL_tops cs cs' (x + 1) hs]
    · intro y hy
      have hy' : y ≠ x := by simp [sizeT] at hy; omega
      rw [hb3 y (by simp [sizeT] at hy; omega)]
      simp [Store.upd, hy']
  | .text _, .elem _ _ _ _, _, _, _, _, _, hs, _ => by simp [sameT] at hs
  | .elem _ _ _ _, .text _, _, _, _, _, _, hs, _ => by simp [sameT] at hs

/-- `updT_ref` for the nodes of a template list laid out from `x` (sec-annex-d-elements-rmount). -/
theorem updTL_ref {E : Type} : ∀ (ts ts' : List (TNode String)) (x : Nat) (k : XProg String E)
    (B : XRef String) (len : Nat) (τ : List (Out String E)), sameL ts ts' = true → LaysL B.1 x ts →
    ∃ st', execRefX (updTL ts ts' x k) B len τ = execRefX k (st', B.2) len τ ∧ LaysL st' x ts' ∧
      ∀ y, (y < x ∨ x + sizeL ts ≤ y) → st' y = B.1 y
  | [], [], x, k, B, len, τ, _, _ => ⟨B.1, by simp [updTL], by simp [LaysL], fun _ _ => rfl⟩
  | t :: ts, t' :: ts', x, k, B, len, τ, hs, hL => by
    simp only [sameL, Bool.and_eq_true] at hs
    simp only [LaysL] at hL
    obtain ⟨st1, h1, h2, h3⟩ := updT_ref t t' x (updTL ts ts' (x + sizeT t) k) B len τ hs.1 hL.1
    have hL2 : LaysL st1 (x + sizeT t) ts := laysL_frame ts _ hL.2 (fun y hy _ => h3 y (Or.inr hy))
    obtain ⟨st2, h4, h5, h6⟩ := updTL_ref ts ts' (x + sizeT t) k (st1, B.2) len τ hs.2 hL2
    have h6' : ∀ y, (y < x + sizeT t ∨ x + sizeT t + sizeL ts ≤ y) → st2 y = st1 y := h6
    have hsz := sameT_size t t' hs.1
    refine ⟨st2, ?_, ?_, ?_⟩
    · simp only [updTL]; rw [h1, h4]
    · simp only [LaysL]
      refine ⟨lays_frame t' x h2 (fun y hy1 hy2 => h6' y (Or.inl (by omega))), ?_⟩
      rw [← hsz]; exact h5
    · intro y hy
      show st2 y = B.1 y
      rw [h6' y (by simp [sizeL] at hy; omega), h3 y (by simp [sizeL] at hy; omega)]
  | [], _ :: _, _, _, _, _, _, hs, _ => by simp [sameL] at hs
  | _ :: _, [], _, _, _, _, _, hs, _ => by simp [sameL] at hs
end

/-- **Mount, then update: the store shows the client's render in the new state**
    (sec-custom-renderer-nodes, renderer.mount.target, renderer.tree.text-update,
    markup.expression-tag.update, attr.runtime.update, renderer.attr.nullish, sec-effects;
    sec-annex-d-elements-rmount): let `SvelteRender.mount` create the instances `is` of a
    fragment in scope `sc₀`, with no boundary showing its `failed` snippet, and let
    `SvelteRender.update` update them to `is'` in a new scope `sc₁`, keeping every node (the
    templates of `is` and `is'` have the same shape, `sameL`). On the reference store, the derived
    mount program of `is` followed by the derived update program from `is` to `is'` (`setText` on
    the kept text nodes, `attrPatch` on the kept elements; no node created or removed) leaves `p`
    with its old children followed by the top-level nodes of the mount, every other existing node
    unchanged, and the top-level nodes showing, in order and up to the order of attributes, the
    DOM forest that `SvelteRender.render` gives for the fragment in `sc₁`. -/
theorem mount_update_store_render {W : Type} (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
    (g₀ g₁ n : Nat) (path : List Nat) (sc₀ sc₁ : SvelteRender.Scope W) (ns : List SvelteRender.RNode)
    (is is' : List (SvelteRender.Inst W))
    (hm : SvelteRender.mount P C g₀ n path sc₀ ns = .ok is) (hh : SvelteRender.Inst.healthyL is = true)
    (hu : SvelteRender.update P C g₁ n path sc₁ ns is = .ok is')
    (hs : sameL (tOfInstL is) (tOfInstL is') = true)
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (r : Rec Nat String) (hp : B.1 p = some r) (hpk : r.kind.type = .element ∨ r.kind.type = .fragment)
    (hpl : p < len) (hf : Fresh B.1 len) :
    ∃ (B' : XRef String) (trees : List (SvelteRender.Tree W)),
      SvelteRender.render P C n sc₁ ns = .ok trees ∧
      execRefX (mountList p (tOfInstL is) len
          (fun len' => updTL (tOfInstL is) (tOfInstL is') len (k len'))) B len
          (List.replicate (evNT.evNL (tOfInstL is)) .ok ++ τ) =
        execRefX (k (len + sizeL (tOfInstL is))) B' (len + sizeL (tOfInstL is)) τ ∧
      B'.1 p = some { r with children := r.children ++ topsL (tOfInstL is') len } ∧
      (∀ x, x < len → x ≠ p → B'.1 x = B.1 x) ∧
      ∃ d, ∀ f, d ≤ f → ∃ ts, (topsL (tOfInstL is') len).mapM (B'.1.view f) = some ts ∧
        AEqL ts (aOfTreeL trees) := by
  obtain ⟨B1, h1, hM, hL⟩ := mountList_ref p (tOfInstL is) len
    (fun len' => updTL (tOfInstL is) (tOfInstL is') len (k len')) B τ r hp hpk hpl hf
  obtain ⟨st2, h2, hL2, hfr⟩ := updTL_ref (tOfInstL is) (tOfInstL is') len
    (k (len + sizeL (tOfInstL is))) B1 (len + sizeL (tOfInstL is)) τ hs hL
  have hr : SvelteRender.render P C n sc₁ ns = .ok (SvelteRender.Inst.viewL is') := by
    rw [← SvelteRender.update_after_mount P C g₀ g₁ n path sc₀ sc₁ ns is hm hh, hu]; rfl
  refine ⟨(st2, B1.2), _, hr, by rw [h1]; exact h2, ?_, ?_, ?_⟩
  · show st2 p = _
    rw [hfr p (Or.inl hpl), hM.parent, sameL_tops _ _ len hs]
  · intro x hx hxp
    show st2 x = _
    rw [hfr x (Or.inl hx), hM.others x hx hxp]
  · rw [← aT_tOfInstL is']
    exact laysL_view st2 _ len hL2

end update

end SvelteElements.Ext
