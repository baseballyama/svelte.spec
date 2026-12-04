/-
  Annex D.12 (SvelteElements): runs of the client model as renderer programs
  (sec-annex-d-elements-rblocks). The program of a run is the mount program of the first instances
  followed by the update program of each update (`runProg`). `Inv` is the invariant of the
  store along it; `run_store` proves that it holds after every step, and `run_update_store_render`
  connects it with `SvelteRender.render` through `SvelteRender.reach_view`.
-/
import SvelteElements.RendererBlocksProofs

namespace SvelteElements.Ext.Blk

open SvelteElements SvelteElements.Ext

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## A laid-out template shows its trees -/

mutual
/-- **A laid-out node shows its tree** (sec-annex-d-elements-store; sec-annex-d-elements-rblocks):
    `lays_view` for `LaysP`. -/
theorem laysP_view (st : Store Nat String) (par : Nat) : ∀ (t : PN), LaysP st par t →
    ∃ d, ∀ f, d ≤ f → ∃ a, st.view f t.pos = some a ∧ AEq a (aT (strip (iOf t)))
  | .text _ x s, h => by
    simp only [LaysP] at h
    obtain ⟨r, h1, h2, _⟩ := h
    refine ⟨1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact ⟨.text s, by simp [PN.pos, Store.view, h1, h2], by simp [AEq, aT, iOf, strip]⟩
  | .elem _ x n as _ cs, h => by
    simp only [LaysP] at h
    obtain ⟨r, as0, h1, h2, h3, h4, _, h6⟩ := h
    obtain ⟨d, hd⟩ := laysPL_view st x cs h6
    refine ⟨d + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨as', hm, he⟩ := hd f (by omega)
    refine ⟨.elem n as0 as', by simp [PN.pos, Store.view, h1, h2, h4, hm], ?_⟩
    simp only [iOf, strip, aT, AEq, true_and]
    exact ⟨h3, he⟩
/-- `laysP_view` for the nodes of a list (sec-annex-d-elements-rblocks). -/
theorem laysPL_view (st : Store Nat String) (par : Nat) : ∀ (ts : List PN), LaysPL st par ts →
    ∃ d, ∀ f, d ≤ f → ∃ as, (ts.map PN.pos).mapM (st.view f) = some as ∧ AEqL as (aTL (stripL (iOfL ts)))
  | [], _ => ⟨0, fun f _ => ⟨[], by simp, by simp [AEqL, aTL, iOfL, stripL]⟩⟩
  | t :: ts, h => by
    simp only [LaysPL] at h
    obtain ⟨d1, h1⟩ := laysP_view st par t h.1
    obtain ⟨d2, h2⟩ := laysPL_view st par ts h.2
    refine ⟨max d1 d2, fun f hf => ?_⟩
    obtain ⟨a, ha1, ha2⟩ := h1 f (by omega)
    obtain ⟨as, hb1, hb2⟩ := h2 f (by omega)
    refine ⟨a :: as, by simp [List.mapM_cons, ha1, hb1], ?_⟩
    simp only [iOfL, stripL, aTL, AEqL]
    exact ⟨ha2, hb2⟩
end

/-! ## The invariant of the store -/

/-- **The invariant of the store along a run** (sec-renderer-objects, sec-custom-renderer-nodes;
    sec-annex-d-elements-rblocks): the target `p` has its children `pre` from before the run
    followed by the top-level store nodes of the layout `pns`, which the store lays out under `p`
    with distinct store nodes, all created by the run (from `base` on), below `len`, from which on
    the store is empty. -/
structure Inv (st : Store Nat String) (p : Nat) (rp : Rec Nat String) (pre : List Nat) (base len : Nat)
    (pns : List PN) : Prop where
  parent : st p = some { rp with children := pre ++ pns.map PN.pos }
  kind : rp.kind.type = .element ∨ rp.kind.type = .fragment
  lays : LaysPL st p pns
  nodup : (posL pns).Nodup
  p_lt : p < base
  pre_nodup : pre.Nodup
  pre_lt : ∀ c ∈ pre, c < base
  ge : ∀ y ∈ posL pns, base ≤ y
  lt : ∀ y ∈ posL pns, y < len
  base_le : base ≤ len
  fresh : Fresh st len

variable {E : Type}

/-- **The mount program establishes the invariant** (renderer.mount.target,
    sec-custom-renderer-nodes; sec-annex-d-elements-rblocks). -/
theorem inv_mount (p : Nat) (first : List INode) (len : Nat) (k : Nat → XProg String E) (B : XRef String)
    (τ : List (Out String E)) (rp : Rec Nat String) (pre : List Nat)
    (hp : B.1 p = some { rp with children := pre }) (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ B', execRefX (mountList p (stripL first) len k) B len
        (List.replicate (evNT.evNL (stripL first)) .ok ++ τ) =
        execRefX (k (len + sizeL (stripL first))) B' (len + sizeL (stripL first)) τ ∧
      Inv B'.1 p rp pre len (len + sizeL (stripL first)) (pnOfL first len) ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) := by
  obtain ⟨B', h1, h2, h3, h4, h5⟩ := mountPL_ref p first len k B τ _ hp hk hpl hf
  refine ⟨B', h1, ⟨by simpa using h2, hk, h5, nodup_posL_pnOfL first len, hpl, hpre, hprel,
    fun y hy => (posL_pnOfL first len y hy).1, fun y hy => (posL_pnOfL first len y hy).2,
    by omega, h4⟩, h3⟩

/-- **An update program keeps the invariant** (sec-custom-renderer-nodes, sec-renderer-objects,
    if.update.switch, key.change, each.keyed.insert, each.keyed.move, each.keyed.remove;
    sec-annex-d-elements-rblocks): from a store with the invariant for the layout `pns`, the update
    program to any new template `news` runs to its continuation with the invariant for the new
    layout, which shows `news`; every node created before the run other than `p` is unchanged;
    and each node of the new layout is a node of `pns` with the same identity, at the same store
    node, or a node created by this update. -/
theorem inv_upd (p : Nat) (pns : List PN) (news : List INode) (base len : Nat) (k : Nat → XProg String E)
    (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String) (pre : List Nat)
    (hI : Inv B.1 p rp pre base len pns) :
    ∃ B', execRefX (updL p pns news len k) B len (List.replicate (evL pns news) .ok ++ τ) =
        execRefX (k (resL pns news len).2) B' (resL pns news len).2 τ ∧
      Inv B'.1 p rp pre base (resL pns news len).2 (resL pns news len).1 ∧
      iOfL (resL pns news len).1 = news ∧
      (∀ y, y < base → y ≠ p → B'.1 y = B.1 y) ∧
      (∀ q ∈ idPosL (resL pns news len).1, q ∈ idPosL pns ∨ len ≤ q.2) := by
  have hmap : (pns.map PN.pos).Nodup := (map_pos_sublist pns).nodup hI.nodup
  have hpn : p ∉ posL pns := fun h => by have := hI.ge p h; have := hI.p_lt; omega
  have hnd : (pre ++ pns.map PN.pos ++ []).Nodup := by
    rw [List.append_nil]
    refine List.nodup_append.mpr ⟨hI.pre_nodup, hmap, ?_⟩
    intro a ha b hb e; subst e
    have := hI.pre_lt a ha
    have := hI.ge a (map_pos_sub pns a hb)
    omega
  obtain ⟨B', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := updL_ref news p pns len k B τ
    { rp with children := pre ++ pns.map PN.pos } pre [] hI.parent hI.kind (by simp) (by simpa using hnd)
    (by
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · have := hI.pre_lt c hc; have := hI.base_le; omega
      · exact hI.lt c (map_pos_sub pns c hc))
    hI.lays hI.nodup hpn (by have := hI.p_lt; have := hI.base_le; omega) hI.lt hI.fresh
  refine ⟨B', h1, ⟨by simpa using h2, hI.kind, h3, h8, hI.p_lt, hI.pre_nodup, hI.pre_lt, ?_, ?_,
    by have := hI.base_le; omega, h5⟩, h9, ?_, h10⟩
  · intro y hy
    rcases h7 y hy with h | h
    · exact hI.ge y h
    · have := hI.base_le; omega
  · intro y hy
    rcases h7 y hy with h | h
    · have := hI.lt y h; omega
    · exact h.2
  · intro y hy hyp
    exact h4 y (by have := hI.base_le; omega) hyp (fun hm => by have := hI.ge y hm; omega)

/-- **A store with the invariant shows the template of its layout** (sec-annex-d-elements-store;
    sec-annex-d-elements-rblocks). -/
theorem inv_view (st : Store Nat String) (p : Nat) (rp : Rec Nat String) (pre : List Nat) (base len : Nat)
    (pns : List PN) (hI : Inv st p rp pre base len pns) :
    ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (st.view f) = some ts ∧ AEqL ts (aTL (stripL (iOfL pns))) :=
  laysPL_view st p pns hI.lays

/-! ## The program of a run -/

/-- The last element of `d :: l` (sec-annex-d-elements-rblocks). -/
def lastOr {α : Type} : α → List α → α
  | d, [] => d
  | _, x :: xs => lastOr x xs

theorem lastOr_append_singleton {α : Type} : ∀ (d : α) (l : List α) (x : α), lastOr d (l ++ [x]) = x
  | _, [], _ => rfl
  | _, y :: l, x => lastOr_append_singleton y l x

theorem lastOr_map {α β : Type} (f : α → β) : ∀ (d : α) (l : List α), lastOr (f d) (l.map f) = f (lastOr d l)
  | _, [] => rfl
  | _, y :: l => lastOr_map f y l

/-- The update programs of a sequence of templates, each from the layout that the previous one
    left (sec-annex-d-elements-rblocks). -/
def updChain (p : Nat) : List PN → List (List INode) → Nat → (Nat → XProg String E) → XProg String E
  | _, [], len, k => k len
  | pns, news :: rest, len, k => updL p pns news len (fun len' => updChain p (resL pns news len).1 rest len' k)

/-- The layout and the number of variables after `updChain` (sec-annex-d-elements-rblocks). -/
def resChain : List PN → List (List INode) → Nat → List PN × Nat
  | pns, [], len => (pns, len)
  | pns, news :: rest, len => resChain (resL pns news len).1 rest (resL pns news len).2

/-- The number of listeners that `updChain` adds (sec-annex-d-elements-rblocks). -/
def evChain : List PN → List (List INode) → Nat → Nat
  | _, [], _ => 0
  | pns, news :: rest, len => evL pns news + evChain (resL pns news len).1 rest (resL pns news len).2

/-- **The program of a run** (renderer.mount.target, sec-custom-renderer-nodes, sec-effects;
    sec-annex-d-elements-rblocks): the mount program of the first template, then the update
    program of each following template. -/
def runProg (p : Nat) (first : List INode) (rest : List (List INode)) (len : Nat) (k : Nat → XProg String E) :
    XProg String E :=
  mountList p (stripL first) len (fun len' => updChain p (pnOfL first len) rest len' k)

/-- The number of listeners that `runProg` adds (sec-annex-d-elements-rblocks). -/
def evRun (first : List INode) (rest : List (List INode)) (len : Nat) : Nat :=
  evNT.evNL (stripL first) + evChain (pnOfL first len) rest (len + sizeL (stripL first))

theorem chain_ref (p : Nat) : ∀ (rest : List (List INode)) (pns : List PN) (base len : Nat)
    (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String)
    (pre : List Nat), Inv B.1 p rp pre base len pns →
    ∃ B', execRefX (updChain p pns rest len k) B len (List.replicate (evChain pns rest len) .ok ++ τ) =
        execRefX (k (resChain pns rest len).2) B' (resChain pns rest len).2 τ ∧
      Inv B'.1 p rp pre base (resChain pns rest len).2 (resChain pns rest len).1 ∧
      iOfL (resChain pns rest len).1 = lastOr (iOfL pns) rest ∧
      (∀ y, y < base → y ≠ p → B'.1 y = B.1 y)
  | [], pns, base, len, k, B, τ, rp, pre, hI => ⟨B, by simp [updChain, evChain, resChain], hI, by simp [resChain, lastOr],
      fun _ _ _ => rfl⟩
  | news :: rest, pns, base, len, k, B, τ, rp, pre, hI => by
    obtain ⟨B1, h1, h2, h3, h4, _⟩ := inv_upd p pns news base len
      (fun len' => updChain p (resL pns news len).1 rest len' k) B
      (List.replicate (evChain (resL pns news len).1 rest (resL pns news len).2) .ok ++ τ) rp pre hI
    obtain ⟨B2, g1, g2, g3, g4⟩ := chain_ref p rest (resL pns news len).1 base (resL pns news len).2 k B1 τ rp
      pre h2
    refine ⟨B2, ?_, g2, ?_, fun y hy hyp => by rw [g4 y hy hyp, h4 y hy hyp]⟩
    · simp only [updChain, evChain]
      rw [rep_add, List.append_assoc, h1]
      exact g1
    · rw [show resChain pns (news :: rest) len = resChain (resL pns news len).1 rest (resL pns news len).2 from rfl,
        g3, h3]
      rfl

/-- **The store along a run of programs** (renderer.mount.target, sec-custom-renderer-nodes,
    sec-renderer-objects, renderer.tree.text-update, if.update.switch, key.change,
    each.keyed.insert, each.keyed.move, each.keyed.remove; sec-annex-d-elements-rblocks): on the
    reference store, with a target `p` that is an element or a fragment with the children `pre`
    and only new nodes from `len`, the program of a run from the template `first` through the
    templates `rest` runs to its continuation with the target having `pre` followed by the
    top-level nodes of the last layout, every node that existed before (other than `p`)
    unchanged, and the top-level nodes showing the last template, up to the order of
    attributes. -/
theorem run_store (p : Nat) (first : List INode) (rest : List (List INode)) (len : Nat)
    (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String)
    (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (B' : XRef String) (len' : Nat) (pns : List PN), execRefX (runProg p first rest len k) B len
        (List.replicate (evRun first rest len) .ok ++ τ) = execRefX (k len') B' len' τ ∧
      Inv B'.1 p rp pre len len' pns ∧
      iOfL pns = lastOr first rest ∧
      B'.1 p = some { rp with children := pre ++ pns.map PN.pos } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧
      ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (B'.1.view f) = some ts ∧
        AEqL ts (aTL (stripL (lastOr first rest))) := by
  obtain ⟨B1, h1, h2, h3⟩ := inv_mount p first len
    (fun len' => updChain p (pnOfL first len) rest len' k) B
    (List.replicate (evChain (pnOfL first len) rest (len + sizeL (stripL first))) .ok ++ τ) rp pre hp hk hpl
    hpre hprel hf
  obtain ⟨B2, g1, g2, g3, g4⟩ := chain_ref p rest (pnOfL first len) len (len + sizeL (stripL first)) k B1 τ rp
    pre h2
  rw [iOfL_pnOfL] at g3
  refine ⟨B2, _, _, ?_, g2, g3, g2.parent, fun y hy hyp => by rw [g4 y hy hyp, h3 y hy hyp], ?_⟩
  · simp only [runProg, evRun]
    rw [rep_add, List.append_assoc, h1]
    exact g1
  · rw [← g3]; exact inv_view _ p rp pre _ _ _ g2

/-! ## Runs of the client model -/

section client
variable {W : Type}

/-- A run of the client model (sec-annex-d-render-semantics; sec-annex-d-elements-rblocks): a
    mount of generation `g`, then updates with increasing generations, as `SvelteRender.Reach`,
    with the instances of each step: `CRun g first ups cur` when the mount created `first`, the
    updates created `ups` in order, and `cur` is the last of them (or `first`). -/
inductive CRun (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat) (path : List Nat)
    (ns : List SvelteRender.RNode) :
    Nat → List (SvelteRender.Inst W) → List (List (SvelteRender.Inst W)) → List (SvelteRender.Inst W) → Prop
  | mount {g : Nat} {sc : SvelteRender.Scope W} {is : List (SvelteRender.Inst W)} :
      SvelteRender.mount P C g n path sc ns = .ok is → CRun P C n path ns g is [] is
  | update {g g' : Nat} {sc : SvelteRender.Scope W} {first cur cur' : List (SvelteRender.Inst W)}
      {ups : List (List (SvelteRender.Inst W))} :
      CRun P C n path ns g first ups cur → g < g' →
      SvelteRender.update P C g' n path sc ns cur = .ok cur' → CRun P C n path ns g' first (ups ++ [cur']) cur'

theorem cRun_reach {P : SvelteRender.Prog} {C : SvelteRender.RCtx W} {n : Nat} {path : List Nat}
    {ns : List SvelteRender.RNode} {g : Nat} {first cur : List (SvelteRender.Inst W)}
    {ups : List (List (SvelteRender.Inst W))} (h : CRun P C n path ns g first ups cur) :
    SvelteRender.Reach P C n path ns g cur := by
  induction h with
  | mount hm => exact .mount hm
  | update _ hlt hu ih => exact .update ih hlt hu

theorem cRun_last {P : SvelteRender.Prog} {C : SvelteRender.RCtx W} {n : Nat} {path : List Nat}
    {ns : List SvelteRender.RNode} {g : Nat} {first cur : List (SvelteRender.Inst W)}
    {ups : List (List (SvelteRender.Inst W))} (h : CRun P C n path ns g first ups cur) :
    lastOr first ups = cur := by
  induction h with
  | mount _ => rfl
  | update _ _ _ _ => exact lastOr_append_singleton _ _ _

/-- **The store of a run of the client model shows the client model's DOM**
    (renderer.mount.target, sec-custom-renderer-nodes, renderer.tree.elements,
    renderer.tree.text, renderer.tree.text-update, attr.runtime.update, renderer.attr.nullish,
    if.update.switch, key.change, each.keyed.insert, each.keyed.move, each.keyed.remove,
    svelte-element.tag-change, sec-effects; sec-annex-d-elements-rblocks): for every run of the
    client model, the program derived from its instances (`runProg` of `iOfInstL` of each step)
    runs on the reference store with the top-level nodes of the target showing, up to the order of
    attributes, the client model's DOM of the last instances. -/
theorem run_client_store (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat) (path : List Nat)
    (ns : List SvelteRender.RNode) (g : Nat) (first cur : List (SvelteRender.Inst W))
    (ups : List (List (SvelteRender.Inst W))) (hr : CRun P C n path ns g first ups cur)
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (B' : XRef String) (len' : Nat) (pns : List PN),
      execRefX (runProg p (iOfInstL first) (ups.map iOfInstL) len k) B len
        (List.replicate (evRun (iOfInstL first) (ups.map iOfInstL) len) .ok ++ τ) = execRefX (k len') B' len' τ ∧
      iOfL pns = iOfInstL cur ∧
      B'.1 p = some { rp with children := pre ++ pns.map PN.pos } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧
      ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (B'.1.view f) = some ts ∧
        AEqL ts (aOfTreeL (SvelteRender.Inst.viewL cur)) := by
  obtain ⟨B', len', pns, h1, _, h3, h4, h5, h6⟩ :=
    run_store p (iOfInstL first) (ups.map iOfInstL) len k B τ rp pre hp hk hpl hpre hprel hf
  have hl : lastOr (iOfInstL first) (ups.map iOfInstL) = iOfInstL cur := by
    rw [lastOr_map, cRun_last hr]
  refine ⟨B', len', pns, h1, by rw [h3, hl], h4, h5, ?_⟩
  rw [← aT_tOfInstL, ← stripL_iOfInstL, ← hl]
  exact h6

/-- **The store after an update of a run is `render` in the new scope**
    (sec-effects, sec-term-flush, renderer.mount.target, sec-custom-renderer-nodes,
    renderer.tree.text-update, if.update.switch, key.change, each.keyed.insert, each.keyed.move,
    each.keyed.remove; sec-annex-d-elements-rblocks): for every run of the client model whose last
    instances `cur` show no `failed` snippet, and an update of a greater generation in a scope
    `sc`, the program derived from the run followed by that update leaves the top-level nodes of
    the target showing, up to the order of attributes, the DOM forest that `SvelteRender.render`
    gives in `sc`. Blocks may switch branches, change keys, and add, move or remove items: the
    update program creates, moves and removes nodes. -/
theorem run_update_store_render (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat)
    (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat) (first cur cur' : List (SvelteRender.Inst W))
    (ups : List (List (SvelteRender.Inst W))) (hr : CRun P C n path ns g first ups cur)
    (hh : SvelteRender.Inst.healthyL cur = true) (hlt : g < g') (sc : SvelteRender.Scope W)
    (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (B' : XRef String) (len' : Nat) (pns : List PN) (trees : List (SvelteRender.Tree W)),
      SvelteRender.render P C n sc ns = .ok trees ∧
      execRefX (runProg p (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len k) B len
        (List.replicate (evRun (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len) .ok ++ τ) =
          execRefX (k len') B' len' τ ∧
      B'.1 p = some { rp with children := pre ++ pns.map PN.pos } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧
      ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (B'.1.view f) = some ts ∧ AEqL ts (aOfTreeL trees) := by
  have hr' : CRun P C n path ns g' first (ups ++ [cur']) cur' := .update hr hlt hu
  have hv := SvelteRender.reach_view P C (cRun_reach hr) hh g' sc
  rw [hu] at hv
  obtain ⟨B', len', pns, h1, _, h3, h4, h5⟩ :=
    run_client_store P C n path ns g' first cur' (ups ++ [cur']) hr' p len k B τ rp pre hp hk hpl hpre hprel hf
  exact ⟨B', len', pns, _, hv.symm, h1, h3, h4, h5⟩

end client

/-! ## Identities -/

mutual
/-- The identities of a template node and of its descendants (sec-annex-d-elements-rblocks). -/
def idsI : INode → List SvelteRender.NodeId
  | .text id _ => [id]
  | .elem id _ _ _ cs => id :: idsIL cs
/-- `idsI` of each node (sec-annex-d-elements-rblocks). -/
def idsIL : List INode → List SvelteRender.NodeId
  | [] => []
  | t :: ts => idsI t ++ idsIL ts
end

theorem idsIL_append (a b : List INode) : idsIL (a ++ b) = idsIL a ++ idsIL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [idsIL, ih]

mutual
theorem idPosT_fst : ∀ (t : PN), (idPosT t).map Prod.fst = idsI (iOf t)
  | .text _ _ _ => rfl
  | .elem _ _ _ _ _ cs => by simp [idPosT, iOf, idsI, idPosL_fst cs]
theorem idPosL_fst : ∀ (ts : List PN), (idPosL ts).map Prod.fst = idsIL (iOfL ts)
  | [] => rfl
  | t :: ts => by simp [idPosL, iOfL, idsIL, idPosT_fst t, idPosL_fst ts]
end

mutual
theorem idPosT_pos : ∀ (t : PN) (q : SvelteRender.NodeId × Nat), q ∈ idPosT t → q.2 ∈ posT t
  | .text _ _ _, q, h => by simp [idPosT] at h; simp [posT, h]
  | .elem _ _ _ _ _ cs, q, h => by
    simp only [idPosT, List.mem_cons] at h
    simp only [posT, List.mem_cons]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (idPosL_pos cs q h)
theorem idPosL_pos : ∀ (ts : List PN) (q : SvelteRender.NodeId × Nat), q ∈ idPosL ts → q.2 ∈ posL ts
  | [], q, h => by simp [idPosL] at h
  | t :: ts, q, h => by
    simp only [idPosL, List.mem_append] at h
    simp only [posL, List.mem_append]
    exact h.imp (idPosT_pos t q) (idPosL_pos ts q)
end

mutual
theorem laysP_exists {st : Store Nat String} {par : Nat} : ∀ (t : PN), LaysP st par t →
    ∀ y ∈ posT t, ∃ r, st y = some r
  | .text _ x _, h, y, hy => by
    simp [posT] at hy; subst hy; obtain ⟨r, h1, _⟩ := h; exact ⟨r, h1⟩
  | .elem _ x _ _ _ cs, h, y, hy => by
    obtain ⟨r, _, h1, _, _, _, _, h6⟩ := h
    simp only [posT, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨r, h1⟩
    · exact laysPL_exists cs h6 y hy
theorem laysPL_exists {st : Store Nat String} {par : Nat} : ∀ (ts : List PN), LaysPL st par ts →
    ∀ y ∈ posL ts, ∃ r, st y = some r
  | [], _, y, hy => by simp [posL] at hy
  | t :: ts, h, y, hy => by
    simp only [posL, List.mem_append] at hy
    rcases hy with hy | hy
    · exact laysP_exists t h.1 y hy
    · exact laysPL_exists ts h.2 y hy
end

section ids
variable {W : Type}

mutual
theorem idsI_inst : ∀ (x : SvelteRender.Inst W), ∀ id ∈ idsIL (iOfInst x), id ∈ SvelteRender.Inst.ids x
  | .text _ _, i, h => by simpa [iOfInst, idsIL, idsI, SvelteRender.Inst.ids] using h
  | .raw _ _ _, i, h => by simp [iOfInst, idsIL] at h
  | .elem _ _ _ _ cs, i, h => by
    simp only [iOfInst, idsIL, idsI, List.append_nil, List.mem_cons] at h
    simp only [SvelteRender.Inst.ids, List.mem_cons]
    exact h.imp (fun e => e) (idsI_instL cs i)
  | .none, i, h => by simp [iOfInst, idsIL] at h
  | .ifb _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .each items _ fb, i, h => by
    simp only [iOfInst, idsIL_append, List.mem_append] at h
    simp only [SvelteRender.Inst.ids, List.mem_append]
    exact h.imp (idsI_instL items i) (idsI_instL fb i)
  | .item _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .key _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .await _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .call _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .comp c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .dyn _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
  | .boundary _ c, i, h => by simpa [iOfInst, SvelteRender.Inst.ids] using idsI_instL c i h
/-- The identities of the template of instances are identities of their DOM nodes
    (sec-annex-d-render-dom; sec-annex-d-elements-rblocks). -/
theorem idsI_instL : ∀ (xs : List (SvelteRender.Inst W)), ∀ id ∈ idsIL (iOfInstL xs),
    id ∈ SvelteRender.Inst.idsL xs
  | [], i, h => by simp [iOfInstL, idsIL] at h
  | x :: xs, i, h => by
    simp only [iOfInstL, idsIL_append, List.mem_append] at h
    simp only [SvelteRender.Inst.idsL, List.mem_append]
    exact h.imp (idsI_inst x i) (idsI_instL xs i)
end

/-- **The nodes that an update of the client model creates are new store nodes**
    (renderer.tree.elements, renderer.tree.text, if.update.switch, key.change, each.keyed.insert,
    svelte-element.tag-change, html-tag.update; sec-annex-d-elements-rblocks): let the store have
    the invariant for a layout of the instances `cur` reached by a run of the client model, and let
    `cur'` be any instances, such as those that an update of a greater generation `g'` gives
    (`SvelteRender.update_gen`: every node of `cur'` has generation `g'` or is a node of `cur`). The
    update program derived from `cur'` keeps the invariant, and every node of its layout whose
    client identity has the generation `g'` (a node that the update creates; it is not a node of
    `cur`, `SvelteRender.reach_fresh`) is a store node that did not exist before the update, so the program created it with `createElement` or `createText`. Every
    node of the new layout that existed before the update is a node of the old layout with the same
    identity. -/
theorem upd_new_nodes_new (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat) (path : List Nat)
    (ns : List SvelteRender.RNode) (g g' : Nat) (cur cur' : List (SvelteRender.Inst W))
    (hr : SvelteRender.Reach P C n path ns g cur) (hlt : g < g')
    (p : Nat) (pns : List PN) (base len : Nat) (k : Nat → XProg String E) (B : XRef String)
    (τ : List (Out String E)) (rp : Rec Nat String) (pre : List Nat)
    (hI : Inv B.1 p rp pre base len pns) (hpi : iOfL pns = iOfInstL cur) :
    ∃ B', execRefX (updL p pns (iOfInstL cur') len k) B len
        (List.replicate (evL pns (iOfInstL cur')) .ok ++ τ) =
        execRefX (k (resL pns (iOfInstL cur') len).2) B' (resL pns (iOfInstL cur') len).2 τ ∧
      Inv B'.1 p rp pre base (resL pns (iOfInstL cur') len).2 (resL pns (iOfInstL cur') len).1 ∧
      iOfL (resL pns (iOfInstL cur') len).1 = iOfInstL cur' ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len).1, q.1.1 = g' → B.1 q.2 = none ∧ B'.1 q.2 ≠ none) ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len).1, B.1 q.2 ≠ none → q ∈ idPosL pns) := by
  obtain ⟨B', h1, h2, h3, _, h5⟩ := inv_upd p pns (iOfInstL cur') base len k B τ rp pre hI
  have hex : ∀ q ∈ idPosL (resL pns (iOfInstL cur') len).1, B'.1 q.2 ≠ none := by
    intro q hq
    have hm : q.2 ∈ posL (resL pns (iOfInstL cur') len).1 := idPosL_pos _ q hq
    obtain ⟨u, hu1, hu2⟩ := mem_posL.mp hm
    have hL := laysPL_mem h2.lays hu1
    obtain ⟨r, hr⟩ := laysP_exists u hL q.2 hu2
    rw [hr]; simp
  refine ⟨B', h1, h2, h3, ?_, ?_⟩
  · intro q hq hg
    refine ⟨?_, hex q hq⟩
    rcases h5 q hq with h | h
    · exfalso
      have hid : q.1 ∈ idsIL (iOfL pns) := by
        rw [← idPosL_fst]; exact List.mem_map.mpr ⟨q, h, rfl⟩
      rw [hpi] at hid
      exact SvelteRender.reach_fresh P C hr hlt q.1 hg (idsI_instL cur q.1 hid)
    · exact hI.fresh q.2 h
  · intro q hq hb
    rcases h5 q hq with h | h
    · exact h
    · exact absurd (hI.fresh q.2 h) hb

end ids

/-! ## Kept nodes keep their store nodes -/

/-- The identity of a template node (sec-annex-d-elements-rblocks). -/
def INode.id : INode → SvelteRender.NodeId
  | .text id _ => id
  | .elem id _ _ _ _ => id

theorem compat_id : ∀ (o : PN) (t : INode), compat o t = true → o.id = t.id
  | .text _ _ _, .text _ _, h => by simpa [compat, PN.id, INode.id] using h
  | .elem _ _ _ _ _ _, .elem _ _ _ _ _, h => by
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at h; simp [PN.id, INode.id, h.1]
  | .text _ _ _, .elem _ _ _ _ _, h => by simp [compat] at h
  | .elem _ _ _ _ _ _, .text _ _, h => by simp [compat] at h

theorem resP_pos : ∀ (o : PN) (t : INode) (len : Nat), (resP o t len).1.pos = o.pos
  | .text _ _ _, .text _ _, _ => rfl
  | .elem _ _ _ _ _ _, .elem _ _ _ _ _, _ => rfl
  | .text _ _ _, .elem _ _ _ _ _, _ => rfl
  | .elem _ _ _ _ _ _, .text _ _, _ => rfl

theorem eq_of_id_nodup {l : List PN} (h : (l.map PN.id).Nodup) {x y : PN} (hx : x ∈ l) (hy : y ∈ l)
    (he : x.id = y.id) : x = y := by
  induction l with
  | nil => simp at hx
  | cons u l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd he.symm (h.1 y hy')
    · exact absurd he (h.1 x hx')
    · exact ih h.2 hx' hy'

/-- **Nodes that keep their identity keep their store node** (sec-custom-renderer-nodes,
    markup.expression-tag.update, attr.runtime.update, each.keyed.move, sec-renderer-objects;
    sec-annex-d-elements-rblocks): among the children of one node, when the old nodes have distinct
    identities and so have the new ones, every new node whose identity and kind are those of an old
    node is laid out at that old node's store node: the update program patches and moves it, and
    never creates it again. This covers only the top-level siblings; `upd_keeps` and
    `run_update_keeps` (`RendererBlocksKeepStore.lean`) prove it at every depth along every run of
    the client model. -/
theorem resL_keeps : ∀ (news : List INode) (avail : List PN) (len : Nat),
    (avail.map PN.id).Nodup → (news.map INode.id).Nodup →
    ∀ (i : Nat) (t : INode) (o : PN), news[i]? = some t → o ∈ avail → compat o t = true →
      ((resL avail news len).1[i]?).map PN.pos = some o.pos
  | [], _, _, _, _, i, t, o, hi, _, _ => by simp at hi
  | t0 :: ts, avail, len, ha, hn, i, t, o, hi, ho, hc => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    cases hpk : pick t0 avail with
    | some q =>
      obtain ⟨o0, rest⟩ := q
      obtain ⟨a, b, rfl, rfl, hc0⟩ := pick_some t0 _ o0 rest hpk
      have hres : resL (a ++ o0 :: b) (t0 :: ts) len =
          ((resP o0 t0 len).1 :: (resL (a ++ b) ts (resP o0 t0 len).2).1, (resL (a ++ b) ts (resP o0 t0 len).2).2) := by
        simp only [resL, hpk]
      rw [hres]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have : o = o0 := eq_of_id_nodup ha ho (by simp) (by rw [compat_id o _ hc, compat_id o0 _ hc0])
        subst this
        simp [resP_pos]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        have hne : o ≠ o0 := by
          rintro rfl
          have h1 := compat_id o t hc
          have h2 := compat_id o t0 hc0
          exact hn.1 t (List.mem_of_getElem? hi) (by rw [← h1, h2])
        have ho' : o ∈ a ++ b := by
          simp only [List.mem_append, List.mem_cons] at ho ⊢
          rcases ho with h | h | h
          · exact .inl h
          · exact absurd h hne
          · exact .inr h
        have ha' : ((a ++ b).map PN.id).Nodup := by
          have : ((a ++ b).map PN.id).Sublist ((a ++ o0 :: b).map PN.id) := by
            simp only [List.map_append, List.map_cons]
            exact List.Sublist.append_left (List.sublist_cons_self _ _) _
          exact this.nodup ha
        exact resL_keeps ts (a ++ b) _ ha' hn.2 i t o hi ho' hc
    | none =>
      have hres : resL avail (t0 :: ts) len =
          (pnOf t0 len :: (resL avail ts (len + sizeT (strip t0))).1, (resL avail ts (len + sizeT (strip t0))).2) := by
        simp only [resL, hpk]
      rw [hres]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [pick_none _ avail hpk o ho] at hc; cases hc
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact resL_keeps ts avail _ ha hn.2 i t o hi ho hc

end SvelteElements.Ext.Blk
