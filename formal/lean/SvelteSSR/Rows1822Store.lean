/-
  Annex D.7 (SvelteSSR): hydration as a program of the renderer, derived from the client model,
  followed by every update of the client model (sec-annex-d-ssr-rows1822-store).

  `SvelteSSR.hydrate` claims the server's nodes and repairs them, and the later updates of
  [sec-annex-d-ssr-ext-update] cover only attributes and `{@html}`, with the DOM after an update
  computed from the advanced state (`realize`), not by operations on the hydrated nodes.
  `SvelteElements` (sec-annex-d-elements-rblocks) has a model of the operations on nodes (the
  node store, with identities) and derives from the client model the program of every update,
  but it starts from a mount: hydration there is a hand-written program
  (sec-annex-d-elements-rext-store).

  This file connects the two. The server's nodes are a layout on the store (`srvT`, the server's
  template). The hydration program `hydProg` is derived from the client's template: the claim
  `hydL` of `Rows1822Claim.lean` (by the cursor, in place, with the repairs of texts and
  attributes, `src`, `srcset` and `link href` kept), then `addEventListener` for every event
  attribute (api.hydrate.interactive). Theorems:

  * `hydrate_store`: on the reference store, the hydration program runs to its continuation with
    the invariant `Inv` of `SvelteElements` for the new layout and `Hydrated`: the layout equal to
    the client's template up to the attributes that hydration keeps, the server's nodes adopted
    in place in document order, every other node a new empty text of the client, the kept
    attributes of every server element unchanged, and exactly the client's listeners added to
    the registered ones; the claim makes no listener call and no attribute call on a kept name.
  * `hydrate_run_store`: for every run of the client model that starts with the instances that
    hydration creates, the program that loads the server's nodes into the target, hydrates them
    and runs the update programs of the run, passes through the store with the server's nodes
    and the store after hydration (with `Hydrated`), and leaves the target showing the last
    instances (exactly the client model's DOM once an update ran; before it, up to the kept
    attributes).
  * `hydrate_run_update_keeps`: in such a run, the last update keeps the store node of every node
    that the client model keeps; when it is the first update after hydration, such a node is a
    server node, at its store node, or an empty text created by hydration.
  * `sOfInstL` (the server's template of an instance) and `claim_sOf`: the server's output of the
    instance that `SvelteSSR.hydrate` instantiates is claimed by the client's template;
    `shD_srvOf`: its shape (texts, element names, nesting) is that of `srvOfL`, the server output
    of `SvelteSSR`, without markers. `ssr_hydrate_store` puts `SvelteSSR.ssr_hydrate` and
    `hydrate_run_store` together for the same instances.
-/
import SvelteSSR.Rows1822Claim
import SvelteSSR.Theorems

namespace SvelteSSR.R1822St

open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## The listeners of the hydrated elements -/

section prog
variable {E : Type}

mutual
/-- `addEventListener` for each event attribute of a laid-out node and of its descendants, in
    document order (api.hydrate.interactive, renderer.event.listener, renderer.event.capture;
    sec-annex-d-ssr-rows1822-store). -/
def lisP : PN → XProg String E → XProg String E
  | .text _ _ _, k => k
  | .elem _ x _ _ evs cs, k => evsProg x evs (lisPL cs k)
/-- `lisP` for each node of a list (sec-annex-d-ssr-rows1822-store). -/
def lisPL : List PN → XProg String E → XProg String E
  | [], k => k
  | t :: ts, k => lisP t (lisPL ts k)
end

end prog

mutual
/-- The registrations that `lisP` makes: the store node of each element with the type, the
    capture flag and the listener of each of its event attributes (renderer.event.listener;
    sec-annex-d-ssr-rows1822-store). -/
def regsP : PN → List (Reg Nat)
  | .text _ _ _ => []
  | .elem _ x _ _ evs cs => evs.map (fun e => (x, e.1, e.2.1, e.2.2)) ++ regsPL cs
/-- `regsP` of each node (sec-annex-d-ssr-rows1822-store). -/
def regsPL : List PN → List (Reg Nat)
  | [] => []
  | t :: ts => regsP t ++ regsPL ts
end

section ref
variable {E : Type}

/-- `evsProg` with every outcome `ok` registers its listeners in order and changes nothing else
    (renderer.event.listener; sec-annex-d-ssr-rows1822-store). -/
theorem evsProg_exact (x : Nat) : ∀ (evs : List (String × Bool × Nat)) (next : XProg String E)
    (st : Store Nat String) (regs : List (Reg Nat)) (len : Nat) (τ : List (Out String E)),
    st.hasType x [.element] = true →
    execRefX (evsProg x evs next) (st, regs) len (List.replicate evs.length .ok ++ τ) =
      execRefX next (st, regs ++ evs.map (fun e => (x, e.1, e.2.1, e.2.2))) len τ
  | [], next, st, regs, len, τ, _ => by simp [evsProg]
  | (t, c, l) :: evs, next, st, regs, len, τ, h => by
    have e := evsProg_exact x evs next st (regs ++ [(x, t, c, l)]) len τ h
    simp only [evsProg, List.length_cons, List.replicate_succ, List.cons_append, execRefX, h,
      ite_true]
    rw [e]
    simp [List.append_assoc]

mutual
/-- **The listener program of a laid-out node** (api.hydrate.interactive, renderer.event.listener;
    sec-annex-d-ssr-rows1822-store): on a store that lays the node out, with every outcome `ok`,
    it registers `regsP` and leaves the store unchanged. -/
theorem lisP_ref (st : Store Nat String) (par : Nat) : ∀ (t : PN), LaysP st par t →
    ∀ (k : XProg String E) (regs : List (Reg Nat)) (len : Nat) (τ : List (Out String E)),
    execRefX (lisP t k) (st, regs) len (List.replicate (regsP t).length .ok ++ τ) =
      execRefX k (st, regs ++ regsP t) len τ
  | .text _ _ _, _, k, regs, len, τ => by simp [lisP, regsP]
  | .elem _ x _ _ evs cs, h, k, regs, len, τ => by
    obtain ⟨r, as0, h1, h2, -, -, -, h6⟩ := h
    have hx : st.hasType x [.element] = true := by simp [Store.hasType, h1, h2, Kind.type]
    simp only [lisP, regsP, List.length_append, List.length_map]
    rw [rep_add, List.append_assoc, evsProg_exact x evs (lisPL cs k) st regs len _ hx,
      lisPL_ref st x cs h6 k _ len τ]
    simp [List.append_assoc]
/-- `lisP_ref` for a list (sec-annex-d-ssr-rows1822-store). -/
theorem lisPL_ref (st : Store Nat String) (par : Nat) : ∀ (ts : List PN), LaysPL st par ts →
    ∀ (k : XProg String E) (regs : List (Reg Nat)) (len : Nat) (τ : List (Out String E)),
    execRefX (lisPL ts k) (st, regs) len (List.replicate (regsPL ts).length .ok ++ τ) =
      execRefX k (st, regs ++ regsPL ts) len τ
  | [], _, k, regs, len, τ => by simp [lisPL, regsPL]
  | t :: ts, h, k, regs, len, τ => by
    simp only [LaysPL] at h
    simp only [lisPL, regsPL, List.length_append]
    rw [rep_add, List.append_assoc, lisP_ref st par t h.1 _ regs len _,
      lisPL_ref st par ts h.2 k _ len τ]
    simp [List.append_assoc]
end

end ref

/-! ## The hydration program -/

section hyd
variable {E : Type}

/-- **The hydration program derived from the client model** (sec-hydrate, sec-hydrateroot,
    api.hydrate.adopt, api.hydrate.interactive, hydrate.text.repair, hydrate.attribute.repair,
    attr.runtime.hydration-src; sec-annex-d-ssr-rows1822-store): from the server's layout `S` under
    `p`, the claim `hydL` by the client's template `news`, then `addEventListener` for each event
    attribute of the resulting layout. -/
def hydProg (p : Nat) (S : List PN) (news : List INode) (len : Nat) (k : Nat → XProg String E) :
    XProg String E :=
  hydL p S news len (fun len' => lisPL (rL S news len).1 (k len'))

end hyd

/-- **What hydration leaves** (sec-hydrateroot step 2.b, api.hydrate.adopt,
    api.hydrate.interactive, hydrate.text.repair, hydrate.attribute.repair,
    attr.runtime.hydration-src, markup.expression-tag.server; sec-annex-d-ssr-rows1822-store): from
    the store `st` with the registered listeners `regs`, whose server's nodes are `S`, to `st'`
    and `regs'`, for the client's template `news` and the new layout `R`: `R` is `news` up to the
    attributes that hydration keeps; the nodes of `R` that the server writes are, in document
    order, the store nodes of `S` (each server node adopted in place, in order); every other node
    of `R` is an empty text of `news` at a store node that did not exist; the kept attributes of
    every server element have their value in `st`; and the registered listeners are `regs`
    followed by those of the event attributes of `R`. -/
structure Hydrated (st : Store Nat String) (regs : List (Reg Nat)) (st' : Store Nat String)
    (regs' : List (Reg Nat)) (S : List PN) (news : List INode) (R : List PN) : Prop where
  keq : KEqL (iOfL R) news
  adopt : wPosL R = posL S
  created : ∀ q ∈ idPosL R, q.2 ∉ posL S → q.1 ∈ emptyIL news ∧ st q.2 = none
  kept : KeptA st st' S
  regs_eq : regs' = regs ++ regsPL R

section hyd2
variable {E : Type}

/-- **Hydration on the store** (sec-hydrate, sec-hydrateroot, api.hydrate.adopt,
    api.hydrate.interactive, hydrate.text.repair, hydrate.attribute.repair,
    attr.runtime.hydration-src, markup.expression-tag.server, renderer.event.listener,
    sec-renderer-objects; sec-annex-d-ssr-rows1822-store): on the reference store with the
    invariant `Inv` for the server's layout `S`, when the client's template `news` claims `S`, the
    hydration program runs to its continuation with the invariant for the new layout, every node
    before the target unchanged, `Hydrated`, no listener call in the claim, and every attribute
    call of the claim on a server element and a name that hydration does not keep. -/
theorem hydrate_store (p : Nat) (S : List PN) (news : List INode) (base len : Nat)
    (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String)
    (pre : List Nat) (hI : Inv B.1 p rp pre base len S) (hc : ClaimI (iOfL S) news) :
    ∃ (B' : XRef String), execRefX (hydProg p S news len k) B len
        (List.replicate (regsPL (rL S news len).1).length .ok ++ τ) =
        execRefX (k (rL S news len).2) B' (rL S news len).2 τ ∧
      Inv B'.1 p rp pre base (rL S news len).2 (rL S news len).1 ∧
      (∀ y, y < base → y ≠ p → B'.1 y = B.1 y) ∧
      Hydrated B.1 B.2 B'.1 B'.2 S news (rL S news len).1 ∧
      (∀ q ∈ idPosL (rL S news len).1, q.2 ∉ posL S → len ≤ q.2) ∧
      listenerCalls (hydL p S news len (fun _ => (.done : XProg String E))) = [] ∧
      ∀ c ∈ attrCalls (hydL p S news len (fun _ => (.done : XProg String E))),
        ∃ n, (c.1, n) ∈ elemsPL S ∧ keepsK n c.2 = false := by
  have hmap : (S.map PN.pos).Nodup := (map_pos_sublist S).nodup hI.nodup
  have hpn : p ∉ posL S := fun h => by have := hI.ge p h; have := hI.p_lt; omega
  have hnd : (pre ++ S.map PN.pos).Nodup := by
    refine List.nodup_append.mpr ⟨hI.pre_nodup, hmap, ?_⟩
    intro a ha b hb e; subst e
    have := hI.pre_lt a ha
    have := hI.ge a (map_pos_sub S a hb)
    omega
  obtain ⟨B1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hydL_ref hc p S pre len
    (fun len' => lisPL (rL S news len).1 (k len')) B
    (List.replicate (regsPL (rL S news len).1).length .ok ++ τ)
    { rp with children := pre ++ S.map PN.pos } rfl hI.parent hI.kind rfl hnd
    (by
      intro c hc'
      simp only [List.mem_append] at hc'
      rcases hc' with hc' | hc'
      · have := hI.pre_lt c hc'; have := hI.base_le; omega
      · exact hI.lt c (map_pos_sub S c hc'))
    hI.lays hI.nodup hpn (by have := hI.p_lt; have := hI.base_le; omega) hI.lt hI.fresh
  have hl := lisPL_ref B1.1 p (rL S news len).1 h4 (k (rL S news len).2) B1.2 (rL S news len).2 τ
  refine ⟨(B1.1, B1.2 ++ regsPL (rL S news len).1), ?_, ⟨by simpa using h3, hI.kind, h4, h9, hI.p_lt,
    hI.pre_nodup, hI.pre_lt, ?_, ?_, by have := hI.base_le; omega, h6⟩, ?_,
    ⟨h11, h10, ?_, h13, by rw [h2]⟩, fun q hq hqS => (h12 q hq hqS).2, ?_, ?_⟩
  · simp only [hydProg]
    rw [h1]
    exact hl
  · intro y hy
    rcases h8 y hy with h | h
    · exact hI.ge y h
    · have := hI.base_le; omega
  · intro y hy
    rcases h8 y hy with h | h
    · have := hI.lt y h; omega
    · exact h.2
  · intro y hy hyp
    exact h5 y (by have := hI.base_le; omega) hyp (fun hm => by have := hI.ge y hm; omega)
  · intro q hq hqS
    obtain ⟨e1, e2⟩ := h12 q hq hqS
    exact ⟨e1, hI.fresh q.2 e2⟩
  · rw [hydL_listenerCalls hc p S len _ rfl]; rfl
  · intro c hc'
    rcases hydL_attrCalls hc p S len _ rfl c hc' with h | h
    · exact h
    · simp [attrCalls] at h

end hyd2

/-! ## Templates equal up to the kept attributes -/

mutual
theorem keq_refl : ∀ (t : INode), KEq t t
  | .text _ _ => ⟨rfl, rfl⟩
  | .elem _ _ _ _ cs => ⟨rfl, rfl, rfl, fun _ _ => rfl, keqL_refl cs⟩
theorem keqL_refl : ∀ (ts : List INode), KEqL ts ts
  | [] => trivial
  | t :: ts => ⟨keq_refl t, keqL_refl ts⟩
end

mutual
/-- `KEq` keeps the identities (sec-annex-d-ssr-rows1822-store). -/
theorem keq_ids : ∀ (a b : INode), KEq a b → idsI a = idsI b
  | .text _ _, .text _ _, h => by simp only [KEq] at h; simp [idsI, h.1]
  | .elem _ _ _ _ cs, .elem _ _ _ _ cs', h => by
    simp only [KEq] at h
    obtain ⟨h1, -, -, -, h5⟩ := h
    simp [idsI, h1, keqL_ids cs cs' h5]
  | .text _ _, .elem _ _ _ _ _, h => by simp [KEq] at h
  | .elem _ _ _ _ _, .text _ _, h => by simp [KEq] at h
/-- `keq_ids` for lists (sec-annex-d-ssr-rows1822-store). -/
theorem keqL_ids : ∀ (a b : List INode), KEqL a b → idsIL a = idsIL b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [KEqL] at h
    simp [idsIL, keq_ids x y h.1, keqL_ids xs ys h.2]
  | [], _ :: _, h => by simp [KEqL] at h
  | _ :: _, [], h => by simp [KEqL] at h
end

theorem keqL_mem : ∀ (a b : List INode), KEqL a b → ∀ x ∈ b, ∃ y ∈ a, KEq y x
  | [], [], _, x, hx => by simp at hx
  | y :: ys, z :: zs, h, x, hx => by
    simp only [KEqL] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, by simp, h.1⟩
    · obtain ⟨w, hw, hk⟩ := keqL_mem ys zs h.2 x hx
      exact ⟨w, by simp [hw], hk⟩
  | [], _ :: _, h, _, _ => by simp [KEqL] at h
  | _ :: _, [], h, _, _ => by simp [KEqL] at h

mutual
/-- **The match of the nodes that an update keeps does not depend on attributes**
    (sec-annex-d-elements-rblocks; sec-annex-d-ssr-rows1822-store): `MatchT` against old nodes
    holds against old nodes equal to them up to the attributes that hydration keeps. -/
theorem matchT_keq (G : List SvelteRender.NodeId) : ∀ (t : INode) (olds olds' : List INode),
    KEqL olds' olds → MatchT G olds t → MatchT G olds' t
  | .text id _, olds, olds', hk, h => by
    intro hg
    obtain ⟨s0, hs0⟩ := h hg
    obtain ⟨y, hy, hky⟩ := keqL_mem olds' olds hk _ hs0
    cases y with
    | text id' s' =>
      simp only [KEq] at hky
      obtain ⟨rfl, rfl⟩ := hky
      exact ⟨_, hy⟩
    | elem _ _ _ _ _ => simp [KEq] at hky
  | .elem id n _ _ cs, olds, olds', hk, h => by
    refine ⟨fun hg => ?_, h.2⟩
    obtain ⟨as0, evs0, cs0, hm, hmc⟩ := h.1 hg
    obtain ⟨y, hy, hky⟩ := keqL_mem olds' olds hk _ hm
    cases y with
    | text _ _ => simp [KEq] at hky
    | elem id' n' as' evs' cs' =>
      simp only [KEq] at hky
      obtain ⟨rfl, rfl, rfl, -, hcs⟩ := hky
      exact ⟨_, _, _, hy, matchL_keq G cs _ _ hcs hmc⟩
/-- `matchT_keq` for lists (sec-annex-d-ssr-rows1822-store). -/
theorem matchL_keq (G : List SvelteRender.NodeId) : ∀ (ts : List INode) (olds olds' : List INode),
    KEqL olds' olds → MatchL G olds ts → MatchL G olds' ts
  | [], _, _, _, _ => trivial
  | t :: ts, olds, olds', hk, h => ⟨matchT_keq G t olds olds' hk h.1, matchL_keq G ts olds olds' hk h.2⟩
end

theorem lastOr_ne {α : Type} (d d' : α) : ∀ (l : List α), l ≠ [] → lastOr d l = lastOr d' l
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-! ## Hydration followed by runs of the client model -/

section run
variable {E W : Type}

/-- **The program of a hydration followed by updates** (sec-hydrate, sec-effects,
    renderer.server.hydrate; sec-annex-d-ssr-rows1822-store): the server's nodes, the template
    `srvT`, are loaded into the target (as the browser does when it parses the server's HTML; on the
    store, by the mount program of that template), then the hydration program from them to the
    client's template `first`, then the update program of each template of `rest`. -/
def hydRun (p : Nat) (srvT first : List INode) (rest : List (List INode)) (len : Nat)
    (k : Nat → XProg String E) : XProg String E :=
  mountList p (stripL srvT) len (fun len1 =>
    hydProg p (pnOfL srvT len) first len1
      (fun len2 => updChain p (rL (pnOfL srvT len) first len1).1 rest len2 k))

/-- The layout after hydration and the number of variables bound (sec-annex-d-ssr-rows1822-store). -/
def hydLay (srvT first : List INode) (len : Nat) : List PN × Nat :=
  rL (pnOfL srvT len) first (len + sizeL (stripL srvT))

/-- The number of listeners that `hydRun` adds: those of the loaded template, of the hydrated
    elements and of the update programs (sec-annex-d-ssr-rows1822-store). -/
def evHydRun (srvT first : List INode) (rest : List (List INode)) (len : Nat) : Nat :=
  evNT.evNL (stripL srvT) + (regsPL (hydLay srvT first len).1).length +
    evChain (hydLay srvT first len).1 rest (hydLay srvT first len).2

/-- **The first update after hydration, or any later one, keeps the store nodes of the nodes that
    the client model keeps** (renderer.construct.keyed-each, markup.expression-tag.update,
    if.update.same-branch, key.same, each.keyed.reuse, each.unkeyed.positional,
    svelte-element.tag-same, sec-effects; sec-annex-d-ssr-rows1822-store): `upd_keeps` of
    `SvelteElements` for a layout equal to the instances `cur` up to the attributes that hydration
    keeps, as the layout after hydration is. -/
theorem upd_keeps_k (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    (n : Nat) (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat)
    (cur cur' : List (SvelteRender.Inst W)) (hr : SvelteRender.Reach P C n path ns g cur) (hlt : g < g')
    (sc : SvelteRender.Scope W) (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
    (p : Nat) (pns : List PN) (base len : Nat) (k : Nat → XProg String E) (B : XRef String)
    (τ : List (Out String E)) (rp : Rec Nat String) (pre : List Nat)
    (hI : Inv B.1 p rp pre base len pns) (hpi : KEqL (iOfL pns) (iOfInstL cur)) :
    ∃ B', execRefX (updL p pns (iOfInstL cur') len k) B len
        (List.replicate (evL pns (iOfInstL cur')) .ok ++ τ) =
        execRefX (k (resL pns (iOfInstL cur') len).2) B' (resL pns (iOfInstL cur') len).2 τ ∧
      Inv B'.1 p rp pre base (resL pns (iOfInstL cur') len).2 (resL pns (iOfInstL cur') len).1 ∧
      iOfL (resL pns (iOfInstL cur') len).1 = iOfInstL cur' ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len).1, q.1 ∈ SvelteRender.Inst.idsL cur →
        q ∈ idPosL pns ∧ B.1 q.2 ≠ none) ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len).1, q.1 ∉ SvelteRender.Inst.idsL cur →
        q.1.1 = g' ∧ B.1 q.2 = none ∧ B'.1 q.2 ≠ none) := by
  obtain ⟨B', h1, h2, h3, _, h5⟩ := inv_upd p pns (iOfInstL cur') base len k B τ rp pre hI
  obtain ⟨hm, hn, hn'⟩ := SvelteRender.BlkKeep.reach_update_match P C HSV HTR hr hlt hu
  have hids : idsIL (iOfL pns) = idsIL (iOfInstL cur) := keqL_ids _ _ hpi
  have hex : ∀ q ∈ idPosL (resL pns (iOfInstL cur') len).1, B'.1 q.2 ≠ none := by
    intro q hq
    have hmm : q.2 ∈ posL (resL pns (iOfInstL cur') len).1 := idPosL_pos _ q hq
    obtain ⟨u, hu1, hu2⟩ := mem_posL.mp hmm
    obtain ⟨r, hr⟩ := laysP_exists u (laysPL_mem h2.lays hu1) q.2 hu2
    rw [hr]; simp
  have hold : ∀ q ∈ idPosL pns, B.1 q.2 ≠ none := by
    intro q hq
    have hmm : q.2 ∈ posL pns := idPosL_pos _ q hq
    obtain ⟨u, hu1, hu2⟩ := mem_posL.mp hmm
    obtain ⟨r, hr⟩ := laysP_exists u (laysPL_mem hI.lays hu1) q.2 hu2
    rw [hr]; simp
  refine ⟨B', h1, h2, h3, fun q hq hg => ?_, fun q hq hg => ?_⟩
  · have hk := resL_keep (SvelteRender.Inst.idsL cur) (iOfInstL cur') pns len
      (by rw [hids]; exact (idsI_instL_sub cur).nodup hn) ((idsI_instL_sub cur').nodup hn')
      (matchL_keq _ _ _ _ hpi hm) q hq hg
    exact ⟨hk, hold q hk⟩
  · have hid' : q.1 ∈ SvelteRender.Inst.idsL cur' := by
      have : q.1 ∈ idsIL (iOfL (resL pns (iOfInstL cur') len).1) := by
        rw [← idPosL_fst]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
      rw [h3] at this
      exact (idsI_instL_sub cur').subset this
    have hgen := SvelteRender.update_gen P C g' n path sc ns cur cur' (SvelteRender.reach_wf P C hr) hu q.1 hid'
    refine ⟨hgen.resolve_right hg, ?_, hex q hq⟩
    rcases h5 q hq with h | h
    · exfalso
      have : q.1 ∈ idsIL (iOfL pns) := by
        rw [← idPosL_fst]; exact List.mem_map.mpr ⟨q, h, rfl⟩
      rw [hids] at this
      exact hg ((idsI_instL_sub cur).subset this)
    · exact hI.fresh q.2 h

/-- **Hydration followed by every update of the client model, on the store** (sec-hydrate,
    sec-hydrateroot, api.hydrate.adopt, api.hydrate.interactive, hydrate.text.repair,
    hydrate.attribute.repair, attr.runtime.hydration-src, renderer.server.hydrate, sec-effects,
    if.update.switch, if.update.same-branch, key.change, each.keyed.insert, each.keyed.move,
    each.keyed.remove, each.unkeyed.positional, each.fallback, renderer.tree.text-update,
    attr.runtime.update; sec-annex-d-ssr-rows1822-store): for every run of the client model
    (`CRun`: the instances `first` that hydration creates, then any updates of increasing
    generations), and any server template that the client's template of `first` claims, the
    program that loads the server's nodes into the target, hydrates them and runs the update
    programs of the run passes through the store `B0` with the server's nodes and the store `Bh`
    after hydration, with `Hydrated` between them, and leaves the target with its other children
    followed by the top-level nodes of a layout of the last instances, equal to them up to the
    attributes that hydration keeps, and exactly equal once an update ran; every other existing
    node is unchanged, and the target shows that layout (once an update ran, the client model's
    DOM of the last instances), up to the order of attributes. -/
theorem hydrate_run_store (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat) (path : List Nat)
    (ns : List SvelteRender.RNode) (g : Nat) (first cur : List (SvelteRender.Inst W))
    (ups : List (List (SvelteRender.Inst W))) (hr : CRun P C n path ns g first ups cur)
    (srvT : List INode) (hc : ClaimI srvT (iOfInstL first))
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (B0 Bh B' : XRef String) (len' : Nat) (pns : List PN),
      execRefX (hydRun p srvT (iOfInstL first) (ups.map iOfInstL) len k) B len
        (List.replicate (evHydRun srvT (iOfInstL first) (ups.map iOfInstL) len) .ok ++ τ) =
        execRefX (hydProg p (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))
          (fun len2 => updChain p (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) len2 k))
          B0 (len + sizeL (stripL srvT))
          (List.replicate ((regsPL (hydLay srvT (iOfInstL first) len).1).length +
            evChain (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) (hydLay srvT (iOfInstL first) len).2) .ok ++ τ) ∧
      execRefX (hydProg p (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))
          (fun len2 => updChain p (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) len2 k))
          B0 (len + sizeL (stripL srvT))
          (List.replicate ((regsPL (hydLay srvT (iOfInstL first) len).1).length +
            evChain (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) (hydLay srvT (iOfInstL first) len).2) .ok ++ τ) =
        execRefX (updChain p (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) (hydLay srvT (iOfInstL first) len).2 k)
          Bh (hydLay srvT (iOfInstL first) len).2
          (List.replicate (evChain (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) (hydLay srvT (iOfInstL first) len).2) .ok ++ τ) ∧
      execRefX (updChain p (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) (hydLay srvT (iOfInstL first) len).2 k)
          Bh (hydLay srvT (iOfInstL first) len).2
          (List.replicate (evChain (hydLay srvT (iOfInstL first) len).1 (ups.map iOfInstL) (hydLay srvT (iOfInstL first) len).2) .ok ++ τ) =
        execRefX (k len') B' len' τ ∧
      Inv B0.1 p rp pre len (len + sizeL (stripL srvT)) (pnOfL srvT len) ∧
      Inv Bh.1 p rp pre len (hydLay srvT (iOfInstL first) len).2 (hydLay srvT (iOfInstL first) len).1 ∧
      Hydrated B0.1 B0.2 Bh.1 Bh.2 (pnOfL srvT len) (iOfInstL first) (hydLay srvT (iOfInstL first) len).1 ∧
      Inv B'.1 p rp pre len len' pns ∧ KEqL (iOfL pns) (iOfInstL cur) ∧
      (ups ≠ [] → iOfL pns = iOfInstL cur) ∧
      B'.1 p = some { rp with children := pre ++ pns.map PN.pos } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧
      ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (B'.1.view f) = some ts ∧
        AEqL ts (aTL (stripL (iOfL pns))) ∧
        (ups ≠ [] → AEqL ts (aOfTreeL (SvelteRender.Inst.viewL cur))) := by
  simp only [hydLay]
  obtain ⟨B0, m1, m2, m3⟩ := inv_mount p srvT len
    (fun len1 => hydProg p (pnOfL srvT len) (iOfInstL first) len1
      (fun len2 => updChain p (rL (pnOfL srvT len) (iOfInstL first) len1).1 (ups.map iOfInstL) len2 k)) B
    (List.replicate ((regsPL (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1).length +
      evChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL)
        (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2) .ok ++ τ)
    rp pre hp hk hpl hpre hprel hf
  obtain ⟨Bh, h1, h2, h4, hH, -, -, -⟩ := hydrate_store p (pnOfL srvT len) (iOfInstL first) len
    (len + sizeL (stripL srvT))
    (fun len2 => updChain p (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL) len2 k) B0
    (List.replicate (evChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL)
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2) .ok ++ τ) rp pre m2 (by rw [iOfL_pnOfL]; exact hc)
  obtain ⟨B3, g1, g2, g3, g4⟩ := chain_ref p (ups.map iOfInstL) (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 len
    (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2 k Bh τ rp pre h2
  have hlast : lastOr (iOfInstL first) (ups.map iOfInstL) = iOfInstL cur := by
    rw [lastOr_map, cRun_last hr]
  have heq : ups ≠ [] → iOfL (resChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL)
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2).1 = iOfInstL cur := by
    intro hne
    rw [g3, lastOr_ne _ (iOfInstL first) _ (by simpa using hne), hlast]
  have hkeq : KEqL (iOfL (resChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL)
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2).1) (iOfInstL cur) := by
    by_cases hne : ups = []
    · subst hne
      have : first = cur := by simpa [lastOr] using cRun_last hr
      subst this
      simpa [resChain] using hH.keq
    · rw [heq hne]; exact keqL_refl _
  refine ⟨B0, Bh, B3, _, _, ?_, ?_, g1, m2, h2, hH, g2, hkeq, heq, g2.parent, ?_, ?_⟩
  · simp only [hydRun, evHydRun, hydLay]
    rw [Nat.add_assoc, rep_add, List.append_assoc]
    exact m1
  · rw [rep_add, List.append_assoc]
    exact h1
  · intro y hy hyp
    rw [g4 y hy hyp, h4 y hy hyp, m3 y hy hyp]
  · obtain ⟨d, hd⟩ := inv_view _ p rp pre _ _ _ g2
    refine ⟨d, fun f hf => ?_⟩
    obtain ⟨ts, t1, t2⟩ := hd f hf
    refine ⟨ts, t1, t2, fun hne => ?_⟩
    rw [heq hne, stripL_iOfInstL, aT_tOfInstL] at t2
    exact t2

/-- **After hydration, the last update of a run keeps the store nodes of the nodes that the client
    model keeps, and the first update keeps the server's nodes** (api.hydrate.adopt,
    sec-hydrateroot, sec-effects, renderer.construct.keyed-each, markup.expression-tag.update,
    if.update.same-branch, if.update.switch, key.same, key.change, each.keyed.reuse,
    each.keyed.move, each.keyed.insert, each.unkeyed.positional, svelte-element.tag-same;
    sec-annex-d-ssr-rows1822-store): for every run of the client model from the instances that
    hydration creates, followed by an update of a greater generation, with SameValueZero of the
    oracle symmetric and transitive, the program of loading, hydration and updates runs through a
    store `B1` with the invariant for a layout `pns` of the instances before the last update
    (equal to them up to the attributes that hydration keeps), to a store `B2` with the invariant
    for its layout of the last instances. Every node of that layout, at any depth, that the
    client model kept has the identity and store node of a node of `pns`, and every node it
    created has a store node that did not exist in `B1`. When the last update is the first one
    after hydration, `pns` is the layout that hydration left, and each of its nodes is at the store
    node of a server node or is an empty text of the client at a store node created after the
    server's nodes: so every node that this update keeps is the server's node or such a text. -/
theorem hydrate_run_update_keeps (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    (n : Nat) (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat)
    (first cur cur' : List (SvelteRender.Inst W)) (ups : List (List (SvelteRender.Inst W)))
    (hr : CRun P C n path ns g first ups cur) (hlt : g < g') (sc : SvelteRender.Scope W)
    (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
    (srvT : List INode) (hc : ClaimI srvT (iOfInstL first))
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (B1 B2 : XRef String) (len1 : Nat) (pns : List PN),
      execRefX (hydRun p srvT (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len k) B len
        (List.replicate (evHydRun srvT (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len) .ok ++ τ) =
        execRefX (k (resL pns (iOfInstL cur') len1).2) B2 (resL pns (iOfInstL cur') len1).2 τ ∧
      Inv B1.1 p rp pre len len1 pns ∧ KEqL (iOfL pns) (iOfInstL cur) ∧
      Inv B2.1 p rp pre len (resL pns (iOfInstL cur') len1).2 (resL pns (iOfInstL cur') len1).1 ∧
      iOfL (resL pns (iOfInstL cur') len1).1 = iOfInstL cur' ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len1).1, q.1 ∈ SvelteRender.Inst.idsL cur →
        q ∈ idPosL pns ∧ B1.1 q.2 ≠ none) ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len1).1, q.1 ∉ SvelteRender.Inst.idsL cur →
        q.1.1 = g' ∧ B1.1 q.2 = none ∧ B2.1 q.2 ≠ none) ∧
      (ups = [] → pns = (hydLay srvT (iOfInstL first) len).1 ∧
        ∀ q ∈ idPosL pns, q.2 ∈ posL (pnOfL srvT len) ∨
          (q.1 ∈ emptyIL (iOfInstL first) ∧ len + sizeL (stripL srvT) ≤ q.2)) := by
  have hm : (ups ++ [cur']).map iOfInstL = ups.map iOfInstL ++ [iOfInstL cur'] := by simp
  simp only [hydLay]
  obtain ⟨B0, m1, m2, -⟩ := inv_mount p srvT len
    (fun len1 => hydProg p (pnOfL srvT len) (iOfInstL first) len1
      (fun len2 => updChain p (rL (pnOfL srvT len) (iOfInstL first) len1).1
        (ups.map iOfInstL ++ [iOfInstL cur']) len2 k)) B
    (List.replicate ((regsPL (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1).length +
      evChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL ++ [iOfInstL cur'])
        (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2) .ok ++ τ) rp pre hp hk hpl hpre hprel hf
  obtain ⟨Bh, h1, h2, -, hH, hge, -, -⟩ := hydrate_store p (pnOfL srvT len) (iOfInstL first) len
    (len + sizeL (stripL srvT))
    (fun len2 => updChain p (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1
      (ups.map iOfInstL ++ [iOfInstL cur']) len2 k) B0
    (List.replicate (evChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL ++ [iOfInstL cur'])
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2) .ok ++ τ) rp pre m2 (by rw [iOfL_pnOfL]; exact hc)
  obtain ⟨B1, c1, c2⟩ := chain_last p (iOfInstL cur') (ups.map iOfInstL)
    (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 len
    (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2 k Bh
    (List.replicate (evL (resChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL)
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2).1 (iOfInstL cur')) .ok ++ τ) rp pre h2
  have hpi : KEqL (iOfL (resChain (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 (ups.map iOfInstL)
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2).1) (iOfInstL cur) := by
    obtain ⟨B', _, _, g3, _⟩ := chain_ref p (ups.map iOfInstL) (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).1 len
      (rL (pnOfL srvT len) (iOfInstL first) (len + sizeL (stripL srvT))).2 k Bh τ rp pre h2
    by_cases hne : ups = []
    · subst hne
      have : first = cur := by simpa [lastOr] using cRun_last hr
      subst this
      simpa [resChain] using hH.keq
    · rw [g3, lastOr_ne _ (iOfInstL first) _ (by simpa using hne), lastOr_map, cRun_last hr]
      exact keqL_refl _
  obtain ⟨B2, u1, u2, u3, u4, u5⟩ := upd_keeps_k P C HSV HTR n path ns g g' cur cur' (cRun_reach hr) hlt sc hu
    p _ len _ k B1 τ rp pre c1 hpi
  refine ⟨B1, B2, _, _, ?_, c1, hpi, u2, u3, u4, u5, ?_⟩
  · rw [hm]
    simp only [hydRun, evHydRun, hydLay]
    rw [Nat.add_assoc, rep_add, List.append_assoc, m1, rep_add, List.append_assoc]
    rw [h1]
    rw [evChain_snoc, rep_add, List.append_assoc, c2, u1]
  · intro he
    subst he
    refine ⟨rfl, fun q hq => ?_⟩
    simp only [List.map_nil, resChain] at hq
    by_cases hs : q.2 ∈ posL (pnOfL srvT len)
    · exact Or.inl hs
    · exact Or.inr ⟨(hH.created q hq hs).1, hge q hq hs⟩

end run

/-! ## The server's nodes of an instance -/

section srv
variable {V : Type}

mutual
/-- **The server's template of an instance** (sec-ssr-construct-output,
    markup.expression-tag.server, event.server.omitted, html-tag.custom-renderer;
    sec-annex-d-ssr-rows1822-store): the nodes that the server writes for the instance, as the
    store holds them (without markers and `{@html}` content, as in sec-annex-d-elements-rblocks):
    no text node for an empty text, elements with the attributes of the instance and no
    listeners. The identities are those of the instance; the claim does not use them. -/
def sOfInst : SvelteRender.Inst V → List INode
  | .text id s => if s = "" then [] else [.text id s]
  | .raw _ _ _ => []
  | .elem id _ tag d cs => [.elem id tag d.attrs [] (sOfInstL cs)]
  | .none => []
  | .ifb _ c => sOfInstL c
  | .each items _ fb => sOfInstL items ++ sOfInstL fb
  | .item _ c => sOfInstL c
  | .key _ c => sOfInstL c
  | .await _ c => sOfInstL c
  | .call _ c => sOfInstL c
  | .comp c => sOfInstL c
  | .dyn _ c => sOfInstL c
  | .boundary _ c => sOfInstL c
/-- `sOfInst` of each instance, in order (sec-annex-d-ssr-rows1822-store). -/
def sOfInstL : List (SvelteRender.Inst V) → List INode
  | [] => []
  | x :: xs => sOfInst x ++ sOfInstL xs
end

/-- Claims concatenate (sec-annex-d-ssr-rows1822-store). -/
theorem claim_append {a b : List INode} (h : ClaimI a b) : ∀ {c d : List INode}, ClaimI c d →
    ClaimI (a ++ c) (b ++ d) := by
  induction h with
  | nil => intro c d h; simpa using h
  | text hs _ ih => intro c d h; exact .text hs (ih h)
  | elem hc _ _ ih => intro c d h; exact .elem hc (ih h)
  | empty _ ih => intro c d h; exact .empty (ih h)

mutual
/-- **The client's template of an instance claims the server's** (sec-hydrate,
    markup.expression-tag.server; sec-annex-d-ssr-rows1822-store). -/
theorem claim_sOf : ∀ (x : SvelteRender.Inst V), ClaimI (sOfInst x) (iOfInst x)
  | .text id s => by
    by_cases h : s = ""
    · subst h; simpa [sOfInst, iOfInst] using (ClaimI.empty (id := id) ClaimI.nil)
    · simpa [sOfInst, iOfInst, h] using (ClaimI.text (id0 := id) (id := id) (s0 := s) (s := s) h ClaimI.nil)
  | .raw _ _ _ => by simpa [sOfInst, iOfInst] using ClaimI.nil
  | .elem _ _ _ _ cs => by
    simp only [sOfInst, iOfInst]; exact .elem (claim_sOfL cs) .nil
  | .none => by simpa [sOfInst, iOfInst] using ClaimI.nil
  | .ifb _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .each items _ fb => by
    simp only [sOfInst, iOfInst]; exact claim_append (claim_sOfL items) (claim_sOfL fb)
  | .item _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .key _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .await _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .call _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .comp c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .dyn _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
  | .boundary _ c => by simp only [sOfInst, iOfInst]; exact claim_sOfL c
/-- `claim_sOf` for lists (sec-annex-d-ssr-rows1822-store). -/
theorem claim_sOfL : ∀ (xs : List (SvelteRender.Inst V)), ClaimI (sOfInstL xs) (iOfInstL xs)
  | [] => .nil
  | x :: xs => by simp only [sOfInstL, iOfInstL]; exact claim_append (claim_sOf x) (claim_sOfL xs)
end

/-! ### The shape of the server output -/

/-- The shape of a DOM: texts, element names and nesting (sec-annex-d-ssr-rows1822-store). -/
inductive Sh where
  | text (s : List Char)
  | elem (n : List Char) (cs : List Sh)

mutual
/-- The shape of a DOM node of `SvelteSSR`: comments (the markers) and `{@html}` content have
    none, nor has an empty text, which HTML cannot express (sec-annex-d-ssr-rows1822-store). -/
def shD {L : Type} : DNode L → List Sh
  | .text d => if d = [] then [] else [.text d]
  | .comment _ => []
  | .element _ n _ _ cs => [.elem n (shDL cs)]
  | .raw _ => []
/-- `shD` of each node (sec-annex-d-ssr-rows1822-store). -/
def shDL {L : Type} : List (DNode L) → List Sh
  | [] => []
  | t :: ts => shD t ++ shDL ts
end

mutual
/-- The shape of a template node of the store (sec-annex-d-ssr-rows1822-store). -/
def shT : TNode String → Sh
  | .text s => .text s.toList
  | .elem n _ _ cs => .elem n.toList (shTL cs)
/-- `shT` of each node (sec-annex-d-ssr-rows1822-store). -/
def shTL : List (TNode String) → List Sh
  | [] => []
  | t :: ts => shT t :: shTL ts
end

theorem shDL_append {L : Type} (a b : List (DNode L)) : shDL (a ++ b) = shDL a ++ shDL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [shDL, ih]

theorem shDL_blk1 {L : Type} (M : Markers) (b : Branch) (c : List (DNode L)) :
    shDL (blk1 M b c) = shDL c := by
  simp [blk1, shDL, shD, shDL_append]

theorem shDL_rootOut {L : Type} (M : Markers) (b : Branch) (c : List (DNode L)) :
    shDL (rootOut M b c) = shDL c := by
  simp [rootOut, shDL, shD, shDL_append]

theorem shTL_append (a b : List (TNode String)) : shTL (a ++ b) = shTL a ++ shTL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [shTL, ih]

mutual
/-- **The server output of an instance has the shape of its server template**
    (sec-ssr-construct-output, ssr.output.markers, markup.expression-tag.server;
    sec-annex-d-ssr-rows1822-store): without its markers, `{@html}` content and empty texts, the
    server output `srvOf` of `SvelteSSR` (whose parse is the client's DOM, `ssr_parse`) has the
    texts, element names and nesting of the template `sOfInst` that the store loads. -/
theorem shD_srvOf (M : Markers) {L : Type} : ∀ (x : SvelteRender.Inst V), Inst.eok x = true →
    shDL (srvOf M x : List (DNode L)) = shTL (stripL (sOfInst x))
  | .text _ s, _ => by
    by_cases h : s = ""
    · subst h; simp [srvOf, sOfInst, shDL, stripL, shTL]
    · have h' : s.toList ≠ [] := by simpa using h
      simp [srvOf, sOfInst, h, shDL, shD, h', stripL, strip, shTL, shT]
  | .raw _ _ s, _ => by
    rw [srvOf, shDL_blk1]
    by_cases h : s = "" <;> simp [h, shDL, shD, sOfInst, stripL, shTL]
  | .elem _ _ tag d cs, he => by
    simp only [Inst.eok] at he
    simp [srvOf, sOfInst, shDL, shD, stripL, strip, shTL, shT, shD_srvOfL M cs he]
  | .none, _ => by simp [srvOf, sOfInst, shDL, stripL, shTL]
  | .ifb t c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, sOfInst]
    cases t <;> simp only [shDL_blk1, ite_true, ite_false, Bool.false_eq_true] <;> exact shD_srvOfL M c he
  | .each items fbOn fb, he => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    simp only [srvOf, sOfInst]
    cases fbOn with
    | true =>
      simp only [ite_true, List.isEmpty_iff] at h1 ⊢
      subst h1
      rw [shDL_blk1, shD_srvOfL M fb h3]
      simp [sOfInstL]
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.isEmpty_iff] at h1 ⊢
      subst h1
      rw [shDL_rootOut, shD_srvItems M items h2]
      simp [sOfInstL]
  | .item _ c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst]; exact shD_srvOfL M c he
  | .key _ c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst, shDL_blk1]; exact shD_srvOfL M c he
  | .await _ c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst, shDL_blk1]; exact shD_srvOfL M c he
  | .call _ c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst, shDL_blk1]; exact shD_srvOfL M c he
  | .comp c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst, shDL_blk1]; exact shD_srvOfL M c he
  | .dyn _ c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst, shDL_blk1]; exact shD_srvOfL M c he
  | .boundary _ c, he => by
    simp only [Inst.eok] at he; simp only [srvOf, sOfInst, shDL_blk1]; exact shD_srvOfL M c he
/-- `shD_srvOf` for lists (sec-annex-d-ssr-rows1822-store). -/
theorem shD_srvOfL (M : Markers) {L : Type} : ∀ (xs : List (SvelteRender.Inst V)), Inst.eokL xs = true →
    shDL (srvOfL M xs : List (DNode L)) = shTL (stripL (sOfInstL xs))
  | [], _ => rfl
  | x :: xs, he => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [srvOfL, sOfInstL, shDL_append, stripL_append, shD_srvOf M x he.1, shD_srvOfL M xs he.2]
    simp [shTL_append]
/-- The items of an `#each` block: `shD_srvOf` with the item markers (sec-annex-d-ssr-rows1822-store). -/
theorem shD_srvItems (M : Markers) {L : Type} : ∀ (xs : List (SvelteRender.Inst V)), Inst.eokL xs = true →
    shDL (srvItems M xs : List (DNode L)) = shTL (stripL (sOfInstL xs))
  | [], _ => rfl
  | x :: xs, he => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [srvItems, sOfInstL, shDL_append, stripL_append, shD_srvOf M x he.1]
    simp [shDL, shD, shD_srvItems M xs he.2, shTL_append]
end

end srv

/-! ## From server rendering to hydration and updates on the store -/

section e2e
variable {V E : Type}

/-- **Server rendering, hydration and every later update, for the same instances**
    (sec-ssr, sec-hydrate, api.hydrate.adopt, api.hydrate.interactive, ssr.output.markers,
    markup.expression-tag.server, sec-effects, if.update.switch, key.change, each.keyed.insert,
    each.keyed.move, each.keyed.remove; sec-annex-d-ssr-rows1822-store): for an admissible
    fragment that the client instantiates in the server's context as `is`, `SvelteSSR.ssr_hydrate`
    holds (the server output, parsed, is hydrated by `hydrate` to `is`, adopting every node); the
    server output of `is` without markers has the shape of the server template `sOfInstL is`; and
    for every run of the client model from `is`, the program that loads that template into the
    target, hydrates it with the program derived from `is` and runs the update programs of the
    run, passes through the hydrated store (`Hydrated`) and leaves the target showing the last
    instances, the client model's DOM once an update ran. -/
theorem ssr_hydrate_store (P : SvelteRender.Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm P)
    (M : Markers) (hM : M.OK) (g n : Nat) (sc : SvelteRender.Scope V) (ns : List SvelteRender.RNode)
    (is : List (SvelteRender.Inst V)) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool) (h : SvelteRender.mount P S.srv g n [] sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : SvelteRender.Inst.healthyL is = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode (Lis V))))) = true)
    (ups : List (List (SvelteRender.Inst V))) (cur : List (SvelteRender.Inst V)) (gr : Nat)
    (hr : CRun P S.srv n [] ns gr is ups cur)
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    (∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      SvelteRender.render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        stripList body = stripList before ++ domOfL (SvelteRender.Tree.stripL ts) ++ stripList after ∧
        stripList head = stripList headBefore ++ domOfL (SvelteRender.headL ts) ++ stripList headAfter ∧
        log.all HAction.adopting = true) ∧
    shDL (srvOfL M is : List (DNode (Lis V))) = shTL (stripL (sOfInstL is)) ∧
    ∃ (B0 Bh B' : XRef String) (len' : Nat) (pns : List PN),
      execRefX (hydRun p (sOfInstL is) (iOfInstL is) (ups.map iOfInstL) len k) B len
        (List.replicate (evHydRun (sOfInstL is) (iOfInstL is) (ups.map iOfInstL) len) .ok ++ τ) =
        execRefX (k len') B' len' τ ∧
      Hydrated B0.1 B0.2 Bh.1 Bh.2 (pnOfL (sOfInstL is) len) (iOfInstL is) (hydLay (sOfInstL is) (iOfInstL is) len).1 ∧
      KEqL (iOfL pns) (iOfInstL cur) ∧ (ups ≠ [] → iOfL pns = iOfInstL cur) ∧
      B'.1 p = some { rp with children := pre ++ pns.map PN.pos } ∧
      (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧
      ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (B'.1.view f) = some ts ∧
        AEqL ts (aTL (stripL (iOfL pns))) ∧ (ups ≠ [] → AEqL ts (aOfTreeL (SvelteRender.Inst.viewL cur))) := by
  refine ⟨ssr_hydrate P S hL hP M hM g n sc ns is before after headBefore headAfter recover h hadm hh ht
    hb hhb hwf, shD_srvOfL M is (mount_eok P S.srv g n [] sc ns is h), ?_⟩
  obtain ⟨B0, Bh, B', len', pns, e1, e2, e3, -, -, hH, -, hk1, hk2, hpar, hfr, hv⟩ :=
    hydrate_run_store P S.srv n [] ns gr is cur ups hr (sOfInstL is) (claim_sOfL is) p len k B τ rp pre hp hk
      hpl hpre hprel hf
  exact ⟨B0, Bh, B', len', pns, e1.trans (e2.trans e3), hH, hk1, hk2, hpar, hfr, hv⟩

end e2e

end SvelteSSR.R1822St
