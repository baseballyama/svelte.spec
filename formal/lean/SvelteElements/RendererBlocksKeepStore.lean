/-
  Annex D.12 (SvelteElements): the update program keeps the store node of every node that the
  client model keeps, at every depth, along every run (sec-annex-d-elements-rblocks).

  * `resL_keep`: when the old layout and the new template have distinct identities and the new
    template is matched in the old one (`MatchL`), every node of the new layout whose identity is
    in `G` has the identity and store node of a node of the old layout.
  * `upd_keeps`: for an update of a reached instance with a greater generation, from a store with
    the invariant for a layout of the old instance, a node of the new layout keeps the store node
    of its old node exactly when the client model keeps the node (its identity is an old one), and
    gets a store node that did not exist before exactly when the client model creates it.
  * `run_update_keeps`: the same for the last update of every run of the client model, with the
    program of the whole run.
-/
import SvelteElements.RendererBlocksKeepUpdate

namespace SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Layouts and templates -/

mutual
theorem iOf_resP : ∀ (o : PN) (t : INode) (len : Nat), compat o t = true → iOf (resP o t len).1 = t
  | .text _ _ _, .text id s, _, h => by simp [compat] at h; simp [resP, iOf]
  | .elem _ _ _ _ _ cs, .elem id n as evs cs', len, h => by
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [resP, iOf, iOfL_resL cs cs' len]
  | .text _ _ _, .elem _ _ _ _ _, _, h => by simp [compat] at h
  | .elem _ _ _ _ _ _, .text _ _, _, h => by simp [compat] at h
theorem iOfL_resL : ∀ (avail : List PN) (news : List INode) (len : Nat), iOfL (resL avail news len).1 = news
  | _, [], _ => by simp [resL, iOfL]
  | avail, t :: ts, len => by
    cases hpk : pick t avail with
    | some q =>
      obtain ⟨o, rest⟩ := q
      obtain ⟨a, b, -, -, hc⟩ := Blk.pick_some t avail o rest hpk
      simp only [resL, hpk, iOfL]
      rw [iOf_resP o t len hc, iOfL_resL rest ts]
    | none =>
      simp only [resL, hpk, iOfL]
      rw [iOf_pnOf, iOfL_resL avail ts]
end

theorem mem_iOfL {o : INode} : ∀ {avail : List PN}, o ∈ iOfL avail → ∃ u ∈ avail, iOf u = o
  | [], h => by simp [iOfL] at h
  | u :: us, h => by
    simp only [iOfL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨v, hv, he⟩ := mem_iOfL h; exact ⟨v, by simp [hv], he⟩

theorem id_iOf : ∀ (u : PN), INode.id (iOf u) = u.id
  | .text _ _ _ => rfl
  | .elem _ _ _ _ _ _ => rfl

theorem idsI_head : ∀ (t : INode), t.id ∈ idsI t
  | .text _ _ => by simp [idsI, INode.id]
  | .elem _ _ _ _ _ => by simp [idsI, INode.id]

theorem map_id_sub : ∀ (avail : List PN), (avail.map PN.id).Sublist (idsIL (iOfL avail))
  | [] => by simp [iOfL, idsIL]
  | u :: us => by
    simp only [List.map_cons, iOfL, idsIL]
    cases u with
    | text id x s => simpa [PN.id, iOf, idsI] using map_id_sub us
    | elem id x n as evs cs =>
      simp only [PN.id, iOf, idsI, List.cons_append]
      exact ((map_id_sub us).trans (List.sublist_append_right _ _)).cons_cons id

theorem iOfL_eq_map : ∀ (l : List PN), iOfL l = l.map iOf
  | [] => rfl
  | u :: l => by show iOf u :: iOfL l = _; rw [iOfL_eq_map l]; rfl

theorem idsIL_iOfL_split {a b : List PN} {o : PN} :
    (idsIL (iOfL (a ++ o :: b))).Perm (idsI (iOf o) ++ idsIL (iOfL (a ++ b))) := by
  rw [iOfL_eq_map, iOfL_eq_map]
  simp only [List.map_append, List.map_cons, idsIL_append, idsIL]
  exact List.perm_append_comm_assoc _ _ _

theorem mem_idsI_of_idPosT {q : SvelteRender.NodeId × Nat} (u : PN) (h : q ∈ idPosT u) : q.1 ∈ idsI (iOf u) := by
  rw [← idPosT_fst]; exact List.mem_map.mpr ⟨q, h, rfl⟩

/-- A matched node whose identity is in `G` has an old node that `pick` can keep
    (sec-annex-d-elements-rblocks). -/
theorem match_witness {G : List SvelteRender.NodeId} {avail : List PN} {t : INode} (hm : MatchT G (iOfL avail) t)
    (hg : t.id ∈ G) : ∃ u ∈ avail, compat u t = true ∧
      ∀ (id : SvelteRender.NodeId) (x : Nat) (n : String) (as : List (String × String))
        (evs : List (String × Bool × Nat)) (cs : List PN) (id' : SvelteRender.NodeId) (n' : String)
        (as' : List (String × String)) (evs' : List (String × Bool × Nat)) (cs' : List INode),
        u = .elem id x n as evs cs → t = .elem id' n' as' evs' cs' → MatchL G (iOfL cs) cs' := by
  cases t with
  | text id s =>
    obtain ⟨s0, hs0⟩ := hm hg
    obtain ⟨u, hu, he⟩ := mem_iOfL hs0
    cases u with
    | text id0 x s1 =>
      simp only [iOf, INode.text.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, hu, by simp [compat], fun _ _ _ _ _ _ _ _ _ _ _ h _ => by cases h⟩
    | elem _ _ _ _ _ _ => simp [iOf] at he
  | elem id n as evs cs' =>
    obtain ⟨as0, evs0, cs0, hm0, hk⟩ := hm.1 hg
    obtain ⟨u, hu, he⟩ := mem_iOfL hm0
    cases u with
    | text _ _ _ => simp [iOf] at he
    | elem id1 x n1 as1 evs1 cs1 =>
      simp only [iOf, INode.elem.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨_, hu, by simp [compat], fun _ _ _ _ _ cs _ _ _ _ cs'' h1 h2 => ?_⟩
      injection h1 with _ _ _ _ _ h6
      injection h2 with _ _ _ _ h7
      rw [← h6, ← h7]; exact hk

theorem matchT_remove {G : List SvelteRender.NodeId} {a b : List PN} {o : PN} {t : INode}
    (hm : MatchT G (iOfL (a ++ o :: b)) t) (hne : t.id ≠ o.id) : MatchT G (iOfL (a ++ b)) t := by
  have key : ∀ w, w ∈ iOfL (a ++ o :: b) → INode.id w = t.id → w ∈ iOfL (a ++ b) := by
    intro w hw hid
    obtain ⟨u, hu, rfl⟩ := mem_iOfL hw
    simp only [List.mem_append, List.mem_cons] at hu
    have hu' : u ∈ a ∨ u ∈ b := by
      rcases hu with h | rfl | h
      · exact .inl h
      · exact absurd (by rw [← id_iOf]; exact hid.symm) hne
      · exact .inr h
    rw [iOfL_eq_map]; exact List.mem_map.mpr ⟨u, by simpa using hu', rfl⟩
  cases t with
  | text id s =>
    intro hg; obtain ⟨s0, hs0⟩ := hm hg
    exact ⟨s0, key _ hs0 rfl⟩
  | elem id n as evs cs =>
    refine ⟨fun hg => ?_, hm.2⟩
    obtain ⟨as0, evs0, cs0, hm0, hk⟩ := hm.1 hg
    exact ⟨as0, evs0, cs0, key _ hm0 rfl, hk⟩

/-! ## Kept nodes keep their store nodes -/

mutual
/-- `resL_keep` for a kept node (sec-annex-d-elements-rblocks). -/
theorem resP_keep (G : List SvelteRender.NodeId) : ∀ (t : INode) (o : PN) (len : Nat), compat o t = true →
    (idsI (iOf o)).Nodup → (idsI t).Nodup →
    (∀ (id : SvelteRender.NodeId) (x : Nat) (n : String) (as : List (String × String))
        (evs : List (String × Bool × Nat)) (cs : List PN) (id' : SvelteRender.NodeId) (n' : String)
        (as' : List (String × String)) (evs' : List (String × Bool × Nat)) (cs' : List INode),
        o = .elem id x n as evs cs → t = .elem id' n' as' evs' cs' → MatchL G (iOfL cs) cs') →
    ∀ q ∈ idPosT (resP o t len).1, q.1 ∈ G → q ∈ idPosT o
  | .text id s, .text id0 x s0, _, hc, _, _, _, q, hq, _ => by
    simp [compat] at hc; subst hc
    simpa [resP, idPosT] using hq
  | .elem id n as evs cs', .elem id0 x n0 as0 evs0 cs, len, hc, hn1, hn2, hk, q, hq, hg => by
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [resP, idPosT, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · exact .inl rfl
    · right
      simp only [iOf, idsI, List.nodup_cons] at hn1 hn2
      exact resL_keep G cs' cs len hn1.2 hn2.2 (hk _ _ _ _ _ _ _ _ _ _ _ rfl rfl) q hq hg
  | .text _ _, .elem _ _ _ _ _ _, _, hc, _, _, _, _, _, _ => by simp [compat] at hc
  | .elem _ _ _ _ _, .text _ _ _, _, hc, _, _, _, _, _, _ => by simp [compat] at hc

/-- **The update program keeps the store node of every matched node** (sec-custom-renderer-nodes,
    sec-renderer-objects, markup.expression-tag.update, if.update.same-branch, key.same,
    each.keyed.reuse, each.keyed.move, each.unkeyed.positional; sec-annex-d-elements-rblocks): when
    the identities of the old layout `avail` are distinct, so are those of the new template
    `news`, and `news` is matched in the template of `avail`, every node of the new layout, at any
    depth, whose identity is in `G` has the identity and store node of a node of `avail`. -/
theorem resL_keep (G : List SvelteRender.NodeId) : ∀ (news : List INode) (avail : List PN) (len : Nat),
    (idsIL (iOfL avail)).Nodup → (idsIL news).Nodup → MatchL G (iOfL avail) news →
    ∀ q ∈ idPosL (resL avail news len).1, q.1 ∈ G → q ∈ idPosL avail
  | [], _, _, _, _, _, q, hq, _ => by simp [resL, idPosL] at hq
  | t :: ts, avail, len, hna, hnn, hm, q, hq, hg => by
    simp only [idsIL] at hnn
    have hnn' := List.nodup_append.mp hnn
    simp only [MatchL] at hm
    have hout : t.id ∉ G → ∀ i ∈ idsI t, i ∉ G := by
      intro hn i hi
      cases t with
      | text id s => simp [idsI] at hi; subst hi; exact hn
      | elem id n as evs cs =>
        simp only [idsI, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact hn
        · exact hm.1.2 hn i hi
    cases hpk : pick t avail with
    | some qq =>
      obtain ⟨o0, rest⟩ := qq
      obtain ⟨a, b, hab, hrest, hc0⟩ := Blk.pick_some t avail o0 rest hpk
      have hres : resL avail (t :: ts) len =
          ((resP o0 t len).1 :: (resL rest ts (resP o0 t len).2).1, (resL rest ts (resP o0 t len).2).2) := by
        simp only [resL, hpk]
      rw [hres] at hq
      simp only [idPosL, List.mem_append] at hq
      subst hab; subst hrest
      have hperm := idsIL_iOfL_split (a := a) (b := b) (o := o0)
      have hna' := hperm.nodup_iff.mp hna
      have hnd := List.nodup_append.mp hna'
      rcases hq with hq | hq
      · by_cases htg : t.id ∈ G
        · obtain ⟨u, hu, hcu, hku⟩ := match_witness hm.1 htg
          have hmap : ((a ++ o0 :: b).map PN.id).Nodup := (map_id_sub _).nodup hna
          have hu0 : u = o0 := eq_of_id_nodup hmap hu (by simp)
            (by rw [compat_id u t hcu, compat_id o0 t hc0])
          subst hu0
          have := resP_keep G t u len hc0 hnd.1 hnn'.1 hku q hq hg
          exact mem_idPosL.mpr ⟨u, by simp, this⟩
        · exfalso
          have h1 := mem_idsI_of_idPosT _ hq
          rw [iOf_resP o0 t len hc0] at h1
          exact hout htg _ h1 hg
      · have hm' : MatchL G (iOfL (a ++ b)) ts := by
          have : ∀ (l : List INode), (∀ t' ∈ l, t'.id ≠ t.id) → MatchL G (iOfL (a ++ o0 :: b)) l →
              MatchL G (iOfL (a ++ b)) l := by
            intro l hl hml
            induction l with
            | nil => trivial
            | cons t' l ih =>
              exact ⟨matchT_remove hml.1 (by rw [compat_id o0 t hc0]; exact hl t' (by simp)),
                ih (fun t'' h'' => hl t'' (by simp [h''])) hml.2⟩
          refine this ts (fun t' ht' he => ?_) hm.2
          have h1 : t'.id ∈ idsIL ts := by
            have : ∀ (l : List INode), t' ∈ l → t'.id ∈ idsIL l := by
              intro l hl; induction l with
              | nil => simp at hl
              | cons w l ih =>
                simp only [idsIL, List.mem_append]
                rcases List.mem_cons.mp hl with rfl | hl
                · exact .inl (idsI_head _)
                · exact .inr (ih hl)
            exact this ts ht'
          exact hnn'.2.2 t.id (idsI_head t) t'.id h1 he.symm
        have := resL_keep G ts (a ++ b) _ hnd.2.1 hnn'.2.1 hm' q hq hg
        obtain ⟨u, hu, hq'⟩ := mem_idPosL.mp this
        refine mem_idPosL.mpr ⟨u, ?_, hq'⟩
        simp only [List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with h | h
        · exact .inl h
        · exact .inr (.inr h)
    | none =>
      have hres : resL avail (t :: ts) len =
          (pnOf t len :: (resL avail ts (len + sizeT (strip t))).1, (resL avail ts (len + sizeT (strip t))).2) := by
        simp only [resL, hpk]
      rw [hres] at hq
      simp only [idPosL, List.mem_append] at hq
      rcases hq with hq | hq
      · exfalso
        have htg : t.id ∉ G := by
          intro htg
          obtain ⟨u, hu, hcu, -⟩ := match_witness hm.1 htg
          rw [Blk.pick_none t avail hpk u hu] at hcu; cases hcu
        have h1 := mem_idsI_of_idPosT _ hq
        rw [iOf_pnOf] at h1
        exact hout htg _ h1 hg
      · exact resL_keep G ts avail _ hna hnn'.2.1 hm.2 q hq hg
end

end SvelteElements.Ext.Blk

namespace SvelteElements.Ext.Blk

open SvelteElements SvelteElements.Ext SvelteRender.BlkKeep

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {E : Type}

/-! ## Along runs -/

section client
variable {W : Type}

/-- **An update keeps exactly the store nodes of the nodes that the client model keeps**
    (sec-custom-renderer-nodes, sec-renderer-objects, renderer.construct.keyed-each,
    markup.expression-tag.update, if.update.same-branch, if.update.switch, key.same, key.change,
    each.keyed.reuse, each.keyed.move, each.keyed.insert, each.unkeyed.positional,
    svelte-element.tag-same, svelte-element.tag-change; sec-annex-d-elements-rblocks): let the
    store have the invariant for a layout of the instances `cur` that a run of the client model
    reached, and let an update of a greater generation give `cur'`. When SameValueZero is
    symmetric and transitive, the update program derived from `cur'` keeps the invariant, and every
    node of its layout, at any depth, either is a node of `cur` (the client model kept it) and has
    the same identity and store node as in the old layout, a store node that existed before, or is
    not (the client model created it in this update): then its identity has the generation of the
    update and its store node did not exist before the update and exists after it. -/
theorem upd_keeps (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    (n : Nat) (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat)
    (cur cur' : List (SvelteRender.Inst W)) (hr : SvelteRender.Reach P C n path ns g cur) (hlt : g < g')
    (sc : SvelteRender.Scope W) (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
    (p : Nat) (pns : List PN) (base len : Nat) (k : Nat → XProg String E) (B : XRef String)
    (τ : List (Out String E)) (rp : Rec Nat String) (pre : List Nat)
    (hI : Inv B.1 p rp pre base len pns) (hpi : iOfL pns = iOfInstL cur) :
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
  obtain ⟨hm, hn, hn'⟩ := reach_update_match P C HSV HTR hr hlt hu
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
      (by rw [hpi]; exact (idsI_instL_sub cur).nodup hn) ((idsI_instL_sub cur').nodup hn')
      (by rw [hpi]; exact hm) q hq hg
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
      rw [hpi] at this
      exact hg ((idsI_instL_sub cur).subset this)
    · exact hI.fresh q.2 h

end client

/-! ## The last update of a run -/

theorem resChain_snoc : ∀ (rest : List (List INode)) (pns : List PN) (X : List INode) (len : Nat),
    resChain pns (rest ++ [X]) len = resL (resChain pns rest len).1 X (resChain pns rest len).2
  | [], pns, X, len => by simp [resChain]
  | r :: rs, pns, X, len => by simp only [List.cons_append, resChain]; exact resChain_snoc rs _ X _

theorem evChain_snoc : ∀ (rest : List (List INode)) (pns : List PN) (X : List INode) (len : Nat),
    evChain pns (rest ++ [X]) len = evChain pns rest len + evL (resChain pns rest len).1 X
  | [], pns, X, len => by simp [evChain, resChain]
  | r :: rs, pns, X, len => by
    simp only [List.cons_append, evChain, resChain]
    rw [evChain_snoc rs _ X _]; omega

/-- The update programs of a chain up to its last template, then the update program of the last
    one (sec-annex-d-elements-rblocks). -/
theorem chain_last (p : Nat) (X : List INode) : ∀ (rest : List (List INode)) (pns : List PN) (base len : Nat)
    (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String)
    (pre : List Nat), Inv B.1 p rp pre base len pns →
    ∃ B1, Inv B1.1 p rp pre base (resChain pns rest len).2 (resChain pns rest len).1 ∧
      execRefX (updChain p pns (rest ++ [X]) len k) B len (List.replicate (evChain pns rest len) .ok ++ τ) =
        execRefX (updL p (resChain pns rest len).1 X (resChain pns rest len).2 k) B1 (resChain pns rest len).2 τ
  | [], pns, base, len, k, B, τ, rp, pre, hI => ⟨B, hI, by simp [updChain, evChain, resChain]⟩
  | r :: rs, pns, base, len, k, B, τ, rp, pre, hI => by
    obtain ⟨B1, h1, h2, -, -, -⟩ := inv_upd p pns r base len
      (fun len' => updChain p (resL pns r len).1 (rs ++ [X]) len' k) B
      (List.replicate (evChain (resL pns r len).1 rs (resL pns r len).2) .ok ++ τ) rp pre hI
    obtain ⟨B2, g1, g2⟩ := chain_last p X rs (resL pns r len).1 base (resL pns r len).2 k B1 τ rp pre h2
    refine ⟨B2, g1, ?_⟩
    simp only [List.cons_append, updChain, evChain, resChain]
    rw [rep_add, List.append_assoc, h1]
    exact g2

section client
variable {W : Type}

/-- **Along every run, the last update keeps exactly the store nodes of the nodes that the client
    model keeps** (renderer.mount.target, sec-custom-renderer-nodes, sec-renderer-objects,
    renderer.construct.keyed-each, markup.expression-tag.update, if.update.same-branch,
    if.update.switch, key.same, key.change, each.keyed.reuse, each.keyed.move, each.keyed.insert,
    each.unkeyed.positional, svelte-element.tag-same, svelte-element.tag-change, sec-effects;
    sec-annex-d-elements-rblocks): for every run of the client model (`CRun`, a mount and updates)
    followed by an update of a greater generation, and SameValueZero symmetric and transitive, the
    program derived from the whole run runs on the reference store through a store `B1` with the
    invariant for a layout `pns` of the instances before the last update, to a store `B2` with the
    invariant for its layout of the last instances. Every node of that layout, at any depth, that
    the client model kept has the identity and store node of a node of `pns` (it is not
    recreated), and every node it created has a store node that did not exist in `B1`. -/
theorem run_update_keeps (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
    (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
    (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
    (n : Nat) (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat)
    (first cur cur' : List (SvelteRender.Inst W)) (ups : List (List (SvelteRender.Inst W)))
    (hr : CRun P C n path ns g first ups cur) (hlt : g < g') (sc : SvelteRender.Scope W)
    (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (B1 B2 : XRef String) (len1 : Nat) (pns : List PN),
      execRefX (runProg p (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len k) B len
        (List.replicate (evRun (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len) .ok ++ τ) =
        execRefX (k (resL pns (iOfInstL cur') len1).2) B2 (resL pns (iOfInstL cur') len1).2 τ ∧
      Inv B1.1 p rp pre len len1 pns ∧ iOfL pns = iOfInstL cur ∧
      Inv B2.1 p rp pre len (resL pns (iOfInstL cur') len1).2 (resL pns (iOfInstL cur') len1).1 ∧
      iOfL (resL pns (iOfInstL cur') len1).1 = iOfInstL cur' ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len1).1, q.1 ∈ SvelteRender.Inst.idsL cur →
        q ∈ idPosL pns ∧ B1.1 q.2 ≠ none) ∧
      (∀ q ∈ idPosL (resL pns (iOfInstL cur') len1).1, q.1 ∉ SvelteRender.Inst.idsL cur →
        q.1.1 = g' ∧ B1.1 q.2 = none ∧ B2.1 q.2 ≠ none) := by
  obtain ⟨B0, m1, m2, -⟩ := inv_mount p (iOfInstL first) len
    (fun len' => updChain p (pnOfL (iOfInstL first) len) (ups.map iOfInstL ++ [iOfInstL cur']) len' k) B
    (List.replicate (evChain (pnOfL (iOfInstL first) len) (ups.map iOfInstL ++ [iOfInstL cur'])
      (len + sizeL (stripL (iOfInstL first)))) .ok ++ τ) rp pre hp hk hpl hpre hprel hf
  obtain ⟨B1, c1, c2⟩ := chain_last p (iOfInstL cur') (ups.map iOfInstL) (pnOfL (iOfInstL first) len) len
    (len + sizeL (stripL (iOfInstL first))) k B0
    (List.replicate (evL (resChain (pnOfL (iOfInstL first) len) (ups.map iOfInstL)
      (len + sizeL (stripL (iOfInstL first)))).1 (iOfInstL cur')) .ok ++ τ) rp pre m2
  have hpi : iOfL (resChain (pnOfL (iOfInstL first) len) (ups.map iOfInstL)
      (len + sizeL (stripL (iOfInstL first)))).1 = iOfInstL cur := by
    obtain ⟨B', _, _, h3, _⟩ := chain_ref p (ups.map iOfInstL) (pnOfL (iOfInstL first) len) len
      (len + sizeL (stripL (iOfInstL first))) k B0 τ rp pre m2
    rw [h3, iOfL_pnOfL, lastOr_map, cRun_last hr]
  obtain ⟨B2, u1, u2, u3, u4, u5⟩ := upd_keeps P C HSV HTR n path ns g g' cur cur' (cRun_reach hr) hlt sc hu
    p _ len _ k B1 τ rp pre c1 hpi
  refine ⟨B1, B2, _, _, ?_, c1, hpi, u2, u3, u4, u5⟩
  have hm : (ups ++ [cur']).map iOfInstL = ups.map iOfInstL ++ [iOfInstL cur'] := by simp
  rw [hm]
  simp only [runProg, evRun]
  rw [rep_add, List.append_assoc, m1, evChain_snoc, rep_add, List.append_assoc, c2, u1]

end client

end SvelteElements.Ext.Blk
