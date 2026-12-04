/-
  Annex D.12 (SvelteElements): the update program of `RendererBlocks.lean` on the reference store
  (sec-annex-d-elements-rblocks): `removeAll_ref` (the destruction of the old nodes that no new
  node kept), `patchP_ref` (a kept node) and `updL_ref` (the children of a node).
-/
import SvelteElements.RendererBlocksStore

namespace SvelteElements.Ext.Blk

open SvelteElements SvelteElements.Ext

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## `pick` -/

theorem pick_some (t : INode) : ∀ (avail : List PN) (o : PN) (rest : List PN),
    pick t avail = some (o, rest) → ∃ a b, avail = a ++ o :: b ∧ rest = a ++ b ∧ compat o t = true
  | [], _, _, h => by simp [pick] at h
  | u :: us, o, rest, h => by
    simp only [pick] at h
    by_cases hc : compat u t = true
    · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], us, rfl, rfl, hc⟩
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      cases hq : pick t us with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, b, h1, h2, h3⟩ := pick_some t us q.1 q.2 (by rw [hq])
        exact ⟨u :: a, b, by simp [h1], by simp [h2], h3⟩

theorem pick_none (t : INode) : ∀ (avail : List PN), pick t avail = none → ∀ o ∈ avail, compat o t = false
  | [], _, o, ho => by simp at ho
  | u :: us, h, o, ho => by
    simp only [pick] at h
    by_cases hc : compat u t = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at h
      rcases List.mem_cons.mp ho with rfl | ho
      · simpa using hc
      · exact pick_none t us h o ho

/-! ## Positions -/

theorem map_pos_sublist : ∀ (ts : List PN), (ts.map PN.pos).Sublist (posL ts)
  | [] => by simp [posL]
  | t :: ts => by
    simp only [List.map_cons, posL]
    cases t with
    | text id x s => simp [PN.pos, posT]; exact map_pos_sublist ts
    | elem id x n as evs cs =>
      simp only [PN.pos, posT, List.cons_append]
      exact (map_pos_sublist ts).trans (List.sublist_append_right _ _) |>.cons_cons x

theorem mem_idPosL {q : SvelteRender.NodeId × Nat} : ∀ {ts : List PN}, q ∈ idPosL ts ↔ ∃ t ∈ ts, q ∈ idPosT t
  | [] => by simp [idPosL]
  | t :: ts => by simp [idPosL, mem_idPosL (ts := ts)]

theorem posT_sub_avail {a b : List PN} {o : PN} : ∀ y ∈ posT o, y ∈ posL (a ++ o :: b) := by
  intro y hy; exact mem_posL.mpr ⟨o, by simp, hy⟩

theorem posL_rest_sub {a b : List PN} {o : PN} : ∀ y ∈ posL (a ++ b), y ∈ posL (a ++ o :: b) := by
  intro y hy
  obtain ⟨t, ht, hy⟩ := mem_posL.mp hy
  simp only [List.mem_append] at ht
  exact mem_posL.mpr ⟨t, by simp only [List.mem_append, List.mem_cons]; exact ht.elim .inl (fun h => .inr (.inr h)), hy⟩

theorem nodup_avail_split {a b : List PN} {o : PN} (h : (posL (a ++ o :: b)).Nodup) :
    (posT o).Nodup ∧ (posL (a ++ b)).Nodup ∧ ∀ y ∈ posT o, y ∉ posL (a ++ b) := by
  rw [posL_append, posL] at h
  have h' : (posT o ++ (posL a ++ posL b)).Nodup := by
    have : (posL a ++ (posT o ++ posL b)).Perm (posT o ++ (posL a ++ posL b)) := by
      exact List.perm_append_comm_assoc _ _ _ |>.trans (by simp)
    exact this.nodup_iff.mp h
  refine ⟨(List.nodup_append.mp h').1, ?_, ?_⟩
  · rw [posL_append]; exact (List.nodup_append.mp h').2.1
  · intro y hy hm
    rw [posL_append] at hm
    exact (List.nodup_append.mp h').2.2 y hy y hm rfl

/-! ## Removing the nodes that no new node kept -/

variable {E : Type}

/-- **The destruction of the old nodes that no new node kept** (sec-renderer-objects `remove`,
    renderer.event.no-remove-on-destroy; sec-annex-d-elements-rblocks): `remove` of each of them
    leaves the other children of `p` in order, detaches them, and changes no other node. -/
theorem removeAll_ref (p : Nat) (k : XProg String E) (len : Nat) (τ : List (Out String E)) :
    ∀ (avail : List PN) (B : XRef String) (rp : Rec Nat String) (pre dn : List Nat),
    B.1 p = some rp → rp.children = pre ++ avail.map PN.pos ++ dn → rp.children.Nodup →
    LaysPL B.1 p avail → (posL avail).Nodup → p ∉ posL avail →
    ∃ st', execRefX (removeAll (avail.map PN.pos) k) B len τ = execRefX k (st', B.2) len τ ∧
      st' p = some { rp with children := pre ++ dn } ∧
      ∀ y, y ≠ p → y ∉ avail.map PN.pos → st' y = B.1 y
  | [], B, rp, pre, dn, hp, hc, _, _, _, _ => by
    refine ⟨B.1, by simp [removeAll], ?_, fun _ _ _ => rfl⟩
    simp only [List.map_nil, List.append_nil] at hc
    rw [hp, ← hc]
  | o :: os, B, rp, pre, dn, hp, hc, hnd, hL, hnp, hpn => by
    simp only [LaysPL] at hL
    obtain ⟨ro, hro, hpar, hfr⟩ := laysP_rec o hL.1
    have hop : o.pos ≠ p := fun e => hpn (by rw [← e]; exact mem_posL.mpr ⟨o, by simp, pos_mem_posT o⟩)
    have hst := remove_child B.1 p o.pos ro rp hro hpar hp hop
    have ht : B.1.hasType o.pos [.fragment, .element, .text, .comment] = true := by
      rw [hasType_of _ _ _ hro]; cases h : ro.kind.type <;> simp_all
    have hnpre : o.pos ∉ pre := by
      intro hm; rw [hc, List.append_assoc] at hnd
      exact (List.nodup_append.mp hnd).2.2 o.pos hm o.pos (by simp) rfl
    have hc' : eraseN o.pos rp.children = pre ++ os.map PN.pos ++ dn := by
      rw [hc, List.append_assoc, eraseN_append_not_mem _ _ _ hnpre]
      simp [eraseN_cons_self]
    have hnd' : (pre ++ os.map PN.pos ++ dn).Nodup := by
      rw [hc] at hnd
      have : (pre ++ (o :: os).map PN.pos ++ dn).Perm (o.pos :: (pre ++ os.map PN.pos ++ dn)) := by
        simp only [List.map_cons, List.append_assoc, List.cons_append]
        exact List.perm_middle
      exact (List.nodup_cons.mp (this.nodup_iff.mp hnd)).2
    have hnd2 : (posL os).Nodup := by
      simp only [posL] at hnp; exact (List.nodup_append.mp hnp).2.1
    have hdisj : o.pos ∉ posL os := by
      simp only [posL] at hnp
      intro hm
      exact (List.nodup_append.mp hnp).2.2 o.pos (pos_mem_posT o) o.pos hm rfl
    have hL' : LaysPL (B.1.remove o.pos) p os := laysPL_frame os hL.2 (fun y hy => by
      rw [hst]
      have : y ≠ o.pos := fun e => hdisj (e ▸ hy)
      have : y ≠ p := fun e => hpn (by simp [posL]; exact .inr (e ▸ hy))
      simp [*])
    obtain ⟨st', h1, h2, h3⟩ := removeAll_ref p k len τ os (B.1.remove o.pos, B.2)
      { rp with children := eraseN o.pos rp.children } pre dn
      (by show B.1.remove o.pos p = _; rw [hst]; simp [hop.symm]) (by simpa using hc') (by simpa [hc'] using hnd') hL' hnd2
      (fun h => hpn (by simp [posL]; exact .inr h))
    refine ⟨st', ?_, ?_, ?_⟩
    · simp only [List.map_cons, removeAll, execRefX, ht, ite_true]; exact h1
    · rw [h2]
    · intro y hyp hy
      rw [h3 y hyp (fun h => hy (by simp [h]))]
      show B.1.remove o.pos y = _
      rw [hst]
      have : y ≠ o.pos := fun e => hy (by simp [e])
      simp [this, hyp]

/-! ## The update program -/

theorem compat_text {id x : _} {s0 : String} {t : INode} (h : compat (.text id x s0) t = true) :
    ∃ s, t = .text id s := by
  cases t with
  | text id' s => simp [compat] at h; exact ⟨s, by rw [h]⟩
  | elem _ _ _ _ _ => simp [compat] at h

theorem compat_elem {id x n as evs cs} {t : INode} (h : compat (.elem id x n as evs cs) t = true) :
    ∃ as' evs' cs', t = .elem id n as' evs' cs' := by
  cases t with
  | text _ _ => simp [compat] at h
  | elem id' n' as' evs' cs' =>
    simp [compat] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact ⟨as', evs', cs', rfl⟩

mutual
/-- **The update of a kept node** (markup.expression-tag.update, attr.runtime.update,
    renderer.attr.nullish, sec-renderer-objects; sec-annex-d-elements-rblocks): when the store lays
    out `o` under `par` and `t` has the identity and kind of `o`, `patchP o t` runs to its
    continuation with the store laying out the new node at the same store node, every node
    outside `o` unchanged, and the nodes of the result either those of `o`, with the same
    identities, or new. -/
theorem patchP_ref : ∀ (t : INode) (o : PN) (len : Nat) (k : Nat → XProg String E) (B : XRef String)
    (τ : List (Out String E)) (par : Nat),
    compat o t = true → LaysP B.1 par o → (posT o).Nodup → (∀ y ∈ posT o, y < len) → Fresh B.1 len →
    ∃ B', execRefX (patchP o t len k) B len (List.replicate (evP o t) .ok ++ τ) =
        execRefX (k (resP o t len).2) B' (resP o t len).2 τ ∧
      LaysP B'.1 par (resP o t len).1 ∧ (resP o t len).1.pos = o.pos ∧
      (∀ y, y < len → y ∉ posT o → B'.1 y = B.1 y) ∧
      Fresh B'.1 (resP o t len).2 ∧ len ≤ (resP o t len).2 ∧
      (∀ y ∈ posT (resP o t len).1, y ∈ posT o ∨ (len ≤ y ∧ y < (resP o t len).2)) ∧
      (posT (resP o t len).1).Nodup ∧ iOf (resP o t len).1 = t ∧
      (∀ q ∈ idPosT (resP o t len).1, q ∈ idPosT o ∨ len ≤ q.2)
  | .text id' s, .text id x s0, len, k, B, τ, par, hc, hL, _, hlt, hf => by
    simp [compat] at hc
    subst hc
    simp only [LaysP] at hL
    obtain ⟨r, h1, h2, h3⟩ := hL
    have ht : B.1.hasType x [.text] = true := by rw [hasType_of _ _ _ h1, h2]; rfl
    refine ⟨(B.1.setText x s, B.2), ?_, ?_, rfl, ?_, ?_, Nat.le_refl _, ?_, ?_, rfl, ?_⟩
    · simp [patchP, evP, resP, execRefX, ht]
    · simp only [resP, LaysP]
      exact ⟨{ r with kind := .text s }, by simp [Store.setText, Store.upd, h1, h2, Kind.withText], rfl, h3⟩
    · intro y _ hy
      have : y ≠ x := fun e => hy (by simp [posT, e])
      simp [Store.setText, Store.upd, this]
    · intro j hj
      have := hlt x (by simp [posT])
      simp only [resP] at hj
      have hjx : j ≠ x := by omega
      simp [Store.setText, Store.upd, hjx, hf j hj]
    · intro y hy; simp [resP, posT] at hy; simp [posT, hy]
    · simp [resP, posT]
    · intro q hq; simp [resP, idPosT] at hq; simp [idPosT, hq]
  | .elem id' n' as' evs' cs', .elem id x n as evs cs, len, k, B, τ, par, hc, hL, hnd, hlt, hf => by
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hid, hn⟩ := hc
    subst hid; subst hn
    simp only [LaysP] at hL
    obtain ⟨r, as0, h1, h2, h3, h4, h5, h6⟩ := hL
    simp only [posT, List.nodup_cons] at hnd
    obtain ⟨hxn, hnd⟩ := hnd
    have hxl : x < len := hlt x (by simp [posT])
    have hcl : ∀ y ∈ posL cs, y < len := fun y hy => hlt y (by simp [posT, hy])
    obtain ⟨as1, ha1, ha2⟩ := attrPatch_ref' x as as' (updL x cs cs' len k) B len
      (List.replicate (evL cs cs') .ok ++ τ) r n as0 h1 h2 (fun j => by rw [h3 j, getAttr_setAll])
    obtain ⟨st1, hS1⟩ : ∃ st1, B.1.upd x (fun r => { r with kind := .element n as1 }) = st1 := ⟨_, rfl⟩
    have hx1 : st1 x = some { r with kind := .element n as1 } := by rw [← hS1]; simp [Store.upd, h1]
    have hfr1 : ∀ y, y ≠ x → st1 y = B.1 y := by intro y hy; rw [← hS1]; simp [Store.upd, hy]
    have hL1 : LaysPL st1 x cs := laysPL_frame cs h6 (fun y hy => hfr1 y (fun e => hxn (e ▸ hy)))
    have hchn : (cs.map PN.pos).Nodup := (map_pos_sublist cs).nodup hnd
    obtain ⟨B2, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := updL_ref cs' x cs len k (st1, B.2) τ
      { r with kind := .element n as1 } [] [] hx1 (Or.inl rfl) (by simp [h4]) (by simpa [h4] using hchn)
      (by intro c hc; simp [h4] at hc; obtain ⟨t, ht, rfl⟩ := hc
          exact hcl _ (mem_posL.mpr ⟨t, ht, pos_mem_posT t⟩))
      hL1 hnd hxn hxl hcl (fun j hj => by show st1 j = none; rw [hfr1 j (by omega)]; exact hf j hj)
    refine ⟨B2, ?_, ?_, rfl, ?_, hb5, hb6, ?_, ?_, ?_, ?_⟩
    · simp only [patchP, evP, resP]
      rw [ha1, hS1]; exact hb1
    · simp only [resP, LaysP]
      refine ⟨_, as1, hb2, rfl, fun j => by rw [ha2 j, getAttr_setAll], by simp, by simpa using h5, hb3⟩
    · intro y hy hyo
      simp only [posT, List.mem_cons, not_or] at hyo
      rw [hb4 y hy hyo.1 hyo.2]
      exact hfr1 y hyo.1
    · intro y hy
      simp only [resP, posT, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy
      · exact .inl (.inl rfl)
      · rcases hb7 y hy with h | h
        · exact .inl (.inr h)
        · exact .inr h
    · simp only [resP, posT, List.nodup_cons]
      refine ⟨fun hm => ?_, hb8⟩
      rcases hb7 x hm with h | h
      · exact hxn h
      · omega
    · simp [resP, iOf, hb9]
    · intro q hq
      simp only [resP, idPosT, List.mem_cons] at hq ⊢
      rcases hq with rfl | hq
      · exact .inl (.inl rfl)
      · rcases hb10 q hq with h | h
        · exact .inl (.inr h)
        · exact .inr h
  | .text _ _, .elem _ _ _ _ _ _, _, _, _, _, _, hc, _, _, _, _ => by simp [compat] at hc
  | .elem _ _ _ _ _, .text _ _ _, _, _, _, _, _, hc, _, _, _, _ => by simp [compat] at hc

/-- **The update of the children of a node** (sec-custom-renderer-nodes, sec-renderer-objects,
    if.update.switch, key.change, each.keyed.insert, each.keyed.move, each.keyed.remove,
    svelte-element.tag-change, markup.expression-tag.update, attr.runtime.update;
    sec-annex-d-elements-rblocks): when the children of `p` are `pre`, the store nodes of the
    available old nodes `avail` (which the store lays out under `p`) and `dn`, the program
    `updL p avail news` runs to its continuation with the children of `p` being `pre`, `dn` and the
    store nodes of the new layout, which the store lays out under `p` and shows `news`; every
    other node that existed and is not in `avail` is unchanged; the nodes of the new layout are
    distinct, and each is a node of `avail` with the same identity or a new node. -/
theorem updL_ref : ∀ (news : List INode) (p : Nat) (avail : List PN) (len : Nat)
    (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String)
    (pre dn : List Nat),
    B.1 p = some rp → rp.kind.type = .element ∨ rp.kind.type = .fragment →
    rp.children = pre ++ avail.map PN.pos ++ dn → rp.children.Nodup → (∀ c ∈ rp.children, c < len) →
    LaysPL B.1 p avail → (posL avail).Nodup → p ∉ posL avail → p < len →
    (∀ y ∈ posL avail, y < len) → Fresh B.1 len →
    ∃ B', execRefX (updL p avail news len k) B len (List.replicate (evL avail news) .ok ++ τ) =
        execRefX (k (resL avail news len).2) B' (resL avail news len).2 τ ∧
      B'.1 p = some { rp with children := pre ++ dn ++ (resL avail news len).1.map PN.pos } ∧
      LaysPL B'.1 p (resL avail news len).1 ∧
      (∀ y, y < len → y ≠ p → y ∉ posL avail → B'.1 y = B.1 y) ∧
      Fresh B'.1 (resL avail news len).2 ∧ len ≤ (resL avail news len).2 ∧
      (∀ y ∈ posL (resL avail news len).1, y ∈ posL avail ∨ (len ≤ y ∧ y < (resL avail news len).2)) ∧
      (posL (resL avail news len).1).Nodup ∧ iOfL (resL avail news len).1 = news ∧
      (∀ q ∈ idPosL (resL avail news len).1, q ∈ idPosL avail ∨ len ≤ q.2)
  | [], p, avail, len, k, B, τ, rp, pre, dn, hp, _, hc, hnd, _, hL, hnp, hpn, _, _, hf => by
    obtain ⟨st', h1, h2, h3⟩ := removeAll_ref p (k len) len τ avail B rp pre dn hp hc hnd hL hnp hpn
    refine ⟨(st', B.2), ?_, by simpa [resL] using h2, by simp [resL, LaysPL], ?_, ?_, Nat.le_refl _,
      by simp [resL, posL], by simp [resL, posL], rfl, by simp [resL, idPosL]⟩
    · simp only [updL, evL, resL, List.replicate_zero, List.nil_append]; exact h1
    · intro y _ hyp hy
      exact h3 y hyp (fun hm => hy (map_pos_sublist avail |>.subset hm))
    · intro j hj
      simp only [resL] at hj
      have : j ∉ avail.map PN.pos := fun hm => by
        have := hL; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        exact absurd (‹∀ y ∈ posL avail, y < len› _ (mem_posL.mpr ⟨t, ht, pos_mem_posT t⟩)) (by omega)
      have hjp : j ≠ p := by omega
      show st' j = none
      rw [h3 j hjp this]; exact hf j hj
  | t :: ts, p, avail, len, k, B, τ, rp, pre, dn, hp, hpk, hc, hnd, hcl, hL, hnp, hpn, hpl, hal, hf => by
    cases hpk' : pick t avail with
    | some q =>
      obtain ⟨o, rest⟩ := q
      obtain ⟨a, b, rfl, rfl, hcomp⟩ := pick_some t avail o rest hpk'
      obtain ⟨hndo, hndr, hdisj⟩ := nodup_avail_split hnp
      have hLo : LaysP B.1 p o := laysPL_mem hL (by simp)
      have holt : ∀ y ∈ posT o, y < len := fun y hy => hal y (posT_sub_avail y hy)
      have hpo : p ∉ posT o := fun hm => hpn (posT_sub_avail p hm)
      obtain ⟨B1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := patchP_ref t o len
        (fun len' => .insert p o.pos none (updL p (a ++ b) ts len' k)) B
        (List.replicate (evL (a ++ b) ts) .ok ++ τ) p hcomp hLo hndo holt hf
      -- abbreviations
      have hp1 : B1.1 p = some rp := by rw [h4 p hpl hpo]; exact hp
      obtain ⟨rx, hrx, hrxp, hrxk⟩ := laysP_rec _ h2
      rw [h3] at hrx
      have hop : o.pos ≠ p := fun e => hpo (e ▸ pos_mem_posT o)
      have hok := okInsertX_child B1.1 p o.pos rx rp hrx hrxk hp1 hpk hop
      have hst := insertX_child B1.1 p o.pos rx rp hrx hrxk hrxp hp1 hop
      have hnpre : o.pos ∉ pre ++ a.map PN.pos := by
        intro hm; rw [hc] at hnd
        have hnd' : ((pre ++ a.map PN.pos) ++ (o.pos :: b.map PN.pos ++ dn)).Nodup := by
          simpa [List.append_assoc] using hnd
        exact (List.nodup_append.mp hnd').2.2 o.pos hm o.pos (by simp) rfl
      have hc2 : eraseN o.pos rp.children ++ [o.pos] = pre ++ (a ++ b).map PN.pos ++ (dn ++ [o.pos]) := by
        rw [hc]
        have : pre ++ (a ++ o :: b).map PN.pos ++ dn = (pre ++ a.map PN.pos) ++ (o.pos :: (b.map PN.pos ++ dn)) := by
          simp
        rw [this, eraseN_append_not_mem _ _ _ hnpre, eraseN_cons_self]
        simp
      have hperm : (pre ++ (a ++ o :: b).map PN.pos ++ dn).Perm (pre ++ (a ++ b).map PN.pos ++ (dn ++ [o.pos])) := by
        simp only [List.map_append, List.map_cons, List.append_assoc]
        refine List.Perm.append_left pre (List.Perm.append_left _ ?_)
        exact List.perm_middle.trans (List.perm_append_comm (l₁ := [o.pos]))
          |>.trans (by simp)
      obtain ⟨len1, hlen1⟩ : ∃ l, l = (resP o t len).2 := ⟨_, rfl⟩
      have hf2 : Fresh (B1.1.insertX p o.pos none) len1 := by
        intro j hj; rw [hst]; rw [← hlen1] at h5
        have := hal o.pos (posT_sub_avail _ (pos_mem_posT o))
        simp [show j ≠ o.pos by omega, show j ≠ p by omega, h5 j hj]
      have hLr0 : LaysPL B.1 p (a ++ b) := by
        rw [laysPL_append] at hL ⊢
        simp only [LaysPL] at hL
        exact ⟨hL.1, hL.2.2⟩
      have hLr1 : LaysPL B1.1 p (a ++ b) := laysPL_frame (a ++ b) hLr0
        (fun y hy => h4 y (hal y (posL_rest_sub y hy)) (fun hm => hdisj y hm hy))
      have hLr : LaysPL (B1.1.insertX p o.pos none) p (a ++ b) := laysPL_frame (a ++ b) hLr1
        (fun y hy => by
          rw [hst]
          have h1' : y ≠ o.pos := fun e => hdisj y (e ▸ pos_mem_posT o) hy
          have h2' : y ≠ p := fun e => hpn (e ▸ posL_rest_sub y hy)
          simp [h1', h2'])
      obtain ⟨B3, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := updL_ref ts p (a ++ b) len1 k
        (B1.1.insertX p o.pos none, B1.2) τ { rp with children := eraseN o.pos rp.children ++ [o.pos] }
        pre (dn ++ [o.pos]) (by show B1.1.insertX p o.pos none p = _; rw [hst]; simp [hop.symm]) hpk hc2
        (by rw [hc2]; exact hperm.nodup_iff.mp (hc ▸ hnd))
        (by
          intro c hcm; rw [hc2] at hcm
          have hcm' : c ∈ pre ++ (a ++ o :: b).map PN.pos ++ dn := hperm.symm.subset hcm
          rw [← hc] at hcm'
          have := hcl c hcm'; rw [hlen1]; omega)
        hLr hndr (fun hm => hpn (posL_rest_sub p hm)) (by rw [hlen1]; omega)
        (fun y hy => by have := hal y (posL_rest_sub y hy); rw [hlen1]; omega) hf2
      subst hlen1
      have hres : resL (a ++ o :: b) (t :: ts) len =
          ((resP o t len).1 :: (resL (a ++ b) ts (resP o t len).2).1, (resL (a ++ b) ts (resP o t len).2).2) := by
        simp only [resL, hpk']
      rw [hres]
      refine ⟨B3, ?_, ?_, ?_, ?_, g5, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [updL, evL, hpk']
        rw [rep_add, List.append_assoc, h1]
        simp only [execRefX, hok, ite_true]
        exact g1
      · rw [g2]; simp [h3]
      · simp only [LaysPL]
        have hx2 : LaysP (B1.1.insertX p o.pos none) p (resP o t len).1 := laysP_frame _ h2 (fun y hy => by
          rw [hst]
          have : y ≠ p := fun e => by
            rcases h7 y hy with h | h
            · exact hpo (e ▸ h)
            · omega
          by_cases hyx : y = o.pos
          · subst hyx; simp [hrx]
          · simp [hyx, this])
        refine ⟨laysP_frame _ hx2 (fun y hy => ?_), g3⟩
        have hyl : y < (resP o t len).2 := by
          rcases h7 y hy with h | h
          · have := holt y h; omega
          · exact h.2
        have hyp : y ≠ p := fun e => by
          rcases h7 y hy with h | h
          · exact hpo (e ▸ h)
          · omega
        have hyr : y ∉ posL (a ++ b) := fun hm => by
          rcases h7 y hy with h | h
          · exact hdisj y h hm
          · have := hal y (posL_rest_sub y hm); omega
        exact g4 y hyl hyp hyr
      · intro y hy hyp hya
        have hyr : y ∉ posL (a ++ b) := fun hm => hya (posL_rest_sub y hm)
        have hyo : y ∉ posT o := fun hm => hya (posT_sub_avail y hm)
        rw [g4 y (by omega) hyp hyr]
        show (B1.1.insertX p o.pos none) y = _
        rw [hst]
        have : y ≠ o.pos := fun e => hyo (e ▸ pos_mem_posT o)
        simp [this, hyp, h4 y hy hyo]
      · intro y hy
        simp only [posL, List.mem_append] at hy
        rcases hy with hy | hy
        · rcases h7 y hy with h | h
          · exact .inl (posT_sub_avail y h)
          · exact .inr ⟨h.1, by omega⟩
        · rcases g7 y hy with h | h
          · exact .inl (posL_rest_sub y h)
          · exact .inr ⟨by omega, h.2⟩
      · simp only [posL]
        refine List.nodup_append.mpr ⟨h8, g8, ?_⟩
        intro y hy z hz hyz
        subst hyz
        rcases h7 y hy with h | h
        · rcases g7 y hz with h' | h'
          · exact hdisj y h h'
          · have := holt y h; omega
        · rcases g7 y hz with h' | h'
          · have := hal y (posL_rest_sub y h'); omega
          · omega
      · simp [iOfL, h9, g9]
      · intro q hq
        simp only [idPosL, List.mem_append] at hq
        rcases hq with hq | hq
        · rcases h10 q hq with h | h
          · exact .inl (mem_idPosL.mpr ⟨o, by simp, h⟩)
          · exact .inr h
        · rcases g10 q hq with h | h
          · obtain ⟨u, hu, hq⟩ := mem_idPosL.mp h
            exact .inl (mem_idPosL.mpr ⟨u, by simp at hu ⊢; exact hu.elim .inl (fun h => .inr (.inr h)), hq⟩)
          · exact .inr (by omega)
    | none =>
      have hs := sizeT_pos t
      obtain ⟨B1, h1, h2, h3, h4, h5⟩ := mountP_ref (E := E) p t len (fun len' => updL p avail ts len' k) B
        (List.replicate (evL avail ts) .ok ++ τ) rp hp hpk hpl hf
      have hLa : LaysPL B1.1 p avail := laysPL_frame avail hL (fun y hy =>
        h3 y (hal y hy) (fun e => hpn (e ▸ hy)))
      obtain ⟨B3, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := updL_ref ts p avail (len + sizeT (strip t)) k
        B1 τ { rp with children := rp.children ++ [len] } pre (dn ++ [len]) h2 hpk (by simp [hc])
        (by
          refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
          intro c hc' d hd e; simp at hd; subst hd; subst e; have := hcl c hc'; omega)
        (by intro c hc'; simp at hc'; rcases hc' with h | h
            · have := hcl c h; omega
            · omega)
        hLa hnp hpn (by omega) (fun y hy => by have := hal y hy; omega) h4
      have hres : resL avail (t :: ts) len =
          (pnOf t len :: (resL avail ts (len + sizeT (strip t))).1, (resL avail ts (len + sizeT (strip t))).2) := by
        simp only [resL, hpk']
      rw [hres]
      refine ⟨B3, ?_, ?_, ?_, ?_, g5, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [updL, evL, hpk']
        rw [rep_add, List.append_assoc, h1]
        exact g1
      · rw [g2]; simp [pnOf_pos]
      · simp only [LaysPL]
        refine ⟨laysP_frame _ h5 (fun y hy => ?_), g3⟩
        have := posT_pnOf t len y hy
        exact g4 y (by omega) (by omega) (fun hm => by have := hal y hm; omega)
      · intro y hy hyp hya
        rw [g4 y (by omega) hyp hya, h3 y hy hyp]
      · intro y hy
        simp only [posL, List.mem_append] at hy
        rcases hy with hy | hy
        · have := posT_pnOf t len y hy; exact .inr ⟨by omega, by omega⟩
        · rcases g7 y hy with h | h
          · exact .inl h
          · exact .inr ⟨by omega, h.2⟩
      · simp only [posL]
        refine List.nodup_append.mpr ⟨nodup_posT_pnOf t len, g8, ?_⟩
        intro y hy z hz hyz
        subst hyz
        have := posT_pnOf t len y hy
        rcases g7 y hz with h' | h'
        · have := hal y h'; omega
        · omega
      · simp [iOfL, iOf_pnOf, g9]
      · intro q hq
        simp only [idPosL, List.mem_append] at hq
        rcases hq with hq | hq
        · have := posT_pnOf t len _ (idPosT_pnOf t len q hq); exact .inr this.1
        · rcases g10 q hq with h | h
          · exact .inl h
          · exact .inr (by omega)
end

end SvelteElements.Ext.Blk
