/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: the blocks that do not run in a flush, and the
  blocks inside a content that is kept (if.update.same-branch, key.same).

  `Kept` lists a nested block as one part, without its content. `block_idle` says what happens to the content of a
  block that does not run: it is `Kept`. `kept_nested` puts the two together: a block nested directly in a content that
  is kept is still rendered, and either it runs in the same flush, so that the theorems of `Pkg09ControlFlow07Reqs.lean`
  apply to it, or its own content is `Kept`; the blocks in that content are nested in a kept content again.
-/
import SvelteRender.Pkg09ControlFlow07Reqs

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

mutual
/-- A block that is rendered after the user effects was rendered before them. -/
theorem post_live (σ : Store) : ∀ (i : Inst), ∀ R' ∈ blks false (post σ i).1, ∃ R ∈ blks false i, R'.inst = (post σ R.inst).1
  | .nil => fun R' h => by simp [post, blks] at h
  | .seq a b => fun R' h => by
    simp only [post, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨R, h1, h2⟩ := post_live σ a R' h; exact ⟨R, .inl h1, h2⟩
    · obtain ⟨R, h1, h2⟩ := post_live σ b R' h; exact ⟨R, .inr h1, h2⟩
  | .dom .. => fun R' h => by simp [post, blks] at h
  | .elem _ _ _ k => fun R' h => post_live σ k R' h
  | .eff id p nm e m => fun R' h => by
    cases p <;> cases m <;> simp only [post] at h
    · simp [blks] at h
    · split at h <;> simp [blks] at h
    · simp [blks] at h
    · simp [blks] at h
  | .comp _ _ _ b => fun R' h => post_live σ b R' h
  | .block id s has frag ms slot => fun R' h => by
    simp only [post, blks, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, rfl⟩
    · obtain ⟨R, h1, h2⟩ := postS_live σ slot R' h; exact ⟨R, .inr h1, h2⟩
theorem postS_live (σ : Store) : ∀ (s : Slot), ∀ R' ∈ blksS false (postS σ s).1,
    ∃ R ∈ blksS false s, R'.inst = (post σ R.inst).1
  | .nil => fun R' h => by simp [postS, blksS] at h
  | .cons b k o c r => fun R' h => by
    cases o with
    | true =>
      simp only [postS, blksS, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_true, ite_false, List.nil_append] at h ⊢
      exact postS_live σ r R' h
    | false =>
      simp only [postS, blksS, Bool.not_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨R, h1, h2⟩ := post_live σ c R' h; exact ⟨R, .inl h1, h2⟩
      · obtain ⟨R, h1, h2⟩ := postS_live σ r R' h; exact ⟨R, .inr h1, h2⟩
end

/-- The nested blocks among the parts of a content are blocks of it. -/
theorem parts_blks : ∀ (i : Inst) (id : Nat) (s : Src), Node.blk id s ∈ parts i → ∃ R ∈ blks false i, R.id = id ∧ R.s = s
  | .nil => by simp [parts]
  | .seq a b => by
    intro id s h; simp only [parts, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨R, h1, h2⟩ := parts_blks a id s h; exact ⟨R, .inl h1, h2⟩
    · obtain ⟨R, h1, h2⟩ := parts_blks b id s h; exact ⟨R, .inr h1, h2⟩
  | .dom .. => by simp [parts]
  | .elem _ _ _ k => by
    intro id s h; simp only [parts, List.mem_cons, List.mem_append, reduceCtorEq, List.not_mem_nil, or_false, false_or] at h
    exact parts_blks k id s h
  | .eff .. => by simp [parts]
  | .comp _ _ _ b => by
    intro id s h; simp only [parts, List.mem_cons, reduceCtorEq, false_or] at h
    exact parts_blks b id s h
  | .block id' s' has frag ms slot => by
    intro id s h; simp only [parts, List.mem_singleton, Node.blk.injEq] at h
    exact ⟨_, List.mem_cons_self, h.1.symm, h.2.symm⟩

/-- The blocks of a branch that is not outroing are blocks of the slot. -/
theorem list_blks : ∀ (s : Slot) (x : Br), x ∈ s.list → x.out = false → ∀ R ∈ blks false x.c, R ∈ blksS false s
  | .nil => by simp [Slot.list]
  | .cons b k o c r => by
    intro x hx ho R hR
    simp only [Slot.list, List.mem_cons] at hx
    simp only [blksS, List.mem_append]
    rcases hx with rfl | hx
    · dsimp only at ho hR; subst ho; exact .inl (by simpa using hR)
    · exact .inr (list_blks r x hx ho R hR)

mutual
/-- The blocks inside a block are blocks of the tree. -/
theorem blks_in : ∀ (i : Inst), ∀ R ∈ blks false i, ∀ Q ∈ blksS false R.slot, Q ∈ blks false i
  | .nil => by simp [blks]
  | .seq a b => by
    intro R h Q hQ; simp only [blks, List.mem_append] at h ⊢
    exact h.imp (fun h => blks_in a R h Q hQ) (fun h => blks_in b R h Q hQ)
  | .dom .. => by simp [blks]
  | .elem _ _ _ k => blks_in k
  | .eff .. => by simp [blks]
  | .comp _ _ _ b => blks_in b
  | .block id s has frag ms slot => by
    intro R h Q hQ; simp only [blks, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inr hQ
    · exact .inr (blksS_in slot R h Q hQ)
theorem blksS_in : ∀ (s : Slot), ∀ R ∈ blksS false s, ∀ Q ∈ blksS false R.slot, Q ∈ blksS false s
  | .nil => by simp [blksS]
  | .cons b k o c r => by
    intro R h Q hQ
    cases o with
    | true =>
      simp only [blksS, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, List.nil_append] at h ⊢
      exact blksS_in r R h Q hQ
    | false =>
      simp only [blksS, Bool.not_false, Bool.or_true, ite_true, List.mem_append] at h ⊢
      exact h.imp (fun h => blks_in c R h Q hQ) (fun h => blksS_in r R h Q hQ)
end

/-- What happens in a flush to the branches of a block that does not run: a rendered content is `Kept`, with the same
    branch; an outroing one stays as it is. -/
def Idle (W : World) (pol : Nat → Nat → Bool) (R R' : Rec) : Prop :=
  ∀ x ∈ R.slot.list,
    (x.out = false → ∃ c', ⟨x.b, x.k, false, c'⟩ ∈ R'.slot.list ∧ Kept W.σ x.c c' (W.flushLog pol)) ∧
    (x.out = true → x ∈ R'.slot.list ∧ ∀ ev ∈ W.flushLog pol, ev.id ∉ ids x.c)

/-- **A block that does not run keeps its content** (if.update.same-branch, key.same): `R` is the block before the flush and
    `R'` the block after it. -/
theorem block_idle {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R R' : Rec}
    (hR : R ∈ blks true W.i) (hR' : R' ∈ blks false (W.step (.flush pol)).i) (hid : R'.id = R.id)
    (hb : .begin R.id ∉ W.flushLog pol) : R'.s = R.s ∧ Idle W pol R R' := by
  have hi := reach_inv h
  have hnd := blks_nodup hi.nd hR
  obtain ⟨R1, h1, e1⟩ := post_live W.σ _ R' hR'
  have hid1 : R1.id = R.id := by
    have e := Rec.inst_inj (R := R') (R' := ⟨R1.id, R1.s, R1.has, R1.frag, R1.ms, (postS W.σ R1.slot).1⟩) e1
    rw [← hid, e]
  have hd : ¬ dirty W.σ R.ms = true := fun hd => hb ((block_runs_iff h pol hR ⟨R1, h1, hid1⟩).2 hd)
  obtain ⟨n, hn, e2, hw⟩ := upd_step W.σ pol W.i W.n hi.nd hi.lt R hR R1 h1 hid1
  obtain ⟨R2, _, e3, hpw⟩ := post_step W.σ (W.trav pol).i (inv_trav hi pol).nd R1 h1
  obtain ⟨_, hlt⟩ := block_lt hi hR hn
  have hu := upd_clean W.σ pol (R := R) (n := n) hd
  rw [e2, hu] at e1 hpw
  rw [hu] at hw
  change Within _ _ (W.trav pol).log at hw
  simp only [post, ids] at hpw
  have he : R' = ⟨R.id, R.s, R.has, R.frag, R.ms, (postS W.σ (updS W.σ pol none R.slot n).s).1⟩ := Rec.inst_inj e1
  have hsi := updS_ids W.σ pol R.slot none n hnd.2 hlt
  refine ⟨by rw [he], fun x hx => ⟨fun ho => ?_, fun ho => ?_⟩⟩
  · obtain ⟨n1, hn1, hm, ht, hwx⟩ := updS_sel W.σ pol none x (by simp [Br.sel, ho]) R.slot n hnd.2 hlt hx
    have hpo := (postS_br W.σ _ _ hsi.nd hm).1 rfl
    dsimp only at hpo
    refine ⟨_, by rw [he]; exact hpo.1, ?_⟩
    have hlx : ∀ y ∈ ids x.c, y < n1 := fun y hy => by have := hlt y ((list_ids _ x hx).2 y hy); omega
    refine kept W.σ pol (list_nodup _ hnd.2 x hx) hlx
      (fun p hp => hi.mems p (blks_mems W.i R hR p (list_mems _ x hx p hp))) (fun p hp => ?_)
    have hpi := parts_ids x.c p hp
    have hps := (list_ids _ x hx).2 _ hpi
    have hpR : p.id ∈ ids R.inst := by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ hps
    have hpu : p.id ∈ ids (upd W.σ pol x.c n1).i := by
      rw [← Node.trav_id W.σ p]
      exact parts_ids _ _ (by rw [parts_upd]; exact List.mem_map_of_mem hp)
    unfold World.flushLog
    rw [about_append, hw.about hpR, hpw.about (List.mem_cons_of_mem _ ((list_ids _ _ hm).2 _ hpu)), hpo.2.about hpu,
      about_append, about_nil (l := (updS _ _ _ _ _).tears) (fun ev he e => ht ev he (e ▸ hpi)), hwx.about hpi]
    simp
  · obtain ⟨a, c⟩ := updS_out W.σ pol none x (by simp [Br.sel, ho]) (by simp [ho]) R.slot n hnd.2 hlt hx
    have hpo := (postS_br W.σ _ _ hsi.nd a).2 rfl
    have hxe : (⟨x.b, x.k, true, x.c⟩ : Br) = x := by rw [← ho]
    refine ⟨by rw [he, ← hxe]; exact hpo.1, fun ev hev hy => ?_⟩
    have hyR : ev.id ∈ ids R.inst := by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ ((list_ids _ x hx).2 _ hy)
    unfold World.flushLog at hev
    rcases List.mem_append.1 hev with hev | hev
    · obtain ⟨g1, g2, hg, hg1, hg2⟩ := hw
      rw [hg] at hev
      rcases List.mem_append.1 hev with hev | hev
      · exact hg1 ev hev hyR
      · exact (List.mem_append.1 hev).elim (fun hev => c ev hev hy) (fun hev => hg2 ev hev hyR)
    · obtain ⟨g1, g2, hg, hg1, hg2⟩ := hpw
      have hyU := List.mem_cons_of_mem R.id ((list_ids _ _ a).2 _ hy)
      rw [hg] at hev
      rcases List.mem_append.1 hev with hev | hev
      · exact hg1 ev hev hyU
      · exact (List.mem_append.1 hev).elim (fun hev => hpo.2 ev hev hy) (fun hev => hg2 ev hev hyU)

/-- **The blocks in a content that is kept** (if.update.same-branch, key.same): let `c'` be what a flush made of the rendered
    content `c`, in the rendered block `P'`, and `Q` a block that is a part of `c`. Then `Q` is rendered after the
    flush, as `Q'`, with the same identity and tests, and if it did not run in the flush, its rendered content is `Kept` in
    turn. If it ran, `if_test_order`, `if_same_branch`, `key_same`, `key_change` and `key_legacy_object` say what happened. -/
theorem kept_nested {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {P' : Rec} {b : Nat} {k : K}
    {c c' : Inst} (hP : P' ∈ blks false (W.step (.flush pol)).i) (hc : ⟨b, k, false, c'⟩ ∈ P'.slot.list)
    (hk : Kept W.σ c c' (W.flushLog pol)) {Q : Rec} (hQ : Q ∈ blks true W.i) (hp : Node.blk Q.id Q.s ∈ parts c) :
    ∃ Q' ∈ blks false (W.step (.flush pol)).i, Q'.id = Q.id ∧ Q'.s = Q.s ∧
      (.begin Q.id ∈ W.flushLog pol ∨ Idle W pol Q Q') := by
  have hp' : Node.blk Q.id Q.s ∈ parts c' := by
    rw [hk.next]; exact List.mem_map.2 ⟨_, hp, rfl⟩
  obtain ⟨Q', h1, h2, h3⟩ := parts_blks c' _ _ hp'
  have h4 := blks_in _ P' hP Q' (list_blks _ _ hc rfl Q' h1)
  refine ⟨Q', h4, h2, h3, ?_⟩
  by_cases hb : Ev.begin Q.id ∈ W.flushLog pol
  · exact .inl hb
  · exact .inr (block_idle h pol hQ h4 h2 hb).2

end SvelteRender.Pkg09ControlFlow07
