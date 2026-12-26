/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: the lists of child nodes of a page are what its instances
  say (`Inv`), and a run of a block effect keeps this (`inv_block`): `document.head` is, at all times, the
  sequence of what was put into it, each `svelte:head` element with its present content at its place
  (svelte-head.client.order). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06Tree

namespace SvelteRender.Pkg16SpecialElements06

/-! ## Lists of instances as unions -/

theorem idsL_eq : ∀ is : List Inst, idsL is = is.flatMap ids
  | [] => rfl
  | c :: cs => by simp [idsL, idsL_eq cs]

theorem boxesL_eq : ∀ is : List Inst, boxesL is = is.flatMap boxes
  | [] => rfl
  | c :: cs => by simp [boxesL, boxesL_eq cs]

theorem titlesL_eq : ∀ is : List Inst, titlesL is = is.flatMap titles
  | [] => rfl
  | c :: cs => by simp [titlesL, titlesL_eq cs]

theorem bkeysL_eq : ∀ is : List Inst, bkeysL is = is.flatMap bkeys
  | [] => rfl
  | c :: cs => by simp [bkeysL, bkeysL_eq cs]

theorem mem_boxesL {is : List Inst} {b : Slot × List Nat} : b ∈ boxesL is ↔ ∃ i ∈ is, b ∈ boxes i := by
  rw [boxesL_eq, List.mem_flatMap]

theorem mem_idsL' {is : List Inst} {x : Nat} : x ∈ idsL is ↔ ∃ i ∈ is, x ∈ ids i := by
  rw [idsL_eq, List.mem_flatMap]

theorem mem_titlesL {is : List Inst} {x : Nat × List Part × Option Rec} : x ∈ titlesL is ↔ ∃ i ∈ is, x ∈ titles i := by
  rw [titlesL_eq, List.mem_flatMap]

theorem mem_bkeysL {is : List Inst} {x : List Nat} : x ∈ bkeysL is ↔ ∃ i ∈ is, x ∈ bkeys i := by
  rw [bkeysL_eq, List.mem_flatMap]

theorem staleL_perm (E : Env) {xs ys : List Inst} (h : xs.Perm ys) : staleL E xs = staleL E ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [staleL, ih]
  | swap x y l => simp only [staleL]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem staleL_filter (E : Env) (p : Inst → Bool) : ∀ cs : List Inst, staleL E (cs.filter p) ≤ staleL E cs
  | [] => Nat.le_refl _
  | c :: cs => by
    have := staleL_filter E p cs
    rw [List.filter_cons]; split <;> simp only [staleL] <;> omega

theorem count_ids_filter (x : Nat) (p : Inst → Bool) : ∀ cs : List Inst, (idsL (cs.filter p)).count x ≤ (idsL cs).count x
  | [] => Nat.le_refl _
  | c :: cs => by
    have := count_ids_filter x p cs
    rw [List.filter_cons]; split <;> simp only [idsL, List.count_append] <;> omega

/-- Two instances of a list with a common number are the same one. -/
theorem same_inst {cs : List Inst} (h : (idsL cs).Nodup) {c d : Inst} (hc : c ∈ cs) (hd : d ∈ cs) {x : Nat} (h1 : x ∈ ids c)
    (h2 : x ∈ ids d) : c = d := by
  induction cs with
  | nil => cases hc
  | cons e cs ih =>
    simp only [idsL, List.nodup_append] at h
    rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
    · rfl
    · exact absurd rfl (h.2.2 x h1 x (mem_idsL hd' h2))
    · exact absurd rfl (h.2.2 x h2 x (mem_idsL hc' h1))
    · exact ih h.2.1 hc' hd'

/-! ## Replacing one instance in the tree -/

/-- `T'` is `T` with the instance `x'` at the place of one occurrence of `x`, at any depth. -/
inductive Repl (x x' : Inst) : List Inst → List Inst → Prop
  | here (r : List Inst) : Repl x x' (x :: r) (x' :: r)
  | there (y : Inst) {r r' : List Inst} (h : Repl x x' r r') : Repl x x' (y :: r) (y :: r')
  | down (k : Kind) {cs cs' : List Inst} (r : List Inst) (h : Repl x x' cs cs') : Repl x x' (.mk k cs :: r) (.mk k cs' :: r)

section

variable {x x' : Inst} {T T' : List Inst}

theorem Repl.ids_eq (h : Repl x x' T T') : ∃ A B, idsL T = A ++ (ids x ++ B) ∧ idsL T' = A ++ (ids x' ++ B) := by
  induction h with
  | here r => exact ⟨[], idsL r, by simp [idsL], by simp [idsL]⟩
  | there y _ ih => obtain ⟨A, B, h1, h2⟩ := ih; exact ⟨ids y ++ A, B, by simp [idsL, h1], by simp [idsL, h2]⟩
  | down k r _ ih =>
    obtain ⟨A, B, h1, h2⟩ := ih
    exact ⟨k.ids ++ A, B ++ idsL r, by simp [idsL, ids, h1], by simp [idsL, ids, h2]⟩

theorem Repl.titles_eq (h : Repl x x' T T') :
    ∃ A B, titlesL T = A ++ (titles x ++ B) ∧ titlesL T' = A ++ (titles x' ++ B) := by
  induction h with
  | here r => exact ⟨[], titlesL r, by simp [titlesL], by simp [titlesL]⟩
  | there y _ ih => obtain ⟨A, B, h1, h2⟩ := ih; exact ⟨titles y ++ A, B, by simp [titlesL, h1], by simp [titlesL, h2]⟩
  | down k r _ ih =>
    obtain ⟨A, B, h1, h2⟩ := ih
    cases k with
    | title id t rc => exact ⟨(id, t, rc) :: A, B ++ titlesL r, by simp [titlesL, titles, h1], by simp [titlesL, titles, h2]⟩
    | _ => exact ⟨A, B ++ titlesL r, by simp [titlesL, titles, h1], by simp [titlesL, titles, h2]⟩

theorem Repl.key_eq (h : Repl x x' T T') (hk : x'.key = x.key) : T'.map Inst.key = T.map Inst.key := by
  induction h with
  | here r => simp [hk]
  | there y _ ih => simp [ih]
  | down k r _ ih => cases k <;> simp [Inst.key]

theorem Repl.stale_eq (E : Env) (h : Repl x x' T T') : staleL E T' + stale E x = staleL E T + stale E x' := by
  induction h with
  | here r => simp only [staleL]; omega
  | there y _ ih => simp only [staleL]; omega
  | down k r _ ih => simp only [staleL, stale]; omega

theorem Repl.bkeys_mem (h : Repl x x' T T') (hk : x'.key = x.key) {ks : List Nat} (hm : ks ∈ bkeysL T') :
    ks ∈ bkeysL T ∨ ks ∈ bkeys x' := by
  induction h with
  | here r => simp only [bkeysL, List.mem_append] at hm ⊢; grind
  | there y _ ih => simp only [bkeysL, List.mem_append] at hm ⊢; grind
  | @down k cs cs' r h' ih =>
    have e : k.keys cs' = k.keys cs := by cases k <;> simp [Kind.keys, h'.key_eq hk]
    simp only [bkeysL, bkeys, List.mem_append, e] at hm ⊢; grind

/-- The new instance is in the new tree. -/
theorem Repl.boxes_new (h : Repl x x' T T') {b : Slot × List Nat} (hb : b ∈ boxes x') : b ∈ boxesL T' := by
  induction h with
  | here r => simp [boxesL, hb]
  | there y _ ih => simp [boxesL, ih]
  | down k r _ ih => simp [boxesL, boxes, ih]

theorem Repl.boxes_old (h : Repl x x' T T') {b : Slot × List Nat} (hb : b ∈ boxes x) : b ∈ boxesL T := by
  induction h with
  | here r => simp [boxesL, hb]
  | there y _ ih => simp [boxesL, ih]
  | down k r _ ih => simp [boxesL, boxes, ih]

/-- What a change of the lists of child nodes is for the change of an instance: it goes through lists node by node, does nothing
    to nodes that are not in the instance, and gives the new nodes at its place for the old ones. -/
structure Chg (F : List Nat → List Nat) (x x' : Inst) : Prop where
  app : ∀ l m, F (l ++ m) = F l ++ F m
  id : ∀ l, (∀ y ∈ l, y ∉ ids x) → F l = l
  doms : F (doms x) = doms x'

theorem Repl.sub (h : Repl x x' T T') {y : Nat} (hy : y ∈ ids x) : y ∈ idsL T := by
  obtain ⟨A, B, h1, _⟩ := h.ids_eq; rw [h1]; simp [hy]

theorem Repl.doms_eq {F : List Nat → List Nat} (h : Repl x x' T T') (hF : Chg F x x') (hn : (idsL T).Nodup) :
    domsL T' = F (domsL T) := by
  induction h with
  | here r =>
    simp only [idsL, List.nodup_append] at hn
    simp only [domsL, hF.app, hF.doms]
    rw [hF.id _ fun y hy m => hn.2.2 y m y (domsL_ids r y hy) rfl]
  | there y h ih =>
    simp only [idsL, List.nodup_append] at hn
    simp only [domsL, hF.app, ih hn.2.1]
    rw [hF.id (Pkg16SpecialElements06.doms y) fun z hz m => hn.2.2 z (doms_ids y z hz) z (h.sub m) rfl]
  | @down k cs cs' r h ih =>
    simp only [idsL, ids, List.nodup_append, List.mem_append] at hn
    have hr : F (domsL r) = domsL r := hF.id _ fun z hz m => hn.2.2 z (.inr (h.sub m)) z (domsL_ids r z hz) rfl
    have hk : ∀ z ∈ k.ids, F [z] = [z] := fun z hz =>
      hF.id _ fun w hw m => by simp only [List.mem_singleton] at hw; subst hw; exact hn.1.2.2 w hz w (h.sub m) rfl
    have h0 : F [] = [] := hF.id [] (by simp)
    have ih := ih hn.1.2.1
    simp only [domsL, hF.app, hr]
    congr 1
    cases k with
    | el n e => exact (hk n (by simp [Kind.ids])).symm
    | title => exact h0.symm
    | block b => simp only [Pkg16SpecialElements06.doms, hF.app, ih, hk b (by simp [Kind.ids])]
    | branch => exact ih
    | comp => exact ih
    | seg => exact h0.symm
    | root => exact h0.symm

theorem box_kind_ids {k : Kind} {ds : List Nat} {b : Slot × List Nat} (h : b ∈ k.box ds) :
    b.1.num ∈ k.ids ∧ ∃ e ∈ k.ids, b.2 = ds ++ [e] ∧ ∀ ds', (b.1, ds' ++ [e]) ∈ k.box ds' := by
  cases k <;> simp [Kind.box] at h <;> subst h <;> simp [Slot.num, Kind.ids, Kind.box]

/-- Each box of the new tree is one of the new instance, or one of the old tree, outside of the old instance, with its content changed by
    `F`. -/
theorem Repl.boxes_fwd {F : List Nat → List Nat} (h : Repl x x' T T') (hF : Chg F x x') (hn : (idsL T).Nodup)
    {s : Slot} {l' : List Nat} (hb : (s, l') ∈ boxesL T') :
    (s, l') ∈ boxes x' ∨ ∃ l, (s, l) ∈ boxesL T ∧ l' = F l ∧ s.num ∉ ids x := by
  induction h with
  | here r =>
    simp only [idsL, List.nodup_append] at hn
    simp only [boxesL, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · exact .inl hb
    · have hi := boxesL_ids r _ hb
      exact .inr ⟨l', .inr hb, (hF.id _ fun y hy m => hn.2.2 y m y (hi.2 y hy) rfl).symm, fun m => hn.2.2 _ m _ hi.1 rfl⟩
  | there y h ih =>
    simp only [idsL, List.nodup_append] at hn
    simp only [boxesL, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · have hi := boxes_ids y _ hb
      exact .inr ⟨l', .inl hb, (hF.id _ fun z hz m => hn.2.2 z (hi.2 z hz) z (h.sub m) rfl).symm,
        fun m => hn.2.2 _ hi.1 _ (h.sub m) rfl⟩
    · exact (ih hn.2.1 hb).imp_right fun ⟨l, h1, h2⟩ => ⟨l, .inr h1, h2⟩
  | @down k cs cs' r h ih =>
    have hds := h.doms_eq hF (by simp only [idsL, ids, List.nodup_append] at hn; exact hn.1.2.1)
    simp only [idsL, ids, List.nodup_append, List.mem_append] at hn
    simp only [boxesL, boxes, List.mem_append] at hb ⊢
    rcases hb with (hb | hb) | hb
    · obtain ⟨hs, e, he, h1, h2⟩ := box_kind_ids hb
      refine .inr ⟨domsL cs ++ [e], .inl (.inl (h2 _)), ?_, fun m => hn.1.2.2 _ hs _ (h.sub m) rfl⟩
      have : F [e] = [e] := hF.id _ fun w hw m => by
        simp only [List.mem_singleton] at hw; subst hw; exact hn.1.2.2 w he w (h.sub m) rfl
      rw [hF.app, this, ← hds]; exact h1
    · exact (ih hn.1.2.1 hb).imp_right fun ⟨l, h1, h2⟩ => ⟨l, .inl (.inr h1), h2⟩
    · have hi := boxesL_ids r _ hb
      exact .inr ⟨l', .inr hb, (hF.id _ fun y hy m => hn.2.2 y (.inr (h.sub m)) y (hi.2 y hy) rfl).symm,
        fun m => hn.2.2 _ (.inr (h.sub m)) _ hi.1 rfl⟩

/-- Each box of the old tree is one of the old instance, or one of the new tree with its content changed by `F`. -/
theorem Repl.boxes_bwd {F : List Nat → List Nat} (h : Repl x x' T T') (hF : Chg F x x') (hn : (idsL T).Nodup)
    {s : Slot} {l : List Nat} (hb : (s, l) ∈ boxesL T) : (s, l) ∈ boxes x ∨ (s, F l) ∈ boxesL T' := by
  induction h with
  | here r =>
    simp only [idsL, List.nodup_append] at hn
    simp only [boxesL, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · exact .inl hb
    · rw [hF.id _ fun y hy m => hn.2.2 y m y ((boxesL_ids r _ hb).2 y hy) rfl]; exact .inr (.inr hb)
  | there y h ih =>
    simp only [idsL, List.nodup_append] at hn
    simp only [boxesL, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · rw [hF.id _ fun z hz m => hn.2.2 z ((boxes_ids y _ hb).2 z hz) z (h.sub m) rfl]; exact .inr (.inl hb)
    · exact (ih hn.2.1 hb).imp_right .inr
  | @down k cs cs' r h ih =>
    have hds := h.doms_eq hF (by simp only [idsL, ids, List.nodup_append] at hn; exact hn.1.2.1)
    simp only [idsL, ids, List.nodup_append, List.mem_append] at hn
    simp only [boxesL, boxes, List.mem_append] at hb ⊢
    rcases hb with (hb | hb) | hb
    · obtain ⟨hs, e, he, h1, h2⟩ := box_kind_ids hb
      have : F [e] = [e] := hF.id _ fun w hw m => by
        simp only [List.mem_singleton] at hw; subst hw; exact hn.1.2.2 w he w (h.sub m) rfl
      have h1 : l = domsL cs ++ [e] := h1
      rw [h1, hF.app, this, ← hds]
      exact .inr (.inl (.inl (h2 _)))
    · exact (ih hn.1.2.1 hb).imp_right fun h => .inl (.inr h)
    · rw [hF.id _ fun y hy m => hn.2.2 y (.inr (h.sub m)) y ((boxesL_ids r _ hb).2 y hy) rfl]; exact .inr (.inr hb)

end

/-! ## The invariant -/

/-- The number of a slot of a `svelte:head` element. -/
def Slot.segNum : Slot → Option Nat
  | .seg a => some a
  | _ => none

/-- An instance is a mount, without another one in it. -/
def IsRoot (i : Inst) : Prop := ∃ a cs, i = .mk (.root a) cs ∧ ∀ n l, (Slot.root n, l) ∉ boxesL cs

/-- The page `D` is what the mounted instances `T` say. The child nodes of an element are those of its content. `hist`:
    `document.head` (0) and the target (1) are the sequence of what was put into them, each with its present content, or without
    any node if it has been destroyed. -/
structure Inv (T : List Inst) (D : Dom) : Prop where
  ok : DomOk D
  nd : (idsL T).Nodup
  lt : ∀ x ∈ idsL T, 2 ≤ x ∧ x < D.next
  els : ∀ n l, (Slot.el n, l) ∈ boxesL T → D.kids n = l
  hist : ∀ q, q < 2 → D.kids q = (D.hist q).flatMap (look T)
  head : ∀ s ∈ D.hist 0, (∃ n, s = .host n) ∨ ∃ n, s = .seg n
  tgt : ∀ s ∈ D.hist 1, ∃ n, s = .root n
  num : ∀ q, q < 2 → ∀ s ∈ D.hist q, s.num < D.next ∧ ∀ n, s = .host n → n ∉ idsL T
  once : ∀ q, q < 2 → ((D.hist q).map Slot.num).Nodup
  sorted : ((D.hist 0).filterMap Slot.segNum).Pairwise (· < ·)
  segs : ∀ n l, (Slot.seg n, l) ∈ boxesL T → .seg n ∈ D.hist 0
  roots : ∀ n l, (Slot.root n, l) ∈ boxesL T → .root n ∈ D.hist 1
  tops : ∀ i ∈ T, IsRoot i
  keys : ∀ ks ∈ bkeysL T, ks.Nodup

/-- The contents of boxes in the tree, one after another. -/
theorem flat_look {T : List Inst} (h : (idsL T).Nodup) : ∀ {L : List (Slot × List Nat)}, (∀ b ∈ L, b ∈ boxesL T) →
    (L.filterMap segSlot).flatMap (look T) = L.flatMap segNodes
  | [], _ => rfl
  | (s, l) :: L, hL => by
    have ih := flat_look h fun b hb => hL b (.tail _ hb)
    have hm := hL _ (.head _)
    cases s <;> simp only [List.filterMap_cons, segSlot, List.flatMap_cons, segNodes, List.nil_append, ih]
    rw [look_mem h hm (by simp)]

theorem segNums_sub : ∀ L : List (Slot × List Nat),
    ((L.filterMap segSlot).filterMap Slot.segNum).Sublist (L.map (·.1.num)) ∧
    ((L.filterMap segSlot).map Slot.num).Sublist (L.map (·.1.num))
  | [] => ⟨.slnil, .slnil⟩
  | (s, l) :: L => by
    have ih := segNums_sub L
    cases s with
    | seg a => exact ⟨ih.1.cons_cons a, ih.2.cons_cons a⟩
    | _ => exact ⟨ih.1.cons _, ih.2.cons _⟩

theorem isRoot_boxes {x x' : Inst} {T T' : List Inst} (h : Repl x x' T T') (hT : ∀ i ∈ T, IsRoot i)
    (hx : ¬ IsRoot x) : ∀ n l, (Slot.root n, l) ∉ boxes x := by
  induction h with
  | here r => exact absurd (hT _ (.head _)) hx
  | there y h ih => exact ih fun i hi => hT i (.tail _ hi)
  | down k r h _ =>
    obtain ⟨a, cs, e, hc⟩ := hT _ (.head _)
    cases e
    exact fun n l hb => hc n l (h.boxes_old hb)

theorem isRoot_repl {x x' : Inst} {T T' : List Inst} {F : List Nat → List Nat} (h : Repl x x' T T') (hF : Chg F x x')
    (hn : (idsL T).Nodup) (hT : ∀ i ∈ T, IsRoot i) (hx : ¬ IsRoot x) (hx' : ∀ n l, (Slot.root n, l) ∉ boxes x') :
    ∀ i ∈ T', IsRoot i := by
  induction h with
  | here r => exact absurd (hT _ (.head _)) hx
  | there y h ih =>
    simp only [idsL, List.nodup_append] at hn
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hT _ (.head _)
    · exact ih hn.2.1 (fun i hi => hT i (.tail _ hi)) i hi
  | @down k cs cs' r h _ =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · obtain ⟨a, ds, e, hc⟩ := hT _ (.head _)
      cases e
      simp only [idsL, ids, List.nodup_append] at hn
      refine ⟨a, cs', rfl, fun n l hb => ?_⟩
      rcases h.boxes_fwd hF hn.1.2.1 hb with hb | ⟨l0, hb, _⟩
      · exact hx' n l hb
      · exact hc n l0 hb
    · exact hT i (.tail _ hi)

/-! ## A run of a block effect in the tree -/

theorem nodup_mid {A B C : List Nat} (h : (A ++ (B ++ C)).Nodup) : B.Nodup := by
  rw [List.nodup_append, List.nodup_append] at h; exact h.2.1.1

/-- The numbers of the branches after a run are those of branches that were there, or new. -/
theorem Pl.ids_mem {E : Env} {b : Nat} {D D' : Dom} {cs is news : List Inst} {ks : List Nat} (p : Pl E b D cs ks is news D')
    {i : Inst} (hi : i ∈ is) : (i ∈ cs ∧ i.key ∈ ks) ∨ i ∈ news := by
  rcases List.mem_append.1 (p.perm.mem_iff.1 hi) with h | h
  · exact .inl (mem_keep h)
  · exact .inr h

theorem Pl.kept {E : Env} {b : Nat} {D D' : Dom} {cs is news : List Inst} {ks : List Nat} (p : Pl E b D cs ks is news D')
    (hk : (cs.map Inst.key).Nodup) (hks : ks.Nodup) {i : Inst} (hi : i ∈ cs) (h : i.key ∈ ks) : i ∈ is :=
  p.perm.mem_iff.2 (List.mem_append.2 (.inl ((keep_perm hk hks).mem_iff.2 (by simp [hi, h]))))

theorem Pl.fresh {E : Env} {b : Nat} {D D' : Dom} {cs is news : List Inst} {ks : List Nat} (p : Pl E b D cs ks is news D')
    {i : Inst} (hi : i ∈ news) : i ∈ is := p.perm.mem_iff.2 (List.mem_append.2 (.inr hi))

theorem Pl.count {E : Env} {b : Nat} {D D' : Dom} {cs is news : List Inst} {ks : List Nat} (p : Pl E b D cs ks is news D')
    (hk : (cs.map Inst.key).Nodup) (hks : ks.Nodup) (x : Nat) :
    (idsL is).count x ≤ (idsL cs).count x + (idsL news).count x := by
  have h1 : (idsL is).count x = (idsL (keep cs ks ++ news)).count x := by
    rw [idsL_eq, idsL_eq]; exact (p.perm.flatMap_right ids).count_eq x
  have h2 : (idsL (keep cs ks)).count x = (idsL (cs.filter fun c => decide (c.key ∈ ks))).count x := by
    rw [idsL_eq, idsL_eq]; exact ((keep_perm hk hks).flatMap_right ids).count_eq x
  have h3 := count_ids_filter x (fun c => decide (c.key ∈ ks)) cs
  rw [h1, idsL_append, List.count_append, h2]; omega

/-- The old block, in a tree that satisfies the invariant. -/
structure Old (D : Dom) (b : Nat) (cs : List Inst) : Prop where
  nd : (idsL cs).Nodup
  out : b ∉ idsL cs
  lt : ∀ x ∈ idsL cs, x < D.next
  bl : b < D.next
  keys : (cs.map Inst.key).Nodup

theorem Repl.old {T T' : List Inst} {D : Dom} {b : Nat} {sel : Rd (List Nat)} {body : Nat → List Node} {deps : List (Nat × Nat)}
    {cs : List Inst} {x' : Inst} (h : Repl (.mk (.block b sel body deps) cs) x' T T') (i : Inv T D) : Old D b cs := by
  obtain ⟨A, B, h1, _⟩ := h.ids_eq
  have hn := nodup_mid (h1 ▸ i.nd)
  simp only [ids, Kind.ids, List.singleton_append, List.nodup_cons] at hn
  have hk : ∀ {T T' : List Inst}, Repl (.mk (.block b sel body deps) cs) x' T T' → cs.map Inst.key ∈ bkeysL T := by
    intro T T' h
    induction h with
    | here r => simp [bkeysL, bkeys, Kind.keys]
    | there y _ ih => simp [bkeysL, ih]
    | down k r _ ih => simp [bkeysL, bkeys, ih]
  exact ⟨hn.2, hn.1, fun x hx => (i.lt x (h.sub (by simp [ids, hx]))).2, (i.lt b (h.sub (by simp [ids, Kind.ids]))).2,
    i.keys _ (hk h)⟩

/-- What a run of a block effect does: the specification of `place` for the page without the old branches. -/
theorem runBlock_spec (E : Env) {b : Nat} (sel : Rd (List Nat)) (body : Nat → List Node) {cs : List Inst} {D : Dom}
    (hD : DomOk D) (o : Old D b cs) :
    ∃ news, Pl E b (D.remove (domsL cs ++ headNodes (deadOf cs (keysOf E sel)))) cs (keysOf E sel)
      (runBlock E b sel body cs D).1 news (runBlock E b sel body cs D).2 :=
  place_spec E b body cs o.out _ ⟨fun q x hx => hD.kids q x (mem_without.1 hx).1, hD.two⟩ o.bl o.lt

theorem dead_ids {cs : List Inst} {ks : List Nat} {x : Nat} (h : x ∈ headNodes (deadOf cs ks)) :
    ∃ c ∈ cs, c.key ∉ ks ∧ x ∈ ids c := by
  obtain ⟨c, hc, hx⟩ := mem_idsL'.1 (headNodes_ids h)
  simp only [deadOf, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  exact ⟨c, hc.1, hc.2, hx⟩

/-- The invariant is kept by a run of a block effect. -/
theorem inv_block {E : Env} {T T' : List Inst} {D : Dom} {b : Nat} {sel : Rd (List Nat)} {body : Nat → List Node}
    {deps deps' : List (Nat × Nat)} {cs : List Inst} (i : Inv T D)
    (h : Repl (.mk (.block b sel body deps) cs) (.mk (.block b sel body deps') (runBlock E b sel body cs D).1) T T') :
    Inv T' (runBlock E b sel body cs D).2 := by
  have o := h.old i
  obtain ⟨news, p⟩ := runBlock_spec E sel body i.ok o
  generalize hr : runBlock E b sel body cs D = r at h p
  generalize hX : domsL cs ++ headNodes (deadOf cs (keysOf E sel)) = X at p
  have hks := keysOf_nodup E sel
  have hXs : ∀ y ∈ X, y ∈ idsL cs := by
    subst hX; intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact domsL_ids cs y hy
    · obtain ⟨c, hc, _, hy⟩ := dead_ids hy; exact mem_idsL hc hy
  have hbX : b ∉ X := fun m => o.out (hXs b m)
  -- the change of the lists
  have hF : Chg (fun l => before b (domsL r.1) (without X l)) (.mk (.block b sel body deps) cs) (.mk (.block b sel body deps') r.1) := by
    refine ⟨fun l m => by simp, fun l hl => ?_, ?_⟩
    · have h1 : without X l = l := without_none fun y hy m => hl y hy (by simp [ids, hXs y m])
      show before b _ (without X l) = l
      rw [h1, before_none _ fun m => hl b m (by simp [ids, Kind.ids])]
    · show before b _ (without X (domsL cs ++ [b])) = domsL r.1 ++ [b]
      rw [without_append, without_all (l := domsL cs) fun y hy => by subst hX; simp [hy], without_none (l := [b]) (by simpa using hbX)]
      simp [before]
  generalize hFe : (fun l => before b (domsL r.1) (without X l)) = F at hF
  have hkids : ∀ q, q < D.next → r.2.kids q = F (D.kids q) ++ if q = 0 then headNodes news else [] := by
    intro q hq; rw [p.kids q hq, ← hFe]; rfl
  have hhist : ∀ q, r.2.hist q = D.hist q ++ if q = 0 then segSlots news else [] := p.hist
  have hnext : D.next ≤ r.2.next := p.next
  have hnew : ∀ x ∈ idsL news, D.next ≤ x ∧ x < r.2.next := p.new
  -- a box in a branch that stays has only nodes that the change does not touch
  have hstay : ∀ c ∈ cs, c.key ∈ keysOf E sel → ∀ s l, (s, l) ∈ boxes c → F l = l := by
    intro c hc hkc s l hb
    have hi := boxes_ids c _ hb
    rw [← hFe]
    show before b _ (without X l) = l
    rw [without_none, before_none]
    · exact fun m => o.out (mem_idsL hc (hi.2 b m))
    · intro y hy m
      subst hX
      rcases List.mem_append.1 m with m | m
      · exact doms_boxes o.nd m (mem_boxesL.2 ⟨c, hc, hb⟩) hy
      · obtain ⟨d, hd, hkd, hyd⟩ := dead_ids m
        exact hkd (same_inst o.nd hc hd (hi.2 y hy) hyd ▸ hkc)
  have hnd' : (idsL T').Nodup := by
    obtain ⟨A, B, h1, h2⟩ := h.ids_eq
    rw [List.nodup_iff_count]
    intro x
    have c1 := count_le_one i.nd x
    have c2 := p.count o.keys hks x
    have c3 := count_le_one (l := idsL news) (p.incr.imp (fun h => Nat.ne_of_lt h)) x
    rw [h1] at c1
    rw [h2]
    simp only [ids, Kind.ids, List.count_append] at c1 ⊢
    by_cases hx : x ∈ idsL news
    · have hl := (hnew x hx).1
      have z : (idsL T).count x = 0 := List.count_eq_zero.2 fun m => by have := (i.lt x m).2; omega
      rw [h1] at z
      simp only [ids, Kind.ids, List.count_append] at z
      omega
    · have := List.count_eq_zero.2 hx; omega
  have hlt' : ∀ x ∈ idsL T', 2 ≤ x ∧ x < r.2.next := by
    obtain ⟨A, B, h1, h2⟩ := h.ids_eq
    intro x hx
    have old : x ∈ idsL T → 2 ≤ x ∧ x < r.2.next := fun m => by have := i.lt x m; omega
    rw [h2] at hx
    simp only [ids, List.mem_append] at hx
    rcases hx with hx | (hx | hx) | hx
    · exact old (by rw [h1]; simp [hx])
    · exact old (by rw [h1]; simp [ids, show x ∈ Kind.ids (.block b sel body deps) from hx])
    · obtain ⟨c, hc, hx⟩ := mem_idsL'.1 hx
      rcases p.ids_mem hc with ⟨hc, _⟩ | hc
      · exact old (h.sub (by simp [ids, mem_idsL hc hx]))
      · have := hnew x (mem_idsL hc hx); have := i.ok.two; omega
    · exact old (by rw [h1]; simp [hx])
  -- the boxes of the new block
  have hbox : ∀ s l, (s, l) ∈ boxesL r.1 →
      (∃ c ∈ cs, c.key ∈ keysOf E sel ∧ (s, l) ∈ boxes c) ∨ (s, l) ∈ boxesL news := by
    intro s l hb
    obtain ⟨c, hc, hb⟩ := mem_boxesL.1 hb
    rcases p.ids_mem hc with ⟨hc, hk⟩ | hc
    · exact .inl ⟨c, hc, hk, hb⟩
    · exact .inr (mem_boxesL.2 ⟨c, hc, hb⟩)
  have hold : ∀ c ∈ cs, ∀ s l, (s, l) ∈ boxes c → (s, l) ∈ boxesL T := fun c hc s l hb =>
    h.boxes_old (by simp [boxes, Kind.box]; exact mem_boxesL.2 ⟨c, hc, hb⟩)
  have hnewbox : ∀ s l, (s, l) ∈ boxesL news → (s, l) ∈ boxesL T' := fun s l hb => by
    obtain ⟨c, hc, hb⟩ := mem_boxesL.1 hb
    exact h.boxes_new (by simp [boxes, Kind.box]; exact mem_boxesL.2 ⟨c, p.fresh hc, hb⟩)
  have hfwd : ∀ s l', (s, l') ∈ boxesL T' → (∃ c ∈ cs, c.key ∈ keysOf E sel ∧ (s, l') ∈ boxes c) ∨ (s, l') ∈ boxesL news ∨
      ∃ l, (s, l) ∈ boxesL T ∧ l' = F l ∧ s.num ∉ ids (.mk (.block b sel body deps) cs) := by
    intro s l' hb
    rcases h.boxes_fwd hF i.nd hb with hb | hb
    · simp only [boxes, Kind.box, List.nil_append] at hb
      exact (hbox s l' hb).imp_right .inl
    · exact .inr (.inr hb)
  have hnr : ¬ IsRoot (.mk (.block b sel body deps) cs) := fun ⟨a, ds, e, _⟩ => by cases e
  have hnoroot := isRoot_boxes h i.tops hnr
  -- the content of a slot changes by `F`
  have hlook : ∀ q, q < 2 → ∀ s ∈ D.hist q, F (look T s) = look T' s := by
    intro q hq s hs
    have hnum := i.num q hq s hs
    by_cases hh : ∃ n, s = .host n
    · obtain ⟨n, rfl⟩ := hh
      exact hF.id _ fun y hy m => by simp only [look, List.mem_singleton] at hy; subst hy; exact hnum.2 y rfl (h.sub m)
    · have hh' : ∀ n, s ≠ .host n := fun n e => hh ⟨n, e⟩
      by_cases he : ∃ l, (s, l) ∈ boxesL T
      · obtain ⟨l, hl⟩ := he
        rw [look_mem i.nd hl hh']
        rcases h.boxes_bwd hF i.nd hl with hb | hb
        · have hb0 := hb
          simp only [boxes, Kind.box, List.nil_append] at hb
          obtain ⟨c, hc, hbc⟩ := mem_boxesL.1 hb
          by_cases hk : c.key ∈ keysOf E sel
          · have : (s, l) ∈ boxesL T' :=
              h.boxes_new (by simp [boxes, Kind.box]; exact mem_boxesL.2 ⟨c, p.kept o.keys hks hc hk, hbc⟩)
            rw [look_mem hnd' this hh', hstay c hc hk s l hbc]
          · have hseg : ∃ a, s = .seg a := by
              have : q = 0 ∨ q = 1 := by omega
              rcases this with rfl | rfl
              · exact (i.head s hs).resolve_left hh
              · obtain ⟨n, rfl⟩ := i.tgt s hs; exact absurd hb0 (hnoroot n l)
            obtain ⟨a, rfl⟩ := hseg
            have h0 : F l = [] := by
              rw [← hFe]
              show before b _ (without X l) = []
              rw [without_all]; · rfl
              intro y hy
              subst hX
              refine List.mem_append.2 (.inr (mem_headNodes.2 ⟨a, l, mem_boxesL.2 ⟨c, ?_, hbc⟩, hy⟩))
              simp [deadOf, hc, hk]
            rw [h0, look_none (fun l' hb' => ?_) hh']
            rcases hfwd _ l' hb' with ⟨d, hd, hkd, hbd⟩ | hb' | ⟨l0, _, _, hx⟩
            · exact hk (same_inst o.nd hc hd (boxes_ids c _ hbc).1 (boxes_ids d _ hbd).1 ▸ hkd)
            · have := (hnew _ (boxesL_ids news _ hb').1).1; have := hnum.1; simp only at *; omega
            · exact hx (boxes_ids _ _ hb0).1
        · rw [look_mem hnd' hb hh']
      · have he' : ∀ l, (s, l) ∉ boxesL T := fun l hl => he ⟨l, hl⟩
        rw [look_none he' hh', look_none (fun l' hb' => ?_) hh']
        · exact hF.id [] (by simp)
        rcases hfwd _ l' hb' with ⟨d, hd, _, hbd⟩ | hb' | ⟨l0, hb', _⟩
        · exact he' _ (hold d hd _ _ hbd)
        · have := (hnew _ (boxesL_ids news _ hb').1).1; have := hnum.1; simp only at *; omega
        · exact he' _ hb'
  have hflat : ∀ L : List Slot, F (L.flatMap (look T)) = L.flatMap fun s => F (look T s) := by
    intro L
    induction L with
    | nil => exact hF.id [] (by simp)
    | cons s L ih => simp only [List.flatMap_cons, hF.app, ih]
  have hsegnew : ∀ s ∈ segSlots news, ∃ a, s = .seg a ∧ D.next ≤ a ∧ a < r.2.next := by
    intro s hs
    obtain ⟨a, l, rfl, hb⟩ := mem_segSlots.1 hs
    exact ⟨a, rfl, hnew _ (boxesL_ids news _ hb).1⟩
  have hmem : ∀ q s, s ∈ r.2.hist q → s ∈ D.hist q ∨ (q = 0 ∧ s ∈ segSlots news) := by
    intro q s hs
    rw [hhist, List.mem_append] at hs
    refine hs.imp_right fun hs => ?_
    split at hs
    · exact ⟨‹_›, hs⟩
    · cases hs
  refine ⟨p.ok, hnd', hlt', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n l' hb
    have keep : ∀ l, (Slot.el n, l) ∈ boxesL T → r.2.kids n = F l := by
      intro l hl
      have hn := i.lt _ (boxesL_ids T _ hl).1
      simp only [Slot.num] at hn
      rw [hkids n hn.2, i.els n l hl, ite_eq_right (by omega), List.append_nil]
    rcases hfwd _ l' hb with ⟨c, hc, hk, hb⟩ | hb | ⟨l, hl, e, _⟩
    · rw [keep l' (hold c hc _ _ hb), hstay c hc hk _ _ hb]
    · exact p.els n l' hb
    · rw [keep l hl, e]
  · intro q hq
    have hs : (D.hist q).flatMap (look T') = F ((D.hist q).flatMap (look T)) := by
      rw [hflat]
      have : ∀ L : List Slot, (∀ s ∈ L, s ∈ D.hist q) → L.flatMap (look T') = L.flatMap fun s => F (look T s) := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons s L ih =>
          intro hL
          simp only [List.flatMap_cons, ih fun t ht => hL t (.tail _ ht), hlook q hq s (hL s (.head _))]
      exact this _ fun s hs => hs
    rw [hkids q (Nat.lt_of_lt_of_le hq i.ok.two), i.hist q hq, hhist, List.flatMap_append, hs]
    split
    · congr 1
      exact (flat_look hnd' fun b' hb' => hnewbox _ _ hb').symm
    · rfl
  · intro s hs
    rcases hmem 0 s hs with hs | ⟨_, hs⟩
    · exact i.head s hs
    · obtain ⟨a, rfl, _⟩ := hsegnew s hs; exact .inr ⟨a, rfl⟩
  · intro s hs
    rcases hmem 1 s hs with hs | ⟨h0, _⟩
    · exact i.tgt s hs
    · cases h0
  · intro q hq s hs
    rcases hmem q s hs with hs | ⟨_, hs⟩
    · have hn := i.num q hq s hs
      refine ⟨Nat.lt_of_lt_of_le hn.1 hnext, ?_⟩
      rintro n rfl m
      obtain ⟨A, B, h1, h2⟩ := h.ids_eq
      have h3 := hn.2 n rfl
      have h4 : n < D.next := hn.1
      rw [h1] at h3
      rw [h2] at m
      simp only [ids, List.mem_append, not_or] at h3 m
      rcases m with m | (m | m) | m
      · exact h3.1 m
      · exact h3.2.1.1 m
      · obtain ⟨c, hc, m⟩ := mem_idsL'.1 m
        rcases p.ids_mem hc with ⟨hc, _⟩ | hc
        · exact h3.2.1.2 (mem_idsL hc m)
        · have := (hnew n (mem_idsL hc m)).1; omega
      · exact h3.2.2 m
    · obtain ⟨a, rfl, ha⟩ := hsegnew s hs
      exact ⟨ha.2, fun n e => nomatch e⟩
  · intro q hq
    rw [hhist, List.map_append, List.nodup_append]
    refine ⟨i.once q hq, ?_, ?_⟩
    · split
      · exact (p.incr.imp (fun h => Nat.ne_of_lt h) : (idsL news).Nodup).sublist
          ((segNums_sub (boxesL news)).2.trans (boxesL_num news))
      · exact .nil
    · intro x hx y hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      split at ht
      · obtain ⟨a, rfl, ha⟩ := hsegnew t ht
        have := (i.num q hq s hs).1
        simp only [Slot.num] at *; omega
      · cases ht
  · rw [hhist, ite_eq_left rfl, List.filterMap_append, List.pairwise_append]
    refine ⟨i.sorted, p.incr.sublist ((segNums_sub (boxesL news)).1.trans (boxesL_num news)), ?_⟩
    intro x hx y hy
    obtain ⟨s, hs, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨t, ht, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨a, rfl, ha⟩ := hsegnew t ht
    have := (i.num 0 (by decide) s hs).1
    cases s <;> simp only [Slot.segNum, Option.some.injEq, reduceCtorEq] at hx hy
    subst hx hy
    simp only [Slot.num] at this; omega
  · intro n l hb
    rw [hhist, List.mem_append]
    rcases hfwd _ l hb with ⟨c, hc, _, hb⟩ | hb | ⟨l0, hb, _⟩
    · exact .inl (i.segs n l (hold c hc _ _ hb))
    · exact .inr (by rw [ite_eq_left rfl]; exact mem_segSlots.2 ⟨n, l, rfl, hb⟩)
    · exact .inl (i.segs n l0 hb)
  · intro n l hb
    rw [hhist, List.mem_append]
    rcases hfwd _ l hb with ⟨c, hc, _, hb⟩ | hb | ⟨l0, hb, _⟩
    · exact .inl (i.roots n l (hold c hc _ _ hb))
    · exact absurd hb (p.noroot n l)
    · exact .inl (i.roots n l0 hb)
  · refine isRoot_repl h hF i.nd i.tops hnr fun n l hb => ?_
    simp only [boxes, Kind.box, List.nil_append] at hb
    rcases hbox _ l hb with ⟨c, hc, _, hb⟩ | hb
    · exact hnoroot n l (by simp [boxes, Kind.box]; exact mem_boxesL.2 ⟨c, hc, hb⟩)
    · exact p.noroot n l hb
  · intro ks hk
    rcases h.bkeys_mem rfl hk with hk | hk
    · exact i.keys ks hk
    · simp only [bkeys, Kind.keys, List.singleton_append, List.mem_cons] at hk
      rcases hk with rfl | hk
      · rw [p.key]; exact hks
      · obtain ⟨c, hc, hk⟩ := mem_bkeysL.1 hk
        rcases p.ids_mem hc with ⟨hc, _⟩ | hc
        · have hin : ∀ {T T' : List Inst} {x' : Inst}, Repl (.mk (.block b sel body deps) cs) x' T T' → ks ∈ bkeysL T := by
            intro T T' x' h
            induction h with
            | here r => simp only [bkeysL, bkeys, List.mem_append]; exact .inl (.inr (mem_bkeysL.2 ⟨c, hc, hk⟩))
            | there y _ ih => simp [bkeysL, ih]
            | down k r _ ih => simp [bkeysL, bkeys, ih]
          exact i.keys ks (hin h)
        · exact p.keys ks (mem_bkeysL.2 ⟨c, hc, hk⟩)

end SvelteRender.Pkg16SpecialElements06
