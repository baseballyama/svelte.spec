/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: hydration succeeds over the server output (`claimL_spec`,
  `newL_spec`, `claimH_spec`), for every template and all values, with some or all of the head content.
-/
import SvelteSSR.Pkg16SpecialElements07Claim

namespace SvelteSSR.Pkg16SpecialElements07

/-! ## Blocks -/

theorem c_uniq {L : List Blk} (nd : (idsB L).Nodup) {a b : Blk} (ha : a ∈ L) (hb : b ∈ L) (e : a.c = b.c) : a = b :=
  idsB_uniq nd ha hb (c_mem a) (e ▸ c_mem b)

theorem blk_nodup : ∀ {L : List Blk}, (idsB L).Nodup → L.Nodup
  | [], _ => List.nodup_nil
  | b :: L, nd => by
    simp only [idsB, List.flatMap_cons] at nd
    obtain ⟨-, n2, n3⟩ := List.nodup_append.1 nd
    rw [List.nodup_cons]
    exact ⟨fun h => n3 b.c (c_mem b) b.c (mem_idsB.2 ⟨b, h, c_mem b⟩) rfl, blk_nodup n2⟩

theorem ofH_mark {c : Nat} {h : Str} {K : List Chunk} : ofH h (opens (mark [c] K)) = (ofH h (opens K)).filter fun b => !decide (b.c = c) := by
  rw [opens_mark]; simp [ofH, List.filter_filter, Bool.and_comm]

/-- The next instance of a component whose first unclaimed block is `b`. -/
theorem Ready.found {full : Bool} {K : List Chunk} {h : Str} {o : List D} {hs : List (Str × List D)} (r : Ready full K ((h, o) :: hs))
    (nd : (idsB (opens K)).Nodup) {b : Blk} {L : List Blk} (e : ofH h (opens K) = b :: L) : erL b.B = pruneL o ∧ Ready full (mark [b.c] K) hs := by
  have hb : b ∈ opens K ∧ b.h = h := by
    have : b ∈ ofH h (opens K) := by rw [e]; exact .head _
    simpa [ofH] using this
  have hL : L.filter (fun a => !decide (a.c = b.c)) = L := by
    rw [List.filter_eq_self]
    intro a ha
    have n1 : (b :: L).Nodup := by rw [← e]; exact (blk_nodup nd).filter _
    have ma : a ∈ ofH h (opens K) := by rw [e]; exact .tail _ ha
    have : a ∈ opens K := (List.mem_filter.1 ma).1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact fun e' => (List.nodup_cons.1 n1).1 (c_uniq nd this hb.1 e' ▸ ha)
  have hr := r h
  simp only [e, List.map_cons, List.filter_cons, decide_true, ite_true] at hr
  constructor
  · cases full with
    | true => simp only [ite_true] at hr; exact (List.cons.inj hr).1
    | false => simp only [Bool.false_eq_true, ite_false] at hr; exact (List.cons_prefix_cons.1 hr).1
  · intro h'
    by_cases hh : h' = h
    · subst hh
      simp only [ofH_mark, e, List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hL]
      cases full with
      | true => simp only [ite_true] at hr ⊢; exact (List.cons.inj hr).2
      | false => simp only [Bool.false_eq_true, ite_false] at hr ⊢; exact (List.cons_prefix_cons.1 hr).2
    · have h1 : (ofH h' (opens K)).filter (fun a => !decide (a.c = b.c)) = ofH h' (opens K) := by
        rw [List.filter_eq_self]
        intro a ha
        obtain ⟨h2, h3⟩ := List.mem_filter.1 ha
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        intro e'
        rw [c_uniq nd h2 hb.1 e', hb.2] at h3
        exact hh (of_decide_eq_true h3).symm
      have := r h'
      have h4 : ¬ h = h' := fun e => hh e.symm
      simp only [List.filter_cons, h4, decide_false, Bool.false_eq_true, ite_false] at this
      simp only [ofH_mark, h1]; exact this

/-- The next instance of a component that has no unclaimed block: some head content is missing. -/
theorem Ready.missing {full : Bool} {K : List Chunk} {h : Str} {o : List D} {hs : List (Str × List D)} (r : Ready full K ((h, o) :: hs))
    (e : ofH h (opens K) = []) : full = false ∧ Ready full K hs := by
  have hr := r h
  simp only [e, List.map_nil, List.filter_cons, decide_true, ite_true, List.map_cons] at hr
  have hf : full = false := by cases full <;> simp at hr ⊢
  refine ⟨hf, fun h' => ?_⟩
  by_cases hh : h' = h
  · subst hh; subst hf; simp [e]
  · have := r h'
    have h4 : ¬ h = h' := fun e => hh e.symm
    simp only [List.filter_cons, h4, decide_false, Bool.false_eq_true, ite_false] at this
    exact this

theorem Ready.eq {full : Bool} {K : List Chunk} {a b : List (Str × List D)} (r : Ready full K a) (e : a = b) : Ready full K b := e ▸ r

theorem opens_append (a b : List Chunk) : opens (a ++ b) = opens a ++ opens b := by simp [opens]

theorem mark_other {c : Nat} : ∀ {K : List Chunk}, (∀ b ∈ opens K, b.c ≠ c) → mark [c] K = K
  | [], _ => rfl
  | k :: K, h => by
    have ih := mark_other (c := c) (K := K) fun b hb => h b (by cases k <;> simp [opens] at hb ⊢ <;> simp [hb])
    cases k with
    | blk b => have := h b (by simp [opens]); simp only [mark, List.map_cons, List.mem_singleton, this, ite_false] at ih ⊢; rw [ih]
    | _ => simp only [mark, List.map_cons] at ih ⊢; rw [ih]

theorem curK_mark {X Y : List Chunk} {b : Blk} (nd : (idsB (opens (X ++ .blk b :: Y))).Nodup) :
    curK (mark [b.c] (X ++ .blk b :: Y)) = curK X ++ (b.B ++ .com b.c sC :: curK Y) := by
  have e : opens (X ++ .blk b :: Y) = opens X ++ b :: opens Y := by rw [opens_append]; rfl
  rw [e] at nd
  have n1 := blk_nodup nd
  obtain ⟨-, n2, n3⟩ := List.nodup_append.1 n1
  have h1 : ∀ a ∈ opens X, a.c ≠ b.c := fun a ha h => by
    have := c_uniq nd (List.mem_append_left _ ha) (List.mem_append_right _ (.head _)) h
    exact n3 a ha b (.head _) this
  have h2 : ∀ a ∈ opens Y, a.c ≠ b.c := fun a ha h => by
    have := c_uniq nd (List.mem_append_right _ (.tail _ ha)) (List.mem_append_right _ (.head _)) h
    exact (List.nodup_cons.1 n2).1 (this ▸ ha)
  have : mark [b.c] (X ++ .blk b :: Y) = X ++ .done b :: Y := by
    have a1 := mark_other h1; have a2 := mark_other h2
    simp only [mark, List.map_append, List.map_cons, List.mem_singleton, ite_true] at a1 a2 ⊢; rw [a1, a2]
  rw [this, curK_append]
  simp [curK, Chunk.nodes]

/-! ## The content of `svelte:head` -/

theorem seg_view (h : Str) (c : Nat) (is : List Inst) : view [.mk (.seg h c) is] = ⟨c :: idsL is, [], (c, shapeL is ++ [.com c sC]) :: segsL is⟩ := by
  simp [view, idsL, ids, Kind.ids, shapeL, shape, Kind.wrap, segsL, segs, Kind.sgs]

/-- The content of a `svelte:head` element claims a block: its marker is removed, and the rest is the content. -/
theorem Post.seg {full : Bool} {K : List Chunk} {U : List Blk} {b : Blk} {hs : List (Str × List D)} {n n' : Nat} {ops : List Op} {hd : List DN} {is : List Inst}
    (h : Str) (hb : b ∈ opens K) (d : Dis [] K n) (p : Post full b.B (mark [b.c] K) U hs n ops hd n' (view is)) :
    Post full [] K (b :: U) hs n (.del [b.m] :: ops) hd n' (view [.mk (.seg h b.c) is]) := by
  have s2 : ∀ a ∈ U, a ∈ opens K ∧ a.c ∉ [b.c] := fun a ha => opens_mark_sub (p.sub a ha)
  have sub : ∀ a ∈ b :: U, a ∈ opens K := fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb
    · exact (s2 a ha).1
  have nd : ((b :: U).map Blk.c).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, p.nd⟩
    obtain ⟨a, ha, e⟩ := List.mem_map.1 m
    exact (s2 a ha).2 (by simp [e])
  have nA := d.nodup sub nd
  have lA := d.lt sub
  have e0 : idsF ([] : List DN) ++ idsB (b :: U) = (b.m :: idsF b.B ++ [b.c]) ++ idsB U := by
    simp [idsF, idsB, Blk.nodes, idsF_append, idsT]
  have pm : ((Kind.seg h b.c).ids ++ (pre b.B U).ids).Perm (b.c :: (idsF b.B ++ idsB U)) := by simp [Kind.ids, pre]
  rw [e0] at nA lA
  have nB : (b.c :: (idsF b.B ++ idsB U)).Nodup ∧ b.m ∉ b.c :: (idsF b.B ++ idsB U) := by
    have : ((b.m :: idsF b.B ++ [b.c]) ++ idsB U).Perm (b.m :: b.c :: (idsF b.B ++ idsB U)) := by
      rw [List.perm_iff_count]; intro x
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have := this.nodup_iff.1 nA
    rw [List.nodup_cons] at this
    exact ⟨this.2, this.1⟩
  have okp : (pre b.B U).OK := pre_ok (List.nodup_cons.1 nB.1).2
  have ndk : ((Kind.seg h b.c).ids ++ (pre b.B U).ids).Nodup := nB.1
  have ok1 : ((Kind.seg h b.c).on (pre b.B U)).OK := ok_on okp ndk
  have hm : ∀ F : List DN, b.m ∉ idsF F → homF (.del [b.m]) F = F := fun F hF => homF_frame _ _ fun i hi => by
    rw [List.mem_singleton.1 hi]; exact hF
  simp only [List.mem_cons, List.mem_append, not_or] at nB
  have u1 : Upd (pre [] (b :: U)) n ((Kind.seg h b.c).on (pre b.B U)) [.del [b.m]] n := by
    refine ⟨Nat.le_refl _, ok1, ?_, ?_, rfl, ?_, [], List.nodup_nil, by simp, by simp [tails, Op.tail, homs_nil_ops], ?_⟩
    · intro x hx
      refine .inl ?_
      show x ∈ idsF [] ++ idsB (b :: U)
      rw [e0]
      simp only [Kind.on, Kind.ids, pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h]
    · intro x hx
      refine .inl ?_
      show x ∈ idsF [] ++ idsB (b :: U)
      rw [e0]
      simp only [touches, List.flatMap_cons, List.flatMap_nil, Op.touch, List.append_nil, List.mem_singleton] at hx
      simp [hx]
    · intro g hg
      simp only [pre, List.map_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · have e1 := ok1.look (g := (b.c, b.B ++ [.com b.c sC])) (by simp [Kind.on, Kind.sgs, pre])
        simp only at e1 ⊢
        rw [e1]
        simp only [homs, List.foldl_cons, List.foldl_nil, Blk.nodes, List.cons_append, homF, homT, Op.at_, List.mem_singleton, ite_true, List.nil_append]
        exact hm _ (by simp [idsF_append, idsF, idsT, nB.2.2.1, nB.2.1])
      · rw [ok1.look (g := g) (by simp only [Kind.on, pre]; exact List.mem_append_right _ hg)]
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
        exact hm _ fun m => nB.2.2.2 (mem_idsB.2 ⟨a, ha, m⟩)
    · intro g hg
      refine .inr ?_
      simp only [Kind.on, Kind.sgs, pre, List.cons_append, List.nil_append, List.mem_cons] at hg
      simp only [pre, List.map_cons, List.mem_cons]
      rcases hg with rfl | hg
      · exact .inl rfl
      · exact .inr (List.mem_map_of_mem hg)
  have u2 := p.upd.wrap (k := .seg h b.c) okp ndk fun x hx => by
    have := pm.mem_iff.1 hx
    refine lA x ?_
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this ⊢
    rcases this with h | h | h <;> simp [h]
  have u := Upd.trans (v := pre [] (b :: U)) (fun x hx => lA x (by have : x ∈ idsF [] ++ idsB (b :: U) := hx; rwa [e0] at this))
    (pre_ok (by rw [e0]; exact nA)) u1 u2
  refine ⟨sub, nd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p.hd, mark_mark]; rfl
  · have := p.rdy; rw [mark_mark] at this; exact this
  · rw [view_mk]; exact u
  · intro x hx
    show x ∈ idsF [] ++ idsB (b :: U)
    rw [e0]
    simp only [touches, List.flatMap_cons, List.mem_append, Op.touch, List.mem_singleton] at hx
    rcases hx with rfl | hx
    · simp
    · have := p.old x (by simpa [touches] using hx)
      simp only [pre, List.mem_append] at this
      rcases this with h | h <;> simp [h]
  · intro op hop
    rcases List.mem_cons.1 hop with rfl | hop
    · exact ⟨b, .head _, rfl⟩
    · exact (p.soft op hop).mono (fun a ha => .tail _ ha) (Nat.le_refl _)

/-- The content of a `svelte:head` element that is missing is created and appended, once. -/
theorem Post.create {full : Bool} (hf : full = false) {K : List Chunk} {U : List Blk} {hs : List (Str × List D)} {n n' : Nat} {ops : List Op} {hd : List DN} {is : List Inst}
    (h : Str) (d : Dis [] K n) (p : Post full [] K U hs (n + 1) ops hd n' (view is).hide) (fr : ∀ x ∈ idsF (shapeL is), n + 1 ≤ x) :
    Post full [] K U hs n (.append (shapeL is ++ [.com n sC]) :: ops) hd n' (view [.mk (.seg h n) is]) := by
  have lA := d.lt p.sub
  have le := p.upd.le
  have own : ∀ x ∈ idsL is, x ≠ n := by
    intro x hx e
    rcases p.upd.own x hx with h1 | h1
    · have := lA x h1; omega
    · omega
  have ok : (view [.mk (.seg h n) is]).OK := by
    refine view_ok1 _ ?_
    simp only [ids, Kind.ids, List.cons_append, List.nil_append, List.nodup_cons]
    exact ⟨fun m => own n m rfl, p.upd.ok.nd⟩
  have fz : homs ops (shapeL is ++ [.com n sC]) = shapeL is ++ [.com n sC] := homs_frame _ _ fun i hi m => by
    have h1 := lA i (p.old i hi)
    simp only [idsF_append, idsF, idsT, List.append_nil, List.mem_append, List.mem_singleton] at m
    rcases m with m | m
    · have := fr i m; omega
    · omega
  have lk : ∀ a, a ≠ n → look (view [.mk (.seg h n) is]).sgs a = look (segsL is) a := fun a ha => by
    have : ¬ n = a := fun e => ha e.symm
    rw [seg_view]; simp [look, this]
  refine ⟨p.sub, p.nd, p.hd, p.rdy, ⟨by omega, ok, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [seg_view] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr (by omega)
    · rcases p.upd.own x hx with h1 | h1
      · exact .inl h1
      · exact .inr (by omega)
  · intro x hx; exact .inl (p.old x (by simpa [touches, Op.touch] using hx))
  · rw [seg_view]; exact homs_nil _
  · intro g hg
    have h1 := p.upd.sg g hg
    have h2 := lA g.1 ((pre_ok (d.nodup p.sub p.nd)).sgk hg)
    have h3 : homF (.append (shapeL is ++ [.com n sC])) g.2 = g.2 := homF_frame _ _ (by simp [Op.touch])
    rw [homs_cons, h3, h1, lk _ (by omega)]; rfl
  · obtain ⟨ns, a, b, c, e⟩ := p.upd.new
    refine ⟨n :: ns, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]; exact ⟨fun m => by have := b n m; omega, a⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := b x hx; omega
    · have h1 : look (view [.mk (.seg h n) is]).sgs n = shapeL is ++ [.com n sC] := ok.look (g := (n, shapeL is ++ [.com n sC])) (by rw [seg_view]; exact .head _)
      simp only [tails, Op.tail, List.flatMap_cons, h1, fz, c]
      congr 1
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      rw [lk x (by have := b x hx; omega)]; rfl
    · intro g hg
      rw [seg_view] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl (.head _)
      · exact (e g hg).imp_left fun m => .tail _ m
  · intro x hx; exact p.old x (by simpa [touches, Op.touch] using hx)
  · intro op hop
    rcases List.mem_cons.1 hop with rfl | hop
    · refine ⟨hf, fun x hx => ?_⟩
      simp only [idsF_append, idsF, idsT, List.append_nil, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · have := fr x hx; omega
      · omega
    · exact (p.soft op hop).mono (fun _ h => h) (Nat.le_succ n)

/-! ## The nodes at the cursor -/

theorem er_com {x : DN} {s : Str} (h : er x = .comment s) : ∃ i, x = .com i s := by
  cases x <;> simp [er] at h; exact ⟨_, by rw [h]⟩

theorem er_text {x : DN} {s : Str} (h : er x = .text s) : ∃ i, x = .text i s := by
  cases x <;> simp [er] at h; exact ⟨_, by rw [h]⟩

theorem er_el {x : DN} {t : Str} {as : List (Str × Str)} {cs : List D} (h : er x = .element .html t as [] cs) : ∃ i ks, x = .el i t as ks ∧ erL ks = cs := by
  cases x <;> simp [er] at h; exact ⟨_, _, by rw [h.1, h.2.1], h.2.2⟩

theorem erL_nil {F : List DN} (h : erL F = []) : F = [] := by cases F <;> simp [erL] at h; rfl

theorem erL_cons {F : List DN} {d : D} {ds : List D} (h : erL F = d :: ds) : ∃ x G, F = x :: G ∧ er x = d ∧ erL G = ds := by
  cases F <;> simp [erL] at h; exact ⟨_, _, rfl, h.1, h.2⟩

theorem erL_split {F : List DN} {a b : List D} (h : erL F = a ++ b) : ∃ G H, F = G ++ H ∧ erL G = a ∧ erL H = b := by
  rw [erL_map] at h
  obtain ⟨G, H, h1, h2, h3⟩ := List.map_eq_append_iff.1 h
  exact ⟨G, H, h1, by rw [erL_map, h2], by rw [erL_map, h3]⟩

/-- The nodes between two comments. -/
theorem erL_between {F : List DN} {o c : Str} {a : List D} (h0 : erL F = pruneL (.comment o :: a ++ [.comment c])) :
    ∃ i j G, F = .com i o :: G ++ [.com j c] ∧ erL G = pruneL a := by
  have h : erL F = .comment o :: (pruneL a ++ [.comment c]) := by rw [h0]; simp [pruneL, pruneT, pruneL_append]
  clear h0
  obtain ⟨x, G, eF, hx, hnew⟩ := erL_cons h
  subst eF
  clear h
  have h := hnew
  clear hnew
  obtain ⟨i, rfl⟩ := er_com hx
  obtain ⟨G, H, rfl, h1, h2⟩ := erL_split h
  obtain ⟨y, H', rfl, hy, h3⟩ := erL_cons h2
  obtain ⟨j, rfl⟩ := er_com hy
  rw [erL_nil h3]
  exact ⟨i, j, G, rfl, h1⟩

/-- The nodes do not start with a Text node: the server writes a comment before each text run. -/
def Starts (F : List DN) : Prop := ∀ i s G, F ≠ .text i s :: G

mutual
theorem outN_start (E : Env) : ∀ (x : Node), (outN E x).here = [] ∨ (∃ s r, (outN E x).here = .comment s :: r) ∨ ∃ t as cs r, (outN E x).here = .element .html t as [] cs :: r
  | .text _ => .inr (.inl ⟨_, _, rfl⟩)
  | .el .. => .inr (.inr ⟨_, _, _, _, rfl⟩)
  | .html _ => .inr (.inl ⟨_, _, rfl⟩)
  | .title _ => .inl rfl
  | .block .. => .inr (.inl ⟨_, _, rfl⟩)
  | .comp .. => .inr (.inl ⟨_, _, rfl⟩)
  | .head _ => .inl rfl
  | .glob .. => .inl rfl
end

theorem outL_start (E : Env) : ∀ (xs : List Node), (outL E xs).here = [] ∨ (∃ s r, (outL E xs).here = .comment s :: r) ∨
    ∃ t as cs r, (outL E xs).here = .element .html t as [] cs :: r
  | [] => .inl rfl
  | x :: xs => by
    simp only [outL, Out.add]
    rcases outN_start E x with h | ⟨s, r, h⟩ | ⟨t, as, cs, r, h⟩
    · rw [h]; exact outL_start E xs
    · rw [h]; exact .inr (.inl ⟨_, _, rfl⟩)
    · rw [h]; exact .inr (.inr ⟨_, _, _, _, rfl⟩)

theorem starts_out {E : Env} {xs : List Node} {F R : List DN} (h : erL F = pruneL (outL E xs).here) (hR : Starts R) : Starts (F ++ R) := by
  rcases outL_start E xs with e | ⟨s, r, e⟩ | ⟨t, as, cs, r, e⟩
  · rw [e] at h; rw [erL_nil h]; exact hR
  · rw [e] at h
    obtain ⟨x, G, rfl, hx, -⟩ := erL_cons (by simpa [pruneL, pruneT] using h)
    obtain ⟨i, rfl⟩ := er_com hx
    intro i s G e; simp at e
  · rw [e] at h
    obtain ⟨x, G, rfl, hx, -⟩ := erL_cons (by simpa [pruneL, pruneT] using h)
    obtain ⟨i, ks, rfl, -⟩ := er_el hx
    intro i s G e; simp at e

theorem starts_com (i : Nat) (s : Str) (F : List DN) : Starts (.com i s :: F) := fun _ _ _ e => by simp at e

theorem starts_nil : Starts [] := fun _ _ _ e => by simp at e

theorem mark_nocom : ∀ (F : List DN), ∀ x ∈ erL (markF F), ∀ s, x ≠ .comment s
  | [], _, h, _ => by cases h
  | y :: F, x, h, s => by
    simp only [markF, erL_append, List.mem_append] at h
    rcases h with h | h
    · cases y with
      | text i t =>
        simp only [markT] at h; split at h
        · cases h
        · simp [erL, er] at h; simp [h]
      | com => cases h
      | el => simp [markT, erL, er] at h; simp [h]
    · exact mark_nocom F x h s

/-! ## The claims -/

/-- `g` hydrates what the server rendered for `out`. -/
def Claims (E : Env) (full : Bool) (Hs : List Str) (g : List DN → List DN → Nat → Option Cl) (out : Env → Out) : Prop :=
  ∀ (F R : List DN) (K : List Chunk) (hs : List (Str × List D)) (n : Nat), erL F = pruneL (out E).here → Starts R → Ready full K ((out E).heads ++ hs) →
    KOK Hs K → (∀ p ∈ (out E).heads, p.1 ∈ Hs) → Dis F K n →
    ∃ U is ops hd n', g (F ++ R) (curK K) n = some ⟨is, R, ops, hd, n'⟩ ∧ Post full F K U hs n ops hd n' (view is) ∧ Is E is out

/-- `g` creates what the client shows for `out`, with the head content that the server rendered for the components in it. -/
def News (E : Env) (full : Bool) (Hs : List Str) (g : List DN → Nat → Option Cl) (out : Env → Out) : Prop :=
  ∀ (K : List Chunk) (hs : List (Str × List D)) (n : Nat), Ready full K ((out E).heads ++ hs) →
    KOK Hs K → (∀ p ∈ (out E).heads, p.1 ∈ Hs) → Dis [] K n →
    ∃ U is ops hd n', g (curK K) n = some ⟨is, [], ops, hd, n'⟩ ∧ Post full [] K U hs n ops hd n' (view is).hide ∧ Is E is out ∧
      ∀ x ∈ idsF (shapeL is), n ≤ x

/-- `g` hydrates the `svelte:head` elements of a template. -/
def Heads (E : Env) (full : Bool) (Hs : List Str) (g : List DN → Nat → Option Cl) (out : Env → Out) : Prop :=
  ∀ (K : List Chunk) (hs : List (Str × List D)) (n : Nat), Ready full K ((out E).heads ++ hs) →
    KOK Hs K → (∀ p ∈ (out E).heads, p.1 ∈ Hs) → Dis [] K n →
    ∃ U is ops hd n', g (curK K) n = some ⟨is, [], ops, hd, n'⟩ ∧ Post full [] K U hs n ops hd n' (view is) ∧ Is E is out ∧ shapeL is = []

theorem Dis.left {F G : List DN} {K : List Chunk} {n : Nat} (d : Dis (F ++ G) K n) : Dis F K n := by
  have := Dis.sub (cs := []) d (G := F) (by
    have := (List.nodup_append.1 d.1).1; rw [idsF_append] at this; exact (List.nodup_append.1 this).1)
    (fun x hx => by simp [idsF_append, hx]) (Nat.le_refl _)
  rwa [mark_nil] at this

theorem Dis.right {F G : List DN} {K : List Chunk} {cs : List Nat} {n m : Nat} (d : Dis (F ++ G) K n) (l : n ≤ m) : Dis G (mark cs K) m :=
  Dis.sub d (by have := (List.nodup_append.1 d.1).1; rw [idsF_append] at this; exact (List.nodup_append.1 this).2.1)
    (fun x hx => by simp [idsF_append, hx]) l

theorem Dis.inner {F G : List DN} {K : List Chunk} {n : Nat} (d : Dis G K n) {l : List Nat} (h : ∀ x, (idsF G).count x = l.count x + (idsF F).count x) : Dis F K n := by
  have n1 := (List.nodup_append.1 d.1).1
  have := Dis.sub (cs := []) d (G := F) (cnt_nodup (fun x => by rw [h x]; omega) n1)
    (fun x hx => cnt_mem (l := idsF F) (fun x => by rw [h x]; omega) hx) (Nat.le_refl _)
  rwa [mark_nil] at this

/-- A leaf whose nodes the server rendered. -/
theorem leaf_post {full : Bool} {G : List DN} {K : List Chunk} {hs : List (Str × List D)} {n : Nat} (k : Kind) (hG : G = k.wrap []) (hs0 : k.sgs [] = [])
    (hi : ∀ x, (idsF G).count x = k.ids.count x) (r : Ready full K hs) (d : Dis G K n) : Post full G K [] hs n [] (curK K) n (view [.mk k []]) := by
  rw [view_mk]
  exact (Post.nil r).wrap k hG hs0 (fun x => by simp [hi, idsF]) d

theorem leaf_new {full : Bool} {K : List Chunk} {hs : List (Str × List D)} {n m : Nat} (k : Kind) (hs0 : ∀ ds, k.sgs ds = []) (nk : k.ids.Nodup)
    (l : n ≤ m) (hk : ∀ x ∈ k.ids, n ≤ x ∧ x < m) (r : Ready full K hs) (d : Dis [] K n) : Post full [] K [] hs n [] (curK K) m (view [.mk k []]).hide :=
  (Post.nil r).around k hs0 nk l hk d

section
variable {E : Env} {full : Bool} {Hs : List Str}

theorem claimKeys_spec {f : Nat → List DN → List DN → Nat → Option Cl} {body : Nat → List Node}
    (hf : ∀ k, Claims E full Hs (f k) fun E => outF E (body k)) :
    ∀ (ks : List Nat) (F R : List DN) (K : List Chunk) (hs : List (Str × List D)) (n : Nat),
    erL F = pruneL (outKeys (fun k => outF E (body k)) ks).here → Starts R → Ready full K ((outKeys (fun k => outF E (body k)) ks).heads ++ hs) →
    KOK Hs K → (∀ p ∈ (outKeys (fun k => outF E (body k)) ks).heads, p.1 ∈ Hs) → Dis F K n →
    ∃ U is ops hd n', claimKeys f ks (F ++ R) (curK K) n = some ⟨is, R, ops, hd, n'⟩ ∧ Post full F K U hs n ops hd n' (view is) ∧ keysOf is = ks ∧
      ∀ b ∈ is, ∃ a k ds, b = .mk (.branch a k) ds ∧ Is E ds fun E => outF E (body k)
  | [], F, R, K, hs, n, h1, h2, h3, h4, h5, h6 => by
    rw [erL_nil h1]
    exact ⟨[], [], [], curK K, n, rfl, Post.nil h3, rfl, fun _ h => by cases h⟩
  | k :: ks, F, R, K, hs, n, h1, h2, h3, h4, h5, h6 => by
    have e : (outKeys (fun k => outF E (body k)) (k :: ks)).here = .comment brO :: ((outF E (body k)).here ++ (outKeys (fun k => outF E (body k)) ks).here) := rfl
    rw [e] at h1
    obtain ⟨x, G, eF, hx, hnew⟩ := erL_cons (by simpa [pruneL, pruneT] using h1)
    subst eF
    clear h1
    have h1 := hnew
    clear hnew
    obtain ⟨a, rfl⟩ := er_com hx
    rw [pruneL_append] at h1
    obtain ⟨G1, G2, rfl, g1, g2⟩ := erL_split h1
    have hR : Starts (G2 ++ R) := by
      cases ks with
      | nil => rw [erL_nil g2]; exact h2
      | cons j ks =>
        obtain ⟨y, G', rfl, hy, -⟩ := erL_cons (by simpa [outKeys, Out.add, Out.branch, pruneL, pruneT] using g2)
        obtain ⟨i, rfl⟩ := er_com hy
        exact starts_com _ _ _
    have e2 : (outKeys (fun k => outF E (body k)) (k :: ks)).heads = (outF E (body k)).heads ++ (outKeys (fun k => outF E (body k)) ks).heads := rfl
    rw [e2] at h3 h5
    have d1 : Dis ((.com a brO :: G1) ++ G2) K n := h6
    have ct : ∀ x, (idsF (DN.com a brO :: G1)).count x = (Kind.branch a k).ids.count x + (idsF G1).count x := fun x => by
      simp only [idsF, idsT, Kind.ids, List.count_append]
    obtain ⟨U, is, ops, hd, m, r1, p1, q1⟩ := hf k G1 (G2 ++ R) K _ n g1 hR (h3.eq (List.append_assoc _ _ _)) h4 (fun p hp => h5 p (List.mem_append_left _ hp))
      (d1.left.inner ct)
    have w1 := p1.wrap (.branch a k) (G := .com a brO :: G1) rfl rfl ct d1.left
    obtain ⟨V, js, ops', hd', l, r2, p2, q2, q3⟩ := claimKeys_spec hf ks G2 R (mark (U.map Blk.c) K) hs m g2 h2 p1.rdy (KOK_mark h4)
      (fun p hp => h5 p (List.mem_append_right _ hp)) (d1.right p1.upd.le)
    refine ⟨U ++ V, .mk (.branch a k) is :: js, ops ++ ops', hd', l, ?_, ?_, ?_, ?_⟩
    · rw [← p1.hd] at r2
      simp only [List.cons_append, List.append_assoc, claimKeys, ite_true, r1, Option.bind_some, r2, Option.map_some]
    · have := Post.seq d1 w1 p2
      rw [← view_mk, ← view_append] at this; exact this
    · simp only [keysOf, List.filterMap_cons, Inst.key] at q2 ⊢; rw [q2]
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, _, _, rfl, q1⟩
      · exact q3 b hb

theorem newKeys_spec {f : Nat → List DN → Nat → Option Cl} {body : Nat → List Node}
    (hf : ∀ k, News E full Hs (f k) fun E => outF E (body k)) :
    ∀ (ks : List Nat) (K : List Chunk) (hs : List (Str × List D)) (n : Nat),
    Ready full K ((outKeys (fun k => outF E (body k)) ks).heads ++ hs) →
    KOK Hs K → (∀ p ∈ (outKeys (fun k => outF E (body k)) ks).heads, p.1 ∈ Hs) → Dis [] K n →
    ∃ U is ops hd n', newKeys f ks (curK K) n = some ⟨is, [], ops, hd, n'⟩ ∧ Post full [] K U hs n ops hd n' (view is).hide ∧ keysOf is = ks ∧
      (∀ b ∈ is, ∃ a k ds, b = .mk (.branch a k) ds ∧ Is E ds fun E => outF E (body k)) ∧ ∀ x ∈ idsF (shapeL is), n ≤ x
  | [], K, hs, n, h3, h4, h5, h6 =>
    ⟨[], [], [], curK K, n, rfl, Post.nil h3, rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  | k :: ks, K, hs, n, h3, h4, h5, h6 => by
    have e2 : (outKeys (fun k => outF E (body k)) (k :: ks)).heads = (outF E (body k)).heads ++ (outKeys (fun k => outF E (body k)) ks).heads := rfl
    rw [e2] at h3 h5
    have d1 : Dis ([] ++ []) K n := h6
    have d' : Dis [] K (n + 1) := ⟨h6.1, fun x hx => Nat.lt_succ_of_lt (h6.2 x hx)⟩
    obtain ⟨U, is, ops, hd, m, r1, p1, q1, s1⟩ := hf k K _ (n + 1) (h3.eq (List.append_assoc _ _ _)) h4 (fun p hp => h5 p (List.mem_append_left _ hp)) d'
    have l1 := p1.upd.le
    have w1 := p1.around (n := n) (.branch n k) (fun _ => rfl) (by simp [Kind.ids]) (by omega) (by simp [Kind.ids]) h6
    obtain ⟨V, js, ops', hd', l, r2, p2, q2, q3, s2⟩ := newKeys_spec hf ks (mark (U.map Blk.c) K) hs m p1.rdy (KOK_mark h4)
      (fun p hp => h5 p (List.mem_append_right _ hp)) (d1.right (by omega))
    refine ⟨U ++ V, .mk (.branch n k) is :: js, ops ++ ops', hd', l, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← p1.hd] at r2
      simp only [newKeys, r1, Option.bind_some, r2, Option.map_some]
    · have := Post.seq d1 w1 p2
      rw [← hide_app] at this; exact this
    · simp only [keysOf, List.filterMap_cons, Inst.key] at q2 ⊢; rw [q2]
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, _, _, rfl, q1⟩
      · exact q3 b hb
    · intro x hx
      simp only [shapeL, shape, Kind.wrap, idsF_append, idsF, idsT, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · omega
      · have := s1 x hx; omega
      · have := s2 x hx; omega

/-- A fragment with its title elements. -/
theorem claimF {ns : List Node} (h : Claims E full Hs (claimL E ns) fun E => outL E ns) :
    Claims E full Hs (fun cur hd n => (claimL E ns cur hd n).map fun r => { r with is := r.is ++ mkTitles E ns }) fun E => outF E ns := by
  intro F R K hs n h1 h2 h3 h4 h5 h6
  have e1 : (outF E ns).here = (outL E ns).here := by simp [outF, Out.add]
  have e2 : (outF E ns).heads = (outL E ns).heads := by simp [outF, Out.add]
  rw [e1] at h1; rw [e2] at h3 h5
  obtain ⟨U, is, ops, hd, m, r, p, q⟩ := h F R K hs n h1 h2 h3 h4 h5 h6
  exact ⟨U, is ++ mkTitles E ns, ops, hd, m, by simp only [r, Option.map_some], by rw [view_add_titles]; exact p, q.frag⟩

theorem newF {ns : List Node} (h : News E full Hs (newL E ns) fun E => outL E ns) :
    News E full Hs (fun hd n => (newL E ns hd n).map fun r => { r with is := r.is ++ mkTitles E ns }) fun E => outF E ns := by
  intro K hs n h3 h4 h5 h6
  have e2 : (outF E ns).heads = (outL E ns).heads := by simp [outF, Out.add]
  rw [e2] at h3 h5
  obtain ⟨U, is, ops, hd, m, r, p, q, s⟩ := h K hs n h3 h4 h5 h6
  have e : shapeL (is ++ mkTitles E ns) = shapeL is := congrArg View.shp (view_add_titles E is ns)
  exact ⟨U, is ++ mkTitles E ns, ops, hd, m, by simp only [r, Option.map_some], by rw [view_add_titles]; exact p, q.frag, by rw [e]; exact s⟩

/-- The empty text run: the server wrote only the comment, and the client adds the Text node. -/
theorem text_post {K : List Chunk} {hs : List (Str × List D)} {n o : Nat} {p : List Part} (r : Ready full K hs) (d : Dis [.com o tO] K n) :
    Post full [.com o tO] K [] hs n [.after o [.text n []]] (curK K) (n + 1) (view [.mk (.text o n p []) []]) := by
  have ho : o < n := d.2 o (by simp [idsF, idsT])
  have e1 : (pre [.com o tO] []).ids = [o] := rfl
  refine ⟨(fun _ h => by cases h), List.nodup_nil, by rw [List.map_nil, mark_nil], by rw [List.map_nil, mark_nil]; exact r,
    ⟨Nat.le_succ _, view_ok1 _ ?_, ?_, ?_, ?_, (fun _ h => by cases h), [], List.nodup_nil, by simp, rfl, fun _ h => by cases h⟩, ?_, ?_⟩
  · simp only [ids, Kind.ids, idsL, List.append_nil, List.nodup_cons, List.mem_singleton]
    exact ⟨by omega, by simp, by simp⟩
  · intro x hx
    simp only [view, idsL, ids, Kind.ids, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [e1]
    rcases hx with rfl | rfl
    · exact .inl (.head _)
    · exact .inr (by omega)
  · intro x hx; exact .inl (by simpa [touches, Op.touch, e1] using hx)
  · simp [homs, pre, homF, homT, Op.at_, view, shapeL, shape, Kind.wrap]
  · intro x hx; simpa [touches, Op.touch, e1] using hx
  · intro op hop
    rw [List.mem_singleton.1 hop]
    exact ⟨n, Nat.le_refl _, rfl⟩

theorem count_between (o c : Nat) (s t : Str) (F : List DN) (x : Nat) :
    (idsF (DN.com o s :: F ++ [.com c t])).count x = [o, c].count x + (idsF F).count x := by
  simp only [idsF, idsT, idsF_append, List.cons_append, List.nil_append, List.append_nil, List.count_append, List.count_cons, List.count_nil]; omega

theorem Dis.nil {F : List DN} {K : List Chunk} {n : Nat} (d : Dis F K n) : Dis [] K n := by
  have := Dis.sub (cs := []) d (G := []) List.nodup_nil (fun _ h => by cases h) (Nat.le_refl _)
  rwa [mark_nil] at this

variable (E full Hs)

/-- A component hydrates what the server rendered for it, whatever nodes follow in the target. -/
theorem claimComp (h : Str) (body : List Node) (H : Heads E full Hs (claimH E h body) fun E => outH E h body)
    (B : Claims E full Hs (claimL E body) fun E => outL E body) (F R : List DN) (K : List Chunk) (hs : List (Str × List D)) (n : Nat)
    (h1 : erL F = pruneL (outN E (.comp h body)).here) (h3 : Ready full K ((outN E (.comp h body)).heads ++ hs))
    (h4 : KOK Hs K) (h5 : ∀ p ∈ (outN E (.comp h body)).heads, p.1 ∈ Hs) (h6 : Dis F K n) :
    ∃ U is ops hd n', claimN E (.comp h body) (F ++ R) (curK K) n = some ⟨is, R, ops, hd, n'⟩ ∧ Post full F K U hs n ops hd n' (view is) ∧
      Is E is fun E => outN E (.comp h body) := by
  simp only [outN, Out.between, Out.add, outH_here, List.nil_append] at h1 h3 h5
  obtain ⟨o, c, G, rfl, hG⟩ := erL_between h1
  have ct := count_between o c cO cC G
  have dG : Dis ([] ++ G) K n := h6.inner (l := [o, c]) ct
  obtain ⟨U, is, ops, hd, m, r1, p1, q1, -⟩ := H K _ n (h3.eq (List.append_assoc _ _ _)) h4 (fun p hp => h5 p (List.mem_append_left _ hp)) h6.nil
  obtain ⟨V, js, ops', hd', l, r2, p2, q2⟩ := B G (.com c cC :: R) _ hs m hG (starts_com _ _ _) p1.rdy (KOK_mark h4)
    (fun p hp => h5 p (List.mem_append_right _ hp)) (dG.right p1.upd.le)
  have p := Post.seq dG p1 p2
  rw [← view_append] at p
  refine ⟨U ++ V, _, _, _, _, ?_, by have := p.wrap (.comp o c) rfl rfl ct h6; rw [← view_mk] at this; exact this,
    (q1.app q2).on _ (by simp) rfl fun _ => rfl⟩
  rw [← p1.hd] at r2
  simp only [List.cons_append, List.append_assoc, List.nil_append, claimN, ite_true, r1, r2, Option.bind_some, endsWith]

mutual
theorem claimN_spec : ∀ (x : Node), Claims E full Hs (claimN E x) fun E => outN E x
  | .text p => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    simp only [outN, pruneL, pruneT, List.append_nil, List.cons_append, List.nil_append] at h1
    obtain ⟨x, G, eF, hx, hnew⟩ := erL_cons h1
    subst eF
    clear h1
    have h1 := hnew
    clear hnew
    obtain ⟨o, rfl⟩ := er_com hx
    have isx : ∀ i, Is E [.mk (.text o i p (textOf E p)) []] fun E => outN E (.text p) := fun i => (Is.nil E).on _ (by simp) rfl fun _ => rfl
    by_cases hs : textOf E p = []
    · rw [hs] at h1 isx
      rw [erL_nil (F := G) (by simpa using h1)] at h6 ⊢
      refine ⟨[], _, _, _, _, ?_, text_post h3 h6, isx n⟩
      simp only [List.cons_append, List.nil_append, claimN, ite_true, hs]
      cases R with
      | nil => rfl
      | cons y R =>
        cases y with
        | text i s => exact absurd rfl (h2 i s R)
        | _ => rfl
    · simp only [hs, ite_false] at h1
      obtain ⟨y, G', eF, hy, hnew⟩ := erL_cons h1
      subst eF
      clear h1
      have h1 := hnew
      clear hnew
      obtain ⟨i, rfl⟩ := er_text hy
      rw [erL_nil h1] at h6 ⊢
      refine ⟨[], _, _, _, _, ?_, leaf_post (.text o i p (textOf E p)) rfl rfl (fun x => by simp [idsF, idsT, Kind.ids]) h3 h6, isx i⟩
      simp only [List.cons_append, List.nil_append, claimN, ite_true]
  | .el tag ats cs => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    simp only [outN, pruneL, pruneT, List.append_nil] at h1
    obtain ⟨x, G, eF, hx, hnew⟩ := erL_cons h1
    subst eF
    clear h1
    have h1 := hnew
    clear hnew
    obtain ⟨i, ks, rfl, hk⟩ := er_el hx
    rw [erL_nil h1] at h6 ⊢
    have ct : ∀ x, (idsF [DN.el i tag (attrsOf E ats) ks]).count x = (Kind.el i tag ats (attrsOf E ats)).ids.count x + (idsF ks).count x := fun x => by
      simp only [idsF, idsT, Kind.ids, List.append_nil, List.count_cons, List.count_nil]; omega
    obtain ⟨U, is, ops, hd, m, r, p, q⟩ := claimL_spec cs ks [] K hs n hk starts_nil h3 h4 h5 (h6.inner ct)
    refine ⟨U, _, _, _, _, ?_, by have := p.wrap (.el i tag ats (attrsOf E ats)) rfl rfl ct h6; rw [← view_mk] at this; exact this,
      q.on _ (by simp) rfl fun _ => rfl⟩
    rw [List.append_nil] at r
    simp only [List.cons_append, List.nil_append, claimN, ite_true, r, Option.bind_some]
  | .html e => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    simp only [outN] at h1
    obtain ⟨o, c, f, rfl, hf⟩ := erL_between h1
    rw [mark_prune] at hf
    have hn : ∀ x ∈ f, ∀ i, x ≠ .com i hC := fun x hx i e' => by
      have : er x ∈ erL (markF (E.html e)) := by rw [← hf, erL_map]; exact List.mem_map_of_mem hx
      exact mark_nocom _ _ this hC (by rw [e']; rfl)
    refine ⟨[], _, _, _, _, ?_, leaf_post (.html o c e f) rfl rfl
      (fun x => by rw [count_between]; simp only [Kind.ids, List.count_cons, List.count_nil]; omega) h3 h6, (Is.nil E).on _ (by simp) ?_ fun _ => rfl⟩
    · simp only [List.cons_append, List.append_assoc, List.nil_append, claimN, ite_true, findM_skip hn, findM, Option.map_some, List.append_nil]
    · simp only [Kind.show, hf]; rfl
  | .title _ => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    rw [erL_nil h1]; exact ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E⟩
  | .head _ => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    rw [erL_nil h1]; exact ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E⟩
  | .glob g its => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    rw [erL_nil h1] at h6 ⊢
    exact ⟨[], _, _, _, _, rfl, leaf_post (.glob g its _) rfl rfl (fun x => rfl) h3 h6, (Is.nil E).on _ (by simp) rfl fun _ => rfl⟩
  | .block e body => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    have e0 : outN E (.block e body) = (outKeys (fun k => outF E (body k)) (keys E e)).between bO bC := rfl
    simp only [e0, Out.between] at h1 h3 h5
    obtain ⟨o, c, G, rfl, hG⟩ := erL_between h1
    have ct := count_between o c bO bC G
    obtain ⟨U, is, ops, hd, m, r, p, q1, q2⟩ := claimKeys_spec (fun k => claimF (claimL_spec (body k))) (keys E e) G (.com c bC :: R) K hs n hG
      (starts_com _ _ _) h3 h4 h5 (h6.inner (l := [o, c]) ct)
    refine ⟨U, _, _, _, _, ?_, by have := p.wrap (.block o c e body) rfl rfl ct h6; rw [← view_mk] at this; exact this, Is.block o c q1 (keys_nodup E e) q2⟩
    simp only [List.cons_append, List.append_assoc, List.nil_append, claimN, ite_true, r, Option.bind_some, endsWith]
  | .comp h body => fun F R K hs n h1 _ h3 h4 h5 h6 => claimComp E full Hs h body (claimH_spec h body) (claimL_spec body) F R K hs n h1 h3 h4 h5 h6
/-- **Hydration succeeds over what the server rendered**, for every template and all values, with some or all of the head content. -/
theorem claimL_spec : ∀ (xs : List Node), Claims E full Hs (claimL E xs) fun E => outL E xs
  | [] => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    rw [erL_nil h1]; exact ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E⟩
  | x :: xs => by
    intro F R K hs n h1 h2 h3 h4 h5 h6
    simp only [outL, Out.add, pruneL_append] at h1 h3 h5
    obtain ⟨G, H, rfl, g1, g2⟩ := erL_split h1
    obtain ⟨U, is, ops, hd, m, r1, p1, q1⟩ := claimN_spec x G (H ++ R) K _ n g1 (starts_out g2 h2) (h3.eq (List.append_assoc _ _ _)) h4
      (fun p hp => h5 p (List.mem_append_left _ hp)) h6.left
    obtain ⟨V, js, ops', hd', l, r2, p2, q2⟩ := claimL_spec xs H R _ hs m g2 h2 p1.rdy (KOK_mark h4) (fun p hp => h5 p (List.mem_append_right _ hp)) (h6.right p1.upd.le)
    refine ⟨U ++ V, _, _, _, _, ?_, by have := Post.seq h6 p1 p2; rw [← view_append] at this; exact this, q1.app q2⟩
    rw [← p1.hd] at r2
    simp only [List.append_assoc, claimL, r1, r2, Option.bind_some, Option.map_some]
theorem newN_spec : ∀ (x : Node), News E full Hs (newN E x) fun E => outN E x
  | .text p => by
    intro K hs n h3 h4 h5 h6
    refine ⟨[], _, _, _, _, rfl, leaf_new (.text n (n + 1) p (textOf E p)) (fun _ => rfl) (by simp [Kind.ids]) (by omega) (by simp [Kind.ids]) h3 h6,
      (Is.nil E).on _ (by simp) rfl fun _ => rfl, ?_⟩
    simp [shapeL, shape, Kind.wrap, idsF, idsT]
  | .el tag ats cs => by
    intro K hs n h3 h4 h5 h6
    obtain ⟨U, is, ops, hd, m, r, p, q, s⟩ := newL_spec cs K hs (n + 1) h3 h4 h5 ⟨h6.1, fun x hx => Nat.lt_succ_of_lt (h6.2 x hx)⟩
    refine ⟨U, _, _, _, _, by simp only [newN, r, Option.map_some],
      p.around (.el n tag ats (attrsOf E ats)) (fun _ => rfl) (by simp [Kind.ids]) (by omega) (by simp [Kind.ids]) h6, q.on _ (by simp) rfl fun _ => rfl, ?_⟩
    intro x hx
    simp only [shapeL, shape, Kind.wrap, idsF, idsT, List.append_nil, List.mem_cons] at hx
    rcases hx with hx | hx
    · omega
    · have := s x hx; omega
  | .html e => by
    intro K hs n h3 h4 h5 h6
    obtain ⟨a1, a2, a3, a4⟩ := numF_spec (markF (E.html e)) (n + 2)
    refine ⟨[], _, _, _, _, rfl, leaf_new (.html n (n + 1) e (numF (n + 2) (markF (E.html e))).1) (fun _ => rfl) ?_ (by omega) ?_ h3 h6,
      (Is.nil E).on _ (by simp) (by simp only [Kind.show, a4]; rfl) fun _ => rfl, ?_⟩
    · simp only [Kind.ids, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by omega, fun m => by have := a3 _ m; omega⟩, fun m => by have := a3 _ m; omega, a2⟩
    · intro x hx
      simp only [Kind.ids, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := a3 x hx; omega
    · intro x hx
      simp only [shapeL, shape, Kind.wrap, idsF, idsT, idsF_append, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx
      · omega
      · have := a3 x hx; omega
      · omega
  | .title _ => fun K hs n h3 _ _ _ => ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E, fun _ h => by cases h⟩
  | .head _ => fun K hs n h3 _ _ _ => ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E, fun _ h => by cases h⟩
  | .glob g its => fun K hs n h3 _ _ h6 =>
    ⟨[], _, _, _, _, rfl, leaf_new (.glob g its _) (fun _ => rfl) List.nodup_nil (Nat.le_refl _) (fun _ h => by cases h) h3 h6,
      (Is.nil E).on _ (by simp) rfl fun _ => rfl, fun _ h => by cases h⟩
  | .block e body => by
    intro K hs n h3 h4 h5 h6
    have e0 : outN E (.block e body) = (outKeys (fun k => outF E (body k)) (keys E e)).between bO bC := rfl
    simp only [e0, Out.between] at h3 h5
    obtain ⟨U, is, ops, hd, m, r, p, q1, q2, s⟩ := newKeys_spec (fun k => newF (newL_spec (body k))) (keys E e) K hs (n + 2) h3 h4 h5
      ⟨h6.1, fun x hx => by have := h6.2 x hx; omega⟩
    refine ⟨U, _, _, _, _, by simp only [newN, r, Option.map_some],
      p.around (.block n (n + 1) e body) (fun _ => rfl) (by simp [Kind.ids]) (by omega) (by simp [Kind.ids]) h6, Is.block _ _ q1 (keys_nodup E e) q2, ?_⟩
    intro x hx
    simp only [shapeL, shape, Kind.wrap, idsF, idsT, idsF_append, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · omega
    · have := s x hx; omega
    · omega
  | .comp h body => by
    intro K hs n h3 h4 h5 h6
    simp only [outN, Out.between, Out.add] at h3 h5
    have d0 : Dis ([] ++ []) K (n + 2) := ⟨h6.1, fun x hx => by have := h6.2 x hx; omega⟩
    obtain ⟨U, is, ops, hd, m, r1, p1, q1, s1⟩ := claimH_spec h body K _ (n + 2) (h3.eq (List.append_assoc _ _ _)) h4 (fun p hp => h5 p (List.mem_append_left _ hp)) d0
    have l1 := p1.upd.le
    obtain ⟨V, js, ops', hd', l, r2, p2, q2, s2⟩ := newL_spec body _ hs m p1.rdy (KOK_mark h4) (fun p hp => h5 p (List.mem_append_right _ hp)) (d0.right l1)
    have eh : (view is).hide = view is := by simp [View.hide, view, s1]
    rw [← eh] at p1
    have p := Post.seq d0 p1 p2
    rw [← hide_app] at p
    refine ⟨U ++ V, _, _, _, _, ?_, p.around (.comp n (n + 1)) (fun _ => rfl) (by simp [Kind.ids]) (by omega) (by simp [Kind.ids]) h6,
      (q1.app q2).on _ (by simp) rfl fun _ => rfl, ?_⟩
    · rw [← p1.hd] at r2
      simp only [newN, r1, r2, Option.bind_some, Option.map_some]
    · intro x hx
      simp only [shapeL, shape, shapeL_append, s1, Kind.wrap, idsF, idsT, idsF_append, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx
      · omega
      · have := s2 x hx; omega
      · omega
theorem newL_spec : ∀ (xs : List Node), News E full Hs (newL E xs) fun E => outL E xs
  | [] => fun K hs n h3 _ _ _ => ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E, fun _ h => by cases h⟩
  | x :: xs => by
    intro K hs n h3 h4 h5 h6
    simp only [outL, Out.add] at h3 h5
    have d0 : Dis ([] ++ []) K n := h6
    obtain ⟨U, is, ops, hd, m, r1, p1, q1, s1⟩ := newN_spec x K _ n (h3.eq (List.append_assoc _ _ _)) h4 (fun p hp => h5 p (List.mem_append_left _ hp)) h6
    have l1 := p1.upd.le
    obtain ⟨V, js, ops', hd', l, r2, p2, q2, s2⟩ := newL_spec xs _ hs m p1.rdy (KOK_mark h4) (fun p hp => h5 p (List.mem_append_right _ hp)) (d0.right l1)
    refine ⟨U ++ V, _, _, _, _, ?_, by have := Post.seq d0 p1 p2; rw [← hide_app] at this; exact this, q1.app q2, ?_⟩
    · rw [← p1.hd] at r2
      simp only [newL, r1, r2, Option.bind_some, Option.map_some]
    · intro x hx
      rw [shapeL_append, idsF_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact s1 x hx
      · have := s2 x hx; omega
/-- The `svelte:head` elements of a component find their content, whatever is before it, or create it. -/
theorem claimH_spec (h : Str) : ∀ (xs : List Node), Heads E full Hs (claimH E h xs) fun E => outH E h xs
  | [] => fun K hs n h3 _ _ _ => ⟨[], [], [], _, _, rfl, Post.nil h3, Is.nil E, rfl⟩
  | .head content :: xs => by
    intro K hs n h3 h4 h5 h6
    have e0 : (outH E h (.head content :: xs)).heads = (h, (outF E content).here) :: ((outF E content).heads ++ (outH E h xs).heads) := rfl
    rw [e0] at h3 h5
    have hh : h ∈ Hs := h5 _ (.head _)
    have d0 : Dis ([] ++ []) K n := h6
    have nB : (idsB (opens K)).Nodup := (List.nodup_append.1 h6.1).2.1
    have shp : ∀ (c : Nat) (is js : List Inst), shapeL js = [] → shapeL (.mk (.seg h c) is :: js) = [] := fun c is js e => by simp [shapeL, shape, Kind.wrap, e]
    cases ek : ofH h (opens K) with
    | cons b L =>
      obtain ⟨e1, rd⟩ := h3.found nB ek
      obtain ⟨X, Y, rfl, e2, e3⟩ := split_first ek
      have hb : b ∈ opens (X ++ .blk b :: Y) := by rw [opens_append]; simp [opens]
      have cm := curK_mark nB
      have hX : ∀ x ∈ curK X, ∀ i, x ≠ .com i (sO h) := nomark_of hh (fun k hk => h4 k (List.mem_append_left _ hk)) e2
      have fd : findM (sO h) (curK (X ++ .blk b :: Y)) = some (curK X, b.m, b.B ++ .com b.c sC :: curK Y) := by
        have : curK (X ++ .blk b :: Y) = curK X ++ (.com b.m (sO h) :: (b.B ++ .com b.c sC :: curK Y)) := by
          rw [curK_append]; simp [curK, Chunk.nodes, Blk.nodes, e3]
        rw [this, findM_skip hX]; simp [findM]
      have dB : Dis b.B (mark [b.c] (X ++ .blk b :: Y)) n := by
        refine ⟨?_, ?_⟩
        · have nn := idsB_one nB hb
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · simp only [Blk.nodes, idsF, List.cons_append, idsF_append] at nn
            exact (List.nodup_append.1 (List.nodup_append.1 nn).2.1).1
          · rw [opens_mark]; exact idsB_filter nB _
          · intro x hx y hy e
            subst e
            obtain ⟨a, ha, hxa⟩ := mem_idsB.1 hy
            obtain ⟨a1, a2⟩ := opens_mark_sub ha
            have := idsB_uniq nB a1 hb hxa (by simp [Blk.nodes, idsF, idsF_append, hx])
            exact a2 (by simp [this])
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h6.2 x (List.mem_append_right _ (mem_idsB.2 ⟨b, hb, by simp [Blk.nodes, idsF, idsF_append, hx]⟩))
          · obtain ⟨a, ha, hxa⟩ := mem_idsB.1 hx
            exact h6.2 x (List.mem_append_right _ (mem_idsB.2 ⟨a, (opens_mark_sub ha).1, hxa⟩))
      have eF : (outF E content).here = (outL E content).here := by simp [outF, Out.add]
      have eH : (outF E content).heads = (outL E content).heads := by simp [outF, Out.add]
      rw [eF] at e1
      rw [eH] at rd h5
      obtain ⟨U, is, ops, hd, m, r1, p1, q1⟩ := claimL_spec content b.B (.com b.c sC :: curK Y) _ _ n e1 (starts_com _ _ _) (rd.eq (List.append_assoc _ _ _))
        (KOK_mark h4) (fun p hp => h5 p (.tail _ (List.mem_append_left _ hp))) dB
      have p1' : Post full b.B (mark [b.c] (X ++ .blk b :: Y)) U ((outH E h xs).heads ++ hs) n ops hd m (view (is ++ mkTitles E content)) := by rw [view_add_titles]; exact p1
      have p2 := Post.seg h hb h6 p1'
      obtain ⟨V, js, ops', hd', l, r2, p3, q2, s2⟩ := claimH_spec h xs _ hs m p2.rdy (KOK_mark h4) (fun p hp => h5 p (.tail _ (List.mem_append_right _ hp)))
        (d0.right p2.upd.le)
      refine ⟨b :: U ++ V, _, _, _, _, ?_, by have := Post.seq d0 p2 p3; rw [← view_append] at this; exact this,
        Is.app (f := fun E => (outF E content).asHead h) (q1.frag.on _ (by simp) rfl fun _ => rfl) q2, shp _ _ _ s2⟩
      rw [← p2.hd] at r2
      rw [cm] at r1
      simp only [claimH, fd, r1, Option.bind_some, endsWith, ite_true, r2, Option.map_some]
    | nil =>
      obtain ⟨hf, rd⟩ := h3.missing ek
      have fd : findM (sO h) (curK K) = none := by
        have := findM_skip (G := []) (nomark_of hh h4 ek)
        simpa [findM] using this
      have eH : (outF E content).heads = (outL E content).heads := by simp [outF, Out.add]
      rw [eH] at rd h5
      obtain ⟨U, is, ops, hd, m, r1, p1, q1, s1⟩ := newL_spec content K _ (n + 1) (rd.eq (List.append_assoc _ _ _)) h4
        (fun p hp => h5 p (.tail _ (List.mem_append_left _ hp))) ⟨h6.1, fun x hx => Nat.lt_succ_of_lt (h6.2 x hx)⟩
      have e : shapeL (is ++ mkTitles E content) = shapeL is := congrArg View.shp (view_add_titles E is content)
      have p1' : Post full [] K U ((outH E h xs).heads ++ hs) (n + 1) ops hd m (view (is ++ mkTitles E content)).hide := by rw [view_add_titles]; exact p1
      have p2 := Post.create hf h h6 p1' (by rw [e]; exact s1)
      obtain ⟨V, js, ops', hd', l, r2, p3, q2, s2⟩ := claimH_spec h xs _ hs m p2.rdy (KOK_mark h4) (fun p hp => h5 p (.tail _ (List.mem_append_right _ hp)))
        (d0.right p2.upd.le)
      refine ⟨U ++ V, _, _, _, _, ?_, by have := Post.seq d0 p2 p3; rw [← view_append] at this; exact this,
        Is.app (f := fun E => (outF E content).asHead h) (q1.frag.on _ (by simp) rfl fun _ => rfl) q2, shp _ _ _ s2⟩
      rw [← p2.hd] at r2
      simp only [claimH, fd, r1, Option.bind_some, r2, Option.map_some, e]
      rfl
  | .text _ :: xs | .el .. :: xs | .html _ :: xs | .title _ :: xs | .block .. :: xs | .comp .. :: xs | .glob .. :: xs => claimH_spec h xs
end

end

end SvelteSSR.Pkg16SpecialElements07
