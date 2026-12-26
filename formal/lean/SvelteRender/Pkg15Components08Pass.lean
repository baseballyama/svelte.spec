/-
  Annex D.6 (SvelteRender), package 15-components-08: the tree, the document and the state fit together (`TI`),
  and every operation on the tree keeps this: DestroyEffect, the creation and the insertion of branches, the
  passes over the blocks, and runs of user effects.
-/
import SvelteRender.Pkg15Components08Own

namespace SvelteRender.Pkg15Components08

/-! ## The nodes of the tree -/

mutual
theorem nodesE_fst (v : Bool) : ∀ e : Eff, (nodesE v e).map (·.1) = (nodesE true e).map (·.1)
  | .user _ => rfl
  | .block _ _ subs => by simp only [nodesE]; exact nodesSL_fst v subs

theorem nodesEL_fst (v : Bool) : ∀ es : List Eff, (nodesEL v es).map (·.1) = (nodesEL true es).map (·.1)
  | [] => rfl
  | e :: es => by simp only [nodesEL, List.map_append, nodesE_fst v e, nodesEL_fst v es]

theorem nodesS_fst (v : Bool) : ∀ x : Sub, (nodesS v x).map (·.1) = (nodesS true x).map (·.1)
  | .mk _ sh _ _ ns kids => by
    simp only [nodesS, List.map_append, List.map_map, Function.comp_def, nodesEL_fst (v && sh) kids, nodesEL_fst (true && sh) kids]

theorem nodesSL_fst (v : Bool) : ∀ xs : List Sub, (nodesSL v xs).map (·.1) = (nodesSL true xs).map (·.1)
  | [] => rfl
  | x :: xs => by simp only [nodesSL, List.map_append, nodesS_fst v x, nodesSL_fst v xs]
end

mutual
theorem nodesE_false : ∀ (e : Eff), ∀ x ∈ nodesE false e, x.2 = false
  | .user _, x, hx => by simp [nodesE] at hx
  | .block _ _ subs, x, hx => nodesSL_false subs x hx

theorem nodesEL_false : ∀ (es : List Eff), ∀ x ∈ nodesEL false es, x.2 = false
  | [], x, hx => by simp [nodesEL] at hx
  | e :: es, x, hx => by
    simp only [nodesEL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact nodesE_false e x hx
    · exact nodesEL_false es x hx

theorem nodesS_false : ∀ (y : Sub), ∀ x ∈ nodesS false y, x.2 = false
  | .mk _ sh _ _ ns kids, x, hx => by
    simp only [nodesS, Bool.false_and, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨n, _, rfl⟩ | hx
    · rfl
    · exact nodesEL_false kids x hx

theorem nodesSL_false : ∀ (ys : List Sub), ∀ x ∈ nodesSL false ys, x.2 = false
  | [], x, hx => by simp [nodesSL] at hx
  | y :: ys, x, hx => by
    simp only [nodesSL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact nodesS_false y x hx
    · exact nodesSL_false ys x hx
end

/-- The numbers of the nodes. See sec-destroyeffect. -/
def ids (I : List (Nat × Bool)) : List Nat := I.map (·.1)

theorem mem_ids {I : List (Nat × Bool)} {n : Nat} : n ∈ ids I ↔ ∃ b, (n, b) ∈ I := by
  simp [ids]

@[simp] theorem ids_append (I J : List (Nat × Bool)) : ids (I ++ J) = ids I ++ ids J := by simp [ids]

/-! ## The user effects of a branch -/

mutual
theorem usersE_ok {M : List Made} : ∀ (e : Eff), wfE M e → ∀ u ∈ usersE e,
    e = .user u ∨ (u.key.n ∈ ids (nodesE true e) ∧ IsUser M u)
  | .user u', _, u, hu => by simp only [usersE, List.mem_singleton] at hu; subst hu; exact .inl rfl
  | .block _ _ subs, h, u, hu => .inr (usersSL_ok subs h.2 u hu)

theorem usersEL_ok {M : List Made} : ∀ (es : List Eff), wfEL M es → ∀ u ∈ usersEL es,
    Eff.user u ∈ es ∨ (u.key.n ∈ ids (nodesEL true es) ∧ IsUser M u)
  | [], _, u, hu => by simp [usersEL] at hu
  | e :: es, h, u, hu => by
    simp only [usersEL, List.mem_append] at hu
    simp only [nodesEL, ids_append, List.mem_append, List.mem_cons]
    rcases hu with hu | hu
    · rcases usersE_ok e h.1 u hu with h1 | ⟨h1, h2⟩
      · exact .inl (.inl h1.symm)
      · exact .inr ⟨.inl h1, h2⟩
    · rcases usersEL_ok es h.2 u hu with h1 | ⟨h1, h2⟩
      · exact .inl (.inr h1)
      · exact .inr ⟨.inr h1, h2⟩

/-- Every user effect in a branch is one that a statement or directive of a node of the branch registers. -/
theorem usersS_ok {M : List Made} : ∀ (x : Sub), wfS M x → ∀ u ∈ usersS x,
    u.key.n ∈ ids (nodesS true x) ∧ IsUser M u
  | .mk _ sh _ _ ns kids, ⟨_, h2, h3⟩, u, hu => by
    have he : ids (nodesS true (.mk 0 sh false false ns kids)) = ns ++ ids (nodesEL true kids) := by
      simp only [nodesS, ids, List.map_append, List.map_map, Function.comp_def, List.map_id', nodesEL_fst (true && sh) kids]
    show u.key.n ∈ ids (nodesS true (.mk 0 sh false false ns kids)) ∧ _
    rw [he, List.mem_append]
    rcases usersEL_ok kids h3 u hu with h | ⟨h4, h5⟩
    · obtain ⟨a, b⟩ := (h2 u).mp h; exact ⟨.inl a, b⟩
    · exact ⟨.inr h4, h5⟩

theorem usersSL_ok {M : List Made} : ∀ (xs : List Sub), wfSL M xs → ∀ u ∈ usersSL xs,
    u.key.n ∈ ids (nodesSL true xs) ∧ IsUser M u
  | [], _, u, hu => by simp [usersSL] at hu
  | x :: xs, h, u, hu => by
    simp only [usersSL, List.mem_append] at hu
    simp only [nodesSL, ids_append, List.mem_append]
    rcases hu with hu | hu
    · obtain ⟨a, b⟩ := usersS_ok x h.1 u hu; exact ⟨.inl a, b⟩
    · obtain ⟨a, b⟩ := usersSL_ok xs h.2 u hu; exact ⟨.inr a, b⟩
end

theorem user_mem_users : ∀ (es : List Eff) (u : User), Eff.user u ∈ es → u ∈ usersEL es
  | [], u, h => by simp at h
  | e :: es, u, h => by
    simp only [usersEL, List.mem_append]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact .inl (by simp [usersE])
    · exact .inr (user_mem_users es u h)

theorem want_user {M : List Made} {n r : Nat} {d : Decl} (h : want M ⟨n, r⟩ = some d) :
    ∃ e, IsUser M ⟨⟨n, r⟩, d, e⟩ := by
  have hw := h
  unfold want at h
  cases hm : M[n]? with
  | none => simp [hm] at h
  | some m => exact ⟨m.env, hw, m, hm, rfl⟩

mutual
theorem usersE_all {M : List Made} : ∀ (e : Eff), wfE M e → ∀ n ∈ ids (nodesE true e), ∀ r d,
    want M ⟨n, r⟩ = some d → ∃ u ∈ usersE e, u.key = ⟨n, r⟩
  | .user _, _, n, hn, _, _, _ => by simp [nodesE, ids] at hn
  | .block _ _ subs, h, n, hn, r, d, hw => usersSL_all subs h.2 n hn r d hw

theorem usersEL_all {M : List Made} : ∀ (es : List Eff), wfEL M es → ∀ n ∈ ids (nodesEL true es), ∀ r d,
    want M ⟨n, r⟩ = some d → ∃ u ∈ usersEL es, u.key = ⟨n, r⟩
  | [], _, n, hn, _, _, _ => by simp [nodesEL, ids] at hn
  | e :: es, h, n, hn, r, d, hw => by
    simp only [nodesEL, ids_append, List.mem_append] at hn
    simp only [usersEL, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨u, a, b⟩ := usersE_all e h.1 n hn r d hw; exact ⟨u, .inl a, b⟩
    · obtain ⟨u, a, b⟩ := usersEL_all es h.2 n hn r d hw; exact ⟨u, .inr a, b⟩

/-- Every statement or directive of a node of the branch that registers a callback has its user effect in the
    branch. -/
theorem usersS_all {M : List Made} : ∀ (x : Sub), wfS M x → ∀ n ∈ ids (nodesS true x), ∀ r d,
    want M ⟨n, r⟩ = some d → ∃ u ∈ usersS x, u.key = ⟨n, r⟩
  | .mk _ sh _ _ ns kids, ⟨_, h2, h3⟩, n, hn, r, d, hw => by
    have he : ids (nodesS true (.mk 0 sh false false ns kids)) = ns ++ ids (nodesEL true kids) := by
      simp only [nodesS, ids, List.map_append, List.map_map, Function.comp_def, List.map_id', nodesEL_fst (true && sh) kids]
    replace hn : n ∈ ids (nodesS true (.mk 0 sh false false ns kids)) := hn
    rw [he, List.mem_append] at hn
    rcases hn with hn | hn
    · obtain ⟨e, hu⟩ := want_user hw
      exact ⟨_, user_mem_users kids _ ((h2 _).mpr ⟨hn, hu⟩), rfl⟩
    · exact usersEL_all kids h3 n hn r d hw

theorem usersSL_all {M : List Made} : ∀ (xs : List Sub), wfSL M xs → ∀ n ∈ ids (nodesSL true xs), ∀ r d,
    want M ⟨n, r⟩ = some d → ∃ u ∈ usersSL xs, u.key = ⟨n, r⟩
  | [], _, n, hn, _, _, _ => by simp [nodesSL, ids] at hn
  | x :: xs, h, n, hn, r, d, hw => by
    simp only [nodesSL, ids_append, List.mem_append] at hn
    simp only [usersSL, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨u, a, b⟩ := usersS_all x h.1 n hn r d hw; exact ⟨u, .inl a, b⟩
    · obtain ⟨u, a, b⟩ := usersSL_all xs h.2 n hn r d hw; exact ⟨u, .inr a, b⟩
end

/-! ## The invariant of the tree -/

/-- `I` are the nodes of the tree, each once, with whether they are in the document, and `s` is the state:
    * `doc`: the document has the nodes whose branches have been inserted and not been removed;
    * `alive`: no teardown of a callback whose reads are not tracked has run while its node is in the tree;
    * `gone`: a node that is not in the tree has no teardown left to call;
    * `shown`: the effects of an offscreen branch have not run. See sec-reactivity-effect-records. -/
structure TI (I : List (Nat × Bool)) (s : St) : Prop where
  inv : SInv s
  nd : (ids I).Nodup
  lt : ∀ n ∈ ids I, n < s.made.length
  doc : ∀ n, n ∈ s.doc ↔ (n, true) ∈ I
  alive : ∀ n ∈ ids I, ∀ r d, want s.made ⟨n, r⟩ = some d → d.kind.tracked = false → cleans s.log ⟨n, r⟩ = 0
  gone : ∀ n, n ∉ ids I → ∀ r, (s.dyn ⟨n, r⟩).td = false
  ready : ∀ n, n < s.made.length → Ev.ready n ∈ s.log
  shown : ∀ n r, (s.dyn ⟨n, r⟩).ran = true → (n, false) ∉ I

/-- What a pass changes: nodes may be created, none of them for an existing instance outside of its blocks, no
    callback runs, and only teardowns of the nodes `N` are
    called. See sec-updatebranchslot. -/
structure Passed (N : List Nat) (s s' : St) : Prop where
  made : ∃ ms, s'.made = s.made ++ ms
  log : ∃ es, s'.log = s.log ++ es ∧ (∀ x ∈ es, x.isRun = false) ∧ ∀ k c, Ev.clean k c ∈ es → k.n ∈ N
  far : ∀ n, n < s.made.length → ∀ i, s.made.length ≤ i → direct s'.made n i = false

theorem direct_ge {M : List Made} {n i : Nat} (h : M.length ≤ i) : direct M n i = false := by
  cases hd : direct M n i with
  | false => rfl
  | true => have := owns_lt (direct_owns hd); omega

theorem far_same {s s' : St} (h : s'.made = s.made) : ∀ n, n < s.made.length → ∀ i, s.made.length ≤ i → direct s'.made n i = false := by
  intro n _ i hi; rw [h]; exact direct_ge hi

theorem Passed.refl (N : List Nat) (s : St) : Passed N s s := ⟨⟨[], by simp⟩, ⟨[], by simp, by simp, by simp⟩, far_same rfl⟩

theorem Passed.trans {N N' : List Nat} {a b c : St} (h : Passed N a b) (g : Passed N' b c) : Passed (N ++ N') a c := by
  obtain ⟨ms, h1⟩ := h.made
  obtain ⟨es, h2, h3, h4⟩ := h.log
  obtain ⟨ms', g1⟩ := g.made
  obtain ⟨es', g2, g3, g4⟩ := g.log
  refine ⟨⟨ms ++ ms', by rw [g1, h1, List.append_assoc]⟩, ⟨es ++ es', by rw [g2, h2, List.append_assoc], fun x hx => ?_, fun k c hk => ?_⟩, fun n hn i hi => ?_⟩
  rotate_left 2
  · by_cases hl : i < b.made.length
    · have hnb : n < b.made.length := by omega
      rw [g1, direct_append hl hnb]; exact h.far n hn i hi
    · exact g.far n (by rw [h1]; simp; omega) i (by omega)
  · rcases List.mem_append.mp hx with hx | hx
    · exact h3 x hx
    · exact g3 x hx
  · rcases List.mem_append.mp hk with hk | hk
    · exact List.mem_append_left _ (h4 k c hk)
    · exact List.mem_append_right _ (g4 k c hk)

theorem Passed.le {N : List Nat} {s s' : St} (h : Passed N s s') : s.made.length ≤ s'.made.length := by
  obtain ⟨ms, h1⟩ := h.made; rw [h1]; simp

/-- Every node of `I'` is new (its number is at least `a`), or a node of `I`, whose nodes may only change from
    offscreen to inserted. See sec-destroyeffect. -/
def New (a : Nat) (I I' : List (Nat × Bool)) : Prop :=
  ∀ x ∈ I', a ≤ x.1 ∨ x ∈ I ∨ (x.2 = true ∧ (x.1, false) ∈ I)

theorem New.refl (a : Nat) (I : List (Nat × Bool)) : New a I I := fun _ h => .inr (.inl h)

theorem New.trans {a b : Nat} {I J K : List (Nat × Bool)} (h : New a I J) (g : New b J K) (hab : a ≤ b) : New a I K := by
  intro x hx
  rcases g x hx with g | g | ⟨g1, g2⟩
  · exact .inl (Nat.le_trans hab g)
  · exact h x g
  · rcases h _ g2 with h | h | ⟨h, _⟩
    · exact .inl h
    · exact .inr (.inr ⟨g1, h⟩)
    · cases h

theorem New.append {a b : Nat} {I J I' J' : List (Nat × Bool)} (h : New a I I') (g : New b J J') (hab : a ≤ b) :
    New a (I ++ J) (I' ++ J') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases h x hx with h | h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl (List.mem_append_left _ h))
    · exact .inr (.inr ⟨h1, List.mem_append_left _ h2⟩)
  · rcases g x hx with h | h | ⟨h1, h2⟩
    · exact .inl (Nat.le_trans hab h)
    · exact .inr (.inl (List.mem_append_right _ h))
    · exact .inr (.inr ⟨h1, List.mem_append_right _ h2⟩)

/-- A pass `m` over a part of the tree, whose nodes `I` become `I'`; `A` and `B` are the nodes before and after
    it. See sec-updatebranchslot. -/
structure PassOk (m : Mode) (A B I I' : List (Nat × Bool)) (s s' : St) : Prop where
  ti : TI (A ++ I' ++ B) s'
  step : Passed (ids I) s s'
  new : New s.made.length I I'
  doc : m = .eager → s'.doc = s.doc

theorem PassOk.same {m : Mode} {A B I : List (Nat × Bool)} {s : St} (h : TI (A ++ I ++ B) s) : PassOk m A B I I s s :=
  ⟨h, Passed.refl _ s, New.refl _ I, fun _ => rfl⟩

theorem PassOk.seq {m : Mode} {A B I I' J J' : List (Nat × Bool)} {s s1 s2 : St}
    (h : PassOk m A (J ++ B) I I' s s1) (g : PassOk m (A ++ I') B J J' s1 s2) :
    PassOk m A B (I ++ J) (I' ++ J') s s2 :=
  ⟨by have := g.ti; simpa [List.append_assoc] using this, by rw [ids_append]; exact h.step.trans g.step,
    h.new.append g.new h.step.le, fun hm => (g.doc hm).trans (h.doc hm)⟩

/-- Two steps on the same part. -/
theorem PassOk.andThen {m : Mode} {A B I J K : List (Nat × Bool)} {s s1 s2 : St}
    (h : PassOk m A B I J s s1) (g : PassOk m A B J K s1 s2) (hs : ∀ n ∈ ids J, n ∈ ids I) : PassOk m A B I K s s2 := by
  refine ⟨g.ti, ?_, h.new.trans g.new h.step.le, fun hm => (g.doc hm).trans (h.doc hm)⟩
  obtain ⟨h1, ⟨es, h2, h3, h4⟩, far⟩ := h.step.trans g.step
  refine ⟨h1, ⟨es, h2, h3, fun k c hk => ?_⟩, far⟩
  rcases List.mem_append.mp (h4 k c hk) with h | h
  · exact h
  · exact hs _ h

/-! ## The elements of the instances -/

theorem Passed.apart {N : List Nat} {s s' : St} (h : Passed N s s') {n : Nat} (hn : n < s.made.length) :
    Apart s.made s'.made n := ⟨hn, h.far n hn⟩

theorem Passed.fitS {N : List Nat} {s s' : St} (h : Passed N s s') (v : Bool) {anc : List Nat} {x : Sub}
    (hf : fitS s.made anc x) (hl : ∀ n ∈ ids (nodesS v x), n < s.made.length) : fitS s'.made anc x := by
  obtain ⟨ms, hm⟩ := h.made
  have := fun n hn => h.apart (hl n hn)
  rw [hm] at this ⊢; exact fitS_append v x hf this
theorem Passed.fitSL {N : List Nat} {s s' : St} (h : Passed N s s') (v : Bool) {anc : List Nat} {xs : List Sub}
    (hf : fitSL s.made anc xs) (hl : ∀ n ∈ ids (nodesSL v xs), n < s.made.length) : fitSL s'.made anc xs := by
  obtain ⟨ms, hm⟩ := h.made
  have := fun n hn => h.apart (hl n hn)
  rw [hm] at this ⊢; exact fitSL_append v xs hf this
theorem Passed.fitEL {N : List Nat} {s s' : St} (h : Passed N s s') (v : Bool) {anc : List Nat} {es : List Eff}
    (hf : fitEL s.made anc es) (hl : ∀ n ∈ ids (nodesEL v es), n < s.made.length) : fitEL s'.made anc es := by
  obtain ⟨ms, hm⟩ := h.made
  have := fun n hn => h.apart (hl n hn)
  rw [hm] at this ⊢; exact fitEL_append v es hf this
theorem Passed.fitE {N : List Nat} {s s' : St} (h : Passed N s s') (v : Bool) {anc : List Nat} {e : Eff}
    (hf : fitE s.made anc e) (hl : ∀ n ∈ ids (nodesE v e), n < s.made.length) : fitE s'.made anc e :=
  (h.fitEL v (es := [e]) ⟨hf, trivial⟩ (by simpa [nodesEL] using hl)).1

/-- No element of the nodes `C` belongs to an instance of the nodes `P`. See sec-destroyeffect. -/
def Sep (M : List Made) (C P : List (Nat × Bool)) : Prop := ∀ i ∈ ids C, ∀ n, owns M n i = true → n ∉ ids P

theorem Sep.left {M : List Made} {C P Q : List (Nat × Bool)} (h : Sep M C (P ++ Q)) : Sep M C P :=
  fun i hi n hn hc => h i hi n hn (by rw [ids_append]; exact List.mem_append_left _ hc)
theorem Sep.right {M : List Made} {C P Q : List (Nat × Bool)} (h : Sep M C (P ++ Q)) : Sep M C Q :=
  fun i hi n hn hc => h i hi n hn (by rw [ids_append]; exact List.mem_append_right _ hc)

theorem Passed.sep {N : List Nat} {s s' : St} (h : Passed N s s') {C P : List (Nat × Bool)} (hs : Sep s.made C P)
    (hl : ∀ n ∈ ids C, n < s.made.length) : Sep s'.made C P := by
  obtain ⟨ms, hm⟩ := h.made
  intro i hi n hn
  rw [hm, owns_append (hl i hi)] at hn; exact hs i hi n hn

/-- `Q` is another part of the tree, whose elements belong to instances of `Q` or of the branches `anc` around it. -/
theorem sep_of {M : List Made} {anc : List Nat} {X P Y A B Q C : List (Nat × Bool)} (hd : (ids (X ++ P ++ Y)).Nodup)
    (hA : ∀ n ∈ ids A, n ∈ ids X ∨ n ∈ ids Y) (hQ : ∀ n ∈ ids Q, n ∈ ids X ∨ n ∈ ids Y)
    (hq : ∀ i ∈ ids Q, ∀ n, owns M n i = true → n ∈ ids Q ∨ n ∈ anc) (ha : ∀ a ∈ anc, a ∈ ids A)
    (hs : Sep M (A ++ B) P) (hc : ∀ i ∈ ids C, i ∈ ids A ∨ i ∈ ids B ∨ i ∈ ids Q) : Sep M C P := by
  have out : ∀ n, (n ∈ ids X ∨ n ∈ ids Y) → n ∉ ids P := by
    intro n hn hp
    rw [ids_append, ids_append, List.nodup_append, List.nodup_append] at hd
    obtain ⟨⟨_, _, h1⟩, _, h2⟩ := hd
    rcases hn with hn | hn
    · exact h1 n hn n hp rfl
    · exact h2 n (List.mem_append_right _ hp) n hn rfl
  intro i hi n hn
  rcases hc i hi with h | h | h
  · exact hs i (by rw [ids_append]; exact List.mem_append_left _ h) n hn
  · exact hs i (by rw [ids_append]; exact List.mem_append_right _ h) n hn
  · rcases hq i h n hn with h | h
    · exact out n (hQ n h)
    · exact out n (hA n (ha n h))

/-- `Q` comes directly after `P`. -/
theorem sep_next {M : List Made} {anc : List Nat} {A P Q B : List (Nat × Bool)} (hd : (ids (A ++ P ++ (Q ++ B))).Nodup)
    (hq : ∀ i ∈ ids Q, ∀ n, owns M n i = true → n ∈ ids Q ∨ n ∈ anc) (ha : ∀ a ∈ anc, a ∈ ids A)
    (hs : Sep M (A ++ B) P) : Sep M (A ++ (Q ++ B)) P := by
  refine sep_of hd (fun _ h => .inl h) (fun n h => .inr (by rw [ids_append]; exact List.mem_append_left _ h)) hq ha hs fun i h => ?_
  simp only [ids_append, List.mem_append] at h
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- `Q` comes directly before `P`. -/
theorem sep_prev {M : List Made} {anc : List Nat} {A P Q B : List (Nat × Bool)} (hd : (ids (A ++ Q ++ P ++ B)).Nodup)
    (hq : ∀ i ∈ ids Q, ∀ n, owns M n i = true → n ∈ ids Q ∨ n ∈ anc) (ha : ∀ a ∈ anc, a ∈ ids A)
    (hs : Sep M (A ++ B) P) : Sep M (A ++ Q ++ B) P := by
  refine sep_of (X := A ++ Q) hd (fun n h => .inl (by rw [ids_append]; exact List.mem_append_left _ h))
    (fun n h => .inl (by rw [ids_append]; exact List.mem_append_right _ h)) hq ha hs fun i h => ?_
  simp only [ids_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem lt_around {A P B : List (Nat × Bool)} {s : St} (h : TI (A ++ P ++ B) s) : ∀ n ∈ ids (A ++ B), n < s.made.length := by
  intro n hn
  refine h.lt n ?_
  simp only [ids_append, List.mem_append] at hn ⊢
  exact hn.imp .inl id

/-- The nodes in the blocks of a branch, apart from those around it and from its own. -/
theorem sep_kids {M : List Made} {anc : List Nat} {A B : List (Nat × Bool)} {v : Bool} {k : Nat} {sh i f : Bool} {ns : List Nat}
    {kids : List Eff} (hd : (ids (A ++ nodesS v (.mk k sh i f ns kids) ++ B)).Nodup) (hf : fitS M anc (.mk k sh i f ns kids))
    (ha : ∀ a ∈ anc, a ∈ ids A) (hs : Sep M (A ++ B) (nodesS v (.mk k sh i f ns kids))) :
    Sep M (A ++ ns.map (·, v && sh) ++ B) (nodesEL (v && sh) kids) ∧ ∀ a ∈ ns ++ anc, a ∈ ids (A ++ ns.map (·, v && sh)) := by
  have hn : ids (ns.map (·, v && sh)) = ns := by simp [ids, Function.comp_def]
  refine ⟨sep_of (X := A ++ ns.map (·, v && sh)) (Y := B) (A := A) (B := B) (Q := ns.map (·, v && sh)) (anc := anc)
    (by simpa [nodesS, List.append_assoc] using hd) (fun n h => .inl (by rw [ids_append]; exact List.mem_append_left _ h))
    (fun n h => .inl (by rw [ids_append]; exact List.mem_append_right _ h)) (by rw [hn]; exact hf.1) ha hs.right
    (fun n h => ?_), fun a h => ?_⟩
  · simp only [ids_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rw [ids_append, hn, List.mem_append]
    exact (List.mem_append.mp h).symm.imp (ha a) id

/-! ## Destruction -/

/-- The teardowns of the user effects `us`, one after the other, when no node of their instances is in the document.
    See sec-runteardown. -/
structure TornAll (us : List User) (s s' : St) : Prop where
  inv : SInv s'
  made : s'.made = s.made
  doc : s'.doc = s.doc
  same : ∀ k, (s'.dyn k).ran = (s.dyn k).ran ∧ ((s.dyn k).td = false → (s'.dyn k).td = false)
  other : ∀ k, (∀ u ∈ us, u.key ≠ k) → s'.dyn k = s.dyn k
  done : ∀ u ∈ us, (s'.dyn u.key).td = false
  log : ∃ es, s'.log = s.log ++ es ∧ ∀ x ∈ es, ∃ u ∈ us, x = .clean u.key false

theorem tearAll : ∀ (us : List User) (s : St), SInv s → (∀ u ∈ us, IsUser s.made u ∧ s.partly u.key.n = false) →
    TornAll us s (us.foldl teardown s)
  | [], s, h, _ => ⟨h, rfl, rfl, fun _ => ⟨rfl, id⟩, fun _ _ => rfl, by simp, [], by simp, by simp⟩
  | u :: us, s, h, hu => by
    obtain ⟨u1, u2⟩ := hu u (List.mem_cons_self ..)
    have t := teardown_torn s u
    have hi := teardown_inv h u1 fun _ _ => u2
    have g := tearAll us (teardown s u) hi fun u' hu' => by
      have := hu u' (List.mem_cons_of_mem _ hu')
      unfold St.partly St.has at this ⊢
      rw [t.made, t.doc]; exact this
    obtain ⟨es, l1, l2⟩ := t.log
    obtain ⟨es', g1, g2⟩ := g.log
    have hs : ∀ k, ((teardown s u).dyn k).ran = (s.dyn k).ran ∧ ((s.dyn k).td = false → ((teardown s u).dyn k).td = false) := by
      intro k
      by_cases hk : k = u.key
      · subst hk; exact ⟨t.self.1, fun _ => t.self.2.2⟩
      · rw [t.other k hk]; exact ⟨rfl, id⟩
    refine ⟨g.inv, g.made.trans t.made, g.doc.trans t.doc, fun k => ⟨(g.same k).1.trans (hs k).1, fun hk => (g.same k).2 ((hs k).2 hk)⟩,
      fun k hk => ?_, fun u' hu' => ?_, es ++ es', by rw [List.foldl_cons, g1, l1, List.append_assoc], fun x hx => ?_⟩
    · rw [List.foldl_cons, g.other k fun u' hu' => hk u' (List.mem_cons_of_mem _ hu'), t.other k (Ne.symm (hk u (List.mem_cons_self ..)))]
    · rcases List.mem_cons.mp hu' with rfl | hu'
      · exact (g.same _).2 t.self.2.2
      · exact g.done u' hu'
    · rcases List.mem_append.mp hx with hx | hx
      · exact ⟨u, List.mem_cons_self .., by rw [l2 x hx, u2]⟩
      · obtain ⟨u', a, b⟩ := g2 x hx; exact ⟨u', List.mem_cons_of_mem _ a, b⟩

/-- **DestroyEffect** (sec-destroyeffect) of a branch: its nodes leave the document, and then its teardowns run,
    so none of them finds a node of its instance in the document (lifecycle.ondestroy.after-removal); afterwards no
    teardown is left (lifecycle.ondestroy). -/
theorem destroy_spec {m : Mode} (hm : m ≠ .eager) {A B : List (Nat × Bool)} {v : Bool} {x : Sub} {s : St}
    (h : TI (A ++ nodesS v x ++ B) s) (hw : wfS s.made x) (hsp : Sep s.made (A ++ B) (nodesS v x)) :
    PassOk m A B (nodesS v x) [] s (destroy x s) := by
  have hfst : ids (nodesS v x) = ids (nodesS true x) := nodesS_fst v x
  have hnd := h.nd
  simp only [ids_append] at hnd
  have hsep : ∀ n ∈ ids (nodesS v x), n ∉ ids (A ++ [] ++ B) := by
    intro n hn hc
    rw [List.nodup_append, List.nodup_append] at hnd
    obtain ⟨⟨_, _, h1⟩, _, h2⟩ := hnd
    simp only [List.append_nil, ids_append, List.mem_append] at hc
    rcases hc with hc | hc
    · exact h1 n hc n hn rfl
    · exact h2 n (List.mem_append_right _ hn) n hc rfl
  have hdoc : ∀ n, n ∈ (s.doc.filter fun n => !((nodesS true x).map (·.1)).contains n) ↔ (n, true) ∈ A ++ [] ++ B := by
    intro n
    simp only [List.mem_filter, h.doc n, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2⟩
      simp only [List.mem_append] at h1
      rcases h1 with (h1 | h1) | h1
      · simp [h1]
      · exact absurd (by rw [show List.map (·.1) (nodesS true x) = ids (nodesS v x) from hfst.symm]; exact mem_ids.mpr ⟨_, h1⟩) h2
      · simp [h1]
    · intro h1
      refine ⟨?_, fun h2 => hsep n (by rw [hfst]; exact h2) (mem_ids.mpr ⟨_, h1⟩)⟩
      simp only [List.append_nil, List.mem_append] at h1 ⊢
      rcases h1 with h1 | h1 <;> simp [h1]
  have hs0 : SInv { s with doc := s.doc.filter fun n => !((nodesS true x).map (·.1)).contains n } :=
    ⟨⟨h.inv.vars.val, h.inv.vars.inj, h.inv.vars.fn⟩, h.inv.log, h.inv.dyn, h.inv.removed, h.inv.owner, h.inv.first, h.inv.fresh, h.inv.deps⟩
  have t := tearAll (usersS x) _ hs0 fun u hu => by
    obtain ⟨u1, u2⟩ := usersS_ok x hw u hu
    refine ⟨u2, ?_⟩
    simp only [St.partly, St.has, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false, Bool.not_eq_true]
    refine ⟨fun hc => ?_, fun i hi => ?_⟩
    · simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
      exact hc.2 u1
    · cases ho : owns s.made u.key.n i with
      | false => rfl
      | true =>
        have hi := mem_ids.mpr ⟨_, (hdoc i).mp hi⟩
        rw [List.append_nil] at hi
        exact absurd (by rw [hfst]; exact u1) (hsp i hi _ ho)
  obtain ⟨es, l1, l2⟩ := t.log
  replace l1 : (destroy x s).log = s.log ++ es := l1
  have hclean : ∀ k c, Ev.clean k c ∈ es → k.n ∈ ids (nodesS v x) := by
    intro k c hk
    obtain ⟨u, u1, u2⟩ := l2 _ hk
    injection u2 with u2 _
    rw [u2, hfst]; exact (usersS_ok x hw u u1).1
  refine ⟨⟨t.inv, ?_, fun n hn => ?_, fun n => ?_, fun n hn r d hd hd' => ?_, fun n hn r => ?_, fun n hn => ?_, fun n r hr => ?_⟩,
    ⟨⟨[], by rw [List.append_nil]; exact t.made⟩, ⟨es, l1, fun y hy => ?_, hclean⟩, far_same t.made⟩, by simp [New], fun hc => absurd hc hm⟩
  · rw [List.nodup_append, List.nodup_append] at hnd
    obtain ⟨⟨h1, _, _⟩, h2, h3⟩ := hnd
    simp only [List.append_nil, ids_append]
    rw [List.nodup_append]
    exact ⟨h1, h2, fun a ha b hb => h3 a (List.mem_append_left _ ha) b hb⟩
  · rw [show (destroy x s).made = s.made from t.made]
    refine h.lt n ?_
    simp only [List.append_nil, ids_append, List.mem_append] at hn ⊢
    rcases hn with hn | hn <;> simp [hn]
  · rw [show (destroy x s).doc = _ from t.doc]; exact hdoc n
  · rw [show (destroy x s).made = s.made from t.made] at hd
    have h1 := h.alive n (by simp only [List.append_nil, ids_append, List.mem_append] at hn ⊢; rcases hn with hn | hn <;> simp [hn]) r d hd hd'
    rw [l1, cleans_append, h1, cleans_zero fun c hc => ?_]
    exact hsep n (hclean ⟨n, r⟩ c hc) hn
  · by_cases hx : n ∈ ids (nodesS v x)
    · show ((destroy x s).dyn ⟨n, r⟩).td = false
      cases hd : want s.made ⟨n, r⟩ with
      | some d =>
        obtain ⟨u, u1, u2⟩ := usersS_all x hw n (by rw [← hfst]; exact hx) r d hd
        rw [← u2]; exact t.done u u1
      | none =>
        refine (t.same ⟨n, r⟩).2 ?_
        show (s.dyn ⟨n, r⟩).td = false
        cases hr : (s.dyn ⟨n, r⟩).ran with
        | false => exact ((h.inv.dyn ⟨n, r⟩).1 hr).2.2
        | true => obtain ⟨c, hc, _⟩ := (h.inv.dyn ⟨n, r⟩).2 hr; rw [hd] at hc; cases hc
    · refine (t.same ⟨n, r⟩).2 (h.gone n ?_ r)
      simp only [List.append_nil, ids_append, List.mem_append, not_or] at hn ⊢
      exact ⟨⟨hn.1, hx⟩, hn.2⟩
  · rw [l1]; rw [show (destroy x s).made = s.made from t.made] at hn
    exact List.mem_append_left _ (h.ready n hn)
  · have h1 := h.shown n r (by rw [← (t.same ⟨n, r⟩).1]; exact hr)
    simp only [List.append_nil, List.mem_append, not_or] at h1 ⊢
    exact ⟨h1.1.1, h1.2⟩
  · obtain ⟨u, _, rfl⟩ := l2 y hy; rfl

/-! ## Creation and insertion -/

theorem mem_visible {I : List (Nat × Bool)} {n : Nat} : n ∈ visible I ↔ (n, true) ∈ I := by
  simp [visible]

/-- The nodes `J` have been created: in the document if `b`. -/
theorem create_spec {m : Mode} {A B J : List (Nat × Bool)} {s s1 s2 : St} (h : TI (A ++ B) s) (hi : SInv s1) (hg : Grown s s1)
    (hready : ∀ n, s.made.length ≤ n → n < s1.made.length → Ev.ready n ∈ s1.log)
    (hnd : (ids J).Nodup) (hids : ∀ n, n ∈ ids J ↔ s.made.length ≤ n ∧ n < s1.made.length)
    (hfar : ∀ n, n < s.made.length → ∀ i, s.made.length ≤ i → direct s1.made n i = false)
    (hs : s2 = { s1 with doc := s1.doc ++ visible J }) (hv : m = .eager → visible J = []) :
    PassOk m A B [] J s s2 := by
  subst hs
  obtain ⟨ms, m1⟩ := hg.made
  obtain ⟨es, l1, l2⟩ := hg.log
  have hle := hg.le
  have hmem : ∀ n, n ∈ ids (A ++ J ++ B) ↔ n ∈ ids (A ++ B) ∨ n ∈ ids J := by
    intro n; simp only [ids_append, List.mem_append]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]
  refine ⟨⟨⟨⟨hi.vars.val, hi.vars.inj, hi.vars.fn⟩, hi.log, hi.dyn, hi.removed, hi.owner, hi.first, hi.fresh, hi.deps⟩,
    ?_, fun n hn => ?_, fun n => ?_, fun n hn r d hd hd' => ?_, fun n hn r => ?_, fun n hn => ?_, fun n r hr => ?_⟩,
    ⟨⟨ms, m1⟩, ⟨es, l1, fun x hx => (l2 x hx).1, fun k c hk => ?_⟩, hfar⟩, fun x hx => ?_, fun hm => ?_⟩
  · have hp : (ids (A ++ J ++ B)).Perm (ids (A ++ B) ++ ids J) := by
      simp only [ids_append, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    rw [hp.nodup_iff, List.nodup_append]
    refine ⟨h.nd, hnd, fun a ha b hb => ?_⟩
    have := h.lt a ha
    have := ((hids b).mp hb).1
    omega
  · rcases (hmem n).mp hn with hn | hn
    · have := h.lt n hn; show n < s1.made.length; omega
    · exact ((hids n).mp hn).2
  · simp only [List.mem_append, mem_visible, hg.doc, h.doc n]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]
  · have hz : cleans es ⟨n, r⟩ = 0 := cleans_zero fun c hc => by have := (l2 _ hc).2; simp [Ev.isClean] at this
    show cleans s1.log ⟨n, r⟩ = 0
    rw [l1, cleans_append, hz]
    rcases (hmem n).mp hn with hn | hn
    · rw [show want _ _ = want s1.made _ from rfl, m1, want_append (h.lt n hn)] at hd
      rw [h.alive n hn r d hd hd']
    · have h1 := ((hids n).mp hn).1
      cases hr : (s.dyn ⟨n, r⟩).ran with
      | false => rw [((h.inv.dyn ⟨n, r⟩).1 hr).2.1]
      | true => have h2 := h.inv.ran_lt hr; exact absurd (show n < s.made.length from h2) (by omega)
  · rw [hmem, not_or] at hn
    show (s1.dyn _).td = false
    rw [hg.dyn]; exact h.gone n hn.1 r
  · show _ ∈ s1.log
    by_cases h1 : n < s.made.length
    · rw [l1]; exact List.mem_append_left _ (h.ready n h1)
    · exact hready n (by omega) hn
  · replace hr : (s1.dyn _).ran = true := hr
    rw [hg.dyn] at hr
    have h1 := h.shown n r hr
    have h2 : n < s.made.length := h.inv.ran_lt hr
    simp only [List.mem_append, not_or] at h1 ⊢
    refine ⟨⟨h1.1, fun hc => ?_⟩, h1.2⟩
    have := ((hids n).mp (mem_ids.mpr ⟨_, hc⟩)).1; omega
  · have := (l2 _ hk).2; simp [Ev.isClean] at this
  · exact .inl ((hids x.1).mp (mem_ids.mpr ⟨x.2, hx⟩)).1
  · show s1.doc ++ visible J = s.doc
    rw [hv hm, List.append_nil]; exact hg.doc

/-- Offscreen nodes are inserted. -/
theorem insert_spec {A B J J' : List (Nat × Bool)} {s : St} (h : TI (A ++ J ++ B) s) (hi : ids J' = ids J)
    (hf : ∀ x ∈ J, x.2 = false) : PassOk .flush A B J J' s { s with doc := s.doc ++ visible J' } := by
  have hmem : ids (A ++ J' ++ B) = ids (A ++ J ++ B) := by simp [hi]
  refine ⟨⟨⟨⟨h.inv.vars.val, h.inv.vars.inj, h.inv.vars.fn⟩, h.inv.log, h.inv.dyn, h.inv.removed, h.inv.owner, h.inv.first, h.inv.fresh, h.inv.deps⟩,
    by rw [hmem]; exact h.nd, fun n hn => h.lt n (by rw [← hmem]; exact hn), fun n => ?_, fun n hn => h.alive n (by rw [← hmem]; exact hn),
    fun n hn => h.gone n (by rw [← hmem]; exact hn), h.ready, fun n r hr => ?_⟩,
    ⟨⟨[], by simp⟩, ⟨[], by simp, by simp, by simp⟩, far_same rfl⟩, fun x hx => ?_, fun hc => by cases hc⟩
  · simp only [List.mem_append, mem_visible, h.doc n]
    constructor
    · rintro (((h1 | h1) | h1) | h1)
      · simp [h1]
      · cases hf _ h1
      · simp [h1]
      · simp [h1]
    · rintro ((h1 | h1) | h1) <;> simp [h1]
  · have h1 := h.shown n r hr
    simp only [List.mem_append, not_or] at h1 ⊢
    refine ⟨⟨h1.1.1, fun hc => ?_⟩, h1.2⟩
    have : n ∈ ids J := by rw [← hi]; exact mem_ids.mpr ⟨_, hc⟩
    obtain ⟨b, hb⟩ := mem_ids.mp this
    have hbf : b = false := hf _ hb
    subst hbf
    exact h1.1.2 hb
  · have : x.1 ∈ ids J := by rw [← hi]; exact mem_ids.mpr ⟨x.2, hx⟩
    obtain ⟨b, hb⟩ := mem_ids.mp this
    have hbf : b = false := hf _ hb
    subst hbf
    cases hx2 : x.2 with
    | true => exact .inr (.inr ⟨rfl, hb⟩)
    | false => right; left; rw [← hx2] at hb; exact hb

/-- A new branch. -/
theorem newSub_spec {m : Mode} {A B : List (Nat × Bool)} {v : Bool} (hv : m = .flush → v = true) {b : Blk} (k : Nat) {s : St}
    (h : TI (A ++ B) s) (he : InstEnv s.made b.env) {anc : List Nat}
    (hb : b.env.inst ∈ anc ∧ ∃ m, s.made[b.env.inst]? = some m ∧ m.path.length < b.path.length) :
    PassOk m A B [] (nodesSL v (newSub m b k s).1) s (newSub m b k s).2 ∧ wfSL (newSub m b k s).2.made (newSub m b k s).1 ∧
      (m = .flush → settledSL (some k) (newSub m b k s).1) ∧ fitSL (newSub m b k s).2.made anc (newSub m b k s).1 := by
  obtain ⟨hb1, mb, hb2, hb3⟩ := hb
  have ld := instL_laid b.env (b.path ++ [k]) (if k = 0 then b.thens else b.elses) 0 s h.inv he (fun m hm => by
    rw [hb2] at hm; cases hm; simp; omega)
  obtain ⟨i1, i2, l, _, i4⟩ := instL_spec b.env (b.path ++ [k]) (if k = 0 then b.thens else b.elses) 0 s h.inv he
  unfold newSub
  generalize instL b.env (b.path ++ [k]) 0 (if k = 0 then b.thens else b.elses) s = y at i1 i2 i4 ld
  have hfar : ∀ n, n < s.made.length → ∀ i, s.made.length ≤ i → direct y.2.made n i = false := by
    obtain ⟨ms, hms⟩ := i2.made
    rw [hms] at ld ⊢
    exact fun n hn => (ld.apart hb2 (by simp; omega) hn).2
  generalize fadesL (if k = 0 then b.thens else b.elses) = fd
  have hids : ids (nodesS v (.mk k (decide (m = .flush)) false fd y.1.ns y.1.effs)) = y.1.ns ++ (nodesEL true y.1.effs).map (·.1) := by
    simp only [nodesS, ids, List.map_append, List.map_map, Function.comp_def, List.map_id', nodesEL_fst (v && _) y.1.effs]
  have hsl : ∀ x : Sub, nodesSL v [x] = nodesS v x := fun x => by simp [nodesSL]
  have hstate : (if m = .flush then { y.2 with doc := y.2.doc ++ visible (nodesS true (.mk k (decide (m = .flush)) false fd y.1.ns y.1.effs)) } else y.2) =
      { y.2 with doc := y.2.doc ++ visible (nodesS v (.mk k (decide (m = .flush)) false fd y.1.ns y.1.effs)) } := by
    split
    · rename_i hf; rw [hv hf]
    · rename_i hf
      have : visible (nodesS v (.mk k (decide (m = .flush)) false fd y.1.ns y.1.effs)) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro n hn
        rw [mem_visible] at hn
        simp only [hf, decide_false, nodesS, Bool.and_false] at hn
        have := nodesS_false (.mk k false false fd y.1.ns y.1.effs) (n, true) (by simpa [nodesS] using hn)
        cases this
      rw [this, List.append_nil]
  have hmade : (if m = .flush then { y.2 with doc := y.2.doc ++ visible (nodesS true (.mk k (decide (m = .flush)) false fd y.1.ns y.1.effs)) } else y.2).made = y.2.made := by
    split <;> rfl
  refine ⟨?_, ?_, fun hf => ?_, ?_⟩
  · dsimp only
    rw [hsl]
    refine create_spec h i1 i2 i4.ready (by rw [hids]; exact i4.nd) (fun n => by rw [hids]; exact i4.ids n) hfar hstate fun he => ?_
    rw [List.eq_nil_iff_forall_not_mem]
    intro n hn
    rw [mem_visible] at hn
    have hf : m ≠ .flush := by rw [he]; decide
    simp only [hf, decide_false, nodesS, Bool.and_false] at hn
    have := nodesS_false (.mk k false false fd y.1.ns y.1.effs) (n, true) (by simpa [nodesS] using hn)
    cases this
  · dsimp only
    rw [hmade]
    exact ⟨⟨fun n hn => ((i4.ids n).mp (List.mem_append_left _ hn)).2, i4.user, i4.wf⟩, trivial⟩
  · exact ⟨.inr ⟨fun k' hk => Option.some.inj hk, by simp [hf], i4.settled⟩, trivial⟩
  · dsimp only
    rw [hmade]
    refine ⟨⟨fun i hi n hn => (ld.owner i hi n hn).imp id (fun h => by rw [h]; exact hb1), ld.dir, fitEL_mono (fun n hn => ?_) _ ld.kids⟩, trivial⟩
    simp only [List.mem_append, List.mem_singleton] at hn ⊢
    exact hn.imp id (fun h => by rw [h]; exact hb1)

/-! ## The passes -/

theorem passEL_users (m : Mode) (u : User) : ∀ (es : List Eff) (s : St), Eff.user u ∈ (passEL m es s).1 ↔ Eff.user u ∈ es
  | [], s => by simp [passEL]
  | .user u' :: es, s => by simp only [passEL, passE, List.mem_cons, passEL_users m u es]
  | .block b k subs :: es, s => by simp [passEL, passE, passEL_users m u es]

theorem Passed.wfE {N : List Nat} {s s' : St} (h : Passed N s s') {e : Eff} (hw : wfE s.made e) : wfE s'.made e := by
  obtain ⟨ms, hm⟩ := h.made; rw [hm]; exact wfE_append e hw
theorem Passed.wfEL {N : List Nat} {s s' : St} (h : Passed N s s') {e : List Eff} (hw : wfEL s.made e) : wfEL s'.made e := by
  obtain ⟨ms, hm⟩ := h.made; rw [hm]; exact wfEL_append e hw
theorem Passed.wfS {N : List Nat} {s s' : St} (h : Passed N s s') {e : Sub} (hw : wfS s.made e) : wfS s'.made e := by
  obtain ⟨ms, hm⟩ := h.made; rw [hm]; exact wfS_append e hw
theorem Passed.wfSL {N : List Nat} {s s' : St} (h : Passed N s s') {e : List Sub} (hw : wfSL s.made e) : wfSL s'.made e := by
  obtain ⟨ms, hm⟩ := h.made; rw [hm]; exact wfSL_append e hw

/-- The branch keeps its own nodes and effects, and the blocks in it are passed over. -/
theorem wfS_kids {M M' : List Made} {k k' : Nat} {sh sh' i i' f f' : Bool} {ns : List Nat} {kids kids' : List Eff}
    (h : wfS M (.mk k sh i f ns kids)) (hm : ∃ ms, M' = M ++ ms) (hu : ∀ u, Eff.user u ∈ kids' ↔ Eff.user u ∈ kids)
    (hw : wfEL M' kids') : wfS M' (.mk k' sh' i' f' ns kids') := by
  obtain ⟨ms, rfl⟩ := hm
  obtain ⟨h1, h2, _⟩ := wfS_append (N := ms) _ h
  exact ⟨h1, fun u => by rw [hu u, h2 u], hw⟩

/-- The nodes of the branch itself are passed over unchanged. -/
theorem passOk_ns {m : Mode} {A B I I' N : List (Nat × Bool)} {s s' : St} (h : PassOk m (A ++ N) B I I' s s') :
    PassOk m A B (N ++ I) (N ++ I') s s' := by
  refine ⟨by have := h.ti; simpa [List.append_assoc] using this, ?_, (New.refl _ N).append h.new (Nat.le_refl _), h.doc⟩
  obtain ⟨h1, ⟨es, h2, h3, h4⟩, far⟩ := h.step
  exact ⟨h1, ⟨es, h2, h3, fun k c hk => by rw [ids_append]; exact List.mem_append_right _ (h4 k c hk)⟩, far⟩

theorem fitS_kids {M M' : List Made} {anc : List Nat} {k k' : Nat} {sh sh' i i' f f' : Bool} {ns : List Nat} {kids kids' : List Eff}
    (h : fitS M anc (.mk k sh i f ns kids)) (hm : ∃ ms, M' = M ++ ms) (ha : ∀ n ∈ ns, Apart M M' n)
    (hw : fitEL M' (ns ++ anc) kids') : fitS M' anc (.mk k' sh' i' f' ns kids') := by
  obtain ⟨ms, rfl⟩ := hm
  refine ⟨fun i hi n hn => ?_, fun n hn i hi => ?_, hw⟩
  · rw [owns_append (ha i hi).1] at hn; exact h.1 i hi n hn
  · by_cases hl : i < M.length
    · rw [direct_append hl (ha n hn).1] at hi; exact h.2.1 n hn i hi
    · rw [(ha n hn).2 i (by omega)] at hi; cases hi

mutual
/-- A pass over an effect (sec-traverseeffecttree, sec-runeagerblocks, sec-updatebranchslot). -/
theorem passE_spec (m : Mode) (v : Bool) (hv : m = .flush → v = true) : ∀ (e : Eff) (A B : List (Nat × Bool)) (s : St)
    (anc : List Nat), TI (A ++ nodesE v e ++ B) s → wfE s.made e → fitE s.made anc e → (∀ a ∈ anc, a ∈ ids A) →
    Sep s.made (A ++ B) (nodesE v e) →
    PassOk m A B (nodesE v e) (nodesE v (passE m e s).1) s (passE m e s).2 ∧ wfE (passE m e s).2.made (passE m e s).1 ∧
      (m = .flush → settledE (passE m e s).1) ∧ fitE (passE m e s).2.made anc (passE m e s).1
  | .user u, A, B, s, _, h, hw, _, _, _ => ⟨PassOk.same h, trivial, fun _ => trivial, trivial⟩
  | .block b key subs, A, B, s, anc, h, hw, hf, ha, hsp => by
    have hin : ∀ {N : List Nat} {s' : St}, Passed N s s' →
        b.env.inst ∈ anc ∧ ∃ m, s'.made[b.env.inst]? = some m ∧ m.path.length < b.path.length := by
      intro N s' p
      obtain ⟨ms, hms⟩ := p.made
      obtain ⟨h1, m, h2, h3⟩ := hf.1
      exact ⟨h1, m, by rw [hms, List.getElem?_append_left (getElem?_lt h2)]; exact h2, h3⟩
    simp only [passE]
    generalize hk : (if m = .finish then key else sel b.i b.env s) = k
    split
    · obtain ⟨p1, p2, p3, p4⟩ := passSL_spec m v hv k subs A B s anc h hw.2 hf.2 ha hsp
      dsimp only
      rw [List.append_nil]
      obtain ⟨ms, hms⟩ := p1.step.made
      exact ⟨p1, ⟨by rw [hms]; exact instEnv_append hw.1, p2⟩, p3, hin p1.step, p4⟩
    · obtain ⟨c1, c2, c3, c4⟩ := newSub_spec (A := A ++ nodesSL v subs) (B := B) hv k h hw.1 hf.1
      generalize newSub m b k s = c at c1 c2 c3 c4
      have hti : TI (A ++ nodesSL v subs ++ (nodesSL v c.1 ++ B)) c.2 := by
        have := c1.ti; simpa [List.append_assoc] using this
      have hsp' : Sep c.2.made (A ++ (nodesSL v c.1 ++ B)) (nodesSL v subs) := by
        refine sep_of (Q := nodesSL v c.1) (A := A) (B := B) hti.nd (fun n h => .inl h)
          (fun n h => .inr (by rw [ids_append]; exact List.mem_append_left _ h)) (fitSL_owner v c.1 c4) ha
          (c1.step.sep hsp fun n hn => h.lt n ?_) fun n hn => ?_
        · simp only [ids_append, List.mem_append, nodesE] at hn ⊢; exact hn.imp .inl id
        · simp only [ids_append, List.mem_append] at hn
          rcases hn with h | h | h
          · exact .inl h
          · exact .inr (.inr h)
          · exact .inr (.inl h)
      obtain ⟨p1, p2, p3, p4⟩ := passSL_spec m v hv k subs A (nodesSL v c.1 ++ B) c.2 anc hti (c1.step.wfSL hw.2)
        (c1.step.fitSL v hf.2 fun n hn => h.lt n (by simp only [ids_append, List.mem_append, nodesE]; exact .inl (.inr hn))) ha hsp'
      generalize passSL m k subs c.2 = r at p1 p2 p3 p4
      obtain ⟨ms, hms⟩ := (c1.step.trans p1.step).made
      refine ⟨⟨?_, ?_, ?_, fun he => (p1.doc he).trans (c1.doc he)⟩, ⟨by rw [hms]; exact instEnv_append hw.1, ?_⟩, fun he => ?_, hin (c1.step.trans p1.step), ?_⟩
      · have := p1.ti
        simp only [nodesE, nodesSL_app]
        simpa [List.append_assoc] using this
      · obtain ⟨h1, ⟨es, h2, h3, h4⟩, far⟩ := c1.step.trans p1.step
        exact ⟨h1, ⟨es, h2, h3, fun k c hk => by simpa [ids, nodesE] using h4 k c hk⟩, far⟩
      · simp only [nodesE, nodesSL_app]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases p1.new x hx with h1 | h1
          · exact .inl (Nat.le_trans c1.step.le h1)
          · exact .inr h1
        · rcases c1.new x hx with h1 | h1 | h1
          · exact .inl h1
          · simp at h1
          · simp at h1
      · rw [wfSL_app]; exact ⟨p2, p1.step.wfSL c2⟩
      · show settledSL (some k) _
        rw [settledSL_app]; exact ⟨p3 he, c3 he⟩
      · rw [fitSL_app]
        exact ⟨p4, p1.step.fitSL v c4 fun n hn => hti.lt n (by simp only [ids_append, List.mem_append]; exact .inr (.inl hn))⟩

theorem passEL_spec (m : Mode) (v : Bool) (hv : m = .flush → v = true) : ∀ (es : List Eff) (A B : List (Nat × Bool)) (s : St)
    (anc : List Nat), TI (A ++ nodesEL v es ++ B) s → wfEL s.made es → fitEL s.made anc es → (∀ a ∈ anc, a ∈ ids A) →
    Sep s.made (A ++ B) (nodesEL v es) →
    PassOk m A B (nodesEL v es) (nodesEL v (passEL m es s).1) s (passEL m es s).2 ∧ wfEL (passEL m es s).2.made (passEL m es s).1 ∧
      (m = .flush → settledEL (passEL m es s).1) ∧ fitEL (passEL m es s).2.made anc (passEL m es s).1
  | [], A, B, s, _, h, hw, _, _, _ => ⟨PassOk.same h, trivial, fun _ => trivial, trivial⟩
  | e :: es, A, B, s, anc, h, hw, hf, ha, hsp => by
    simp only [passEL, nodesEL] at h hsp ⊢
    have h0 : TI (A ++ nodesE v e ++ (nodesEL v es ++ B)) s := by simpa [List.append_assoc] using h
    obtain ⟨p1, p2, p3, p4⟩ := passE_spec m v hv e A (nodesEL v es ++ B) s anc h0 hw.1 hf.1 ha
      (sep_next h0.nd (fitEL_owner v es hf.2) ha hsp.left)
    have h1 : TI (A ++ nodesE v (passE m e s).1 ++ nodesEL v es ++ B) (passE m e s).2 := by
      have := p1.ti; simpa [List.append_assoc] using this
    have hlt : ∀ n ∈ ids (nodesEL v es), n < s.made.length := fun n hn => h0.lt n (by
      simp only [ids_append, List.mem_append]; exact .inr (.inl hn))
    obtain ⟨q1, q2, q3, q4⟩ := passEL_spec m v hv es (A ++ nodesE v (passE m e s).1) B (passE m e s).2 anc h1 (p1.step.wfEL hw.2)
      (p1.step.fitEL v hf.2 hlt) (fun a h => by rw [ids_append]; exact List.mem_append_left _ (ha a h))
      (sep_prev h1.nd (fitE_owner v _ p4) ha (p1.step.sep hsp.right (lt_around h)))
    exact ⟨p1.seq q1, ⟨q1.step.wfE p2, q2⟩, fun he => ⟨p3 he, q3 he⟩, q1.step.fitE v p4 (fun n hn => h1.lt n (by
      simp only [ids_append, List.mem_append]; exact .inl (.inl (.inr hn)))), q4⟩

theorem passS_spec (m : Mode) (v : Bool) (hv : m = .flush → v = true) (key : Nat) : ∀ (x : Sub) (A B : List (Nat × Bool)) (s : St)
    (anc : List Nat), TI (A ++ nodesS v x ++ B) s → wfS s.made x → fitS s.made anc x → (∀ a ∈ anc, a ∈ ids A) →
    Sep s.made (A ++ B) (nodesS v x) →
    PassOk m A B (nodesS v x) (nodesSL v (passS m key x s).1) s (passS m key x s).2 ∧ wfSL (passS m key x s).2.made (passS m key x s).1 ∧
      (m = .flush → settledSL (some key) (passS m key x s).1) ∧ fitSL (passS m key x s).2.made anc (passS m key x s).1
  | .mk k sh inert fade ns kids, A, B, s, anc, h, hw, hf, ha, hsp => by
    have hsl : ∀ x : Sub, nodesSL v [x] = nodesS v x := fun x => by simp [nodesSL]
    have inner : ∀ (m' : Mode), (m' = .flush → (v && sh) = true) → ∀ (s : St) (i' : Bool), TI (A ++ nodesS v (.mk k sh inert fade ns kids) ++ B) s →
        wfS s.made (.mk k sh inert fade ns kids) → fitS s.made anc (.mk k sh inert fade ns kids) →
        Sep s.made (A ++ B) (nodesS v (.mk k sh inert fade ns kids)) →
        PassOk m' A B (nodesS v (.mk k sh inert fade ns kids)) (nodesSL v [.mk k sh i' fade ns (passEL m' kids s).1]) s (passEL m' kids s).2 ∧
          wfSL (passEL m' kids s).2.made [.mk k sh i' fade ns (passEL m' kids s).1] ∧ (m' = .flush → settledEL (passEL m' kids s).1) ∧
          fitSL (passEL m' kids s).2.made anc [.mk k sh i' fade ns (passEL m' kids s).1] := by
      intro m' hv' s i' h hw hf hsp
      obtain ⟨sk, hk⟩ := sep_kids h.nd hf ha hsp
      obtain ⟨p1, p2, p3, p4⟩ := passEL_spec m' (v && sh) hv' kids (A ++ ns.map (·, v && sh)) B s (ns ++ anc)
        (by simpa [nodesS, List.append_assoc] using h) hw.2.2 hf.2.2 hk sk
      refine ⟨?_, ⟨wfS_kids hw p1.step.made (fun u => passEL_users m' u kids s) p2, trivial⟩, p3,
        fitS_kids hf p1.step.made (fun n hn => p1.step.apart (hw.1 n hn)) p4, trivial⟩
      rw [hsl]; exact passOk_ns p1
    cases m with
    | flush =>
      have hvt := hv rfl
      subst hvt
      simp only [passS]
      split
      · rename_i hk
        subst hk
        cases sh with
        | true =>
          obtain ⟨p1, p2, p3, p4⟩ := inner .flush (fun _ => rfl) s false h hw hf hsp
          exact ⟨p1, p2, fun _ => ⟨.inr ⟨fun k' hk => Option.some.inj hk, rfl, p3 rfl⟩, trivial⟩, p4⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hJ : ids (nodesS true (.mk k true false fade ns kids)) = ids (nodesS true (.mk k false inert fade ns kids)) := by
            simp only [nodesS, ids, List.map_append, List.map_map, Function.comp_def, nodesEL_fst (true && false) kids, nodesEL_fst (true && true) kids]
          have c := insert_spec (J' := nodesS true (.mk k true false fade ns kids)) h hJ (by
            intro x hx
            simp only [nodesS, Bool.and_false, List.mem_append, List.mem_map] at hx
            rcases hx with ⟨_, _, rfl⟩ | hx
            · rfl
            · exact nodesEL_false kids x hx)
          obtain ⟨sk, hka⟩ := sep_kids (v := true) (sh := true) (i := false) (f := fade) (k := k) c.ti.nd hf ha (by
            intro i hi n hn; rw [hJ]; exact hsp i hi n hn)
          obtain ⟨p1, p2, p3, p4⟩ := passEL_spec .flush true (fun _ => rfl) kids (A ++ ns.map (·, true)) B
            { s with doc := s.doc ++ visible (nodesS true (.mk k true false fade ns kids)) } (ns ++ anc)
            (by have := c.ti; simpa [nodesS, List.append_assoc] using this) hw.2.2 hf.2.2 hka sk
          refine ⟨?_, ⟨wfS_kids hw p1.step.made (fun u => passEL_users .flush u kids _) p2, trivial⟩,
            fun _ => ⟨.inr ⟨fun k' hk => Option.some.inj hk, rfl, p3 rfl⟩, trivial⟩,
            fitS_kids hf p1.step.made (fun n hn => p1.step.apart (hw.1 n hn)) p4, trivial⟩
          rw [hsl]
          exact c.andThen (passOk_ns p1) fun n hn => by rw [← hJ]; exact hn
      · split
        · exact ⟨by rw [hsl]; exact PassOk.same h, ⟨hw, trivial⟩, fun _ => ⟨.inl rfl, trivial⟩, hf, trivial⟩
        · exact ⟨destroy_spec (by decide) h hw hsp, trivial, fun _ => trivial, trivial⟩
    | eager =>
      simp only [passS]
      split
      · exact ⟨by rw [hsl]; exact PassOk.same h, ⟨hw, trivial⟩, (fun hc => by cases hc), hf, trivial⟩
      · obtain ⟨p1, p2, _, p4⟩ := inner .eager (fun hc => by cases hc) s inert h hw hf hsp
        exact ⟨p1, p2, (fun hc => by cases hc), p4⟩
    | finish =>
      simp only [passS]
      split
      · exact ⟨destroy_spec (by decide) h hw hsp, trivial, (fun hc => by cases hc), trivial⟩
      · obtain ⟨p1, p2, _, p4⟩ := inner .finish (fun hc => by cases hc) s inert h hw hf hsp
        exact ⟨p1, p2, (fun hc => by cases hc), p4⟩

theorem passSL_spec (m : Mode) (v : Bool) (hv : m = .flush → v = true) (key : Nat) : ∀ (xs : List Sub) (A B : List (Nat × Bool)) (s : St)
    (anc : List Nat), TI (A ++ nodesSL v xs ++ B) s → wfSL s.made xs → fitSL s.made anc xs → (∀ a ∈ anc, a ∈ ids A) →
    Sep s.made (A ++ B) (nodesSL v xs) →
    PassOk m A B (nodesSL v xs) (nodesSL v (passSL m key xs s).1) s (passSL m key xs s).2 ∧ wfSL (passSL m key xs s).2.made (passSL m key xs s).1 ∧
      (m = .flush → settledSL (some key) (passSL m key xs s).1) ∧ fitSL (passSL m key xs s).2.made anc (passSL m key xs s).1
  | [], A, B, s, _, h, hw, _, _, _ => ⟨PassOk.same h, trivial, fun _ => trivial, trivial⟩
  | x :: xs, A, B, s, anc, h, hw, hf, ha, hsp => by
    simp only [passSL, nodesSL, nodesSL_app] at h hsp ⊢
    have h0 : TI (A ++ nodesS v x ++ (nodesSL v xs ++ B)) s := by simpa [List.append_assoc] using h
    obtain ⟨p1, p2, p3, p4⟩ := passS_spec m v hv key x A (nodesSL v xs ++ B) s anc h0 hw.1 hf.1 ha
      (sep_next h0.nd (fitSL_owner v xs hf.2) ha hsp.left)
    have h1 : TI (A ++ nodesSL v (passS m key x s).1 ++ nodesSL v xs ++ B) (passS m key x s).2 := by
      have := p1.ti; simpa [List.append_assoc] using this
    have hlt : ∀ n ∈ ids (nodesSL v xs), n < s.made.length := fun n hn => h0.lt n (by
      simp only [ids_append, List.mem_append]; exact .inr (.inl hn))
    obtain ⟨q1, q2, q3, q4⟩ := passSL_spec m v hv key xs (A ++ nodesSL v (passS m key x s).1) B (passS m key x s).2 anc h1
      (p1.step.wfSL hw.2) (p1.step.fitSL v hf.2 hlt) (fun a h => by rw [ids_append]; exact List.mem_append_left _ (ha a h))
      (sep_prev h1.nd (fitSL_owner v _ p4) ha (p1.step.sep hsp.right (lt_around h)))
    refine ⟨p1.seq q1, by rw [wfSL_app]; exact ⟨q1.step.wfSL p2, q2⟩, fun he => by rw [settledSL_app]; exact ⟨p3 he, q3 he⟩, ?_⟩
    rw [fitSL_app]
    exact ⟨q1.step.fitSL v p4 (fun n hn => h1.lt n (by simp only [ids_append, List.mem_append]; exact .inl (.inl (.inr hn)))), q4⟩
end

/-! ## Runs of user effects -/

/-- RunEffect of a dirty user effect whose nodes are in the document. -/
theorem run_ti {I : List (Nat × Bool)} {s : St} (h : TI I s) {u : User} (hu : IsUser s.made u) (hd : dirty s u = true)
    (hn : u.key.n ∈ s.doc) (hall : s.whole u.key.n = true) : TI I (runUser u s) ∧ Ran u s (runUser u s) := by
  have hmem := (h.doc _).mp hn
  have hlt := h.lt _ (mem_ids.mpr ⟨_, hmem⟩)
  obtain ⟨hi, hr⟩ := runUser_spec h.inv hu hd hall (h.ready _ hlt)
  obtain ⟨es, l1, l2, l3⟩ := hr.log
  refine ⟨⟨hi, h.nd, fun n hn => by rw [hr.made]; exact h.lt n hn, fun n => by rw [hr.doc]; exact h.doc n,
    fun n hn r d hd1 hd2 => ?_, fun n hn r => ?_, fun n hn => ?_, fun n r hr' => ?_⟩, hr⟩
  · rw [hr.made] at hd1
    rw [l1, cleans_append, h.alive n hn r d hd1 hd2, cleans_zero fun c hc => ?_]
    by_cases hk : (⟨n, r⟩ : Key) = u.key
    · refine l3 ?_ c (by rw [← hk]; exact hc)
      cases hr' : (s.dyn u.key).ran with
      | false => rfl
      | true =>
        obtain ⟨c, c1, _, c3, _⟩ := (h.inv.dyn u.key).2 hr'
        rw [hk] at hd1
        rw [c1] at hd1
        simp [dirty, hr', (c3 (by rw [Option.some.inj hd1]; exact hd2)).2] at hd
    · exact (l2 _ c hk).2 hc
  · rw [hr.other ⟨n, r⟩ (fun hk => hn (by rw [show n = u.key.n from congrArg Key.n hk]; exact mem_ids.mpr ⟨_, hmem⟩))]
    exact h.gone n hn r
  · rw [hr.made] at hn; rw [l1]; exact List.mem_append_left _ (h.ready n hn)
  · by_cases hk : (⟨n, r⟩ : Key) = u.key
    · intro hc
      have hk' : n = u.key.n := congrArg Key.n hk
      subst hk'
      have : ∀ (I : List (Nat × Bool)) (n : Nat), (ids I).Nodup → (n, true) ∈ I → (n, false) ∈ I → False := by
        intro I n
        induction I with
        | nil => simp
        | cons x xs ih =>
          intro h1 h2 h3
          simp only [ids, List.map_cons, List.nodup_cons] at h1
          rcases List.mem_cons.mp h2 with h2 | h2 <;> rcases List.mem_cons.mp h3 with h3 | h3
          · rw [← h2] at h3; cases h3
          · exact h1.1 (by rw [← h2]; exact mem_ids.mpr ⟨_, h3⟩)
          · exact h1.1 (by rw [← h3]; exact mem_ids.mpr ⟨_, h2⟩)
          · exact ih h1.2 h2 h3
      exact this I _ h.nd hmem hc
    · rw [hr.other _ hk] at hr'; exact h.shown n r hr'

end SvelteRender.Pkg15Components08
