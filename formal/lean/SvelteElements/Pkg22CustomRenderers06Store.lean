/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": what the operations of the machine do to
  the stores. `At w p a pre post` says that the anchor `a` is a child of `p` in the store of the current
  renderer, between `pre` and `post`; `Grow w w' p a pre post L` says that from `w` to `w'` the nodes `L`
  were inserted before `a`, and that no other node that existed changed, in any store.
-/
import SvelteElements.Pkg22CustomRenderers06Sem

namespace SvelteElements.Pkg22CustomRenderers06

open SvelteElements

set_option autoImplicit false

/-! ## Lists -/

theorem insBefore_at (c a : Nat) : ∀ (pre post : List Nat), a ∉ pre →
    insBefore c (some a) (pre ++ a :: post) = pre ++ c :: a :: post
  | [], post, _ => by simp [insBefore]
  | x :: xs, post, h => by
    have h1 : x ≠ a := fun e => h (by simp [e])
    have h2 : a ∉ xs := fun e => h (by simp [e])
    simp [insBefore, h1, insBefore_at c a xs post h2]

theorem insBefore_none (c : Nat) : ∀ l : List Nat, insBefore c none l = l ++ [c]
  | [] => rfl
  | x :: xs => by simp [insBefore, insBefore_none c xs]

theorem eraseN_at (c : Nat) : ∀ (A B : List Nat), c ∉ A → eraseN c (A ++ c :: B) = A ++ B
  | [], B, _ => by simp [eraseN]
  | x :: xs, B, h => by
    have h1 : x ≠ c := fun e => h (by simp [e])
    have h2 : c ∉ xs := fun e => h (by simp [e])
    simp [eraseN, h1, eraseN_at c xs B h2]

theorem between_at (s m : Nat) (X post : List Nat) (hX : m ∉ X) : ∀ pre : List Nat, s ∉ pre →
    between s m (pre ++ s :: (X ++ m :: post)) = X
  | [], _ => by
    unfold between
    have : ((s :: (X ++ m :: post)).dropWhile (· != s)) = s :: (X ++ m :: post) := by simp
    simp only [List.nil_append, this, List.drop_succ_cons, List.drop_zero]
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro x hx
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact hX hx
  | x :: xs, h => by
    have h1 : x ≠ s := fun e => h (by simp [e])
    have h2 : s ∉ xs := fun e => h (by simp [e])
    have ih := between_at s m X post hX xs h2
    unfold between at ih ⊢
    rw [List.cons_append, List.dropWhile_cons, ite_eq_left (by simpa using h1)]
    exact ih

/-! ## One store -/

/-- `insert` of a node without parent before a child of `p`. -/
theorem insert_at {st : S} {p a c : Nat} {pre post : List Nat} {kc : Kind Unit} {ks : List Nat} {kp : Kind Unit}
    {pp : Option Nat} (hc : st c = some ⟨kc, ks, none⟩) (hp : st p = some ⟨kp, pre ++ a :: post, pp⟩) (hcp : c ≠ p)
    (ha : a ∉ pre) (n : Nat) : st.insert p c (some a) n =
      if n = c then some ⟨kc, ks, some p⟩ else if n = p then some ⟨kp, pre ++ c :: a :: post, pp⟩ else st n := by
  unfold Store.insert Store.detach
  rw [hc]
  by_cases h1 : n = c
  · subst h1; simp [Store.upd, hc, hcp]
  · by_cases h2 : n = p
    · subst h2; simp [Store.upd, hp, h1, insBefore_at c a pre post ha]
    · simp [Store.upd, h1, h2]

/-- `insert` of a node without parent at the end of `p`. -/
theorem insert_end {st : S} {p c : Nat} {K : List Nat} {kc : Kind Unit} {ks : List Nat} {kp : Kind Unit}
    {pp : Option Nat} (hc : st c = some ⟨kc, ks, none⟩) (hp : st p = some ⟨kp, K, pp⟩) (hcp : c ≠ p) (n : Nat) :
    st.insert p c none n =
      if n = c then some ⟨kc, ks, some p⟩ else if n = p then some ⟨kp, K ++ [c], pp⟩ else st n := by
  unfold Store.insert Store.detach
  rw [hc]
  by_cases h1 : n = c
  · subst h1; simp [Store.upd, hc, hcp]
  · by_cases h2 : n = p
    · subst h2; simp [Store.upd, hp, h1, insBefore_none]
    · simp [Store.upd, h1, h2]

/-- `remove` of a child of `p`. -/
theorem detach_at {st : S} {p c : Nat} {A B : List Nat} {kc : Kind Unit} {ks : List Nat} {kp : Kind Unit}
    {pp : Option Nat} (hc : st c = some ⟨kc, ks, some p⟩) (hp : st p = some ⟨kp, A ++ c :: B, pp⟩) (hcp : c ≠ p)
    (hA : c ∉ A) (n : Nat) : st.detach c n =
      if n = c then some ⟨kc, ks, none⟩ else if n = p then some ⟨kp, A ++ B, pp⟩ else st n := by
  unfold Store.detach
  rw [hc]
  by_cases h1 : n = c
  · subst h1; simp [Store.upd, hc, hcp]
  · by_cases h2 : n = p
    · subst h2; simp [Store.upd, hp, h1, eraseN_at c A B hA]
    · simp [Store.upd, h1, h2]

/-- The kind and the children of a node do not change when only its parent does. -/
def kcs (st : S) (n : Nat) : Option (Kind Unit × List Nat) := (st n).map fun x => (x.kind, x.children)

/-- `insert` of a child of another node `f` before a child of `p`. -/
theorem insert_move {st : S} {p a c f : Nat} {pre post B : List Nat} {kc : Kind Unit} {ks : List Nat}
    {kp kf : Kind Unit} {pp pf : Option Nat} (hc : st c = some ⟨kc, ks, some f⟩) (hf : st f = some ⟨kf, c :: B, pf⟩)
    (hp : st p = some ⟨kp, pre ++ a :: post, pp⟩) (hcp : c ≠ p) (hcf : c ≠ f) (hfp : f ≠ p)
    (ha : a ∉ pre) (n : Nat) : st.insert p c (some a) n =
      if n = c then some ⟨kc, ks, some p⟩ else if n = p then some ⟨kp, pre ++ c :: a :: post, pp⟩
      else if n = f then some ⟨kf, B, pf⟩ else st n := by
  have hd := detach_at (A := []) (B := B) hc hf hcf (by simp)
  have h2 : (st.detach c) c = some ⟨kc, ks, none⟩ := by rw [hd]; simp
  have h3 : (st.detach c) p = some ⟨kp, pre ++ a :: post, pp⟩ := by rw [hd]; simp [Ne.symm hcp, Ne.symm hfp, hp]
  have h4 : st.insert p c (some a) = (st.detach c).insert p c (some a) := by
    have : (st.detach c).detach c = st.detach c := by
      generalize st.detach c = t at h2
      unfold Store.detach
      rw [h2]
    show ((st.detach c).upd p _).upd c _ = (((st.detach c).detach c).upd p _).upd c _
    rw [this]
  rw [h4, insert_at h2 h3 hcp ha]
  by_cases e1 : n = c
  · simp [e1]
  · by_cases e2 : n = p
    · simp [e2]
    · by_cases e3 : n = f
      · subst e3; simp [e1, e2, hd]
      · simp [e1, e2, e3, hd]

/-- `insert` of the children of a fragment `f`, one after the other, before a child of `p`. -/
theorem insert_children {p a f : Nat} {post : List Nat} {kp kf : Kind Unit} {pp pf : Option Nat} (hfp : f ≠ p) :
    ∀ (L pre : List Nat) (st : S), st f = some ⟨kf, L, pf⟩ → st p = some ⟨kp, pre ++ a :: post, pp⟩ →
      a ∉ pre → a ∉ L → p ∉ L → f ∉ L → L.Nodup →
      (∀ x ∈ L, ∃ k ks, st x = some ⟨k, ks, some f⟩) →
      let st' := L.foldl (fun t ch => t.insert p ch (some a)) st
      st' p = some ⟨kp, pre ++ L ++ a :: post, pp⟩ ∧
        (∀ x ∈ L, ∃ k ks, st' x = some ⟨k, ks, some p⟩) ∧ (∀ n, n ≠ f → n ≠ p → kcs st' n = kcs st n) ∧
        (∀ n, n ∉ L → n ≠ f → n ≠ p → st' n = st n)
  | [], pre, st, hf, hp, _, _, _, _, _, _ => by simp [hp]
  | c :: L, pre, st, hf, hp, ha, haL, hpL, hfL, hn, hx => by
    simp only [List.mem_cons, not_or] at haL hpL hfL
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨k, ks, hc⟩ := hx c List.mem_cons_self
    have hs := insert_move hc hf hp (Ne.symm hpL.1) (Ne.symm hfL.1) hfp ha
    have ih := insert_children (kf := kf) (pf := pf) (post := post) (kp := kp) (pp := pp) hfp L (pre ++ [c])
      (st.insert p c (some a)) (by rw [hs]; simp [hfL.1, hfp]) (by rw [hs]; simp [hpL.1])
      (by simp [ha, haL.1]) haL.2 hpL.2 hfL.2 hn2 (fun x hx' => by
        obtain ⟨k', ks', h'⟩ := hx x (List.mem_cons_of_mem _ hx')
        have e1 : x ≠ c := fun e => hn1 (e ▸ hx')
        have e2 : x ≠ p := fun e => hpL.2 (e ▸ hx')
        have e3 : x ≠ f := fun e => hfL.2 (e ▸ hx')
        exact ⟨k', ks', by rw [hs]; simp [e1, e2, e3, h']⟩)
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [List.foldl_cons]
    refine ⟨by rw [i1]; simp, ?_, ?_, ?_⟩
    · intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨k, ks, by rw [i4 x hn1 (Ne.symm hfL.1) (Ne.symm hpL.1), hs]; simp⟩
      · exact i2 x hx'
    · intro n h1 h2
      rw [i3 n h1 h2]
      unfold kcs
      rw [hs]
      by_cases e : n = c
      · subst e; simp [hc]
      · simp [e, h1, h2]
    · intro n h1 h2 h3
      simp only [List.mem_cons, not_or] at h1
      rw [i4 n h1.2 h2 h3, hs]
      simp [h1.1, h2, h3]

/-! ## Worlds -/

/-- Every node that exists was created before `next`. -/
def World.WF (w : World) : Prop := ∀ r n, w.next ≤ n → w.st r n = none

/-- **The anchor `a` is a child of `p`** in the tree of the current renderer, after `pre` and before `post`. -/
structure At (w : World) (p a : Nat) (pre post : List Nat) : Prop where
  wf : w.WF
  par : ∃ k ks, w.st w.cur a = some ⟨k, ks, some p⟩
  kids : ∃ k pp, w.st w.cur p = some ⟨k, pre ++ a :: post, pp⟩
  hp : p < w.next
  ha : a < w.next
  ne : p ≠ a
  hpre : ∀ x ∈ pre, x < w.next ∧ x ≠ a

/-- **From `w` to `w'` the nodes `L` were inserted before `a`** in `p`, the current renderer is the same, and
    no node that existed in `w` changed in any store, except the list of the children of `p`. -/
structure Grow (w w' : World) (p a : Nat) (pre post L : List Nat) : Prop where
  le : w.next ≤ w'.next
  wf : w'.WF
  cur : w'.cur = w.cur
  frame : ∀ r n, n < w.next → ¬(r = w.cur ∧ n = p) → w'.st r n = w.st r n
  kids : ∀ k pp, w.st w.cur p = some ⟨k, pre ++ a :: post, pp⟩ → w'.st w.cur p = some ⟨k, pre ++ L ++ a :: post, pp⟩
  new : ∀ x ∈ L, w.next ≤ x ∧ x < w'.next ∧ ∃ k ks, w'.st w.cur x = some ⟨k, ks, some p⟩
  nodup : L.Nodup
  reg : ∀ c ∈ w.reg, c ∈ w'.reg

/-- Everything but the stores and the current renderer is the same. -/
def LogEq (w w' : World) : Prop := w'.log = w.log ∧ w'.calls = w.calls ∧ w'.next = w.next ∧ w'.reg = w.reg

/-- No node that existed changed. -/
structure Quiet (w w' : World) : Prop where
  le : w.next ≤ w'.next
  wf : w'.WF
  cur : w'.cur = w.cur
  frame : ∀ r n, n < w.next → w'.st r n = w.st r n
  reg : ∀ c ∈ w.reg, c ∈ w'.reg

theorem At.a_pre {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) : a ∉ pre :=
  fun hm => (h.hpre a hm).2 rfl

theorem At.parent {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) : w.parent a = p := by
  obtain ⟨k, ks, e⟩ := h.par
  simp [World.parent, e]

theorem At.kidsEq {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) : w.kids p = pre ++ a :: post := by
  obtain ⟨k, ks, e⟩ := h.kids
  simp [World.kids, e]

theorem Quiet.grow {w w' : World} (h : Quiet w w') {p a : Nat} {pre post : List Nat} (hp : p < w.next) :
    Grow w w' p a pre post [] where
  le := h.le
  wf := h.wf
  cur := h.cur
  frame r n hn _ := h.frame r n hn
  kids k pp e := by rw [h.frame _ _ hp, e]; simp
  new x hx := by cases hx
  nodup := .nil
  reg := h.reg

theorem Quiet.refl {w : World} (h : w.WF) : Quiet w w := ⟨Nat.le_refl _, h, rfl, fun _ _ _ => rfl, fun _ h => h⟩

theorem Quiet.trans {w w' w'' : World} (h : Quiet w w') (h' : Quiet w' w'') : Quiet w w'' where
  le := Nat.le_trans h.le h'.le
  wf := h'.wf
  cur := h'.cur.trans h.cur
  frame r n hn := by rw [h'.frame r n (Nat.lt_of_lt_of_le hn h.le), h.frame r n hn]
  reg c hc := h'.reg c (h.reg c hc)

/-- After a growth the anchor is still in its place. -/
theorem Grow.at {w w' : World} {p a : Nat} {pre post L : List Nat} (g : Grow w w' p a pre post L)
    (h : At w p a pre post) : At w' p a (pre ++ L) post where
  wf := g.wf
  par := by
    obtain ⟨k, ks, e⟩ := h.par
    exact ⟨k, ks, by rw [g.cur, g.frame _ _ h.ha (fun x => h.ne x.2.symm), e]⟩
  kids := by
    obtain ⟨k, pp, e⟩ := h.kids
    exact ⟨k, pp, by rw [g.cur, g.kids k pp e]⟩
  hp := Nat.lt_of_lt_of_le h.hp g.le
  ha := Nat.lt_of_lt_of_le h.ha g.le
  ne := h.ne
  hpre x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨Nat.lt_of_lt_of_le (h.hpre x hx).1 g.le, (h.hpre x hx).2⟩
    · have := g.new x hx
      exact ⟨this.2.1, fun e => absurd h.ha (by omega)⟩

theorem Grow.trans {w w1 w2 : World} {p a : Nat} {pre post L M : List Nat} (g : Grow w w1 p a pre post L)
    (g' : Grow w1 w2 p a (pre ++ L) post M) (hp : p < w.next) : Grow w w2 p a pre post (L ++ M) where
  le := Nat.le_trans g.le g'.le
  wf := g'.wf
  cur := g'.cur.trans g.cur
  frame r n hn hne := by
    rw [g'.frame r n (Nat.lt_of_lt_of_le hn g.le) (by rw [g.cur]; exact hne), g.frame r n hn hne]
  kids k pp e := by
    have := g'.kids k pp (by rw [g.cur]; exact g.kids k pp e)
    rw [g.cur] at this
    rw [this]; simp
  new x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2, k, ks, h3⟩ := g.new x hx
      refine ⟨h1, Nat.lt_of_lt_of_le h2 g'.le, k, ks, ?_⟩
      rw [g'.frame _ x h2 (fun e => by omega)]
      exact h3
    · obtain ⟨h1, h2, k, ks, h3⟩ := g'.new x hx
      exact ⟨Nat.le_trans g.le h1, h2, k, ks, by rw [← g.cur]; exact h3⟩
  nodup := by
    refine List.nodup_append.mpr ⟨g.nodup, g'.nodup, ?_⟩
    rintro x hx y hy rfl
    have h1 := g.new x hx
    have h2 := g'.new x hy
    omega
  reg c hc := g'.reg c (g.reg c hc)

/-- A content that is shown stays shown while other content is inserted into an older node. -/
theorem Grow.keep {w1 w2 : World} {p a : Nat} {pre post M : List Nat} (g' : Grow w1 w2 p a pre post M)
    {lo hi : Nat} (hp : p < lo) (hh : hi ≤ w1.next) {lo' : Nat} (hl : lo' ≤ lo) {r : Rd} {ts : List XT} {K : List Nat}
    (h : showL w1.st w1.reg lo hi r ts K) : showL w2.st w2.reg lo' w2.next r ts K :=
  showL_mono hl (Nat.le_trans hh g'.le) (fun r n h1 h2 => by
    unfold kc; rw [g'.frame r n (Nat.lt_of_lt_of_le h2 hh) (fun e => by omega)]) g'.reg r ts K h

/-- Rendering before a new marker `m` in the same parent is rendering before `a`. -/
theorem Grow.site {w w1 w2 : World} {p a m : Nat} {pre post L : List Nat} (g : Grow w w1 p a pre post [m])
    (g' : Grow w1 w2 p m pre (a :: post) L) (hp : p < w.next) :
    Grow w w2 p a pre post (L ++ [m]) where
  le := Nat.le_trans g.le g'.le
  wf := g'.wf
  cur := g'.cur.trans g.cur
  frame r n hn hne := by
    rw [g'.frame r n (Nat.lt_of_lt_of_le hn g.le) (by rw [g.cur]; exact hne), g.frame r n hn hne]
  kids k pp e := by
    have h1 := g.kids k pp e
    have := g'.kids k pp (by rw [g.cur, h1]; simp)
    rw [g.cur] at this
    rw [this]; simp
  new x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2, k, ks, h3⟩ := g'.new x hx
      exact ⟨Nat.le_trans g.le h1, h2, k, ks, by rw [← g.cur]; exact h3⟩
    · obtain ⟨h1, h2, k, ks, h3⟩ := g.new x hx
      refine ⟨h1, Nat.lt_of_lt_of_le h2 g'.le, k, ks, ?_⟩
      rw [g'.frame _ x h2 (fun e => by omega)]
      exact h3
  nodup := by
    refine List.nodup_append.mpr ⟨g'.nodup, g.nodup, ?_⟩
    rintro x hx y hy rfl
    have h1 := g'.new x hx
    have h2 := g.new x hy
    omega
  reg c hc := g'.reg c (g.reg c hc)

/-! ## The operations -/

theorem on_cur (w : World) (f : S → S) : (w.on f).st w.cur = f (w.st w.cur) := by simp [on_st]
theorem on_other (w : World) (f : S → S) {r : Rd} (h : r ≠ w.cur) : (w.on f).st r = w.st r := by simp [on_st, h]

theorem new_st (w : World) (k : NewKind) (r : Rd) (n : Nat) :
    (w.new k).st r n = if r = w.cur ∧ n = w.next then some ⟨k.kind, [], none⟩ else w.st r n := by
  simp only [World.new, on_st]
  by_cases h : r = w.cur <;> by_cases h' : n = w.next <;> simp [h, h', Store.alloc]

theorem new_wf {w : World} (h : w.WF) (k : NewKind) : (w.new k).WF := by
  intro r n hn
  have hn : w.next + 1 ≤ n := hn
  rw [new_st, ite_eq_right (by omega)]
  exact h r n (by omega)

/-- `before` inserts a new node before the anchor. -/
theorem before_st {w : World} {p a c : Nat} {pre post : List Nat} (h : At w p a pre post) {k : Kind Unit}
    {ks : List Nat} (hc : w.st w.cur c = some ⟨k, ks, none⟩) {kp : Kind Unit} {pp : Option Nat}
    (hp : w.st w.cur p = some ⟨kp, pre ++ a :: post, pp⟩) (hcp : c ≠ p) (r : Rd) (n : Nat) :
    (w.before a c).st r n = if r = w.cur ∧ n = c then some ⟨k, ks, some p⟩
      else if r = w.cur ∧ n = p then some ⟨kp, pre ++ c :: a :: post, pp⟩ else w.st r n := by
  unfold World.before
  by_cases hr : r = w.cur
  · subst hr
    rw [on_cur, h.parent, insert_at hc hp hcp h.a_pre]
    simp
  · rw [on_other _ _ hr]; simp [hr]

/-- `add` creates one node before the anchor. -/
theorem add_grow {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) (k : NewKind) :
    Grow w (w.add k a) p a pre post [w.next] ∧ kc (w.add k a).st w.cur w.next = some (k.kind, []) ∧
      (w.add k a).next = w.next + 1 := by
  obtain ⟨ka, ksa, ea⟩ := h.par
  obtain ⟨kp, pp, ep⟩ := h.kids
  have hpn := h.hp
  have han := h.ha
  have h1 : At (w.new k) p a pre post := by
    refine ⟨new_wf h.wf k, ⟨ka, ksa, ?_⟩, ⟨kp, pp, ?_⟩, Nat.lt_succ_of_lt hpn, Nat.lt_succ_of_lt han, h.ne,
      fun x hx => ⟨Nat.lt_succ_of_lt (h.hpre x hx).1, (h.hpre x hx).2⟩⟩
    · rw [new_st, ite_eq_right (by omega)]; exact ea
    · rw [new_st, ite_eq_right (by omega)]; exact ep
  have hs := before_st (c := w.next) (k := k.kind) (ks := []) h1 (by rw [new_st]; simp [World.new, World.on])
    (kp := kp) (pp := pp) (by rw [new_st, ite_eq_right (by omega)]; exact ep) (by omega)
  have hs' : ∀ r n, (w.add k a).st r n = if r = w.cur ∧ n = w.next then some ⟨k.kind, [], some p⟩
      else if r = w.cur ∧ n = p then some ⟨kp, pre ++ w.next :: a :: post, pp⟩ else w.st r n := by
    intro r n
    have := hs r n
    rw [new_st] at this
    have hc : (w.new k).cur = w.cur := rfl
    rw [hc] at this
    unfold World.add
    rw [this]
    by_cases e : r = w.cur ∧ n = w.next
    · simp [e]
    · simp [e]
  refine ⟨⟨Nat.le_succ _, ?_, rfl, ?_, ?_, ?_, by simp, fun _ h => h⟩, ?_, rfl⟩
  · intro r n hn
    have hn : w.next + 1 ≤ n := hn
    rw [hs', ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h.wf r n (by omega)
  · intro r n hn hne
    rw [hs', ite_eq_right (by omega), ite_eq_right hne]
  · intro k' pp' e
    rw [ep] at e; cases e
    rw [hs', ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]; simp
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _, k.kind, [], by rw [hs']; simp⟩
  · unfold kc; rw [hs']; simp

/-- A new node `e` with a new child after `K`, created by the current renderer. -/
theorem app_st {w : World} {p c : Nat} {k kp : Kind Unit} {ks K : List Nat} {pp : Option Nat}
    (hc : w.st w.cur c = some ⟨k, ks, none⟩) (hp : w.st w.cur p = some ⟨kp, K, pp⟩) (hcp : c ≠ p) (r : Rd) (n : Nat) :
    (w.app p c).st r n = if r = w.cur ∧ n = c then some ⟨k, ks, some p⟩
      else if r = w.cur ∧ n = p then some ⟨kp, K ++ [c], pp⟩ else w.st r n := by
  unfold World.app
  by_cases hr : r = w.cur
  · subst hr
    rw [on_cur, insert_end hc hp hcp]
    simp
  · rw [on_other _ _ hr]; simp [hr]

/-- A new node with a new marker inside: the marker is an anchor in it, and nothing else changed. -/
theorem box_at {w : World} (h : w.WF) (k k' : NewKind) :
    let w' := ((w.new k).new k').app w.next (w.next + 1)
    At w' w.next (w.next + 1) [] [] ∧ Quiet w w' ∧ w'.next = w.next + 2 ∧
      w'.st w.cur w.next = some ⟨k.kind, [w.next + 1], none⟩ ∧
      kc w'.st w.cur (w.next + 1) = some (k'.kind, []) := by
  intro w'
  have hs : ∀ r n, w'.st r n = if r = w.cur ∧ n = w.next + 1 then some ⟨k'.kind, [], some w.next⟩
      else if r = w.cur ∧ n = w.next then some ⟨k.kind, [w.next + 1], none⟩ else w.st r n := by
    intro r n
    have := app_st (w := (w.new k).new k') (p := w.next) (c := w.next + 1) (k := k'.kind) (ks := [])
      (kp := k.kind) (K := []) (pp := none)
      (by rw [new_st]; simp [World.new, World.on]) (by rw [new_st, new_st]; simp [World.new, World.on]) (by omega) r n
    rw [this]
    have hc : ((w.new k).new k').cur = w.cur := rfl
    have hn : (w.new k).next = w.next + 1 := rfl
    rw [hc, new_st, new_st, hn]
    have hc : (w.new k).cur = w.cur := rfl
    rw [hc]
    by_cases e : r = w.cur ∧ n = w.next + 1
    · simp [e]
    · by_cases e' : r = w.cur ∧ n = w.next
      · simp [e']
      · simp [e, e']
  have hwf : w'.WF := by
    intro r n hn
    have hn : w.next + 2 ≤ n := hn
    rw [hs, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h r n (by omega)
  refine ⟨⟨hwf, ⟨k'.kind, [], ?_⟩, ⟨k.kind, none, ?_⟩, ?_, ?_, by omega, by simp⟩,
    ⟨?_, hwf, rfl, ?_, fun _ h => h⟩, rfl, ?_, ?_⟩
  · show w'.st w.cur _ = _; rw [hs]; simp
  · show w'.st w.cur _ = _; rw [hs]; simp
  · show w.next < w.next + 2; omega
  · show w.next + 1 < w.next + 2; omega
  · show w.next ≤ w.next + 2; omega
  · intro r n hn
    rw [hs, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hs]; simp
  · unfold kc; rw [hs]; simp

/-- Inserting a node `e` that is new and complete before the anchor. -/
theorem before_grow {w w' : World} {p a e : Nat} {pre post : List Nat} (h : At w p a pre post) (q : Quiet w w')
    (he : w.next ≤ e) (he' : e < w'.next) {k : Kind Unit} {ks : List Nat} (hc : w'.st w.cur e = some ⟨k, ks, none⟩) :
    Grow w (w'.before a e) p a pre post [e] ∧ ∀ r n, w.next ≤ n → kc (w'.before a e).st r n = kc w'.st r n := by
  obtain ⟨kp, pp, ep⟩ := h.kids
  have hpn := h.hp
  have h1 := (q.grow (a := a) (pre := pre) (post := post) h.hp).at h
  simp only [List.append_nil] at h1
  have hs := before_st (c := e) h1 (by rw [q.cur]; exact hc) (kp := kp) (pp := pp)
    (by rw [q.cur, q.frame _ _ hpn]; exact ep) (by omega)
  rw [q.cur] at hs
  have hle := q.le
  refine ⟨⟨q.le, ?_, q.cur, ?_, ?_, ?_, by simp, q.reg⟩, ?_⟩
  · intro r n hn
    have hn : w'.next ≤ n := hn
    rw [hs, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact q.wf r n hn
  · intro r n hn hne
    rw [hs, ite_eq_right (by omega), ite_eq_right hne]
    exact q.frame r n hn
  · intro k' pp' e'
    rw [ep] at e'; cases e'
    rw [hs, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]; simp
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨he, he', k, ks, by rw [hs]; simp⟩
  · intro r n hn
    unfold kc
    rw [hs]
    by_cases e1 : r = w.cur ∧ n = e
    · obtain ⟨rfl, rfl⟩ := e1; simp [hc]
    · rw [ite_eq_right e1, ite_eq_right (by omega)]

/-- What happens inside a new node `p` is quiet for the nodes before it. -/
theorem Grow.quiet {w w1 w2 : World} {p a : Nat} {pre post L : List Nat} (q : Quiet w w1)
    (g : Grow w1 w2 p a pre post L) (hp : w.next ≤ p) : Quiet w w2 where
  le := Nat.le_trans q.le g.le
  wf := g.wf
  cur := g.cur.trans q.cur
  frame r n hn := by
    rw [g.frame r n (Nat.lt_of_lt_of_le hn q.le) (fun e => by omega), q.frame r n hn]
  reg c hc := g.reg c (q.reg c hc)

theorem foldl_on (p a : Nat) : ∀ (L : List Nat) (w : World),
    let w' := L.foldl (fun w c => w.on (·.insert p c (some a))) w
    w'.st w.cur = L.foldl (fun t c => t.insert p c (some a)) (w.st w.cur) ∧ (∀ r, r ≠ w.cur → w'.st r = w.st r) ∧
      w'.cur = w.cur ∧ w'.next = w.next ∧ w'.reg = w.reg ∧ w'.log = w.log ∧ w'.calls = w.calls ∧ w'.pend = w.pend
  | [], w => ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | c :: L, w => by
    obtain ⟨i1, i2, i3⟩ := foldl_on p a L (w.on (·.insert p c (some a)))
    have hc : (w.on (·.insert p c (some a))).cur = w.cur := rfl
    rw [hc, on_cur] at i1
    exact ⟨i1, fun r hr => (i2 r hr).trans (on_other _ _ hr), i3⟩

/-- `flush` is `insert` of a fragment (`Store.insertX`) in the store of the current renderer. -/
theorem flush_st {w : World} {f a : Nat} {L : List Nat} (hf : w.st w.cur f = some ⟨.fragment, L, none⟩) :
    (w.flush f a).st w.cur = (w.st w.cur).insertX (w.parent a) f (some a) ∧
      (∀ r, r ≠ w.cur → (w.flush f a).st r = w.st r) ∧ (w.flush f a).cur = w.cur ∧ (w.flush f a).next = w.next ∧
      (w.flush f a).reg = w.reg ∧ (w.flush f a).log = w.log ∧ (w.flush f a).calls = w.calls ∧ (w.flush f a).pend = w.pend := by
  have hk : w.kids f = L := by simp [World.kids, hf]
  have := foldl_on (w.parent a) a L w
  unfold World.flush
  rw [hk]
  simp only [Store.insertX, hf]
  exact this

/-- The end marker of a fragment is removed and its children are inserted before the anchor `a`. -/
theorem flush_grow {w w2 : World} {p a f z : Nat} {pre post L : List Nat} (h : At w p a pre post) (q : Quiet w w2)
    (hf : w.next ≤ f) (hz : w.next ≤ z) (hfn : f < w2.next) (hzn : z < w2.next) (hfz : f ≠ z)
    (hfr : w2.st w.cur f = some ⟨.fragment, L ++ [z], none⟩) {kz : Kind Unit}
    (hzr : w2.st w.cur z = some ⟨kz, [], some f⟩) (hL : ∀ x ∈ L, w.next ≤ x ∧ x < w2.next ∧ x ≠ f ∧ x ≠ z ∧
      ∃ k ks, w2.st w.cur x = some ⟨k, ks, some f⟩) (hnd : L.Nodup) :
    let w3 := w2.on (·.remove z)
    let w4 := w3.flush f a
    LogEq w2 w4 ∧ Grow w w4 p a pre post L ∧ ∀ r n, w.next ≤ n → (r ≠ w.cur ∨ n ≠ f) → kc w4.st r n = kc w2.st r n := by
  intro w3 w4
  obtain ⟨kp, pp, ep⟩ := h.kids
  have hpn := h.hp
  have han := h.ha
  have hle := q.le
  have hd := detach_at (st := w2.st w.cur) (c := z) (p := f) (A := L) (B := []) hzr hfr (Ne.symm hfz)
    (fun hm => (hL z hm).2.2.2.1 rfl)
  have hc3 : w3.cur = w.cur := q.cur
  have h3 : w3.st w.cur = (w2.st w.cur).detach z := by
    have := on_cur w2 (·.remove z)
    rw [q.cur] at this
    exact this
  have hpar : w3.parent a = p := by
    obtain ⟨ka, ksa, ea⟩ := h.par
    unfold World.parent
    rw [hc3, h3, hd, ite_eq_right (by omega), ite_eq_right (by omega), q.frame _ _ han, ea]; rfl
  have hfr3 : (w3.st w.cur) f = some ⟨.fragment, L, none⟩ := by
    rw [h3, hd, ite_eq_right hfz, ite_eq_left rfl]; simp
  have hp3 : (w3.st w.cur) p = some ⟨kp, pre ++ a :: post, pp⟩ := by
    rw [h3, hd, ite_eq_right (by omega), ite_eq_right (by omega), q.frame _ _ hpn, ep]
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, _⟩ := flush_st (w := w3) (f := f) (a := a) (L := L) (by rw [hc3]; exact hfr3)
  have hst : w4.st w.cur = L.foldl (fun t ch => t.insert p ch (some a)) (w3.st w.cur) := by
    rw [hc3] at hf1
    refine hf1.trans ?_
    simp only [Store.insertX, hfr3, hpar]
  have hot : ∀ r, r ≠ w.cur → w4.st r = w2.st r := by
    intro r hr
    have e1 : w4.st r = w3.st r := hf2 r (by rw [hc3]; exact hr)
    rw [e1]
    exact on_other w2 _ (by rw [q.cur]; exact hr)
  obtain ⟨i1, i2, i3, i4⟩ := insert_children (p := p) (a := a) (f := f) (post := post) (by omega) L pre (w3.st w.cur)
    hfr3 hp3 h.a_pre (fun hm => by have := (hL a hm).1; omega) (fun hm => by have := (hL p hm).1; omega)
    (fun hm => (hL f hm).2.2.1 rfl) hnd (fun x hx => by
      obtain ⟨_, _, e1, e2, k, ks, e3⟩ := hL x hx
      exact ⟨k, ks, by rw [h3, hd, ite_eq_right e2, ite_eq_right e1]; exact e3⟩)
  rw [← hst] at i1 i2 i3 i4
  have hn4 : w4.next = w2.next := hf4
  refine ⟨⟨hf6, hf7, hf4, hf5⟩, ⟨by rw [hn4]; exact q.le, ?_, hf3.trans hc3, ?_, ?_, ?_, hnd, by rw [hf5]; exact q.reg⟩, ?_⟩
  · intro r n hn
    rw [hn4] at hn
    by_cases hr : r = w.cur
    · subst hr
      rw [i4 n (fun hm => by have := (hL n hm).2.1; omega) (by omega) (by omega), h3, hd, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact q.wf _ n hn
    · rw [hot r hr]; exact q.wf _ n hn
  · intro r n hn hne
    by_cases hr : r = w.cur
    · subst hr
      rw [i4 n (fun hm => by have := (hL n hm).1; omega) (by omega) (fun e => hne ⟨rfl, e⟩), h3, hd, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact q.frame _ n hn
    · rw [hot r hr]; exact q.frame _ n hn
  · intro k' pp' e'
    rw [ep] at e'; cases e'
    exact i1
  · intro x hx
    have := hL x hx
    exact ⟨this.1, by rw [hn4]; exact this.2.1, i2 x hx⟩
  · intro r n hn hne
    by_cases hr : r = w.cur
    · subst hr
      have hnf : n ≠ f := hne.resolve_left (fun h => h rfl)
      show kcs (w4.st w.cur) n = kcs (w2.st w.cur) n
      rw [i3 n hnf (by omega)]
      unfold kcs
      rw [h3, hd]
      by_cases e : n = z
      · subst e; simp [hzr]
      · simp [e, hnf]
    · unfold kc; rw [hot r hr]

/-- Removing the nodes `X` between `pre` and `rest`. -/
theorem drop_st {p : Nat} {pre rest : List Nat} {kp : Kind Unit} {pp : Option Nat} (r : Rd) :
    ∀ (X : List Nat) (w : World), w.cur = r → w.st r p = some ⟨kp, pre ++ (X ++ rest), pp⟩ →
      (∀ x ∈ X, x ≠ p ∧ x ∉ pre ∧ ∃ k ks, w.st r x = some ⟨k, ks, some p⟩) → X.Nodup →
      (w.drop X).st r p = some ⟨kp, pre ++ rest, pp⟩ ∧ (w.drop X).cur = r ∧ (w.drop X).next = w.next ∧
        (w.drop X).reg = w.reg ∧ (w.drop X).log = w.log ∧ (w.drop X).calls = w.calls ∧ (w.drop X).pend = w.pend ∧
        (∀ q n, (q ≠ r ∨ (n ∉ X ∧ n ≠ p)) → (w.drop X).st q n = w.st q n)
  | [], w, hc, hp, _, _ => ⟨by simpa [World.drop] using hp, hc, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | x :: X, w, hc, hp, hX, hn => by
    obtain ⟨h1, h2, k, ks, hx⟩ := hX x List.mem_cons_self
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    have hd := detach_at (st := w.st r) (c := x) (p := p) (A := pre) (B := X ++ rest) (kp := kp) (pp := pp) hx
      (by rw [hp]; simp) h1 h2
    have e1 : (w.on (·.remove x)).st r = (w.st r).detach x := by
      have := on_cur w (·.remove x)
      rw [hc] at this; exact this
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := drop_st (pre := pre) (rest := rest) (kp := kp) (pp := pp) r X (w.on (·.remove x)) hc
      (by rw [e1, hd, ite_eq_right (Ne.symm h1), ite_eq_left rfl])
      (fun y hy => by
        obtain ⟨g1, g2, k', ks', g4⟩ := hX y (List.mem_cons_of_mem _ hy)
        refine ⟨g1, g2, k', ks', ?_⟩
        rw [e1, hd, ite_eq_right (fun e : y = x => hn1 (e ▸ hy)), ite_eq_right g1, g4]) hn2
    refine ⟨i1, i2, i3, i4, i5, i6, i7, ?_⟩
    intro q n hq
    refine (i8 q n (hq.imp id (fun h => ⟨fun e => h.1 (List.mem_cons_of_mem _ e), h.2⟩))).trans ?_
    by_cases hr : q = r
    · subst hr
      have := hq.resolve_left (fun h => h rfl)
      rw [e1, hd, ite_eq_right (fun e : n = x => this.1 (e ▸ List.mem_cons_self)), ite_eq_right this.2]
    · exact congrFun (on_other w _ (by rw [hc]; exact hr)) n

/-- A new node at the end of `b`, as the anchor for content after the children that `b` has. -/
theorem end_at {w : World} (h : w.WF) {b : Nat} {kb : Kind Unit} {K : List Nat} {pp : Option Nat}
    (hb : w.st w.cur b = some ⟨kb, K, pp⟩) (hbn : b < w.next) (hK : ∀ x ∈ K, x < w.next) (k : NewKind) :
    let w' := (w.new k).app b w.next
    At w' b w.next K [] ∧ w'.next = w.next + 1 ∧ w'.st w.cur b = some ⟨kb, K ++ [w.next], pp⟩ ∧
      kc w'.st w.cur w.next = some (k.kind, []) ∧
      ∀ r n, n < w.next → ¬(r = w.cur ∧ n = b) → w'.st r n = w.st r n := by
  intro w'
  have hs : ∀ r n, w'.st r n = if r = w.cur ∧ n = w.next then some ⟨k.kind, [], some b⟩
      else if r = w.cur ∧ n = b then some ⟨kb, K ++ [w.next], pp⟩ else w.st r n := by
    intro r n
    have := app_st (w := w.new k) (p := b) (c := w.next) (k := k.kind) (ks := []) (kp := kb) (K := K) (pp := pp)
      (by rw [new_st]; simp [World.new, World.on]) (by rw [new_st, ite_eq_right (by omega)]; exact hb) (by omega) r n
    rw [this]
    have hc : (w.new k).cur = w.cur := rfl
    rw [hc, new_st]
    by_cases e : r = w.cur ∧ n = w.next
    · simp [e]
    · simp [e]
  refine ⟨⟨?_, ⟨k.kind, [], ?_⟩, ⟨kb, pp, ?_⟩, Nat.lt_succ_of_lt hbn, Nat.lt_succ_self _, by omega,
    fun x hx => ⟨Nat.lt_succ_of_lt (hK x hx), fun e => absurd (hK x hx) (by omega)⟩⟩, rfl, ?_, ?_, ?_⟩
  · intro r n hn
    have hn : w.next + 1 ≤ n := hn
    rw [hs, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h r n (by omega)
  · show w'.st w.cur _ = _; rw [hs]; simp
  · show w'.st w.cur _ = _; rw [hs, ite_eq_right (by omega)]; simp
  · rw [hs, ite_eq_right (by omega)]; simp
  · unfold kc; rw [hs]; simp
  · intro r n hn hne
    rw [hs, ite_eq_right (by omega), ite_eq_right hne]

end SvelteElements.Pkg22CustomRenderers06
