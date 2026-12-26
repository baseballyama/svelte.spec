/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": rendering, updating and destroying content keep the
  invariant of the containers, for every template and every answer of the renderers (`mk_ok`, `upd_ok`, `kill_ok`).

  `Own w p i` says what an instance needs from the world: its nodes have the parents that the instance says, none of them is a
  marker of a crossing except those of its own crossings, and its crossings are registered.
-/
import SvelteElements.Pkg22CustomRenderers08Ops

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-- All nodes that an instance owns, of all its renderers. -/
def nodes : Inst E → List Nat
  | .nil => []
  | .seq a b => nodes a ++ nodes b
  | .text n _ => [n]
  | .elem n m _ k => n :: m :: nodes k
  | .here k => nodes k
  | .cross c k => c.node :: c.start :: c.stop :: nodes k
  | .cond m _ _ _ _ k => m :: nodes k
  | .each m _ _ its => m :: nodes its
  | .item _ a rest => nodes a ++ nodes rest

/-- `n` is a child of `p` and no marker of a crossing. -/
def Top (w : World) (p n : Nat) : Prop := parOf w.st n = some p ∧ Plain w n

/-- The world has the nodes and the crossings of an instance in the node `p`. -/
def Own (w : World) : Nat → Inst E → Prop
  | _, .nil => True
  | p, .seq a b => Own w p a ∧ Own w p b
  | p, .text n _ => Top w p n
  | p, .elem n m _ k => Top w p n ∧ Top w n m ∧ Own w n k
  | p, .here k => Own w p k
  | p, .cross c k => Top w p c.node ∧ c ∈ w.reg c.box ∧ Own w c.box k
  | p, .cond m _ _ _ _ k => Top w p m ∧ Own w p k
  | p, .each m _ _ its => Top w p m ∧ Own w p its
  | p, .item _ a rest => Own w p a ∧ Own w p rest

/-- What the teardown needs: the crossings are registered, and their contents have no markers of crossings at the top. -/
def Wk (w : World) : Inst E → Prop
  | .seq a b => Wk w a ∧ Wk w b
  | .elem _ _ _ k => Wk w k
  | .here k => Wk w k
  | .cross c k => c ∈ w.reg c.box ∧ (∀ x ∈ tops k, Plain w x) ∧ Wk w k
  | .cond _ _ _ _ _ k => Wk w k
  | .each _ _ _ its => Wk w its
  | .item _ a rest => Wk w a ∧ Wk w rest
  | _ => True

section
variable {z : Cfg} {w w1 w2 : World} {D : List Nat} {p : Nat}

theorem tops_nodes : ∀ (i : Inst E), ∀ x ∈ tops i, x ∈ nodes i
  | .nil, x, h => by simp [tops] at h
  | .seq a b, x, h => by
    rcases List.mem_append.mp h with h | h
    · simp [nodes, tops_nodes a x h]
    · simp [nodes, tops_nodes b x h]
  | .text n _, x, h => h
  | .elem n m _ k, x, h => by simp [tops] at h; simp [nodes, h]
  | .here k, x, h => tops_nodes k x h
  | .cross c k, x, h => by simp [tops] at h; simp [nodes, h]
  | .cond m _ _ _ _ k, x, h => by
    rcases List.mem_append.mp h with h | h
    · simp [nodes, tops_nodes k x h]
    · simp at h; simp [nodes, h]
  | .each m _ _ k, x, h => by
    rcases List.mem_append.mp h with h | h
    · simp [nodes, tops_nodes k x h]
    · simp at h; simp [nodes, h]
  | .item _ a b, x, h => by
    rcases List.mem_append.mp h with h | h
    · simp [nodes, tops_nodes a x h]
    · simp [nodes, tops_nodes b x h]

theorem Own.tops : ∀ (i : Inst E) (p : Nat), Own w p i → ∀ x ∈ tops i, Top w p x
  | .nil, _, _, x, h => by simp [Pkg22CustomRenderers08.tops] at h
  | .seq a b, p, o, x, h => (List.mem_append.mp h).elim (o.1.tops a p x) (o.2.tops b p x)
  | .text n _, _, o, x, h => by rw [List.mem_singleton.mp h]; exact o
  | .elem n m _ k, _, o, x, h => by rw [List.mem_singleton.mp h]; exact o.1
  | .here k, p, o, x, h => Own.tops k p o x h
  | .cross c k, _, o, x, h => by rw [List.mem_singleton.mp h]; exact o.1
  | .cond m _ _ _ _ k, p, o, x, h => (List.mem_append.mp h).elim (o.2.tops k p x) fun h => by rw [List.mem_singleton.mp h]; exact o.1
  | .each m _ _ k, p, o, x, h => (List.mem_append.mp h).elim (o.2.tops k p x) fun h => by rw [List.mem_singleton.mp h]; exact o.1
  | .item _ a b, p, o, x, h => (List.mem_append.mp h).elim (o.1.tops a p x) (o.2.tops b p x)

theorem Own.wk : ∀ (i : Inst E) (p : Nat), Own w p i → Wk w i
  | .nil, _, _ => trivial
  | .seq a b, p, o => ⟨o.1.wk a p, o.2.wk b p⟩
  | .text _ _, _, _ => trivial
  | .elem n _ _ k, _, o => o.2.2.wk k n
  | .here k, p, o => Own.wk k p o
  | .cross _ k, _, o => ⟨o.2.1, fun x hx => (o.2.2.tops k _ x hx).2, o.2.2.wk k _⟩
  | .cond _ _ _ _ _ k, p, o => o.2.wk k p
  | .each _ _ _ k, p, o => o.2.wk k p
  | .item _ a b, p, o => ⟨o.1.wk a p, o.2.wk b p⟩

/-- The nodes of an instance exist. -/
theorem Own.lt (h : Inv z w) : ∀ (i : Inst E) (p : Nat), Own w p i → ∀ x ∈ nodes i, x < w.next
  | .nil, _, _, x, hx => by simp [nodes] at hx
  | .seq a b, p, o, x, hx => (List.mem_append.mp hx).elim (o.1.lt h a p x) (o.2.lt h b p x)
  | .text n _, _, o, x, hx => by rw [List.mem_singleton.mp hx]; exact h.tree.lt_next o.1
  | .elem n m _ k, _, o, x, hx => by
    simp only [nodes, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact h.tree.lt_next o.1.1
    · exact h.tree.lt_next o.2.1.1
    · exact o.2.2.lt h k _ x hx
  | .here k, p, o, x, hx => Own.lt h k p o x hx
  | .cross c k, _, o, x, hx => by
    simp only [nodes, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact h.tree.lt_next o.1.1
    · exact h.tree.lt_next (h.mark o.2.1).1
    · exact h.tree.lt_next (h.mark o.2.1).2
    · exact o.2.2.lt h k _ x hx
  | .cond m _ _ _ _ k, p, o, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.tree.lt_next o.1.1
    · exact o.2.lt h k p x hx
  | .each m _ _ k, p, o, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.tree.lt_next o.1.1
    · exact o.2.lt h k p x hx
  | .item _ a b, p, o, x, hx => (List.mem_append.mp hx).elim (o.1.lt h a p x) (o.2.lt h b p x)

theorem Top.keep {n : Nat} (h : Inv z w) (o : Top w p n) (he : Ext w w1 D) (hd : n ∉ D) : Top w1 p n :=
  ⟨by rw [he.par n (h.tree.lt_next o.1) hd]; exact o.1, o.2.keep (h.tree.lt_next o.1) he⟩

theorem Own.keep (h : Inv z w) (he : Ext w w1 D) : ∀ (i : Inst E) (p : Nat), Own w p i → (∀ x ∈ nodes i, x ∉ D) → Own w1 p i
  | .nil, _, _, _ => trivial
  | .seq a b, p, o, hd => ⟨o.1.keep h he a p fun x hx => hd x (by simp [nodes, hx]), o.2.keep h he b p fun x hx => hd x (by simp [nodes, hx])⟩
  | .text n _, _, o, hd => Top.keep h o he (hd n (by simp [nodes]))
  | .elem n m _ k, _, o, hd => ⟨o.1.keep h he (hd n (by simp [nodes])), o.2.1.keep h he (hd m (by simp [nodes])),
      o.2.2.keep h he k _ fun x hx => hd x (by simp [nodes, hx])⟩
  | .here k, p, o, hd => Own.keep h he k p o hd
  | .cross c k, _, o, hd => ⟨o.1.keep h he (hd _ (by simp [nodes])), he.old _ _ o.2.1 (h.tree.lt_next o.1.1) (hd _ (by simp [nodes])),
      o.2.2.keep h he k _ fun x hx => hd x (by simp [nodes, hx])⟩
  | .cond m _ _ _ _ k, p, o, hd => ⟨o.1.keep h he (hd m (by simp [nodes])), o.2.keep h he k p fun x hx => hd x (by simp [nodes, hx])⟩
  | .each m _ _ k, p, o, hd => ⟨o.1.keep h he (hd m (by simp [nodes])), o.2.keep h he k p fun x hx => hd x (by simp [nodes, hx])⟩
  | .item _ a b, p, o, hd => ⟨o.1.keep h he a p fun x hx => hd x (by simp [nodes, hx]), o.2.keep h he b p fun x hx => hd x (by simp [nodes, hx])⟩

theorem Wk.keep (he : Ext w w1 D) : ∀ (i : Inst E), Wk w i → (∀ x ∈ nodes i, x < w.next ∧ x ∉ D) → Wk w1 i
  | .nil, _, _ => trivial
  | .seq a b, o, hd => ⟨o.1.keep he a fun x hx => hd x (by simp [nodes, hx]), o.2.keep he b fun x hx => hd x (by simp [nodes, hx])⟩
  | .text n _, _, _ => trivial
  | .elem n m _ k, o, hd => Wk.keep he k o fun x hx => hd x (by simp [nodes, hx])
  | .here k, o, hd => Wk.keep he k o hd
  | .cross c k, o, hd => by
    have h1 := hd c.node (by simp [nodes])
    exact ⟨he.old _ _ o.1 h1.1 h1.2, fun x hx => (o.2.1 x hx).keep (hd x (by simp [nodes, tops_nodes k x hx])).1 he,
      o.2.2.keep he k fun x hx => hd x (by simp [nodes, hx])⟩
  | .cond m _ _ _ _ k, o, hd => Wk.keep he k o fun x hx => hd x (by simp [nodes, hx])
  | .each m _ _ k, o, hd => Wk.keep he k o fun x hx => hd x (by simp [nodes, hx])
  | .item _ a b, o, hd => ⟨o.1.keep he a fun x hx => hd x (by simp [nodes, hx]), o.2.keep he b fun x hx => hd x (by simp [nodes, hx])⟩

/-! ## Teardown -/

theorem two_ok (a b : Inst E) (iha : ∀ w : World, Inv z w → Wk w a → (nodes a).Nodup → (∀ x ∈ nodes a, x < w.next) → Inv z (fin a w) ∧ Ext w (fin a w) (nodes a))
    (ihb : ∀ w : World, Inv z w → Wk w b → (nodes b).Nodup → (∀ x ∈ nodes b, x < w.next) → Inv z (fin b w) ∧ Ext w (fin b w) (nodes b))
    (w : World) (h : Inv z w) (o : Wk w a ∧ Wk w b) (hn : (nodes a ++ nodes b).Nodup) (hl : ∀ x ∈ nodes a ++ nodes b, x < w.next) :
      Inv z (fin b (fin a w)) ∧ Ext w (fin b (fin a w)) (nodes a ++ nodes b) := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
  obtain ⟨a1, a2⟩ := iha w h o.1 n1 fun x hx => hl x (by simp [hx])
  have hle := a2.le
  obtain ⟨b1, b2⟩ := ihb _ a1 (o.2.keep a2 b fun x hx => ⟨hl x (by simp [hx]), fun h => n3 x h x hx rfl⟩) n2
    fun x hx => by have := hl x (by simp [hx]); omega
  exact ⟨b1, a2.trans b2⟩

theorem fin_ok : ∀ (i : Inst E) (w : World), Inv z w → Wk w i → (nodes i).Nodup → (∀ x ∈ nodes i, x < w.next) →
    Inv z (fin i w) ∧ Ext w (fin i w) (nodes i)
  | .nil, w, h, _, _, _ => ⟨h, .refl w⟩
  | .seq a b, w, h, o, hn, hl => two_ok a b (fin_ok a) (fin_ok b) w h o hn hl
  | .text n _, w, h, _, _, _ => ⟨h, (Ext.refl w).mono (by simp)⟩
  | .elem n m _ k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons] at hn
    have := fin_ok k w h o hn.2.2 fun x hx => hl x (by simp [nodes, hx])
    exact ⟨this.1, this.2.mono fun x hx _ => by simp [nodes, hx]⟩
  | .here k, w, h, o, hn, hl => fin_ok k w h o hn hl
  | .cross c k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨a1, a2⟩ := fin_ok k w h o.2.2 hn.2.2.2 fun x hx => hl x (by simp [nodes, hx])
    have hc := a2.old _ _ o.1 (hl _ (by simp [nodes])) hn.1.2.2
    obtain ⟨b1, b2, b3, b4⟩ := a1.unregister hc
    have hle := a2.le
    obtain ⟨d1, d2, _⟩ := drop_ok (c.start :: (tops k ++ [c.stop])) _ b1 fun x hx => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact b3
      · have := hl x (by simp [nodes, tops_nodes k x hx])
        exact ((o.2.1 x hx).keep this a2).keep (by omega) b2
      · exact b4
    refine ⟨d1, ((a2.trans b2).trans d2).mono fun x hx _ => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [nodes, List.mem_cons]
    rcases hx with (hx | hx) | hx | hx | hx
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [tops_nodes k x hx]
    · simp [hx]
  | .cond m _ _ _ _ k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons] at hn
    have := fin_ok k w h o hn.2 fun x hx => hl x (by simp [nodes, hx])
    exact ⟨this.1, this.2.mono fun x hx _ => by simp [nodes, hx]⟩
  | .each m _ _ k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons] at hn
    have := fin_ok k w h o hn.2 fun x hx => hl x (by simp [nodes, hx])
    exact ⟨this.1, this.2.mono fun x hx _ => by simp [nodes, hx]⟩
  | .item _ a b, w, h, o, hn, hl => two_ok a b (fin_ok a) (fin_ok b) w h o hn hl

/-- **Destroying an instance** keeps the invariant, and only its nodes and crossings go. -/
theorem kill_ok (h : Inv z w) {i : Inst E} (o : Own w p i) (hn : (nodes i).Nodup) : Inv z (kill i w) ∧ Ext w (kill i w) (nodes i) := by
  have hl := o.lt h i p
  obtain ⟨a1, a2, a3⟩ := drop_ok (tops i) w h fun x hx => (o.tops i p x hx).2
  have hw : Wk (w.drop (tops i)) i := by
    have : ∀ (j : Inst E), Wk w j → Wk (w.drop (tops i)) j := by
      intro j
      induction j with
      | nil => exact fun _ => trivial
      | seq a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
      | text => exact fun _ => trivial
      | elem _ _ _ k ih => exact ih
      | here k ih => exact ih
      | cross c k ih => exact fun h => ⟨by rw [a3]; exact h.1, fun x hx b d hd => h.2.1 x hx b d (by rw [a3] at hd; exact hd), ih h.2.2⟩
      | cond _ _ _ _ _ k ih => exact ih
      | each _ _ _ k ih => exact ih
      | item _ a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
    exact this i (o.wk i p)
  have hle := a2.le
  obtain ⟨b1, b2⟩ := fin_ok i _ a1 hw hn fun x hx => by have := hl x hx; omega
  exact ⟨b1, (a2.trans b2).mono fun x hx _ => (List.mem_append.mp hx).elim (tops_nodes i x) id⟩

/-! ## Rendering -/

/-- What the renderers may answer: a container that a renderer names exists before the program runs, and when it is known how the
    containers are nested, it is one of these and inside the container of the crossing around. -/
def Fits (z : Cfg) (P : Answers) : Prop := ∀ n g o b, (P n g o).box = some b → b < z.base ∧ ((z.all ∨ ∃ x, z.K x) → z.K b) ∧
  ∀ b', o = some b' → z.K b' → z.ρ b' < z.ρ b

/-- The containers around the node `p` are not inside the container `o` of the innermost crossing around it. -/
def Around (z : Cfg) (w : World) (o : Option Nat) (p : Nat) : Prop := ∀ b', b' < z.base → z.K b' → Below w.st b' p →
  ∃ b, o = some b ∧ z.K b ∧ z.ρ b' ≤ z.ρ b

/-- The result of rendering or updating content in the node `p`: `N` are the nodes of before that it can use. -/
structure Res (z : Cfg) (w w' : World) (p : Nat) (i : Inst E) (N : List Nat) : Prop where
  inv : Inv z w'
  own : Own w' p i
  nodup : (nodes i).Nodup
  mem : ∀ x ∈ nodes i, x ∈ N ∨ w.next ≤ x
  ext : Ext w w' N

theorem below_old (h : Inv z w) (he : Ext w w1 D) {b a : Nat} (hb : Below w1.st b a) (ha : a < w.next) : Below w.st b a := by
  induction hb with
  | self => exact .self
  | child a q e _ ih =>
    rcases he.pars a ha with e' | e'
    · rw [e'] at e
      exact .child a q e (ih (by have := h.tree.lt _ _ e; omega))
    · rw [e'.2] at e; cases e

theorem Around.keep {o : Option Nat} (h : Inv z w) (ha : Around z w o p) (hp : p < w.next) (he : Ext w w1 D) : Around z w1 o p :=
  fun b' h1 h2 h3 => ha b' h1 h2 (below_old h he h3 hp)

/-- A child of `p` that the runtime created. -/
theorem Around.child {o : Option Nat} {n : Nat} (ha : Around z w o p) (hn : parOf w.st n = some p) (hb : z.base ≤ n) : Around z w o n := by
  intro b' h1 h2 h3
  cases h3 with
  | self => omega
  | child _ q e h3 => rw [hn] at e; cases e; exact ha b' h1 h2 h3

/-- **A new crossing.** -/
theorem cross_ok {P : Answers} (hP : Fits z P) (h : Inv z w) {a : Nat} (ha : parOf w.st a = some p) {o : Option Nat} (hA : Around z w o p) (r g : Rd) (n : Nat) :
    let q := w.cross r g (P n g o) a
    Inv z q.1 ∧ Ext w q.1 [] ∧ Top q.1 p q.2.node ∧ q.2 ∈ q.1.reg q.2.box ∧ parOf q.1.st q.2.stop = some q.2.box ∧
      (w.next ≤ q.2.node ∧ q.2.node < q.2.start ∧ q.2.start < q.2.stop ∧ q.2.stop < q.1.next) ∧ Around z q.1 (some q.2.box) q.2.box := by
  have hpn : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
  -- the node
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := h.add ((P n g o).node.getD (markerKind r)) ha
  -- the call
  have b1 : Inv z ({ w.add ((P n g o).node.getD (markerKind r)) a with calls := w.calls + 1 } : World) :=
    ⟨a1.tree, a1.laid, a1.box, a1.leaf, a1.lt, a1.uniq, a1.boxes, a1.base, a1.one, a1.low, a1.nest, a1.known⟩
  have b2 : Ext w ({ w.add ((P n g o).node.getD (markerKind r)) a with calls := w.calls + 1 } : World) [] := ⟨a2.le, a2.pars, a2.new, a2.old⟩
  unfold World.cross
  dsimp only
  generalize hw1 : ({ w.add ((P n g o).node.getD (markerKind r)) a with calls := w.calls + 1 } : World) = v at b1 b2 ⊢
  have c1 : parOf v.st w.next = some p := by subst hw1; exact a3
  have c2 : v.next = w.next + 1 := by subst hw1; exact a5
  have c3 : v.reg = w.reg := by subst hw1; exact a6
  have c4 : kidsOf v.st w.next = [] := by
    cases e : kidsOf v.st w.next with
    | nil => rfl
    | cons y l =>
      have := (b1.tree.mem y w.next).mpr (by rw [e]; simp)
      subst hw1; exact absurd this (a7 y)
  have c5 : v.calls = w.calls + 1 := by subst hw1; rfl
  have hnode : ∀ b, ∀ c ∈ v.reg b, c.node ≠ w.next := fun b c hc => by rw [c3] at hc; have := h.lt b c hc; omega
  -- the container
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d0⟩ : Inv z (v.box (P n g o)).2 ∧ Ext v (v.box (P n g o)).2 [] ∧ (v.box (P n g o)).2.reg = v.reg ∧
      (v.box (P n g o)).1 < (v.box (P n g o)).2.next ∧ v.next ≤ (v.box (P n g o)).2.next ∧ (v.box (P n g o)).1 ≠ w.next ∧
      (z.base ≤ (v.box (P n g o)).1 → w.reg (v.box (P n g o)).1 = [] ∧ parOf (v.box (P n g o)).2.st (v.box (P n g o)).1 = none) ∧
      ∀ q, kidsOf (v.box (P n g o)).2.st q = kidsOf v.st q := by
    unfold World.box
    cases hb : (P n g o).box with
    | some b =>
      have := (hP n g o b hb).1; have := h.base
      exact ⟨b1, .refl v, rfl, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega, fun h => by dsimp only at h; omega, fun _ => rfl⟩
    | none =>
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := b1.new .fragment
      refine ⟨n1, n2, rfl, by dsimp only; rw [n4]; omega, by dsimp only; rw [n4]; omega, by dsimp only; omega, fun _ => ⟨?_, ?_⟩, n6⟩
      · dsimp only
        cases e : w.reg v.next with
        | nil => rfl
        | cons c l =>
          have := h.mark (show c ∈ w.reg v.next by rw [e]; simp)
          have h1 := h.tree.lt _ _ this.1; have h2 := h.tree.lt_next this.1; omega
      · dsimp only; rw [n3]
        cases e : parOf v.st v.next with
        | none => rfl
        | some q => have := b1.tree.lt_next e; omega
  have d8 : ∀ b, (P n g o).box = some b → (v.box (P n g o)).1 = b := fun b hb => by unfold World.box; rw [hb]
  have d9 : (v.box (P n g o)).1 < z.base → (P n g o).box = some (v.box (P n g o)).1 := fun hb => by
    unfold World.box at hb ⊢
    cases e : (P n g o).box with
    | some b => rfl
    | none => rw [e] at hb; dsimp only at hb; have := h.base; omega
  generalize hb : (v.box (P n g o)).1 = b at d4 d6 d7 d8 d9 ⊢
  generalize (v.box (P n g o)).2 = u at d0 d1 d2 d3 d4 d5 d7 ⊢
  have hnb : ∀ q, ∀ c ∈ u.reg q, c.node ≠ b := fun q c hc e => by
    rw [d3, c3] at hc
    have h1 := h.lt q c hc
    have h2 := (d7 (by omega)).1
    have h3 := h.leaf q c hc
    -- a container of a renderer is older, and a new one is newer
    have h4 : c.node < z.base ∨ v.next ≤ c.node := by
      by_cases hz : b < z.base
      · exact .inl (by omega)
      · right
        have := d8
        unfold World.box at hb
        cases e2 : (P n g o).box with
        | some b' => have := (hP n g o b' e2).1; have := d8 b' e2; omega
        | none => rw [e2] at hb; dsimp only at hb; omega
    omega
  -- the markers
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := d1.append (markerKind g) d4 hnb
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := e1.append (markerKind g) (p := b) (by rw [e5]; omega) (by rw [e6]; exact hnb)
  rw [e5] at f1 f2 f3 f4 f5 f6 f7
  generalize (u.new (markerKind g)).app b u.next = v2 at e1 e2 e3 e4 e5 e6 e7 e8 e9 f1 f2 f3 f4 f5 f6 f7 f8 f9 ⊢
  generalize (v2.new (markerKind g)).app b (u.next + 1) = v3 at f1 f2 f3 f4 f5 f6 f7 f8 f9 ⊢
  have x1 : Ext w v3 [] := ((b2.trans d2).trans e2).trans f2
  have hreg : v3.reg = w.reg := by rw [f6, e6, d3, c3]
  have hnp : parOf v3.st w.next = some p := by
    have := ((d2.trans e2).trans f2).par w.next (by omega) (by simp)
    rw [this]; exact c1
  have hbp : z.base ≤ b → parOf v3.st b = none := fun hz => by
    rw [(e2.trans f2).par b d4 (by simp)]; exact (d7 hz).2
  have hh := h.base
  have hreg1 := f1.register (c := ⟨r, g, w.next, b, u.next, u.next + 1⟩) (L := kidsOf u.st b) (e4.keep (by omega) f2) f4 (by dsimp only; omega)
    (by dsimp only; rw [f7, ite_eq_left rfl, e7, ite_eq_left rfl]; simp)
    (by dsimp only; rw [f7, ite_eq_right (Ne.symm d6), e7, ite_eq_right (Ne.symm d6), d0, c4])
    (by dsimp only; rw [f5]; omega) (fun q d hd => by rw [hreg] at hd; have := h.lt q d hd; dsimp only; omega)
    (fun hz => by rw [hreg]; exact (d7 hz).1)
    (fun hz hK b' h1 h2 h3 => by
      dsimp only at hz hK h3 ⊢
      cases h3 with
      | self => omega
      | child _ q e h3 =>
        rw [hnp] at e; cases e
        obtain ⟨b0, g1, g2, g3⟩ := hA b' h1 h2 (below_old h x1 h3 hpn)
        have := (hP n g o b (d9 hz)).2.2 b0 g1 g2
        omega)
    (by
      dsimp only
      by_cases hz : b < z.base
      · exact .inl ⟨hz, (hP n g o b (d9 hz)).2.1⟩
      · exact .inr ⟨by omega, hbp (by omega)⟩)
  have x2 : Ext w (v3.register ⟨r, g, w.next, b, u.next, u.next + 1⟩) [] := by
    refine ⟨x1.le, x1.pars, fun q d hd => ?_, fun q d hd h1 h2 => ?_⟩
    · have hd : d ∈ if q = b then v3.reg q ++ [⟨r, g, w.next, b, u.next, u.next + 1⟩] else v3.reg q := hd
      split at hd
      · rcases List.mem_append.mp hd with hd | hd
        · exact x1.new q d hd
        · rw [List.mem_singleton.mp hd]; exact .inr ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact x1.new q d hd
    · show d ∈ if q = b then v3.reg q ++ [⟨r, g, w.next, b, u.next, u.next + 1⟩] else v3.reg q
      have := x1.old q d hd h1 h2
      split
      · exact List.mem_append_left _ this
      · exact this
  refine ⟨hreg1, x2, ⟨hnp, fun q d hd => ?_⟩, ?_, f3, ⟨Nat.le_refl _, by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), ?_⟩, fun b' h1 h2 h3 => ?_⟩
  · have hd : d ∈ if q = b then v3.reg q ++ [⟨r, g, w.next, b, u.next, u.next + 1⟩] else v3.reg q := hd
    have key : d ∈ v3.reg q ∨ d = ⟨r, g, w.next, b, u.next, u.next + 1⟩ := by
      split at hd
      · rcases List.mem_append.mp hd with hd | hd
        · exact .inl hd
        · exact .inr (List.mem_singleton.mp hd)
      · exact .inl hd
    rcases key with hd | rfl
    · rw [hreg] at hd
      have := h.tree.lt_next (h.mark hd).1; have := h.tree.lt_next (h.mark hd).2
      first | omega | (dsimp only; omega)
    · first | omega | (dsimp only; omega)
  · show _ ∈ if b = b then v3.reg b ++ [_] else v3.reg b
    rw [ite_eq_left rfl]; simp
  · show u.next + 1 < v3.next
    rw [f5]; exact Nat.lt_succ_self _
  · have h3 : Below v3.st b' b := h3
    by_cases hz : b < z.base
    · have hK := (hP n g o b (d9 hz)).2.1 (.inr ⟨b', h2⟩)
      have := f1.nest b hz hK b' h1 h2 h3
      exact ⟨b, rfl, hK, by rw [this]; exact Nat.le_refl _⟩
    · cases h3 with
      | self => omega
      | child _ q e h3 => rw [hbp (by omega)] at e; cases e

theorem Res.top {w' : World} {k : Inst E} {N : List Nat} {m : Nat} (h : Res z w1 w' p k N) (hi : Inv z w1) (ht : Top w1 p m) (hm : m ∉ N) :
    Top w' p m ∧ m ∉ nodes k :=
  ⟨ht.keep hi h.ext hm, fun hk => (h.mem m hk).elim hm fun e => by have := hi.tree.lt_next ht.1; omega⟩

/-- Two results in the same node, one after the other. -/
theorem Res.pair {i j : Inst E} {N M : List Nat} (h1 : Res z w w1 p i N) (h2 : Res z w1 w2 p j M) (hM : ∀ x ∈ M, x < w.next ∧ x ∉ N) :
    Inv z w2 ∧ (Own w2 p i ∧ Own w2 p j) ∧ (nodes i ++ nodes j).Nodup ∧ (∀ x ∈ nodes i ++ nodes j, x ∈ N ++ M ∨ w.next ≤ x) ∧ Ext w w2 (N ++ M) := by
  have hle := h1.ext.le
  refine ⟨h2.inv, ⟨h1.own.keep h1.inv h2.ext i p fun x hx hm => ?_, h2.own⟩, ?_, fun x hx => ?_, h1.ext.trans h2.ext⟩
  · have := hM x hm
    rcases h1.mem x hx with h | h
    · exact this.2 h
    · omega
  · refine List.nodup_append.mpr ⟨h1.nodup, h2.nodup, fun x hx y hy e => ?_⟩
    subst e
    have hl := h1.own.lt h1.inv i p x hx
    rcases h2.mem x hy with h | h
    · have := hM x h
      rcases h1.mem x hx with h' | h'
      · exact this.2 h'
      · omega
    · omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact (h1.mem x hx).imp_left fun h => List.mem_append_left _ h
    · rcases h2.mem x hx with h | h
      · exact .inl (List.mem_append_right _ h)
      · right; omega

/-! ## Items -/

theorem nodes_ofL (a b : List (String × Inst E)) : nodes (ofL (a ++ b)) = nodes (ofL a) ++ nodes (ofL b) := by
  induction a with
  | nil => rfl
  | cons x a ih => obtain ⟨k, i⟩ := x; simp [ofL, nodes, ih]

theorem own_ofL (a b : List (String × Inst E)) : Own w p (ofL (a ++ b)) ↔ Own w p (ofL a) ∧ Own w p (ofL b) := by
  induction a with
  | nil => simp [ofL, Own]
  | cons x a ih => obtain ⟨k, i⟩ := x; simp [ofL, Own, ih, and_assoc]

theorem pull_eq (key : String) : ∀ (l : List (String × Inst E)) (a : Inst E) (l' : List (String × Inst E)), pull key l = some (a, l') →
    ∃ A B, l = A ++ (key, a) :: B ∧ l' = A ++ B
  | [], _, _, h => by cases h
  | (k, b) :: l, a, l', h => by
    unfold pull at h
    by_cases e : k = key
    · rw [ite_eq_left e] at h; cases h; exact ⟨[], l, by simp [e], rfl⟩
    · rw [ite_eq_right e] at h
      cases h2 : pull key l with
      | none => rw [h2] at h; cases h
      | some x =>
        obtain ⟨a', l2⟩ := x
        rw [h2] at h; cases h
        obtain ⟨A, B, rfl, rfl⟩ := pull_eq key l _ _ h2
        exact ⟨(k, b) :: A, B, rfl, rfl⟩

theorem arr_ok {go : E → World → World × Inst E} {m : Nat} {o : Option Nat}
    (hgo : ∀ σ w, Inv z w → parOf w.st m = some p → Around z w o p → Res z w (go σ w).1 p (go σ w).2 []) :
    ∀ (l : List (String × E)) (rem done : List (String × Inst E)) (w : World), Inv z w → parOf w.st m = some p → Around z w o p →
      Own w p (ofL (done ++ rem)) → (nodes (ofL (done ++ rem))).Nodup →
        Res z w (arr go m l rem done w).1 p (ofL (arr go m l rem done w).2) (nodes (ofL (done ++ rem)))  ∧ Ext w (arr go m l rem done w).1 []
  | [], rem, done, w, h, _, _, hO, hn => ⟨⟨h, hO, hn, fun x hx => .inl hx, (Ext.refl w).mono (by simp)⟩, .refl w⟩
  | (key, σ) :: l, rem, done, w, h, hm, hA, hO, hn => by
    have hp : p < w.next := by have := h.tree.lt _ _ hm; have := h.tree.lt_next hm; omega
    unfold arr
    cases e : pull key rem with
    | some x =>
      obtain ⟨a, rem'⟩ := x
      obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem a _ e
      dsimp only
      have hoa : Own w p a ∧ Own w p (ofL ((done ++ [(key, a)]) ++ (A ++ B))) := by
        simp only [own_ofL, ofL, Own] at hO ⊢; exact ⟨hO.2.2.1, ⟨hO.1, hO.2.2.1, trivial⟩, hO.2.1, hO.2.2.2⟩
      have hpm : (nodes (ofL ((done ++ [(key, a)]) ++ (A ++ B)))).Perm (nodes (ofL (done ++ (A ++ (key, a) :: B)))) := by
        rw [List.perm_iff_count]; intro n
        simp only [nodes_ofL, ofL, nodes, List.count_append, List.append_nil]; omega
      obtain ⟨m1, m2⟩ := moves_ok (tops a) w h hm fun x hx => ⟨(hoa.1.tops a p x hx).2, (hoa.1.tops a p x hx).1⟩
      have ih := arr_ok hgo l (A ++ B) (done ++ [(key, a)]) _ m1 (by rw [m2.par m (h.tree.lt_next hm) (by simp)]; exact hm)
        (hA.keep h hp m2) (hoa.2.keep h m2 _ p (by simp)) (hpm.nodup_iff.mpr hn)
      have hE := m2.trans ih.2
      refine ⟨⟨ih.1.inv, ih.1.own, ih.1.nodup, fun x hx => ?_, hE.mono (by simp)⟩, hE⟩
      have := m2.le
      exact (ih.1.mem x hx).imp hpm.mem_iff.mp (by omega)
    | none =>
      dsimp only
      have g := hgo σ w h hm hA
      have hO' := hO.keep h g.ext _ p (by simp)
      have hl := hO.lt h _ p
      have hle := g.ext.le
      have hpm : (nodes (ofL ((done ++ [(key, (go σ w).2)]) ++ rem))).Perm (nodes (go σ w).2 ++ nodes (ofL (done ++ rem))) := by
        rw [List.perm_iff_count]; intro n
        simp only [nodes_ofL, ofL, nodes, List.count_append, List.append_nil]; omega
      have ih := arr_ok hgo l rem (done ++ [(key, (go σ w).2)]) _ g.inv (by rw [g.ext.par m (h.tree.lt_next hm) (by simp)]; exact hm)
        (hA.keep h hp g.ext) (by simp only [own_ofL, ofL, Own] at hO' ⊢; exact ⟨⟨hO'.1, g.own, trivial⟩, hO'.2⟩)
        (hpm.nodup_iff.mpr (List.nodup_append.mpr ⟨g.nodup, hn, fun x hx y hy e => by
          subst e; have := hl x hy
          rcases g.mem x hx with h | h
          · cases h
          · omega⟩))
      have hE := g.ext.trans ih.2
      refine ⟨⟨ih.1.inv, ih.1.own, ih.1.nodup, fun x hx => ?_, hE.mono (by simp)⟩, hE⟩
      rcases ih.1.mem x hx with h' | h'
      · rcases List.mem_append.mp (hpm.mem_iff.mp h') with h' | h'
        · exact .inr ((g.mem x h').resolve_left (by simp))
        · exact .inl h'
      · right; omega

/-! ## Rendering and updating -/

/-- **Rendering** before the anchor `a`, a child of `p`, keeps the invariant. -/
theorem mk_ok {P : Answers} (hP : Fits z P) (t : Tm E) : ∀ (r : Rd) (o : Option Nat) (σ : E) (a : Nat) (w : World) (p : Nat), Inv z w →
    parOf w.st a = some p → Around z w o p → Res z w (mk P t r o σ a w).1 p (mk P t r o σ a w).2 [] := by
  induction t with
  | nil => intro r o σ a w p h _ _; exact ⟨h, trivial, .nil, by simp [mk, nodes], .refl w⟩
  | seq x y ihx ihy =>
    intro r o σ a w p h ha hA
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    have h1 := ihx r o σ a w p h ha hA
    have h2 := ihy r o σ a _ p h1.inv (by rw [h1.ext.par a (h.tree.lt_next ha) (by simp)]; exact ha) (hA.keep h hp h1.ext)
    obtain ⟨c1, c2, c3, c4, c5⟩ := Res.pair h1 h2 (by simp)
    exact ⟨c1, c2, c3, c4, c5⟩
  | text e =>
    intro r o σ a w p h ha _
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := h.add (.text (e σ)) ha
    exact ⟨a1, ⟨a3, a4⟩, by simp [mk, nodes], fun x hx => by simp [mk, nodes] at hx; exact .inr (by omega), a2⟩
  | elem name k ih =>
    intro r o σ a w p h ha hA
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, _, _⟩ := h.add (.element name) ha
    have hn : ∀ b, ∀ c ∈ (w.add (.element name) a).reg b, c.node ≠ w.next := fun b c hc => by rw [a6] at hc; have := h.lt b c hc; omega
    obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _⟩ := a1.append cm (p := w.next) (by omega) hn
    unfold mk
    dsimp only
    rw [a5] at b1 b2 b3 b4 b5 b6
    generalize ((w.add (.element name) a).new cm).app w.next (w.next + 1) = v at b1 b2 b3 b4 b5 b6 ⊢
    have hx := a2.trans b2
    have hpn : parOf v.st w.next = some p := by rw [b2.par w.next (by omega) (by simp)]; exact a3
    have g := ih r o σ (w.next + 1) v w.next b1 b3 ((hA.keep h hp hx).child hpn h.base)
    have t2 := g.top b1 ⟨b3, b4⟩ (by simp)
    have t1 : Top (mk P k r o σ (w.next + 1) v).1 p w.next := Top.keep b1 ⟨hpn, a4.keep (by omega) b2⟩ g.ext (by simp)
    have hn : w.next ∉ nodes (mk P k r o σ (w.next + 1) v).2 := fun hm => (g.mem _ hm).elim (by simp) (by omega)
    refine ⟨g.inv, ⟨t1, t2.1, g.own⟩, ?_, fun x hx => ?_, hx.trans g.ext⟩
    · simp only [nodes, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by omega, hn⟩, t2.2, g.nodup⟩
    · simp only [nodes, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact .inr (Nat.le_refl _)
      · right; omega
      · exact (g.mem x hx).imp_right (by omega)
  | place g k ih =>
    intro r o σ a w p h ha hA
    unfold mk
    split
    · have q := ih r o σ a w p h ha hA
      exact ⟨q.inv, q.own, q.nodup, q.mem, q.ext⟩
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cross_ok hP h ha hA r g w.calls
      dsimp only at c1 c2 c3 c4 c5 c6 c7 ⊢
      generalize w.cross r g (P w.calls g o) a = q at c1 c2 c3 c4 c5 c6 c7 ⊢
      have q2 := ih g (some q.2.box) σ q.2.stop q.1 q.2.box c1 c5 c7
      have hge : ∀ x ∈ nodes (mk P k g (some q.2.box) σ q.2.stop q.1).2, q.1.next ≤ x := fun x hx => (q2.mem x hx).resolve_left (by simp)
      refine ⟨q2.inv, ⟨c3.keep c1 q2.ext (by simp), q2.ext.old _ _ c4 (by omega) (by simp), q2.own⟩, ?_, fun x hx => ?_, c2.trans q2.ext⟩
      · simp only [nodes, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨by omega, by omega, fun hm => ?_⟩, ⟨by omega, fun hm => ?_⟩, fun hm => ?_, q2.nodup⟩ <;> (have := hge _ hm; omega)
      · simp only [nodes, List.mem_cons] at hx
        have := c2.le
        rcases hx with rfl | rfl | rfl | hx
        · right; omega
        · right; omega
        · right; omega
        · have := hge x hx; right; omega
  | cond c x y ihx ihy =>
    intro r o σ a w p h ha hA
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, _, _⟩ := h.add cm ha
    unfold mk
    dsimp only
    have g : Res z (w.add cm a) (if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)).1 p
        (if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)).2 [] := by
      split
      · exact ihx r o σ w.next _ p a1 a3 (hA.keep h hp a2)
      · exact ihy r o σ w.next _ p a1 a3 (hA.keep h hp a2)
    generalize (if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)) = q at g ⊢
    obtain ⟨t1, t2⟩ := g.top a1 ⟨a3, a4⟩ (by simp)
    refine ⟨g.inv, ⟨t1, g.own⟩, List.nodup_cons.mpr ⟨t2, g.nodup⟩, fun x hx => ?_, a2.trans g.ext⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (Nat.le_refl _)
    · exact (g.mem x hx).imp_right (by omega)
  | each items k ih =>
    intro r o σ a w p h ha hA
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, _, _⟩ := h.add cm ha
    unfold mk
    dsimp only
    obtain ⟨g, g'⟩ := arr_ok (o := o) (go := fun σ w' => mk P k r o σ w.next w') (m := w.next) (fun σ w' h' hm hA' => ih r o σ w.next w' p h' hm hA')
      (items σ) [] [] _ a1 a3 (hA.keep h hp a2) trivial .nil
    generalize arr (fun σ w' => mk P k r o σ w.next w') w.next (items σ) [] [] (w.add cm a) = q at g g' ⊢
    obtain ⟨t1, t2⟩ := g.top a1 ⟨a3, a4⟩ (by simp [ofL, nodes])
    refine ⟨g.inv, ⟨t1, g.own⟩, List.nodup_cons.mpr ⟨t2, g.nodup⟩, fun x hx => ?_, a2.trans g'⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (Nat.le_refl _)
    · exact (g.mem x hx).imp (by simp [ofL, nodes]) (by omega)

/-- The container of a crossing has no container around it that is not known. -/
theorem Inv.around (h : Inv z w) {b : Nat} {c : Cr} (hc : c ∈ w.reg b) : Around z w (some b) b := by
  intro b' h1 h2 h3
  rcases h.known b c hc with hk | hk
  · have hK := hk.2 (.inr ⟨b', h2⟩)
    have := h.nest b hk.1 hK b' h1 h2 h3
    exact ⟨b, rfl, hK, by rw [this]; exact Nat.le_refl _⟩
  · cases h3 with
    | self => omega
    | child _ q e h3 => rw [hk.2] at e; cases e

/-- **Updating** content in the node `p` keeps the invariant. -/
theorem upd_both {P : Answers} (hP : Fits z P) (i : Inst E) :
    (∀ (r : Rd) (o : Option Nat) (σ : E) (w : World) (p : Nat), Inv z w → Own w p i → (nodes i).Nodup → (∀ x ∈ nodes i, z.base ≤ x) → p < w.next → Around z w o p →
      Res z w (upd P i r o σ w).1 p (upd P i r o σ w).2 (nodes i)) ∧
    ∀ (r : Rd) (o : Option Nat) (l : List (String × E)) (w : World) (p : Nat), Inv z w → Own w p i → (nodes i).Nodup → (∀ x ∈ nodes i, z.base ≤ x) → p < w.next →
      Around z w o p → Res z w (updIts P i r o l w).1 p (ofL (updIts P i r o l w).2) (nodes i) := by
  have none_ : ∀ (w : World) (p : Nat) (N : List Nat), Inv z w → Res z w w p (ofL ([] : List (String × Inst E))) N := fun w p N h =>
    ⟨h, trivial, .nil, by simp [ofL, nodes], (Ext.refl w).mono (by simp)⟩
  induction i with
  | nil => exact ⟨fun r o σ w p h _ _ _ _ _ => none_ w p _ h, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
  | seq a b iha ihb =>
    refine ⟨fun r o σ w p h hO hn hb hp hA => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    have hl := hO.lt h _ p
    have h1 := iha.1 r o σ w p h hO.1 n1 (fun x hx => hb x (by simp [nodes, hx])) hp hA
    have hle := h1.ext.le
    have h2 := ihb.1 r o σ _ p h1.inv (hO.2.keep h h1.ext b p fun x hx h => n3 x h x hx rfl) n2 (fun x hx => hb x (by simp [nodes, hx])) (by omega) (hA.keep h hp h1.ext)
    obtain ⟨c1, c2, c3, c4, c5⟩ := Res.pair h1 h2 (fun x hx => ⟨hl x (by simp [nodes, hx]), fun h => n3 x h x hx rfl⟩)
    exact ⟨c1, c2, c3, c4, c5⟩
  | text n e =>
    refine ⟨fun r o σ w p h hO hn _ _ _ => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    obtain ⟨a1, a2⟩ := h.setText n (e σ)
    exact ⟨a1, Top.keep h hO a2 (by simp), hn, fun x hx => .inl hx, a2.mono (by simp)⟩
  | elem n m name k ih =>
    refine ⟨fun r o σ w p h hO hn hb hp hA => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or] at hn
    have hl := hO.lt h _ p
    have g := ih.1 r o σ w n h hO.2.2 hn.2.2 (fun x hx => hb x (by simp [nodes, hx])) (hl n (by simp [nodes])) (hA.child hO.1.1 (hb n (by simp [nodes])))
    obtain ⟨t1, t2⟩ := g.top h hO.2.1 hn.2.1
    have t3 : n ∉ nodes (upd P k r o σ w).2 := fun hm => (g.mem n hm).elim hn.1.2 fun e => by have := hl n (by simp [nodes]); omega
    refine ⟨g.inv, ⟨hO.1.keep h g.ext hn.1.2, t1, g.own⟩, ?_, fun x hx => ?_, g.ext.mono fun x hx _ => by simp [nodes, hx]⟩
    · simp only [upd, nodes, List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨hn.1.1, t3⟩, t2, g.nodup⟩
    · simp only [upd, nodes, List.mem_cons] at hx ⊢
      rcases hx with hx | hx | hx
      · exact .inl (.inl hx)
      · exact .inl (.inr (.inl hx))
      · exact (g.mem x hx).imp_left fun h => .inr (.inr h)
  | here k ih =>
    refine ⟨fun r o σ w p h hO hn hb hp hA => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    have g := ih.1 r o σ w p h hO hn hb hp hA
    exact ⟨g.inv, g.own, g.nodup, g.mem, g.ext⟩
  | cross c k ih =>
    refine ⟨fun r o σ w p h hO hn hb hp hA => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or] at hn
    have hl := hO.lt h _ p
    have hbx : c.box < w.next := by have := h.tree.lt _ _ (h.mark hO.2.1).1; have := h.tree.lt_next (h.mark hO.2.1).1; omega
    have g := ih.1 c.guest (some c.box) σ w c.box h hO.2.2 hn.2.2.2 (fun x hx => hb x (by simp [nodes, hx])) hbx (h.around hO.2.1)
    have t : ∀ y, y ∈ [c.node, c.start, c.stop] → y ∉ nodes k → y ∉ nodes (upd P k c.guest (some c.box) σ w).2 := fun y hy hk hm =>
      (g.mem y hm).elim hk fun e => by have := hl y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; simp only [nodes, List.mem_cons]; rcases hy with h | h | h <;> simp [h]); omega
    refine ⟨g.inv, ⟨hO.1.keep h g.ext hn.1.2.2, g.ext.old _ _ hO.2.1 (hl _ (by simp [nodes])) hn.1.2.2, g.own⟩, ?_, fun x hx => ?_, g.ext.mono fun x hx _ => by simp [nodes, hx]⟩
    · simp only [upd, nodes, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hn.1.1, hn.1.2.1, t _ (by simp) hn.1.2.2⟩, ⟨hn.2.1.1, t _ (by simp) hn.2.1.2⟩, t _ (by simp) hn.2.2.1, g.nodup⟩
    · simp only [upd, nodes, List.mem_cons] at hx ⊢
      rcases hx with hx | hx | hx | hx
      · exact .inl (.inl hx)
      · exact .inl (.inr (.inl hx))
      · exact .inl (.inr (.inr (.inl hx)))
      · exact (g.mem x hx).imp_left fun h => .inr (.inr (.inr h))
  | cond m b c x y k ih =>
    refine ⟨fun r o σ w p h hO hn hb hp hA => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    unfold upd
    split
    · have g := ih.1 r o σ w p h hO.2 n2 (fun x hx => hb x (by simp [nodes, hx])) hp hA
      obtain ⟨t1, t2⟩ := g.top h hO.1 n1
      refine ⟨g.inv, ⟨t1, g.own⟩, List.nodup_cons.mpr ⟨t2, g.nodup⟩, fun x hx => ?_, g.ext.mono fun x hx _ => by simp [nodes, hx]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (by simp [nodes])
      · exact (g.mem x hx).imp_left fun h => by simp [nodes, h]
    · obtain ⟨k1, k2⟩ := kill_ok h hO.2 n2
      have hm := hO.1.keep h k2 n1
      have g := mk_ok hP (if c σ then x else y) r o σ m _ p k1 hm.1 (hA.keep h hp k2)
      obtain ⟨t1, t2⟩ := g.top k1 hm (by simp)
      have hle := k2.le
      refine ⟨g.inv, ⟨t1, g.own⟩, List.nodup_cons.mpr ⟨t2, g.nodup⟩, fun x hx => ?_, (k2.trans g.ext).mono fun x hx _ => by simp at hx; simp [nodes, hx]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (by simp [nodes])
      · have := (g.mem x hx).resolve_left (by simp); right; omega
  | each m items t its ih =>
    refine ⟨fun r o σ w p h hO hn hb hp hA => ?_, fun r o l w p h _ _ _ _ _ => none_ w p _ h⟩
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have u := ih.2 r o (items σ) w p h hO.2 n2 (fun x hx => hb x (by simp [nodes, hx])) hp hA
    obtain ⟨t1, t2⟩ := u.top h hO.1 n1
    have hle := u.ext.le
    obtain ⟨g, g'⟩ := arr_ok (o := o) (go := fun σ w => mk P t r o σ m w) (m := m) (fun σ w' h' hm hA' => mk_ok hP t r o σ m w' p h' hm hA')
      (items σ) (updIts P its r o (items σ) w).2 [] _ u.inv t1.1 (hA.keep h hp u.ext) u.own u.nodup
    unfold upd
    dsimp only
    have t3 := t1.keep u.inv g' (by simp)
    refine ⟨g.inv, ⟨t3, g.own⟩, List.nodup_cons.mpr ⟨fun hm => ?_, g.nodup⟩, fun x hx => ?_, (u.ext.trans g').mono fun x hx _ => by simp at hx; simp [nodes, hx]⟩
    · rcases g.mem m hm with h' | h'
      · exact t2 h'
      · have := u.inv.tree.lt_next t1.1; omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (by simp [nodes])
      · rcases g.mem x hx with h' | h'
        · exact (u.mem x h').imp_left fun h => by simp [nodes, h]
        · right; omega
  | item key a rest iha ihr =>
    refine ⟨fun r o σ w p h hO hn _ _ _ => ⟨h, hO, hn, fun x hx => .inl hx, (Ext.refl w).mono (by simp)⟩, fun r o l w p h hO hn hb hp hA => ?_⟩
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    have hl := hO.lt h _ p
    unfold updIts
    cases e : l.lookup key with
    | none =>
      dsimp only
      obtain ⟨k1, k2⟩ := kill_ok h hO.1 n1
      have hle := k2.le
      have g := ihr.2 r o l _ p k1 (hO.2.keep h k2 rest p fun x hx h => n3 x h x hx rfl) n2 (fun x hx => hb x (by simp [nodes, hx])) (by omega) (hA.keep h hp k2)
      refine ⟨g.inv, g.own, g.nodup, fun x hx => ?_, k2.trans g.ext⟩
      rcases g.mem x hx with h' | h'
      · exact .inl (by simp [nodes, h'])
      · right; omega
    | some σ =>
      dsimp only
      have h1 := iha.1 r o σ w p h hO.1 n1 (fun x hx => hb x (by simp [nodes, hx])) hp hA
      have hle := h1.ext.le
      have h2 := ihr.2 r o l _ p h1.inv (hO.2.keep h h1.ext rest p fun x hx h => n3 x h x hx rfl) n2 (fun x hx => hb x (by simp [nodes, hx])) (by omega) (hA.keep h hp h1.ext)
      obtain ⟨c1, c2, c3, c4, c5⟩ := Res.pair h1 h2 (fun x hx => ⟨hl x (by simp [nodes, hx]), fun h => n3 x h x hx rfl⟩)
      exact ⟨c1, c2, c3, c4, c5⟩

end

end SvelteElements.Pkg22CustomRenderers08
