/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": the operations of the runtime keep the invariant of the
  containers (`Inv`): the creation, insertion, move and removal of nodes that are not markers, a new crossing, and the end
  of a crossing.
-/
import SvelteElements.Pkg22CustomRenderers08Sync

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

/-- The node is no marker of a registered crossing. -/
def Plain (w : World) (x : Nat) : Prop := ∀ b, ∀ c ∈ w.reg b, x ≠ c.start ∧ x ≠ c.stop

/-- What some operations leave of a world: every node keeps its parent, except that nodes of `D` can be removed from it; every crossing
    that is registered stays registered when its node is not in `D`; and new crossings have new nodes. -/
structure Ext (w w' : World) (D : List Nat) : Prop where
  le : w.next ≤ w'.next
  pars : ∀ x, x < w.next → parOf w'.st x = parOf w.st x ∨ (x ∈ D ∧ parOf w'.st x = none)
  new : ∀ b c, c ∈ w'.reg b → c ∈ w.reg b ∨ (w.next ≤ c.start ∧ w.next ≤ c.stop)
  old : ∀ b c, c ∈ w.reg b → c.node < w.next → c.node ∉ D → c ∈ w'.reg b

section
variable {z : Cfg} {w w1 w2 : World} {D D' : List Nat}

theorem Ext.par (h : Ext w w1 D) (x : Nat) (h1 : x < w.next) (h2 : x ∉ D) : parOf w1.st x = parOf w.st x :=
  (h.pars x h1).resolve_right fun e => h2 e.1

theorem Ext.refl (w : World) : Ext w w [] := ⟨Nat.le_refl _, fun _ _ => .inl rfl, fun _ _ h => .inl h, fun _ _ h _ _ => h⟩

theorem Ext.trans (h : Ext w w1 D) (h' : Ext w1 w2 D') : Ext w w2 (D ++ D') where
  le := Nat.le_trans h.le h'.le
  pars x h1 := by
    rcases h'.pars x (Nat.lt_of_lt_of_le h1 h.le) with e | e
    · rw [e]; exact (h.pars x h1).imp_right fun e => ⟨List.mem_append_left _ e.1, e.2⟩
    · exact .inr ⟨List.mem_append_right _ e.1, e.2⟩
  new b c hc := by
    rcases h'.new b c hc with hc | hc
    · exact h.new b c hc
    · have := h.le; exact .inr (by omega)
  old b c hc h1 h2 := by
    simp only [List.mem_append, not_or] at h2
    exact h'.old b c (h.old b c hc h1 h2.1) (Nat.lt_of_lt_of_le h1 h.le) h2.2

theorem Ext.mono (h : Ext w w1 D) (hd : ∀ x ∈ D, x < w.next → x ∈ D') : Ext w w1 D' :=
  ⟨h.le, fun x h1 => (h.pars x h1).imp_right fun e => ⟨hd x e.1 h1, e.2⟩, h.new, fun b c hc h1 h2 => h.old b c hc h1 fun h3 => h2 (hd _ h3 h1)⟩

theorem Plain.keep {x : Nat} (hx : Plain w x) (hl : x < w.next) (he : Ext w w1 D') : Plain w1 x := by
  intro b c hc
  rcases he.new b c hc with hc | hc
  · exact hx b c hc
  · omega

/-! ## Facts about a world with the invariant -/

theorem Inv.mark (h : Inv z w) {b : Nat} {c : Cr} (hc : c ∈ w.reg b) : parOf w.st c.start = some b ∧ parOf w.st c.stop = some b := by
  have := (h.laid b |>.lay (h.tree.nodup b)).at c hc |>.1
  exact ⟨(h.tree.mem _ _).mpr (this.mem (by simp [block])), (h.tree.mem _ _).mpr (this.mem (by simp [block]))⟩

theorem Inv.kids (h : Inv z w) {a p : Nat} (ha : parOf w.st a = some p) : ∀ b, ∀ c ∈ w.reg b, c.node ≠ p := by
  intro b c hc e
  have := (h.tree.mem _ _).mp ha
  rw [← e, h.leaf b c hc] at this; cases this

theorem laid_filter {K K' : List Nat} {cs : List Cr} (h : Laid K cs) (hf : (K'.filter fun n => decide (n ∈ ms cs)) = K.filter fun n => decide (n ∈ ms cs)) :
    Laid K' cs := hf.trans h

theorem filter_out {x : Nat} {cs : List Cr} (hx : x ∉ ms cs) (K : List Nat) :
    ((K.filter fun n => decide (n ≠ x)).filter fun n => decide (n ∈ ms cs)) = K.filter fun n => decide (n ∈ ms cs) := by
  rw [List.filter_filter]
  congr 1; funext n
  by_cases e : n = x
  · subst e; simp [hx]
  · simp [e]

theorem Plain.out {x : Nat} (hx : Plain w x) (b : Nat) : x ∉ ms (w.reg b) := fun h => by
  obtain ⟨c, hc, e⟩ := mem_ms.mp h
  have := hx b c hc
  rcases e with e | e
  · exact this.1 e
  · exact this.2 e

/-! ## Nodes -/

theorem Inv.new (h : Inv z w) (k : NewKind) : Inv z (w.new k) ∧ Ext w (w.new k) [] ∧ (∀ x, parOf (w.new k).st x = parOf w.st x) ∧
    (w.new k).next = w.next + 1 ∧ (w.new k).reg = w.reg ∧ ∀ q, kidsOf (w.new k).st q = kidsOf w.st q := by
  obtain ⟨i1, i2⟩ := alloc_facts h.tree k.kind
  have e1 : ∀ x, parOf (w.new k).st x = parOf w.st x := fun x => by unfold World.new; rw [tab_eq]; exact i1 x
  have e2 : ∀ x, kidsOf (w.new k).st x = kidsOf w.st x := fun x => by unfold World.new; rw [tab_eq]; exact i2 x
  refine ⟨?_, ⟨Nat.le_succ _, fun x _ => .inl (e1 x), fun _ _ h => .inl h, fun _ _ h _ _ => h⟩, e1, rfl, rfl, e2⟩
  exact {
    tree := by unfold World.new; rw [tab_eq]; exact h.tree.alloc _
    laid := fun b => by rw [e2]; exact h.laid b
    box := h.box
    leaf := fun b c hc => by rw [e2]; exact h.leaf b c hc
    lt := fun b c hc => by have := h.lt b c hc; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    uniq := h.uniq
    boxes := h.boxes
    base := Nat.le_succ_of_le h.base
    one := h.one
    low := fun b c hc h1 h2 b' h3 h4 h5 => h.low b c hc h1 h2 b' h3 h4 (h5.par e1)
    nest := fun b h1 h2 b' h3 h4 h5 => h.nest b h1 h2 b' h3 h4 (h5.par e1)
    known := fun b c hc => by rw [e1]; exact h.known b c hc }

/-- An insertion of a node without children does not put old nodes elsewhere. -/
theorem below_insert {s s' : S} {x p : Nat} (hp : ∀ y, parOf s' y = if y = x then some p else parOf s y)
    (hx : ∀ y, parOf s y ≠ some x) (hpx : p ≠ x) {b a : Nat} (h : Below s' b a) : (a ≠ x → Below s b a) ∧ (a = x → b = x ∨ Below s b p) := by
  induction h with
  | self => exact ⟨fun _ => .self, fun e => .inl e⟩
  | child a q e _ ih =>
    rw [hp] at e
    by_cases ha : a = x
    · rw [ite_eq_left ha] at e; cases e
      exact ⟨fun h => absurd ha h, fun _ => .inr (ih.1 hpx)⟩
    · rw [ite_eq_right ha] at e
      exact ⟨fun _ => .child a q e (ih.1 fun h => hx a (h ▸ e)), fun h => absurd h ha⟩

/-- **Inserting or moving a node that is no marker** keeps the invariant: a node is moved among its siblings, or it has no
    children and is not the node of a crossing. -/
theorem Inv.insert (h : Inv z w) {p x : Nat} (a : Option Nat) (hx : Plain w x) (hp : p < x) (hl : x < w.next) (hn : ∀ b, ∀ c ∈ w.reg b, c.node ≠ p)
    (hm : parOf w.st x = some p ∨ (z.base ≤ x ∧ (∀ y, parOf w.st y ≠ some x) ∧ ∀ b, ∀ c ∈ w.reg b, c.node ≠ x)) :
    Inv z { w with st := look (tbl w.next (w.st.insert p x a)) (w.st.insert p x a) } := by
  obtain ⟨_, i2, i3⟩ := insert_facts h.tree a hp hl
  have hb : ∀ {b' y : Nat}, (y = x → parOf w.st x = some p) → Below (w.st.insert p x a) b' y → Below w.st b' y := by
    intro b' y hy hB
    by_cases hs : parOf w.st x = some p
    · refine hB.par fun n => ?_
      rw [i2]; split
      · rename_i e; rw [e, hs]
      · rfl
    · exact (below_insert i2 (hm.resolve_left hs).2.1 (by omega) hB).1 fun e => hs (hy e)
  constructor <;> dsimp only <;> (try rw [tab_eq])
  · exact h.tree.insert a hp hl
  · intro b
    refine laid_filter (h.laid b) ?_
    rw [i3]; split
    · rw [insBefore_filter a _ (by simpa using hx.out b), filter_out (hx.out b)]
    · rw [filter_out (hx.out b)]
  · exact h.box
  · intro b c hc
    rw [i3, ite_eq_right (hn b c hc), h.leaf b c hc]; rfl
  · exact h.lt
  · exact h.uniq
  · exact h.boxes
  · exact h.base
  · exact h.one
  · intro b c hc h1 h2 b' h3 h4 h5
    exact h.low b c hc h1 h2 b' h3 h4 (hb (fun e => hm.resolve_right fun hf => hf.2.2 b c hc e) h5)
  · intro b h1 h2 b' h3 h4 h5
    refine h.nest b h1 h2 b' h3 h4 (hb (fun e => hm.resolve_right fun hf => ?_) h5)
    have := hf.1; omega
  · intro b c hc
    refine (h.known b c hc).imp_right fun hk => ⟨hk.1, ?_⟩
    rw [i2, ite_eq_right]
    · exact hk.2
    · rintro rfl
      rcases hm with hm | hm
      · rw [hk.2] at hm; cases hm
      · exact hm.2.1 _ (h.mark hc).1

theorem Inv.remove (h : Inv z w) {x : Nat} (hx : Plain w x) : Inv z { w with st := look (tbl w.next (w.st.remove x)) (w.st.remove x) } := by
  obtain ⟨_, i2, i3⟩ := detach_facts h.tree x
  have hb : ∀ {b' y : Nat}, Below (w.st.remove x) b' y → Below w.st b' y := by
    intro b' y hB
    induction hB with
    | self => exact .self
    | child a q e _ ih =>
      have e : parOf (w.st.detach x) a = some q := e
      rw [i2] at e; split at e
      · cases e
      · exact .child a q e ih
  constructor <;> dsimp only <;> (try rw [tab_eq])
  · exact h.tree.remove x
  · intro b
    refine laid_filter (h.laid b) ?_
    show ((kidsOf (w.st.detach x) b).filter _) = _
    rw [i3, filter_out (hx.out b)]
  · exact h.box
  · intro b c hc
    show kidsOf (w.st.detach x) c.node = []
    rw [i3, h.leaf b c hc]; rfl
  · exact h.lt
  · exact h.uniq
  · exact h.boxes
  · exact h.base
  · exact h.one
  · exact fun b c hc h1 h2 b' h3 h4 h5 => h.low b c hc h1 h2 b' h3 h4 (hb h5)
  · exact fun b h1 h2 b' h3 h4 h5 => h.nest b h1 h2 b' h3 h4 (hb h5)
  · intro b c hc
    refine (h.known b c hc).imp_right fun hk => ⟨hk.1, ?_⟩
    show parOf (w.st.detach x) b = none
    rw [i2, hk.2]; split <;> rfl

theorem drop_ok : ∀ (X : List Nat) (w : World), Inv z w → (∀ x ∈ X, Plain w x) → Inv z (w.drop X) ∧ Ext w (w.drop X) X ∧ (w.drop X).reg = w.reg
  | [], w, h, _ => ⟨h, .refl w, rfl⟩
  | x :: X, w, h, hx => by
    have h1 := h.remove (hx x (by simp))
    have ih := drop_ok X _ h1 (fun y hy => hx y (by simp [hy]))
    refine ⟨ih.1, ?_, ih.2.2⟩
    have hE : Ext w { w with st := look (tbl w.next (w.st.remove x)) (w.st.remove x) } [x] := by
      refine ⟨Nat.le_refl _, fun y _ => ?_, fun _ _ h => .inl h, fun _ _ h _ _ => h⟩
      dsimp only; rw [tab_eq]
      have := (detach_facts h.tree x).2.1 y
      by_cases hy : y = x
      · rw [ite_eq_left hy] at this; exact .inr ⟨by simp [hy], this⟩
      · rw [ite_eq_right hy] at this; exact .inl this
    exact hE.trans ih.2.1

theorem Inv.setText (h : Inv z w) (n : Nat) (t : String) : Inv z (w.setText n t) ∧ Ext w (w.setText n t) [] := by
  obtain ⟨i1, i2, _⟩ := setText_facts w.st n t
  constructor
  · unfold World.setText
    constructor <;> dsimp only <;> (try rw [tab_eq])
    · exact h.tree.setText n t
    · intro b; rw [i2]; exact h.laid b
    · exact h.box
    · intro b c hc; rw [i2]; exact h.leaf b c hc
    · exact h.lt
    · exact h.uniq
    · exact h.boxes
    · exact h.base
    · exact h.one
    · exact fun b c hc h1 h2 b' h3 h4 h5 => h.low b c hc h1 h2 b' h3 h4 (h5.par i1)
    · exact fun b h1 h2 b' h3 h4 h5 => h.nest b h1 h2 b' h3 h4 (h5.par i1)
    · exact fun b c hc => by rw [i1]; exact h.known b c hc
  · refine ⟨Nat.le_refl _, fun y _ => .inl ?_, fun _ _ h => .inl h, fun _ _ h _ _ => h⟩
    unfold World.setText; dsimp only; rw [tab_eq]; exact i1 y

/-- **A new node before the anchor `a`**, a child of `p`. -/
theorem Inv.add (h : Inv z w) (k : NewKind) {a p : Nat} (ha : parOf w.st a = some p) : Inv z (w.add k a) ∧ Ext w (w.add k a) [] ∧
    parOf (w.add k a).st w.next = some p ∧ Plain (w.add k a) w.next ∧ (w.add k a).next = w.next + 1 ∧ (w.add k a).reg = w.reg ∧
      (∀ y, parOf (w.add k a).st y ≠ some w.next) ∧ (w.add k a).calls = w.calls := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.new k
  have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
  have hpl : Plain (w.new k) w.next := fun b c hc => by
    have h1 := h.mark (n5 ▸ hc : c ∈ w.reg b)
    have := h.tree.lt_next h1.1; have := h.tree.lt_next h1.2; omega
  have hch : ∀ y, parOf (w.new k).st y ≠ some w.next := fun y e => by
    rw [n3] at e; have := h.tree.lt _ _ e; have := h.tree.lt_next e; omega
  have ha' : parOf (w.new k).st a = some p := by rw [n3]; exact ha
  have hi := n1.insert (some a) hpl hp (by rw [n4]; omega) (n1.kids ha') (.inr ⟨h.base, hch, fun b c hc => by
    have := h.lt b c (n5 ▸ hc); omega⟩)
  have hpar : ∀ y, parOf (w.add k a).st y = if y = w.next then some p else parOf w.st y := fun y => by
    unfold World.add World.bef; rw [ha']; dsimp only; rw [tab_eq, (insert_facts n1.tree (some a) hp (by rw [n4]; omega)).2.1, n3]
  have e : w.add k a = { w.new k with st := look (tbl (w.new k).next ((w.new k).st.insert p w.next (some a))) ((w.new k).st.insert p w.next (some a)) } := by
    unfold World.add World.bef; rw [ha']
  refine ⟨by rw [e]; exact hi, ⟨by rw [e]; exact Nat.le_succ _, fun x hx => .inl (by rw [hpar, ite_eq_right (by omega)]), fun b c hc => .inl (by rw [e] at hc; exact hc),
    fun b c hc _ _ => by rw [e]; exact hc⟩, by rw [hpar, ite_eq_left rfl], by rw [e]; exact hpl, by rw [e]; rfl, by rw [e]; rfl, fun y e' => ?_, by rw [e]; rfl⟩
  rw [hpar] at e'
  split at e'
  · cases e'; omega
  · have := h.tree.lt _ _ e'; have := h.tree.lt_next e'; omega

/-- **Moving nodes before their sibling `m`** keeps the invariant, all parents, and the crossings. -/
theorem moves_ok {m p : Nat} : ∀ (X : List Nat) (w : World), Inv z w → parOf w.st m = some p → (∀ x ∈ X, Plain w x ∧ parOf w.st x = some p) →
    Inv z (X.foldl (fun w x => w.bef m x) w) ∧ Ext w (X.foldl (fun w x => w.bef m x) w) []
  | [], w, h, _, _ => ⟨h, .refl w⟩
  | x :: X, w, h, hm, hX => by
    obtain ⟨h1, h2⟩ := hX x (by simp)
    have hi := h.insert (some m) h1 (h.tree.lt _ _ h2) (h.tree.lt_next h2) (h.kids h2) (.inl h2)
    have hpar : ∀ y, parOf (look (tbl w.next (w.st.insert p x (some m))) (w.st.insert p x (some m))) y = parOf w.st y := fun y => by
      rw [tab_eq, (insert_facts h.tree (some m) (h.tree.lt _ _ h2) (h.tree.lt_next h2)).2.1]; split
      · rename_i e; rw [e, h2]
      · rfl
    have ih := moves_ok X _ hi (by dsimp only; rw [hpar]; exact hm) (fun y hy => by dsimp only; rw [hpar]; exact hX y (by simp [hy]))
    have e : w.bef m x = { w with st := look (tbl w.next (w.st.insert p x (some m))) (w.st.insert p x (some m)) } := by unfold World.bef; rw [hm]
    rw [List.foldl_cons, e]
    have hE : Ext w { w with st := look (tbl w.next (w.st.insert p x (some m))) (w.st.insert p x (some m)) } [] := ⟨Nat.le_refl _, fun y _ => .inl (hpar y), fun _ _ h => .inl h, fun _ _ h _ _ => h⟩
    exact ⟨ih.1, hE.trans ih.2⟩

/-- **A new node at the end of `p`**, a node that is not that of a crossing. -/
theorem Inv.append (h : Inv z w) (k : NewKind) {p : Nat} (hp : p < w.next) (hn : ∀ b, ∀ c ∈ w.reg b, c.node ≠ p) :
    let w' := (w.new k).app p w.next
    Inv z w' ∧ Ext w w' [] ∧ parOf w'.st w.next = some p ∧ Plain w' w.next ∧ w'.next = w.next + 1 ∧ w'.reg = w.reg ∧
      (∀ q, kidsOf w'.st q = if q = p then kidsOf w.st q ++ [w.next] else kidsOf w.st q) ∧ w'.boxes = w.boxes ∧ w'.calls = w.calls := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.new k
  have hpl : Plain (w.new k) w.next := fun b c hc => by
    have h1 := h.mark (n5 ▸ hc : c ∈ w.reg b)
    have := h.tree.lt_next h1.1; have := h.tree.lt_next h1.2; omega
  have hch : ∀ y, parOf (w.new k).st y ≠ some w.next := fun y e => by
    rw [n3] at e; have := h.tree.lt _ _ e; have := h.tree.lt_next e; omega
  have hi := n1.insert none hpl hp (by rw [n4]; omega) hn (.inr ⟨h.base, hch, fun b c hc => by have := h.lt b c (n5 ▸ hc); omega⟩)
  obtain ⟨_, i2, i3⟩ := insert_facts n1.tree none hp (show w.next < (w.new k).next by rw [n4]; omega)
  have hpar : ∀ y, parOf ((w.new k).app p w.next).st y = if y = w.next then some p else parOf w.st y := fun y => by
    unfold World.app; dsimp only; rw [tab_eq, i2, n3]
  have hno : ∀ q, w.next ∉ kidsOf w.st q := fun q hq => by have := h.tree.lt_next ((h.tree.mem _ _).mpr hq); omega
  refine ⟨hi, ⟨Nat.le_succ _, fun x hx => .inl (by rw [hpar, ite_eq_right (by omega)]), fun _ _ h => .inl h, fun _ _ h _ _ => h⟩,
    by rw [hpar, ite_eq_left rfl], hpl, rfl, rfl, fun q => ?_, rfl, rfl⟩
  unfold World.app; dsimp only; rw [tab_eq, i3, n6]
  split
  · rename_i e; subst e; rw [filter_none (hno q), Pkg22CustomRenderers06.insBefore_none]
  · rw [filter_none (hno q)]

/-! ## Crossings -/

theorem ms_append (a b : List Cr) : ms (a ++ b) = ms a ++ ms b := by simp [ms]

/-- **Registering a crossing** whose markers are the last two children of its container. -/
theorem Inv.register (h : Inv z w) {c : Cr} {L : List Nat} (hs : Plain w c.start) (ht : Plain w c.stop) (hst : c.start ≠ c.stop)
    (hk : kidsOf w.st c.box = L ++ [c.start, c.stop]) (hf : kidsOf w.st c.node = []) (hlt : z.base ≤ c.node ∧ c.node < w.next)
    (hu : ∀ b, ∀ d ∈ w.reg b, d.node ≠ c.node) (h1 : z.base ≤ c.box → w.reg c.box = [])
    (hlow : c.box < z.base → z.K c.box → ∀ b', b' < z.base → z.K b' → Below w.st b' c.node → z.ρ b' < z.ρ c.box)
    (hkn : (c.box < z.base ∧ ((z.all ∨ ∃ x, z.K x) → z.K c.box)) ∨ (z.base ≤ c.box ∧ parOf w.st c.box = none)) : Inv z (w.register c) := by
  have hmem : ∀ b d, d ∈ (if b = c.box then w.reg b ++ [c] else w.reg b) → d ∈ w.reg b ∨ (d = c ∧ b = c.box) := by
    intro b d hd; split at hd
    · rename_i e
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl hd
      · exact .inr ⟨List.mem_singleton.mp hd, e⟩
    · exact .inl hd
  constructor <;> dsimp only [World.register]
  · exact h.tree
  · intro b
    split
    · rename_i e; subst e
      have hl := h.laid c.box
      have hn := h.tree.nodup c.box
      unfold Laid at hl ⊢
      rw [hk] at hn hl ⊢
      obtain ⟨n1, _, n3⟩ := List.nodup_append.mp hn
      have o1 := hs.out c.box; have o2 := ht.out c.box
      rw [List.filter_append] at hl
      have hl : (L.filter fun n => decide (n ∈ ms (w.reg c.box))) = ms (w.reg c.box) := by simpa [o1, o2] using hl
      have e1 : (L.filter fun n => decide (n ∈ ms (w.reg c.box ++ [c]))) = L.filter fun n => decide (n ∈ ms (w.reg c.box)) := by
        apply List.filter_congr
        intro n hn
        have a1 : n ≠ c.start := fun e => n3 n hn c.start (by simp) e
        have a2 : n ≠ c.stop := fun e => n3 n hn c.stop (by simp) e
        have : n ∈ ms [c] ↔ False := by simp [mem_ms, a1, a2]
        rw [ms_append]; simp [this]
      have m1 : c.start ∈ ms (w.reg c.box ++ [c]) := mem_ms.mpr ⟨c, by simp, .inl rfl⟩
      have m2 : c.stop ∈ ms (w.reg c.box ++ [c]) := mem_ms.mpr ⟨c, by simp, .inr rfl⟩
      rw [List.filter_append, e1, hl, ms_append]
      simp [ms]
    · exact h.laid b
  · intro b d hd; rcases hmem b d hd with hd | ⟨rfl, rfl⟩
    · exact h.box b d hd
    · rfl
  · intro b d hd; rcases hmem b d hd with hd | ⟨rfl, rfl⟩
    · exact h.leaf b d hd
    · exact hf
  · intro b d hd; rcases hmem b d hd with hd | ⟨rfl, rfl⟩
    · exact h.lt b d hd
    · exact hlt
  · intro b b' d d' hd hd' e
    rcases hmem b d hd with hd | ⟨rfl, rfl⟩ <;> rcases hmem b' d' hd' with hd' | ⟨e1, e2⟩
    · exact h.uniq b b' d d' hd hd' e
    · rw [e1] at e; exact absurd e (hu b d hd)
    · exact absurd e.symm (hu b' d' hd')
    · exact e1.symm
  · intro b hb
    split at hb
    · rename_i e; subst e; split
      · assumption
      · simp
    · have := h.boxes b hb; split
      · exact this
      · simp [this]
  · exact h.base
  · intro b hb; split
    · rename_i e; subst e; rw [h1 hb]; simp
    · exact h.one b hb
  · intro b d hd; rcases hmem b d hd with hd | ⟨rfl, rfl⟩
    · exact h.low b d hd
    · exact hlow
  · exact h.nest
  · intro b d hd; rcases hmem b d hd with hd | ⟨rfl, rfl⟩
    · exact h.known b d hd
    · exact hkn

theorem ms_erase {c : Cr} : ∀ {cs : List Cr}, (ms cs).Nodup → c ∈ cs → c.start ∉ ms (cs.erase c) ∧ c.stop ∉ ms (cs.erase c) ∧
    ∀ n, n ∈ ms (cs.erase c) ↔ n ∈ ms cs ∧ n ≠ c.start ∧ n ≠ c.stop
  | [], _, h => by cases h
  | d :: cs, hn, hc => by
    have hn' : (d.start :: d.stop :: ms cs).Nodup := by simpa [ms] using hn
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
    have e0 : ∀ n, n ∈ ms (d :: cs) ↔ n = d.start ∨ n = d.stop ∨ n ∈ ms cs := fun n => by simp [ms]
    by_cases e : d = c
    · subst e
      rw [List.erase_cons_head]
      refine ⟨hn'.1.2, hn'.2.1, fun n => ?_⟩
      rw [e0]
      constructor
      · intro h; exact ⟨.inr (.inr h), fun e => hn'.1.2 (e ▸ h), fun e => hn'.2.1 (e ▸ h)⟩
      · rintro ⟨h | h | h, h1, h2⟩
        · exact absurd h h1
        · exact absurd h h2
        · exact h
    · have hc := (List.mem_cons.mp hc).resolve_left (Ne.symm e)
      obtain ⟨i1, i2, i3⟩ := ms_erase hn'.2.2 hc
      have m1 : c.start ∈ ms cs := mem_ms.mpr ⟨c, hc, .inl rfl⟩
      have m2 : c.stop ∈ ms cs := mem_ms.mpr ⟨c, hc, .inr rfl⟩
      have q1 : c.start ≠ d.start := fun e => hn'.1.2 (e ▸ m1)
      have q2 : c.start ≠ d.stop := fun e => hn'.2.1 (e ▸ m1)
      have q3 : c.stop ≠ d.start := fun e => hn'.1.2 (e ▸ m2)
      have q4 : c.stop ≠ d.stop := fun e => hn'.2.1 (e ▸ m2)
      have e1 : ∀ n, n ∈ ms ((d :: cs).erase c) ↔ n = d.start ∨ n = d.stop ∨ n ∈ ms (cs.erase c) := fun n => by
        rw [List.erase_cons_tail (by simpa using e)]; simp [ms]
      refine ⟨by rw [e1]; simp [q1, q2, i1], by rw [e1]; simp [q3, q4, i2], fun n => ?_⟩
      rw [e1, e0, i3]
      constructor
      · rintro (h | h | h)
        · subst h; exact ⟨.inl rfl, Ne.symm q1, Ne.symm q3⟩
        · subst h; exact ⟨.inr (.inl rfl), Ne.symm q2, Ne.symm q4⟩
        · exact ⟨.inr (.inr h.1), h.2⟩
      · rintro ⟨h | h | h, h1⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨h, h1⟩)

theorem ms_filter {c : Cr} : ∀ {cs : List Cr}, (ms cs).Nodup → c ∈ cs → ((ms cs).filter fun n => decide (n ∈ ms (cs.erase c))) = ms (cs.erase c) := by
  intro cs hn hc
  obtain ⟨l1, l2, h1, rfl, h2⟩ := List.exists_erase_eq hc
  obtain ⟨_, _, i3⟩ := ms_erase hn hc
  rw [h2] at i3 ⊢
  have hc1 : c.start ∉ ms (l1 ++ l2) := fun h => ((i3 _).mp h).2.1 rfl
  have hc2 : c.stop ∉ ms (l1 ++ l2) := fun h => ((i3 _).mp h).2.2 rfl
  have e : ms (l1 ++ c :: l2) = ms l1 ++ (c.start :: c.stop :: ms l2) := by simp [ms]
  rw [e, List.filter_append, List.filter_cons, ite_eq_right (by simpa using hc1), List.filter_cons, ite_eq_right (by simpa using hc2),
    List.filter_eq_self.mpr (fun n hn => by rw [ms_append]; simp [hn]), List.filter_eq_self.mpr (fun n hn => by rw [ms_append]; simp [hn]), ms_append]

/-- **Unregistering a crossing** keeps the invariant, and its markers are plain nodes then. -/
theorem Inv.unregister (h : Inv z w) {c : Cr} (hc : c ∈ w.reg c.box) : Inv z (w.unregister c) ∧ Ext w (w.unregister c) [c.node] ∧
    Plain (w.unregister c) c.start ∧ Plain (w.unregister c) c.stop := by
  have hmem : ∀ b d, d ∈ (if b = c.box then (w.reg b).erase c else w.reg b) → d ∈ w.reg b := by
    intro b d hd; split at hd
    · exact List.mem_of_mem_erase hd
    · exact hd
  have hn := (h.laid c.box).nodup (h.tree.nodup _)
  obtain ⟨m1, m2⟩ := h.mark hc
  have hpl : ∀ x, parOf w.st x = some c.box → x ∉ ms ((w.reg c.box).erase c) → Plain (w.unregister c) x := by
    intro x hx ho b d hd
    have hd : d ∈ if b = c.box then (w.reg b).erase c else w.reg b := hd
    split at hd
    · rename_i e; subst e
      exact ⟨fun e => ho (mem_ms.mpr ⟨d, hd, .inl e⟩), fun e => ho (mem_ms.mpr ⟨d, hd, .inr e⟩)⟩
    · rename_i e
      obtain ⟨k1, k2⟩ := h.mark hd
      exact ⟨fun e' => e (by rw [e'] at hx; rw [hx] at k1; exact (Option.some.inj k1).symm), fun e' => e (by rw [e'] at hx; rw [hx] at k2; exact (Option.some.inj k2).symm)⟩
  obtain ⟨o1, o2, _⟩ := ms_erase hn hc
  refine ⟨?_, ⟨Nat.le_refl _, fun _ _ => .inl rfl, fun b d hd => .inl (hmem b d hd), fun b d hd _ h2 => ?_⟩, hpl _ m1 o1, hpl _ m2 o2⟩
  · constructor <;> dsimp only [World.unregister]
    · exact h.tree
    · intro b; split
      · rename_i e; subst e
        have hl := h.laid c.box
        unfold Laid at hl ⊢
        have := congrArg (List.filter fun n => decide (n ∈ ms ((w.reg c.box).erase c))) hl
        rw [ms_filter hn hc, List.filter_filter] at this
        refine Eq.trans ?_ this
        congr 1; funext n
        by_cases e : n ∈ ms ((w.reg c.box).erase c)
        · have := ((ms_erase hn hc).2.2 n).mp e; simp [e, this.1]
        · simp [e]
      · exact h.laid b
    · exact fun b d hd => h.box b d (hmem b d hd)
    · exact fun b d hd => h.leaf b d (hmem b d hd)
    · exact fun b d hd => h.lt b d (hmem b d hd)
    · exact fun b b' d d' hd hd' => h.uniq b b' d d' (hmem b d hd) (hmem b' d' hd')
    · intro b hb; split at hb
      · rename_i e; exact h.boxes b fun e' => hb (by rw [e']; rfl)
      · exact h.boxes b hb
    · exact h.base
    · intro b hb; split
      · exact Nat.le_trans (List.length_erase_le) (h.one b hb)
      · exact h.one b hb
    · exact fun b d hd => h.low b d (hmem b d hd)
    · exact h.nest
    · exact fun b d hd => h.known b d (hmem b d hd)
  · show d ∈ if b = c.box then (w.reg b).erase c else w.reg b
    split
    · exact (List.mem_erase_of_ne fun e => h2 (by simp [e])).mpr hd
    · exact hd

end

end SvelteElements.Pkg22CustomRenderers08
