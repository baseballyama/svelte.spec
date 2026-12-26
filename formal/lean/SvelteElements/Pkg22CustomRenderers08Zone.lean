/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": where the content of a crossing is
  (renderer.cross.shared-container: "The content of each crossing stays between its own markers").

  `Inv` and `World.Sorted` are about the markers of the crossings. This file proves that the nodes that a template renders in a
  crossing are between the markers of this crossing, after every operation of the runtime:

  * `Zn w c y`: the child `y` of the container is after the start marker of `c`, and it is the end marker or before it;
  * `Z w ζ y`: `ζ` is the crossing between whose markers `y` is, if there is one;
  * `Zx w w' D`: the operations between `w` and `w'` keep this for all nodes that are not in `D`;
  * `Zo w ζ i`: the nodes of an instance are in the crossings that it was rendered in.
-/
import SvelteElements.Pkg22CustomRenderers08Run

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

/-! ## Two elements of a list, one before the other -/

theorem pair_filter {K : List Nat} {x a b : Nat} (ha : a ≠ x) (hb : b ≠ x) :
    [a, b].Sublist (K.filter fun n => decide (n ≠ x)) ↔ [a, b].Sublist K := by
  refine ⟨fun h => h.trans List.filter_sublist, fun h => ?_⟩
  have := h.filter fun n => decide (n ≠ x)
  simpa [ha, hb] using this

theorem pair_right {A B : List Nat} {y b : Nat} (hn : (A ++ b :: B).Nodup) (hy : y ≠ b) : [y, b].Sublist (A ++ b :: B) ↔ y ∈ A := by
  constructor
  · intro h
    have hy' : y ∈ A ++ b :: B := h.subset (by simp)
    rcases List.mem_append.mp hy' with h1 | h1
    · exact h1
    · have h1 := (List.mem_cons.mp h1).resolve_left hy
      obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
      obtain ⟨B1, B2, rfl⟩ := List.append_of_mem h1
      exfalso
      -- `b` is before `y`, too
      have h2 : [b, y].Sublist (A ++ b :: (B1 ++ y :: B2)) :=
        (List.Sublist.cons_cons b (List.singleton_sublist.mpr (by simp))).trans (List.sublist_append_right _ _)
      have key : ∀ {K : List Nat} {u v : Nat}, K.Nodup → [u, v].Sublist K → [v, u].Sublist K → False := by
        intro K
        induction K with
        | nil => intro u v _ h _; cases h
        | cons k K ih =>
          intro u v hn h h'
          obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
          cases h with
          | cons _ h => cases h' with
            | cons _ h' => exact ih n2 h h'
            | cons_cons _ h' => exact n1 (h.subset (by simp))
          | cons_cons _ h => cases h' with
            | cons _ h' => exact n1 (h'.subset (by simp))
            | cons_cons _ h' => exact n1 (h.subset (by simp))
      exact key hn h h2
  · intro h
    exact (List.singleton_sublist.mpr h).append (List.singleton_sublist.mpr (by simp))

theorem pair_left {A B : List Nat} {y b : Nat} (hn : (A ++ y :: B).Nodup) (hy : y ≠ b) : [y, b].Sublist (A ++ y :: B) ↔ b ∈ B := by
  constructor
  · intro h
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    have hb : b ∈ A ++ y :: B := h.subset (by simp)
    rcases List.mem_append.mp hb with h1 | h1
    · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h1
      have e : (A1 ++ b :: A2) ++ y :: B = A1 ++ b :: (A2 ++ y :: B) := by simp
      rw [e] at h hn
      have := (pair_right hn hy).mp h
      exact absurd rfl (n3 y (by simp [this]) y (by simp))
    · exact (List.mem_cons.mp h1).resolve_left (Ne.symm hy)
  · intro h
    exact (List.Sublist.cons_cons y (List.singleton_sublist.mpr h)).trans (List.sublist_append_right _ _)

theorem not_pair_self {K : List Nat} {y : Nat} (hn : K.Nodup) : ¬ [y, y].Sublist K := fun h => by
  have := hn.sublist h; simp at this

/-! ## Between the markers of a crossing -/

/-- The node `y` is a child of the container of `c`, after the start marker of `c`, and it is the end marker or before it. -/
def Zn (w : World) (c : Cr) (y : Nat) : Prop :=
  [c.start, y].Sublist (kidsOf w.st c.box) ∧ (y = c.stop ∨ [y, c.stop].Sublist (kidsOf w.st c.box))

/-- `ζ` is the registered crossing that has `y` between its markers; none if there is no such crossing. -/
def Z (w : World) (ζ : Option Cr) (y : Nat) : Prop := ∀ c, c ∈ w.reg c.box → (Zn w c y ↔ ζ = some c)

/-- The markers of the crossing exist. -/
def Zv (w : World) (ζ : Option Cr) : Prop := ∀ c, ζ = some c → c.stop < w.next

/-- What some operations keep: the old nodes that are not in `D` stay between the markers where they are. -/
def Zx (w w' : World) (D : List Nat) : Prop := w.next ≤ w'.next ∧ ∀ y, y < w.next → y ∉ D → ∀ ζ, Zv w ζ → Z w ζ y → Z w' ζ y

section
variable {z : Cfg} {w w1 w2 : World} {D D' : List Nat} {ζ : Option Cr}

theorem Zv.keep (h : Zv w ζ) (hx : Zx w w1 D) : Zv w1 ζ := fun c e => Nat.lt_of_lt_of_le (h c e) hx.1

theorem Zv.le (h : Zv w ζ) (hx : w.next ≤ w1.next) : Zv w1 ζ := fun c e => Nat.lt_of_lt_of_le (h c e) hx

theorem Zv.none : Zv w none := fun _ e => by cases e

theorem Zx.refl (w : World) : Zx w w [] := ⟨Nat.le_refl _, fun _ _ _ _ _ h => h⟩

theorem Zx.trans (h : Zx w w1 D) (h' : Zx w1 w2 D') : Zx w w2 (D ++ D') :=
  ⟨Nat.le_trans h.1 h'.1, fun y h1 h2 ζ hv hz => by
    simp only [List.mem_append, not_or] at h2
    exact h'.2 y (Nat.lt_of_lt_of_le h1 h.1) h2.2 ζ (hv.keep h) (h.2 y h1 h2.1 ζ hv hz)⟩

theorem Zx.mono (h : Zx w w1 D) (hd : ∀ x ∈ D, x < w.next → x ∈ D') : Zx w w1 D' :=
  ⟨h.1, fun y h1 h2 => h.2 y h1 fun h3 => h2 (hd y h3 h1)⟩

/-- Worlds with the same children and the same crossings. -/
theorem z_same (hk : ∀ q, kidsOf w1.st q = kidsOf w.st q) (hr : w1.reg = w.reg) (y : Nat) : Z w1 ζ y ↔ Z w ζ y := by
  unfold Z Zn; simp only [hk, hr]

theorem zx_same (hk : ∀ q, kidsOf w1.st q = kidsOf w.st q) (hr : w1.reg = w.reg) (hl : w.next ≤ w1.next) : Zx w w1 [] :=
  ⟨hl, fun y _ _ _ _ h => (z_same hk hr y).mpr h⟩

/-- An operation that only puts, moves or removes the node `x`, which is no marker, does not change where the others are. -/
theorem z_other {x y : Nat} (hf : ∀ q, ((kidsOf w1.st q).filter fun n => decide (n ≠ x)) = (kidsOf w.st q).filter fun n => decide (n ≠ x))
    (hr : w1.reg = w.reg) (hx : Plain w x) (hy : y ≠ x) : Z w1 ζ y ↔ Z w ζ y := by
  have key : ∀ q u v, u ≠ x → v ≠ x → ([u, v].Sublist (kidsOf w1.st q) ↔ [u, v].Sublist (kidsOf w.st q)) := fun q u v hu hv => by
    rw [← pair_filter hu hv, hf, pair_filter hu hv]
  unfold Z Zn
  rw [hr]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  have := hx _ c hc
  rw [key _ _ _ (Ne.symm this.1) hy, key _ _ _ hy (Ne.symm this.2)]

/-- A node that is no marker and is immediately before `a` is where `a` is. -/
theorem z_before {x a p : Nat} {A B : List Nat} (ht : Tree w.st w.next) (hk : kidsOf w.st p = A ++ x :: a :: B) (hx : Plain w x) : Z w ζ x ↔ Z w ζ a := by
  unfold Z
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  suffices h : Zn w c x ↔ Zn w c a by rw [h]
  have hp := hx _ c hc
  have px : parOf w.st x = some p := (ht.mem _ _).mpr (by rw [hk]; simp)
  have pa : parOf w.st a = some p := (ht.mem _ _).mpr (by rw [hk]; simp)
  by_cases e : c.box = p
  · unfold Zn
    rw [e, hk]
    have hn := ht.nodup p
    rw [hk] at hn
    have hn' : ((A ++ [x]) ++ a :: B).Nodup := by simpa using hn
    have e2 : A ++ x :: a :: B = (A ++ [x]) ++ a :: B := by simp
    have hxa : x ≠ a := by
      rintro rfl; have := (List.nodup_append.mp hn).2.1; simp at this
    have l : [c.start, x].Sublist (A ++ x :: a :: B) ↔ [c.start, a].Sublist (A ++ x :: a :: B) := by
      rw [pair_right hn (Ne.symm hp.1)]
      by_cases ea : c.start = a
      · rw [ea]
        refine ⟨fun h => ?_, fun h => absurd h (not_pair_self hn)⟩
        exact absurd rfl ((List.nodup_append.mp hn).2.2 a h a (by simp))
      · rw [e2, pair_right hn' ea]; simp [Ne.symm hp.1]
    have r : (x = c.stop ∨ [x, c.stop].Sublist (A ++ x :: a :: B)) ↔ (a = c.stop ∨ [a, c.stop].Sublist (A ++ x :: a :: B)) := by
      rw [pair_left hn hp.2]
      by_cases ea : a = c.stop
      · simp [ea]
      · rw [e2, pair_left hn' ea]; simp [hp.2, ea, Ne.symm ea]
    rw [l, r]
  · have no : ∀ y, parOf w.st y = some p → ¬ Zn w c y := fun y hy h => by
      have := (ht.mem _ _).mpr (h.1.subset (by simp) : y ∈ kidsOf w.st c.box)
      rw [hy] at this; exact e (Option.some.inj this).symm
    exact iff_of_false (no x px) (no a pa)

/-- Two answers to the question where a node is agree. -/
theorem Z.congr {ζ' : Option Cr} {y x : Nat} (h : Z w ζ y) (h' : Z w ζ' y) (hx : Z w1 ζ x) (hr : ∀ c, c ∈ w1.reg c.box → c ∈ w.reg c.box) : Z w1 ζ' x :=
  fun c hc => (hx c hc).trans ((h c (hr c hc)).symm.trans (h' c (hr c hc)))

/-! ## The operations -/

theorem insBefore_split {x a : Nat} {K : List Nat} (h : a ∈ K) : ∃ A B, insBefore x (some a) K = A ++ x :: a :: B := by
  have : ∃ A B, K = A ++ a :: B ∧ a ∉ A := by
    induction K with
    | nil => cases h
    | cons k K ih =>
      by_cases e : k = a
      · exact ⟨[], K, by simp [e], by simp⟩
      · obtain ⟨A, B, h1, h2⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
        exact ⟨k :: A, B, by simp [h1], by simp [h2, Ne.symm e]⟩
  obtain ⟨A, B, rfl, h2⟩ := this
  exact ⟨A, B, insBefore_at x a A B h2⟩

/-- Inserting or moving a node that is no marker before the child `a` of `p`. -/
theorem bef_z (h : Inv z w) {x a p : Nat} (hx : Plain w x) (ha : parOf w.st a = some p) (hp : p < x) (hl : x < w.next) (hxa : a ≠ x) :
    (∀ ζ y, y ≠ x → (Z (w.bef a x) ζ y ↔ Z w ζ y)) ∧ ∀ ζ, Z (w.bef a x) ζ x ↔ Z w ζ a := by
  have e : w.bef a x = { w with st := look (tbl w.next (w.st.insert p x (some a))) (w.st.insert p x (some a)) } := by unfold World.bef; rw [ha]
  obtain ⟨_, _, i3⟩ := insert_facts h.tree (some a) hp hl
  have k : ∀ q, kidsOf (w.bef a x).st q = if q = p then insBefore x (some a) ((kidsOf w.st q).filter fun n => decide (n ≠ x))
      else (kidsOf w.st q).filter fun n => decide (n ≠ x) := fun q => by rw [e]; dsimp only; rw [tab_eq, i3]
  have hr : (w.bef a x).reg = w.reg := by rw [e]
  have h1 : ∀ ζ y, y ≠ x → (Z (w.bef a x) ζ y ↔ Z w ζ y) := fun ζ y hy => by
    refine z_other (fun q => ?_) hr hx hy
    rw [k]
    split
    · rw [insBefore_filter _ _ (by simp), List.filter_filter]; congr 1; funext n; simp
    · rw [List.filter_filter]; congr 1; funext n; simp
  refine ⟨h1, fun ζ => ?_⟩
  obtain ⟨A, B, hAB⟩ := insBefore_split (x := x) (a := a) (K := (kidsOf w.st p).filter fun n => decide (n ≠ x))
    (List.mem_filter.mpr ⟨(h.tree.mem _ _).mp ha, by simpa using hxa⟩)
  have ht : Tree (w.bef a x).st (w.bef a x).next := by rw [e]; dsimp only; rw [tab_eq]; exact h.tree.insert _ hp hl
  rw [z_before (p := p) (A := A) (B := B) ht (by rw [k, ite_eq_left rfl, hAB]) (fun b c hc => hx b c (by rw [hr] at hc; exact hc)), h1 ζ a hxa]

theorem add_z (h : Inv z w) (k : NewKind) {a p : Nat} (ha : parOf w.st a = some p) :
    Zx w (w.add k a) [] ∧ ∀ ζ, Z w ζ a → Z (w.add k a) ζ w.next := by
  obtain ⟨n1, _, n3, n4, n5, n6⟩ := h.new k
  have hl := h.tree.lt_next ha
  have hp : p < w.next := by have := h.tree.lt _ _ ha; omega
  have hpl : Plain (w.new k) w.next := fun b c hc => by
    have h1 := h.mark (n5 ▸ hc : c ∈ w.reg b)
    have := h.tree.lt_next h1.1; have := h.tree.lt_next h1.2; omega
  obtain ⟨g1, g2⟩ := bef_z n1 hpl (by rw [n3]; exact ha) hp (by rw [n4]; omega) (by omega : a ≠ w.next)
  have hle : w.next ≤ (w.add k a).next := by rw [(h.add k ha).2.2.2.2.1]; omega
  exact ⟨⟨hle, fun y hy _ ζ _ hz => (g1 ζ y (by omega)).mpr ((z_same n6 n5 y).mpr hz)⟩, fun ζ hz => (g2 ζ).mpr ((z_same n6 n5 a).mpr hz)⟩

/-- A new node at the end of `p`. -/
theorem append_z (h : Inv z w) (k : NewKind) {p : Nat} (hp : p < w.next) (hn : ∀ b, ∀ c ∈ w.reg b, c.node ≠ p) :
    Zx w ((w.new k).app p w.next) [] := by
  obtain ⟨_, _, _, _, e5, e6, e7, _⟩ := h.append k hp hn
  have hpl : Plain w w.next := fun b c hc => by
    have h1 := h.mark hc
    have := h.tree.lt_next h1.1; have := h.tree.lt_next h1.2; omega
  refine ⟨by rw [e5]; omega, fun y hy _ ζ _ hz => (z_other (x := w.next) (fun q => ?_) e6 hpl (by omega)).mpr hz⟩
  rw [e7]; split
  · simp
  · rfl

theorem setText_z (n : Nat) (t : String) : Zx w (w.setText n t) [] := by
  refine zx_same (fun q => ?_) rfl (Nat.le_refl _)
  unfold World.setText; dsimp only; rw [tab_eq]; exact (setText_facts w.st n t).2.1 q

theorem drop_z : ∀ (X : List Nat) (w : World), Inv z w → (∀ x ∈ X, Plain w x) → Zx w (w.drop X) X
  | [], w, _, _ => .refl w
  | x :: X, w, h, hx => by
    have h1 := h.remove (hx x (by simp))
    have ih := drop_z X _ h1 fun y hy => hx y (by simp [hy])
    have hE : Zx w { w with st := look (tbl w.next (w.st.remove x)) (w.st.remove x) } [x] := by
      refine ⟨Nat.le_refl _, fun y _ hy ζ _ hz => (z_other (x := x) (w := w) (w1 := { w with st := look (tbl w.next (w.st.remove x)) (w.st.remove x) }) (fun q => ?_) rfl (hx x (by simp)) (by simpa using hy)).mpr hz⟩
      dsimp only; rw [tab_eq]
      show ((kidsOf (w.st.detach x) q).filter _) = _
      rw [(detach_facts h.tree x).2.2, List.filter_filter]; congr 1; funext n; simp
    exact hE.trans ih

/-- Moving nodes before their sibling `m`: they are where `m` is, so they stay there. -/
theorem moves_z {m p : Nat} : ∀ (X : List Nat) (w : World), Inv z w → parOf w.st m = some p → (∀ x ∈ X, Plain w x ∧ parOf w.st x = some p) →
    m ∉ X → Z w ζ m → (∀ x ∈ X, Z w ζ x) → Zx w (X.foldl (fun w x => w.bef m x) w) []
  | [], w, _, _, _, _, _, _ => .refl w
  | x :: X, w, h, hm, hX, hmX, hzm, hz => by
    obtain ⟨h1, h2⟩ := hX x (by simp)
    simp only [List.mem_cons, not_or] at hmX
    obtain ⟨g1, g2⟩ := bef_z h h1 hm (h.tree.lt _ _ h2) (h.tree.lt_next h2) hmX.1
    obtain ⟨m1, m2⟩ := moves_ok [x] w h hm (fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨h1, h2⟩)
    have m1 : Inv z (w.bef m x) := m1
    have m2 : Ext w (w.bef m x) [] := m2
    have hr : (w.bef m x).reg = w.reg := by unfold World.bef; rw [hm]
    have keep : ∀ y ζ', Z w ζ' y → Z (w.bef m x) ζ' y := fun y ζ' hy => by
      by_cases e : y = x
      · subst e
        exact (hz y (by simp)).congr hy ((g2 ζ).mpr hzm) fun c hc => by rw [hr] at hc; exact hc
      · exact (g1 ζ' y e).mpr hy
    have ih := moves_z X _ m1 (by rw [m2.par m (h.tree.lt_next hm) (by simp)]; exact hm)
      (fun y hy => by
        have := hX y (by simp [hy])
        exact ⟨this.1.keep (h.tree.lt_next this.2) m2, by rw [m2.par y (h.tree.lt_next this.2) (by simp)]; exact this.2⟩)
      hmX.2 (keep m ζ hzm) fun y hy => keep y ζ (hz y (by simp [hy]))
    rw [List.foldl_cons]
    have hE : Zx w (w.bef m x) [] := ⟨m2.le, fun y _ _ ζ' _ hy => keep y ζ' hy⟩
    exact hE.trans ih

theorem unregister_z (c : Cr) : Zx w (w.unregister c) [] := by
  refine ⟨Nat.le_refl _, fun y _ _ ζ _ hz d hd => ?_⟩
  refine hz d ?_
  have hd : d ∈ if d.box = c.box then (w.reg d.box).erase c else w.reg d.box := hd
  split at hd
  · exact List.mem_of_mem_erase hd
  · exact hd

/-- Registering a crossing whose markers are the last two children of its container: no old node is between them, and its end marker is not between those
    of another crossing. -/
theorem register_z (h : Inv z w) {c : Cr} {L : List Nat} {n : Nat} (hs : Plain w c.start) (ht : Plain w c.stop) (hst : c.start ≠ c.stop)
    (hk : kidsOf w.st c.box = L ++ [c.start, c.stop]) (hn : n ≤ c.start ∧ n ≤ c.stop) :
    (∀ y, y < n → ∀ ζ, (∀ d, ζ = some d → d.stop < n) → Z w ζ y → Z (w.register c) ζ y) ∧ Z (w.register c) (some c) c.stop := by
  have hN := h.tree.nodup c.box
  rw [hk] at hN
  have hN' : ((L ++ [c.start]) ++ c.stop :: []).Nodup := by simpa using hN
  have e2 : L ++ [c.start, c.stop] = (L ++ [c.start]) ++ c.stop :: [] := by simp
  have mem : ∀ d, d ∈ (w.register c).reg d.box → d ∈ w.reg d.box ∨ d = c := fun d hd => by
    have hd : d ∈ if d.box = c.box then w.reg d.box ++ [c] else w.reg d.box := hd
    split at hd
    · rcases List.mem_append.mp hd with hd | hd
      · exact .inl hd
      · exact .inr (List.mem_singleton.mp hd)
    · exact .inl hd
  constructor
  · intro y hy ζ hv hz d hd
    rcases mem d hd with hd | rfl
    · exact hz d hd
    · refine iff_of_false (fun hz => ?_) fun e => by have := hv _ e; omega
      have h1 : [d.start, y].Sublist (kidsOf w.st d.box) := hz.1
      rw [hk] at h1
      have := (pair_left (B := [d.stop]) hN (by omega)).mp h1
      simp at this; omega
  · intro d hd
    rcases mem d hd with hd | rfl
    · refine iff_of_false (fun hz => ?_) fun e => by cases e; exact (hs _ _ hd).1 rfl
      have hd' := ht _ _ hd
      have h1 : [c.stop, d.stop].Sublist (kidsOf w.st d.box) := hz.2.resolve_left hd'.2
      have pc : parOf w.st c.stop = some c.box := (h.tree.mem _ _).mpr (by rw [hk]; simp)
      have pd := (h.tree.mem _ _).mpr (h1.subset (by simp) : c.stop ∈ kidsOf w.st d.box)
      rw [pc] at pd
      rw [← Option.some.inj pd, hk, e2] at h1
      have := (pair_left (B := []) hN' hd'.2).mp h1
      simp at this
    · refine iff_of_true ⟨?_, .inl rfl⟩ rfl
      show [d.start, d.stop].Sublist (kidsOf w.st d.box)
      rw [hk]; exact List.sublist_append_right _ _

/-- **A new crossing**: its node is where the anchor is, and its end marker, before which the content is rendered, is its own. -/
theorem cross_z {P : Answers} (hP : Fits z P) (h : Inv z w) {a p : Nat} (ha : parOf w.st a = some p) (r g : Rd) (n : Nat) (o : Option Nat) :
    let q := w.cross r g (P n g o) a
    Zx w q.1 [] ∧ (∀ ζ, Zv w ζ → Z w ζ a → Z q.1 ζ q.2.node) ∧ Z q.1 (some q.2) q.2.stop := by
  obtain ⟨a1, a2, _, _, a5, a6, _, _⟩ := h.add ((P n g o).node.getD (markerKind r)) ha
  obtain ⟨z1, z2⟩ := add_z h ((P n g o).node.getD (markerKind r)) ha
  unfold World.cross
  dsimp only
  generalize hw1 : ({ w.add ((P n g o).node.getD (markerKind r)) a with calls := w.calls + 1 } : World) = v
  have b1 : Inv z v := by subst hw1; exact ⟨a1.tree, a1.laid, a1.box, a1.leaf, a1.lt, a1.uniq, a1.boxes, a1.base, a1.one, a1.low, a1.nest, a1.known⟩
  have c2 : v.next = w.next + 1 := by subst hw1; exact a5
  have c3 : v.reg = w.reg := by subst hw1; exact a6
  have y1 : Zx w v [] := by subst hw1; exact z1
  have y2 : ∀ ζ, Z w ζ a → Z v ζ w.next := by subst hw1; exact z2
  -- the container
  obtain ⟨d1, d3, d4, d5, y3⟩ : Inv z (v.box (P n g o)).2 ∧ (v.box (P n g o)).2.reg = v.reg ∧
      (v.box (P n g o)).1 < (v.box (P n g o)).2.next ∧ v.next ≤ (v.box (P n g o)).2.next ∧ Zx v (v.box (P n g o)).2 [] := by
    unfold World.box
    cases hb : (P n g o).box with
    | some b => have := (hP n g o b hb).1; have := h.base; exact ⟨b1, rfl, by dsimp only; omega, Nat.le_refl _, .refl v⟩
    | none =>
      obtain ⟨n1, _, _, n4, n5, n6⟩ := b1.new .fragment
      exact ⟨n1, rfl, by dsimp only; rw [n4]; omega, by dsimp only; rw [n4]; omega, zx_same n6 n5 (by rw [n4]; omega)⟩
  have hnb : ∀ q, ∀ c ∈ (v.box (P n g o)).2.reg q, c.node ≠ (v.box (P n g o)).1 := fun q c hc e => by
    rw [d3, c3] at hc
    have h1 := h.lt q c hc
    unfold World.box at e
    cases e2 : (P n g o).box with
    | some b' => have := (hP n g o b' e2).1; rw [e2] at e; dsimp only at e; omega
    | none => rw [e2] at e; dsimp only at e; omega
  generalize (v.box (P n g o)).1 = b at d4 hnb ⊢
  generalize (v.box (P n g o)).2 = u at d1 d3 d4 d5 y3 hnb ⊢
  -- the markers
  obtain ⟨e1, e2, _, e4, e5, e6, e7, _, _⟩ := d1.append (markerKind g) d4 hnb
  have y4 := append_z d1 (markerKind g) d4 hnb
  obtain ⟨f1, f2, _, f4, f5, f6, f7, _, _⟩ := e1.append (markerKind g) (p := b) (by rw [e5]; omega) (by rw [e6]; exact hnb)
  have y5 := append_z e1 (markerKind g) (p := b) (by rw [e5]; omega) (by rw [e6]; exact hnb)
  rw [e5] at f1 f2 f4 f5 f6 f7 y5
  generalize (u.new (markerKind g)).app b u.next = v2 at e1 e2 e4 e5 e6 e7 y4 f1 f2 f4 f5 f6 f7 y5 ⊢
  generalize (v2.new (markerKind g)).app b (u.next + 1) = v3 at f1 f2 f4 f5 f6 f7 y5 ⊢
  have y6 : Zx v v3 [] := (y3.trans y4).trans y5
  obtain ⟨r1, r2⟩ := register_z (c := ⟨r, g, w.next, b, u.next, u.next + 1⟩) (L := kidsOf u.st b) (n := u.next) f1 (e4.keep (by omega) f2) f4 (by dsimp only; omega)
    (by dsimp only; rw [f7, ite_eq_left rfl, e7, ite_eq_left rfl]; simp) (by dsimp only; omega)
  refine ⟨⟨Nat.le_trans y1.1 y6.1, fun y hy hn ζ hv hz => ?_⟩, fun ζ hv hz => ?_, r2⟩
  · exact r1 y (by omega) ζ (fun d e => by have := hv d e; omega) (y6.2 y (by omega) hn ζ (hv.le y1.1) (y1.2 y hy hn ζ hv hz))
  · exact r1 w.next (by omega) ζ (fun d e => by have := hv d e; omega) (y6.2 w.next (by omega) (by simp) ζ (hv.le y1.1) (y2 ζ hz))

/-! ## Synchronization -/

/-- What is between the markers of a registered crossing is its content, and the end marker. -/
theorem zn_content (h : Inv z w) {c : Cr} (hc : c ∈ w.reg c.box) (y : Nat) : Zn w c y ↔ y ∈ content (kidsOf w.st c.box) c ∨ y = c.stop := by
  have hn := h.tree.nodup c.box
  obtain ⟨A, B, e⟩ := infix_of.mp ((h.laid c.box).lay hn |>.at c hc).1
  unfold Zn
  unfold block at e
  generalize content (kidsOf w.st c.box) c = M at e ⊢
  rw [e] at hn ⊢
  have e1 : A ++ (c.start :: (M ++ [c.stop]) ++ B) = A ++ c.start :: (M ++ c.stop :: B) := by simp
  have e2 : A ++ c.start :: (M ++ c.stop :: B) = (A ++ c.start :: M) ++ c.stop :: B := by simp
  rw [e1] at hn ⊢
  have hn2 := hn; rw [e2] at hn2
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hy : y = c.stop
    · exact .inr hy
    · have h2 := h2.resolve_left hy
      rw [e2, pair_right hn2 hy] at h2
      by_cases hs : c.start = y
      · subst hs; exact absurd h1 (not_pair_self hn)
      · have h1 := (pair_left hn hs).mp h1
        rcases List.mem_append.mp h2 with h2 | h2
        · exact absurd rfl ((List.nodup_append.mp hn).2.2 y h2 y (List.mem_cons_of_mem _ h1))
        · exact .inl ((List.mem_cons.mp h2).resolve_left (Ne.symm hs))
  · intro hy
    have hm : y ∈ M ++ c.stop :: B := by rcases hy with hy | hy <;> simp [hy]
    have hs : c.start ≠ y := fun e => by
      have := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1; exact this (e ▸ hm)
    refine ⟨(pair_left hn hs).mpr hm, ?_⟩
    by_cases hy' : y = c.stop
    · exact .inl hy'
    · refine .inr ?_
      rw [e2, pair_right hn2 hy']
      simp [hy.resolve_right hy']

/-- **Synchronization leaves every node between the markers where it was.** -/
theorem Same.zx (h : Same w w1) (hi : Inv z w) (hi' : Inv z w1) : Zx w w1 [] := by
  refine ⟨Nat.le_of_eq h.next.symm, fun y _ _ ζ _ hz c hc => ?_⟩
  have hc' := (h.reg _).mem_iff.mp hc
  rw [zn_content hi' hc, h.content _ c hc', ← zn_content hi hc']
  exact hz c hc'

end

/-! ## Instances -/

section
variable {E : Type} {z : Cfg} {w w1 w2 : World} {D : List Nat} {p : Nat}

/-- **The nodes of an instance are between the markers of the crossings that they were rendered in**: `ζ` is the crossing around the node that the
    instance is rendered in, if this is a container, and otherwise none. -/
def Zo (w : World) : Option Cr → Inst E → Prop
  | _, .nil => True
  | ζ, .seq a b => Zo w ζ a ∧ Zo w ζ b
  | ζ, .text n _ => Z w ζ n
  | ζ, .elem n m _ k => Z w ζ n ∧ Z w none m ∧ Zo w none k
  | ζ, .here k => Zo w ζ k
  | ζ, .cross c k => Z w ζ c.node ∧ Zo w (some c) k
  | ζ, .cond m _ _ _ _ k => Z w ζ m ∧ Zo w ζ k
  | ζ, .each m _ _ its => Z w ζ m ∧ Zo w ζ its
  | ζ, .item _ a rest => Zo w ζ a ∧ Zo w ζ rest

theorem Zo.tops : ∀ (i : Inst E) (ζ : Option Cr), Zo w ζ i → ∀ x ∈ tops i, Z w ζ x
  | .nil, _, _, x, h => by simp [Pkg22CustomRenderers08.tops] at h
  | .seq a b, ζ, o, x, h => (List.mem_append.mp h).elim (o.1.tops a ζ x) (o.2.tops b ζ x)
  | .text n _, _, o, x, h => by rw [List.mem_singleton.mp h]; exact o
  | .elem n m _ k, _, o, x, h => by rw [List.mem_singleton.mp h]; exact o.1
  | .here k, ζ, o, x, h => Zo.tops k ζ o x h
  | .cross c k, _, o, x, h => by rw [List.mem_singleton.mp h]; exact o.1
  | .cond m _ _ _ _ k, ζ, o, x, h => (List.mem_append.mp h).elim (o.2.tops k ζ x) fun h => by rw [List.mem_singleton.mp h]; exact o.1
  | .each m _ _ k, ζ, o, x, h => (List.mem_append.mp h).elim (o.2.tops k ζ x) fun h => by rw [List.mem_singleton.mp h]; exact o.1
  | .item _ a b, ζ, o, x, h => (List.mem_append.mp h).elim (o.1.tops a ζ x) (o.2.tops b ζ x)

theorem Zo.keep (hx : Zx w w1 D) : ∀ (i : Inst E) (ζ : Option Cr), Zv w ζ → Zo w ζ i → (∀ x ∈ nodes i, x < w.next ∧ x ∉ D) → Zo w1 ζ i
  | .nil, _, _, _, _ => trivial
  | .seq a b, ζ, v, o, hd => ⟨o.1.keep hx a ζ v fun x h => hd x (by simp [nodes, h]), o.2.keep hx b ζ v fun x h => hd x (by simp [nodes, h])⟩
  | .text n _, ζ, v, o, hd => have := hd n (by simp [nodes]); hx.2 n this.1 this.2 ζ v o
  | .elem n m _ k, ζ, v, o, hd =>
    have h1 := hd n (by simp [nodes])
    have h2 := hd m (by simp [nodes])
    ⟨hx.2 n h1.1 h1.2 ζ v o.1, hx.2 m h2.1 h2.2 none .none o.2.1, o.2.2.keep hx k none .none fun x h => hd x (by simp [nodes, h])⟩
  | .here k, ζ, v, o, hd => Zo.keep hx k ζ v o hd
  | .cross c k, ζ, v, o, hd =>
    have h1 := hd c.node (by simp [nodes])
    ⟨hx.2 _ h1.1 h1.2 ζ v o.1, o.2.keep hx k (some c) (fun d e => by cases e; exact (hd c.stop (by simp [nodes])).1) fun x h => hd x (by simp [nodes, h])⟩
  | .cond m _ _ _ _ k, ζ, v, o, hd =>
    have h1 := hd m (by simp [nodes])
    ⟨hx.2 m h1.1 h1.2 ζ v o.1, o.2.keep hx k ζ v fun x h => hd x (by simp [nodes, h])⟩
  | .each m _ _ k, ζ, v, o, hd =>
    have h1 := hd m (by simp [nodes])
    ⟨hx.2 m h1.1 h1.2 ζ v o.1, o.2.keep hx k ζ v fun x h => hd x (by simp [nodes, h])⟩
  | .item _ a b, ζ, v, o, hd => ⟨o.1.keep hx a ζ v fun x h => hd x (by simp [nodes, h]), o.2.keep hx b ζ v fun x h => hd x (by simp [nodes, h])⟩

theorem zo_ofL {ζ : Option Cr} (a b : List (String × Inst E)) : Zo w ζ (ofL (a ++ b)) ↔ Zo w ζ (ofL a) ∧ Zo w ζ (ofL b) := by
  induction a with
  | nil => simp [ofL, Zo]
  | cons x a ih => obtain ⟨k, i⟩ := x; simp [ofL, Zo, ih, and_assoc]

/-! ## Teardown -/

theorem two_z (a b : Inst E) (iha : ∀ w : World, Inv z w → Wk w a → (nodes a).Nodup → (∀ x ∈ nodes a, x < w.next) → Zx w (fin a w) (nodes a))
    (ihb : ∀ w : World, Inv z w → Wk w b → (nodes b).Nodup → (∀ x ∈ nodes b, x < w.next) → Zx w (fin b w) (nodes b))
    (w : World) (h : Inv z w) (o : Wk w a ∧ Wk w b) (hn : (nodes a ++ nodes b).Nodup) (hl : ∀ x ∈ nodes a ++ nodes b, x < w.next) :
      Zx w (fin b (fin a w)) (nodes a ++ nodes b) := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
  obtain ⟨a1, a2⟩ := fin_ok a w h o.1 n1 fun x hx => hl x (by simp [hx])
  have hle := a2.le
  exact (iha w h o.1 n1 fun x hx => hl x (by simp [hx])).trans
    (ihb _ a1 (o.2.keep a2 b fun x hx => ⟨hl x (by simp [hx]), fun h => n3 x h x hx rfl⟩) n2 fun x hx => by have := hl x (by simp [hx]); omega)

theorem fin_z : ∀ (i : Inst E) (w : World), Inv z w → Wk w i → (nodes i).Nodup → (∀ x ∈ nodes i, x < w.next) → Zx w (fin i w) (nodes i)
  | .nil, w, _, _, _, _ => .refl w
  | .seq a b, w, h, o, hn, hl => two_z a b (fin_z a) (fin_z b) w h o hn hl
  | .text n _, w, _, _, _, _ => (Zx.refl w).mono (by simp)
  | .elem n m _ k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons] at hn
    exact (fin_z k w h o hn.2.2 fun x hx => hl x (by simp [nodes, hx])).mono fun x hx _ => by simp [nodes, hx]
  | .here k, w, h, o, hn, hl => fin_z k w h o hn hl
  | .cross c k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or] at hn
    have hl' : ∀ x ∈ nodes k, x < w.next := fun x hx => hl x (by simp [nodes, hx])
    obtain ⟨a1, a2⟩ := fin_ok k w h o.2.2 hn.2.2.2 hl'
    have hc := a2.old _ _ o.1 (hl _ (by simp [nodes])) hn.1.2.2
    obtain ⟨b1, b2, b3, b4⟩ := a1.unregister hc
    have hle := a2.le
    have d := drop_z (c.start :: (tops k ++ [c.stop])) _ b1 fun x hx => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact b3
      · have := hl' x (tops_nodes k x hx)
        exact ((o.2.1 x hx).keep this a2).keep (by omega) b2
      · exact b4
    refine (((fin_z k w h o.2.2 hn.2.2.2 hl').trans (unregister_z c)).trans d).mono fun x hx _ => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [nodes, List.mem_cons]
    rcases hx with hx | hx | hx | hx
    · simp [hx]
    · simp [hx]
    · simp [tops_nodes k x hx]
    · simp [hx]
  | .cond m _ _ _ _ k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons] at hn
    exact (fin_z k w h o hn.2 fun x hx => hl x (by simp [nodes, hx])).mono fun x hx _ => by simp [nodes, hx]
  | .each m _ _ k, w, h, o, hn, hl => by
    simp only [nodes, List.nodup_cons] at hn
    exact (fin_z k w h o hn.2 fun x hx => hl x (by simp [nodes, hx])).mono fun x hx _ => by simp [nodes, hx]
  | .item _ a b, w, h, o, hn, hl => two_z a b (fin_z a) (fin_z b) w h o hn hl

theorem kill_z (h : Inv z w) {i : Inst E} (o : Own w p i) (hn : (nodes i).Nodup) : Zx w (kill i w) (nodes i) := by
  have hl := o.lt h i p
  have ho : ∀ x ∈ tops i, Plain w x := fun x hx => (o.tops i p x hx).2
  obtain ⟨a1, a2, a3⟩ := drop_ok (tops i) w h ho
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
  exact ((drop_z (tops i) w h ho).trans (fin_z i _ a1 hw hn fun x hx => by have := hl x hx; omega)).mono
    fun x hx _ => (List.mem_append.mp hx).elim (tops_nodes i x) id

/-! ## Rendering and updating -/

/-- The result of rendering or updating, with where the nodes are. -/
def Rz (w w' : World) (ζ : Option Cr) (i : Inst E) (N : List Nat) : Prop := Zx w w' N ∧ Zo w' ζ i

/-- Two results, one after the other. -/
theorem Rz.pair {i j : Inst E} {N M : List Nat} {ζ : Option Cr} (h1 : Rz w w1 ζ i N) (h2 : Rz w1 w2 ζ j M) (r1 : Res z w w1 p i N) (hv : Zv w ζ)
    (hM : ∀ x ∈ M, x < w.next ∧ x ∉ N) : Zx w w2 (N ++ M) ∧ Zo w2 ζ i ∧ Zo w2 ζ j := by
  refine ⟨h1.1.trans h2.1, h1.2.keep h2.1 i ζ (hv.keep h1.1) fun x hx => ⟨r1.own.lt r1.inv i p x hx, fun hm => ?_⟩, h2.2⟩
  have := hM x hm
  rcases r1.mem x hx with h | h
  · exact this.2 h
  · omega

theorem arr_z {go : E → World → World × Inst E} {m : Nat} {o : Option Nat} {ζ : Option Cr}
    (hgo : ∀ σ w, Inv z w → parOf w.st m = some p → Around z w o p → Res z w (go σ w).1 p (go σ w).2 [])
    (hgz : ∀ σ w, Inv z w → parOf w.st m = some p → Around z w o p → Zv w ζ → Z w ζ m → Rz w (go σ w).1 ζ (go σ w).2 []) :
    ∀ (l : List (String × E)) (rem done : List (String × Inst E)) (w : World), Inv z w → parOf w.st m = some p → Around z w o p →
      Own w p (ofL (done ++ rem)) → m ∉ nodes (ofL (done ++ rem)) → Zv w ζ → Z w ζ m → Zo w ζ (ofL (done ++ rem)) →
        Rz w (arr go m l rem done w).1 ζ (ofL (arr go m l rem done w).2) []
  | [], rem, done, w, _, _, _, _, _, _, _, hz => ⟨.refl w, hz⟩
  | (key, σ) :: l, rem, done, w, h, hm, hA, hO, hmn, hv, hzm, hz => by
    have hml := h.tree.lt_next hm
    have hp : p < w.next := by have := h.tree.lt _ _ hm; omega
    unfold arr
    cases e : pull key rem with
    | some x =>
      obtain ⟨a, rem'⟩ := x
      obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem a _ e
      dsimp only
      have hoa : Own w p a ∧ Own w p (ofL ((done ++ [(key, a)]) ++ (A ++ B))) := by
        simp only [own_ofL, ofL, Own] at hO ⊢; exact ⟨hO.2.2.1, ⟨hO.1, hO.2.2.1, trivial⟩, hO.2.1, hO.2.2.2⟩
      have hza : Zo w ζ a ∧ Zo w ζ (ofL ((done ++ [(key, a)]) ++ (A ++ B))) := by
        simp only [zo_ofL, ofL, Zo] at hz ⊢; exact ⟨hz.2.2.1, ⟨hz.1, hz.2.2.1, trivial⟩, hz.2.1, hz.2.2.2⟩
      have hmn' : m ∉ nodes a ∧ m ∉ nodes (ofL ((done ++ [(key, a)]) ++ (A ++ B))) := by
        simp only [nodes_ofL, ofL, nodes, List.mem_append, List.not_mem_nil, or_false, not_or] at hmn ⊢
        exact ⟨hmn.2.2.1, ⟨hmn.1, hmn.2.2.1⟩, hmn.2.1, hmn.2.2.2⟩
      have hta : ∀ x ∈ tops a, Plain w x ∧ parOf w.st x = some p := fun x hx => ⟨(hoa.1.tops a p x hx).2, (hoa.1.tops a p x hx).1⟩
      obtain ⟨m1, m2⟩ := moves_ok (tops a) w h hm hta
      have mz := moves_z (ζ := ζ) (tops a) w h hm hta (fun hx => hmn'.1 (tops_nodes a m hx)) hzm (hza.1.tops a ζ)
      have ih := arr_z hgo hgz l (A ++ B) (done ++ [(key, a)]) _ m1 (by rw [m2.par m hml (by simp)]; exact hm)
        (hA.keep h hp m2) (hoa.2.keep h m2 _ p (by simp)) hmn'.2 (hv.keep mz) (mz.2 m hml (by simp) ζ hv hzm)
        (hza.2.keep mz _ ζ hv fun x hx => ⟨hoa.2.lt h _ p x hx, by simp⟩)
      exact ⟨mz.trans ih.1, ih.2⟩
    | none =>
      dsimp only
      have g := hgo σ w h hm hA
      have gz := hgz σ w h hm hA hv hzm
      have hO' := hO.keep h g.ext _ p (by simp)
      have hz' := hz.keep gz.1 _ ζ hv fun x hx => ⟨hO.lt h _ p x hx, by simp⟩
      have ih := arr_z hgo hgz l rem (done ++ [(key, (go σ w).2)]) _ g.inv (by rw [g.ext.par m hml (by simp)]; exact hm)
        (hA.keep h hp g.ext) (by simp only [own_ofL, ofL, Own] at hO' ⊢; exact ⟨⟨hO'.1, g.own, trivial⟩, hO'.2⟩)
        (by
          simp only [nodes_ofL, ofL, nodes, List.mem_append, List.not_mem_nil, or_false, not_or] at hmn ⊢
          refine ⟨⟨hmn.1, fun hx => ?_⟩, hmn.2⟩
          have := (g.mem m hx).resolve_left (by simp); omega)
        (hv.keep gz.1) (gz.1.2 m hml (by simp) ζ hv hzm)
        (by simp only [zo_ofL, ofL, Zo] at hz' ⊢; exact ⟨⟨hz'.1, gz.2, trivial⟩, hz'.2⟩)
      exact ⟨gz.1.trans ih.1, ih.2⟩

/-- **Rendering before the anchor `a` puts all content between the markers where `a` is.** -/
theorem mk_z {P : Answers} (hP : Fits z P) (t : Tm E) : ∀ (r : Rd) (o : Option Nat) (σ : E) (a : Nat) (w : World) (p : Nat) (ζ : Option Cr), Inv z w →
    parOf w.st a = some p → Around z w o p → Zv w ζ → Z w ζ a → Rz w (mk P t r o σ a w).1 ζ (mk P t r o σ a w).2 [] := by
  induction t with
  | nil => intro r o σ a w p ζ _ _ _ _ _; exact ⟨.refl w, trivial⟩
  | seq x y ihx ihy =>
    intro r o σ a w p ζ h ha hA hv hz
    have hl := h.tree.lt_next ha
    have hp : p < w.next := by have := h.tree.lt _ _ ha; omega
    have h1 := mk_ok hP x r o σ a w p h ha hA
    have z1 := ihx r o σ a w p ζ h ha hA hv hz
    have z2 := ihy r o σ a _ p ζ h1.inv (by rw [h1.ext.par a hl (by simp)]; exact ha) (hA.keep h hp h1.ext) (hv.keep z1.1) (z1.1.2 a hl (by simp) ζ hv hz)
    obtain ⟨c1, c2⟩ := Rz.pair z1 z2 h1 hv (by simp)
    exact ⟨c1, c2⟩
  | text e =>
    intro r o σ a w p ζ h ha _ _ hz
    obtain ⟨z1, z2⟩ := add_z h (.text (e σ)) ha
    exact ⟨z1, z2 ζ hz⟩
  | elem name k ih =>
    intro r o σ a w p ζ h ha hA hv hz
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, _, _⟩ := h.add (.element name) ha
    obtain ⟨z1, z2⟩ := add_z h (.element name) ha
    have hn : ∀ b, ∀ c ∈ (w.add (.element name) a).reg b, c.node ≠ w.next := fun b c hc => by rw [a6] at hc; have := h.lt b c hc; omega
    obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _⟩ := a1.append cm (p := w.next) (by omega) hn
    have z3 := append_z a1 cm (p := w.next) (by omega) hn
    unfold mk
    dsimp only
    rw [a5] at b1 b2 b3 b4 b5 b6 z3
    generalize ((w.add (.element name) a).new cm).app w.next (w.next + 1) = v at b1 b2 b3 b4 b5 b6 z3 ⊢
    have hx := a2.trans b2
    have hzx := z1.trans z3
    have hpn : parOf v.st w.next = some p := by rw [b2.par w.next (by omega) (by simp)]; exact a3
    have hzm : Z v none (w.next + 1) := fun c hc => iff_of_false (fun hz => by
      have h1 := (b1.tree.mem _ _).mpr (hz.1.subset (by simp) : w.next + 1 ∈ kidsOf v.st c.box)
      rw [b3] at h1
      rw [b6, a6] at hc
      have := h.tree.lt _ _ (h.mark hc).1; have := h.tree.lt_next (h.mark hc).1
      have := Option.some.inj h1
      omega) (by simp)
    have hA' := (hA.keep h hp hx).child hpn h.base
    have g := mk_ok hP k r o σ (w.next + 1) v w.next b1 b3 hA'
    have gz := ih r o σ (w.next + 1) v w.next none b1 b3 hA' .none hzm
    have hv1 := hv.keep z1
    exact ⟨hzx.trans gz.1, gz.1.2 w.next (by omega) (by simp) ζ (hv.keep hzx) (z3.2 w.next (by omega) (by simp) ζ hv1 (z2 ζ hz)),
      gz.1.2 (w.next + 1) (by omega) (by simp) none .none hzm, gz.2⟩
  | place g k ih =>
    intro r o σ a w p ζ h ha hA hv hz
    unfold mk
    split
    · exact ih r o σ a w p ζ h ha hA hv hz
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cross_ok hP h ha hA r g w.calls
      obtain ⟨z1, z2, z3⟩ := cross_z hP h ha r g w.calls o
      dsimp only at c1 c2 c3 c4 c5 c6 c7 z1 z2 z3 ⊢
      generalize w.cross r g (P w.calls g o) a = q at c1 c2 c3 c4 c5 c6 c7 z1 z2 z3 ⊢
      have gz := ih g (some q.2.box) σ q.2.stop q.1 q.2.box (some q.2) c1 c5 c7 (fun d e => by cases e; exact c6.2.2.2) z3
      exact ⟨z1.trans gz.1, gz.1.2 _ (by omega) (by simp) ζ (hv.keep z1) (z2 ζ hv hz), gz.2⟩
  | cond c x y ihx ihy =>
    intro r o σ a w p ζ h ha hA hv hz
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    obtain ⟨a1, a2, a3, _, a5, _⟩ := h.add cm ha
    obtain ⟨z1, z2⟩ := add_z h cm ha
    unfold mk
    dsimp only
    have g : Rz (w.add cm a) (if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)).1 ζ
        (if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)).2 [] := by
      split
      · exact ihx r o σ w.next _ p ζ a1 a3 (hA.keep h hp a2) (hv.keep z1) (z2 ζ hz)
      · exact ihy r o σ w.next _ p ζ a1 a3 (hA.keep h hp a2) (hv.keep z1) (z2 ζ hz)
    generalize (if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)) = q at g ⊢
    exact ⟨z1.trans g.1, g.1.2 w.next (by omega) (by simp) ζ (hv.keep z1) (z2 ζ hz), g.2⟩
  | each items k ih =>
    intro r o σ a w p ζ h ha hA hv hz
    have hp : p < w.next := by have := h.tree.lt _ _ ha; have := h.tree.lt_next ha; omega
    obtain ⟨a1, a2, a3, _, a5, _⟩ := h.add cm ha
    obtain ⟨z1, z2⟩ := add_z h cm ha
    unfold mk
    dsimp only
    have g := arr_z (o := o) (ζ := ζ) (go := fun σ w' => mk P k r o σ w.next w') (m := w.next) (fun σ w' h' hm hA' => mk_ok hP k r o σ w.next w' p h' hm hA')
      (fun σ w' h' hm hA' hv' hz' => ih r o σ w.next w' p ζ h' hm hA' hv' hz')
      (items σ) [] [] _ a1 a3 (hA.keep h hp a2) trivial (by simp [ofL, nodes]) (hv.keep z1) (z2 ζ hz) trivial
    generalize arr (fun σ w' => mk P k r o σ w.next w') w.next (items σ) [] [] (w.add cm a) = q at g ⊢
    exact ⟨z1.trans g.1, g.1.2 w.next (by omega) (by simp) ζ (hv.keep z1) (z2 ζ hz), g.2⟩

/-- **Updating keeps all content between the markers of its crossing.** -/
theorem upd_z {P : Answers} (hP : Fits z P) (i : Inst E) :
    (∀ (r : Rd) (o : Option Nat) (σ : E) (w : World) (p : Nat) (ζ : Option Cr), Inv z w → Own w p i → (nodes i).Nodup → (∀ x ∈ nodes i, z.base ≤ x) → p < w.next →
      Around z w o p → Zv w ζ → Zo w ζ i → Rz w (upd P i r o σ w).1 ζ (upd P i r o σ w).2 (nodes i)) ∧
    ∀ (r : Rd) (o : Option Nat) (l : List (String × E)) (w : World) (p : Nat) (ζ : Option Cr), Inv z w → Own w p i → (nodes i).Nodup → (∀ x ∈ nodes i, z.base ≤ x) →
      p < w.next → Around z w o p → Zv w ζ → Zo w ζ i → Rz w (updIts P i r o l w).1 ζ (ofL (updIts P i r o l w).2) (nodes i) := by
  have none_ : ∀ (w : World) (ζ : Option Cr) (N : List Nat), Rz w w ζ (ofL ([] : List (String × Inst E))) N := fun w ζ N =>
    ⟨(Zx.refl w).mono (by simp), trivial⟩
  induction i with
  | nil => exact ⟨fun r o σ w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
  | seq a b iha ihb =>
    refine ⟨fun r o σ w p ζ h hO hn hb hp hA hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    have hl := hO.lt h _ p
    have h1 := (upd_both hP a).1 r o σ w p h hO.1 n1 (fun x hx => hb x (by simp [nodes, hx])) hp hA
    have z1 := iha.1 r o σ w p ζ h hO.1 n1 (fun x hx => hb x (by simp [nodes, hx])) hp hA hv hz.1
    have hle := h1.ext.le
    have hd : ∀ x ∈ nodes b, x < w.next ∧ x ∉ nodes a := fun x hx => ⟨hl x (by simp [nodes, hx]), fun h => n3 x h x hx rfl⟩
    have z2 := ihb.1 r o σ _ p ζ h1.inv (hO.2.keep h h1.ext b p fun x hx => (hd x hx).2) n2 (fun x hx => hb x (by simp [nodes, hx])) (by omega)
      (hA.keep h hp h1.ext) (hv.keep z1.1) (hz.2.keep z1.1 b ζ hv hd)
    obtain ⟨c1, c2⟩ := Rz.pair z1 z2 h1 hv hd
    exact ⟨c1, c2⟩
  | text n e =>
    refine ⟨fun r o σ w p ζ h hO _ _ _ _ hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    have a2 := setText_z (w := w) n (e σ)
    exact ⟨a2.mono (by simp), a2.2 n (h.tree.lt_next hO.1) (by simp) ζ hv hz⟩
  | elem n m name k ih =>
    refine ⟨fun r o σ w p ζ h hO hn hb hp hA hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or] at hn
    have hl := hO.lt h _ p
    have hln := hl n (by simp [nodes]); have hlm := hl m (by simp [nodes])
    have g := ih.1 r o σ w n none h hO.2.2 hn.2.2 (fun x hx => hb x (by simp [nodes, hx])) hln (hA.child hO.1.1 (hb n (by simp [nodes]))) .none hz.2.2
    exact ⟨g.1.mono fun x hx _ => by simp [nodes, hx], g.1.2 n hln hn.1.2 ζ hv hz.1, g.1.2 m hlm hn.2.1 none .none hz.2.1, g.2⟩
  | here k ih =>
    refine ⟨fun r o σ w p ζ h hO hn hb hp hA hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    exact ih.1 r o σ w p ζ h hO hn hb hp hA hv hz
  | cross c k ih =>
    refine ⟨fun r o σ w p ζ h hO hn hb hp hA hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or] at hn
    have hl := hO.lt h _ p
    have hbx : c.box < w.next := by have := h.tree.lt _ _ (h.mark hO.2.1).1; have := h.tree.lt_next (h.mark hO.2.1).1; omega
    have g := ih.1 c.guest (some c.box) σ w c.box (some c) h hO.2.2 hn.2.2.2 (fun x hx => hb x (by simp [nodes, hx])) hbx (h.around hO.2.1)
      (fun d e => by cases e; exact hl c.stop (by simp [nodes])) hz.2
    exact ⟨g.1.mono fun x hx _ => by simp [nodes, hx], g.1.2 _ (hl c.node (by simp [nodes])) hn.1.2.2 ζ hv hz.1, g.2⟩
  | cond m b c x y k ih =>
    refine ⟨fun r o σ w p ζ h hO hn hb hp hA hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have hlm := h.tree.lt_next hO.1.1
    unfold upd
    split
    · have g := ih.1 r o σ w p ζ h hO.2 n2 (fun x hx => hb x (by simp [nodes, hx])) hp hA hv hz.2
      exact ⟨g.1.mono fun x hx _ => by simp [nodes, hx], g.1.2 m hlm n1 ζ hv hz.1, g.2⟩
    · obtain ⟨k1, k2⟩ := kill_ok h hO.2 n2
      have kz := kill_z h hO.2 n2
      have hm := hO.1.keep h k2 n1
      have hzm := kz.2 m hlm n1 ζ hv hz.1
      have g := mk_z hP (if c σ then x else y) r o σ m _ p ζ k1 hm.1 (hA.keep h hp k2) (hv.keep kz) hzm
      have hle := k2.le
      exact ⟨(kz.trans g.1).mono fun x hx _ => by simp at hx; simp [nodes, hx], g.1.2 m (by omega) (by simp) ζ (hv.keep kz) hzm, g.2⟩
  | each m items t its ih =>
    refine ⟨fun r o σ w p ζ h hO hn hb hp hA hv hz => ?_, fun r o l w p ζ _ _ _ _ _ _ _ _ => none_ w ζ _⟩
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have hlm := h.tree.lt_next hO.1.1
    have hb' : ∀ x ∈ nodes its, z.base ≤ x := fun x hx => hb x (by simp [nodes, hx])
    have u := (upd_both hP its).2 r o (items σ) w p h hO.2 n2 hb' hp hA
    have uz := ih.2 r o (items σ) w p ζ h hO.2 n2 hb' hp hA hv hz.2
    obtain ⟨t1, t2⟩ := u.top h hO.1 n1
    have hle := u.ext.le
    have hzm := uz.1.2 m hlm n1 ζ hv hz.1
    have g := arr_z (o := o) (ζ := ζ) (go := fun σ w => mk P t r o σ m w) (m := m) (fun σ w' h' hm hA' => mk_ok hP t r o σ m w' p h' hm hA')
      (fun σ w' h' hm hA' hv' hz' => mk_z hP t r o σ m w' p ζ h' hm hA' hv' hz')
      (items σ) (updIts P its r o (items σ) w).2 [] _ u.inv t1.1 (hA.keep h hp u.ext) u.own t2 (hv.keep uz.1) hzm uz.2
    unfold upd
    dsimp only
    exact ⟨(uz.1.trans g.1).mono fun x hx _ => by simp at hx; simp [nodes, hx], g.1.2 m (by omega) (by simp) ζ (hv.keep uz.1) hzm, g.2⟩
  | item key a rest iha ihr =>
    refine ⟨fun r o σ w p ζ h hO hn _ _ _ _ hz => ⟨(Zx.refl w).mono (by simp), hz⟩, fun r o l w p ζ h hO hn hb hp hA hv hz => ?_⟩
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    have hl := hO.lt h _ p
    have hd : ∀ x ∈ nodes rest, x < w.next ∧ x ∉ nodes a := fun x hx => ⟨hl x (by simp [nodes, hx]), fun h => n3 x h x hx rfl⟩
    unfold updIts
    cases e : l.lookup key with
    | none =>
      dsimp only
      obtain ⟨k1, k2⟩ := kill_ok h hO.1 n1
      have kz := kill_z h hO.1 n1
      have hle := k2.le
      have g := ihr.2 r o l _ p ζ k1 (hO.2.keep h k2 rest p fun x hx => (hd x hx).2) n2 (fun x hx => hb x (by simp [nodes, hx])) (by omega) (hA.keep h hp k2)
        (hv.keep kz) (hz.2.keep kz rest ζ hv hd)
      exact ⟨kz.trans g.1, g.2⟩
    | some σ =>
      dsimp only
      have h1 := (upd_both hP a).1 r o σ w p h hO.1 n1 (fun x hx => hb x (by simp [nodes, hx])) hp hA
      have z1 := iha.1 r o σ w p ζ h hO.1 n1 (fun x hx => hb x (by simp [nodes, hx])) hp hA hv hz.1
      have hle := h1.ext.le
      have z2 := ihr.2 r o l _ p ζ h1.inv (hO.2.keep h h1.ext rest p fun x hx => (hd x hx).2) n2 (fun x hx => hb x (by simp [nodes, hx])) (by omega)
        (hA.keep h hp h1.ext) (hv.keep z1.1) (hz.2.keep z1.1 rest ζ hv hd)
      obtain ⟨c1, c2⟩ := Rz.pair z1 z2 h1 hv hd
      exact ⟨c1, c2⟩

/-! ## The crossings of an instance -/

/-- The crossings that an instance has, at any depth, with the nodes that are rendered at the top of their contents. -/
def crossings : Inst E → List (Cr × List Nat)
  | .seq a b => crossings a ++ crossings b
  | .elem _ _ _ k => crossings k
  | .here k => crossings k
  | .cross c k => (c, tops k) :: crossings k
  | .cond _ _ _ _ _ k => crossings k
  | .each _ _ _ its => crossings its
  | .item _ a rest => crossings a ++ crossings rest
  | _ => []

/-- **Every crossing of an instance is registered with its container, and all nodes of its content are there between its markers.** -/
theorem crossings_held (h : Inv z w) : ∀ (i : Inst E) (p : Nat) (ζ : Option Cr), Own w p i → Zo w ζ i →
    ∀ q ∈ crossings i, q.1 ∈ w.reg q.1.box ∧ ∀ x ∈ q.2, x ∈ content (kidsOf w.st q.1.box) q.1
  | .nil, _, _, _, _, q, hq => by cases hq
  | .text _ _, _, _, _, _, q, hq => by cases hq
  | .seq a b, p, ζ, o, hz, q, hq => (List.mem_append.mp hq).elim (crossings_held h a p ζ o.1 hz.1 q) (crossings_held h b p ζ o.2 hz.2 q)
  | .elem n _ _ k, _, _, o, hz, q, hq => crossings_held h k n none o.2.2 hz.2.2 q hq
  | .here k, p, ζ, o, hz, q, hq => crossings_held h k p ζ o hz q hq
  | .cross c k, _, _, o, hz, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨o.2.1, fun x hx => ?_⟩
      have h1 := (hz.2.tops k _ x hx c o.2.1).mpr rfl
      exact ((zn_content h o.2.1 x).mp h1).resolve_right ((o.2.2.tops k _ x hx).2 _ c o.2.1).2
    · exact crossings_held h k c.box (some c) o.2.2 hz.2 q hq
  | .cond _ _ _ _ _ k, p, ζ, o, hz, q, hq => crossings_held h k p ζ o.2 hz.2 q hq
  | .each _ _ _ k, p, ζ, o, hz, q, hq => crossings_held h k p ζ o.2 hz.2 q hq
  | .item _ a b, p, ζ, o, hz, q, hq => (List.mem_append.mp hq).elim (crossings_held h a p ζ o.1 hz.1 q) (crossings_held h b p ζ o.2 hz.2 q)

end

end SvelteElements.Pkg22CustomRenderers08
