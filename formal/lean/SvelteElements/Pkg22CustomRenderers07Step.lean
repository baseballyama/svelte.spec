/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": what an instance is on the stores, and
  steps of a region.

  * `ids`, `crs`: all nodes that an instance owns, in the stores of all its renderers, and its crossings;
  * `Good st r o i`: the stores hold the nodes of the instance `i`, whose top nodes belong to the renderer `r` and
    have the parent `o`: each node has the kind, the children and the parent that the instance says. The content of a
    crossing is in the container, in the store of the guest, after the nodes that the container had and between
    the two markers;
  * `Off`, `Gone`: a node is in content that is removed, when `destroy` is called;
  * `Step w r p pre post i w' i'`: from `w` to `w'` the region of the parent `p` between the children `pre` and
    `post` changed from `i` to `i'`, no other node changed in any store, every node and every crossing that is not in `i'`
    any more is accounted for, and every crossing that ended was removed completely before.
-/
import SvelteElements.Pkg22CustomRenderers07

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements
open SvelteElements.Pkg22CustomRenderers06 (insBefore_at insBefore_none eraseN_at insert_at insert_end detach_at)

set_option autoImplicit false

variable {E : Type}

/-! ## Nodes and crossings of an instance -/

/-- The fragment in which the content of a boundary waits. -/
def Shown.frag : Shown → List Nat
  | .wait v => [v]
  | _ => []

/-- All nodes that an instance owns, of all its renderers. -/
def ids : Inst E → List Nat
  | .nil => []
  | .seq a b => ids a ++ ids b
  | .text n _ _ => [n]
  | .wait n _ _ _ => [n]
  | .elem n m _ k => [n, m] ++ ids k
  | .here _ k => ids k
  | .cross c _ k => [c.node, c.box, c.start, c.stop] ++ (c.old ++ ids k)
  | .cond m _ _ _ _ k => [m] ++ ids k
  | .each m _ _ its => [m] ++ ids its
  | .item _ a rest => ids a ++ ids rest
  | .bnd m _ _ _ _ _ st k q => [m] ++ (st.frag ++ (ids k ++ ids q))

/-- The crossings of an instance. -/
def crs : Inst E → List Cr
  | .seq a b => crs a ++ crs b
  | .elem _ _ _ k => crs k
  | .here _ k => crs k
  | .cross c _ k => [c] ++ crs k
  | .cond _ _ _ _ _ k => crs k
  | .each _ _ _ its => crs its
  | .item _ a rest => crs a ++ crs rest
  | .bnd _ _ _ _ _ _ _ k q => crs k ++ crs q
  | _ => []

/-- Whether an instance is a list of items. -/
def Items : Inst E → Prop
  | .nil => True
  | .item _ _ rest => Items rest
  | _ => False

/-- The stores hold the nodes of an instance whose top nodes belong to the renderer `r` and have the parent `o`. -/
def Good (st : Rd → S) : Rd → Option Nat → Inst E → Prop
  | _, _, .nil => True
  | r, o, .seq a b => Good st r o a ∧ Good st r o b
  | r, o, .text n s _ => st r n = some ⟨.text s, [], o⟩
  | r, o, .wait n s _ _ => st r n = some ⟨.text s, [], o⟩
  | r, o, .elem n m name k => st r n = some ⟨.element name [], tops k ++ [m], o⟩ ∧
      st r m = some ⟨cm.kind, [], some n⟩ ∧ Good st r (some n) k
  | r, o, .here _ k => Good st r o k
  | r, o, .cross c _ k => c.host = r ∧ c.guest ≠ r ∧ st r c.node = some ⟨c.nodeKind.kind, [], o⟩ ∧
      st c.guest c.box = some ⟨c.boxKind.kind, c.old ++ c.start :: (tops k ++ [c.stop]), none⟩ ∧
      (∀ x ∈ c.old, ∃ K : NewKind, st c.guest x = some ⟨K.kind, [], some c.box⟩) ∧
      st c.guest c.start = some ⟨(markerKind c.guest).kind, [], some c.box⟩ ∧
      st c.guest c.stop = some ⟨(markerKind c.guest).kind, [], some c.box⟩ ∧ Good st c.guest (some c.box) k
  | r, o, .cond m _ _ _ _ k => st r m = some ⟨cm.kind, [], o⟩ ∧ Good st r o k
  | r, o, .each m _ _ its => st r m = some ⟨cm.kind, [], o⟩ ∧ Items its ∧ Good st r o its
  | r, o, .item _ a rest => Good st r o a ∧ Good st r o rest
  | r, o, .bnd m _ _ _ _ _ (.wait v) k q => st r m = some ⟨cm.kind, [], o⟩ ∧
      st r v = some ⟨.fragment, tops k, none⟩ ∧ Good st r (some v) k ∧ Good st r o q
  | r, o, .bnd m _ _ _ _ _ _ k q => st r m = some ⟨cm.kind, [], o⟩ ∧ Good st r o k ∧ q = .nil

theorem tops_ids : ∀ (i : Inst E) (n : Nat), (tops i).count n ≤ (ids i).count n
  | .nil, _ => by simp [tops, ids]
  | .seq a b, n => by have := tops_ids a n; have := tops_ids b n; simp only [tops, ids, List.count_append]; omega
  | .text _ _ _, _ => by simp [tops, ids]
  | .wait _ _ _ _, _ => by simp [tops, ids]
  | .elem _ _ _ _, _ => by simp only [tops, ids, List.count_append, List.count_cons, List.count_nil]; omega
  | .here _ k, n => tops_ids k n
  | .cross _ _ _, _ => by simp only [tops, ids, List.count_append, List.count_cons, List.count_nil]; omega
  | .cond _ _ _ _ _ k, n => by have := tops_ids k n; simp only [tops, ids, List.count_append]; omega
  | .each _ _ _ k, n => by have := tops_ids k n; simp only [tops, ids, List.count_append]; omega
  | .item _ a b, n => by have := tops_ids a n; have := tops_ids b n; simp only [tops, ids, List.count_append]; omega
  | .bnd _ _ _ _ _ _ st k q, n => by
    have := tops_ids k n; have := tops_ids q n
    cases st <;> simp only [tops, ids, List.count_append] <;> omega

theorem mem_ids {i : Inst E} {n : Nat} (h : n ∈ tops i) : n ∈ ids i :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (tops_ids i n))

/-! ## Changes that keep an instance -/

theorem Good.frame {st st' : Rd → S} : ∀ (i : Inst E) (r : Rd) (o : Option Nat), Good st r o i →
    (∀ q n, n ∈ ids i → st' q n = st q n) → Good st' r o i
  | .nil, _, _, _, _ => trivial
  | .seq a b, r, o, h, H => by
    simp only [ids, List.mem_append] at H
    exact ⟨h.1.frame a r o fun q n hn => H q n (.inl hn), h.2.frame b r o fun q n hn => H q n (.inr hn)⟩
  | .text n _ _, r, _, h, H => by simp only [Good] at h ⊢; rw [H r n (by simp [ids])]; exact h
  | .wait n _ _ _, r, _, h, H => by simp only [Good] at h ⊢; rw [H r n (by simp [ids])]; exact h
  | .elem n m _ k, r, _, h, H => by
    simp only [Good] at h ⊢
    rw [H r n (by simp [ids]), H r m (by simp [ids])]
    exact ⟨h.1, h.2.1, h.2.2.frame k _ _ fun q n hn => H q n (by simp [ids, hn])⟩
  | .here _ k, r, o, h, H => Good.frame k r o h H
  | .cross c _ k, r, _, h, H => by
    simp only [Good] at h ⊢
    rw [H r c.node (by simp [ids]), H c.guest c.box (by simp [ids]), H c.guest c.start (by simp [ids]),
      H c.guest c.stop (by simp [ids])]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => by rw [H _ x (by simp [ids, hx])]; exact h.2.2.2.2.1 x hx, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.frame k _ _ fun q n hn => H q n (by simp [ids, hn])⟩
  | .cond m _ _ _ _ k, r, _, h, H => by
    simp only [Good] at h ⊢
    rw [H r m (by simp [ids])]
    exact ⟨h.1, h.2.frame k _ _ fun q n hn => H q n (by simp [ids, hn])⟩
  | .each m _ _ k, r, _, h, H => by
    simp only [Good] at h ⊢
    rw [H r m (by simp [ids])]
    exact ⟨h.1, h.2.1, h.2.2.frame k _ _ fun q n hn => H q n (by simp [ids, hn])⟩
  | .item _ a b, r, o, h, H => by
    simp only [ids, List.mem_append] at H
    exact ⟨h.1.frame a r o fun q n hn => H q n (.inl hn), h.2.frame b r o fun q n hn => H q n (.inr hn)⟩
  | .bnd m _ _ _ _ _ s k q, r, _, h, H => by
    cases s with
    | wait v =>
      simp only [Good] at h ⊢
      rw [H r m (by simp [ids]), H r v (by simp [ids, Shown.frag])]
      exact ⟨h.1, h.2.1, h.2.2.1.frame k _ _ fun q n hn => H q n (by simp [ids, hn]),
        h.2.2.2.frame q _ _ fun q n hn => H q n (by simp [ids, hn])⟩
    | ok =>
      simp only [Good] at h ⊢
      rw [H r m (by simp [ids])]
      exact ⟨h.1, h.2.1.frame k _ _ fun q n hn => H q n (by simp [ids, hn]), h.2.2⟩
    | failed e =>
      simp only [Good] at h ⊢
      rw [H r m (by simp [ids])]
      exact ⟨h.1, h.2.1.frame k _ _ fun q n hn => H q n (by simp [ids, hn]), h.2.2⟩

/-- An instance has no node twice. -/
def Sep (i : Inst E) : Prop := ∀ n, (ids i).count n ≤ 1

theorem ne_of_count {a b : Nat} {l : List Nat} (h : (a :: l).count b ≤ 1) (hb : b ∈ l) : a ≠ b := by
  rintro rfl
  have := List.count_pos_iff.mpr hb
  simp at h
  omega

/-- An instance whose top nodes get another parent. -/
theorem Good.move {st st' : Rd → S} {o' : Option Nat} : ∀ (i : Inst E) (r : Rd) (o : Option Nat), Good st r o i → Sep i →
    (∀ n ∈ tops i, st' r n = (st r n).map fun x => { x with parent := o' }) →
    (∀ q n, n ∈ ids i → ¬(q = r ∧ n ∈ tops i) → st' q n = st q n) → Good st' r o' i
  | .nil, _, _, _, _, _, _ => trivial
  | .seq a b, r, o, h, hs, H, H' => by
    have hc : ∀ n, n ∈ ids a → n ∉ ids b := fun n h1 h2 => by
      have := hs n; have := List.count_pos_iff.mpr h1; have := List.count_pos_iff.mpr h2
      simp only [ids, List.count_append] at *; omega
    simp only [tops, ids, List.mem_append] at H H'
    refine ⟨h.1.move a r o (fun n => ?_) (fun n hn => H n (.inl hn)) (fun q n hn hq => H' q n (.inl hn) ?_),
      h.2.move b r o (fun n => ?_) (fun n hn => H n (.inr hn)) (fun q n hn hq => H' q n (.inr hn) ?_)⟩
    · have := hs n; simp only [ids, List.count_append] at this; omega
    · rintro ⟨e, h1 | h1⟩
      · exact hq ⟨e, h1⟩
      · exact hc n hn (mem_ids h1)
    · have := hs n; simp only [ids, List.count_append] at this; omega
    · rintro ⟨e, h1 | h1⟩
      · exact hc n (mem_ids h1) hn
      · exact hq ⟨e, h1⟩
  | .text n _ _, r, _, h, _, H, _ => by simp only [Good] at h ⊢; rw [H n (by simp [tops]), h]; rfl
  | .wait n _ _ _, r, _, h, _, H, _ => by simp only [Good] at h ⊢; rw [H n (by simp [tops]), h]; rfl
  | .elem n m _ k, r, _, h, hs, H, H' => by
    simp only [Good] at h ⊢
    have hc : ∀ x, x ∈ m :: ids k → x ≠ n := fun x hx => (ne_of_count (l := m :: ids k) (hs x) hx).symm
    simp only [tops, ids, List.mem_singleton] at H H'
    rw [H n rfl, h.1, H' r m (by simp) fun e => hc m (by simp) e.2]
    exact ⟨rfl, h.2.1, h.2.2.frame k _ _ fun q x hx => H' q x (by simp [hx]) fun e => hc x (by simp [hx]) e.2⟩
  | .here _ k, r, o, h, hs, H, H' => Good.move k r o h hs H H'
  | .cross c _ k, r, _, h, hs, H, H' => by
    simp only [Good] at h ⊢
    have hc : ∀ x, x ∈ c.box :: c.start :: c.stop :: (c.old ++ ids k) → x ≠ c.node := fun x hx => (ne_of_count (hs x) hx).symm
    simp only [tops, ids, List.mem_singleton] at H H'
    have H2 : ∀ q x, x ∈ c.box :: c.start :: c.stop :: (c.old ++ ids k) → st' q x = st q x := fun q x hx =>
      H' q x (by simp only [List.cons_append, List.nil_append]; exact List.mem_cons_of_mem _ hx) fun e => hc x hx e.2
    rw [H _ rfl, h.2.2.1, H2 _ c.box (by simp), H2 _ c.start (by simp), H2 _ c.stop (by simp)]
    exact ⟨h.1, h.2.1, rfl, h.2.2.2.1, fun x hx => by rw [H2 _ x (by simp [hx])]; exact h.2.2.2.2.1 x hx, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.frame k _ _ fun q n hn => H2 q n (by simp [hn])⟩
  | .cond m _ _ _ _ k, r, o, h, hs, H, H' => by
    simp only [Good] at h ⊢
    have hc : ∀ x, x ∈ ids k → x ≠ m := fun x hx => (ne_of_count (hs x) hx).symm
    simp only [tops, ids, List.mem_append, List.mem_singleton] at H H'
    rw [H m (.inr rfl), h.1]
    exact ⟨rfl, h.2.move k r o (fun n => by have := hs n; simp only [ids, List.count_append] at this; omega)
      (fun n hn => H n (.inl hn)) (fun q n hn hq => H' q n (.inr hn) fun e => e.2.elim (fun h1 => hq ⟨e.1, h1⟩) (hc n hn))⟩
  | .each m _ _ k, r, o, h, hs, H, H' => by
    simp only [Good] at h ⊢
    have hc : ∀ x, x ∈ ids k → x ≠ m := fun x hx => (ne_of_count (hs x) hx).symm
    simp only [tops, ids, List.mem_append, List.mem_singleton] at H H'
    rw [H m (.inr rfl), h.1]
    exact ⟨rfl, h.2.1, h.2.2.move k r o (fun n => by have := hs n; simp only [ids, List.count_append] at this; omega)
      (fun n hn => H n (.inl hn)) (fun q n hn hq => H' q n (.inr hn) fun e => e.2.elim (fun h1 => hq ⟨e.1, h1⟩) (hc n hn))⟩
  | .item _ a b, r, o, h, hs, H, H' => by
    have hc : ∀ n, n ∈ ids a → n ∉ ids b := fun n h1 h2 => by
      have := hs n; have := List.count_pos_iff.mpr h1; have := List.count_pos_iff.mpr h2
      simp only [ids, List.count_append] at *; omega
    simp only [tops, ids, List.mem_append] at H H'
    refine ⟨h.1.move a r o (fun n => ?_) (fun n hn => H n (.inl hn)) (fun q n hn hq => H' q n (.inl hn) ?_),
      h.2.move b r o (fun n => ?_) (fun n hn => H n (.inr hn)) (fun q n hn hq => H' q n (.inr hn) ?_)⟩
    · have := hs n; simp only [ids, List.count_append] at this; omega
    · rintro ⟨e, h1 | h1⟩
      · exact hq ⟨e, h1⟩
      · exact hc n hn (mem_ids h1)
    · have := hs n; simp only [ids, List.count_append] at this; omega
    · rintro ⟨e, h1 | h1⟩
      · exact hc n (mem_ids h1) hn
      · exact hq ⟨e, h1⟩
  | .bnd m _ _ _ _ _ s k q, r, o, h, hs, H, H' => by
    have hc : ∀ x, x ∈ s.frag ++ (ids k ++ ids q) → x ≠ m := fun x hx => (ne_of_count (hs x) hx).symm
    have hs' : ∀ n, s.frag.count n + ((ids k).count n + (ids q).count n) ≤ 1 := fun n => by
      have := hs n; simp only [ids, List.count_append] at this; omega
    cases s with
    | wait v =>
      simp only [Good] at h ⊢
      have h1 : ∀ x, x = v ∨ x ∈ ids k → x ∉ tops q := fun x hx hq => by
        have := hs' x; have := List.count_pos_iff.mpr (mem_ids hq)
        rcases hx with rfl | hx
        · have h3 : (Shown.wait x).frag.count x = 1 := by simp [Shown.frag]
          omega
        · have := List.count_pos_iff.mpr hx; omega
      simp only [tops, ids, List.mem_append, List.mem_singleton, Shown.frag] at H H' hc
      have H2 : ∀ p x, x = v ∨ x ∈ ids k → st' p x = st p x := fun p x hx =>
        H' p x (.inr (hx.imp_right .inl)) fun e => e.2.elim (h1 x hx) (hc x (hx.imp_right .inl))
      rw [H m (.inr rfl), h.1, H2 _ v (.inl rfl)]
      exact ⟨rfl, h.2.1, h.2.2.1.frame k _ _ fun p x hx => H2 p x (.inr hx),
        h.2.2.2.move q r o (fun n => by have := hs' n; omega) (fun n hn => H n (.inl hn))
          (fun p n hn hq => H' p n (.inr (.inr (.inr hn))) fun e => e.2.elim (fun h1 => hq ⟨e.1, h1⟩) (hc n (.inr (.inr hn))))⟩
    | ok =>
      simp only [Good] at h ⊢
      simp only [tops, ids, List.mem_append, List.mem_singleton, Shown.frag] at H H' hc
      rw [H m (.inr rfl), h.1]
      exact ⟨rfl, h.2.1.move k r o (fun n => by have := hs' n; omega) (fun n hn => H n (.inl hn))
        (fun p n hn hq => H' p n (.inr (.inr (.inl hn))) fun e => e.2.elim (fun h1 => hq ⟨e.1, h1⟩) (hc n (.inr (.inl hn)))), h.2.2⟩
    | failed e =>
      simp only [Good] at h ⊢
      simp only [tops, ids, List.mem_append, List.mem_singleton, Shown.frag] at H H' hc
      rw [H m (.inr rfl), h.1]
      exact ⟨rfl, h.2.1.move k r o (fun n => by have := hs' n; omega) (fun n hn => H n (.inl hn))
        (fun p n hn hq => H' p n (.inr (.inr (.inl hn))) fun e => e.2.elim (fun h1 => hq ⟨e.1, h1⟩) (hc n (.inr (.inl hn)))), h.2.2⟩

/-- The top nodes of an instance exist and have the parent. -/
theorem Good.tops {st : Rd → S} : ∀ (i : Inst E) (r : Rd) (o : Option Nat), Good st r o i →
    ∀ n ∈ tops i, ∃ K L, st r n = some ⟨K, L, o⟩
  | .nil, _, _, _, _, hn => by simp [Pkg22CustomRenderers07.tops] at hn
  | .seq a b, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.1.tops a r o n) (h.2.tops b r o n)
  | .text _ _ _, _, _, h, n, hn => by obtain rfl := List.mem_singleton.mp hn; exact ⟨_, _, h⟩
  | .wait _ _ _ _, _, _, h, n, hn => by obtain rfl := List.mem_singleton.mp hn; exact ⟨_, _, h⟩
  | .elem _ _ _ _, _, _, h, n, hn => by obtain rfl := List.mem_singleton.mp hn; exact ⟨_, _, h.1⟩
  | .here _ k, r, o, h, n, hn => Good.tops k r o h n hn
  | .cross _ _ _, _, _, h, n, hn => by obtain rfl := List.mem_singleton.mp hn; exact ⟨_, _, h.2.2.1⟩
  | .cond _ _ _ _ _ k, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.2.tops k r o n) fun e => by
    obtain rfl := List.mem_singleton.mp e; exact ⟨_, _, h.1⟩
  | .each _ _ _ k, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.2.2.tops k r o n) fun e => by
    obtain rfl := List.mem_singleton.mp e; exact ⟨_, _, h.1⟩
  | .item _ a b, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.1.tops a r o n) (h.2.tops b r o n)
  | .bnd _ _ _ _ _ _ (.wait _) _ q, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.2.2.2.tops q r o n) fun e => by
    obtain rfl := List.mem_singleton.mp e; exact ⟨_, _, h.1⟩
  | .bnd _ _ _ _ _ _ .ok k _, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.2.1.tops k r o n) fun e => by
    obtain rfl := List.mem_singleton.mp e; exact ⟨_, _, h.1⟩
  | .bnd _ _ _ _ _ _ (.failed _) k _, r, o, h, n, hn => (List.mem_append.mp hn).elim (h.2.1.tops k r o n) fun e => by
    obtain rfl := List.mem_singleton.mp e; exact ⟨_, _, h.1⟩

/-! ## Removed content -/

/-- **The node `n` of `r` is in removed content**, in the stores `st`: the way up from it, `P`, ends at a node
    without parent that is not a container. From the container of a crossing of `cs` the way goes on at the node of
    this crossing, in the store of its host (renderer.cross.teardown: "directly, or by removing host content that
    contains it"). -/
inductive Off (st : Rd → S) (cs : List Cr) : Rd → Nat → List Nat → Prop where
  | top (r : Rd) (n : Nat) (x : Rec Nat Unit) : st r n = some x → x.parent = none →
      (∀ c ∈ cs, ¬(c.guest = r ∧ c.box = n)) → Off st cs r n [n]
  | up (r : Rd) (n q : Nat) (x : Rec Nat Unit) (P : List Nat) : st r n = some x → x.parent = some q →
      Off st cs r q P → Off st cs r n (n :: P)
  | over (c : Cr) (x : Rec Nat Unit) (P : List Nat) : c ∈ cs → st c.guest c.box = some x → x.parent = none →
      Off st cs c.host c.node P → Off st cs c.guest c.box (c.box :: P)

theorem Off.frame {st st' : Rd → S} {cs : List Cr} {r : Rd} {n : Nat} {P : List Nat} (h : Off st cs r n P)
    (H : ∀ q x, x ∈ P → st' q x = st q x) : Off st' cs r n P := by
  induction h with
  | top r n x h1 h2 h3 => exact .top r n x (by rw [H r n (by simp)]; exact h1) h2 h3
  | up r n q x P h1 h2 _ ih => exact .up r n q x P (by rw [H r n (by simp)]; exact h1) h2 (ih fun q x hx => H q x (by simp [hx]))
  | over c x P h1 h2 h3 _ ih =>
    exact .over c x P h1 (by rw [H _ c.box (by simp)]; exact h2) h3 (ih fun q x hx => H q x (by simp [hx]))

/-- More crossings, whose containers are not on the way. -/
theorem Off.mono {st : Rd → S} {cs cs' : List Cr} {r : Rd} {n : Nat} {P : List Nat} (h : Off st cs r n P)
    (h1 : ∀ c ∈ cs, c ∈ cs') (h2 : ∀ c ∈ cs', c ∈ cs ∨ c.box ∉ P) : Off st cs' r n P := by
  induction h with
  | top r n x e1 e2 e3 =>
    exact .top r n x e1 e2 fun c hc e => (h2 c hc).elim (fun h => e3 c h e) fun h => h (by simp [e.2])
  | up r n q x P e1 e2 _ ih =>
    exact .up r n q x P e1 e2 (ih fun c hc => (h2 c hc).imp_right fun h hm => h (List.mem_cons_of_mem _ hm))
  | over c x P e1 e2 e3 _ ih =>
    exact .over c x P (h1 c e1) e2 e3 (ih fun c hc => (h2 c hc).imp_right fun h hm => h (List.mem_cons_of_mem _ hm))

/-- **What holds when a crossing ends** (renderer.cross.teardown), in the stores at this time: the container has only
    the nodes that it had before the crossing, and the node of the crossing is in removed content, all of which is of `D`, the
    nodes that the step destroys. -/
def Gone (cs : List Cr) (D : List Nat) (c : Cr) (st : Rd → S) : Prop :=
  st c.guest c.box = some ⟨c.boxKind.kind, c.old, none⟩ ∧
    (∀ x ∈ c.old, ∃ K : NewKind, st c.guest x = some ⟨K.kind, [], some c.box⟩) ∧
    ∃ P, Off st cs c.host c.node P ∧ ∀ y ∈ P, y ∈ D

theorem Gone.mono {cs cs' : List Cr} {D D' : List Nat} {c : Cr} {st : Rd → S} (h : Gone cs D c st) (h1 : ∀ c ∈ cs, c ∈ cs')
    (h2 : ∀ c ∈ cs', c ∈ cs ∨ c.box ∉ D) (h3 : ∀ n ∈ D, n ∈ D') : Gone cs' D' c st := by
  obtain ⟨a, b, P, e, f⟩ := h
  exact ⟨a, b, P, e.mono h1 fun c hc => (h2 c hc).imp_right fun h hm => h (f _ hm), fun y hy => h3 y (f y hy)⟩

theorem box_mem : ∀ (i : Inst E) (c : Cr), c ∈ crs i → c.box ∈ ids i ∧ c.node ∈ ids i
  | .seq a b, c, h => by
    rcases List.mem_append.mp h with h | h
    · have := box_mem a c h; simp [ids, this]
    · have := box_mem b c h; simp [ids, this]
  | .elem _ _ _ k, c, h => by have := box_mem k c h; simp [ids, this]
  | .here _ k, c, h => box_mem k c h
  | .cross d _ k, c, h => by
    rcases List.mem_append.mp h with h | h
    · obtain rfl := List.mem_singleton.mp h; simp [ids]
    · have := box_mem k c h; simp [ids, this]
  | .cond _ _ _ _ _ k, c, h => by have := box_mem k c h; simp [ids, this]
  | .each _ _ _ k, c, h => by have := box_mem k c h; simp [ids, this]
  | .item _ a b, c, h => by
    rcases List.mem_append.mp h with h | h
    · have := box_mem a c h; simp [ids, this]
    · have := box_mem b c h; simp [ids, this]
  | .bnd _ _ _ _ _ _ _ k q, c, h => by
    rcases List.mem_append.mp h with h | h
    · have := box_mem k c h; simp [ids, this]
    · have := box_mem q c h; simp [ids, this]

/-- A crossing is at most as often in an instance as its container. -/
theorem box_count (c : Cr) : ∀ i : Inst E, (crs i).count c ≤ (ids i).count c.box
  | .nil => by simp [crs]
  | .text _ _ _ => by simp [crs]
  | .wait _ _ _ _ => by simp [crs]
  | .seq a b => by have := box_count c a; have := box_count c b; simp only [crs, ids, List.count_append]; omega
  | .elem _ _ _ k => by have := box_count c k; simp only [crs, ids, List.count_append]; omega
  | .here _ k => box_count c k
  | .cross d _ k => by
    have h1 := box_count c k
    have h2 : [d].count c ≤ [d.box].count c.box := by
      by_cases e : d = c
      · subst e; simp
      · rw [List.count_eq_zero.mpr (by simpa using Ne.symm e)]; omega
    simp only [crs, ids, List.count_append, show ([d.node, d.box, d.start, d.stop] : List Nat) = [d.node] ++ ([d.box] ++ [d.start, d.stop]) from rfl]
    omega
  | .cond _ _ _ _ _ k => by have := box_count c k; simp only [crs, ids, List.count_append]; omega
  | .each _ _ _ k => by have := box_count c k; simp only [crs, ids, List.count_append]; omega
  | .item _ a b => by have := box_count c a; have := box_count c b; simp only [crs, ids, List.count_append]; omega
  | .bnd _ _ _ _ _ _ _ k q => by have := box_count c k; have := box_count c q; simp only [crs, ids, List.count_append]; omega

/-- A container is not a top node. -/
theorem box_not_top : ∀ (i : Inst E) (c : Cr), Sep i → c ∈ crs i → c.box ∉ tops i
  | .seq a b, c, hs, h => by
    intro ht
    have hc : ∀ n, (ids a).count n + (ids b).count n ≤ 1 := fun n => by have := hs n; simp only [ids, List.count_append] at this; omega
    have := hc c.box
    rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp ht with ht | ht
    · exact box_not_top a c (fun n => by have := hc n; omega) h ht
    · have := List.count_pos_iff.mpr (box_mem a c h).1; have := List.count_pos_iff.mpr (mem_ids ht); omega
    · have := List.count_pos_iff.mpr (box_mem b c h).1; have := List.count_pos_iff.mpr (mem_ids ht); omega
    · exact box_not_top b c (fun n => by have := hc n; omega) h ht
  | .elem _ _ _ k, c, hs, h => by
    intro ht
    exact ne_of_count (hs c.box) (List.mem_cons_of_mem _ (box_mem k c h).1) (List.mem_singleton.mp ht).symm
  | .here _ k, c, hs, h => box_not_top k c hs h
  | .cross d _ k, c, hs, h => by
    intro ht
    refine ne_of_count (hs c.box) ?_ (List.mem_singleton.mp ht).symm
    rcases List.mem_append.mp h with h | h
    · obtain rfl := List.mem_singleton.mp h; simp
    · have := box_mem k c h; simp [this]
  | .cond _ _ _ _ _ k, c, hs, h => by
    intro ht
    rcases List.mem_append.mp ht with ht | ht
    · exact box_not_top k c (fun n => by have := hs n; simp only [ids, List.count_append] at this; omega) h ht
    · exact ne_of_count (hs c.box) (box_mem k c h).1 (List.mem_singleton.mp ht).symm
  | .each _ _ _ k, c, hs, h => by
    intro ht
    rcases List.mem_append.mp ht with ht | ht
    · exact box_not_top k c (fun n => by have := hs n; simp only [ids, List.count_append] at this; omega) h ht
    · exact ne_of_count (hs c.box) (box_mem k c h).1 (List.mem_singleton.mp ht).symm
  | .item _ a b, c, hs, h => by
    intro ht
    have hc : ∀ n, (ids a).count n + (ids b).count n ≤ 1 := fun n => by have := hs n; simp only [ids, List.count_append] at this; omega
    have := hc c.box
    rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp ht with ht | ht
    · exact box_not_top a c (fun n => by have := hc n; omega) h ht
    · have := List.count_pos_iff.mpr (box_mem a c h).1; have := List.count_pos_iff.mpr (mem_ids ht); omega
    · have := List.count_pos_iff.mpr (box_mem b c h).1; have := List.count_pos_iff.mpr (mem_ids ht); omega
    · exact box_not_top b c (fun n => by have := hc n; omega) h ht
  | .bnd m _ _ _ _ _ s k q, c, hs, h => by
    intro ht
    have hc : ∀ n, (ids k).count n + (ids q).count n ≤ 1 := fun n => by have := hs n; simp only [ids, List.count_append] at this; omega
    have h1 : c.box ≠ m := fun e => by
      refine ne_of_count (hs c.box) ?_ e.symm
      rcases List.mem_append.mp h with h | h
      · have := box_mem k c h; simp [this]
      · have := box_mem q c h; simp [this]
    have h2 : c.box ∉ tops k ∧ c.box ∉ tops q := by
      have := hc c.box
      rcases List.mem_append.mp h with h | h
      · refine ⟨box_not_top k c (fun n => by have := hc n; omega) h, fun ht => ?_⟩
        have := List.count_pos_iff.mpr (box_mem k c h).1; have := List.count_pos_iff.mpr (mem_ids ht); omega
      · refine ⟨fun ht => ?_, box_not_top q c (fun n => by have := hc n; omega) h⟩
        have := List.count_pos_iff.mpr (box_mem q c h).1; have := List.count_pos_iff.mpr (mem_ids ht); omega
    cases s <;> simp [tops, h1, h2] at ht

/-! ## Regions and steps -/

/-- 1 for the numbers of the nodes created between two worlds. -/
def fresh (a b n : Nat) : Nat := if a ≤ n ∧ n < b then 1 else 0

theorem fresh_add {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (n : Nat) : fresh a b n + fresh b c n = fresh a c n := by
  unfold fresh; split <;> split <;> split <;> omega

theorem fresh_self (a n : Nat) : fresh a a n = 0 := by unfold fresh; split <;> omega

/-- The crossings that a log opens, and those that it ends. -/
def opened (es : List Ev) : List Cr := es.filterMap fun e => match e with
  | .opened c => some c
  | _ => none
def closed (es : List Ev) : List Cr := es.filterMap fun e => match e with
  | .gone c _ => some c
  | _ => none

/-- The record with other children. -/
def withKids (L : List Nat) (x : Option (Rec Nat Unit)) : Option (Rec Nat Unit) := x.map fun y => { y with children := L }

/-- The instance `i` is in the region of the parent `p`, a node of `r`, between the children `pre` and `post`. -/
structure Reg (w : World) (r : Rd) (p : Nat) (pre post : List Nat) (i : Inst E) : Prop where
  ex : ∃ K o, w.st r p = some ⟨K, pre ++ (tops i ++ post), o⟩
  good : Good w.st r (some p) i
  cnt : ∀ n, [p].count n + pre.count n + post.count n + (ids i).count n ≤ 1
  lt : ∀ n, n ∈ [p] ∨ n ∈ pre ∨ n ∈ post ∨ n ∈ ids i → n < w.next

/-- The accounts of a step: `D` are the nodes that are not in use any more, `es` the new entries of the log; every
    node and every crossing of before, and every new one, is in the instance or gone; and a crossing ends at most as often as its container is
    gone; and every crossing that ended was removed before (`Gone`), where the crossings around it that end in this step count as removed content. -/
def Led (w : World) (i : Inst E) (w' : World) (i' : Inst E) : Prop :=
  ∃ D es, w'.log = w.log ++ es ∧
    (∀ n, (ids i).count n + fresh w.next w'.next n = (ids i').count n + D.count n) ∧
    (∀ c, (crs i).count c + (opened es).count c = (crs i').count c + (closed es).count c) ∧
    (∀ d, (closed es).count d ≤ D.count d.box) ∧ ∀ c st, .gone c st ∈ es → Gone (closed es) D c st

/-- **A step of a region.** -/
structure Step (w : World) (r : Rd) (p : Nat) (pre post : List Nat) (i : Inst E) (w' : World) (i' : Inst E) : Prop where
  frame : ∀ q n, n < w.next → n ∉ ids i → ¬(q = r ∧ n = p) → w'.st q n = w.st q n
  par : w'.st r p = withKids (pre ++ (tops i' ++ post)) (w.st r p)
  good : Good w'.st r (some p) i'
  le : w.next ≤ w'.next
  led : Led w i w' i'

section steps
variable {w w1 w2 : World} {r : Rd} {p : Nat} {pre post : List Nat} {i j k : Inst E}

theorem mem_iff {n : Nat} {l : List Nat} : n ∈ l ↔ 0 < l.count n := List.count_pos_iff.symm

theorem Step.reg (g : Reg w r p pre post i) (h : Step w r p pre post i w1 j) : Reg w1 r p pre post j where
  ex := by
    obtain ⟨K, o, e⟩ := g.ex
    exact ⟨K, o, by rw [h.par, e]; rfl⟩
  good := h.good
  cnt n := by
    obtain ⟨D, es, _, h2, _⟩ := h.led
    have h2 := h2 n
    have h3 := g.cnt n
    unfold fresh at h2
    split at h2
    · have := g.lt n
      simp only [mem_iff] at this
      omega
    · omega
  lt n hn := by
    obtain ⟨D, es, _, h2, _⟩ := h.led
    have h2 := h2 n
    have h3 := g.lt n
    have := h.le
    simp only [mem_iff] at h3 hn
    unfold fresh at h2
    split at h2
    · omega
    · have : n < w.next := h3 (by omega)
      omega

theorem Step.trans (g : Reg w r p pre post i) (h : Step w r p pre post i w1 j) (h' : Step w1 r p pre post j w2 k) :
    Step w r p pre post i w2 k where
  frame q n h1 h2 h3 := by
    obtain ⟨D, es, _, e2, _⟩ := h.led
    have e2 := e2 n
    rw [h'.frame q n (Nat.lt_of_lt_of_le h1 h.le) _ h3, h.frame q n h1 h2 h3]
    simp only [mem_iff] at h2 ⊢
    unfold fresh at e2
    split at e2 <;> omega
  par := by
    obtain ⟨K, o, e⟩ := g.ex
    rw [h'.par, h.par, e]; rfl
  good := h'.good
  le := Nat.le_trans h.le h'.le
  led := by
    obtain ⟨D, es, e1, e2, e3, e4, e5⟩ := h.led
    obtain ⟨D', es', e1', e2', e3', e4', e5'⟩ := h'.led
    have hb : ∀ {es : List Ev} {D : List Nat}, (∀ d, (closed es).count d ≤ D.count d.box) → ∀ d ∈ closed es, d.box ∈ D := fun h d hd =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hd) (h d))
    have hD : ∀ n, n ∈ D → n ∉ D' := fun n h1 h2 => by
      have := e2 n; have := e2' n; have := fresh_add h.le h'.le n; have := g.cnt n; have := g.lt n; have := h.le; have := h'.le
      simp only [mem_iff] at *
      unfold fresh at *
      split at * <;> split at * <;> split at * <;> omega
    have hc : closed (es ++ es') = closed es ++ closed es' := by simp [closed]
    refine ⟨D ++ D', es ++ es', by rw [e1', e1, List.append_assoc], fun n => ?_, fun c => ?_, fun d => ?_, fun c st hs => ?_⟩
    · have := e2 n; have := e2' n; have := fresh_add h.le h'.le n
      simp only [List.count_append]; omega
    · have := e3 c; have := e3' c
      simp only [opened, closed, List.filterMap_append, List.count_append] at *
      omega
    · have := e4 d; have := e4' d
      rw [hc]; simp only [List.count_append]; omega
    · rw [hc]
      rcases List.mem_append.mp hs with hs | hs
      · exact (e5 c st hs).mono (fun c h => List.mem_append_left _ h) (fun c h => (List.mem_append.mp h).imp_right fun h h' =>
          hD _ h' (hb e4' c h)) fun n h => List.mem_append_left _ h
      · exact (e5' c st hs).mono (fun c h => List.mem_append_right _ h) (fun c h => (List.mem_append.mp h).symm.imp_right fun h h' =>
          hD _ (hb e4 c h) h') fun n h => List.mem_append_right _ h

/-- The same world, with fewer nodes in the instance. -/
theorem Step.forget (g : Reg w r p pre post i) (hw : w1.st = w.st) (hn : w1.next = w.next) (hl : w1.log = w.log)
    (hG : Good w.st r (some p) j) (hT : tops j = tops i) (V : List Nat)
    (hI : ∀ n, (ids i).count n = (ids j).count n + V.count n) (hX : ∀ c, (crs i).count c = (crs j).count c) :
    Step w r p pre post i w1 j where
  frame q n _ _ _ := by rw [hw]
  par := by obtain ⟨K, o, e⟩ := g.ex; rw [hw, e, hT]; rfl
  good := by rw [hw]; exact hG
  le := by omega
  led := ⟨V, [], by simp [hl], fun n => by rw [hn, fresh_self, hI n]; omega, fun c => by simp [hX c, opened, closed], by simp [closed], by simp⟩

theorem Step.refl (g : Reg w r p pre post i) : Step w r p pre post i w i :=
  Step.forget g rfl rfl rfl g.good rfl [] (by simp) (by simp)

/-- An entry of the log that is not about a crossing. -/
theorem Step.said (g : Reg w r p pre post i) (e : Err) : Step w r p pre post i (w.say (.onerror e)) i where
  frame _ _ _ _ _ := rfl
  par := by obtain ⟨K, o, e⟩ := g.ex; show w.st r p = _; rw [e]; rfl
  good := g.good
  le := Nat.le_refl _
  led := ⟨[], [.onerror e], rfl, fun n => by show _ + fresh w.next w.next n = _; rw [fresh_self]; simp, fun c => by simp [opened, closed],
    by simp [closed], by simp⟩

theorem Reg.ctx {u v : List Nat} {R : List Nat} (g : Reg w r p pre post i) (hG : Good w.st r (some p) j)
    (hT : tops i = u ++ (tops j ++ v)) (hI : ∀ n, (ids i).count n = (ids j).count n + R.count n)
    (hU : ∀ n, u.count n + v.count n ≤ R.count n) : Reg w r p (pre ++ u) (v ++ post) j where
  ex := by obtain ⟨K, o, e⟩ := g.ex; exact ⟨K, o, by rw [e, hT]; simp⟩
  good := hG
  cnt n := by have := g.cnt n; have := hI n; have := hU n; simp only [List.count_append]; omega
  lt n hn := by
    have := g.lt n; have := hI n; have := hU n
    simp only [mem_iff, List.count_append] at *
    exact this (by omega) |> fun h => h

/-- A step of a part of an instance in the same parent is a step of the instance. -/
theorem Step.ctx {i' j' : Inst E} {u v : List Nat} {R : List Nat} {X : List Cr} (g : Reg w r p pre post i)
    (h : Step w r p (pre ++ u) (v ++ post) j w1 j')
    (hG : ∀ st', Good st' r (some p) j' → (∀ q n, n ∈ R → st' q n = w.st q n) → Good st' r (some p) i')
    (hT' : tops i' = u ++ (tops j' ++ v))
    (hI : ∀ n, (ids i).count n = (ids j).count n + R.count n) (hI' : ∀ n, (ids i').count n = (ids j').count n + R.count n)
    (hX : ∀ c, (crs i).count c = (crs j).count c + X.count c) (hX' : ∀ c, (crs i').count c = (crs j').count c + X.count c) :
    Step w r p pre post i w1 i' where
  frame q n h1 h2 h3 := h.frame q n h1 (by simp only [mem_iff] at *; have := hI n; omega) h3
  par := by rw [h.par, hT']; simp
  good := hG _ h.good fun q n hn => by
    have h1 := hI n; have h2 := g.cnt n; have h3 := g.lt n
    simp only [mem_iff] at *
    refine h.frame q n (h3 (by omega)) (by simp only [mem_iff]; omega) fun e => ?_
    simp [e.2] at h2
    rw [e.2] at h1 hn
    omega
  le := h.le
  led := by
    obtain ⟨D, es, e1, e2, e3, e4⟩ := h.led
    exact ⟨D, es, e1, fun n => by have := e2 n; have := hI n; have := hI' n; omega,
      fun c => by have := e3 c; have := hX c; have := hX' c; omega, e4⟩

theorem Reg.deep {r2 : Rd} {p2 : Nat} {u v : List Nat} {R : List Nat} (g : Reg w r p pre post i)
    (hG : Good w.st r2 (some p2) j) (he : ∃ K o, w.st r2 p2 = some ⟨K, u ++ (tops j ++ v), o⟩)
    (hI : ∀ n, (ids i).count n = (ids j).count n + R.count n)
    (hU : ∀ n, [p2].count n + u.count n + v.count n ≤ R.count n) : Reg w r2 p2 u v j where
  ex := he
  good := hG
  cnt n := by have := g.cnt n; have := hI n; have := hU n; omega
  lt n hn := by
    have := g.lt n; have := hI n; have := hU n
    simp only [mem_iff] at *
    exact this (by omega) |> fun h => h

/-- A step of content in another parent, which the instance owns, is a step of the instance. -/
theorem Step.deep {i' j' : Inst E} {r2 : Rd} {p2 : Nat} {u v : List Nat} {R : List Nat} {X : List Cr} (g : Reg w r p pre post i)
    (h : Step w r2 p2 u v j w1 j') (hp : p2 ∈ R)
    (hG : ∀ st', Good st' r2 (some p2) j' → (∀ q n, n ∈ R → ¬(q = r2 ∧ n = p2) → st' q n = w.st q n) →
      st' r2 p2 = withKids (u ++ (tops j' ++ v)) (w.st r2 p2) → Good st' r (some p) i')
    (hT : tops i' = tops i)
    (hI : ∀ n, (ids i).count n = (ids j).count n + R.count n) (hI' : ∀ n, (ids i').count n = (ids j').count n + R.count n)
    (hX : ∀ c, (crs i).count c = (crs j).count c + X.count c) (hX' : ∀ c, (crs i').count c = (crs j').count c + X.count c) :
    Step w r p pre post i w1 i' := by
  have hpi : p ∉ ids i := by have := g.cnt p; simp only [mem_iff]; simp at this; omega
  have hpj : p ∉ ids j := by simp only [mem_iff] at *; have := hI p; omega
  have hpp : p ≠ p2 := by rintro rfl; simp only [mem_iff] at *; have := hI p; omega
  exact {
    frame := fun q n h1 h2 h3 => h.frame q n h1 (by simp only [mem_iff] at *; have := hI n; omega) fun e => by
      rw [e.2] at h2; simp only [mem_iff] at *; have := hI p2; omega
    par := by
      obtain ⟨K, o, e⟩ := g.ex
      rw [h.frame r p (g.lt p (by simp)) hpj (fun e => hpp e.2), e, hT]; rfl
    good := hG _ h.good (fun q n hn hq => by
      have h1 := hI n; have h2 := g.cnt n; have h3 := g.lt n
      simp only [mem_iff] at *
      exact h.frame q n (h3 (by omega)) (by simp only [mem_iff]; omega) hq) h.par
    le := h.le
    led := by
      obtain ⟨D, es, e1, e2, e3, e4⟩ := h.led
      exact ⟨D, es, e1, fun n => by have := e2 n; have := hI n; have := hI' n; omega,
        fun c => by have := e3 c; have := hX c; have := hX' c; omega, e4⟩ }

end steps

end SvelteElements.Pkg22CustomRenderers07
