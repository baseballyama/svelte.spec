/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: hydration over the server output.

  `document.head` is a sequence of chunks (`Chunk`): nodes that are not of the application, blocks of head content that the
  server rendered, each with the identity of its component, and blocks that an instance has claimed. `Ready` says that for
  each component the blocks that are left are the content of the next instances of the component, in their order; the
  blocks of different components may be in any order, and blocks may be missing at the end. `claimL_spec`: then hydration
  succeeds, and its operations (`Post`) turn the server-rendered nodes, where they are, into what the instances record, by
  no more than the removal of markers, new empty Text nodes and new content for the missing blocks (`Soft`).
-/
import SvelteSSR.Pkg16SpecialElements07Server

namespace SvelteSSR.Pkg16SpecialElements07

/-! ## `document.head` before hydration -/

/-- The head content of an instance of the component `h`: the nodes `B` between two comments. -/
structure Blk where
  h : Str
  m : Nat
  B : List DN
  c : Nat

/-- The nodes of a block. -/
def Blk.nodes (b : Blk) : List DN := .com b.m (sO b.h) :: b.B ++ [.com b.c sC]

/-- A part of `document.head`: a node that is not of the application, or a block, which an instance has claimed
    or not. The marker of a claimed block is gone. -/
inductive Chunk where
  | host (x : DN)
  | blk (b : Blk)
  | done (b : Blk)

/-- The nodes of a chunk. -/
def Chunk.nodes : Chunk → List DN
  | .host x => [x]
  | .blk b => b.nodes
  | .done b => b.B ++ [.com b.c sC]

/-- The nodes of chunks. -/
def curK (K : List Chunk) : List DN := K.flatMap Chunk.nodes

/-- The blocks that are not claimed. -/
def opens (K : List Chunk) : List Blk := K.filterMap fun
  | .blk b => some b
  | _ => none

/-- The blocks that end with the comments `cs` are claimed. -/
def mark (cs : List Nat) (K : List Chunk) : List Chunk := K.map fun
  | .blk b => if b.c ∈ cs then .done b else .blk b
  | k => k

/-- The blocks of the component `h`. -/
def ofH (h : Str) (L : List Blk) : List Blk := L.filter fun b => b.h = h

/-- For each component, the unclaimed blocks are what the server renders for the next instances: the first ones, and all of
    them if `full`. -/
def Ready (full : Bool) (K : List Chunk) (hs : List (Str × List D)) : Prop :=
  ∀ h, let a := (ofH h (opens K)).map fun b => erL b.B
    let c := (hs.filter fun p => p.1 = h).map fun p => pruneL p.2
    if full then a = c else a <+: c

/-- No comment of a node list opens the head content of a component in `Hs`. -/
def NoMark (Hs : List Str) (F : List DN) : Prop := ∀ x ∈ F, ∀ h ∈ Hs, ∀ i, x ≠ .com i (sO h)

/-- The nodes that are not of the application, and the content of the blocks, have no such comment at the top level. -/
def KOK (Hs : List Str) (K : List Chunk) : Prop := ∀ k ∈ K, match k with
  | .host x => NoMark Hs [x]
  | .blk b => NoMark Hs b.B
  | .done b => NoMark Hs b.B

theorem curK_append (a b : List Chunk) : curK (a ++ b) = curK a ++ curK b := by simp [curK]

theorem mark_mark (a b : List Nat) (K : List Chunk) : mark b (mark a K) = mark (a ++ b) K := by
  simp only [mark, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  cases k with
  | blk x => by_cases h : x.c ∈ a <;> simp [h]
  | _ => rfl

theorem mark_nil (K : List Chunk) : mark [] K = K := by
  simp only [mark]
  conv => rhs; rw [← List.map_id K]
  exact List.map_congr_left fun k _ => by cases k <;> simp

theorem opens_mark (cs : List Nat) : ∀ K, opens (mark cs K) = (opens K).filter fun b => !decide (b.c ∈ cs)
  | [] => rfl
  | k :: K => by
    have ih := opens_mark cs K
    cases k with
    | blk b => by_cases h : b.c ∈ cs <;> simp [mark, opens, h] at ih ⊢ <;> exact ih
    | _ => simpa [mark, opens] using ih

theorem KOK_mark {Hs : List Str} {cs : List Nat} {K : List Chunk} (h : KOK Hs K) : KOK Hs (mark cs K) := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
  have := h j hj
  cases j with
  | blk b => by_cases hb : b.c ∈ cs <;> simp only [hb, ite_true, ite_false] <;> exact this
  | _ => exact this

theorem findM_skip {m : Str} : ∀ {F G : List DN}, (∀ x ∈ F, ∀ i, x ≠ .com i m) → findM m (F ++ G) = (findM m G).map fun r => (F ++ r.1, r.2)
  | [], G, _ => by cases h : findM m G <;> simp [h]
  | x :: F, G, h => by
    have ih := findM_skip (F := F) (G := G) fun y hy => h y (.tail _ hy)
    have hx := h x (.head _)
    cases x with
    | com i s =>
      have : s ≠ m := fun e => hx i (e ▸ rfl)
      simp only [List.cons_append, findM, this, ite_false, ih]
      cases findM m G <;> rfl
    | _ => simp only [List.cons_append, findM, ih]; cases findM m G <;> rfl

theorem sO_inj {a b : Str} (h : sO a = sO b) : a = b := by simpa [sO] using h

/-- The chunks before the first unclaimed block of `h` have no marker of `h`. -/
theorem nomark_of {Hs : List Str} {h : Str} (hh : h ∈ Hs) : ∀ {K : List Chunk}, KOK Hs K → ofH h (opens K) = [] →
    ∀ x ∈ curK K, ∀ i, x ≠ .com i (sO h)
  | [], _, _, _, hx, _ => by cases hx
  | k :: K, hk, he, x, hx, i => by
    have h1 := hk k (.head _)
    have ih := nomark_of hh (K := K) fun j hj => hk j (.tail _ hj)
    simp only [curK, List.flatMap_cons, List.mem_append] at hx
    have sc : ∀ i, DN.com i sC ≠ .com i (sO h) := fun i e => by simp [sC, sO] at e
    cases k with
    | host y =>
      rcases hx with hx | hx
      · exact h1 x hx h hh i
      · exact ih (by simpa [opens] using he) x hx i
    | done b =>
      rcases hx with hx | hx
      · simp only [Chunk.nodes, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h1 x hx h hh i
        · intro e; simp [sC, sO] at e
      · exact ih (by simpa [opens] using he) x hx i
    | blk b =>
      have hb : b.h ≠ h := fun e => by simp [opens, ofH, e] at he
      rcases hx with hx | hx
      · simp only [Chunk.nodes, Blk.nodes, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · intro e; injection e with _ e; exact hb (sO_inj e)
        · exact h1 x hx h hh i
        · intro e; simp [sC, sO] at e
      · refine ih ?_ x hx i
        simp only [opens, List.filterMap_cons, ofH, List.filter_cons, hb, decide_false] at he ⊢
        simpa using he

/-- The first unclaimed block of `h`. -/
theorem split_first {h : Str} {b : Blk} {L : List Blk} : ∀ {K : List Chunk}, ofH h (opens K) = b :: L →
    ∃ X Y, K = X ++ .blk b :: Y ∧ ofH h (opens X) = [] ∧ b.h = h
  | [], e => by simp [opens, ofH] at e
  | k :: K, e => by
    cases k with
    | blk a =>
      by_cases ha : a.h = h
      · have : a = b := by simp [opens, ofH, ha] at e; exact e.1
        subst this
        exact ⟨[], K, rfl, rfl, ha⟩
      · obtain ⟨X, Y, e1, e2, e3⟩ := split_first (K := K) (by simpa [opens, ofH, ha] using e)
        exact ⟨.blk a :: X, Y, by rw [e1]; rfl, by simpa [opens, ofH, ha] using e2, e3⟩
    | host x =>
      obtain ⟨X, Y, e1, e2, e3⟩ := split_first (K := K) (by simpa [opens, ofH] using e)
      exact ⟨.host x :: X, Y, by rw [e1]; rfl, by simpa [opens, ofH] using e2, e3⟩
    | done x =>
      obtain ⟨X, Y, e1, e2, e3⟩ := split_first (K := K) (by simpa [opens, ofH] using e)
      exact ⟨.done x :: X, Y, by rw [e1]; rfl, by simpa [opens, ofH] using e2, e3⟩

/-! ## Identities -/

/-- The identities of the nodes of blocks. -/
def idsB (U : List Blk) : List Nat := U.flatMap fun b => idsF b.nodes

/-- What hydration starts from, as a view: the nodes `F` at the cursor, and the blocks `U`, as contents of `svelte:head` elements that still
    have their markers. -/
def pre (F : List DN) (U : List Blk) : View := ⟨idsF F ++ idsB U, F, U.map fun b => (b.c, b.nodes)⟩

theorem mem_idsB {x : Nat} {U : List Blk} : x ∈ idsB U ↔ ∃ b ∈ U, x ∈ idsF b.nodes := List.mem_flatMap

theorem c_mem (b : Blk) : b.c ∈ idsF b.nodes := by simp [Blk.nodes, idsF, idsF_append, idsT]

theorem m_mem (b : Blk) : b.m ∈ idsF b.nodes := by simp [Blk.nodes, idsF, idsT]

theorem idsB_uniq {x : Nat} : ∀ {L : List Blk}, (idsB L).Nodup → ∀ {a b : Blk}, a ∈ L → b ∈ L → x ∈ idsF a.nodes → x ∈ idsF b.nodes → a = b
  | [], _, _, _, h, _, _, _ => by cases h
  | d :: L, nd, a, b, ha, hb, xa, xb => by
    simp only [idsB, List.flatMap_cons] at nd
    obtain ⟨-, n2, dj⟩ := List.nodup_append.1 nd
    rcases List.mem_cons.1 ha with e | h1 <;> rcases List.mem_cons.1 hb with f | h2
    · rw [e, f]
    · exact absurd rfl (dj x (e ▸ xa) x (mem_idsB.2 ⟨b, h2, xb⟩))
    · exact absurd rfl (dj x (f ▸ xb) x (mem_idsB.2 ⟨a, h1, xa⟩))
    · exact idsB_uniq n2 h1 h2 xa xb

theorem idsB_one {L : List Blk} (nd : (idsB L).Nodup) {b : Blk} (hb : b ∈ L) : (idsF b.nodes).Nodup := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hb
  simp only [idsB, List.flatMap_append, List.flatMap_cons] at nd
  exact (List.nodup_append.1 (List.nodup_append.1 nd).2.1).1

theorem idsB_nodup {L : List Blk} (nd : (idsB L).Nodup) : ∀ {U : List Blk}, (∀ b ∈ U, b ∈ L) → (U.map Blk.c).Nodup → (idsB U).Nodup
  | [], _, _ => List.nodup_nil
  | b :: U, h, hc => by
    rw [List.map_cons, List.nodup_cons] at hc
    simp only [idsB, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨idsB_one nd (h b (.head _)), idsB_nodup nd (fun a ha => h a (.tail _ ha)) hc.2, fun x hx y hy e => ?_⟩
    subst e
    obtain ⟨a, ha, hxa⟩ := mem_idsB.1 hy
    have := idsB_uniq nd (h b (.head _)) (h a (.tail _ ha)) hx hxa
    exact hc.1 (this ▸ List.mem_map_of_mem ha)

theorem pre_ok {F : List DN} {U : List Blk} (nd : (idsF F ++ idsB U).Nodup) : (pre F U).OK where
  nd := nd
  cnt x := by simp [pre, idsS, idsB, List.flatMap_map]
  key g hg := by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg; exact c_mem b

/-- The identities of the nodes `F` and of the unclaimed blocks are different, and smaller than `n`. -/
def Dis (F : List DN) (K : List Chunk) (n : Nat) : Prop := (idsF F ++ idsB (opens K)).Nodup ∧ ∀ x ∈ idsF F ++ idsB (opens K), x < n

theorem Dis.nodup {F : List DN} {K : List Chunk} {n : Nat} (d : Dis F K n) {U : List Blk} (h1 : ∀ b ∈ U, b ∈ opens K) (h2 : (U.map Blk.c).Nodup) :
    (idsF F ++ idsB U).Nodup := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 d.1
  rw [List.nodup_append]
  refine ⟨n1, idsB_nodup n2 h1 h2, fun x hx y hy => ?_⟩
  obtain ⟨b, hb, hy⟩ := mem_idsB.1 hy
  exact n3 x hx y (mem_idsB.2 ⟨b, h1 b hb, hy⟩)

theorem Dis.lt {F : List DN} {K : List Chunk} {n : Nat} (d : Dis F K n) {U : List Blk} (h1 : ∀ b ∈ U, b ∈ opens K) :
    ∀ x ∈ idsF F ++ idsB U, x < n := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact d.2 x (by simp [hx])
  · obtain ⟨b, hb, hy⟩ := mem_idsB.1 hx
    exact d.2 x (List.mem_append_right _ (mem_idsB.2 ⟨b, h1 b hb, hy⟩))

theorem opens_mark_sub {cs : List Nat} {K : List Chunk} {b : Blk} (h : b ∈ opens (mark cs K)) : b ∈ opens K ∧ b.c ∉ cs := by
  rw [opens_mark] at h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  exact ⟨h1, by simpa using h2⟩

theorem idsB_filter {L : List Blk} (nd : (idsB L).Nodup) (p : Blk → Bool) : (idsB (L.filter p)).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons b L ih =>
    simp only [idsB, List.flatMap_cons] at nd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 nd
    rw [List.filter_cons]
    split
    · simp only [idsB, List.flatMap_cons]; rw [List.nodup_append]
      refine ⟨n1, ih n2, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, hy⟩ := mem_idsB.1 hy
      exact n3 x hx y (mem_idsB.2 ⟨a, (List.mem_filter.1 ha).1, hy⟩)
    · exact ih n2

/-- A part of the cursor, and fewer unclaimed blocks. -/
theorem Dis.sub {F G : List DN} {K : List Chunk} {cs : List Nat} {n m : Nat} (d : Dis F K n) (h : (idsF G).Nodup) (h1 : ∀ x ∈ idsF G, x ∈ idsF F)
    (l : n ≤ m) : Dis G (mark cs K) m := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 d.1
  have h2 : ∀ x ∈ idsB (opens (mark cs K)), x ∈ idsB (opens K) := fun x hx => by
    obtain ⟨b, hb, hx⟩ := mem_idsB.1 hx
    exact mem_idsB.2 ⟨b, (opens_mark_sub hb).1, hx⟩
  constructor
  · rw [List.nodup_append]
    exact ⟨h, by rw [opens_mark]; exact idsB_filter n2 _, fun x hx y hy => n3 x (h1 x hx) y (h2 y hy)⟩
  · intro x hx
    have := d.2 x (by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (h1 x hx)
      · exact List.mem_append_right _ (h2 x hx))
    omega

/-! ## What hydration does -/

/-- An operation of a hydration that starts with the identity `n` and claims the blocks `U`: it removes the marker of a block, adds an empty Text node, which HTML cannot
    express, or, if blocks are missing, appends new nodes. -/
def Soft (full : Bool) (U : List Blk) (n : Nat) : Op → Prop
  | .del X => ∃ b ∈ U, X = [b.m]
  | .after _ G => ∃ k, n ≤ k ∧ G = [.text k []]
  | .append G => full = false ∧ ∀ x ∈ idsF G, n ≤ x
  | _ => False

theorem Soft.mono {full : Bool} {U V : List Blk} {n m : Nat} {op : Op} (h : Soft full U m op) (h1 : ∀ b ∈ U, b ∈ V) (h2 : n ≤ m) : Soft full V n op := by
  cases op with
  | del X => obtain ⟨b, hb, e⟩ := h; exact ⟨b, h1 b hb, e⟩
  | after i G => obtain ⟨k, hk, e⟩ := h; exact ⟨k, by omega, e⟩
  | append G => exact ⟨h.1, fun x hx => by have := h.2 x hx; omega⟩
  | _ => exact h

/-- A hydration from the nodes `F` and the chunks `K`, with the head content `hs` still to come: the blocks `U` have been claimed, the operations turn `F` and the
    blocks into `v'`, and they name only nodes that were there. -/
structure Post (full : Bool) (F : List DN) (K : List Chunk) (U : List Blk) (hs : List (Str × List D)) (n : Nat) (ops : List Op) (hd : List DN) (n' : Nat) (v' : View) : Prop where
  sub : ∀ b ∈ U, b ∈ opens K
  nd : (U.map Blk.c).Nodup
  hd : hd = curK (mark (U.map Blk.c) K)
  rdy : Ready full (mark (U.map Blk.c) K) hs
  upd : Upd (pre F U) n v' ops n'
  old : ∀ x ∈ touches ops, x ∈ (pre F U).ids
  soft : ∀ op ∈ ops, Soft full U n op

theorem Upd.congr {v w v' : View} {n n' : Nat} {ops : List Op} (h : Upd v n v' ops n') (h1 : ∀ x ∈ v.ids, x ∈ w.ids) (h2 : v.shp = w.shp) (h3 : v.sgs = w.sgs) :
    Upd w n v' ops n' :=
  ⟨h.le, h.ok, fun x hx => (h.own x hx).imp_left (h1 x), fun x hx => (h.tch x hx).imp_left (h1 x), h2 ▸ h.shp, h3 ▸ h.sg, h3 ▸ h.new⟩

theorem idsB_append (U V : List Blk) : idsB (U ++ V) = idsB U ++ idsB V := by simp [idsB]

/-- Nothing is done. -/
theorem Post.nil {full : Bool} {K : List Chunk} {hs : List (Str × List D)} {n : Nat} (h : Ready full K hs) : Post full [] K [] hs n [] (curK K) n (view []) where
  sub _ h := by cases h
  nd := List.nodup_nil
  hd := by rw [List.map_nil, mark_nil]
  rdy := by rw [List.map_nil, mark_nil]; exact h
  upd := .refl nil_ok
  old _ h := by cases h
  soft _ h := by cases h

/-- Two hydrations, one after the other, of two parts that are side by side. -/
theorem Post.seq {full : Bool} {F G : List DN} {K : List Chunk} {U V : List Blk} {hs hs' : List (Str × List D)} {n m l : Nat} {o1 o2 : List Op} {hd hd' : List DN} {v w : View}
    (d : Dis (F ++ G) K n) (h1 : Post full F K U hs n o1 hd m v) (h2 : Post full G (mark (U.map Blk.c) K) V hs' m o2 hd' l w) :
    Post full (F ++ G) K (U ++ V) hs' n (o1 ++ o2) hd' l (v.add w) := by
  have s2 : ∀ b ∈ V, b ∈ opens K ∧ b.c ∉ U.map Blk.c := fun b hb => opens_mark_sub (h2.sub b hb)
  have sub : ∀ b ∈ U ++ V, b ∈ opens K := fun b hb => (List.mem_append.1 hb).elim (h1.sub b) fun h => (s2 b h).1
  have nd : ((U ++ V).map Blk.c).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨h1.nd, h2.nd, fun x hx y hy e => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact (s2 b hb).2 (e ▸ hx)⟩
  have nA := d.nodup sub nd
  have lA := d.lt sub
  have mem : ∀ x, x ∈ (pre F U).ids ++ (pre G V).ids ↔ x ∈ idsF (F ++ G) ++ idsB (U ++ V) := fun x => by
    simp only [pre, idsF_append, idsB_append, List.mem_append]
    constructor
    · rintro ((h | h) | (h | h)) <;> simp [h]
    · rintro ((h | h) | (h | h)) <;> simp [h]
  have nd' : ((pre F U).ids ++ (pre G V).ids).Nodup := by
    have : ((pre F U).ids ++ (pre G V).ids).Perm (idsF (F ++ G) ++ idsB (U ++ V)) := by
      rw [List.perm_iff_count]; intro x
      simp only [pre, idsF_append, idsB_append, List.count_append]; omega
    exact this.nodup_iff.2 nA
  have k1 : (pre F U).OK := pre_ok (List.nodup_append.1 nd').1
  have k2 : (pre G V).OK := pre_ok (List.nodup_append.1 nd').2.1
  refine ⟨sub, nd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2.hd, mark_mark, List.map_append]
  · rw [List.map_append, ← mark_mark]; exact h2.rdy
  · exact (Upd.pair h1.upd h2.upd k1 k2 nd' fun x hx => lA x ((mem x).1 hx)).congr (fun x hx => (mem x).1 hx) rfl (by simp [pre, View.add])
  · intro x hx
    rw [touches_append] at hx
    refine (mem x).1 ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (h1.old x hx)
    · exact List.mem_append_right _ (h2.old x hx)
  · intro op hop
    rcases List.mem_append.1 hop with hop | hop
    · exact (h1.soft op hop).mono (fun b hb => List.mem_append_left _ hb) (Nat.le_refl _)
    · exact (h2.soft op hop).mono (fun b hb => List.mem_append_right _ hb) h1.upd.le

/-- Hydration of the nodes inside an instance of the kind `k`, whose own nodes are there. -/
theorem Post.wrap {full : Bool} {F G : List DN} {K : List Chunk} {U : List Blk} {hs : List (Str × List D)} {n m : Nat} {ops : List Op} {hd : List DN} {v : View}
    (k : Kind) (h : Post full F K U hs n ops hd m v) (hG : G = k.wrap F) (hs0 : k.sgs F = []) (hi : ∀ x, (idsF G).count x = k.ids.count x + (idsF F).count x)
    (d : Dis G K n) : Post full G K U hs n ops hd m (k.on v) := by
  have nA := d.nodup h.sub h.nd
  have lA := d.lt h.sub
  have pm : (k.ids ++ (pre F U).ids).Perm (idsF G ++ idsB U) := by
    rw [List.perm_iff_count]; intro x
    have := hi x
    simp only [pre, List.count_append]; omega
  have nd' := pm.nodup_iff.2 nA
  refine ⟨h.sub, h.nd, h.hd, h.rdy, ?_, ?_, h.soft⟩
  · exact (h.upd.wrap (k := k) (pre_ok (List.nodup_append.1 nd').2.1) nd' fun x hx => lA x (pm.mem_iff.1 hx)).congr
      (fun x hx => pm.mem_iff.1 hx) hG.symm (by simp [Kind.on, pre, hs0])
  · exact fun x hx => pm.mem_iff.1 (List.mem_append_right _ (h.old x hx))

/-- What instances have, without the nodes at their position: these are not in the document yet. -/
def View.hide (v : View) : View := { v with shp := [] }

theorem View.OK.hide {v : View} (h : v.OK) : v.hide.OK := by
  refine ⟨h.nd, fun x => ?_, h.key⟩
  have := h.cnt x
  simp only [List.count_append] at this
  simp only [View.hide, idsF, List.nil_append]; omega

/-- New nodes around instances that are not in the document yet. -/
theorem Post.around {full : Bool} {K : List Chunk} {U : List Blk} {hs : List (Str × List D)} {n m n' : Nat} {ops : List Op} {hd : List DN} {is : List Inst}
    (k : Kind) (h : Post full [] K U hs m ops hd n' (view is).hide) (hs0 : ∀ ds, k.sgs ds = []) (nk : k.ids.Nodup) (l : n ≤ m) (hk : ∀ x ∈ k.ids, n ≤ x ∧ x < m)
    (d : Dis [] K n) : Post full [] K U hs n ops hd n' (view [.mk k is]).hide := by
  have lA := d.lt h.sub
  have own : ∀ x ∈ (view is).ids, x ∉ k.ids := by
    intro x hx hxk
    have := hk x hxk
    rcases h.upd.own x hx with h1 | h1
    · have := lA x h1; omega
    · omega
  have nd : (k.ids ++ idsL is).Nodup := by
    rw [List.nodup_append]; exact ⟨nk, h.upd.ok.nd, fun x hx y hy e => own y hy (e ▸ hx)⟩
  have le := h.upd.le
  have sgs : (view [.mk k is]).sgs = (view is).sgs := by rw [view_mk]; simp [Kind.on, hs0]
  refine ⟨h.sub, h.nd, h.hd, h.rdy, ⟨by omega, ?_, ?_, ?_, h.upd.shp, ?_, ?_⟩, h.old, fun op ho => (h.soft op ho).mono (fun _ h => h) l⟩
  · exact (view_ok1 (.mk k is) (by simpa [ids] using nd)).hide
  · intro x hx
    have hx : x ∈ k.ids ++ idsL is := by simpa [View.hide, view, idsL, ids] using hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hk x hx; exact .inr (by omega)
    · rcases h.upd.own x hx with h1 | h1
      · exact .inl h1
      · exact .inr (by omega)
  · intro x hx
    exact .inl (h.old x hx)
  · intro g hg
    have := h.upd.sg g hg
    simp only [View.hide, sgs] at this ⊢; exact this
  · obtain ⟨ns, a, b, c, e⟩ := h.upd.new
    refine ⟨ns, a, fun x hx => by have := b x hx; omega, ?_, ?_⟩
    · simp only [View.hide, sgs] at c ⊢; exact c
    · intro g hg
      simp only [View.hide, sgs] at e hg ⊢; exact e g hg

theorem hide_nil : (view []).hide = view [] := rfl

theorem hide_app (a b : List Inst) : (view (a ++ b)).hide = (view a).hide.add (view b).hide := by
  simp [view_append, View.hide, View.add]

theorem view_titles (E : Env) (ns : List Node) : view (mkTitles E ns) = view [] := by
  have h1 : ∀ ns, shapeL (mkTitles E ns) = [] := by
    intro ns; induction ns with
    | nil => rfl
    | cons n ns ih => cases n <;> simp [mkTitles, shapeL, shape, Kind.wrap, ih]
  have h2 : ∀ ns, segsL (mkTitles E ns) = [] := by
    intro ns; induction ns with
    | nil => rfl
    | cons n ns ih => cases n <;> simp [mkTitles, segsL, segs, Kind.sgs, ih]
  simp [view, mkTitles_ids, h1, h2, idsL, shapeL, segsL]

theorem view_add_titles (E : Env) (is : List Inst) (ns : List Node) : view (is ++ mkTitles E ns) = view is := by
  rw [view_append, view_titles, add_view_nil]

end SvelteSSR.Pkg16SpecialElements07
