/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: the end of outros, the invariants of every reachable
  state (`Inv`), and the unit that waits for its outros (`waits_step`): as long as an outro of it runs, a unit
  that is being removed stays in the document with all its nodes, unless its block selects it again or an
  enclosing unit is destroyed.
-/
import SvelteRender.Pkg09ControlFlow10Slot

set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-! ## The nodes of content that is not being removed -/

/-- The nodes of content, in document order, without those of units of the content that are being removed. -/
def nodes : N → List Nat
  | .nil => []
  | .text m _ _ n => m :: nodes n
  | .el e _ _ a n => e :: (nodes a ++ nodes n)
  | .slot b _ _ _ us n => b :: (nodes us ++ nodes n)
  | .unit _ st a n => (if st = .on then nodes a else []) ++ nodes n

/-- The nodes of content outside of its blocks, in document order, with the blocks themselves: the nodes that an
    update keeps. -/
def frame : N → List Nat
  | .nil => []
  | .text m _ _ n => m :: frame n
  | .el e _ _ a n => e :: (frame a ++ frame n)
  | .slot b _ _ _ _ n => b :: frame n
  | .unit _ _ _ _ => []

theorem nodes_ids (n : N) : ∀ x ∈ nodes n, x ∈ ids n := by
  induction n with
  | nil => simp [nodes]
  | text m e v n ih => intro x hx; exact (List.mem_cons.1 hx).elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (ih x h))
  | el e id dirs a n iha ihn =>
    intro x hx
    simp only [nodes, ids, List.mem_cons, List.mem_append] at hx ⊢
    exact hx.imp (fun h => h) (fun h => h.imp (iha x) (ihn x))
  | slot b k body sc us n ihu ihn =>
    intro x hx
    simp only [nodes, ids, List.mem_cons, List.mem_append] at hx ⊢
    exact hx.imp (fun h => h) (fun h => h.imp (ihu x) (ihn x))
  | unit key st a n iha ihn =>
    intro x hx
    simp only [nodes, ids, List.mem_append] at hx ⊢
    refine hx.imp (fun h => ?_) (ihn x)
    split at h
    · exact iha x h
    · simp at h

theorem frame_nodes (n : N) : ∀ x ∈ frame n, x ∈ nodes n := by
  induction n with
  | nil => simp [frame]
  | text m e v n ih => intro x hx; exact (List.mem_cons.1 hx).elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (ih x h))
  | el e id dirs a n iha ihn =>
    intro x hx
    simp only [nodes, frame, List.mem_cons, List.mem_append] at hx ⊢
    exact hx.imp (fun h => h) (fun h => h.imp (iha x) (ihn x))
  | slot b k body sc us n ihu ihn =>
    intro x hx
    simp only [nodes, frame, List.mem_cons, List.mem_append] at hx ⊢
    exact hx.imp (fun h => h) (fun h => .inr (ihn x h))
  | unit key st a n iha ihn => simp [frame]

/-- An update keeps the nodes outside of blocks, in the same order: the same DOM nodes. -/
theorem upd_frame (n : N) : ∀ (S : St) (sc : Scope), frame (upd S sc n).2 = frame n := by
  induction n with
  | nil => intro S sc; rfl
  | text m e v n ih => intro S sc; simp [upd, frame, ih]
  | el e id dirs a n iha ihn => intro S sc; simp [upd, frame, iha, ihn]
  | slot b k body sc0 us n _ ihn => intro S sc; rw [upd_slot]; simp [frame, ihn]
  | unit key st a n _ _ => intro S sc; rfl

/-! ## The end of outros in content -/

theorem endOf_on {xs : List (Nat × Nat)} {st : USt} : st.endOf xs = .on ↔ st = .on := by
  cases st <;> simp [USt.endOf]

theorem sweep_nodes (l : List U) :
    (sweep l).flatMap (fun u => if u.2.1 = .on then nodes u.2.2 else []) =
      l.flatMap (fun u => if u.2.1 = .on then nodes u.2.2 else []) := by
  unfold sweep
  have : ∀ u : U, finished l u.2.1 = true → u.2.1 ≠ .on := fun u h h' => by rw [h'] at h; simp [finished] at h
  generalize finished l = f at this
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases h : f u.2.1
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih, this u h]

theorem sweep_tOf (p : UDir → Bool) (d : Bool) (l : List U) :
    (sweep l).flatMap (fun u => if u.2.1 = .on then tOf p d u.2.2 else []) =
      l.flatMap (fun u => if u.2.1 = .on then tOf p d u.2.2 else []) := by
  unfold sweep
  have : ∀ u : U, finished l u.2.1 = true → u.2.1 ≠ .on := fun u h h' => by rw [h'] at h; simp [finished] at h
  generalize finished l = f at this
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases h : f u.2.1
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih, this u h]

theorem nodes_ofUnits (l : List U) : nodes (ofUnits l) = l.flatMap (fun u => if u.2.1 = .on then nodes u.2.2 else []) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ofUnits, nodes, ih]

theorem tOf_ofUnits (p : UDir → Bool) (d : Bool) (l : List U) :
    tOf p d (ofUnits l) = l.flatMap (fun u => if u.2.1 = .on then tOf p d u.2.2 else []) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ofUnits, tOf, ih]

/-- The end of outros keeps the content that is not being removed, and its transitions. -/
theorem endN_keep (xs : List (Nat × Nat)) (n : N) :
    (Shape false n → nodes (endN xs n).2 = nodes n ∧ ∀ p d, tOf p d (endN xs n).2 = tOf p d n) ∧
    (Shape true n → nodes (ofUnits (endUnits xs n).2) = nodes n ∧
      ∀ p d, tOf p d (ofUnits (endUnits xs n).2) = tOf p d n) := by
  induction n with
  | nil => exact ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | text m e v n ih =>
    exact ⟨fun h => ⟨by simp [endN, nodes, (ih.1 h.2).1], fun p d => by simp [endN, tOf, (ih.1 h.2).2]⟩, fun h => absurd h.1 (by simp)⟩
  | el e id dirs a n iha ihn =>
    exact ⟨fun h => ⟨by simp [endN, nodes, (iha.1 h.2.1).1, (ihn.1 h.2.2).1],
      fun p d => by simp [endN, tOf, (iha.1 h.2.1).2, (ihn.1 h.2.2).2]⟩, fun h => absurd h.1 (by simp)⟩
  | slot b k body sc us n ihu ihn =>
    refine ⟨fun h => ?_, fun h => absurd h.1 (by simp)⟩
    obtain ⟨h1, h2⟩ := ihu.2 h.2.1
    refine ⟨?_, fun p d => ?_⟩
    · simp only [endN, nodes, (ihn.1 h.2.2).1]
      rw [nodes_ofUnits, sweep_nodes, ← nodes_ofUnits, h1]
    · simp only [endN, tOf, (ihn.1 h.2.2).2]
      rw [tOf_ofUnits, sweep_tOf, ← tOf_ofUnits, h2]
  | unit key st a n iha ihn =>
    refine ⟨fun h => absurd h.1 (by simp), fun h => ?_⟩
    obtain ⟨h1, h2⟩ := iha.1 h.2.1
    obtain ⟨h3, h4⟩ := ihn.2 h.2.2
    exact ⟨by simp only [endUnits, ofUnits, nodes, endOf_on, h1, h3],
      fun p d => by simp only [endUnits, ofUnits, tOf, endOf_on, h2, h4]⟩

/-- A unit of a block after the outros `xs` have ended. -/
def endUnit (xs : List (Nat × Nat)) (u : U) : U := (u.1, u.2.1.endOf xs, (endN xs u.2.2).2)

theorem endUnits_eq (xs : List (Nat × Nat)) (n : N) : (endUnits xs n).2 = (units n).map (endUnit xs) := by
  induction n with
  | unit key st a n _ ih => simp [endUnits, units, endUnit, ih]
  | _ => simp [endUnits, units]

theorem endUnits_evs (xs : List (Nat × Nat)) (n : N) : ∀ u ∈ units n,
    (∀ ev ∈ u.2.1.over xs, ev ∈ (endUnits xs n).1) ∧ ∀ ev ∈ (endN xs u.2.2).1, ev ∈ (endUnits xs n).1 := by
  induction n with
  | unit key st a n _ ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨fun ev h => by simp [endUnits, h], fun ev h => by simp [endUnits, h]⟩
    · exact ⟨fun ev h => by simp [endUnits, (ih u hu).1 ev h], fun ev h => by simp [endUnits, (ih u hu).2 ev h]⟩
  | _ => simp [units]

theorem Post.keep {S : St} {A : List Nat} (hd : A.Nodup) (evs : List Ev)
    (h : ∀ x ∈ evs, x.node ∈ A ∧ (∀ n, x ≠ .gone n) ∧ ∀ n, x ≠ .create n) : Post A S (S.emit evs) A (evs ++ []) :=
  Post.front ⟨Nat.le_refl _, hd, fun n hn => .inl hn, by simp, by simp, by simp, fun n hn => .inl hn, by simp⟩ h

theorem emit_emit (S : St) (a b : List Ev) : (S.emit a).emit b = S.emit (a ++ b) := by simp [St.emit]

/-- The end of outros as an operation on nodes: it creates none, and those that it destroys are gone. -/
theorem endN_post (xs : List (Nat × Nat)) (n : N) :
    (Shape false n → Own n → (ids n).Nodup → ∀ (S : St), (∀ m ∈ ids n, m < S.nid) →
      Post (ids n) S (S.emit (endN xs n).1) (ids (endN xs n).2) (endN xs n).1) ∧
    (Shape true n → Own n → (ids n).Nodup → ∀ (S : St), (∀ m ∈ ids n, m < S.nid) →
      Post (ids n) S (S.emit (endUnits xs n).1) (idsU (endUnits xs n).2) (endUnits xs n).1) := by
  induction n with
  | nil => exact ⟨fun _ _ _ S _ => by simp only [endN, emit_nil]; exact Post.nil S,
      fun _ _ _ S _ => by simp only [endUnits, emit_nil]; exact Post.nil S⟩
  | text m e v n ih =>
    refine ⟨fun hs ho hd S hl => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    exact (ih.1 hs.2 ho hd.2 S hl.2).cons hl.1 hd.1
  | el e id dirs a n iha ihn =>
    refine ⟨fun hs ho hd S hl => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have h1 := iha.1 hs.2.1 ho.1 hd'.1 S (fun m hm => hl.2 m (List.mem_append_left _ hm))
    have h2 := ihn.1 hs.2.2 ho.2 hd'.2.1 (S.emit (endN xs a).1) (fun m hm => hl.2 m (List.mem_append_right _ hm))
    rw [emit_emit] at h2
    exact (h1.seq h2 hl.2 hd.2).cons hl.1 hd.1
  | slot b k body sc us n ihu ihn =>
    refine ⟨fun hs ho hd S hl => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have h1 := (ihu.2 hs.2.1 ho.1 hd'.1 S (fun m hm => hl.2 m (List.mem_append_left _ hm))).back
      (B' := idsU (sweep (endUnits xs us).2)) (G := swept (endUnits xs us).2) (sweep_perm _)
    rw [emit_emit] at h1
    have h2 := ihn.1 hs.2.2 ho.2 hd'.2.1 (S.emit ((endUnits xs us).1 ++ (swept (endUnits xs us).2).map .gone))
      (fun m hm => hl.2 m (List.mem_append_right _ hm))
    rw [emit_emit] at h2
    simp only [endN, ids, ids_ofUnits]
    exact (h1.seq h2 hl.2 hd.2).cons hl.1 hd.1
  | unit key st a n iha ihn =>
    refine ⟨fun hs => absurd hs.1 (by simp), fun hs ho hd S hl => ?_⟩
    simp only [ids] at hd hl
    have hd' := List.nodup_append.1 hd
    have hla : ∀ m ∈ ids a, m < S.nid := fun m hm => hl m (List.mem_append_left _ hm)
    have h1 := iha.1 hs.2.1 ho.2.1 hd'.1 (S.emit (st.over xs)) hla
    have h1' := h1.front (by
      intro x hx
      cases st with
      | on => simp [USt.over] at hx
      | leaving g t =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨ho.1 g t rfl y (List.mem_filter.1 hy).1, by simp, by simp⟩)
    rw [emit_emit] at h1'
    have h2 := ihn.2 hs.2.2 ho.2.2 hd'.2.1 (S.emit (st.over xs ++ (endN xs a).1)) (fun m hm => hl m (List.mem_append_right _ hm))
    rw [emit_emit] at h2
    simp only [endUnits, ids]
    have h3 := h1'.seq h2 hl hd
    rw [List.append_assoc] at h3
    exact h3

theorem sweep_ok {w : List (Key × Scope)} {l : List U} (h1 : Distinct l)
    (h2 : ∀ x ∈ w, ∃ u ∈ l, u.2.1 = .on ∧ (x.1 == u.1) = true)
    (h3 : ∀ u ∈ l, ∀ v ∈ l, ∀ g t t', u.2.1 = .leaving g t → v.2.1 = .leaving g t' →
      (u.1 == v.1) = true ∨ (u.1.isItem = true ∧ v.1.isItem = true)) : SlotOk w (sweep l) := by
  refine ⟨List.Pairwise.filter _ h1, fun x hx => ?_, sweep_open _, fun u hu v hv =>
    h3 u (mem_sweep.1 hu).1 v (mem_sweep.1 hv).1⟩
  obtain ⟨u, hu, hon, e⟩ := h2 x hx
  exact ⟨u, mem_sweep.2 ⟨hu, by rw [hon]; rfl⟩, hon, e⟩

/-- The end of outros keeps the invariants. -/
theorem endN_good (xs : List (Nat × Nat)) (n : N) :
    (∀ m sc, Good m sc n → Good m sc (endN xs n).2) ∧
    (∀ m w, GoodU m w n → ∀ u ∈ units n, UnitOk m w (endUnit xs u)) := by
  induction n with
  | nil => exact ⟨fun _ _ _ => trivial, fun _ _ _ u hu => by simp [units] at hu⟩
  | text m e v n ih => exact ⟨fun m sc h => ⟨h.1, ih.1 m sc h.2⟩, fun _ _ h => h.elim⟩
  | el e id dirs a n iha ihn => exact ⟨fun m sc h => ⟨iha.1 m sc h.1, ihn.1 m sc h.2⟩, fun _ _ h => h.elim⟩
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun m sc h => ?_, fun _ _ h => h.elim⟩
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, ?_, ?_, ihn.1 m sc h4⟩
    · rw [units_ofUnits, endUnits_eq]
      refine sweep_ok ?_ ?_ ?_
      · have := (distinct_map _).1 h2.keys
        rw [distinct_map, List.map_map]; exact this
      · intro x hx
        obtain ⟨u, hu, hon, e⟩ := h2.shown x hx
        exact ⟨_, List.mem_map_of_mem hu, endOf_on.2 hon, e⟩
      · intro u' hu' v' hv' g t t' hs hs'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        have : ∀ (u : U) t, (endUnit xs u).2.1 = .leaving g t → ∃ t0, u.2.1 = .leaving g t0 := by
          intro u t h
          simp only [endUnit] at h
          cases hst : u.2.1 with
          | on => rw [hst] at h; simp [USt.endOf] at h
          | leaving g' t0 =>
            rw [hst] at h
            simp only [USt.endOf, USt.leaving.injEq] at h
            exact ⟨t0, by rw [h.1]⟩
        obtain ⟨t1, h5⟩ := this u t hs
        obtain ⟨t2, h6⟩ := this v t' hs'
        exact h2.alone u hu v hv g t1 t2 h5 h6
    · rw [goodU_ofUnits, endUnits_eq]
      intro u' hu'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (mem_sweep.1 hu').1
      exact ihu.2 m _ h3 u hu
  | unit key st a n iha ihn =>
    refine ⟨fun _ _ h => h.elim, fun m w h u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · cases st with
      | on => exact ⟨_, h.1.choose_spec.1, iha.1 m _ h.1.choose_spec.2⟩
      | leaving g t =>
        obtain ⟨h1, h2, sc, h3⟩ := h.1
        refine ⟨h1, fun x hx => ?_, sc, iha.1 m sc h3⟩
        simp only [endUnit, outs]
        rw [((endN_keep xs a).1 ((good_own a).1 sc h3).1).2]
        exact h2 x (List.mem_filter.1 hx).1
    · exact ihn.2 m w h.2 u hu

/-! ## The invariants of every reachable state -/

/-- The invariants: every number is used once and is smaller than the next one, and the content is up to date for
    some values of the variables. -/
structure Inv (W : World) : Prop where
  nd : (ids W.tree).Nodup
  lt : ∀ n ∈ ids W.tree, n < W.S.nid
  good : ∃ vars, Good W.S.nid ⟨vars, []⟩ W.tree

theorem mount_inv (P : T) (vars : Nat → JV) (intro : Bool) : Inv (mount P vars intro) := by
  obtain ⟨e, h⟩ := inst_post intro P ⟨0, []⟩ ⟨vars, []⟩ none
  exact ⟨h.nd, h.lt (by simp), vars, inst_good _ _ _ _ _ _⟩

theorem Inv.own {W : World} (h : Inv W) : Shape false W.tree ∧ Own W.tree := by
  obtain ⟨vars, hg⟩ := h.good
  exact (good_own _).1 _ hg

theorem flush_post {W : World} (h : Inv W) (vars : Nat → JV) :
    ∃ e, Post (ids W.tree) W.S (flush W vars).S (ids (flush W vars).tree) e :=
  (upd_post W.tree).1 h.own.1 h.own.2 h.nd W.S ⟨vars, []⟩ h.lt

theorem ends_post {W : World} (h : Inv W) (xs : List (Nat × Nat)) :
    Post (ids W.tree) W.S (ends W xs).S (ids (ends W xs).tree) (endN xs W.tree).1 :=
  (endN_post xs W.tree).1 h.own.1 h.own.2 h.nd W.S h.lt

theorem step_post {W : World} (h : Inv W) (op : Op) :
    ∃ e, Post (ids W.tree) W.S (step W op).S (ids (step W op).tree) e := by
  cases op with
  | flush vars => exact flush_post h vars
  | ends xs => exact ⟨_, ends_post h xs⟩

/-- After a flush, the content is up to date for the new values. -/
theorem flush_good {W : World} (h : Inv W) (vars : Nat → JV) :
    Good (flush W vars).S.nid ⟨vars, []⟩ (flush W vars).tree := by
  obtain ⟨v, hg⟩ := h.good
  exact (upd_good W.tree).1 _ _ hg h.nd W.S ⟨vars, []⟩ h.lt (Nat.le_refl _)

theorem step_inv {W : World} (h : Inv W) (op : Op) : Inv (step W op) := by
  obtain ⟨e, h1⟩ := step_post h op
  refine ⟨h1.nd, h1.lt h.lt, ?_⟩
  cases op with
  | flush vars => exact ⟨vars, flush_good h vars⟩
  | ends xs =>
    obtain ⟨v, hg⟩ := h.good
    exact ⟨v, (endN_good xs W.tree).1 _ _ hg⟩

theorem run_inv {W : World} (h : Inv W) (ops : List Op) : Inv (run W ops) := by
  induction ops generalizing W with
  | nil => exact h
  | cons op ops ih => exact ih (step_inv h op)

theorem Reach.inv {W : World} (h : Reach W) : Inv W := by
  obtain ⟨P, vars, intro, ops, rfl⟩ := h
  exact run_inv (mount_inv P vars intro) ops

theorem Reach.step {W : World} (h : Reach W) (op : Op) : Reach (step W op) := by
  obtain ⟨P, vars, intro, ops, rfl⟩ := h
  exact ⟨P, vars, intro, ops ++ [op], by simp [run]⟩

theorem Reach.run {W : World} (h : Reach W) (ops : List Op) : Reach (run W ops) := by
  induction ops generalizing W with
  | nil => exact h
  | cons op ops ih => exact ih (h.step op)

/-- The history only grows, and the numbers of nodes too: a new node is not a node of an earlier state. -/
theorem run_grows {W : World} (h : Inv W) (ops : List Op) :
    W.S.nid ≤ (run W ops).S.nid ∧ ∃ e, (run W ops).S.hist = W.S.hist ++ e := by
  induction ops generalizing W with
  | nil => exact ⟨Nat.le_refl _, [], by simp [run]⟩
  | cons op ops ih =>
    obtain ⟨e, h1⟩ := step_post h op
    obtain ⟨h2, e', h3⟩ := ih (step_inv h op)
    exact ⟨Nat.le_trans h1.le h2, e ++ e', by
      show (run (step W op) ops).S.hist = _
      rw [h3, h1.hist, List.append_assoc]⟩

/-! ## Blocks and units in the content -/

theorem mem_blocks_ofUnits (l : List U) (l0 : Bool) (x : Bool × Blk) :
    x ∈ blocks l0 (ofUnits l) ↔ ∃ u ∈ l, x ∈ blocks (l0 && decide (u.2.1 = .on)) u.2.2 := by
  induction l with
  | nil => simp [ofUnits, blocks]
  | cons u l ih => simp only [ofUnits, blocks, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- The invariants of a block of the content. -/
theorem good_block {m : Nat} (n : N) :
    (∀ sc, Good m sc n → ∀ l0, ∀ s ∈ blocks l0 n, SlotOk (s.2.k.wants s.2.sc) (units s.2.us) ∧
      GoodU m (s.2.k.wants s.2.sc) s.2.us) ∧
    (∀ w, GoodU m w n → ∀ l0, ∀ s ∈ blocks l0 n, SlotOk (s.2.k.wants s.2.sc) (units s.2.us) ∧
      GoodU m (s.2.k.wants s.2.sc) s.2.us) := by
  induction n with
  | nil => simp [blocks]
  | text _ e v n ih => exact ⟨fun sc h l0 s hs => ih.1 sc h.2 l0 s hs, fun _ h => h.elim⟩
  | el e id dirs a n iha ihn =>
    exact ⟨fun sc h l0 s hs => (List.mem_append.1 hs).elim (iha.1 sc h.1 l0 s) (ihn.1 sc h.2 l0 s), fun _ h => h.elim⟩
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun sc h l0 s hs => ?_, fun _ h => h.elim⟩
    obtain ⟨rfl, h2, h3, h4⟩ := h
    simp only [blocks, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact ⟨h2, h3⟩
    · exact ihu.2 _ h3 l0 s hs
    · exact ihn.1 _ h4 l0 s hs
  | unit key st a n iha ihn =>
    refine ⟨fun _ h => h.elim, fun w h l0 s hs => ?_⟩
    rcases List.mem_append.1 hs with hs | hs
    · cases st with
      | on => exact iha.1 _ h.1.choose_spec.2 _ s hs
      | leaving g t => exact iha.1 _ h.1.2.2.choose_spec _ s hs
    · exact ihn.2 w h.2 l0 s hs

/-- The scope of a shown block has the current values of the variables. -/
theorem good_vars {m : Nat} (n : N) :
    (∀ sc, Good m sc n → ∀ s, (true, s) ∈ blocks true n → s.sc.vars = sc.vars) ∧
    (∀ w vars, GoodU m w n → (∀ x ∈ w, x.2.vars = vars) → ∀ s, (true, s) ∈ blocks true n → s.sc.vars = vars) := by
  have hw : ∀ (k : Kind) (sc : Scope), ∀ x ∈ k.wants sc, x.2.vars = sc.vars := by
    intro k sc
    have items : ∀ (key : Option Expr) (l : List JV) (i : Nat), ∀ x ∈ itemsOf key sc l i, x.2.vars = sc.vars := by
      intro key l
      induction l with
      | nil => simp [itemsOf]
      | cons v l ih =>
        intro i x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact ih _ x hx
    unfold Kind.wants
    split
    · split
      · simp
      · split <;> simp
    · simp
    · split
      · split <;> simp
      · exact fun x hx => items _ _ _ x (dedup_sub _ x hx)
  induction n with
  | nil => simp [blocks]
  | text _ e v n ih => exact ⟨fun sc h s hs => ih.1 sc h.2 s hs, fun _ _ h => h.elim⟩
  | el e id dirs a n iha ihn =>
    exact ⟨fun sc h s hs => (List.mem_append.1 hs).elim (iha.1 sc h.1 s) (ihn.1 sc h.2 s), fun _ _ h => h.elim⟩
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun sc h s hs => ?_, fun _ _ h => h.elim⟩
    obtain ⟨rfl, h2, h3, h4⟩ := h
    simp only [blocks, List.mem_cons, List.mem_append, Prod.mk.injEq, true_and] at hs
    rcases hs with rfl | hs | hs
    · rfl
    · exact ihu.2 _ _ h3 (hw k sc0) s hs
    · exact ihn.1 _ h4 s hs
  | unit key st a n iha ihn =>
    refine ⟨fun _ h => h.elim, fun w vars h hv s hs => ?_⟩
    rcases List.mem_append.1 hs with hs | hs
    · cases st with
      | on =>
        obtain ⟨sc, h1, h2⟩ := h.1
        obtain ⟨x, hx, _, rfl⟩ := sel_some h1
        rw [iha.1 _ h2 s (by simpa using hs)]
        exact hv x hx
      | leaving g t => exact absurd (blocks_false _ _ (by simpa using hs)) (by simp)
    · exact ihn.2 w vars h.2 hv s hs

/-! ## One unit in the update of a block -/

theorem units_disj (n : N) (hd : (ids n).Nodup) : ∀ u ∈ units n, ∀ v ∈ units n, ∀ i ∈ ids u.2.2, i ∈ ids v.2.2 → u = v := by
  induction n with
  | unit key st a n _ ih =>
    intro u hu v hv i hi hi'
    have hd' := List.nodup_append.1 hd
    have sub : ∀ u ∈ units n, ∀ i ∈ ids u.2.2, i ∈ ids n := fun u hu i hi =>
      ids_units n i (List.mem_flatMap.2 ⟨u, hu, hi⟩)
    rcases List.mem_cons.1 hu with rfl | hu <;> rcases List.mem_cons.1 hv with rfl | hv
    · rfl
    · exact absurd rfl (hd'.2.2 i hi i (sub v hv i hi'))
    · exact absurd rfl (hd'.2.2 i hi' i (sub u hu i hi))
    · exact ih hd'.2.1 u hu v hv i hi hi'
  | _ => simp [units]

theorem units_nodup (n : N) (hd : (ids n).Nodup) : ∀ u ∈ units n, (ids u.2.2).Nodup := by
  induction n with
  | unit key st a n _ ih =>
    intro u hu
    have hd' := List.nodup_append.1 hd
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hd'.1
    · exact ih hd'.2.1 u hu
  | _ => simp [units]

theorem units_own (n : N) (hs : Shape true n) (ho : Own n) : ∀ u ∈ units n, Shape false u.2.2 ∧ Own u.2.2 ∧
    ∀ g t, u.2.1 = .leaving g t → ∀ x ∈ t, x.1 ∈ ids u.2.2 := by
  induction n with
  | unit key st a n _ ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨hs.2.1, ho.2.1, ho.1⟩
    · exact ih hs.2.2 ho.2.2 u hu
  | _ => simp [units]

section
variable {S : St} {us : N} (h : Units S us) (k : Kind) (body : Nat → T) (sc : Scope) {e : List Ev}
  (he : (slotUpd S k body sc us).1.hist = S.hist ++ e)
include h he

/-- The events before the finished units are destroyed. -/
theorem mid_events : ∃ e0, (slotMid S k body sc us).1.hist = S.hist ++ e0 ∧
    e = e0 ++ (swept (slotMid S k body sc us).2).map .gone := by
  obtain ⟨e1, h3⟩ := mid_post h k sc
  obtain ⟨e3, h4⟩ := instUnits_post (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
    (fun S' w => inst_post _ _ _ _ _) (missing (k.wants sc) us) (updUnits S.next (k.wants sc) S.nid us).1
  have h5 : (slotMid S k body sc us).1.hist = S.hist ++ (e1 ++ e3) := by
    show (instUnits _ _ _).1.hist = _
    rw [h4.hist, h3.hist, List.append_assoc]; rfl
  refine ⟨_, h5, ?_⟩
  rw [slotUpd_mid] at he
  simp only [St.emit, h5, List.append_assoc] at he
  rw [List.append_assoc]
  exact (List.append_cancel_left he).symm

omit he in
/-- A destroyed node is a node of a unit that was there, that is finished, and that the block does not show. -/
theorem swept_from : ∀ i ∈ swept (slotMid S k body sc us).2, ∃ u ∈ units us, i ∈ ids u.2.2 ∧
    sel (k.wants sc) u.1 = none := by
  intro i hi
  obtain ⟨v, hv, hi⟩ := List.mem_flatMap.1 hi
  obtain ⟨hv, hf⟩ := List.mem_filter.1 hv
  obtain ⟨g, t, hst, _⟩ := (finished_iff _ _).1 hf
  rcases slot_from h k body sc v hv with ⟨u, hu, S0, S1, _, h1⟩ | ⟨x, hx, S0, _, _, rfl⟩
  · refine ⟨u, hu, ?_, ?_⟩
    · rw [← frozen h1 (by rw [hst]; simp)]; exact hi
    · unfold UnitStep at h1
      split at h1
      · rw [h1.1] at hst; simp at hst
      · assumption
  · simp at hst

/-- A unit that the block shows: it is resumed if it was being removed, and updated; no other event is about its
    nodes. -/
theorem slot_selected {u : U} (hu : u ∈ units us) {sc' : Scope} (hsel : sel (k.wants sc) u.1 = some sc') :
    ∃ S0 e', S.nid < S0.nid ∧ (u.1, .on, (upd S0 sc' u.2.2).2) ∈ (slotUpd S k body sc us).2 ∧
      Post (ids u.2.2) S0 (upd S0 sc' u.2.2).1 (ids (upd S0 sc' u.2.2).2) e' ∧
      (∀ ev ∈ resumed u.2.1 u.2.2 ++ e', ev ∈ e) ∧
      ∀ ev ∈ e, ev.node ∈ ids u.2.2 → ev ∈ resumed u.2.1 u.2.2 ++ e' := by
  obtain ⟨e0, h1, h2⟩ := mid_events h k body sc he
  obtain ⟨u', hu', S0, S1, h3, h4, hlt⟩ := slot_unit h k body sc u hu
  have hsub : ∀ i ∈ ids u.2.2, i ∈ ids us := fun i hi => ids_units us i (List.mem_flatMap.2 ⟨u, hu, hi⟩)
  obtain ⟨o1, o2, o3⟩ := units_own us h.shape h.own u hu
  unfold UnitStep at h3
  rw [hsel] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨e', h5⟩ := (upd_post u.2.2).1 o1 o2 (units_nodup us h.nd u hu) (S0.emit (resumed u.2.1 u.2.2)) sc'
    (fun i hi => Nat.lt_trans (h.lt i (hsub i hi)) hlt)
  obtain ⟨_, _, _, p, q, h6, h7, h8⟩ := h4
  have h9 : e0 = p ++ (resumed u.2.1 u.2.2 ++ e') ++ q := by
    have : (slotMid S k body sc us).1.hist = S.hist ++ (p ++ (resumed u.2.1 u.2.2 ++ e') ++ q) := by
      rw [h7, h5.hist]; simp [St.emit, h6]
    exact List.append_cancel_left (h1.symm.trans this)
  refine ⟨S0.emit (resumed u.2.1 u.2.2), e', hlt, mem_sweep.2 ⟨hu', rfl⟩, h5, fun ev hev => ?_, fun ev hev hn => ?_⟩
  · rw [h2, h9]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hev))
  · rw [h2, h9] at hev
    simp only [List.mem_append] at hev ⊢
    rcases hev with ((hev | hev) | hev) | hev
    · exact absurd ((h8 ev (List.mem_append_left _ hev)).1 hn).1 (by simp)
    · exact hev
    · exact absurd ((h8 ev (List.mem_append_right _ hev)).1 hn).1 (by simp)
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hev
      obtain ⟨v, hv, hi', hnone⟩ := swept_from h k body sc i hi
      rw [units_disj us h.nd v hv u hu i hi' hn, hsel] at hnone
      simp at hnone

/-- What the update of a block makes of a unit that it does not show: the outros of a shown one start; one that is
    being removed goes on; the content is not changed. -/
def pausedAs (g : Nat) (u : U) : U :=
  match u.2.1 with
  | .on => (u.1, .leaving g (outs u.2.2), u.2.2)
  | .leaving _ _ => u

/-- A unit that the block does not show: it stays, being removed, or it is finished and its nodes are destroyed; the
    outros of a shown one start, and nothing else happens to its nodes. -/
theorem slot_unselected {u : U} (hu : u ∈ units us) (hsel : sel (k.wants sc) u.1 = none) :
    pausedAs S.nid u ∈ (slotMid S k body sc us).2 ∧
      (pausedAs S.nid u ∈ (slotUpd S k body sc us).2 ∨
        (finished (slotMid S k body sc us).2 (pausedAs S.nid u).2.1 = true ∧ ∀ i ∈ ids u.2.2, .gone i ∈ e)) ∧
      (u.2.1 = .on → ∀ x ∈ outs u.2.2, .outro x.1 x.2 ∈ e) ∧
      ∀ ev ∈ e, ev.node ∈ ids u.2.2 → (u.2.1 = .on ∧ ∃ x ∈ outs u.2.2, ev = .outro x.1 x.2) ∨ ∃ i, ev = .gone i := by
  obtain ⟨e0, h1, h2⟩ := mid_events h k body sc he
  obtain ⟨u', hu', S0, S1, h3, h4, hlt⟩ := slot_unit h k body sc u hu
  obtain ⟨_, _, _, p, q, h6, h7, h8⟩ := h4
  obtain ⟨own, e1, e2, e3, e4⟩ : ∃ own : List Ev, u' = pausedAs S.nid u ∧ S1.hist = S0.hist ++ own ∧
      (u.2.1 = .on → own = (outs u.2.2).map (fun x => .outro x.1 x.2)) ∧ (u.2.1 ≠ .on → own = []) := by
    unfold UnitStep at h3
    rw [hsel] at h3
    dsimp only at h3
    cases hst : u.2.1 with
    | on =>
      rw [hst] at h3
      exact ⟨_, by rw [h3.1]; simp [pausedAs, hst], by rw [h3.2]; rfl, fun _ => rfl, fun hc => absurd rfl hc⟩
    | leaving g t =>
      rw [hst] at h3
      exact ⟨[], by rw [h3.1]; simp [pausedAs, hst], by rw [h3.2]; simp, fun hc => by simp at hc, fun _ => rfl⟩
  subst e1
  have h9 : e0 = p ++ own ++ q := by
    have : (slotMid S k body sc us).1.hist = S.hist ++ (p ++ own ++ q) := by
      rw [h7, e2]; simp [h6]
    exact List.append_cancel_left (h1.symm.trans this)
  have hids : (pausedAs S.nid u).2.2 = u.2.2 := by unfold pausedAs; split <;> rfl
  refine ⟨hu', ?_, fun hon x hx => ?_, fun ev hev hn => ?_⟩
  · cases hf : finished (slotMid S k body sc us).2 (pausedAs S.nid u).2.1 with
    | false => exact .inl (mem_sweep.2 ⟨hu', hf⟩)
    | true =>
      refine .inr ⟨rfl, fun i hi => ?_⟩
      rw [h2]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2
        ⟨_, List.mem_filter.2 ⟨hu', hf⟩, by rw [hids]; exact hi⟩))
  · rw [h2, h9, e3 hon]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun x : Nat × Nat => Ev.outro x.1 x.2) hx)))
  · rw [h2, h9] at hev
    simp only [List.mem_append] at hev
    rcases hev with ((hev | hev) | hev) | hev
    · exact absurd ((h8 ev (List.mem_append_left _ hev)).1 hn).1 (by simp)
    · by_cases hon : u.2.1 = .on
      · rw [e3 hon] at hev
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hev
        exact .inl ⟨hon, x, hx, rfl⟩
      · rw [e4 hon] at hev; simp at hev
    · exact absurd ((h8 ev (List.mem_append_right _ hev)).1 hn).1 (by simp)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hev
      exact .inr ⟨i, rfl⟩
/-- A unit that the block did not have is created with new nodes, and the events about them are those of its
    creation. -/
theorem slot_created {x : Key × Scope} (hx : x ∈ missing (k.wants sc) us) :
    ∃ S0 e', S.nid < S0.nid ∧ (x.1, .on, (inst true S0 x.2 (some true) (body x.1.body)).2) ∈ (slotUpd S k body sc us).2 ∧
      Post [] S0 (inst true S0 x.2 (some true) (body x.1.body)).1 (ids (inst true S0 x.2 (some true) (body x.1.body)).2) e' ∧
      (∀ ev ∈ e', ev ∈ e) ∧ (inst true S0 x.2 (some true) (body x.1.body)).1.nid ≤ (slotUpd S k body sc us).1.nid ∧
      ∀ ev ∈ e, ev.node ∈ ids (inst true S0 x.2 (some true) (body x.1.body)).2 → ev ∈ e' := by
  obtain ⟨e0, h1, h2⟩ := mid_events h k body sc he
  obtain ⟨S0, h3, h4, h5⟩ := slot_new h k body sc x hx
  obtain ⟨e', h6⟩ := inst_post true (body x.1.body) S0 x.2 (some true)
  obtain ⟨_, _, hle, p, q, h7, h8, h9⟩ := h5
  have h10 : e0 = p ++ e' ++ q := by
    have : (slotMid S k body sc us).1.hist = S.hist ++ (p ++ e' ++ q) := by
      rw [h8, h6.hist]; simp [h7]
    exact List.append_cancel_left (h1.symm.trans this)
  have hr : ∀ i ∈ ids (inst true S0 x.2 (some true) (body x.1.body)).2,
      S0.nid ≤ i ∧ i < (inst true S0 x.2 (some true) (body x.1.body)).1.nid := fun i hi =>
    (h6.mem i hi).elim (fun h => by simp at h) id
  refine ⟨S0, e', h4, mem_sweep.2 ⟨h3, rfl⟩, h6, fun ev hev => ?_, hle, fun ev hev hn => ?_⟩
  · rw [h2, h10]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hev))
  · rw [h2, h10] at hev
    simp only [List.mem_append] at hev
    rcases hev with ((hev | hev) | hev) | hev
    · exact absurd (hr _ hn) (h9 ev (List.mem_append_left _ hev)).2
    · exact hev
    · exact absurd (hr _ hn) (h9 ev (List.mem_append_right _ hev)).2
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hev
      obtain ⟨v, hv, hi', _⟩ := swept_from h k body sc i hi
      have := h.lt i (ids_units us i (List.mem_flatMap.2 ⟨v, hv, hi'⟩))
      have := (hr _ hn).1
      simp only [Ev.node] at this
      omega

end

theorem endN_frame (xs : List (Nat × Nat)) (n : N) : frame (endN xs n).2 = frame n := by
  induction n with
  | nil => rfl
  | text m e v n ih => simp [endN, frame, ih]
  | el e id dirs a n iha ihn => simp [endN, frame, iha, ihn]
  | slot b k body sc us n _ ihn => simp [endN, frame, ihn]
  | unit key st a n _ _ => rfl

/-! ## A unit waits for its outros -/

/-- The content has the block `b`, and its units satisfy `p`. -/
def Has (p : List U → Prop) (n : N) (b : Nat) : Prop :=
  ∃ l s, (l, s) ∈ blocks true n ∧ s.b = b ∧ p (units s.us)

/-- A unit with the key `key` is being removed and waits for the outro `x`; it has the nodes `ns`, and `fs` of them are
    outside of its blocks. -/
def Waits (key : Key) (x : Nat × Nat) (ns fs : List Nat) (us : List U) : Prop :=
  ∃ g t a, (key, .leaving g t, a) ∈ us ∧ x ∈ t ∧ nodes a = ns ∧ frame a = fs

/-- A unit with the key `key` is shown, with the nodes `fs` outside of its blocks. -/
def Back (key : Key) (fs : List Nat) (us : List U) : Prop := ∃ a, (key, .on, a) ∈ us ∧ frame a = fs

theorem blocks_any (n : N) : ∀ (l0 l1 : Bool) (l : Bool) (s : Blk), (l, s) ∈ blocks l0 n → ∃ l', (l', s) ∈ blocks l1 n := by
  induction n with
  | nil => simp [blocks]
  | text _ e v n ih => exact ih
  | el e id dirs a n iha ihn =>
    intro l0 l1 l s h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨l', h⟩ := iha l0 l1 l s h; exact ⟨l', List.mem_append_left _ h⟩
    · obtain ⟨l', h⟩ := ihn l0 l1 l s h; exact ⟨l', List.mem_append_right _ h⟩
  | slot b k body sc us n ihu ihn =>
    intro l0 l1 l s h
    simp only [blocks, List.mem_cons, List.mem_append, Prod.mk.injEq] at h ⊢
    rcases h with ⟨_, rfl⟩ | h | h
    · exact ⟨l1, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨l', h⟩ := ihu l0 l1 l s h; exact ⟨l', .inr (.inl h)⟩
    · obtain ⟨l', h⟩ := ihn l0 l1 l s h; exact ⟨l', .inr (.inr h)⟩
  | unit key st a n iha ihn =>
    intro l0 l1 l s h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨l', h⟩ := iha _ (l1 && decide (st = .on)) l s h; exact ⟨l', List.mem_append_left _ h⟩
    · obtain ⟨l', h⟩ := ihn l0 l1 l s h; exact ⟨l', List.mem_append_right _ h⟩

theorem has_unit {p : List U → Prop} {L : List U} {n : N} {b0 : Nat} {k : Kind} {body : Nat → T} {sc : Scope} {b : Nat}
    {u : U} (hu : u ∈ L) (h : Has p u.2.2 b) : Has p (.slot b0 k body sc (ofUnits L) n) b := by
  obtain ⟨l, s, h1, h2⟩ := h
  obtain ⟨l', h1⟩ := blocks_any _ true (true && decide (u.2.1 = .on)) l s h1
  exact ⟨l', s, List.mem_cons_of_mem _ (List.mem_append_left _ ((mem_blocks_ofUnits _ _ _).2 ⟨u, hu, h1⟩)), h2⟩

theorem has_here {p : List U → Prop} {L : List U} {n : N} {b : Nat} {k : Kind} {body : Nat → T} {sc : Scope}
    (h : p L) : Has p (.slot b k body sc (ofUnits L) n) b :=
  ⟨true, _, List.mem_cons_self, rfl, by rw [units_ofUnits]; exact h⟩

theorem has_next {p : List U → Prop} {n : N} {b : Nat} (h : Has p n b)
    (b0 : Nat) (k : Kind) (body : Nat → T) (sc : Scope) (us : N) : Has p (.slot b0 k body sc us n) b := by
  obtain ⟨l, s, h1, h2⟩ := h
  exact ⟨l, s, List.mem_cons_of_mem _ (List.mem_append_right _ h1), h2⟩

theorem has_left {p : List U → Prop} {a : N} {b : Nat} (h : Has p a b) (e id : Nat) (dirs : List UDir) (n : N) :
    Has p (.el e id dirs a n) b := by
  obtain ⟨l, s, h1, h2⟩ := h
  exact ⟨l, s, List.mem_append_left _ h1, h2⟩

theorem has_right {p : List U → Prop} {n : N} {b : Nat} (h : Has p n b) (e id : Nat) (dirs : List UDir) (a : N) :
    Has p (.el e id dirs a n) b := by
  obtain ⟨l, s, h1, h2⟩ := h
  exact ⟨l, s, List.mem_append_right _ h1, h2⟩

theorem has_el {p : List U → Prop} {a n : N} {b e id : Nat} {dirs : List UDir} (h : Has p (.el e id dirs a n) b) :
    Has p a b ∨ Has p n b := by
  obtain ⟨l, s, h1, h2⟩ := h
  exact (List.mem_append.1 h1).imp (fun h => ⟨l, s, h, h2⟩) (fun h => ⟨l, s, h, h2⟩)

theorem has_slot {p : List U → Prop} {us n : N} {b0 : Nat} {k : Kind} {body : Nat → T} {sc : Scope} {b : Nat}
    (hu : ofUnits (units us) = us) (h : Has p (.slot b0 k body sc us n) b) :
    (b0 = b ∧ p (units us)) ∨ (∃ u ∈ units us, Has p u.2.2 b) ∨ Has p n b := by
  obtain ⟨l, s, h1, h2, h3⟩ := h
  simp only [blocks, List.mem_cons, List.mem_append, Prod.mk.injEq] at h1
  rcases h1 with ⟨_, rfl⟩ | h1 | h1
  · exact .inl ⟨h2, h3⟩
  · rw [← hu] at h1
    obtain ⟨u, hu, h1⟩ := (mem_blocks_ofUnits _ _ _).1 h1
    obtain ⟨l', h1⟩ := blocks_any _ _ true l s h1
    exact .inr (.inl ⟨u, hu, l', s, h1, h2, h3⟩)
  · exact .inr (.inr ⟨l, s, h1, h2, h3⟩)

theorem has_ids {p : List U → Prop} {n : N} {b : Nat} (h : Has p n b) : b ∈ ids n := by
  obtain ⟨l, s, h1, h2, _⟩ := h
  exact h2 ▸ (blocks_ids _ _ _ h1).1

theorem finished_not {l : List U} {u : U} {g : Nat} {t : List (Nat × Nat)} {x : Nat × Nat} (hu : u ∈ l)
    (h : u.2.1 = .leaving g t) (hx : x ∈ t) : finished l u.2.1 = false := by
  cases hf : finished l u.2.1 with
  | false => rfl
  | true =>
    obtain ⟨g', t', e, h'⟩ := (finished_iff _ _).1 hf
    rw [h] at e
    obtain ⟨rfl, rfl⟩ := USt.leaving.inj e
    rw [h' u hu _ h] at hx
    simp at hx

/-- What can become of a unit of the block `b` that waits for the outro `x`: it still waits, with the same nodes; it is
    shown again, with the same nodes; the block, so an enclosing unit, is destroyed; or the outro has ended. -/
def After (key : Key) (x : Nat × Nat) (ns fs : List Nat) (n : N) (b : Nat) (evs : List Ev) : Prop :=
  Has (Waits key x ns fs) n b ∨ Has (Back key fs) n b ∨ .gone b ∈ evs ∨ .ended x.1 x.2 ∈ evs

theorem After.map {key : Key} {x : Nat × Nat} {ns fs : List Nat} {n n' : N} {b : Nat} {e e' : List Ev}
    (h : After key x ns fs n b e) (h1 : ∀ p, Has p n b → Has p n' b) (h2 : ∀ ev ∈ e, ev ∈ e') : After key x ns fs n' b e' :=
  h.imp (h1 _) (fun h => h.imp (h1 _) (fun h => h.imp (h2 _) (h2 _)))

/-- A unit that waits for an outro, after an update. -/
theorem upd_waits (n : N) (key : Key) (x : Nat × Nat) (ns fs : List Nat) (b : Nat) :
    (∀ m sc0, Good m sc0 n → (ids n).Nodup → ∀ (S : St) (sc : Scope) e, (∀ i ∈ ids n, i < S.nid) →
      (upd S sc n).1.hist = S.hist ++ e → Has (Waits key x ns fs) n b → After key x ns fs (upd S sc n).2 b e) ∧
    (∀ m w, GoodU m w n → (ids n).Nodup → ∀ u ∈ units n, ∀ (S : St) (sc : Scope) e, (∀ i ∈ ids u.2.2, i < S.nid) →
      (upd S sc u.2.2).1.hist = S.hist ++ e → Has (Waits key x ns fs) u.2.2 b → After key x ns fs (upd S sc u.2.2).2 b e) := by
  induction n with
  | nil =>
    refine ⟨fun _ _ _ _ S sc _ _ _ h => ?_, fun _ _ _ _ u hu => by simp [units] at hu⟩
    obtain ⟨l, s, h, _⟩ := h
    simp [blocks] at h
  | text m e v n ih =>
    refine ⟨fun m sc0 h hd S sc ev hl he hw => ?_, fun _ _ h => h.elim⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    exact ih.1 m sc0 h.2 hd.2 S sc ev hl.2 he hw
  | el e id dirs a n iha ihn =>
    refine ⟨fun m sc0 h hd S sc ev hl he hw => ?_, fun _ _ h => h.elim⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have ha : ∀ i ∈ ids a, i < S.nid := fun i hi => hl.2 i (List.mem_append_left _ hi)
    have oa := (good_own a).1 sc0 h.1
    have on := (good_own n).1 sc0 h.2
    obtain ⟨e1, h1⟩ := (upd_post a).1 oa.1 oa.2 hd'.1 S sc ha
    have hn : ∀ i ∈ ids n, i < (upd S sc a).1.nid := fun i hi =>
      Nat.lt_of_lt_of_le (hl.2 i (List.mem_append_right _ hi)) h1.le
    obtain ⟨e2, h2⟩ := (upd_post n).1 on.1 on.2 hd'.2.1 (upd S sc a).1 sc hn
    have hh : ev = e1 ++ e2 := by
      simp only [upd] at he; rw [h2.hist, h1.hist, List.append_assoc] at he
      exact (List.append_cancel_left he).symm
    subst hh
    rcases has_el hw with hw | hw
    · exact (iha.1 m sc0 h.1 hd'.1 S sc e1 ha h1.hist hw).map (fun p h => has_left h _ _ _ _) (fun _ => List.mem_append_left _)
    · exact (ihn.1 m sc0 h.2 hd'.2.1 (upd S sc a).1 sc e2 hn h2.hist hw).map (fun p h => has_right h _ _ _ _)
        (fun _ => List.mem_append_right _)
  | slot b0 k body sc1 us n ihu ihn =>
    refine ⟨fun m sc0 h hd S sc ev hl he hw => ?_, fun _ _ h => h.elim⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have ha : ∀ i ∈ ids us, i < S.nid := fun i hi => hl.2 i (List.mem_append_left _ hi)
    obtain ⟨rfl, hs, hu, hg⟩ := h
    have hU := hs.units hu hd'.1 ha
    have on := (good_own n).1 _ hg
    obtain ⟨e1, h1⟩ := slotUpd_post hU.shape hU.own hd'.1 S k body sc ha
    have hn : ∀ i ∈ ids n, i < (slotUpd S k body sc us).1.nid := fun i hi =>
      Nat.lt_of_lt_of_le (hl.2 i (List.mem_append_right _ hi)) h1.le
    obtain ⟨e2, h2⟩ := (upd_post n).1 on.1 on.2 hd'.2.1 (slotUpd S k body sc us).1 sc hn
    rw [upd_slot] at he ⊢
    have hh : ev = e1 ++ e2 := by
      dsimp only at he
      rw [h2.hist, h1.hist, List.append_assoc] at he
      exact (List.append_cancel_left he).symm
    subst hh
    rcases has_slot (goodU_units _ hu).1 hw with ⟨rfl, g, t, a, hw, hx, hns, hfs⟩ | ⟨u, hu1, hw⟩ | hw
    · -- the block itself
      cases hsel : sel (k.wants sc) key with
      | some sc2 =>
        obtain ⟨S0, e', _, h3, _⟩ := slot_selected hU k body sc h1.hist hw hsel
        exact .inr (.inl (has_here ⟨_, h3, by rw [upd_frame]; exact hfs⟩))
      | none =>
        obtain ⟨h3, h4, _⟩ := slot_unselected hU k body sc h1.hist hw hsel
        rcases h4 with h4 | ⟨h4, _⟩
        · exact .inl (has_here ⟨g, t, a, h4, hx, hns, hfs⟩)
        · rw [finished_not h3 rfl hx] at h4; simp at h4
    · -- a unit of the block
      cases hsel : sel (k.wants sc) u.1 with
      | some sc2 =>
        obtain ⟨S0, e', h5, h6, h7, h3, _⟩ := slot_selected hU k body sc h1.hist hu1 hsel
        exact (ihu.2 m _ hu hd'.1 u hu1 S0 sc2 e' (fun i hi => Nat.lt_trans (ha i (ids_units us i (List.mem_flatMap.2 ⟨u, hu1, hi⟩))) h5)
          h7.hist hw).map (fun p h => has_unit h6 h) (fun ev hev => List.mem_append_left _ (h3 ev (List.mem_append_right _ hev)))
      | none =>
        obtain ⟨_, h4, _⟩ := slot_unselected hU k body sc h1.hist hu1 hsel
        rcases h4 with h4 | ⟨_, h4⟩
        · refine .inl (has_unit h4 ?_)
          have : (pausedAs S.nid u).2.2 = u.2.2 := by unfold pausedAs; split <;> rfl
          rw [this]; exact hw
        · exact .inr (.inr (.inl (List.mem_append_left _ (h4 _ (has_ids hw)))))
    · exact (ihn.1 m _ hg hd'.2.1 (slotUpd S k body sc us).1 sc e2 hn h2.hist hw).map
        (fun p h => has_next h _ _ _ _ _) (fun _ => List.mem_append_right _)
  | unit key st a n iha ihn =>
    refine ⟨fun _ _ h => h.elim, fun m w h hd u hu S sc e hl he hw => ?_⟩
    simp only [ids] at hd
    have hd' := List.nodup_append.1 hd
    rcases List.mem_cons.1 hu with rfl | hu
    · have : ∃ sc0, Good m sc0 a := by
        cases st with
        | on => exact ⟨_, h.1.choose_spec.2⟩
        | leaving g t => exact h.1.2.2
      obtain ⟨sc0, h1⟩ := this
      exact iha.1 m sc0 h1 hd'.1 S sc e hl he hw
    · exact ihn.2 m w h.2 hd'.2.1 u hu S sc e hl he hw

theorem bound (l : List Nat) : ∃ S : St, ∀ i ∈ l, i < S.nid := by
  induction l with
  | nil => exact ⟨⟨0, []⟩, by simp⟩
  | cons a l ih =>
    obtain ⟨S, h⟩ := ih
    refine ⟨⟨S.nid + a + 1, []⟩, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · show _ < S.nid + _ + 1; omega
    · have := h i hi; show _ < S.nid + a + 1; omega

theorem shape_units (us : N) (h : Shape true us) : ofUnits (units us) = us := by
  induction us with
  | nil => simp [units, ofUnits]
  | unit key st a n _ ih => simp [units, ofUnits, ih h.2.2]
  | _ => exact absurd h.1 (by simp)

/-- A unit that is finished after the end of outros: its nodes are destroyed. -/
theorem end_swept (xs : List (Nat × Nat)) {us : N} (hs : Shape true us) (ho : Own us) (hd : (ids us).Nodup) {u : U}
    (hu : u ∈ units us) (hf : finished (endUnits xs us).2 (endUnit xs u).2.1 = true) :
    ∀ i ∈ ids u.2.2, .gone i ∈ (endUnits xs us).1 ++ (swept (endUnits xs us).2).map .gone := by
  intro i hi
  have hmem : endUnit xs u ∈ (endUnits xs us).2 := by
    rw [endUnits_eq]; exact List.mem_map_of_mem hu
  have hu2 := units_own us hs ho u hu
  obtain ⟨S, hS⟩ := bound (ids u.2.2)
  rcases ((endN_post xs u.2.2).1 hu2.1 hu2.2.1 (units_nodup us hd u hu) S hS).kept _ hi with h5 | h5
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨hmem, hf⟩, h5⟩))
  · exact List.mem_append_left _ ((endUnits_evs xs us u hu).2 _ h5)

/-- A unit that waits for an outro, after the end of outros. -/
theorem endN_waits (xs : List (Nat × Nat)) (n : N) (key : Key) (x : Nat × Nat) (ns fs : List Nat) (b : Nat) :
    (Shape false n → Own n → (ids n).Nodup → Has (Waits key x ns fs) n b →
      After key x ns fs (endN xs n).2 b (endN xs n).1) ∧
    (Shape true n → Own n → (ids n).Nodup → ∀ u ∈ units n, Has (Waits key x ns fs) u.2.2 b →
      After key x ns fs (endN xs u.2.2).2 b (endN xs u.2.2).1) := by
  induction n with
  | nil =>
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ u hu => by simp [units] at hu⟩
    obtain ⟨l, s, h, _⟩ := h
    simp [blocks] at h
  | text m e v n ih => exact ⟨fun h ho hd hw => ih.1 h.2 ho (List.nodup_cons.1 hd).2 hw, fun h => absurd h.1 (by simp)⟩
  | el e id dirs a n iha ihn =>
    refine ⟨fun h ho hd hw => ?_, fun h => absurd h.1 (by simp)⟩
    have hd' := List.nodup_append.1 (List.nodup_cons.1 hd).2
    rcases has_el hw with hw | hw
    · exact (iha.1 h.2.1 ho.1 hd'.1 hw).map (fun p h => has_left h _ _ _ _) (fun _ => List.mem_append_left _)
    · exact (ihn.1 h.2.2 ho.2 hd'.2.1 hw).map (fun p h => has_right h _ _ _ _) (fun _ => List.mem_append_right _)
  | slot b0 k body sc us n ihu ihn =>
    refine ⟨fun h ho hd hw => ?_, fun h => absurd h.1 (by simp)⟩
    have hd' := List.nodup_append.1 (List.nodup_cons.1 hd).2
    simp only [endN]
    rcases has_slot (shape_units us h.2.1) hw with ⟨rfl, g, t, a, hw, hx, hns, hfs⟩ | ⟨u, hu1, hw⟩ | hw
    · by_cases hx' : x ∈ xs
      · refine .inr (.inr (.inr (List.mem_append_left _ (List.mem_append_left _
          ((endUnits_evs xs us _ hw).1 _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hx'⟩, rfl⟩))))))
      · have hmem : endUnit xs (key, .leaving g t, a) ∈ (endUnits xs us).2 := by
          rw [endUnits_eq]; exact List.mem_map_of_mem hw
        have hx2 : x ∈ t.filter (fun x => !xs.contains x) := List.mem_filter.2 ⟨hx, by simpa using hx'⟩
        refine .inl (has_here ⟨g, _, (endN xs a).2, mem_sweep.2 ⟨hmem, finished_not hmem rfl hx2⟩, hx2, ?_, ?_⟩)
        · rw [((endN_keep xs a).1 (units_own us h.2.1 ho.1 _ hw).1).1]; exact hns
        · rw [endN_frame]; exact hfs
    · have hmem : endUnit xs u ∈ (endUnits xs us).2 := by
        rw [endUnits_eq]; exact List.mem_map_of_mem hu1
      cases hf : finished (endUnits xs us).2 (endUnit xs u).2.1 with
      | false =>
        exact (ihu.2 h.2.1 ho.1 hd'.1 u hu1 hw).map (fun p h => has_unit (mem_sweep.2 ⟨hmem, hf⟩) h)
          (fun ev hev => List.mem_append_left _ (List.mem_append_left _ ((endUnits_evs xs us u hu1).2 ev hev)))
      | true =>
        exact .inr (.inr (.inl (List.mem_append_left _ (end_swept xs h.2.1 ho.1 hd'.1 hu1 hf _ (has_ids hw)))))
    · exact (ihn.1 h.2.2 ho.2 hd'.2.1 hw).map (fun p h => has_next h _ _ _ _ _) (fun _ => List.mem_append_right _)
  | unit key st a n iha ihn =>
    refine ⟨fun h => absurd h.1 (by simp), fun h ho hd u hu hw => ?_⟩
    have hd' := List.nodup_append.1 hd
    rcases List.mem_cons.1 hu with rfl | hu
    · exact iha.1 h.2.1 ho.2.1 hd'.1 hw
    · exact ihn.2 h.2.2 ho.2.2 hd'.2.1 u hu hw

/-- The events of the end of outros at a block are among those of the content. -/
theorem endN_block (xs : List (Nat × Nat)) (n : N) :
    (Shape false n → ∀ l0 l s, (l, s) ∈ blocks l0 n →
      ∀ ev ∈ (endUnits xs s.us).1 ++ (swept (endUnits xs s.us).2).map .gone, ev ∈ (endN xs n).1) ∧
    (Shape true n → ∀ l0 l s, (l, s) ∈ blocks l0 n →
      ∀ ev ∈ (endUnits xs s.us).1 ++ (swept (endUnits xs s.us).2).map .gone, ev ∈ (endUnits xs n).1) := by
  induction n with
  | nil => simp [blocks]
  | text m e v n ih => exact ⟨fun h => ih.1 h.2, fun h => absurd h.1 (by simp)⟩
  | el e id dirs a n iha ihn =>
    refine ⟨fun h l0 l s hs ev hev => ?_, fun h => absurd h.1 (by simp)⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact List.mem_append_left _ (iha.1 h.2.1 l0 l s hs ev hev)
    · exact List.mem_append_right _ (ihn.1 h.2.2 l0 l s hs ev hev)
  | slot b k body sc us n ihu ihn =>
    refine ⟨fun h l0 l s hs ev hev => ?_, fun h => absurd h.1 (by simp)⟩
    simp only [blocks, List.mem_cons, List.mem_append, Prod.mk.injEq] at hs
    rcases hs with ⟨_, rfl⟩ | hs | hs
    · exact List.mem_append_left _ hev
    · exact List.mem_append_left _ (List.mem_append_left _ (ihu.2 h.2.1 l0 l s hs ev hev))
    · exact List.mem_append_right _ (ihn.1 h.2.2 l0 l s hs ev hev)
  | unit key st a n iha ihn =>
    refine ⟨fun h => absurd h.1 (by simp), fun h l0 l s hs ev hev => ?_⟩
    simp only [endUnits, List.mem_append]
    rcases List.mem_append.1 hs with hs | hs
    · exact .inr (.inl (iha.1 h.2.1 _ l s hs ev hev))
    · exact .inr (.inr (ihn.2 h.2.2 l0 l s hs ev hev))

end SvelteRender.Pkg09ControlFlow10
