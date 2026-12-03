/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine (sec-annex-d-render-link):
  the effect tree of the instances of `SvelteRender/ComponentsTree.lean` (block effects of branch
  slots and the user effects of `onMount`, `onDestroy` and `$effect`) run by the reactivity
  machine of Annex D.1 (`SvelteReactivity`), unchanged.

  `rows` numbers the effect tree in pre-order (the numbering of sec-reactivity-effect-records):
  the root effect of `mount` (sec-mount), then each effect of the tree, a branch slot as a block
  effect (sec-createbranchslot) whose child is the branch effect of its current branch
  (sec-updatebranchslot step 3), whose children are the effects of the branch, and a user effect
  as a leaf whose teardown exists when the callback returns one (sec-createusereffect,
  sec-onmount, sec-ondestroy). `graphOf` is the graph of the machine with these effects, whose
  functions read and write nothing (the modelled callbacks read no signal,
  lifecycle.onmount.untracked).

  This file proves the structure of that graph: the children of each effect, which the machine
  computes from [[Parent]] (`SvelteReactivity.children`), are those of the tree.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteReactivity.LifecycleProofs
import SvelteRender.ComponentsLaws

namespace SvelteRender.Link

open SvelteRender.Comp

set_option linter.unusedSectionVars false

/-! ## The rows of the effect tree -/

/-- One effect of the graph (sec-reactivity-effect-records): its [[Kind]], its [[Parent]] when it
    is created, whether a run returns a teardown (step 8 of sec-runeffect), and, for a user effect,
    the instance, statement and kind of the effect of the instance tree. -/
structure Row where
  kind : SvelteReactivity.Kind
  par : Option Nat
  td : Bool
  lab : Option (Path × Nat × UKind)

/-- The row that no effect has: out of the range of a graph. (sec-reactivity-effect-records) -/
def Row.none : Row := ⟨.user, Option.none, false, Option.none⟩

variable {K V : Type}

mutual
/-- The number of effects of the machine for an effect of the instance tree: a user effect is one
    effect (sec-createusereffect); a branch slot is its block effect and its branch effect
    (sec-createbranchslot) with the effects of the branch. -/
def sizeE : Comp.Eff K V → Nat
  | .user .. => 1
  | .slot _ _ _ _ _ br => sizeL br + 2

/-- `sizeE` of a list of effects. (sec-reactivity-effect-records) -/
def sizeL : List (Comp.Eff K V) → Nat
  | [] => 0
  | e :: es => sizeE e + sizeL es
end

mutual
/-- The rows of an effect of the instance tree numbered from `b`, whose parent is effect `p`
    (sec-reactivity-effect-records: a pre-order numbering; sec-createeffect: the [[Parent]] of an
    effect is the effect whose run creates it). -/
def rowsE (b p : Nat) : Comp.Eff K V → List Row
  | .user c r k _ => [⟨.user, some p, k.teardown, some (c, r, k)⟩]
  | .slot _ _ _ _ _ br => ⟨.block, some p, false, Option.none⟩ ::
      ⟨.branch, some b, false, Option.none⟩ :: rowsL (b + 2) (b + 1) br

/-- The rows of a list of effects numbered from `b`, all children of `p`, in order
    (sec-reactivity-effect-records: the children of an effect in the order of [[Children]]). -/
def rowsL (b p : Nat) : List (Comp.Eff K V) → List Row
  | [] => []
  | e :: es => rowsE b p e ++ rowsL (b + sizeE e) p es
end

/-- The positions of the effects of a list numbered from `b` (the children of their parent, in tree
    order, sec-reactivity-effect-records). -/
def kidPos (b : Nat) : List (Comp.Eff K V) → List Nat
  | [] => []
  | e :: es => b :: kidPos (b + sizeE e) es

/-- The rows of the effect tree of a mount (sec-mount): the root effect, then the effects of the
    tree, its children. -/
def rows (effs : List (Comp.Eff K V)) : List Row :=
  ⟨.root, Option.none, false, Option.none⟩ :: rowsL 1 0 effs

/-- The row of effect `e`. (sec-reactivity-effect-records) -/
def rowAt (rs : List Row) (e : Nat) : Row := rs.getD e Row.none

variable {M : Type} [Inhabited M] [DecidableEq M]

/-- The graph of the machine (Annex D.1, `SvelteReactivity.Graph`) whose effects are the rows: no
    effect function reads or writes a signal (`done`), a teardown reads and writes nothing, and no
    effect is an error boundary (sec-reactivity-effect-records, sec-createeffect, sec-runeffect).
    The program runs the specification (`variant` `spec`). -/
def graphOf (rs : List Row) : SvelteReactivity.Graph M where
  fn := fun _ => .pure default
  eff := fun _ => .done
  nEff := rs.length
  parent := fun e => (rowAt rs e).par
  kind := fun e => (rowAt rs e).kind
  teardown := fun e _ => if (rowAt rs e).td then some .done else Option.none

/-! ## Sizes and positions -/

theorem sizeE_pos : ∀ e : Comp.Eff K V, 1 ≤ sizeE e
  | .user .. => by simp [sizeE]
  | .slot .. => by simp [sizeE]

mutual
theorem rowsE_length (b p : Nat) : ∀ e : Comp.Eff K V, (rowsE b p e).length = sizeE e
  | .user .. => rfl
  | .slot _ _ _ _ _ br => by simp [rowsE, sizeE, rowsL_length (b + 2) (b + 1) br]

theorem rowsL_length (b p : Nat) : ∀ es : List (Comp.Eff K V), (rowsL b p es).length = sizeL es
  | [] => rfl
  | e :: es => by simp [rowsL, sizeL, rowsE_length b p e, rowsL_length (b + sizeE e) p es]
end

theorem kidPos_ge : ∀ (b : Nat) (es : List (Comp.Eff K V)), ∀ x ∈ kidPos b es, b ≤ x
  | _, [], x, h => by simp [kidPos] at h
  | b, e :: es, x, h => by
    simp only [kidPos, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · have := kidPos_ge (b + sizeE e) es x h; omega

theorem kidPos_lt : ∀ (b : Nat) (es : List (Comp.Eff K V)), ∀ x ∈ kidPos b es, x < b + sizeL es
  | _, [], x, h => by simp [kidPos] at h
  | b, e :: es, x, h => by
    simp only [kidPos, List.mem_cons] at h
    have := sizeE_pos e
    show x < b + (sizeE e + sizeL es)
    rcases h with rfl | h
    · omega
    · have := kidPos_lt (b + sizeE e) es x h; omega

theorem kidPos_sorted : ∀ (b : Nat) (es : List (Comp.Eff K V)), (kidPos b es).Pairwise (· < ·)
  | _, [] => by simp [kidPos]
  | b, e :: es => by
    simp only [kidPos, List.pairwise_cons]
    refine ⟨fun x hx => ?_, kidPos_sorted (b + sizeE e) es⟩
    have := kidPos_ge (b + sizeE e) es x hx
    have := sizeE_pos e
    omega

/-! ## Parents in a segment of rows -/

mutual
/-- The [[Parent]] of the effects of the rows of an effect: the first is a child of `p`, every
    other one a child of an effect of the segment before it (pre-order). -/
theorem rowsE_par (b p : Nat) : ∀ (e : Comp.Eff K V) (j : Nat) (r : Row), (rowsE b p e)[j]? = some r →
    (j = 0 → r.par = some p) ∧ (0 < j → ∃ q, r.par = some q ∧ b ≤ q ∧ q < b + j)
  | .user .., j, r, h => by
    cases j with
    | zero => simp [rowsE] at h; subst h; simp
    | succ j => simp [rowsE] at h
  | .slot _ _ _ _ _ br, j, r, h => by
    match j, h with
    | 0, h => simp [rowsE] at h; subst h; simp
    | 1, h => simp [rowsE] at h; subst h; simp
    | j + 2, h =>
      simp only [rowsE, List.getElem?_cons_succ] at h
      have := rowsL_par (b + 2) (b + 1) br j r h
      refine ⟨fun h0 => by omega, fun _ => ?_⟩
      by_cases hk : b + 2 + j ∈ kidPos (b + 2) br
      · exact ⟨b + 1, this.1 hk, by omega, by omega⟩
      · obtain ⟨q, hq, h1, h2⟩ := this.2 hk
        exact ⟨q, hq, by omega, by omega⟩

/-- The [[Parent]] of the effects of the rows of a list of children of `p`: exactly the first
    effect of each element is a child of `p` (`kidPos`); every other one is a child of an effect of
    the segment before it. -/
theorem rowsL_par (b p : Nat) : ∀ (es : List (Comp.Eff K V)) (j : Nat) (r : Row),
    (rowsL b p es)[j]? = some r →
    (b + j ∈ kidPos b es → r.par = some p) ∧
    (b + j ∉ kidPos b es → ∃ q, r.par = some q ∧ b ≤ q ∧ q < b + j)
  | [], j, r, h => by simp [rowsL] at h
  | e :: es, j, r, h => by
    simp only [rowsL] at h
    have hl := rowsE_length b p e
    by_cases hj : j < sizeE e
    · rw [List.getElem?_append_left (by omega)] at h
      have := rowsE_par b p e j r h
      constructor
      · intro hk
        simp only [kidPos, List.mem_cons] at hk
        rcases hk with hk | hk
        · exact this.1 (by omega)
        · have := kidPos_ge (b + sizeE e) es _ hk; omega
      · intro hk
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | h0
          · exact absurd (by simp [kidPos]) hk
          · exact h0
        exact this.2 hj0
    · rw [List.getElem?_append_right (by omega)] at h
      rw [hl] at h
      have := rowsL_par (b + sizeE e) p es (j - sizeE e) r h
      have he : b + sizeE e + (j - sizeE e) = b + j := by omega
      rw [he] at this
      constructor
      · intro hk
        simp only [kidPos, List.mem_cons] at hk
        rcases hk with hk | hk
        · have := sizeE_pos e; omega
        · exact this.1 hk
      · intro hk
        have hk' : b + j ∉ kidPos (b + sizeE e) es := fun h' => hk (by simp [kidPos, h'])
        obtain ⟨q, hq, h1, h2⟩ := this.2 hk'
        exact ⟨q, hq, by omega, h2⟩
end

/-! ## Segments of the rows of a graph -/

/-- The rows `seg` are those of `rs` from position `b`. (sec-reactivity-effect-records) -/
def Seg (rs : List Row) (b : Nat) (seg : List Row) : Prop :=
  ∀ j r, seg[j]? = some r → rs[b + j]? = some r

/-- No effect after position `hi` has its [[Parent]] in `[lo, hi)`: the effects of the segment
    have no children outside it (pre-order, sec-reactivity-effect-records). -/
def Out (rs : List Row) (lo hi : Nat) : Prop :=
  ∀ c, hi ≤ c → c < rs.length → ∀ q, (rowAt rs c).par = some q → q < lo ∨ hi ≤ q

theorem rowAt_of {rs : List Row} {c : Nat} {r : Row} (h : rs[c]? = some r) : rowAt rs c = r := by
  simp [rowAt, List.getD_eq_getElem?_getD, h]

theorem seg_append {rs : List Row} {b : Nat} {s₁ s₂ : List Row} (h : Seg rs b (s₁ ++ s₂)) :
    Seg rs b s₁ ∧ Seg rs (b + s₁.length) s₂ := by
  constructor
  · intro j r hj
    have hlt : j < s₁.length := by
      rcases Nat.lt_or_ge j s₁.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hj; cases hj
    exact h j r (by rw [List.getElem?_append_left hlt]; exact hj)
  · intro j r hj
    have := h (s₁.length + j) r (by rw [List.getElem?_append_right (by omega)]; simpa using hj)
    rwa [Nat.add_assoc]

theorem seg_cons {rs : List Row} {b : Nat} {r : Row} {s : List Row} (h : Seg rs b (r :: s)) :
    rs[b]? = some r ∧ Seg rs (b + 1) s := by
  have := seg_append (s₁ := [r]) (s₂ := s) h
  exact ⟨by simpa using this.1 0 r rfl, by simpa using this.2⟩

theorem seg_lt {rs : List Row} {b : Nat} {seg : List Row} (h : Seg rs b seg) (j : Nat)
    (hj : j < seg.length) : b + j < rs.length := by
  have := h j seg[j] (List.getElem?_eq_getElem hj)
  exact (List.getElem?_eq_some_iff.mp this).1

/-! ## The children of an effect -/

/-- Two strictly increasing lists with the same elements are equal. -/
theorem sorted_eq : ∀ (l₁ l₂ : List Nat), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: as, b :: bs, h₁, h₂, h => by
    simp only [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha := (h a).1 (by simp)
      have hb := (h b).2 (by simp)
      simp only [List.mem_cons] at ha hb
      rcases ha with ha | ha
      · exact ha
      · rcases hb with hb | hb
        · exact hb.symm
        · have := h₁.1 b hb; have := h₂.1 a ha; omega
    subst hab
    congr 1
    apply sorted_eq as bs h₁.2 h₂.2
    intro x
    constructor
    · intro hx
      have := (h x).1 (by simp [hx])
      simp only [List.mem_cons] at this
      rcases this with rfl | this
      · have := h₁.1 _ hx; omega
      · exact this
    · intro hx
      have := (h x).2 (by simp [hx])
      simp only [List.mem_cons] at this
      rcases this with rfl | this
      · have := h₂.1 _ hx; omega
      · exact this

/-- The filter of a range by a predicate is the strictly increasing list of the numbers below the
    bound that satisfy it. -/
theorem filter_range_eq (n : Nat) (P : Nat → Bool) (L : List Nat) (hs : L.Pairwise (· < ·))
    (hm : ∀ c, c < n → (P c = true ↔ c ∈ L)) (hl : ∀ x ∈ L, x < n) :
    (List.range n).filter P = L := by
  apply sorted_eq _ _ ((List.pairwise_lt_range).filter _) hs
  intro x
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact (hm x h1).mp h2
  · intro h; exact ⟨hl x h, (hm x (hl x h)).mpr h⟩

theorem children_eq (rs : List Row) (e : Nat) (L : List Nat) (hs : L.Pairwise (· < ·))
    (hm : ∀ c, c < rs.length → ((e < c ∧ (rowAt rs c).par = some e) ↔ c ∈ L))
    (hl : ∀ x ∈ L, x < rs.length) :
    SvelteReactivity.children (graphOf rs : SvelteReactivity.Graph M) e = L := by
  unfold SvelteReactivity.children
  apply filter_range_eq _ _ _ hs _ hl
  intro c hc
  rw [← hm c hc]
  simp only [graphOf, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨a, of_decide_eq_true b⟩, fun ⟨a, b⟩ => ⟨a, decide_eq_true b⟩⟩

/-- The parent of an effect inside a segment. -/
theorem seg_par_rowsL {rs : List Row} {b p : Nat} {es : List (Comp.Eff K V)}
    (hs : Seg rs b (rowsL b p es)) (c : Nat) (h1 : b ≤ c) (h2 : c < b + sizeL es) :
    (c ∈ kidPos b es → (rowAt rs c).par = some p) ∧
    (c ∉ kidPos b es → ∃ q, (rowAt rs c).par = some q ∧ b ≤ q ∧ q < c) := by
  have hlen := rowsL_length b p es
  have hj : c - b < (rowsL b p es).length := by omega
  have hr := hs (c - b) _ (List.getElem?_eq_getElem hj)
  have he : b + (c - b) = c := by omega
  rw [he] at hr
  have := rowsL_par b p es (c - b) _ (List.getElem?_eq_getElem hj)
  rw [he] at this
  rw [rowAt_of hr]
  exact this

/-- The children of an effect whose children are the effects of the list `es` (the root effect,
    a branch effect): the first effects of their rows (sec-reactivity-effect-records). -/
theorem children_list (rs : List Row) (q : Nat) (es : List (Comp.Eff K V))
    (hs : Seg rs (q + 1) (rowsL (q + 1) q es))
    (ho : ∀ c, q + 1 + sizeL es ≤ c → c < rs.length → ∀ q', (rowAt rs c).par = some q' → q' ≠ q) :
    SvelteReactivity.children (graphOf rs : SvelteReactivity.Graph M) q = kidPos (q + 1) es := by
  apply children_eq _ _ _ (kidPos_sorted _ _)
  · intro c hc
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge c (q + 1 + sizeL es) with h3 | h3
      · have := seg_par_rowsL hs c (by omega) h3
        by_cases hk : c ∈ kidPos (q + 1) es
        · exact hk
        · obtain ⟨q', hq', h4, _⟩ := this.2 hk
          rw [h2] at hq'; cases hq'; omega
      · exact absurd h2 (fun h => ho c h3 hc q h rfl)
    · intro hk
      have h1 := kidPos_ge _ _ c hk
      have h2 := kidPos_lt _ _ c hk
      exact ⟨by omega, (seg_par_rowsL hs c h1 h2).1 hk⟩
  · intro x hx
    have := kidPos_lt _ _ x hx
    have hlen := rowsL_length (q + 1) q es
    rcases Nat.eq_zero_or_pos (sizeL es) with h0 | h0
    · rw [h0] at this; have := kidPos_ge _ _ x hx; omega
    · have := seg_lt hs (sizeL es - 1) (by omega); omega

/-- The children of a user effect: none (it is a leaf of the tree). (sec-createusereffect) -/
theorem children_user (rs : List Row) (b : Nat) (ho : Out rs b (b + 1)) :
    SvelteReactivity.children (graphOf rs : SvelteReactivity.Graph M) b = [] := by
  apply children_eq _ _ _ List.Pairwise.nil
  · intro c hc
    simp only [List.not_mem_nil, iff_false, not_and]
    intro h1 h2
    rcases ho c (by omega) hc b h2 with h | h <;> omega
  · simp

/-- The children of the block effect of a branch slot at `b`: its branch effect at `b + 1`
    (sec-createbranchslot, sec-updatebranchslot step 3). -/
theorem children_block (rs : List Row) (b p : Nat) (s : Nat) (c : Path) (ch : List (Option (CMap K V)))
    (alts : List (Tmpl K V)) (key : Option Nat) (br : List (Comp.Eff K V))
    (hs : Seg rs b (rowsE b p (.slot s c ch alts key br))) (ho : Out rs b (b + sizeE (.slot s c ch alts key br))) :
    SvelteReactivity.children (graphOf rs : SvelteReactivity.Graph M) b = [b + 1] := by
  have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
  rw [hsz] at ho
  simp only [rowsE] at hs
  obtain ⟨_, hs1⟩ := seg_cons hs
  obtain ⟨h1, hs2⟩ := seg_cons hs1
  apply children_eq _ _ _ (by simp)
  · intro c hc
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨hlt, hp⟩
      refine Classical.byContradiction fun hne => ?_
      rcases Nat.lt_or_ge c (b + 2 + sizeL br) with h3 | h3
      · have h4 := seg_par_rowsL (rs := rs) (b := b + 1 + 1) (p := b + 1) (es := br) hs2 c (by omega) (by omega)
        by_cases hk : c ∈ kidPos (b + 1 + 1) br
        · rw [h4.1 hk] at hp; cases hp
        · obtain ⟨q, hq, h5, _⟩ := h4.2 hk; rw [hp] at hq; cases hq; omega
      · rcases ho c (by omega) hc b hp with h | h <;> omega
    · rintro rfl
      exact ⟨by omega, by rw [rowAt_of h1]⟩
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact (List.getElem?_eq_some_iff.mp h1).1

/-- The children of the branch effect at `b + 1` of a branch slot at `b`: the effects of the
    branch (sec-createbranchslot, sec-updatebranchslot step 3). -/
theorem children_branch (rs : List Row) (b p : Nat) (s : Nat) (c : Path) (ch : List (Option (CMap K V)))
    (alts : List (Tmpl K V)) (key : Option Nat) (br : List (Comp.Eff K V))
    (hs : Seg rs b (rowsE b p (.slot s c ch alts key br))) (ho : Out rs b (b + sizeE (.slot s c ch alts key br))) :
    SvelteReactivity.children (graphOf rs : SvelteReactivity.Graph M) (b + 1) = kidPos (b + 2) br := by
  have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
  rw [hsz] at ho
  simp only [rowsE] at hs
  obtain ⟨_, hs1⟩ := seg_cons hs
  obtain ⟨_, hs2⟩ := seg_cons hs1
  apply children_list rs (b + 1) br hs2
  intro c h1 hc q' hp heq
  subst heq
  rcases ho c (by omega) hc _ hp with h | h <;> omega

/-- The children of the root effect of a mount: the effects of the tree (sec-mount). -/
theorem children_root (effs : List (Comp.Eff K V)) :
    SvelteReactivity.children (graphOf (rows effs) : SvelteReactivity.Graph M) 0 = kidPos 1 effs := by
  apply children_list (rows effs) 0 effs
  · intro j r h
    simp only [rows, Nat.zero_add]
    rw [Nat.add_comm 1 j]
    simpa using h
  · intro c h1 hc
    simp [rows, rowsL_length] at hc; omega

end SvelteRender.Link
