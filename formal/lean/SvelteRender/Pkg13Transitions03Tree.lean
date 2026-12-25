/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the managers of the content of a flush (sec-intros,
  sec-outros). The content is flattened into items: its elements with their managers, and the contents of its units
  that are being removed. `TI S its` says that the managers exist and are different, and that a manager whose
  outro was requested because its unit is being removed has no intro as last run: this is why a
  bidirectional manager alternates between intros and outros, and why its [[Config]] is there when the
  direction is reversed (transition.fn.reuse).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Drain

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend tOfL tOfU)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Items -/

/-- An item of content: an element with its managers, or the content of a unit that is being removed. -/
inductive It where
  | node (iid : Nat) (ms : List Nat)
  | lv (kids : List INode)

/-- The item of a unit that is being removed. -/
def lvI (kids : List INode) : USt → List It
  | .leaving _ => [.lv kids]
  | .on => []

mutual
/-- The items of content. -/
def itsL : List INode → List It
  | [] => []
  | .el iid ms kids :: rest => [.node iid ms] ++ (itsL kids ++ itsL rest)
  | .slot _ us :: rest => itsU us ++ itsL rest
/-- The items of units. -/
def itsU : List IUnit → List It
  | [] => []
  | .mk _ st _ kids :: rest => (lvI kids st ++ itsL kids) ++ itsU rest
end

/-- The managers of an item. -/
def It.ms : It → List Nat
  | .node _ ms => ms
  | .lv _ => []
/-- The managers of items. -/
def mansI (l : List It) : List Nat := l.flatMap It.ms

theorem mansI_append (a b : List It) : mansI (a ++ b) = mansI a ++ mansI b := by simp [mansI]

theorem mem_mansI {l : List It} {m : Nat} : m ∈ mansI l ↔ ∃ iid ms, .node iid ms ∈ l ∧ m ∈ ms := by
  unfold mansI
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨it, h, hm⟩
    cases it with
    | node iid ms => exact ⟨iid, ms, h, hm⟩
    | lv k => cases hm
  · rintro ⟨iid, ms, h, hm⟩; exact ⟨_, h, hm⟩

mutual
theorem node_itsL : ∀ (l : List INode) (iid : Nat) (ms : List Nat), .node iid ms ∈ itsL l ↔ (iid, ms) ∈ nodesL l
  | [], iid, ms => by simp [itsL, nodesL]
  | .el i ms' kids :: rest, iid, ms => by simp [itsL, nodesL, node_itsL kids, node_itsL rest]
  | .slot _ us :: rest, iid, ms => by simp [itsL, nodesL, node_itsU us, node_itsL rest]
theorem node_itsU : ∀ (l : List IUnit) (iid : Nat) (ms : List Nat), .node iid ms ∈ itsU l ↔ (iid, ms) ∈ nodesU l
  | [], iid, ms => by simp [itsU, nodesU]
  | .mk k st g kids :: rest, iid, ms => by
    cases st <;> simp [itsU, lvI, nodesU, node_itsL kids, node_itsU rest]
end

mutual
theorem mansI_itsL : ∀ (l : List INode), mansI (itsL l) = (nodesL l).flatMap (·.2)
  | [] => by simp [itsL, nodesL, mansI]
  | .el i ms kids :: rest => by
    rw [itsL, nodesL, mansI_append, mansI_append, mansI_itsL kids, mansI_itsL rest]; simp [mansI, It.ms]
  | .slot _ us :: rest => by rw [itsL, nodesL, mansI_append, mansI_itsU us, mansI_itsL rest]; simp
theorem mansI_itsU : ∀ (l : List IUnit), mansI (itsU l) = (nodesU l).flatMap (·.2)
  | [] => by simp [itsU, nodesU, mansI]
  | .mk k st g kids :: rest => by
    rw [itsU, nodesU, mansI_append, mansI_append, mansI_itsL kids, mansI_itsU rest]
    cases st <;> simp [mansI, It.ms, lvI]
end

theorem mansOf_eq (l : List INode) : mansOf l = mansI (itsL l) := (mansI_itsL l).symm

theorem els_of_node {l : List INode} {iid : Nat} {ms : List Nat} (h : .node iid ms ∈ itsL l) : iid ∈ elsOf l :=
  List.mem_map.mpr ⟨_, (node_itsL l iid ms).mp h, rfl⟩

theorem itsU_cons (u : IUnit) (us : List IUnit) : itsU (u :: us) = itsU [u] ++ itsU us := by
  obtain ⟨k, st, g, kids⟩ := u; simp [itsU]
theorem itsU_append (a b : List IUnit) : itsU (a ++ b) = itsU a ++ itsU b := by
  induction a with
  | nil => simp [itsU]
  | cons u a ih => rw [List.cons_append, itsU_cons, ih, itsU_cons u a, List.append_assoc]

/-- The managers of a unit that is being removed are managers of the items. -/
def Cl (l : List It) : Prop := ∀ kids, .lv kids ∈ l → ∀ m ∈ mansI (itsL kids), m ∈ mansI l

theorem Cl.append {a b : List It} (h1 : Cl a) (h2 : Cl b) : Cl (a ++ b) := by
  intro kids h m hm
  rw [mansI_append, List.mem_append]
  exact (List.mem_append.mp h).imp (fun h => h1 kids h m hm) (fun h => h2 kids h m hm)
theorem Cl.node (iid : Nat) (ms : List Nat) : Cl [.node iid ms] := by
  intro kids h; simp at h

mutual
theorem cl_itsL : ∀ (l : List INode), Cl (itsL l)
  | [] => fun _ h => by simp [itsL] at h
  | .el _ _ kids :: rest => by rw [itsL]; exact (Cl.node _ _).append ((cl_itsL kids).append (cl_itsL rest))
  | .slot _ us :: rest => by rw [itsL]; exact (cl_itsU us).append (cl_itsL rest)
theorem cl_itsU : ∀ (l : List IUnit), Cl (itsU l)
  | [] => fun _ h => by simp [itsU] at h
  | .mk _ st _ kids :: rest => by
    rw [itsU]
    refine Cl.append ?_ (cl_itsU rest)
    intro k h m hm
    rw [mansI_append, List.mem_append]
    right
    rcases List.mem_append.mp h with h | h
    · cases st with
      | on => cases h
      | leaving p => simp only [lvI, List.mem_singleton, It.lv.injEq] at h; rw [← h]; exact hm
    · exact cl_itsL kids k h m hm
end

/-! ## TransitionsOf -/

mutual
theorem tOfL_sub (u : UState F) : ∀ (l : List INode) (d : Bool), ∀ m ∈ tOfL u d l, m ∈ mansI (itsL l)
  | [], _, _, h => by simp [tOfL] at h
  | .el iid ms kids :: rest, d, m, h => by
    simp only [tOfL, List.mem_append, List.mem_filter] at h
    rw [itsL, mansI_append, mansI_append, List.mem_append, List.mem_append]
    rcases h with (h | h) | h
    · left; simp [mansI, It.ms, h.1]
    · exact .inr (.inl (tOfL_sub u kids d m h))
    · exact .inr (.inr (tOfL_sub u rest d m h))
  | .slot sc us :: rest, d, m, h => by
    simp only [tOfL, List.mem_append] at h
    rw [itsL, mansI_append, List.mem_append]
    exact h.imp (tOfU_sub u us _ m) (tOfL_sub u rest d m)
theorem tOfU_sub (u : UState F) : ∀ (l : List IUnit) (d : Bool), ∀ m ∈ tOfU u d l, m ∈ mansI (itsU l)
  | [], _, _, h => by simp [tOfU] at h
  | .mk k st g kids :: rest, d, m, h => by
    simp only [tOfU, List.mem_append] at h
    rw [itsU, mansI_append, mansI_append, List.mem_append, List.mem_append]
    rcases h with h | h
    · split at h
      · exact .inl (.inr (tOfL_sub u kids d m h))
      · cases h
    · exact .inr (tOfU_sub u rest d m h)
end

mutual
theorem tOfL_nodup (u : UState F) : ∀ (l : List INode) (d : Bool), (mansI (itsL l)).Nodup → (tOfL u d l).Nodup
  | [], _, _ => by simp [tOfL]
  | .el iid ms kids :: rest, d, h => by
    rw [itsL, mansI_append, mansI_append, List.nodup_append, List.nodup_append] at h
    obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h
    have hms : mansI [.node iid ms] = ms := by simp [mansI, It.ms]
    rw [hms] at h1 h5
    simp only [tOfL]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1.filter _, tOfL_nodup u kids d h2, fun a ha b hb => ?_⟩, tOfL_nodup u rest d h3, fun a ha b hb => ?_⟩
    · exact h5 a (List.mem_filter.mp ha).1 b (List.mem_append_left _ (tOfL_sub u kids d b hb))
    · rcases List.mem_append.mp ha with ha | ha
      · exact h5 a (List.mem_filter.mp ha).1 b (List.mem_append_right _ (tOfL_sub u rest d b hb))
      · exact h4 a (tOfL_sub u kids d a ha) b (tOfL_sub u rest d b hb)
  | .slot sc us :: rest, d, h => by
    rw [itsL, mansI_append, List.nodup_append] at h
    simp only [tOfL]
    rw [List.nodup_append]
    exact ⟨tOfU_nodup u us _ h.1, tOfL_nodup u rest d h.2.1, fun a ha b hb =>
      h.2.2 a (tOfU_sub u us _ a ha) b (tOfL_sub u rest d b hb)⟩
theorem tOfU_nodup (u : UState F) : ∀ (l : List IUnit) (d : Bool), (mansI (itsU l)).Nodup → (tOfU u d l).Nodup
  | [], _, _ => by simp [tOfU]
  | .mk k st g kids :: rest, d, h => by
    rw [itsU, mansI_append, mansI_append, List.nodup_append, List.nodup_append] at h
    simp only [tOfU]
    rw [List.nodup_append]
    refine ⟨?_, tOfU_nodup u rest d h.2.1, fun a ha b hb => ?_⟩
    · split
      · exact tOfL_nodup u kids d h.1.2.1
      · simp
    · split at ha
      · exact h.2.2 a (List.mem_append_right _ (tOfL_sub u kids d a ha)) b (tOfU_sub u rest d b hb)
      · cases ha
end

mutual
/-- TransitionsOf has no manager of a unit that is being removed. -/
theorem tOfL_lv (u : UState F) : ∀ (l : List INode) (d : Bool), (mansI (itsL l)).Nodup → ∀ k, .lv k ∈ itsL l →
    ∀ m ∈ mansI (itsL k), m ∉ tOfL u d l
  | [], _, _, _, h, _, _ => by simp [itsL] at h
  | .el iid ms kids :: rest, d, h, k, hk, m, hm => by
    rw [itsL, mansI_append, mansI_append, List.nodup_append, List.nodup_append] at h
    obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h
    have hms : mansI [.node iid ms] = ms := by simp [mansI, It.ms]
    rw [hms] at h1 h5
    simp only [tOfL, List.mem_append, List.mem_filter]
    simp only [itsL, List.mem_append, List.mem_singleton, reduceCtorEq, false_or] at hk
    rcases hk with hk | hk
    · have hc := cl_itsL kids k hk m hm
      rintro ((h | h) | h)
      · exact h5 m h.1 m (List.mem_append_left _ hc) rfl
      · exact tOfL_lv u kids d h2 k hk m hm h
      · exact h4 m hc m (tOfL_sub u rest d m h) rfl
    · have hc := cl_itsL rest k hk m hm
      rintro ((h | h) | h)
      · exact h5 m h.1 m (List.mem_append_right _ hc) rfl
      · exact h4 m (tOfL_sub u kids d m h) m hc rfl
      · exact tOfL_lv u rest d h3 k hk m hm h
  | .slot sc us :: rest, d, h, k, hk, m, hm => by
    rw [itsL, mansI_append, List.nodup_append] at h
    simp only [tOfL, List.mem_append]
    rw [itsL, List.mem_append] at hk
    rcases hk with hk | hk
    · rintro (h' | h')
      · exact tOfU_lv u us _ h.1 k hk m hm h'
      · exact h.2.2 m (cl_itsU us k hk m hm) m (tOfL_sub u rest d m h') rfl
    · rintro (h' | h')
      · exact h.2.2 m (tOfU_sub u us _ m h') m (cl_itsL rest k hk m hm) rfl
      · exact tOfL_lv u rest d h.2.1 k hk m hm h'
theorem tOfU_lv (u : UState F) : ∀ (l : List IUnit) (d : Bool), (mansI (itsU l)).Nodup → ∀ k, .lv k ∈ itsU l →
    ∀ m ∈ mansI (itsL k), m ∉ tOfU u d l
  | [], _, _, _, h, _, _ => by simp [itsU] at h
  | .mk k' st g kids :: rest, d, h, k, hk, m, hm => by
    have hcl : m ∈ mansI (lvI kids st ++ itsL kids) ∨ .lv k ∈ itsU rest := by
      rw [itsU, List.mem_append] at hk
      refine hk.imp (fun hk => ?_) id
      rw [mansI_append]
      rcases List.mem_append.mp hk with hk | hk
      · cases st with
        | on => cases hk
        | leaving p => simp only [lvI, List.mem_singleton, It.lv.injEq] at hk; rw [← hk]; exact List.mem_append_right _ hm
      · exact List.mem_append_right _ (cl_itsL kids k hk m hm)
    rw [itsU, mansI_append, List.nodup_append] at h
    simp only [tOfU, List.mem_append]
    rintro (h' | h')
    · split at h'
      · rename_i hon; subst hon
        rw [itsU, List.mem_append] at hk
        have hn : (mansI (itsL kids)).Nodup := by simpa [lvI] using h.1
        rcases hk with hk | hk
        · exact tOfL_lv u kids d hn k (by simpa [lvI] using hk) m hm h'
        · exact h.2.2 m (by rw [mansI_append]; exact List.mem_append_right _ (tOfL_sub u kids d m h')) m (cl_itsU rest k hk m hm) rfl
      · cases h'
    · rcases hcl with hc | hk
      · exact h.2.2 m hc m (tOfU_sub u rest d m h') rfl
      · exact tOfU_lv u rest d h.2.1 k hk m hm h'
end

mutual
theorem tOfL_congr {u u' : UState F} : ∀ (l : List INode) (d : Bool),
    (∀ m ∈ mansI (itsL l), (u'.mgrs[m]?).map (·.dir) = (u.mgrs[m]?).map (·.dir)) → tOfL u' d l = tOfL u d l
  | [], _, _ => by simp [tOfL]
  | .el iid ms kids :: rest, d, h => by
    rw [itsL, mansI_append, mansI_append] at h
    have hms : mansI [.node iid ms] = ms := by simp [mansI, It.ms]
    rw [hms] at h
    simp only [tOfL]
    rw [tOfL_congr kids d (fun m hm => h m (by simp [hm])), tOfL_congr rest d (fun m hm => h m (by simp [hm]))]
    congr 2
    apply List.filter_congr
    intro m hm
    have := h m (by simp [hm])
    simp only [UState.mgr?]
    cases h1 : u'.mgrs[m]? <;> cases h2 : u.mgrs[m]? <;> rw [h1, h2] at this <;> simp at this
    all_goals simp [this]
  | .slot sc us :: rest, d, h => by
    rw [itsL, mansI_append] at h
    simp only [tOfL]
    rw [tOfU_congr us _ (fun m hm => h m (by simp [hm])), tOfL_congr rest d (fun m hm => h m (by simp [hm]))]
theorem tOfU_congr {u u' : UState F} : ∀ (l : List IUnit) (d : Bool),
    (∀ m ∈ mansI (itsU l), (u'.mgrs[m]?).map (·.dir) = (u.mgrs[m]?).map (·.dir)) → tOfU u' d l = tOfU u d l
  | [], _, _ => by simp [tOfU]
  | .mk k st g kids :: rest, d, h => by
    rw [itsU, mansI_append, mansI_append] at h
    simp only [tOfU]
    rw [tOfL_congr kids _ (fun m hm => h m (by simp [hm])), tOfU_congr rest d (fun m hm => h m (by simp [hm]))]
end

/-! ## The invariant of the content -/

/-- A manager with an outro has no intro as last run. -/
def Q (S : St F) (m : Nat) : Prop :=
  ∀ y : UMgr, S.u.mgrs[m]? = some y → y.dir.isOut = true → S.u.failed = false → NI S.hist m

/-- An element of the content exists with its managers. -/
def Gn (u : UState F) (iid : Nat) (ms : List Nat) : Prop :=
  iid < u.info.length ∧ (∀ m ∈ ms, ∃ y : UMgr, u.mgrs[m]? = some y ∧ y.el = iid ∧ y.alive = true) ∧
  ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → y.alive = true → y.el = iid → m ∈ ms

/-- What holds for an item. -/
def G (S : St F) : It → Prop
  | .node iid ms => Gn S.u iid ms
  | .lv kids => ∀ m ∈ tOfL S.u true kids, Q S m

/-- The invariant of content (see the head of the file). -/
def TI (S : St F) (l : List It) : Prop := (mansI l).Nodup ∧ ∀ it ∈ l, G S it

theorem TI.mgr {S : St F} {l : List It} (h : TI S l) {m : Nat} (hm : m ∈ mansI l) :
    ∃ y : UMgr, S.u.mgrs[m]? = some y ∧ y.alive = true := by
  obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
  obtain ⟨y, a, _, b⟩ := (h.2 _ h1).2.1 m h2
  exact ⟨y, a, b⟩
theorem TI.lt {S : St F} {l : List It} (h : TI S l) {m : Nat} (hm : m ∈ mansI l) : m < S.u.mgrs.length := by
  obtain ⟨y, a, _⟩ := h.mgr hm; exact (List.getElem?_eq_some_iff.mp a).1

theorem TI.left {S : St F} {a b : List It} (h : TI S (a ++ b)) : TI S a :=
  ⟨by have := h.1; rw [mansI_append] at this; exact (List.nodup_append.mp this).1,
    fun it hi => h.2 it (List.mem_append_left _ hi)⟩
theorem TI.right {S : St F} {a b : List It} (h : TI S (a ++ b)) : TI S b :=
  ⟨by have := h.1; rw [mansI_append] at this; exact (List.nodup_append.mp this).2.1,
    fun it hi => h.2 it (List.mem_append_right _ hi)⟩

/-- An operation that leaves the managers of the content alone keeps its invariant. -/
theorem TI.keep' {S S' : St F} {l : List It} {M D : Nat → Prop} (h : TI S l) (hc : Cl l) (f : Fr S S' M D)
    (hd' : ∀ m ∈ mansI l, ¬ D m) (hm' : ∀ kids, .lv kids ∈ l → ∀ m ∈ mansI (itsL kids), ¬ M m) : TI S' l := by
  refine ⟨h.1, fun it hi => ?_⟩
  have get : ∀ m ∈ mansI l, ∃ y y' : UMgr, S.u.mgrs[m]? = some y ∧ S'.u.mgrs[m]? = some y' ∧ y'.el = y.el ∧
      y'.dir = y.dir ∧ y'.alive = y.alive := by
    intro m hm
    have hl := h.lt hm
    have hl' := Nat.lt_of_lt_of_le hl f.mlen
    obtain ⟨y, a, b, c, d⟩ := f.old m _ (List.getElem?_eq_getElem hl') hl
    exact ⟨y, _, a, List.getElem?_eq_getElem hl', b, c, d.elim id (fun e => absurd e.1 (hd' m hm))⟩
  cases it with
  | node iid ms =>
    obtain ⟨g1, g2, g3⟩ := h.2 _ hi
    refine ⟨Nat.lt_of_lt_of_le g1 f.ilen, fun m hm => ?_, fun m y' hy' ha he => ?_⟩
    · obtain ⟨y, y', a, b, c, d, e⟩ := get m (mem_mansI.mpr ⟨iid, ms, hi, hm⟩)
      obtain ⟨z, hz, k1, k2⟩ := g2 m hm
      rw [a] at hz; cases hz
      exact ⟨y', b, c.trans k1, e.trans k2⟩
    · by_cases hl : m < S.u.mgrs.length
      · obtain ⟨y, a, b, c, d⟩ := f.old m y' hy' hl
        refine g3 m y a ?_ (b.symm.trans he)
        rcases d with d | d
        · rw [← d]; exact ha
        · rw [d.2] at ha; cases ha
      · have := f.new m y' hy' (Nat.not_lt.mp hl)
        omega
  | lv kids =>
    have hk := hc kids hi
    intro m hm
    have hcong : tOfL S'.u true kids = tOfL S.u true kids := by
      apply tOfL_congr
      intro m hm
      obtain ⟨y, y', a, b, _, d, _⟩ := get m (hk m hm)
      rw [a, b]; simp [d]
    rw [hcong] at hm
    have hmm := hk m (tOfL_sub _ kids true m hm)
    obtain ⟨y, y', a, b, c, d, e⟩ := get m hmm
    intro z hz ho hf
    rw [b] at hz; cases hz
    exact f.ni hf m (hm' kids hi m (tOfL_sub _ kids true m hm)) (h.lt hmm) (h.2 _ hi m hm y a (by rw [← d]; exact ho) (f.failed hf))

theorem TI.keep {S S' : St F} {l : List It} {M D : Nat → Prop} (h : TI S l) (hc : Cl l) (f : Fr S S' M D)
    (hd : ∀ m ∈ mansI l, ¬ M m ∧ ¬ D m) : TI S' l :=
  h.keep' hc f (fun m hm => (hd m hm).2) (fun kids hi m hm => (hd m (hc kids hi m hm)).1)

/-! ## Updates of content -/

/-- The managers belong to elements that exist. -/
def Bnd (u : UState F) : Prop := ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → y.el < u.info.length

theorem Same.bnd {S S' : St F} (h : Same S S') (hi : S'.u.info = S.u.info) (b : Bnd S.u) : Bnd S'.u := by
  intro m y' hy
  obtain ⟨y, a, e, _⟩ := h.2 m y' hy
  rw [hi, e]; exact b m y a

/-- The invariant of the machine between two operations of a flush. -/
def Good (C : Ctx F) (S : St F) : Prop := Inv C S S.effs S.tasks [] none none ∧ Ready S.hist ∧ Bnd S.u

/-- Content that an operation may process: none of its intros is scheduled. -/
def Pre (S : St F) (l : List It) : Prop := TI S l ∧ ∀ m ∈ S.effs, m ∉ mansI l

/-- What an update that replaces the items `l` by `l'` does. -/
structure Up (S S' : St F) (l l' : List It) : Prop where
  fr : Fr S S' (· ∈ mansI l) (fun _ => False)
  ti : TI S' l'
  sub : ∀ m ∈ mansI l', m ∈ mansI l ∨ S.u.mgrs.length ≤ m
  effs : ∀ m ∈ S'.effs, m ∈ S.effs ∨ (m ∈ mansI l' ∧ S.u.mgrs.length ≤ m)
  lvo : ∀ k, .lv k ∈ l' → ∀ m ∈ mansI (itsL k), m ∈ mansI l

theorem Up.refl {S : St F} {l : List It} (h : TI S l) (hc : Cl l) : Up S S l l :=
  ⟨.refl _ _ _, h, fun _ => .inl, fun _ => .inl, hc⟩

theorem Pre.left {S : St F} {a b : List It} (h : Pre S (a ++ b)) : Pre S a :=
  ⟨h.1.left, fun m hm h' => h.2 m hm (by rw [mansI_append]; exact List.mem_append_left _ h')⟩

theorem disj {S : St F} {a b : List It} (h : TI S (a ++ b)) {m : Nat} (h1 : m ∈ mansI a) (h2 : m ∈ mansI b) : False := by
  have := h.1; rw [mansI_append] at this
  exact (List.nodup_append.mp this).2.2 m h1 m h2 rfl

/-- After the first part has been updated, the second one can be. -/
theorem Up.next {S S1 : St F} {a a1 b : List It} (h : Pre S (a ++ b)) (hb : Cl b) (u : Up S S1 a a1) : Pre S1 b := by
  refine ⟨h.1.right.keep hb u.fr (fun m hm => ⟨fun h' => disj h.1 h' hm, id⟩), fun m hm h' => ?_⟩
  rcases u.effs m hm with e | ⟨_, e⟩
  · exact h.2 m e (by rw [mansI_append]; exact List.mem_append_right _ h')
  · have := h.1.right.lt h'; omega

/-- Two parts of content are updated one after the other. -/
theorem Up.seq {S S1 S2 : St F} {a a1 b b1 : List It} (h : Pre S (a ++ b)) (ha : Cl a1) (u : Up S S1 a a1)
    (v : Up S1 S2 b b1) : Up S S2 (a ++ b) (a1 ++ b1) := by
  have hdis : ∀ m ∈ mansI a1, m ∉ mansI b := by
    intro m hm h'
    rcases u.sub m hm with e | e
    · exact disj h.1 e h'
    · have := h.1.right.lt h'; omega
  have hle := u.fr.mlen
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, fun k hk m hm => ?_⟩
  · refine (u.fr.mono (fun m h => ?_) (fun _ => id)).trans (v.fr.mono (fun m h => ?_) (fun _ => id))
    · rw [mansI_append]; exact List.mem_append_left _ h
    · rw [mansI_append]; exact List.mem_append_right _ h
  · rw [mansI_append, List.nodup_append]
    refine ⟨u.ti.1, v.ti.1, fun m hm m' hm' e => ?_⟩
    subst e
    rcases v.sub m hm' with e | e
    · exact hdis m hm e
    · have := u.ti.lt hm; omega
  · intro it hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (u.ti.keep ha v.fr (fun m hm => ⟨hdis m hm, id⟩)).2 it hi
    · exact v.ti.2 it hi
  · intro m hm
    rw [mansI_append, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact (u.sub m hm).imp .inl id
    · rcases v.sub m hm with e | e
      · exact .inl (.inr e)
      · exact .inr (Nat.le_trans hle e)
  · intro m hm
    rw [mansI_append, List.mem_append]
    rcases v.effs m hm with e | ⟨e1, e2⟩
    · exact (u.effs m e).imp id (fun h => ⟨.inl h.1, h.2⟩)
    · exact .inr ⟨.inr e1, Nat.le_trans hle e2⟩
  · rw [mansI_append, List.mem_append]
    exact (List.mem_append.mp hk).imp (fun h => u.lvo k h m hm) (fun h => v.lvo k h m hm)

/-- Two updates of the same content. -/
theorem Up.trans {S S1 S2 : St F} {a b c : List It} (u : Up S S1 a b) (hs : ∀ m ∈ S1.effs, m ∈ S.effs)
    (hb : ∀ m ∈ mansI b, m ∈ mansI a)
    (v : Up S1 S2 b c) : Up S S2 a c := by
  have hle := u.fr.mlen
  refine ⟨u.fr.trans' v.fr (fun m hl h => (u.sub m h).elim id (fun h => absurd hl (Nat.not_lt.mpr h))), v.ti, fun m hm => ?_, fun m hm => ?_, fun k hk m hm => hb m (v.lvo k hk m hm)⟩
  · rcases v.sub m hm with e | e
    · exact u.sub m e
    · exact .inr (Nat.le_trans hle e)
  · rcases v.effs m hm with e | ⟨e1, e2⟩
    · exact .inl (hs m e)
    · exact .inr ⟨e1, Nat.le_trans hle e2⟩

/-! ## PauseTransitions and ResumeTransitions -/

theorem Marker.mono {p h : List Ev} {el : Nat} {i : Bool} (hp : .flushStart ∉ p) (hm : Marker h el i) : Marker (p ++ h) el i := by
  have hs := seg_append p h hp
  cases i with
  | true =>
    obtain ⟨es, ms, a, b⟩ := hm
    exact ⟨es, ms, a, by rw [hs]; exact b.imp (List.mem_append_right _) (List.mem_append_right _)⟩
  | false =>
    obtain ⟨es, ms, a, b⟩ := hm
    exact ⟨es, ms, a, by rw [hs]; exact List.mem_append_right _ b⟩

theorem Same.get {S S' : St F} (h : Same S S') {m : Nat} {y : UMgr} (hy : S.u.mgrs[m]? = some y) :
    ∃ y' : UMgr, S'.u.mgrs[m]? = some y' ∧ y'.el = y.el ∧ y'.dir = y.dir ∧ y'.alive = y.alive := by
  have hl := (List.getElem?_eq_some_iff.mp hy).1
  rw [← h.1] at hl
  obtain ⟨y0, e0, k⟩ := h.2 m _ (List.getElem?_eq_getElem hl)
  rw [hy] at e0; cases e0
  exact ⟨_, List.getElem?_eq_getElem hl, k⟩

/-- What TransitionIn of several managers needs. -/
def InPre (S : St F) (ms : List Nat) : Prop := ∀ m ∈ ms, ∃ x : UMgr, S.u.mgrs[m]? = some x ∧ x.alive = true ∧
  (S.u.failed = false → Marker S.hist x.el true) ∧ (S.u.failed = false → x.dir.isIn = true → x.dir.isOut = true → NI S.hist m)

theorem transIn_fold {C : Ctx F} : ∀ (ms : List Nat) {S : St F} {E E' : List Nat}, Inv C S E S.tasks [] none none →
    Ready S.hist → ms.Nodup → InPre S ms → (∀ m ∈ E, m ∈ ms ∨ m ∈ E') → (∀ m ∈ E', m ∈ E ∧ m ∉ ms) →
    TOk C S (ms.foldl (transitionIn C) S) E' [] (· ∈ ms)
  | [], S, E, E', I, hR, _, _, h1, h2 =>
    ⟨⟨I.valid, I.env, I.src, I.dinv, I.dasg, I.loc, I.cfg, I.nconfs, I.confs, I.objs, I.reqs, I.runs, I.defs, I.info,
      I.prog, I.rr, I.nothrow, I.doc, fun m hm => I.effs m (h2 m hm).1, fun hf => ⟨fun es ms h m hm =>
        ((I.live hf).1 es ms h m hm).imp (fun h => (h1 m h).elim (fun h => by cases h) id) id, (I.live hf).2⟩, I.tasks, I.tnd⟩,
      hR, .refl _ _ _, rfl, rfl, .refl _, rfl⟩
  | m :: ms, S, E, E', I, hR, hn, hp, h1, h2 => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨x, hx, ha, hmk, hni⟩ := hp m (List.mem_cons_self ..)
    have t := transitionIn_ok (E' := E.filter (· != m)) I hR hx ha hmk hni
      (fun m' h => by by_cases e : m' = m <;> simp [e, h]) (fun m' h => by simpa using h)
    have hf0 := t.fr.failed
    obtain ⟨p, hp1, hp2⟩ := t.fr.hist
    have t2 := transIn_fold ms (E := E.filter (· != m)) (E' := E') t.inv t.ready hn2 (fun m' hm' => by
        obtain ⟨x', hx', ha', hmk', hni'⟩ := hp m' (List.mem_cons_of_mem _ hm')
        obtain ⟨y', hy', k1, k2, k3⟩ := t.same.get hx'
        refine ⟨y', hy', k3.trans ha', fun hf => ?_, fun hf hi ho => ?_⟩
        · rw [hp1, k1]; exact (hmk' (hf0 hf)).mono hp2
        · rw [k2] at hi ho
          exact t.fr.ni hf m' (fun e => hn1 (by rw [← e]; exact hm')) (List.getElem?_eq_some_iff.mp hx').1 (hni' (hf0 hf) hi ho))
      (fun m' h => by
        have h := List.mem_filter.mp h
        rcases h1 m' h.1 with e | e
        · rcases List.mem_cons.mp e with e | e
          · subst e; simp at h
          · exact .inl e
        · exact .inr e)
      (fun m' h => ⟨List.mem_filter.mpr ⟨(h2 m' h).1, by
        have := (h2 m' h).2; simpa using fun e : m' = m => this (by rw [e]; exact List.mem_cons_self ..)⟩,
        fun h' => (h2 m' h).2 (List.mem_cons_of_mem _ h')⟩)
    exact ⟨t2.inv, t2.ready, (t.fr.mono (fun m' e => by rw [e]; exact List.mem_cons_self ..) (fun _ => id)).trans
      (t2.fr.mono (fun m' e => List.mem_cons_of_mem _ e) (fun _ => id)), t2.effs.trans t.effs, t2.info.trans t.info, t.same.trans t2.same, t2.tree.trans t.tree⟩

theorem transOut_fold {C : Ctx F} (p : Nat) : ∀ (ms : List Nat) {S : St F} {E : List Nat}, Inv C S E S.tasks ms none none →
    Ready S.hist → (∀ m ∈ ms, ∃ x : UMgr, S.u.mgrs[m]? = some x ∧ x.alive = true ∧
      (S.u.failed = false → Marker S.hist x.el false)) →
    TOk C S (ms.foldl (transitionOut C p) S) E [] (fun _ => False) ∧ ∀ m ∈ ms, Q (ms.foldl (transitionOut C p) S) m
  | [], S, E, I, hR, _ => ⟨⟨I, hR, .refl _ _ _, rfl, rfl, .refl _, rfl⟩, fun _ h => by cases h⟩
  | m :: ms, S, E, I, hR, hp => by
    obtain ⟨x, hx, ha, hmk⟩ := hp m (List.mem_cons_self ..)
    obtain ⟨t, hq⟩ := transitionOut_ok I hR hx ha hmk p
    have hf0 := t.fr.failed
    obtain ⟨p', hp1, hp2⟩ := t.fr.hist
    obtain ⟨t2, hq2⟩ := transOut_fold p ms t.inv t.ready (fun m' hm' => by
        obtain ⟨x', hx', ha', hmk'⟩ := hp m' (List.mem_cons_of_mem _ hm')
        obtain ⟨y', hy', k1, k2, k3⟩ := t.same.get hx'
        refine ⟨y', hy', k3.trans ha', fun hf => ?_⟩
        rw [hp1, k1]; exact (hmk' (hf0 hf)).mono hp2)
    refine ⟨⟨t2.inv, t2.ready, t.fr.trans t2.fr, t2.effs.trans t.effs, t2.info.trans t.info, t.same.trans t2.same, t2.tree.trans t.tree⟩, fun m' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · intro y hy ho hf
      obtain ⟨y1, hy1, k1, k2, k3⟩ := t.same.get hx
      obtain ⟨y2, hy2, j1, j2, j3⟩ := t2.same.get hy1
      rw [show (ms.foldl (transitionOut C p) (transitionOut C p S m')) = ((m' :: ms).foldl (transitionOut C p) S) from rfl, hy] at hy2
      cases hy2
      refine t2.fr.ni hf m' id (List.getElem?_eq_some_iff.mp hy1).1 (hq (t2.fr.failed hf) ?_)
      rw [← k2, ← j2]; exact ho
    · exact hq2 m' hm'

/-- What pausing and resuming a unit does. -/
theorem content_mark {S : St F} {kids : List INode} (h : TI S (itsL kids)) {u : UState F} {m : Nat} (hm : m ∈ tOfL u true kids) :
    ∃ x : UMgr, S.u.mgrs[m]? = some x ∧ x.alive = true ∧ x.el ∈ elsOf kids := by
  obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp (tOfL_sub u kids true m hm)
  obtain ⟨y, a, b, c⟩ := (h.2 _ h1).2.1 m h2
  exact ⟨y, a, c, by rw [b]; exact els_of_node h1⟩

theorem fr_ps {S S' : St F} {u : UState F} {e : Ev} (hu : PS S.u u none) (he : Silent e) (hne : e ≠ .flushStart)
    (h1 : S'.u = u) (h2 : S'.hist = e :: S.hist) (h3 : S'.effs = S.effs) (M D : Nat → Prop) : Fr S S' M D := by
  have hs : Same S S' := PS.same (q := none) (by rw [h1]; exact hu)
  refine .of hs (by rw [h1]; exact hu.info) (by rw [h1, hu.failed]; exact id) h3 (p := [e]) h2 (by simpa using Ne.symm hne)
    (fun _ m _ h => ?_)
  unfold NI; rw [h2]
  cases e <;> first | exact h | exact he.elim

/-- PauseTransitions of a unit that is shown (sec-pausetransitions). -/
theorem pauseUnit_ok {C : Ctx F} {S : St F} (grp : Option Nat) {u : IUnit} (g : Good C S) (h : Pre S (itsU [u])) (hon : u.st = .on) :
    Good C (pauseUnit C grp S u).1 ∧ Up S (pauseUnit C grp S u).1 (itsU [u]) (itsU [(pauseUnit C grp S u).2]) ∧
      ((pauseUnit C grp S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(pauseUnit C grp S u).2]), m ∈ mansI (itsU [u])) ∧
      (pauseUnit C grp S u).2.key = u.key := by
  obtain ⟨k, st, g', kids⟩ := u
  cases hon
  have hk : itsU [.mk k .on g' kids] = itsL kids := by simp [itsU, lvI]
  rw [hk] at h ⊢
  obtain ⟨I, hR, bn⟩ := g
  have hms : ∀ m ∈ tOfL S.u true kids, _ := fun m hm => content_mark h.1 hm
  have ps : PS S.u { S.u with pends := S.u.pends ++ [⟨(tOfL S.u true kids).length, true, (tOfL S.u true kids).isEmpty, S.u.view⟩] } none :=
    .of_eq rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨I1, hR1⟩ := (I.ps ps (fun _ _ x x' h1 h2 h3 => by cases h1.symm.trans h2; exact h3)).silent (P' := tOfL S.u true kids) hR
    (e := .pause (elsOf kids) (tOfL S.u true kids)) trivial trivial (fun h => by cases h) (fun _ h => by cases h)
    (fun _ _ e => by cases e; exact fun _ => id)
  have f1 := fr_ps (S := S) (S' := { S with
    u := { S.u with pends := S.u.pends ++ [⟨(tOfL S.u true kids).length, true, (tOfL S.u true kids).isEmpty, S.u.view⟩] }
    hist := .pause (elsOf kids) (tOfL S.u true kids) :: S.hist }) ps (e := .pause (elsOf kids) (tOfL S.u true kids)) trivial
    (fun h => by cases h) rfl rfl rfl (fun _ => False) (fun _ => False)
  obtain ⟨t, hq⟩ := transOut_fold S.u.pends.length (tOfL S.u true kids) I1 hR1 (fun m hm => by
    obtain ⟨x, a, b, c⟩ := hms m hm
    exact ⟨x, a, b, fun _ => ⟨_, _, c, List.mem_cons_self ..⟩⟩)
  have he : (pauseUnit C grp S (.mk k .on g' kids)).1.effs = S.effs := t.effs
  have hfr := f1.trans t.fr
  have hks : ∀ m ∈ mansI (itsU [(pauseUnit C grp S (.mk k .on g' kids)).2]), m ∈ mansI (itsL kids) := by
    intro m hm
    rw [mem_mansI] at hm ⊢
    simpa [pauseUnit, itsU, lvI] using hm
  have hkeep := h.1.keep (cl_itsL kids) hfr (fun _ _ => ⟨id, id⟩)
  refine ⟨⟨by rw [he]; exact t.inv, t.ready, t.same.bnd t.info bn⟩, ⟨hfr.mono (fun _ h => h.elim) (fun _ => id), ⟨?_, ?_⟩, fun m hm => .inl (hks m hm),
    fun m hm => .inl (by rw [← he]; exact hm), fun k' hk' m hm => hks m (cl_itsU _ k' hk' m hm)⟩, ⟨he, hks⟩, rfl⟩
  · have : mansI (itsU [(pauseUnit C grp S (.mk k .on g' kids)).2]) = mansI (itsL kids) := by
      simp [pauseUnit, itsU, lvI, mansI, It.ms]
    rw [this]; exact h.1.1
  · intro it hi
    have hi : it = .lv kids ∨ it ∈ itsL kids := by simpa [pauseUnit, itsU, lvI] using hi
    rcases hi with rfl | hi
    · intro m hm
      refine hq m ?_
      rw [← tOfL_congr (u := S.u) (u' := (pauseUnit C grp S (.mk k .on g' kids)).1.u) kids true (fun m hm => ?_)]
      · exact hm
      · obtain ⟨y, hy, _⟩ := h.1.mgr hm
        obtain ⟨y', hy', _, e, _⟩ := t.same.get hy
        have hy' : (pauseUnit C grp S (.mk k .on g' kids)).1.u.mgrs[m]? = some y' := hy'
        rw [hy', hy]; simp [e]
    · exact hkeep.2 it hi

/-- ResumeTransitions of a unit that is being removed (sec-resumetransitions). -/
theorem resumeUnit_ok {C : Ctx F} {S : St F} {u : IUnit} (g : Good C S) (h : Pre S (itsU [u])) :
    Good C (resumeUnit C S u).1 ∧ Up S (resumeUnit C S u).1 (itsU [u]) (itsU [(resumeUnit C S u).2]) ∧
      ((resumeUnit C S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(resumeUnit C S u).2]), m ∈ mansI (itsU [u])) ∧
      (resumeUnit C S u).2.key = u.key ∧ (resumeUnit C S u).2.st = .on := by
  obtain ⟨k, st, g', kids⟩ := u
  cases st with
  | on => exact ⟨g, .refl h.1 (cl_itsU _), ⟨rfl, fun _ => id⟩, rfl, rfl⟩
  | leaving p =>
    have hk : itsU [.mk k (.leaving p) g' kids] = [.lv kids] ++ itsL kids := by simp [itsU, lvI]
    rw [hk] at h ⊢
    have hm1 : mansI ([.lv kids] ++ itsL kids) = mansI (itsL kids) := by simp [mansI, It.ms]
    have hk' : itsU [(resumeUnit C S (.mk k (.leaving p) g' kids)).2] = itsL kids := by simp [resumeUnit, itsU, lvI]
    rw [hk']
    obtain ⟨I, hR, bn⟩ := g
    have hti := h.1.right
    have ps : PS S.u (S.u.setPend p (fun x => { x with live := false })) none := .of_eq rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨I1, hR1⟩ := (I.ps ps (fun _ _ x x' h1 h2 h3 => by cases h1.symm.trans h2; exact h3)).silent (P' := []) hR
      (e := .resume (elsOf kids) (tOfL S.u true kids)) trivial trivial (fun h => by cases h) (fun _ h => by cases h)
      (fun _ _ e => by cases e)
    have f1 := fr_ps (S := S) (S' := { S with
      u := S.u.setPend p (fun x => { x with live := false })
      hist := .resume (elsOf kids) (tOfL S.u true kids) :: S.hist }) ps (e := .resume (elsOf kids) (tOfL S.u true kids)) trivial
      (fun h => by cases h) rfl rfl rfl (· ∈ mansI (itsL kids)) (fun _ => False)
    have t := transIn_fold (tOfL S.u true kids) (E' := S.effs) I1 hR1 (tOfL_nodup _ kids true hti.1) (fun m hm => by
      obtain ⟨x, a, b, c⟩ := content_mark hti hm
      exact ⟨x, a, b, fun _ => ⟨_, _, c, .inr (List.mem_cons_self ..)⟩, fun hf _ ho =>
        h.1.2 (.lv kids) (by simp) m hm x a ho hf⟩) (fun _ h => .inr h)
      (fun m hm => ⟨hm, fun h' => h.2 m hm (by rw [hm1]; exact tOfL_sub _ _ _ _ h')⟩)
    have he : (resumeUnit C S (.mk k (.leaving p) g' kids)).1.effs = S.effs := t.effs
    have hfr := f1.trans (t.fr.mono (fun m h => tOfL_sub _ _ _ _ h) (fun _ => id))
    refine ⟨⟨by rw [he]; exact t.inv, t.ready, t.same.bnd t.info bn⟩, ⟨by rw [hm1]; exact hfr, ⟨hti.1, ?_⟩, fun m hm => .inl (by rw [hm1]; exact hm),
      fun m hm => .inl (by rw [← he]; exact hm), fun k' hk' m hm => (by rw [hm1]; exact cl_itsL _ k' hk' m hm)⟩,
      ⟨he, fun m hm => by rw [hm1]; exact hm⟩, rfl, rfl⟩
    exact (hti.keep' (cl_itsL kids) ((fr_ps ps (S' := { S with
      u := S.u.setPend p (fun x => { x with live := false })
      hist := .resume (elsOf kids) (tOfL S.u true kids) :: S.hist }) (e := .resume (elsOf kids) (tOfL S.u true kids)) trivial
      (fun h => by cases h) rfl rfl rfl (· ∈ tOfL S.u true kids) (fun _ => False)).trans t.fr) (fun _ _ => id)
      (fun k hk m hm => tOfL_lv S.u kids true hti.1 k hk m hm)).2

/-! ## Updating the units of a block -/

/-- The units of a block are processed one after the other. `Ef` says that no intro gets scheduled. -/
theorem mapU_ok {C : Ctx F} {f : St F → IUnit → St F × IUnit} {pre post : IUnit → Prop} (Ef : Prop)
    (hf : ∀ S u, pre u → Good C S → Pre S (itsU [u]) → Good C (f S u).1 ∧ Up S (f S u).1 (itsU [u]) (itsU [(f S u).2]) ∧
      post (f S u).2 ∧ (Ef → (f S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(f S u).2]), m ∈ mansI (itsU [u]))) : ∀ (us : List IUnit) (S : St F), (∀ u ∈ us, pre u) → Good C S → Pre S (itsU us) →
    Good C (mapU f S us).1 ∧ Up S (mapU f S us).1 (itsU us) (itsU (mapU f S us).2) ∧ (∀ u ∈ (mapU f S us).2, post u) ∧
      (Ef → (mapU f S us).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU (mapU f S us).2), m ∈ mansI (itsU us))
  | [], S, _, g, h => ⟨g, .refl h.1 (cl_itsU _), fun _ h => (by cases h), fun _ => ⟨rfl, fun _ => id⟩⟩
  | u :: us, S, hp, g, h => by
    rw [itsU_cons u us] at h ⊢
    obtain ⟨g1, u1, p1, e1⟩ := hf S u (hp u (List.mem_cons_self ..)) g h.left
    obtain ⟨g2, u2, p2, e2⟩ := mapU_ok Ef hf us (f S u).1 (fun v hv => hp v (List.mem_cons_of_mem _ hv)) g1 (u1.next h (cl_itsU _))
    simp only [mapU]
    rw [itsU_cons (f S u).2]
    refine ⟨g2, u1.seq h (cl_itsU _) u2, fun v hv => ?_, fun h => ⟨(e2 h).1.trans (e1 h).1, fun m hm => ?_⟩⟩
    rotate_left
    · rw [mansI_append, List.mem_append] at hm ⊢
      exact hm.imp ((e1 h).2 m) ((e2 h).2 m)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact p1
    · exact p2 v hv

/-- Units are created for the new keys. -/
theorem addU_ok {C : Ctx F} {create : St F → Val → St F × List INode} {S0 : St F} {us0 : List IUnit}
    (hc : ∀ S k, Good C S → Good C (create S k).1 ∧ Up S (create S k).1 [] (itsL (create S k).2)) (h0 : Pre S0 (itsU us0)) :
    ∀ (ks : List Val) (S : St F) (us : List IUnit), Good C S → Up S0 S (itsU us0) (itsU us) →
    Good C (addU create S us ks).1 ∧ Up S0 (addU create S us ks).1 (itsU us0) (itsU (addU create S us ks).2)
  | [], _, _, g, u => ⟨g, u⟩
  | k :: ks, S, us, g, u => by
    unfold addU
    split
    · exact addU_ok hc h0 ks S us g u
    · obtain ⟨g1, u1⟩ := hc S k g
      refine addU_ok hc h0 ks _ _ g1 ?_
      have h0' : Pre S0 (itsU us0 ++ []) := by rw [List.append_nil]; exact h0
      have := u.seq h0' (cl_itsU us) u1
      rw [List.append_nil] at this
      rw [itsU_append]
      simpa [itsU, lvI] using this

/-- The update of a block (sec-updatebranchslot, sec-createeachblock). -/
theorem blockUpd_ok {C : Ctx F} {S : St F} {want : List Val} {grp : Option Nat} {create : St F → Val → St F × List INode}
    {upd : St F → Val → List INode → St F × List INode} {us : List IUnit}
    (hc : ∀ S k, Good C S → Good C (create S k).1 ∧ Up S (create S k).1 [] (itsL (create S k).2))
    (hu : ∀ S k ks, Good C S → Pre S (itsL ks) → Good C (upd S k ks).1 ∧ Up S (upd S k ks).1 (itsL ks) (itsL (upd S k ks).2))
    (g : Good C S) (h : Pre S (itsU us)) :
    Good C (blockUpd C S want grp create upd us).1 ∧
      Up S (blockUpd C S want grp create upd us).1 (itsU us) (itsU (blockUpd C S want grp create upd us).2) := by
  have hpre : ∀ {S S1 : St F} {a b : List It}, Good C S → Pre S a → Up S S1 a b → S1.effs = S.effs → Pre S1 b := by
    intro S S1 a b g h u e
    refine ⟨u.ti, fun m hm h' => ?_⟩
    rw [e] at hm
    rcases u.sub m h' with h1 | h1
    · exact h.2 m hm h1
    · obtain ⟨y, hy, _⟩ := g.1.effs m hm
      have := (List.getElem?_eq_some_iff.mp hy).1; omega
  unfold blockUpd
  dsimp only
  obtain ⟨g1, u1, p1, e1⟩ := mapU_ok (C := C) (f := fun S u => if want.contains u.key then resumeUnit C S u else (S, u))
    (pre := fun _ => True) (post := fun u => want.contains u.key = true → u.st = .on) True (fun S u _ g h => by
      split
      · obtain ⟨a, b, c, d, e⟩ := resumeUnit_ok g h
        exact ⟨a, b, fun _ => e, fun _ => c⟩
      · rename_i hn; exact ⟨g, .refl h.1 (cl_itsU _), fun h => absurd h hn, fun _ => ⟨rfl, fun _ => id⟩⟩) us S (fun _ _ => trivial) g h
  have h1 := hpre g h u1 (e1 trivial).1
  generalize mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us = r1 at *
  obtain ⟨g2, u2, p2, e2⟩ := mapU_ok (C := C) (f := fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u))
    (pre := fun u => want.contains u.key = true → u.st = .on) (post := fun u => want.contains u.key = true → u.st = .on) True (fun S u hp g h => by
      split
      · exact ⟨g, .refl h.1 (cl_itsU _), hp, fun _ => ⟨rfl, fun _ => id⟩⟩
      · rename_i hn
        split
        · rename_i hon
          obtain ⟨a, b, c, d⟩ := pauseUnit_ok grp g h hon
          exact ⟨a, b, fun h => absurd (by rw [← d]; exact h) hn, fun _ => c⟩
        · exact ⟨g, .refl h.1 (cl_itsU _), hp, fun _ => ⟨rfl, fun _ => id⟩⟩) r1.2 r1.1 p1 g1 h1
  have h2 := hpre g1 h1 u2 (e2 trivial).1
  have u12 := u1.trans (fun m hm => by rw [← (e1 trivial).1]; exact hm) (e1 trivial).2 u2
  generalize mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) r1.1 r1.2 = r2 at *
  obtain ⟨g3, u3, _, _⟩ := mapU_ok (C := C) (f := fun S u => if want.contains u.key then
      let q := upd S u.key u.kids
      (q.1, u.withKids q.2)
    else (S, u))
    (pre := fun u => want.contains u.key = true → u.st = .on) (post := fun _ => True) False (fun S u hp g h => by
      dsimp only
      split
      · rename_i hw
        have hon := hp hw
        obtain ⟨k, st, g', kids⟩ := u
        cases hon
        have e1 : itsU [.mk k .on g' kids] = itsL kids := by simp [itsU, lvI]
        rw [e1] at h ⊢
        obtain ⟨a, b⟩ := hu S k kids g h
        refine ⟨a, ?_, trivial, fun h => h.elim⟩
        have : itsU [(IUnit.mk k .on g' kids).withKids (upd S k kids).2] = itsL (upd S k kids).2 := by simp [itsU, lvI, MotionU.IUnit.withKids]
        exact this ▸ b
      · exact ⟨g, .refl h.1 (cl_itsU _), trivial, fun h => h.elim⟩) r2.2 r2.1 p2 g2 h2
  have u123 := u12.trans (fun m hm => by rw [← (e1 trivial).1, ← (e2 trivial).1]; exact hm)
    (fun m hm => (e1 trivial).2 m ((e2 trivial).2 m hm)) u3
  exact addU_ok hc h _ _ _ g3 u123

end SvelteRender.Pkg13Transitions03
