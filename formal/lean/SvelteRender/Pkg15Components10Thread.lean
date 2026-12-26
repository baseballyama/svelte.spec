/-
  Annex D.6 (SvelteRender), work package 15-components-10: one induction for the invariants of updates.

  An invariant of the machine speaks about the state and about the content that is instantiated, which is not in the state
  while an update visits it. `Thread C T P mL m1` says that `P S l`, for the list `l` of what the content holds (`mL`
  of a list of nodes, `m1` of a unit), is kept by each operation on a unit: its creation, PauseTransitions and
  ResumeTransitions. `Thread.upd` concludes that it is kept by the update of any content, and `Thread.inst` by the
  instantiation of any template whose elements have ids in `T`.
-/
import SvelteRender.Pkg15Components10Keep

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

mutual
/-- Every id of a template, and of the templates of its components, satisfies `T`. -/
def idsIn (T : Nat → Prop) : List CNode → Prop
  | [] => True
  | .node id _ _ _ kids :: rest => T id ∧ idsIn T kids ∧ idsIn T rest
  | .ifb _ kids :: rest => idsIn T kids ∧ idsIn T rest
  | .dyn n _ _ cands :: rest => T (mark n) ∧ idsA T cands ∧ idsIn T rest
/-- The same for a list of templates. -/
def idsA (T : Nat → Prop) : List (List CNode) → Prop
  | [] => True
  | c :: cs => idsIn T c ∧ idsA T cs
end

mutual
theorem idsIn_true : ∀ t : List CNode, idsIn (fun _ => True) t
  | [] => by simp only [idsIn]
  | .node _ _ _ _ kids :: rest => by simp only [idsIn]; exact ⟨trivial, idsIn_true kids, idsIn_true rest⟩
  | .ifb _ kids :: rest => by simp only [idsIn]; exact ⟨idsIn_true kids, idsIn_true rest⟩
  | .dyn _ _ _ cands :: rest => by simp only [idsIn]; exact ⟨trivial, idsA_true cands, idsIn_true rest⟩
theorem idsA_true : ∀ cs : List (List CNode), idsA (fun _ => True) cs
  | [] => by simp only [idsA]
  | c :: cs => by simp only [idsA]; exact ⟨idsIn_true c, idsA_true cs⟩
end

variable (C : UCtx F)

/-- Every operation on a unit keeps `P`. -/
structure Thread (T : Nat → Prop) {α : Type} (P : UState F → List α → Prop) (mL : List INode → List α)
    (m1 : IUnit → List α) : Prop where
  perm : ∀ {S l l'}, P S l → l.Perm l' → P S l'
  nil : mL [] = []
  el : ∀ iid ms kids rest, mL (.el iid ms kids :: rest) = mL [.el iid ms []] ++ mL kids ++ mL rest
  slot : ∀ sc us rest, mL (.slot sc us :: rest) = us.flatMap m1 ++ mL rest
  onn : ∀ k kids, m1 (.mk k .on none kids) = mL kids
  ong : ∀ k g, ∃ c, ∀ kids, m1 (.mk k .on g kids) = c ++ mL kids
  pause : ∀ S E k g kids, P S (E ++ m1 (.mk k .on g kids)) →
    P (pauseUnit C S none (.mk k .on g kids)).1 (E ++ m1 (pauseUnit C S none (.mk k .on g kids)).2)
  resume : ∀ S E k p g kids, P S (E ++ m1 (.mk k (.leaving p) g kids)) →
    P (resumeUnit C S (.mk k (.leaving p) g kids)).1 (E ++ m1 (.mk k .on none kids))
  newE : ∀ S E id path (td : Nat), T id → P S E →
    P (newEl S id path (some td)).1 (E ++ mL [.el (newEl S id path (some td)).2 [] []])
  newM : ∀ S E id (td : Nat) dirs inn, T id → P S E →
    P (newMgrs (newEl S id [] (some td)).1 (newEl S id [] (some td)).2 dirs inn).1
      (E ++ mL [.el (newEl S id [] (some td)).2 (newMgrs (newEl S id [] (some td)).1 (newEl S id [] (some td)).2 dirs inn).2.1 []])
  intros : ∀ S E ns ms, (∀ m ∈ ms, (m, none) ∈ ownL ns) → P S (E ++ mL ns) → P (intros C S ms) (E ++ mL ns)

variable {C} {T : Nat → Prop} {α : Type} {P : UState F → List α → Prop} {mL : List INode → List α} {m1 : IUnit → List α}

theorem perm3 {A B D : List α} : (A ++ B ++ D).Perm (A ++ D ++ B) := by
  rw [List.append_assoc, List.append_assoc]; exact (List.perm_append_comm).append_left A

theorem perm4 {A B D U : List α} : (A ++ B ++ (U ++ D)).Perm (A ++ D ++ B ++ U) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc]; exact List.perm_append_comm

mutual
/-- The instantiation of a template keeps the invariant for the new content, and schedules only intros of this content. -/
theorem Thread.inst (h : Thread C T P mL m1) : ∀ (t : List CNode) (S : UState F) (inn : Option Bool) (ps : List Nat) (E : List α),
    idsIn T t → P S E → P (instC S inn ps t).1 (E ++ mL (instC S inn ps t).2.1) ∧
      ∀ m ∈ (instC S inn ps t).2.2, (m, none) ∈ ownL (instC S inn ps t).2.1
  | [], S, inn, ps, E, _, hP => by
    simp only [instC, h.nil, List.append_nil]; exact ⟨hP, by simp⟩
  | .node id dirs x args kids :: rest, S, inn, ps, E, ht, hP => by
    simp only [instC]
    simp only [idsIn] at ht
    obtain ⟨t1, t2, t3⟩ := ht
    have a1 := h.newM S E id (x.at ps) dirs inn t1 hP
    obtain ⟨a2, b2⟩ := h.inst kids (newMgrs (newEl S id [] (some (x.at ps))).1 (newEl S id [] (some (x.at ps))).2 dirs inn).1 inn (propsOf ps args) _ t2 a1
    obtain ⟨a3, b3⟩ := h.inst rest _ inn ps _ t3 a2
    refine ⟨?_, ?_⟩
    · rw [h.el, ← List.append_assoc, ← List.append_assoc]; exact a3
    · intro m hm
      simp only [ownL, List.mem_append, List.mem_map] at hm ⊢
      rcases hm with (hm | hm) | hm
      · refine Or.inl (Or.inl ⟨m, ?_, rfl⟩)
        simp only [newMgrs, List.mem_map, List.mem_filter] at hm ⊢
        obtain ⟨i, ⟨hi, _⟩, e⟩ := hm
        exact ⟨i, hi, e⟩
      · exact Or.inl (Or.inr (b2 m hm))
      · exact Or.inr (b3 m hm)
  | .ifb c kids :: rest, S, inn, ps, E, ht, hP => by
    simp only [instC]
    simp only [idsIn] at ht
    split
    · obtain ⟨a2, b2⟩ := h.inst kids S (some false) ps E ht.1 hP
      obtain ⟨a3, b3⟩ := h.inst rest (instC S (some false) ps kids).1 inn ps _ ht.2 a2
      refine ⟨?_, ?_⟩
      · simp only [h.slot, List.flatMap_cons, List.flatMap_nil, List.append_nil, h.onn]
        rw [← List.append_assoc]; exact a3
      · intro m hm
        simp only [ownL, ownU, stOwner, liftC_none, List.mem_append, List.not_mem_nil, or_false] at hm ⊢
        exact hm.imp (b2 m) (b3 m)
    · obtain ⟨a3, b3⟩ := h.inst rest S inn ps E ht.2 hP
      refine ⟨by simpa [h.slot] using a3, ?_⟩
      intro m hm
      simp only [ownL, ownU, List.nil_append] at hm ⊢
      exact b3 m hm
  | .dyn n v args cands :: rest, S, inn, ps, E, ht, hP => by
    simp only [instC]
    simp only [idsIn] at ht
    split
    · have a1 := h.newE S E (mark n) (S.var (v.at ps)) 0 ht.1 hP
      obtain ⟨a2, b2⟩ := h.instA cands ((S.var (v.at ps)).headD 0) (newEl S (mark n) (S.var (v.at ps)) (some 0)).1 inn (argsAt ps args) _ ht.2.1 a1
      obtain ⟨a3, b3⟩ := h.inst rest _ inn ps _ ht.2.2 a2
      refine ⟨?_, ?_⟩
      · simp only [h.slot, List.flatMap_cons, List.flatMap_nil, List.append_nil, h.onn]
        rw [h.el, h.nil, List.append_nil, ← List.append_assoc, ← List.append_assoc]; exact a3
      · intro m hm
        simp only [ownL, ownU, stOwner, liftC_none, List.mem_append, List.not_mem_nil, or_false, List.map_nil, false_or] at hm ⊢
        exact hm.imp (b2 m) (b3 m)
    · obtain ⟨a3, b3⟩ := h.inst rest S inn ps E ht.2.2 hP
      refine ⟨by simpa [h.slot] using a3, ?_⟩
      intro m hm
      simp only [ownL, ownU, List.nil_append] at hm ⊢
      exact b3 m hm
theorem Thread.instA (h : Thread C T P mL m1) : ∀ (cs : List (List CNode)) (i : Nat) (S : UState F) (inn : Option Bool) (ps : List Nat) (E : List α),
    idsA T cs → P S E → P (instA S inn ps cs i).1 (E ++ mL (instA S inn ps cs i).2.1) ∧
      ∀ m ∈ (Pkg15Components10.instA S inn ps cs i).2.2, (m, none) ∈ ownL (Pkg15Components10.instA S inn ps cs i).2.1
  | [], _, S, inn, ps, E, _, hP => by simp only [Pkg15Components10.instA, h.nil, List.append_nil]; exact ⟨hP, by simp⟩
  | c :: _, 0, S, inn, ps, E, ht, hP => by
    simp only [idsA] at ht
    simp only [Pkg15Components10.instA]; exact h.inst c S inn ps E ht.1 hP
  | _ :: cs, i + 1, S, inn, ps, E, ht, hP => by
    simp only [idsA] at ht
    simp only [Pkg15Components10.instA]; exact h.instA cs i S inn ps E ht.2 hP
end

theorem Thread.newIf (h : Thread C T P mL m1) (ps : List Nat) (kids : List CNode) (ht : idsIn T kids) (S : UState F)
    (E : List α) (k : Val) (hP : P S E) : P (Pkg15Components10.newIf C ps kids S k).1 (E ++ mL (Pkg15Components10.newIf C ps kids S k).2) := by
  obtain ⟨a, b⟩ := h.inst kids S (some true) ps E ht hP
  exact h.intros _ _ _ _ b a

theorem Thread.newDyn (h : Thread C T P mL m1) (ps : List Nat) (n : Nat) (cands : List (List CNode)) (hn : T (mark n))
    (ht : idsA T cands) (S : UState F) (E : List α) (k : Val) (hP : P S E) :
    P (Pkg15Components10.newDyn C ps n cands S k).1 (E ++ mL (Pkg15Components10.newDyn C ps n cands S k).2) := by
  have a1 := h.newE S E (mark n) k 0 hn hP
  obtain ⟨a, b⟩ := h.instA cands (k.headD 0) (newEl S (mark n) k (some 0)).1 (some true) ps _ ht a1
  unfold Pkg15Components10.newDyn
  dsimp only
  refine h.intros _ _ _ _ (fun m hm => ?_) ?_
  · simp only [ownL, List.mem_append, List.map_nil, List.not_mem_nil, or_false, false_or]
    exact b m hm
  · rw [h.el, h.nil, List.append_nil, ← List.append_assoc]; exact a

/-! ## Updates of the units of a block -/

/-- A fold over units that appends one unit for each. -/
theorem Thread.foldU {γ : Type} (h : Thread C T P mL m1) (st : γ → UState F) (ou : γ → List IUnit) (f : γ → IUnit → γ)
    (hs : ∀ a u E, P (st a) (E ++ (ou a).flatMap m1 ++ m1 u) → P (st (f a u)) (E ++ (ou (f a u)).flatMap m1)) :
    ∀ (us : List IUnit) (a : γ) (E : List α), P (st a) (E ++ (ou a).flatMap m1 ++ us.flatMap m1) →
      P (st (us.foldl f a)) (E ++ (ou (us.foldl f a)).flatMap m1)
  | [], a, E, hP => by simpa using hP
  | u :: us, a, E, hP => by
    rw [List.foldl_cons]
    have h1 := hs a u (E ++ us.flatMap m1) (h.perm hP (by rw [List.flatMap_cons]; exact perm4))
    exact h.foldU st ou f hs us _ E (h.perm h1 perm3)

/-- UpdateBranchSlot keeps the invariant when the creation of a unit and the update of its content do. -/
theorem Thread.slotUpd (h : Thread C T P mL m1) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode)
    (hc : ∀ S E k, P S E → P (create S k).1 (E ++ mL (create S k).2))
    (hu : ∀ S E ks, P S (E ++ mL ks) → P (upd S ks).1 (E ++ mL (upd S ks).2))
    (us : List IUnit) (S : UState F) (E : List α) (hP : P S (E ++ us.flatMap m1)) :
    P (slotUpd C S want create upd us).1 (E ++ (slotUpd C S want create upd us).2.flatMap m1) := by
  unfold MotionU.slotUpd
  dsimp only
  have snoc : ∀ (S : UState F) (E : List α) (out : List IUnit) (u : IUnit),
      P S (E ++ out.flatMap m1 ++ m1 u) → P S (E ++ (out ++ [u]).flatMap m1) := by
    intro S E out u hP
    simpa [List.flatMap_append, List.append_assoc] using hP
  refine h.foldU Prod.fst Prod.snd _ ?_ _ (_, []) E ?_
  · rintro ⟨S1, out⟩ ⟨k, st, g, kids⟩ E' hP'
    simp only [IUnit.key, IUnit.st, IUnit.kids] at hP' ⊢
    by_cases hk : (some k == want) = true <;> simp only [hk, ↓reduceIte, Bool.false_eq_true]
    · cases st with
      | on =>
        obtain ⟨c, hcg⟩ := h.ong k g
        refine snoc _ _ _ _ ?_
        simp only [IUnit.withKids, hcg] at hP' ⊢
        rw [← List.append_assoc] at hP' ⊢
        exact hu _ _ _ hP'
      | leaving p => exact snoc _ _ _ _ hP'
    · cases st with
      | on => exact snoc _ _ _ _ (h.pause _ _ _ _ _ hP')
      | leaving p => exact snoc _ _ _ _ hP'
  · simp only [List.flatMap_nil, List.append_nil]
    split
    · exact hP
    · split
      · refine h.foldU Prod.fst Prod.snd _ ?_ us (S, []) E (by simpa using hP)
        rintro ⟨S1, out⟩ ⟨k, st, g, kids⟩ E' hP'
        simp only [IUnit.key, IUnit.st] at hP' ⊢
        rename_i k0 _
        by_cases hk : (k == k0) = true <;> simp only [hk, ↓reduceIte, Bool.false_eq_true]
        · cases st with
          | on => exact snoc _ _ _ _ hP'
          | leaving p => exact snoc _ _ _ _ (h.resume _ _ _ _ _ _ hP')
        · exact snoc _ _ _ _ hP'
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h.onn]
        rw [← List.append_assoc]
        exact hc _ _ _ hP

theorem Thread.inInst (h : Thread C T P mL m1) (upd : UState F → List INode → UState F × List INode)
    (hu : ∀ S E ks, P S (E ++ mL ks) → P (upd S ks).1 (E ++ mL (upd S ks).2)) (S : UState F) (E : List α) :
    ∀ ks, P S (E ++ mL ks) → P (inInst upd S ks).1 (E ++ mL (inInst upd S ks).2)
  | [], hP => hP
  | .slot _ _ :: _, hP => hP
  | .el iid ms kids :: rest, hP => by
    simp only [Pkg15Components10.inInst]
    rw [h.el, ← List.append_assoc, ← List.append_assoc] at hP ⊢
    exact h.perm (hu _ _ _ (h.perm hP perm3)) perm3

mutual
/-- **An update keeps the invariant**, for every template and every content. -/
theorem Thread.upd (h : Thread C T P mL m1) : ∀ (t : List CNode) (ns : List INode) (S : UState F) (ps : List Nat) (E : List α),
    idsIn T t → P S (E ++ mL ns) → P (updC C S ps t ns).1 (E ++ mL (updC C S ps t ns).2)
  | [], ns, S, ps, E, _, hP => by simp only [updC]; exact hP
  | t :: _, [], S, ps, E, _, hP => by cases t <;> (simp only [updC]; exact hP)
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, S, ps, E, ht, hP => by
    simp only [updC]
    simp only [idsIn] at ht
    rw [h.el, ← List.append_assoc, ← List.append_assoc] at hP ⊢
    have h1 := h.upd kT kids S (propsOf ps args) _ ht.2.1 (h.perm hP perm3)
    exact h.upd rT rest _ ps _ ht.2.2 (h.perm h1 perm3)
  | .node id dirs x args kT :: rT, .slot sc us :: rest, S, ps, E, ht, hP => by
    simp only [updC]
    simp only [idsIn] at ht
    rw [h.slot, ← List.append_assoc] at hP ⊢
    exact h.upd rT rest _ ps _ ht.2.2 hP
  | .ifb c kT :: rT, .el iid ms kids :: rest, S, ps, E, ht, hP => by
    simp only [updC]
    simp only [idsIn] at ht
    rw [h.el, ← List.append_assoc] at hP ⊢
    exact h.upd rT rest _ ps _ ht.2 hP
  | .ifb c kT :: rT, .slot sc us :: rest, S, ps, E, ht, hP => by
    simp only [updC]
    simp only [idsIn] at ht
    rw [h.slot, ← List.append_assoc] at hP ⊢
    refine h.upd rT rest _ ps _ ht.2 (h.perm ?_ perm3)
    exact h.slotUpd _ _ _ (fun S E k hP => h.newIf ps kT ht.1 S E k hP) (fun S E ks hP => h.upd kT ks S ps E ht.1 hP)
      us S _ (h.perm hP perm3)
  | .dyn n v args cands :: rT, .el iid ms kids :: rest, S, ps, E, ht, hP => by
    simp only [updC]
    simp only [idsIn] at ht
    rw [h.el, ← List.append_assoc] at hP ⊢
    exact h.upd rT rest _ ps _ ht.2.2 hP
  | .dyn n v args cands :: rT, .slot sc us :: rest, S, ps, E, ht, hP => by
    simp only [updC]
    simp only [idsIn] at ht
    rw [h.slot, ← List.append_assoc] at hP ⊢
    refine h.upd rT rest _ ps _ ht.2.2 (h.perm ?_ perm3)
    exact h.slotUpd _ _ _ (fun S E k hP => h.newDyn (argsAt ps args) n cands ht.1 ht.2.1 S E k hP)
      (fun S E ks hP => h.inInst _ (fun S E ks hP => h.updA cands _ ks S (argsAt ps args) E ht.2.1 hP) S E ks hP)
      us S _ (h.perm hP perm3)
theorem Thread.updA (h : Thread C T P mL m1) : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (S : UState F) (ps : List Nat) (E : List α),
    idsA T cs → P S (E ++ mL ns) → P (Pkg15Components10.updA C S ps cs i ns).1 (E ++ mL (Pkg15Components10.updA C S ps cs i ns).2)
  | [], _, ns, S, ps, E, _, hP => by simp only [Pkg15Components10.updA]; exact hP
  | c :: _, 0, ns, S, ps, E, ht, hP => by
    simp only [idsA] at ht
    simp only [Pkg15Components10.updA]; exact h.upd c ns S ps E ht.1 hP
  | _ :: cs, i + 1, ns, S, ps, E, ht, hP => by
    simp only [idsA] at ht
    simp only [Pkg15Components10.updA]; exact h.updA cs i ns S ps E ht.2 hP
end

end SvelteRender.Pkg15Components10
