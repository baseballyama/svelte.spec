/-
  Annex D.6 (SvelteRender), area render-motion-int: invariants of the reachable states of the
  machine of removable units (`MotionUnits.lean`): the accounting of PauseTransitions
  (sec-pausetransitions, transition.outro.wait) holds on every state that `mount`, `flush`,
  `frame` and `resolve` reach, not only for single operations under hypotheses as in
  `MotionUnitsInv.lean`.

  The invariant `Inv S T` has a structural part (`Struct`: the facts about runs, counterparts,
  animations and managers that the steps need) and, while the boundary has not failed, an
  accounting part (`Acc`): every live removal counts its outstanding outros (`remL = cnt`, so a
  completed removal has none), and the [[OutroRun]] of a manager that is outstanding for a live
  removal `q` belongs to a manager whose place in the tree is inside the unit being removed by
  `q`, with only shown units in between. `T` is the list of the managers of the tree with that
  owner (`ownL`); a manager has one place (`nd`). `TInv S` is `Inv S (ownL S.tree)`: every
  manager of the tree is accounted for, with no exception. It holds together with `Shape` (the
  tree has the shape of the template while the boundary has not failed, `ConfL`), which is what
  makes the update of a `<svelte:element>` keep all its content. The facts about the units of the
  tree (which units stay and which leave) are in `MotionIntTree.lean`.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-int.
-/
import SvelteRender.MotionIntBal

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace MotionU
namespace Live

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {C : UCtx F}

/-! ## Owners of managers (sec-transition-scopes, sec-pausetransitions) -/

/-- (sec-transition-scopes, sec-pausetransitions step 3) Relabels the owners of a list of managers seen from inside a unit with owner `o`: a manager
    without a nearer unit being removed gets `o`. -/
def liftC (o : Option Nat) (l : List (Nat × Option Nat)) : List (Nat × Option Nat) :=
  l.map (fun e => (e.1, e.2.or o))

/-- The removal of a unit, if it is being removed (sec-outros). -/
def stOwner : USt → Option Nat
  | .on => none
  | .leaving p => some p

mutual
/-- The managers of content (sec-transition-manager) with their owner: the removal of the nearest
    enclosing unit that is being removed, inside the content (`none`: none inside it). -/
def ownL : List INode → List (Nat × Option Nat)
  | [] => []
  | .el _ ms kids :: rest => ms.map (fun m => (m, none)) ++ ownL kids ++ ownL rest
  | .slot _ us :: rest => ownU us ++ ownL rest
/-- The managers of the units of a block with their owner (sec-transition-scopes, sec-outros). -/
def ownU : List IUnit → List (Nat × Option Nat)
  | [] => []
  | .mk _ st _ kids :: rest => liftC (stOwner st) (ownL kids) ++ ownU rest
end

theorem liftC_none (l : List (Nat × Option Nat)) : liftC none l = l := by
  simp [liftC]

theorem liftC_append (o : Option Nat) (a b : List (Nat × Option Nat)) :
    liftC o (a ++ b) = liftC o a ++ liftC o b := by simp [liftC]

theorem liftC_liftC (o o' : Option Nat) (l : List (Nat × Option Nat)) :
    liftC o (liftC o' l) = liftC (o'.or o) l := by
  simp only [liftC, List.map_map]
  apply List.map_congr_left
  intro ⟨m, c⟩ _
  cases c <;> simp

theorem liftC_fst (o : Option Nat) (l : List (Nat × Option Nat)) : (liftC o l).map Prod.fst = l.map Prod.fst := by
  simp [liftC]

theorem mem_liftC_some {o : Option Nat} {l : List (Nat × Option Nat)} {m q : Nat}
    (h : (m, some q) ∈ l) : (m, some q) ∈ liftC o l := by
  simp only [liftC, List.mem_map]; exact ⟨(m, some q), h, rfl⟩

theorem mem_liftC_none {o : Option Nat} {l : List (Nat × Option Nat)} {m : Nat}
    (h : (m, none) ∈ l) : (m, o) ∈ liftC o l := by
  simp only [liftC, List.mem_map]; exact ⟨(m, none), h, by simp⟩

/-- An entry of a lifted list: an inner owner, or the outer one. -/
theorem mem_liftC {o : Option Nat} {l : List (Nat × Option Nat)} {m : Nat} {c : Option Nat}
    (h : (m, c) ∈ liftC o l) : ((m, c) ∈ l ∧ c.isSome) ∨ ((m, none) ∈ l ∧ c = o) := by
  simp only [liftC, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨m', c'⟩, h1, e1, e2⟩ := h
  simp only at e1 e2
  subst e1
  cases c' with
  | none => right; exact ⟨h1, by simp at e2; exact e2.symm⟩
  | some q => left; simp at e2; subst e2; exact ⟨h1, rfl⟩

/-- A manager has one owner in a list without repeated managers. -/
theorem uniq_owner : ∀ (l : List (Nat × Option Nat)), (l.map Prod.fst).Nodup → ∀ (m : Nat) (a b : Option Nat),
    (m, a) ∈ l → (m, b) ∈ l → a = b
  | [], _, _, _, _, ha, _ => by simp at ha
  | (m', c) :: l, h, m, a, b, ha, hb => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.mem_cons, Prod.mk.injEq] at ha hb
    rcases ha with ⟨e1, e2⟩ | ha <;> rcases hb with ⟨e3, e4⟩ | hb
    · rw [e2, e4]
    · subst e1; exact absurd ⟨(m, b), hb, rfl⟩ h.1
    · subst e3; exact absurd ⟨(m, a), ha, rfl⟩ h.1
    · exact uniq_owner l h.2 m a b ha hb

mutual
/-- TransitionsOf (sec-transitionsof) only takes managers whose place has no enclosing unit being
    removed inside the content. -/
theorem tOfL_own (S : UState F) (d : Bool) : ∀ (ns : List INode) (m : Nat), m ∈ tOfL S d ns → (m, none) ∈ ownL ns
  | [], m, h => by simp [tOfL] at h
  | .el _ ms kids :: rest, m, h => by
    simp only [tOfL, List.mem_append, List.mem_filter] at h
    simp only [ownL, List.mem_append, List.mem_map, Prod.mk.injEq, and_true]
    rcases h with (⟨h, _⟩ | h) | h
    · exact Or.inl (Or.inl ⟨m, h, rfl⟩)
    · exact Or.inl (Or.inr (tOfL_own S d kids m h))
    · exact Or.inr (tOfL_own S d rest m h)
  | .slot sc us :: rest, m, h => by
    simp only [tOfL, List.mem_append] at h
    simp only [ownL, List.mem_append]
    rcases h with h | h
    · exact Or.inl (tOfU_own S (d && !sc) us m h)
    · exact Or.inr (tOfL_own S d rest m h)
theorem tOfU_own (S : UState F) (d : Bool) : ∀ (us : List IUnit) (m : Nat), m ∈ tOfU S d us → (m, none) ∈ ownU us
  | [], m, h => by simp [tOfU] at h
  | .mk _ st _ kids :: rest, m, h => by
    simp only [tOfU, List.mem_append] at h
    simp only [ownU, List.mem_append]
    rcases h with h | h
    · split at h
      · rename_i e; subst e
        left; rw [show stOwner USt.on = none from rfl, liftC_none]; exact tOfL_own S d kids m h
      · simp at h
    · exact Or.inr (tOfU_own S d rest m h)
end

/-! ## The invariant -/

/-- The structural facts (sec-transition-run-record, sec-transition-manager): `Good`; the
    counterpart of a run was created before it and is an intro (it reports to no removal) or was
    deactivated (sec-deactivaterun); the runs of animations (sec-applyanimation) have no manager;
    [[OutroRun]] is a run of its manager. -/
structure Struct (S : UState F) : Prop where
  good : Good S
  cpi : ∀ (r : Nat) (x : URun F) (c : Nat), S.runs[r]? = some x → x.cp = some c →
    c < r ∧ ∃ w, S.runs[c]? = some w ∧ (w.pend = none ∨ w.active = false)
  an : ∀ (e r : Nat), (e, r) ∈ S.anims → r < S.runs.length ∧ ∀ z, S.runs[r]? = some z → z.mgr = none
  oi : ∀ (m : Nat) (y : UMgr) (r : Nat), S.mgrs[m]? = some y → y.outroRun = some r → r < S.runs.length
  om : ∀ (m : Nat) (y : UMgr) (r : Nat) (z : URun F), S.mgrs[m]? = some y → y.outroRun = some r → S.runs[r]? = some z → z.mgr = some m

/-- The accounting (sec-pausetransitions, transition.outro.wait) for the managers `T` with their
    owners: a live removal counts its outstanding outros; a run outstanding for a live
    removal `q` belongs to a manager owned by `q`; each manager has one place; managers exist. -/
structure Acc (S : UState F) (T : List (Nat × Option Nat)) : Prop where
  lb : ∀ q, liveb S q = true → remL S q = cnt S q
  own : ∀ (m r : Nat) (x : URun F) (q : Nat), S.runs[r]? = some x → x.mgr = some m → outb q x = true → liveb S q = true →
    (m, some q) ∈ T
  nd : (T.map Prod.fst).Nodup
  bd : ∀ e ∈ T, e.1 < S.mgrs.length

/-- The invariant: the structural facts, and the accounting while the boundary has not failed
    (transition.fn.error: after a failure the content is destroyed and every removal cancelled). -/
structure Inv (S : UState F) (T : List (Nat × Option Nat)) : Prop where
  st : Struct S
  acc : S.failed = false → Acc S T

theorem Acc.perm {S : UState F} {T T' : List (Nat × Option Nat)} (h : T.Perm T') (a : Acc S T) : Acc S T' :=
  ⟨a.lb, fun m r x q h1 h2 h3 h4 => (h.mem_iff).mp (a.own m r x q h1 h2 h3 h4),
    (h.map Prod.fst).nodup_iff.mp a.nd, fun e he => a.bd e ((h.mem_iff).mpr he)⟩

theorem Inv.perm {S : UState F} {T T' : List (Nat × Option Nat)} (h : T.Perm T') (I : Inv S T) : Inv S T' :=
  ⟨I.st, fun e => (I.acc e).perm h⟩

/-- The number of outstanding outros is positive when one exists. -/
theorem cnt_pos {S : UState F} {r : Nat} {x : URun F} {q : Nat} (hx : S.runs[r]? = some x)
    (h : outb q x = true) : 1 ≤ cnt S q := by
  unfold MotionU.cnt
  have := List.countP_pos_iff.mpr ⟨x, List.mem_of_getElem? hx, h⟩
  omega

/-- The runs of a manager whose owner has no outstanding outro are quiet. -/
theorem Acc.quiet {S : UState F} {T : List (Nat × Option Nat)} (a : Acc S T) {m : Nat} {c : Option Nat}
    (hm : (m, c) ∈ T) (hc : ∀ q, c = some q → liveb S q = true → cnt S q = 0) (r : Nat) (z : URun F)
    (hz : S.runs[r]? = some z) (hzm : z.mgr = some m) : Quiet S r := by
  intro x hx q hq
  rw [hz] at hx; cases hx
  cases ho : outb q z
  · rfl
  · have h1 := a.own m r _ q hz hzm ho hq
    have := uniq_owner T a.nd m c (some q) hm h1
    have h2 := hc q this hq
    have h3 := cnt_pos hz ho
    omega

/-- The [[OutroRun]] of a manager whose owner has no outstanding outro is quiet. -/
theorem Inv.quiet {S : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (hf : S.failed = false) {m : Nat} {c : Option Nat}
    (hm : (m, c) ∈ T) (hc : ∀ q, c = some q → liveb S q = true → cnt S q = 0) (y : UMgr) (r : Nat)
    (hy : S.mgrs[m]? = some y) (hr : y.outroRun = some r) : Quiet S r :=
  have hz := List.getElem?_eq_getElem (I.st.oi m y r hy hr)
  (I.acc hf).quiet hm hc r _ hz (I.st.om m y r _ hy hr hz)

theorem Quiet.mono {S S' : UState F} {r : Nat} (h : Quiet S r) (hr : r < S.runs.length) (hm : RunsMono S S')
    (hl : ∀ q, liveb S' q = true → liveb S q = true) : Quiet S' r := by
  intro x' hx' q hq
  cases ho : outb q x'
  · rfl
  · obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem hr⟩
    obtain ⟨x2, hx2, mx⟩ := hm.2 r x hx
    rw [hx'] at hx2; cases hx2
    have := outb_mon mx q ho
    rw [h x hx q (hl q hq)] at this; cases this

theorem Step.lv {S S' : UState F} {k : Nat → Int} (h : Step S S' k) (q : Nat) (hq : liveb S' q = true) :
    liveb S q = true := (h.bal q hq).1

/-- New runs report to no removal, and have a counterpart created before them that is no longer active
    (sec-runtransition step 4). -/
def NewCp (S S' : UState F) : Prop :=
  ∀ (i : Nat) (z : URun F), S.runs.length ≤ i → S'.runs[i]? = some z → z.pend = none ∧ ∀ c, z.cp = some c →
    c < i ∧ ∃ w, S'.runs[c]? = some w ∧ w.active = false

theorem NewCp.of_len {S S' : UState F} (h : S'.runs.length = S.runs.length) : NewCp S S' := by
  intro i z hi hz
  rw [List.getElem?_eq_none (by omega)] at hz; cases hz

theorem NewCp.trans {S1 S2 S3 : UState F} (h1 : NewCp S1 S2) (m2 : RunsMono S2 S3) (h2 : NewCp S2 S3) :
    NewCp S1 S3 := by
  intro i z hi hz
  rcases Nat.lt_or_ge i S2.runs.length with h | h
  · obtain ⟨z2, hz2⟩ : ∃ z2, S2.runs[i]? = some z2 := ⟨_, List.getElem?_eq_getElem h⟩
    obtain ⟨z3, hz3, mz⟩ := m2.2 i z2 hz2
    rw [hz] at hz3; cases hz3
    obtain ⟨hp, h1⟩ := h1 i z2 hi hz2
    refine ⟨mz.pend.trans hp, fun c hc => ?_⟩
    rw [mz.cp] at hc
    obtain ⟨hci, w, hw, aw⟩ := h1 c hc
    obtain ⟨w3, hw3, mw⟩ := m2.2 c w hw
    refine ⟨hci, w3, hw3, ?_⟩
    cases e : w3.active
    · rfl
    · have := mw.act e; rw [aw] at this; cases this
  · exact h2 i z h hz

/-- A step without balance: the structural effects of a step (sec-abortrun without the accounting,
    used once the boundary has failed). -/
structure WStep (S S' : UState F) : Prop where
  good : Good S'
  ml : S'.mgrs.length = S.mgrs.length
  pl : S'.pends.length = S.pends.length
  fl : S'.failed = S.failed
  rmono : RunsMono S S'
  oro : OroSame S S'
  anm : ∀ (e r : Nat), (e, r) ∈ S'.anims → (e, r) ∈ S.anims
  ncp : NewCp S S'

theorem WStep.trans {S1 S2 S3 : UState F} (h1 : WStep S1 S2) (h2 : WStep S2 S3) : WStep S1 S3 :=
  ⟨h2.good, by rw [h2.ml, h1.ml], by rw [h2.pl, h1.pl], by rw [h2.fl, h1.fl], h1.rmono.trans h2.rmono,
    h1.oro.trans h2.oro, (fun e r h => h1.anm e r (h2.anm e r h)), h1.ncp.trans h2.rmono h2.ncp⟩

theorem WStep.refl {S : UState F} (g : Good S) : WStep S S :=
  ⟨g, rfl, rfl, rfl, RunsMono.refl S, OroSame.refl S, (fun _ _ h => h), NewCp.of_len rfl⟩

theorem WStep.of_step {S S' : UState F} {k : Nat → Int} (h : Step S S' k) (n : NewCp S S') : WStep S S' :=
  ⟨h.good, h.ml, h.pl, h.fl, h.rmono, h.oro, h.anm, n⟩

theorem WStep.abortOpt {S : UState F} (g : Good S) (o : Option Nat) : WStep S (MotionU.abortOpt S o) := by
  refine ⟨g.abortOpt o, ?_, ?_, ?_, ?_, ?_, fun _ _ h => ?_, NewCp.of_len (abortOpt_len S o)⟩
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o with
    | none => exact RunsMono.refl S
    | some r => exact RunsMono.setRun S r _ (fun x _ => ⟨rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl, id⟩)
  · cases o <;> exact OroSame.of_eq rfl
  · cases o <;> exact h

theorem WStep.of_eq {S S' : UState F} (g : Good S) (hr : S'.runs = S.runs) (hp : S'.pends = S.pends)
    (hm : S'.mgrs = S.mgrs) (hf : S'.failed = S.failed) (ha : ∀ (e r : Nat), (e, r) ∈ S'.anims → (e, r) ∈ S.anims) :
    WStep S S' := WStep.of_step (Step.of_eq g hr hp hm hf ha) (NewCp.of_len (by rw [hr]))

theorem Struct.of_wstep {S S' : UState F} (I : Struct S) (h : WStep S S') : Struct S' := by
  refine ⟨h.good, ?_, ?_, ?_, ?_⟩
  · intro r x' c hx' hc
    rcases Nat.lt_or_ge r S.runs.length with hr | hr
    · obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem hr⟩
      obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r x hx
      rw [hx'] at hx2; cases hx2
      rw [mx.cp] at hc
      obtain ⟨h1, w, hw, hw'⟩ := I.cpi r x c hx hc
      obtain ⟨w2, hw2, mw⟩ := h.rmono.2 c w hw
      refine ⟨h1, w2, hw2, ?_⟩
      rcases hw' with hw' | hw'
      · left; rw [mw.pend]; exact hw'
      · right
        cases e : w2.active
        · rfl
        · have := mw.act e; rw [hw'] at this; cases this
    · obtain ⟨h1, w, hw, hw'⟩ := (h.ncp r x' hr hx').2 c hc
      exact ⟨h1, w, hw, Or.inr hw'⟩
  · intro e r hm
    obtain ⟨h1, h2⟩ := I.an e r (h.anm e r hm)
    refine ⟨Nat.lt_of_lt_of_le h1 h.rmono.1, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem h1⟩
    obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r x hx
    rw [hz] at hx2; cases hx2
    rw [mx.mgr]; exact h2 x hx
  · intro m y' r hy' hr
    obtain ⟨y, hy, e⟩ := h.oro m y' hy'
    rw [e] at hr
    exact Nat.lt_of_lt_of_le (I.oi m y r hy hr) h.rmono.1
  · intro m y' r z hy' hr hz
    obtain ⟨y, hy, e⟩ := h.oro m y' hy'
    rw [e] at hr
    have hx := List.getElem?_eq_getElem (I.oi m y r hy hr)
    obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r _ hx
    rw [hz] at hx2; cases hx2
    exact mx.mgr.trans (I.om m y r _ hy hr hx)

/-- A balanced step keeps the accounting for the same managers. -/
theorem Acc.of_step {S S' : UState F} {T : List (Nat × Option Nat)} (a : Acc S T)
    (h : Step S S' (fun _ => 0)) (n : NewCp S S') : Acc S' T := by
  refine ⟨?_, ?_, a.nd, fun e he => by rw [h.ml]; exact a.bd e he⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.bal q hq
    have := a.lb q h1
    simp only at h2
    omega
  · intro m r x' q hx' hm ho hq
    rcases Nat.lt_or_ge r S.runs.length with hlt | hge
    · obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r x hx
      rw [hx'] at hx2; cases hx2
      exact a.own m r x q hx (mx.mgr ▸ hm) (outb_mon mx q ho) (h.lv q hq)
    · simp [outb, (n r x' hge hx').1] at ho

theorem Inv.of_step {S S' : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (h : Step S S' (fun _ => 0))
    (n : NewCp S S') : Inv S' T :=
  ⟨I.st.of_wstep (WStep.of_step h n), fun e => (I.acc (by rw [← h.fl]; exact e)).of_step h n⟩

/-- A step without balance from a failed state keeps the invariant. -/
theorem Inv.of_wstep_failed {S S' : UState F} {T T' : List (Nat × Option Nat)} (I : Inv S T) (h : WStep S S')
    (hf : S.failed = true) : Inv S' T' :=
  ⟨I.st.of_wstep h, fun e => by rw [h.fl, hf] at e; cases e⟩

/-! ## TransitionIn (sec-transitionin) -/

theorem good_setMgrI {S : UState F} (h : Good S) (m : Nat) (f : UMgr → UMgr)
    (hi : ∀ x, (f x).introRun = x.introRun ∨ (f x).introRun = none ∨
      ∃ r, (f x).introRun = some r ∧ r < S.runs.length ∧ ∀ z, S.runs[r]? = some z → z.pend = none) :
    Good (S.setMgr m f) := by
  have get : ∀ (i : Nat) (x : UMgr), (S.setMgr m f).mgrs[i]? = some x → ∃ y, S.mgrs[i]? = some y ∧
      (x.introRun = y.introRun ∨ x.introRun = none ∨
        ∃ r, x.introRun = some r ∧ r < S.runs.length ∧ ∀ z, S.runs[r]? = some z → z.pend = none) := by
    intro i x hx
    simp only [UState.setMgr, List.getElem?_modify] at hx
    cases hy : S.mgrs[i]? with
    | none => simp [hy] at hx
    | some y =>
      simp only [hy] at hx
      refine ⟨y, rfl, ?_⟩
      split at hx
      · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
        subst hx; exact hi y
      · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
        subst hx; exact Or.inl rfl
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, c, d⟩
  · intro i x r y hx hr hy
    obtain ⟨w, hw, h1⟩ := get i x hx
    rcases h1 with h1 | h1 | ⟨r', h1, _, h3⟩
    · exact a i w r y hw (by rw [← h1]; exact hr) hy
    · rw [h1] at hr; cases hr
    · rw [h1] at hr; cases hr; exact h3 y hy
  · intro i x r hx hr
    obtain ⟨w, hw, h1⟩ := get i x hx
    rcases h1 with h1 | h1 | ⟨r', h1, h2, _⟩
    · exact b i w r hw (by rw [← h1]; exact hr)
    · rw [h1] at hr; cases hr
    · rw [h1] at hr; cases hr; exact h2

theorem Step.setMgrI {S : UState F} (g : Good S) (m : Nat) (f : UMgr → UMgr)
    (hi : ∀ x, (f x).introRun = x.introRun ∨ (f x).introRun = none ∨
      ∃ r, (f x).introRun = some r ∧ r < S.runs.length ∧ ∀ z, S.runs[r]? = some z → z.pend = none)
    (ho : ∀ x, (f x).outroRun = x.outroRun) : Step S (S.setMgr m f) (fun _ => 0) :=
  ⟨Bal.of_eq rfl rfl, good_setMgrI g m f hi, by simp [UState.setMgr], rfl, rfl, RunsMono.of_eq rfl,
    OroSame.setMgr S m f ho, fun _ _ h => h⟩

theorem Struct.set_failed {S : UState F} (I : Struct S) : Struct ({ S with failed := true } : UState F) :=
  ⟨I.good.of_eq rfl rfl rfl, I.cpi, I.an, I.oi, I.om⟩

theorem Quiet.of_eq' {S S' : UState F} {r : Nat} (h : Quiet S r) (hr : S'.runs = S.runs)
    (hp : S'.pends = S.pends) : Quiet S' r := by
  intro x hx q hq
  rw [hr] at hx
  exact h x hx q (by simpa [liveb, hp] using hq)

/-- TransitionIn (sec-transitionin) of a manager whose [[OutroRun]] is quiet keeps the invariant: it
    aborts or deactivates only that run and [[IntroRun]] (sec-resetrun, sec-deactivaterun), and its
    new intro reports to no removal. -/
theorem inv_transitionIn (C : UCtx F) {S : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (m : Nat)
    (hq : S.failed = false → ∀ y r, S.mgrs[m]? = some y → y.outroRun = some r → Quiet S r) :
    Inv (transitionIn C S m) T := by
  unfold MotionU.transitionIn
  by_cases hft : S.failed = true
  · simp only [hft, ite_true]; exact I
  have hf : S.failed = false := by simpa using hft
  rw [ite_eq_right_of_eq_false _ _ (eq_false hft)]
  simp only [UState.mgr?]
  have g := I.st.good
  cases hx : S.mgrs[m]? with
  | none => exact I
  | some x =>
    simp only
    have s1 : Step S ({ S with inert := S.inert.filter (· != x.el) } : UState F) (fun _ => 0) :=
      Step.of_eq g rfl rfl rfl rfl (fun _ _ h => h)
    generalize hS1 : ({ S with inert := S.inert.filter (· != x.el) } : UState F) = S1 at s1
    have r1 : S1.runs = S.runs := by subst hS1; rfl
    have p1 : S1.pends = S.pends := by subst hS1; rfl
    have m1 : S1.mgrs = S.mgrs := by subst hS1; rfl
    cases hin : x.dir.isIn
    · simp only [Bool.not_false, ite_true]
      cases ho : x.outroRun with
      | none => exact I.of_step s1 (NewCp.of_len (by rw [r1]))
      | some r =>
        simp only
        have qr : Quiet S1 r := (hq hf x r hx ho).of_eq' r1 p1
        have s2 := s1.trans (Step.abortOpt s1.good (some r) (fun r' e => by cases e; exact qr))
        have s3 : Step S (match (MotionU.abortRun S1 r).run? r with
            | some y => if (!y.intro && (C.cfg y.cfg).tick) = true then
                (MotionU.abortRun S1 r).addLog x.el (.tick 1) else MotionU.abortRun S1 r
            | none => MotionU.abortRun S1 r) (fun _ => 0) := by
          split
          · split
            · exact (s2.trans (Step.addLog s2.good _ _)).mono (fun _ _ _ => by simp)
            · exact s2.mono (fun _ _ _ => by simp)
          · exact s2.mono (fun _ _ _ => by simp)
        refine I.of_step s3 (NewCp.of_len ?_)
        split
        · split <;> simp [UState.addLog, MotionU.abortRun, UState.setRun, r1]
        · simp [MotionU.abortRun, UState.setRun, r1]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have s2 : Step S (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) (fun _ => 0) := by
        split
        · exact (s1.trans (Step.abortOpt s1.good x.introRun (fun r e =>
            (quiet_intro g m x hx r e).of_eq' r1 p1))).mono (fun _ _ _ => by simp)
        · exact s1
      have e2 : (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1).runs.length = S.runs.length ∧
          (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1).mgrs = S.mgrs := by
        split
        · exact ⟨by rw [abortOpt_len, r1], by cases x.introRun <;> simp [MotionU.abortOpt, MotionU.abortRun,
            UState.setRun, m1]⟩
        · exact ⟨by rw [r1], m1⟩
      generalize (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) = S2 at s2 e2
      obtain ⟨s3', -, er3⟩ := Step.getConfig C s2.good m
      have s3 := s2.trans s3'
      have hr3 : (getConfig C S2 m).1.runs.length = S.runs.length := by rw [er3, e2.1]
      generalize getConfig C S2 m = R at s3 hr3
      obtain ⟨S3, res⟩ := R
      simp only at s3 hr3
      cases res with
      | none =>
        simp only
        exact ⟨(I.st.of_wstep (WStep.of_step s3 (NewCp.of_len hr3))).set_failed, fun e => by cases e⟩
      | some cd =>
        obtain ⟨c, d⟩ := cd
        simp only
        have hcp : ∀ q, (match S3.mgrs[m]? with
            | some y => y.outroRun
            | none => none) = some q → q < S3.runs.length ∧ Quiet S3 q := by
          intro q hq3
          have hxo : x.outroRun = some q := by
            cases hy3 : S3.mgrs[m]? with
            | none => rw [hy3] at hq3; cases hq3
            | some y3 =>
              rw [hy3] at hq3
              obtain ⟨y, hy, e⟩ := s3.oro m y3 hy3
              rw [hx, Option.some.injEq] at hy; subst hy
              rw [← e]; exact hq3
          have hlt := I.st.oi m x q hx hxo
          exact ⟨by rw [hr3]; exact hlt, (hq hf x q hx hxo).mono hlt s3.rmono (fun q' h => s3.lv q' h)⟩
        have s4 := s3.trans (Step.runTransition C s3.good x.el (some m) c d true _ none hcp
          (fun q e => by cases e) (fun h => absurd rfl h) (fun q e => by cases e))
        obtain ⟨f1, f2, ⟨z0, hz0, mz0⟩, f4⟩ := runTransition_facts C s3.good x.el (some m) c d true _ none
          hcp (fun q e => by cases e) (fun h => absurd rfl h) (fun q e => by cases e)
        generalize hRT : runTransition C S3 x.el (some m) c d true (match S3.mgrs[m]? with
            | some y => y.outroRun
            | none => none) none = RT at s4 f1 f2 hz0 f4
        obtain ⟨S4, r4⟩ := RT
        simp only at s4 f1 f2 hz0 f4
        subst f1
        have s4' : Step S S4 (fun _ => 0) := s4.mono (fun q _ _ => by simp [outb])
        have s5 := s4'.trans (Step.setMgrI s4'.good m (fun y => { y with introRun := some S3.runs.length })
          (fun _ => Or.inr (Or.inr ⟨_, rfl, by rw [f2]; omega, fun z hz => by
            rw [hz0, Option.some.injEq] at hz; subst hz; exact mz0.pend⟩)) (fun _ => rfl))
        refine I.of_step (s5.mono (fun _ _ _ => by simp)) ?_
        intro i z hi hz
        simp only [UState.setMgr] at hz ⊢
        have hiL : i = S3.runs.length := by
          have : i < S4.runs.length := by
            rcases Nat.lt_or_ge i S4.runs.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hz; cases hz
          rw [f2, hr3] at this; rw [hr3]; omega
        subst hiL
        rw [hz0, Option.some.injEq] at hz
        subst hz
        refine ⟨mz0.pend, fun c' hc => ?_⟩
        rw [mz0.cp] at hc
        obtain ⟨h1, -⟩ := hcp c' hc
        exact ⟨h1, f4 c' hc⟩

/-- MaybeScheduleIntro step 3 (sec-maybescheduleintro) and ResumeTransitions step 3
    (sec-resumetransitions): TransitionIn for managers that have no enclosing unit being removed
    keeps the invariant. -/
theorem inv_intros (C : UCtx F) {T : List (Nat × Option Nat)} :
    ∀ (ms : List Nat) (S : UState F), Inv S T → (∀ m ∈ ms, (m, none) ∈ T) →
      Inv (ms.foldl (transitionIn C) S) T
  | [], _, I, _ => I
  | m :: ms, S, I, h => by
    simp only [List.foldl_cons]
    refine inv_intros C ms _ (inv_transitionIn C I m ?_) (fun m' hm' => h m' (by simp [hm']))
    intro hf y r hy hr
    exact I.quiet hf (h m (by simp)) (fun q e => by cases e) y r hy hr

/-! ## Destruction (sec-destroyeffect, sec-stoptransitions) -/

theorem lookup_mem : ∀ (l : List (Nat × Nat)) (a b : Nat), l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x1, x2) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; simp at h; subst h; simp at e; subst e; simp
    · exact List.mem_cons_of_mem _ (lookup_mem l a b h)

/-- (sec-destroyeffect, sec-stoptransitions) A step of destruction: structural, balanced while the boundary has not failed, and changing the
    removals only by cancelling them. -/
structure DStep (S S' : UState F) : Prop where
  w : WStep S S'
  s : S.failed = false → Step S S' (fun _ => 0)
  rl : ∀ q, remL S' q = remL S q
  lv : ∀ q, liveb S' q = true → liveb S q = true

theorem DStep.trans {S1 S2 S3 : UState F} (h1 : DStep S1 S2) (h2 : DStep S2 S3) : DStep S1 S3 :=
  ⟨h1.w.trans h2.w, fun e => ((h1.s e).trans (h2.s (by rw [h1.w.fl]; exact e))).mono (fun _ _ _ => by simp),
    fun q => by rw [h2.rl, h1.rl], fun q h => h1.lv q (h2.lv q h)⟩

theorem DStep.refl {S : UState F} (g : Good S) : DStep S S :=
  ⟨WStep.refl g, fun _ => Step.refl g, fun _ => rfl, fun _ h => h⟩

theorem DStep.of_eq {S S' : UState F} (g : Good S) (hr : S'.runs = S.runs) (hp : S'.pends = S.pends)
    (hm : S'.mgrs = S.mgrs) (hf : S'.failed = S.failed) (ha : ∀ (e r : Nat), (e, r) ∈ S'.anims → (e, r) ∈ S.anims) :
    DStep S S' :=
  ⟨WStep.of_eq g hr hp hm hf ha, fun _ => Step.of_eq g hr hp hm hf ha, fun q => by simp [remL, hp],
    fun q h => by simpa [liveb, hp] using h⟩

theorem DStep.abortOpt {S : UState F} (g : Good S) (o : Option Nat)
    (hq : S.failed = false → ∀ r, o = some r → Quiet S r) : DStep S (MotionU.abortOpt S o) :=
  ⟨WStep.abortOpt g o, fun e => Step.abortOpt g o (hq e), fun q => by simp [remL, abortOpt_pends],
    fun q h => by simpa [liveb, abortOpt_pends] using h⟩

theorem DStep.setMgr {S : UState F} (g : Good S) (m : Nat) (f : UMgr → UMgr)
    (hi : ∀ x, (f x).introRun = x.introRun ∨ (f x).introRun = none) (ho : ∀ x, (f x).outroRun = x.outroRun) :
    DStep S (S.setMgr m f) :=
  ⟨WStep.of_step (Step.setMgr g m f hi ho) (NewCp.of_len (by simp [UState.setMgr])),
    fun _ => Step.setMgr g m f hi ho, fun q => rfl, fun q h => h⟩

/-- Cancelling a removal (sec-resumetransitions step 2, sec-destroyeffect) keeps the balance. -/
theorem DStep.cancel {S : UState F} (g : Good S) (p : Nat) :
    DStep S (S.setPend p (fun x => { x with live := false })) := by
  have hr : ∀ q, remL (S.setPend p (fun x => { x with live := false })) q = remL S q := by
    intro q
    simp only [remL, UState.setPend, List.getElem?_modify]
    by_cases e : p = q
    · subst e; cases S.pends[p]? <;> simp
    · simp [e]
  have hl : ∀ q, liveb (S.setPend p (fun x => { x with live := false })) q = true → liveb S q = true := by
    intro q h
    simp only [liveb, UState.setPend, List.getElem?_modify] at h ⊢
    by_cases e : p = q
    · subst e; cases hx : S.pends[p]? <;> simp [hx] at h
    · simpa [e] using h
  have st : Step S (S.setPend p (fun x => { x with live := false })) (fun _ => 0) := by
    refine ⟨?_, g.of_eq rfl rfl (by simp [UState.setPend]), rfl, by simp [UState.setPend], rfl,
      RunsMono.of_eq rfl, OroSame.of_eq rfl, fun _ _ h => h⟩
    intro q hq
    refine ⟨hl q hq, ?_⟩
    rw [hr q]
    simp [MotionU.cnt, UState.setPend]
  exact ⟨WStep.of_step st (NewCp.of_len rfl), fun _ => st, hr, hl⟩

theorem Inv.of_dstep {S S' : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (h : DStep S S') : Inv S' T :=
  ⟨I.st.of_wstep h.w, fun e => (I.acc (by rw [← h.w.fl]; exact e)).of_step (h.s (by rw [← h.w.fl]; exact e)) h.w.ncp⟩

/-- Every run of manager `m` has been aborted (sec-stoptransitions). -/
def Ab (S : UState F) (m : Nat) : Prop :=
  ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.mgr = some m → x.aborted = true

theorem Ab.mono {S S' : UState F} {m : Nat} (h : Ab S m) (w : RunsMono S S') (l : S'.runs.length = S.runs.length) : Ab S' m := by
  intro r x' hx' hm
  have hx := List.getElem?_eq_getElem (l := S.runs) (i := r) (by rw [← l]; exact (List.getElem?_eq_some_iff.mp hx').1)
  obtain ⟨x2, hx2, mx⟩ := w.2 r _ hx
  rw [hx'] at hx2; cases hx2
  exact mx.ab (h r _ hx (mx.mgr ▸ hm))

/-- The managers whose runs are aborted can leave the accounting. -/
theorem Acc.drop {S : UState F} {T A : List (Nat × Option Nat)} (a : Acc S (T ++ A))
    (h : ∀ e ∈ A, Ab S e.1) : Acc S T := by
  refine ⟨a.lb, ?_, ?_, fun e he => a.bd e (by simp [he])⟩
  · intro m r x q hx hmx ho hq
    have := a.own m r x q hx hmx ho hq
    simp only [List.mem_append] at this
    rcases this with h1 | h1
    · exact h1
    · have := h _ h1 r x hx hmx
      simp [outb, this] at ho
  · have := a.nd
    rw [List.map_append, List.nodup_append] at this
    exact this.1

/-- StopTransitions (sec-stoptransitions) of a manager whose runs are quiet is a step of destruction. -/
theorem DStep.stopRuns {S : UState F} (g : Good S) (m : Nat)
    (hq : S.failed = false → ∀ r x, S.runs[r]? = some x → x.mgr = some m → Quiet S r) : DStep S (MotionU.stopRuns S m) := by
  unfold MotionU.stopRuns
  generalize List.range S.runs.length = l
  induction l generalizing S with
  | nil => exact DStep.refl g
  | cons r l ih =>
    rw [List.foldl_cons]
    have step : ∀ x, S.runs[r]? = some x → x.mgr = some m → DStep S (abortRun S r) := fun x hx hm =>
      DStep.abortOpt g (some r) (fun e r' h => by cases h; exact hq e r x hx hm)
    simp only [UState.run?] at ih ⊢
    cases hx : S.runs[r]? with
    | none => exact ih g hq
    | some x =>
      dsimp only
      by_cases hm : x.mgr = some m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
        have d := step x hx hm
        refine d.trans (ih d.w.good (fun e i z' hz' hzm => ?_))
        have hl : i < S.runs.length := by
          have := (List.getElem?_eq_some_iff.mp hz').1
          simpa [MotionU.abortRun, UState.setRun] using this
        obtain ⟨z2, hz2, mz⟩ := d.w.rmono.2 i _ (List.getElem?_eq_getElem hl)
        rw [hz'] at hz2; cases hz2
        exact (hq (by rw [← d.w.fl]; exact e) i _ (List.getElem?_eq_getElem hl) (mz.mgr ▸ hzm)).mono hl d.w.rmono d.lv
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
        exact ih g hq

/-- StopTransitions aborts every run of the manager (sec-stoptransitions). -/
theorem ab_stopRuns (S : UState F) (m : Nat) : Ab (MotionU.stopRuns S m) m := by
  intro r x hx hm
  rw [stopRuns_get] at hx
  cases h : S.runs[r]? with
  | none => rw [h] at hx; cases hx
  | some z =>
    rw [h] at hx
    simp only [Option.map_some, Option.some.injEq] at hx
    subst hx
    split
    · rfl
    · rename_i hn; rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at hm; exact absurd hm hn

/-- The fold of StopTransitions over the managers of an element (sec-stoptransitions): each
    manager's runs are aborted and it ceases to exist. -/
theorem destroy_fold : ∀ (l : List Nat) (S : UState F), Struct S →
    (S.failed = false → ∀ m ∈ l, ∀ r x, S.runs[r]? = some x → x.mgr = some m → Quiet S r) →
    DStep S (l.foldl (fun S m =>
      (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) S) ∧
    (l.foldl (fun S m => (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) S).runs.length = S.runs.length ∧
    ∀ m ∈ l, Ab (l.foldl (fun S m =>
      (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) S) m
  | [], S, I, _ => ⟨DStep.refl I.good, rfl, fun _ h => by simp at h⟩
  | m :: l, S, I, hq => by
    simp only [List.foldl_cons]
    -- the step for `m`
    have d1 : DStep S (MotionU.stopRuns S m) := .stopRuns I.good m (fun e => hq e m (by simp))
    have l1 := stopRuns_len S m
    have ab1 := ab_stopRuns S m
    generalize (MotionU.stopRuns S m) = S1 at d1 ab1 l1
    have d2 := d1.trans (DStep.setMgr d1.w.good m (fun x => { x with alive := false }) (fun _ => Or.inl rfl)
      (fun _ => rfl))
    have ab2 : Ab (S1.setMgr m (fun x => { x with alive := false })) m := ab1
    have I2 : Struct (S1.setMgr m (fun x => { x with alive := false })) := I.of_wstep d2.w
    have l2 : (S1.setMgr m (fun x => { x with alive := false })).runs.length = S.runs.length := l1
    obtain ⟨d3, l3, ab3⟩ := destroy_fold l _ I2 (fun e m' hm' r x' hx' hxm => by
      have hl : r < S.runs.length := by rw [← l2]; exact (List.getElem?_eq_some_iff.mp hx').1
      obtain ⟨x2, hx2, mx⟩ := d2.w.rmono.2 r _ (List.getElem?_eq_getElem hl)
      rw [hx'] at hx2; cases hx2
      exact (hq (by rw [← d2.w.fl]; exact e) m' (by simp [hm']) r _ (List.getElem?_eq_getElem hl) (mx.mgr ▸ hxm)).mono hl d2.w.rmono d2.lv)
    refine ⟨d2.trans d3, l3.trans l2, fun m' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with e | e
    · subst e; exact ab2.mono d3.w.rmono l3
    · exact ab3 m' e

/-- The pieces of `destroyEl` after StopTransitions: the animation of the element (sec-abortrun,
    animate.abort). -/
def dAnim (S : UState F) (iid : Nat) : UState F :=
  match S.anims.lookup iid with
  | some r => { MotionU.abortRun S r with anims := S.anims.filter (·.1 != iid) }
  | none => S

/-- The teardown of the element with the teardown view (transition.outro.teardown-view). -/
def dTd (S : UState F) (v : List (Nat × Val)) (iid : Nat) : UState F :=
  match (infoOf S iid).2.2 with
  | some w => S.addLog iid (.teardown (seen S v w))
  | none => S

/-- The removal of the element from the document (sec-destroyeffect). -/
def dRec (S : UState F) (iid : Nat) : UState F :=
  { S with els := S.els.filter (· != iid), inert := S.inert.filter (· != iid), fixed := S.fixed.filter (· != iid) }

theorem destroyEl_eq (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    destroyEl S v iid ms = dRec (dTd (dAnim (ms.foldl (fun S m =>
      (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) S) iid) v iid) iid := rfl

theorem dTail_len (S : UState F) (v : List (Nat × Val)) (iid : Nat) : (dRec (dTd (dAnim S iid) v iid) iid).runs.length = S.runs.length := by
  unfold dRec dTd dAnim
  dsimp only
  split <;> split <;> simp [UState.addLog, MotionU.abortRun, UState.setRun]

theorem dstep_dAnim {S : UState F} (I : Struct S) (iid : Nat) : DStep S (dAnim S iid) := by
  unfold dAnim
  have g1 := I.good
  split
  · rename_i r hr
    have hm := lookup_mem _ _ _ hr
    obtain ⟨hlt, hmg⟩ := I.an iid r hm
    have a1 := DStep.abortOpt g1 (some r) (fun _ r' e => by
      cases e
      apply Quiet.of_pend
      intro z hz
      cases hp : z.pend
      · rfl
      · have := (g1.rp r z hz (by simp [hp])).2
        rw [hmg z hz] at this; cases this)
    exact a1.trans (DStep.of_eq a1.w.good rfl rfl rfl rfl (fun e r h => by
      simp only [List.mem_filter] at h; exact h.1))
  · exact DStep.refl g1

theorem dstep_dTd {S : UState F} (g : Good S) (v : List (Nat × Val)) (iid : Nat) : DStep S (dTd S v iid) := by
  unfold dTd
  split
  · exact DStep.of_eq g rfl rfl rfl rfl (fun _ _ h => h)
  · exact DStep.refl g

theorem dstep_dRec {S : UState F} (g : Good S) (iid : Nat) : DStep S (dRec S iid) :=
  DStep.of_eq g rfl rfl rfl rfl (fun _ _ h => h)

/-- The destruction of an element instance (sec-destroyeffect with StopTransitions): when the
    runs of its managers are quiet, the invariant holds without its managers. -/
theorem inv_destroyEl {S : UState F} {T A : List (Nat × Option Nat)} (v : List (Nat × Val)) (iid : Nat)
    (ms : List Nat) (I : Inv S (T ++ A)) (hA : ∀ e ∈ A, e.1 ∈ ms)
    (hq : S.failed = false → ∀ m ∈ ms, ∀ r x, S.runs[r]? = some x → x.mgr = some m → Quiet S r) :
    Inv (destroyEl S v iid ms) T ∧ DStep S (destroyEl S v iid ms) := by
  rw [destroyEl_eq]
  obtain ⟨d1, -, ab1⟩ := destroy_fold ms S I.st hq
  generalize (ms.foldl (fun S m =>
      (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) S) = S1 at d1 ab1
  have I1 := I.of_dstep d1
  have d2 := dstep_dAnim I1.st iid
  have I2 := I1.of_dstep d2
  have d3 := dstep_dTd I2.st.good v iid
  have I3 := I2.of_dstep d3
  have d4 := (d2.trans d3).trans (dstep_dRec I3.st.good iid)
  refine ⟨⟨(I1.of_dstep d4).st, fun e => ((I1.of_dstep d4).acc e).drop
    (fun x hx => (ab1 x.1 (hA x hx)).mono d4.w.rmono (dTail_len S1 v iid))⟩, d1.trans d4⟩

/-- (sec-outros, sec-pausetransitions) The owner of content being destroyed has no outstanding outro: it is cancelled or completed,
    or there is none. -/
def Z (S : UState F) (o : Option Nat) : Prop := ∀ q, o = some q → liveb S q = true → remL S q = 0

theorem Z.mono {S S' : UState F} {o : Option Nat} (h : Z S o) (d : DStep S S') : Z S' o :=
  fun q e hq => by rw [d.rl]; exact h q e (d.lv q hq)

theorem Acc.quietZ {S : UState F} {T : List (Nat × Option Nat)} (a : Acc S T) {m : Nat} {o : Option Nat}
    (hm : (m, o) ∈ T) (hz : Z S o) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x) (hxm : x.mgr = some m) :
    Quiet S r :=
  a.quiet hm (fun q e hq => by rw [← a.lb q hq]; exact hz q e hq) r x hx hxm

theorem perm_of_count {l1 l2 : List (Nat × Option Nat)} (h : ∀ a, l1.count a = l2.count a) : l1.Perm l2 :=
  List.perm_iff_count.mpr h

theorem liftC_ms (o : Option Nat) (ms : List Nat) : liftC o (ms.map (fun m => (m, none))) = ms.map (fun m => (m, o)) := by
  simp [liftC]

mutual
/-- Destroying content (sec-destroyeffect) whose owner has no outstanding outro keeps the invariant
    without its managers; the removals of its units are cancelled. -/
theorem inv_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F) (E : List (Nat × Option Nat))
    (o : Option Nat), Inv S (E ++ liftC o (ownL ns)) → (S.failed = false → Z S o) →
    Inv (destroyL S v ns) E ∧ DStep S (destroyL S v ns)
  | [], S, E, o, I, _ => by
    simp only [destroyL]
    exact ⟨I.perm (by simp [liftC, ownL]), DStep.refl I.st.good⟩
  | .el iid ms kids :: rest, S, E, o, I, hz => by
    simp only [destroyL]
    simp only [ownL, liftC_append, liftC_ms] at I
    have I' : Inv S ((E ++ liftC o (ownL kids) ++ liftC o (ownL rest)) ++ ms.map (fun m => (m, o))) :=
      I.perm (perm_of_count (fun a => by simp [List.count_append]; omega))
    obtain ⟨I1, d1⟩ := inv_destroyEl v iid ms I' (fun e he => by
        simp only [List.mem_map] at he; obtain ⟨m, hm, rfl⟩ := he; exact hm)
      (fun hf m hm r x hx hxm => (I'.acc hf).quietZ (by simp [hm]) (hz hf) r x hx hxm)
    obtain ⟨I2, d2⟩ := inv_destroyL v kids _ (E ++ liftC o (ownL rest)) o
      (I1.perm (perm_of_count (fun a => by simp [List.count_append]; omega)))
      (fun hf => (hz (by rw [← d1.w.fl]; exact hf)).mono d1)
    obtain ⟨I3, d3⟩ := inv_destroyL v rest _ E o I2
      (fun hf => ((hz (by rw [← d1.w.fl, ← d2.w.fl]; exact hf)).mono d1).mono d2)
    exact ⟨I3, (d1.trans d2).trans d3⟩
  | .slot sc us :: rest, S, E, o, I, hz => by
    simp only [destroyL]
    simp only [ownL, liftC_append] at I
    obtain ⟨I1, d1⟩ := inv_destroyU v us _ (E ++ liftC o (ownL rest)) o
      (I.perm (perm_of_count (fun a => by simp [List.count_append]; omega))) hz
    obtain ⟨I2, d2⟩ := inv_destroyL v rest _ E o I1
      (fun hf => (hz (by rw [← d1.w.fl]; exact hf)).mono d1)
    exact ⟨I2, d1.trans d2⟩
theorem inv_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F) (E : List (Nat × Option Nat))
    (o : Option Nat), Inv S (E ++ liftC o (ownU us)) → (S.failed = false → Z S o) →
    Inv (destroyU S v us) E ∧ DStep S (destroyU S v us)
  | [], S, E, o, I, _ => by
    simp only [destroyU]
    exact ⟨I.perm (by simp [liftC, ownU]), DStep.refl I.st.good⟩
  | .mk k st g kids :: rest, S, E, o, I, hz => by
    simp only [ownU, liftC_append, liftC_liftC] at I
    cases st with
    | on =>
      simp only [destroyU]
      obtain ⟨I1, d1⟩ := inv_destroyL v kids S (E ++ liftC o (ownU rest)) o
        (I.perm (perm_of_count (fun a => by simp [stOwner, List.count_append]; omega))) hz
      obtain ⟨I2, d2⟩ := inv_destroyU v rest _ E o I1
        (fun hf => (hz (by rw [← d1.w.fl]; exact hf)).mono d1)
      exact ⟨I2, d1.trans d2⟩
    | leaving p =>
      simp only [destroyU]
      have d0 := DStep.cancel I.st.good p
      have I0 := I.of_dstep d0
      have hz0 : Z (S.setPend p (fun x => { x with live := false })) (some p) := by
        intro q e hq
        cases e
        simp only [liveb, UState.setPend, List.getElem?_modify, ite_true] at hq
        cases hx : S.pends[p]? <;> simp [hx] at hq
      obtain ⟨I1, d1⟩ := inv_destroyL v kids _ (E ++ liftC o (ownU rest)) (some p)
        (I0.perm (perm_of_count (fun a => by simp [stOwner, List.count_append]; omega))) (fun _ => hz0)
      obtain ⟨I2, d2⟩ := inv_destroyU v rest _ E o I1
        (fun hf => ((hz (by rw [← d0.w.fl, ← d1.w.fl]; exact hf)).mono d0).mono d1)
      exact ⟨I2, (d0.trans d1).trans d2⟩
end

/-! ## PauseTransitions and ResumeTransitions of a unit (sec-pausetransitions, sec-resumetransitions) -/

theorem Struct.of_ostep {S S' : UState F} {p : Nat} {M : List Nat} {k n : Int} (I : Struct S)
    (h : OStep S S' p M k n) : Struct S' := by
  refine ⟨h.good, ?_, ?_, ?_, ?_⟩
  · intro r x' c hx' hc
    rcases Nat.lt_or_ge r S.runs.length with hr | hr
    · obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem hr⟩
      obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r x hx
      rw [hx'] at hx2; cases hx2
      rw [mx.cp] at hc
      obtain ⟨h1, w, hw, hw'⟩ := I.cpi r x c hx hc
      obtain ⟨w2, hw2, mw⟩ := h.rmono.2 c w hw
      refine ⟨h1, w2, hw2, ?_⟩
      rcases hw' with hw' | hw'
      · left; rw [mw.pend]; exact hw'
      · right
        cases e : w2.active
        · rfl
        · have := mw.act e; rw [hw'] at this; cases this
    · obtain ⟨h1, w, hw, hw'⟩ := h.ncp r x' c hr hx' hc
      exact ⟨h1, w, hw, Or.inr hw'⟩
  · intro e r hm
    obtain ⟨h1, h2⟩ := I.an e r (h.anm e r hm)
    refine ⟨Nat.lt_of_lt_of_le h1 h.rmono.1, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem h1⟩
    obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r x hx
    rw [hz] at hx2; cases hx2
    rw [mx.mgr]; exact h2 x hx
  · intro m y' r hy' hr
    obtain ⟨y, hy, e | ⟨-, r', z, hr', hz, -⟩⟩ := h.oro m y' hy'
    · rw [e] at hr
      exact Nat.lt_of_lt_of_le (I.oi m y r hy hr) h.rmono.1
    · rw [hr] at hr'; cases hr'
      rcases Nat.lt_or_ge r S'.runs.length with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none h1] at hz; cases hz
  · intro m y' r x' hy' hr hx'
    obtain ⟨y, hy, e | ⟨-, r', z, hr', hz, -, hzm⟩⟩ := h.oro m y' hy'
    · rw [e] at hr
      have hx := List.getElem?_eq_getElem (I.oi m y r hy hr)
      obtain ⟨x2, hx2, mx⟩ := h.rmono.2 r _ hx
      rw [hx'] at hx2; cases hx2
      exact mx.mgr.trans (I.om m y r _ hy hr hx)
    · rw [hr] at hr'; cases hr'
      rw [hx'] at hz; cases hz; exact hzm

/-- The structural facts survive a new removal (sec-pausetransitions step 2). -/
theorem Struct.push_pend {S : UState F} (I : Struct S) (x : UPend) :
    Struct ({ S with pends := S.pends ++ [x] } : UState F) := by
  obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := I
  refine ⟨⟨a, b, fun r y q hy hq => ?_, d⟩, e, f, g, i⟩
  have := c r y q hy hq
  simp; omega

theorem pauseUnit_fst (C : UCtx F) (S : UState F) (grp : Option Nat) (k : Val) (st : USt) (g0 : Option Nat)
    (kids : List INode) :
    (pauseUnit C S grp (.mk k st g0 kids)).1 = (tOfL S true kids).foldl (fun S' m => transitionOut C S' m S.pends.length)
      ({ S with pends := S.pends ++ [⟨(tOfL S true kids).length, true, (tOfL S true kids).isEmpty, S.view⟩] } : UState F) := rfl

theorem pauseUnit_snd (C : UCtx F) (S : UState F) (grp : Option Nat) (k : Val) (st : USt) (g0 : Option Nat)
    (kids : List INode) :
    (pauseUnit C S grp (.mk k st g0 kids)).2 = .mk k (.leaving S.pends.length) grp kids := rfl

/-- **PauseTransitions of a unit keeps the invariant** (sec-pausetransitions, transition.outro.wait):
    the new removal counts its outstanding outros, which belong to managers of TransitionsOf, whose
    owner is now the unit. -/
theorem inv_pauseUnit (C : UCtx F) {S : UState F} {E : List (Nat × Option Nat)} (grp : Option Nat) (k : Val)
    (st : USt) (g0 : Option Nat) (kids : List INode) (I : Inv S (E ++ ownL kids)) :
    Inv (pauseUnit C S grp (.mk k st g0 kids)).1 (E ++ liftC (some S.pends.length) (ownL kids)) ∧
    ((pauseUnit C S grp (.mk k st g0 kids)).1.failed = false → S.failed = false) ∧
    (pauseUnit C S grp (.mk k st g0 kids)).2 = .mk k (.leaving S.pends.length) grp kids := by
  rw [pauseUnit_fst]
  refine ⟨?_, ?_, rfl⟩
  all_goals
    generalize hms : tOfL S true kids = ms
    generalize hp : S.pends.length = p
    generalize hS1 : ({ S with pends := S.pends ++ [⟨ms.length, true, ms.isEmpty, S.view⟩] } : UState F) = S1
  all_goals
    have I1 : Struct S1 := by rw [← hS1]; exact I.st.push_pend _
    have hp1 : p < S1.pends.length := by rw [← hS1, ← hp]; simp
    have hmgr : ∀ m ∈ ms, (S1.mgrs[m]?).isSome := by
      intro m hm; rw [← hS1]; rw [← hms] at hm; exact tOfL_mgr S true kids m hm
    have hc1 : cnt S1 p = 0 := by
      have : cnt S1 p = cnt S S.pends.length := by rw [← hS1, ← hp]; rfl
      rw [this]; exact cnt_new S I.st.good
    have hr1 : remL S1 p = if ms.isEmpty then 0 else ms.length := by
      rw [← hS1, ← hp]; simp [remL]
    obtain ⟨K, hK⟩ := OStep.fold C p ms ms S1 I1.good hmgr (fun m hm => hm) hp1 (fun _ => by
      rw [hc1, hr1]; split
      · rename_i h; simp at h; subst h; simp
      · omega)
  rotate_left
  · exact fun hf => by have h := (hK.ok hf).1; rw [← hS1] at h; exact h
  · refine ⟨I1.of_ostep hK, fun hf => ?_⟩
    obtain ⟨hf1, hK1⟩ := hK.ok hf
    have hf0 : S.failed = false := by rw [← hS1] at hf1; exact hf1
    have a := I.acc hf0
    -- facts about S1
    have l1 : ∀ q, q ≠ p → liveb S1 q = liveb S q ∧ remL S1 q = remL S q := by
      intro q hq
      rw [← hS1, ← hp] at *
      rcases Nat.lt_or_ge q S.pends.length with h | h
      · simp [liveb, remL, List.getElem?_append_left h]
      · have h' : S.pends.length < q := by omega
        have e1 : S.pends[q]? = none := List.getElem?_eq_none (by omega)
        have e2 : (S.pends ++ [(⟨ms.length, true, ms.isEmpty, S.view⟩ : UPend)])[q]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [liveb, remL, e1, e2]
    have c1 : ∀ q, cnt S1 q = cnt S q := by intro q; rw [← hS1]; rfl
    have m1 : S1.mgrs = S.mgrs := by rw [← hS1]
    have r1 : S1.runs = S.runs := by rw [← hS1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨hq1, e⟩ := hK.bal q hq
      by_cases eq : q = p
      · subst eq
        have hRK : (remL S1 q : Int) = K := by rw [hr1, hK1]; cases ms <;> simp
        simp only [at1, ite_true] at e
        rw [hc1] at e; omega
      · simp only [at1, eq, ite_false] at e
        obtain ⟨l1a, l1b⟩ := l1 q eq
        rw [l1a] at hq1
        have := a.lb q hq1
        rw [l1b, c1] at e
        omega
    · intro m r x' q hx' hmx ho hq
      rcases Nat.lt_or_ge r S.runs.length with hlt | hge
      · obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨x2, hx2, mx⟩ := hK.rmono.2 r x (by rw [r1]; exact hx)
        rw [hx'] at hx2; cases hx2
        have ho0 := outb_mon mx q ho
        have hq1 := (hK.bal q hq).1
        by_cases eq : q = p
        · subst eq
          simp only [outb, Bool.and_eq_true, beq_iff_eq] at ho0
          have := I.st.good.pl r x _ hx ho0.1.1.1
          omega
        · rw [(l1 q eq).1] at hq1
          have := a.own m r x q hx (mx.mgr ▸ hmx) ho0 hq1
          simp only [List.mem_append] at this ⊢
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (mem_liftC_some h)
      · obtain ⟨hzp, m', hM, hzm⟩ := hK.nmg r x' (by rw [r1]; exact hge) hx'
        rw [hmx] at hzm; cases hzm
        have : q = p := by
          simp only [outb, Bool.and_eq_true, beq_iff_eq] at ho
          rw [hzp] at ho; exact (Option.some.inj ho.1.1.1).symm
        subst this
        rw [← hms] at hM
        simp only [List.mem_append]
        exact Or.inr (mem_liftC_none (tOfL_own S true kids m hM))
    · rw [List.map_append, liftC_fst, ← List.map_append]; exact a.nd
    · intro e he
      rw [hK.ml, m1]
      simp only [List.mem_append] at he
      rcases he with he | he
      · exact a.bd e (List.mem_append_left _ he)
      · rcases mem_liftC he with ⟨h, -⟩ | ⟨h, -⟩
        · exact a.bd (_, _) (List.mem_append_right _ h)
        · exact a.bd (e.1, none) (List.mem_append_right _ h)

/-- A unit selected again while it is being removed (sec-resumetransitions): its removal is
    cancelled, its managers have no enclosing unit being removed any more, and TransitionIn of the
    managers of TransitionsOf keeps the invariant. -/
theorem inv_resumeUnit (C : UCtx F) {S : UState F} {E : List (Nat × Option Nat)} (k : Val) (p : Nat)
    (g0 : Option Nat) (kids : List INode) (I : Inv S (E ++ liftC (some p) (ownL kids))) :
    Inv (resumeUnit C S (.mk k (.leaving p) g0 kids)).1 (E ++ ownL kids) ∧
    (resumeUnit C S (.mk k (.leaving p) g0 kids)).2 = .mk k .on none kids := by
  simp only [resumeUnit]
  have d0 := DStep.cancel I.st.good p
  have I0 := I.of_dstep d0
  generalize hS0 : S.setPend p (fun x => { x with live := false }) = S0 at d0 I0
  have hp0 : liveb S0 p = false := by
    rw [← hS0]
    simp only [liveb, UState.setPend, List.getElem?_modify, ite_true]
    cases S.pends[p]? <;> rfl
  have I0' : Inv S0 (E ++ ownL kids) := by
    refine ⟨I0.st, fun hf => ?_⟩
    have a := I0.acc hf
    refine ⟨a.lb, ?_, ?_, ?_⟩
    · intro m r x q hx hmx ho hq
      have := a.own m r x q hx hmx ho hq
      simp only [List.mem_append] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · rcases mem_liftC h with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact Or.inr h1
        · cases h1; rw [hp0] at hq; cases hq
    · have := a.nd; rw [List.map_append, liftC_fst, ← List.map_append] at this; exact this
    · intro e he
      simp only [List.mem_append] at he
      rcases he with he | he
      · exact a.bd e (List.mem_append_left _ he)
      · obtain ⟨c, hc⟩ : ∃ c, (e.1, c) ∈ liftC (some p) (ownL kids) := by
          simp only [liftC, List.mem_map]; exact ⟨_, ⟨e, he, rfl⟩⟩
        exact a.bd (e.1, c) (List.mem_append_right _ hc)
  exact ⟨inv_intros C _ S0 I0' (fun m hm => List.mem_append_right _ (tOfL_own S0 true kids m hm)), trivial⟩

/-! ## Destruction of finished units (sec-outros, transition.outro.each-group) -/

/-- A finished unit (`done` has been called) has no outstanding outro. -/
theorem z_of_done {S : UState F} {k : Val} {st : USt} {g : Option Nat} {kids : List INode}
    (h : unitDone S (.mk k st g kids) = true) : Z S (stOwner st) := by
  intro q e _
  cases st with
  | on => cases e
  | leaving p =>
    simp only [stOwner, Option.some.injEq] at e; subst e
    simp only [unitDone, IUnit.st] at h
    simp only [remL]
    cases hx : S.pends[p]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Bool.and_eq_true] at h
      simp [h.2]

theorem Z.or_some {S : UState F} {st : USt} {o : Option Nat} (h : Z S (stOwner st)) (hs : (stOwner st).isSome) :
    Z S ((stOwner st).or o) := by
  cases st with
  | on => cases hs
  | leaving p => exact h

mutual
/-- Destroying the finished units of content keeps the invariant: a finished unit has no
    outstanding outro, so its managers can leave (sec-outros). -/
theorem inv_sweepL : ∀ (ns : List INode) (S : UState F) (E : List (Nat × Option Nat)) (o : Option Nat),
    Inv S (E ++ liftC o (ownL ns)) →
    Inv (sweepL S ns).1 (E ++ liftC o (ownL (sweepL S ns).2)) ∧ DStep S (sweepL S ns).1
  | [], S, E, o, I => by
    simp only [sweepL]; exact ⟨I, DStep.refl I.st.good⟩
  | .el iid ms kids :: rest, S, E, o, I => by
    simp only [sweepL]
    simp only [ownL, liftC_append, liftC_ms] at I
    have h1 := inv_sweepL kids S (E ++ ms.map (fun m => (m, o)) ++ liftC o (ownL rest)) o
      (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
    rcases e1 : sweepL S kids with ⟨S1, a⟩
    rw [e1] at h1
    obtain ⟨I1, d1⟩ := h1
    have h2 := inv_sweepL rest S1 (E ++ ms.map (fun m => (m, o)) ++ liftC o (ownL a)) o
      (I1.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
    rcases e2 : sweepL S1 rest with ⟨S2, b⟩
    rw [e2] at h2
    obtain ⟨I2, d2⟩ := h2
    refine ⟨?_, d1.trans d2⟩
    simp only [ownL, liftC_append, liftC_ms]
    exact I2.perm (perm_of_count (fun a => by simp [List.count_append]; try omega))
  | .slot sc us :: rest, S, E, o, I => by
    simp only [sweepL]
    simp only [ownL, liftC_append] at I
    have h1 := inv_sweepU us us S (E ++ liftC o (ownL rest)) o
      (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
    rcases e1 : sweepU S us us with ⟨S1, a⟩
    rw [e1] at h1
    obtain ⟨I1, d1⟩ := h1
    have h2 := inv_sweepL rest S1 (E ++ liftC o (ownU a)) o
      (I1.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
    rcases e2 : sweepL S1 rest with ⟨S2, b⟩
    rw [e2] at h2
    obtain ⟨I2, d2⟩ := h2
    refine ⟨?_, d1.trans d2⟩
    simp only [ownL, liftC_append]
    exact I2.perm (perm_of_count (fun a => by simp [List.count_append]; try omega))
theorem inv_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F) (E : List (Nat × Option Nat))
    (o : Option Nat), Inv S (E ++ liftC o (ownU us)) →
    Inv (sweepU S all us).1 (E ++ liftC o (ownU (sweepU S all us).2)) ∧ DStep S (sweepU S all us).1
  | [], S, E, o, I => by
    simp only [sweepU]; exact ⟨I, DStep.refl I.st.good⟩
  | .mk k st g kids :: rest, S, E, o, I => by
    simp only [ownU, liftC_append, liftC_liftC] at I
    simp only [sweepU]
    split
    · rename_i hr
      have hd : unitDone S (.mk k st g kids) = true := by
        simp only [removable, Bool.and_eq_true] at hr; exact hr.1
      have hz := z_of_done hd
      have hs : (stOwner st).isSome := by
        cases st with
        | on => simp [unitDone, IUnit.st] at hd
        | leaving p => rfl
      obtain ⟨I1, d1⟩ := inv_destroyL (viewOf S (.mk k st g kids)) kids S (E ++ liftC o (ownU rest))
        ((stOwner st).or o) (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
        (fun _ => hz.or_some hs)
      have h2 := inv_sweepU all rest _ E o I1
      exact ⟨h2.1, d1.trans h2.2⟩
    · have h1 := inv_sweepL kids S (E ++ liftC o (ownU rest)) ((stOwner st).or o)
        (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
      rcases e1 : sweepL S kids with ⟨S1, a⟩
      rw [e1] at h1
      obtain ⟨I1, d1⟩ := h1
      have h2 := inv_sweepU all rest S1 (E ++ liftC ((stOwner st).or o) (ownL a)) o
        (I1.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
      rcases e2 : sweepU S1 all rest with ⟨S2, b⟩
      rw [e2] at h2
      obtain ⟨I2, d2⟩ := h2
      refine ⟨?_, d1.trans d2⟩
      simp only [ownU, liftC_append, liftC_liftC]
      exact I2.perm (perm_of_count (fun a => by simp [List.count_append]; try omega))
end

/-- (sec-pausetransitions, transition.outro.wait) The invariant of a state with its tree: the
    managers are exactly those of the tree, with their owners. -/
def TInv (S : UState F) : Prop := Inv S (ownL S.tree)

theorem tinv_sweep {S : UState F} (I : TInv S) : TInv (sweep S) ∧ DStep S (sweep S) := by
  unfold MotionU.sweep
  have h := inv_sweepL S.tree S [] none (by have I : Inv S (ownL S.tree) := I; simpa [liftC_none] using I)
  rcases e : sweepL S S.tree with ⟨S1, t⟩
  rw [e] at h
  obtain ⟨I1, d1⟩ := h
  simp only [liftC_none, List.nil_append] at I1
  have d2 := DStep.of_eq (S' := ({ S1 with tree := t } : UState F)) I1.st.good rfl rfl rfl rfl (fun _ _ h => h)
  exact ⟨I1.of_dstep d2, d1.trans d2⟩

/-! ## The clock (sec-startrun, sec-finishrun) -/

/-- After the boundary failed and `failCheck` ran, no removal is live (transition.fn.error). -/
def Dead (S : UState F) : Prop := S.failed = true → ∀ q, liveb S q = false

theorem Dead.of_step {S S' : UState F} {k : Nat → Int} (h : Step S S' k) (hd : Dead S) : Dead S' := by
  intro hf q
  cases e : liveb S' q
  · rfl
  · have := hd (by rw [← h.fl]; exact hf) q; rw [h.lv q e] at this; cases this

theorem Dead.of_dstep {S S' : UState F} (h : DStep S S') (hd : Dead S) : Dead S' := by
  intro hf q
  cases e : liveb S' q
  · rfl
  · have := hd (by rw [← h.w.fl]; exact hf) q; rw [h.lv q e] at this; cases this

/-- A run that is not aborted and not finished satisfies the hypothesis of the closure: if it is
    an outstanding outro of a live removal, that removal is pending and counts it. -/
theorem hl_of {S : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (hd : Dead S) {r : Nat} {x : URun F}
    (hx : S.runs[r]? = some x) (ha : x.aborted = false) (hn : x.phase.isFin = false) : HL S x := by
  intro p hp hac hv
  cases hf : S.failed
  · have a := I.acc hf
    have ho : outb p x = true := by simp [outb, hp, hac, ha, hn]
    have h1 := cnt_pos hx ho
    have h2 := a.lb p hv
    exact remL_pos S p hv (by omega)
  · rw [hd hf p] at hv; cases hv

/-- The counterpart of a run was created before it and reports to no removal any more. -/
theorem hcp_of {S : UState F} (I : Struct S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x) :
    ∀ c, x.cp = some c → c ≠ r ∧ Quiet S c := by
  intro c hc
  obtain ⟨hlt, w, hw, hpa⟩ := I.cpi r x c hx hc
  refine ⟨by omega, ?_⟩
  intro w' hw' q _
  rw [hw] at hw'; cases hw'
  rcases hpa with h | h <;> simp [outb, h]

theorem decr_tree (S : UState F) (p : Nat) : (decr S p).tree = S.tree := by
  unfold MotionU.decr
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem abortOpt_tree (S : UState F) (o : Option Nat) : (abortOpt S o).tree = S.tree := by
  cases o <;> rfl

theorem finishRun_tree (S : UState F) (r : Nat) : (finishRun C S r).tree = S.tree := by
  unfold MotionU.finishRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp [UState.setRun, UState.addLog, UState.setMgr, MotionU.abortRun, decr_tree, abortOpt_tree, apply_ite]

theorem startRun_tree (S : UState F) (r : Nat) : (startRun C S r).tree = S.tree := by
  unfold MotionU.startRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> simp [finishRun_tree, UState.setRun, UState.addLog, abortOpt_tree, apply_ite]

/-- StartRun and FinishRun of a due run keep the invariant (sec-startrun, sec-finishrun, and the
    closure of PauseTransitions, sec-pausetransitions step 4.a). -/
theorem tinv_start {S : UState F} (I : TInv S) (hd : Dead S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hn : x.phase.isFin = false) :
    TInv (startRun C S r) ∧ Dead (startRun C S r) := by
  have I : Inv S (ownL S.tree) := I
  have s := Step.startRun C I.st.good r x hx ha hn (hcp_of I.st hx) (hl_of I hd hx ha hn)
  have I' := Inv.of_step I s (NewCp.of_len (startRun_len C S r))
  refine ⟨?_, hd.of_step s⟩
  show Inv _ (ownL _)
  rw [startRun_tree]; exact I'

theorem tinv_finish {S : UState F} (I : TInv S) (hd : Dead S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hn : x.phase.isFin = false) :
    TInv (finishRun C S r) ∧ Dead (finishRun C S r) := by
  have I : Inv S (ownL S.tree) := I
  have s := Step.finishRun C I.st.good r x hx ha hn (hl_of I hd hx ha hn)
  have I' := Inv.of_step I s (NewCp.of_len (finishRun_len C S r))
  refine ⟨?_, hd.of_step s⟩
  show Inv _ (ownL _)
  rw [finishRun_tree]; exact I'

/-- The run that `nextDue` returns is neither aborted nor finished. -/
theorem nextDue_spec (S : UState F) (T : F) {r : Nat} {d : F} (h : nextDue S T = some (r, d)) :
    ∃ x, S.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false := by
  unfold MotionU.nextDue at h
  have key : ∀ (l : List Nat) (acc : Option (Nat × F)),
      (∀ r d, acc = some (r, d) → ∃ x, S.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false) →
      ∀ r d, l.foldl (fun acc r =>
        match S.run? r with
        | some x =>
          if x.aborted then acc else
          let due : Option F := match x.phase with
            | .wait a => some a
            | .play tm => some tm.endsAt
            | .fin => none
          match due with
          | some d =>
            if T < d then acc else
            match acc with
            | some (_, d') => if d < d' then some (r, d) else acc
            | none => some (r, d)
          | none => acc
        | none => acc) acc = some (r, d) →
      ∃ x, S.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false := by
    intro l
    induction l with
    | nil => intro acc h r d e; exact h r d e
    | cons i l ih =>
      intro acc h
      apply ih
      intro r d e
      simp only [UState.run?] at e
      cases hx : S.runs[i]? with
      | none => rw [hx] at e; exact h r d e
      | some x =>
        rw [hx] at e
        simp only at e
        cases hab : x.aborted
        · simp only [hab] at e
          cases hph : x.phase with
          | fin => simp only [hph] at e; exact h r d e
          | wait a =>
            simp only [hph] at e
            repeat' split at e
            all_goals first | exact h _ _ e | (cases e; exact ⟨x, hx, hab, by simp [hph, Phase.isFin]⟩)
          | play tm =>
            simp only [hph] at e
            repeat' split at e
            all_goals first | exact h _ _ e | (cases e; exact ⟨x, hx, hab, by simp [hph, Phase.isFin]⟩)
        · simp only [hab] at e; exact h r d e
  exact key _ none (fun _ _ e => by cases e) r d h

/-- Processing the due runs keeps the invariant (sec-startrun, sec-finishrun, sec-outros). -/
theorem tinv_settle (T : F) : ∀ (fuel : Nat) (S : UState F), TInv S → Dead S →
    TInv (settle C S T fuel) ∧ Dead (settle C S T fuel)
  | 0, S, I, hd => by simp only [settle]; exact ⟨I, hd⟩
  | fuel + 1, S, I, hd => by
    simp only [settle]
    split
    · exact ⟨I, hd⟩
    · rename_i r d hn
      obtain ⟨x, hx, ha, hfin⟩ := nextDue_spec S T hn
      have I0 : Inv S (ownL S.tree) := I
      generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
      have s1 : Step S S1 (fun _ => 0) := by rw [← hS1]; exact Step.of_eq I0.st.good rfl rfl rfl rfl (fun _ _ h => h)
      have I1 : TInv S1 := by
        have := Inv.of_step I0 s1 (NewCp.of_len (by rw [← hS1]))
        show Inv S1 (ownL S1.tree)
        rw [← hS1]; rw [← hS1] at this; exact this
      have hd1 := hd.of_step s1
      have hx1 : S1.runs[r]? = some x := by rw [← hS1]; exact hx
      have h2 : TInv (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => startRun C S1 r
            | _ => finishRun C S1 r
          | none => S1) ∧ Dead (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => startRun C S1 r
            | _ => finishRun C S1 r
          | none => S1) := by
        simp only [UState.run?, hx1]
        split
        · exact tinv_start I1 hd1 hx1 ha hfin
        · exact tinv_finish I1 hd1 hx1 ha hfin
      obtain ⟨I2, hd2⟩ := h2
      obtain ⟨I3, d3⟩ := tinv_sweep I2
      exact tinv_settle T fuel _ I3 (hd2.of_dstep d3)

/-! ## Instantiation (sec-instantiatefragment, sec-createtransitionmanager) -/

/-- (sec-instantiatefragment, sec-createtransitionmanager) Instantiation adds managers without runs and changes neither runs, removals, the failure nor
    the tree of the state. -/
structure Ext (S S' : UState F) : Prop where
  r : S'.runs = S.runs
  p : S'.pends = S.pends
  f : S'.failed = S.failed
  a : S'.anims = S.anims
  t : S'.tree = S.tree
  m : ∃ nw : List UMgr, S'.mgrs = S.mgrs ++ nw ∧ ∀ y ∈ nw, y.introRun = none ∧ y.outroRun = none

theorem Ext.refl (S : UState F) : Ext S S := ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩⟩

theorem Ext.trans {S1 S2 S3 : UState F} (h1 : Ext S1 S2) (h2 : Ext S2 S3) : Ext S1 S3 := by
  obtain ⟨n1, e1, h1n⟩ := h1.m
  obtain ⟨n2, e2, h2n⟩ := h2.m
  refine ⟨by rw [h2.r, h1.r], by rw [h2.p, h1.p], by rw [h2.f, h1.f], by rw [h2.a, h1.a], by rw [h2.t, h1.t],
    ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], fun y hy => ?_⟩⟩
  rcases List.mem_append.mp hy with h | h
  · exact h1n y h
  · exact h2n y h

theorem Ext.len {S S' : UState F} (h : Ext S S') : S.mgrs.length ≤ S'.mgrs.length := by
  obtain ⟨n, e, _⟩ := h.m; rw [e]; simp

theorem Ext.of_mgrs {S S' : UState F} (hr : S'.runs = S.runs) (hp : S'.pends = S.pends) (hf : S'.failed = S.failed)
    (ha : S'.anims = S.anims) (ht : S'.tree = S.tree) (hm : S'.mgrs = S.mgrs) : Ext S S' :=
  ⟨hr, hp, hf, ha, ht, ⟨[], by simp [hm], by simp⟩⟩

/-- New managers, without an enclosing unit being removed, each at one place
    (sec-createtransitionmanager, sec-transition-scopes). -/
def NO (S S' : UState F) (l : List (Nat × Option Nat)) : Prop :=
  (∀ e ∈ l, e.2 = none ∧ S.mgrs.length ≤ e.1 ∧ e.1 < S'.mgrs.length) ∧ (l.map Prod.fst).Nodup

theorem NO.nil (S S' : UState F) : NO S S' [] := ⟨by simp, by simp⟩

theorem NO.append {S1 S2 S3 : UState F} {l1 l2 : List (Nat × Option Nat)} (h1 : NO S1 S2 l1) (h2 : NO S2 S3 l2)
    (e0 : S1.mgrs.length ≤ S2.mgrs.length) (e : S2.mgrs.length ≤ S3.mgrs.length) : NO S1 S3 (l1 ++ l2) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · obtain ⟨a, b, c⟩ := h1.1 x h; exact ⟨a, b, by omega⟩
    · obtain ⟨a, b, c⟩ := h2.1 x h; exact ⟨a, by omega, c⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h1.2, h2.2, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have := (h1.1 x hx).2.2
    have := (h2.1 y hy).2.1
    omega

theorem NO.perm {S S' : UState F} {l l' : List (Nat × Option Nat)} (h : NO S S' l) (p : l.Perm l') : NO S S' l' :=
  ⟨fun e he => h.1 e (p.mem_iff.mpr he), (p.map Prod.fst).nodup_iff.mp h.2⟩

theorem mgr_ext {S S' : UState F} (h : Ext S S') (m : Nat) (y : UMgr) (hy : S'.mgrs[m]? = some y) :
    S.mgrs[m]? = some y ∨ (y.introRun = none ∧ y.outroRun = none) := by
  obtain ⟨n, e, hn⟩ := h.m
  rw [e] at hy
  rcases Nat.lt_or_ge m S.mgrs.length with hl | hl
  · rw [List.getElem?_append_left hl] at hy; exact Or.inl hy
  · rw [List.getElem?_append_right hl] at hy
    exact Or.inr (hn y (List.mem_of_getElem? hy))

/-- Instantiation keeps the invariant, with the new managers owned by no unit being removed. -/
theorem Inv.ext {S S' : UState F} {E l : List (Nat × Option Nat)} (I : Inv S E) (h : Ext S S') (hn : NO S S' l) :
    Inv S' (E ++ l) := by
  have gd : Good S' := by
    have g := I.st.good
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m x r y hx hr hy
      rcases mgr_ext h m x hx with hx | hx
      · exact g.iq m x r y hx hr (by rw [← h.r]; exact hy)
      · rw [hx.1] at hr; cases hr
    · intro m x r hx hr
      rcases mgr_ext h m x hx with hx | hx
      · rw [h.r]; exact g.iv m x r hx hr
      · rw [hx.1] at hr; cases hr
    · intro r x q hx hq; rw [h.p]; exact g.pl r x q (by rw [← h.r]; exact hx) hq
    · intro r x hx; exact g.rp r x (by rw [← h.r]; exact hx)
  refine ⟨⟨gd, ?_, ?_, ?_, ?_⟩, fun hf => ?_⟩
  · intro r x c hx hc; rw [h.r] at hx ⊢; exact I.st.cpi r x c hx hc
  · intro e r he; rw [h.a] at he; rw [h.r]; exact I.st.an e r he
  · intro m y r hy hr
    rcases mgr_ext h m y hy with hy | hy
    · rw [h.r]; exact I.st.oi m y r hy hr
    · rw [hy.2] at hr; cases hr
  · intro m y r z hy hr hz
    rcases mgr_ext h m y hy with hy | hy
    · rw [h.r] at hz; exact I.st.om m y r z hy hr hz
    · rw [hy.2] at hr; cases hr
  · have a := I.acc (by rw [← h.f]; exact hf)
    have hl : ∀ q, liveb S' q = liveb S q := fun q => by simp [liveb, h.p]
    have hrl : ∀ q, remL S' q = remL S q := fun q => by simp [remL, h.p]
    have hc : ∀ q, cnt S' q = cnt S q := fun q => by simp [MotionU.cnt, h.r]
    refine ⟨fun q hq => by rw [hrl, hc]; exact a.lb q (by rw [← hl]; exact hq), ?_, ?_, ?_⟩
    · intro m r x q hx hmx ho hq
      exact List.mem_append_left _ (a.own m r x q (by rw [← h.r]; exact hx) hmx ho (by rw [← hl]; exact hq))
    · rw [List.map_append, List.nodup_append]
      refine ⟨a.nd, hn.2, ?_⟩
      intro u hu v hv
      simp only [List.mem_map] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      have := a.bd x hx
      have := (hn.1 y hy).2.1
      omega
    · intro e he
      rcases List.mem_append.mp he with he | he
      · have := a.bd e he; have := h.len; omega
      · exact (hn.1 e he).2.2

theorem ownU_append (a b : List IUnit) : ownU (a ++ b) = ownU a ++ ownU b := by
  induction a with
  | nil => simp [ownU]
  | cons u a ih =>
    obtain ⟨k, st, g, kids⟩ := u
    simp [ownU, ih]

/-- The facts of an instantiation `res` from `S` (sec-instantiatefragment, sec-maybescheduleintro). -/
def IF (S : UState F) (res : UState F × List INode × List Nat) : Prop :=
  Ext S res.1 ∧ NO S res.1 (ownL res.2.1) ∧ ∀ m ∈ res.2.2, (m, none) ∈ ownL res.2.1

theorem newEl_ext (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) : Ext S (newEl S id path td).1 :=
  Ext.of_mgrs rfl rfl rfl rfl rfl rfl

theorem newMgrs_facts (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    Ext S (newMgrs S iid dirs inn).1 ∧ NO S (newMgrs S iid dirs inn).1
      ((newMgrs S iid dirs inn).2.1.map (fun m => (m, none))) ∧
    ∀ m ∈ (newMgrs S iid dirs inn).2.2, m ∈ (newMgrs S iid dirs inn).2.1 := by
  simp only [newMgrs]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, fun y hy => by
    simp only [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; exact ⟨rfl, rfl⟩⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨m, ⟨i, hi, rfl⟩, rfl⟩ := he
    simp; omega
  · simp only [List.map_map]
    exact List.Pairwise.map _ (fun a c h e => h (by simp at e; omega)) List.nodup_range
  · intro m hm
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hm ⊢
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hm
    exact ⟨i, hi, rfl⟩

/-- The facts of an instantiation of units (sec-createeachblock step 3.d.vi, sec-updatebranchslot step 3). -/
def UF (S : UState F) (res : UState F × List IUnit × List Nat) : Prop :=
  Ext S res.1 ∧ NO S res.1 (ownU res.2.1) ∧ ∀ m ∈ res.2.2, (m, none) ∈ ownU res.2.1

theorem UF.nil (S : UState F) : UF S (S, [], []) := ⟨Ext.refl S, by simp [ownU]; exact NO.nil S S, by simp⟩

theorem UF.one {S : UState F} {k : Val} {A : UState F × List INode × List Nat} (h : IF S A) :
    UF S (A.1, [IUnit.mk k .on none A.2.1], A.2.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · simp only [ownU, stOwner, liftC_none, List.append_nil]; exact h2
  · simp only [ownU, stOwner, liftC_none, List.append_nil]; exact h3

theorem UF.snoc {S : UState F} {k : Val} {P : UState F × List IUnit × List Nat} {A : UState F × List INode × List Nat}
    (h : UF S P) (ha : IF P.1 A) :
    UF S (A.1, P.2.1 ++ [IUnit.mk k .on none A.2.1], P.2.2 ++ A.2.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := ha
  refine ⟨h1.trans a1, ?_, ?_⟩
  · simp only [ownU_append, ownU, stOwner, liftC_none, List.append_nil]
    exact NO.append h2 a2 h1.len a1.len
  · intro m hm
    simp only [ownU_append, ownU, stOwner, liftC_none, List.append_nil, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl (h3 m hm)
    · exact Or.inr (a3 m hm)

theorem IF.slot {S : UState F} {sc : Bool} {P : UState F × List IUnit × List Nat} {Q : UState F × List INode × List Nat}
    (h : UF S P) (hq : IF P.1 Q) : IF S (Q.1, INode.slot sc P.2.1 :: Q.2.1, P.2.2 ++ Q.2.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := hq
  refine ⟨h1.trans a1, ?_, ?_⟩
  · simp only [ownL]; exact NO.append h2 a2 h1.len a1.len
  · intro m hm
    simp only [ownL, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl (h3 m hm)
    · exact Or.inr (a3 m hm)

theorem IF.el {S S1 : UState F} {iid : Nat} {ms mine : List Nat} {A : UState F × List INode × List Nat}
    {B : UState F × List INode × List Nat} (h0 : Ext S S1) (hn : NO S S1 (ms.map (fun m => (m, none))))
    (hmine : ∀ m ∈ mine, m ∈ ms) (ha : IF S1 A) (hb : IF A.1 B) :
    IF S (B.1, INode.el iid ms A.2.1 :: B.2.1, mine ++ A.2.2 ++ B.2.2) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨(h0.trans a1).trans b1, ?_, ?_⟩
  · simp only [ownL]
    exact NO.append (NO.append hn a2 h0.len a1.len) b2 (h0.trans a1).len b1.len
  · intro m hm
    simp only [ownL, List.mem_append] at hm ⊢
    rcases hm with (hm | hm) | hm
    · exact Or.inl (Or.inl (by simp [hmine m hm]))
    · exact Or.inl (Or.inr (a3 m hm))
    · exact Or.inr (b3 m hm)

theorem IF.pre {S S' : UState F} {R : UState F × List INode × List Nat} (h : Ext S S') (hm : S'.mgrs = S.mgrs)
    (hr : IF S' R) : IF S R := by
  obtain ⟨a1, a2, a3⟩ := hr
  refine ⟨h.trans a1, ⟨fun e he => ?_, a2.2⟩, a3⟩
  obtain ⟨x, y, z⟩ := a2.1 e he
  exact ⟨x, by rw [← hm]; exact y, z⟩

theorem newMgrs_ext' (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) (dirs : List UDir)
    (inn : Option Bool) :
    Ext S (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).1 ∧
    NO S (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).1
      ((newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).2.1.map (fun m => (m, none))) ∧
    ∀ m ∈ (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).2.2,
      m ∈ (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).2.1 := by
  obtain ⟨a, b, c⟩ := newMgrs_facts (newEl S id path td).1 (newEl S id path td).2 dirs inn
  exact ⟨(newEl_ext S id path td).trans a, ⟨b.1, b.2⟩, c⟩

theorem inst_facts : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    IF S (instL C S inn path ns)
  | [], inn, path, S => by
    simp only [instL]; exact ⟨Ext.refl S, by simp [ownL]; exact NO.nil S S, by simp⟩
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [instL]
    obtain ⟨a, b, c⟩ := newMgrs_ext' S id path td dirs inn
    exact IF.el a b c (inst_facts kids inn path _) (inst_facts rest inn path _)
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [instL]
    refine IF.slot ?_ (inst_facts rest inn path _)
    split
    · exact UF.one (inst_facts kids (some false) path S)
    · exact UF.nil S
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [instL]
    exact IF.slot (UF.one (inst_facts kids (some false) _ S)) (inst_facts rest inn path _)
  | .each id v body :: rest, inn, path, S => by
    simp only [instL]
    refine IF.slot ?_ (inst_facts rest inn path _)
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat), UF S P →
        UF S (ks.foldl (fun acc k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P) := by
      intro ks
      induction ks with
      | nil => intro P h; exact h
      | cons k ks ih =>
        intro P h
        exact ih _ (UF.snoc h (inst_facts body (some false) (path ++ [k]) P.1))
    exact key _ _ (UF.nil S)
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [instL]
    refine IF.slot ?_ (inst_facts rest inn path _)
    split
    · obtain ⟨a, b, c⟩ := newMgrs_ext' S id (path ++ [List.headD (S.var v) 0]) td dirs inn
      have h := IF.el (iid := (newEl S id (path ++ [List.headD (S.var v) 0]) td).2) a b c
        (inst_facts kids inn _ _) (A := instL C _ inn (path ++ [List.headD (S.var v) 0]) kids)
        (B := ((instL C (newMgrs (newEl S id (path ++ [List.headD (S.var v) 0]) td).1
          (newEl S id (path ++ [List.headD (S.var v) 0]) td).2 dirs inn).1 inn
          (path ++ [List.headD (S.var v) 0]) kids).1, [], [])) ⟨Ext.refl _, by simp [ownL]; exact NO.nil _ _, by simp⟩
      simp only [List.append_nil] at h
      exact UF.one h
    · exact UF.nil S
  | .later kids :: rest, inn, path, S => by
    simp only [instL]
    exact IF.slot (UF.nil S) (inst_facts rest inn path _)
  | .nested :: rest, inn, path, S => by
    simp only [instL]
    exact IF.slot (P := ({ S with ie := if C.restoreAfterNested = true then S.ie else true }, [], []))
      ⟨Ext.of_mgrs rfl rfl rfl rfl rfl rfl, by simp [ownU]; exact NO.nil _ _, by simp⟩
      (inst_facts rest inn path _)

/-- Instantiating content and performing TransitionIn for the managers whose intros
    MaybeScheduleIntro schedules (sec-instantiatefragment, sec-maybescheduleintro) keeps the
    invariant; the new managers have no enclosing unit being removed. -/
theorem inv_create {S : UState F} {E : List (Nat × Option Nat)} (I : Inv S E) (inn : Option Bool) (path : List Nat)
    (ns : List UNode) :
    Inv (intros C (instL C S inn path ns).1 (instL C S inn path ns).2.2) (E ++ ownL (instL C S inn path ns).2.1) := by
  obtain ⟨h1, h2, h3⟩ := inst_facts ns inn path S (C := C)
  exact inv_intros C _ _ (I.ext h1 h2) (fun m hm => List.mem_append_right _ (h3 m hm))

theorem Inv.of_eq {S S' : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (hr : S'.runs = S.runs)
    (hp : S'.pends = S.pends) (hm : S'.mgrs = S.mgrs) (hf : S'.failed = S.failed) (ha : S'.anims = S.anims) :
    Inv S' T :=
  I.of_step (Step.of_eq I.st.good hr hp hm hf (fun _ _ h => by rw [ha] at h; exact h)) (NewCp.of_len (by rw [hr]))

theorem Dead.of_eq {S S' : UState F} (h : Dead S) (hp : S'.pends = S.pends) (hf : S'.failed = S.failed) : Dead S' := by
  intro e q; have := h (by rw [← hf]; exact e) q; simpa [liveb, hp] using this

/-- A failed boundary (transition.fn.error) destroys its content without outros and cancels every
    removal. -/
theorem tinv_failCheck {S : UState F} (I : TInv S) : TInv (failCheck S) ∧ Dead (failCheck S) := by
  unfold MotionU.failCheck
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨I, fun e => by rw [hf] at e; cases e⟩
  · simp only [↓reduceIte]
    obtain ⟨I1, d1⟩ := inv_destroyL S.view S.tree S [] none (by have I : Inv S (ownL S.tree) := I; simpa [liftC_none] using I)
      (fun e => by rw [hf] at e; cases e)
    have hf1 : (destroyL S S.view S.tree).failed = true := by rw [d1.w.fl, hf]
    refine ⟨⟨⟨I1.st.good.of_eq rfl rfl (by simp), I1.st.cpi, I1.st.an, I1.st.oi, I1.st.om⟩, fun e => ?_⟩, ?_⟩
    · simp only at e; rw [hf1] at e; cases e
    · intro _ q
      simp only [liveb, List.getElem?_map]
      cases (destroyL S S.view S.tree).pends[q]? <;> rfl

theorem tinv_finishStep {S : UState F} (I : TInv S) : TInv (finish C S) ∧ Dead (finish C S) := by
  unfold MotionU.finish
  obtain ⟨I1, h1⟩ := tinv_failCheck I
  obtain ⟨I2, d2⟩ := tinv_sweep I1
  exact tinv_settle _ _ _ I2 (h1.of_dstep d2)

theorem frame_tail (C : UCtx F) (T : F) : ∀ (l : List Nat) (S : UState F),
    let S' := l.foldl (fun S r =>
      match S.run? r with
      | some x =>
        match x.phase with
        | .play tm =>
          if !x.aborted && (C.cfg x.cfg).tick && tm.start < T then
            S.addLog x.el (.tick (tm.progress T))
          else S
        | _ => S
      | none => S) S
    S'.runs = S.runs ∧ S'.pends = S.pends ∧ S'.mgrs = S.mgrs ∧ S'.failed = S.failed ∧ S'.anims = S.anims ∧
      S'.tree = S.tree
  | [], S => by simp
  | r :: l, S => by
    simp only [List.foldl_cons]
    obtain ⟨a, b, c, d, e, f⟩ := frame_tail C T l (match S.run? r with
      | some x =>
        match x.phase with
        | .play tm =>
          if !x.aborted && (C.cfg x.cfg).tick && tm.start < T then
            S.addLog x.el (.tick (tm.progress T))
          else S
        | _ => S
      | none => S)
    have g : ∀ (S' : UState F), S' = S ∨ S' = S.addLog 0 (.tick 0) ∨ True → True := fun _ _ => trivial
    clear g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first
      | (rw [a]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [b]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [c]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [d]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [e]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [f]; split <;> (try split) <;> (try split) <;> rfl)

/-- An animation frame keeps the invariant (sec-startrun, sec-finishrun, transition.run.tick). -/
theorem tinv_frame {S : UState F} (I : TInv S) (hd : Dead S) (T : F) : TInv (frame C S T) ∧ Dead (frame C S T) := by
  unfold MotionU.frame
  obtain ⟨I1, h1⟩ := tinv_settle T (fuelOf S) S I hd (C := C)
  generalize settle C S T (fuelOf S) = S1 at I1 h1
  have key : ∀ S2 : UState F, (S2.runs = S1.runs ∧ S2.pends = S1.pends ∧ S2.mgrs = S1.mgrs ∧
      S2.failed = S1.failed ∧ S2.anims = S1.anims ∧ S2.tree = S1.tree) → TInv S2 ∧ Dead S2 := by
    intro S2 ⟨a, b, c, d, e, f⟩
    have I1 : Inv S1 (ownL S1.tree) := I1
    exact ⟨by show Inv _ (ownL _); rw [f]; exact I1.of_eq a b c d e, h1.of_eq b d⟩
  exact key _ (frame_tail C T _ _)


theorem getConfig_tree (C : UCtx F) (S : UState F) (m : Nat) : (getConfig C S m).1.tree = S.tree := by
  unfold MotionU.getConfig
  split
  · rfl
  · split
    · rfl
    · simp only; split <;> rfl

theorem runTransition_tree (C : UCtx F) (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (deferred intro : Bool)
    (cp pend : Option Nat) : (runTransition C S el m c deferred intro cp pend).1.tree = S.tree := by
  unfold MotionU.runTransition
  simp only
  split
  · rw [startRun_tree]; split <;> (try split) <;> rfl
  · split
    · simp only [UState.setRun]; split <;> (try split) <;> (try split) <;> rfl
    · split <;> (try split) <;> rfl

theorem transitionIn_tree (C : UCtx F) (S : UState F) (m : Nat) : (transitionIn C S m).tree = S.tree := by
  unfold MotionU.transitionIn
  split
  · rfl
  · split
    · rfl
    · rename_i x _
      simp only
      split
      · split
        · split
          · split <;> rfl
          · rfl
        · rfl
      · generalize hS : (if (!x.dir.isOut) = true then
            abortOpt ({ S with inert := List.filter (fun x_1 => x_1 != x.el) S.inert } : UState F) x.introRun
          else ({ S with inert := List.filter (fun x_1 => x_1 != x.el) S.inert } : UState F)) = S1
        have e1 : S1.tree = S.tree := by rw [← hS]; split <;> (try rw [abortOpt_tree]) <;> rfl
        have e2 := getConfig_tree C S1 m
        revert e2
        generalize getConfig C S1 m = G
        obtain ⟨S2, o⟩ := G
        intro e2
        simp only at e2 ⊢
        cases o with
        | none => simp only; rw [← e1, ← e2]
        | some cd =>
          obtain ⟨c, dd⟩ := cd
          simp only [UState.setMgr]
          rw [runTransition_tree, e2, e1]

theorem intros_tree (C : UCtx F) : ∀ (ms : List Nat) (S : UState F), (intros C S ms).tree = S.tree
  | [], S => rfl
  | m :: ms, S => by
    simp only [intros, List.foldl_cons]
    have := intros_tree C ms (transitionIn C S m)
    simp only [intros] at this
    rw [this, transitionIn_tree]

theorem ownL_cons (i : INode) (rest : List INode) : ownL (i :: rest) = ownL [i] ++ ownL rest := by
  cases i <;> simp [ownL]

/-- A node that a step keeps as it is. -/
theorem keep_case {S : UState F} {E : List (Nat × Option Nat)} {i : INode} {rest : List INode}
    {R : UState F × List INode} (I : Inv S (E ++ ownL (i :: rest)))
    (ih : ∀ E', Inv S (E' ++ ownL rest) → Inv R.1 (E' ++ ownL R.2)) : Inv R.1 (E ++ ownL (i :: R.2)) := by
  rw [ownL_cons] at I ⊢
  have := ih (E ++ ownL [i]) (by simpa [List.append_assoc] using I)
  simpa [List.append_assoc] using this

/-- An element instance whose content and following nodes are processed. -/
theorem el_case {S : UState F} {E : List (Nat × Option Nat)} {iid : Nat} {ms : List Nat} {kids rest : List INode}
    (f g : UState F → List INode → UState F × List INode) (I : Inv S (E ++ ownL (.el iid ms kids :: rest)))
    (h1 : ∀ E', Inv S (E' ++ ownL kids) → Inv (f S kids).1 (E' ++ ownL (f S kids).2))
    (h2 : ∀ E', Inv (f S kids).1 (E' ++ ownL rest) →
      Inv (g (f S kids).1 rest).1 (E' ++ ownL (g (f S kids).1 rest).2)) :
    Inv (g (f S kids).1 rest).1 (E ++ ownL (.el iid ms (f S kids).2 :: (g (f S kids).1 rest).2)) := by
  simp only [ownL] at I ⊢
  have a := h1 (E ++ ms.map (fun m => (m, none)) ++ ownL rest)
    (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  have b := h2 (E ++ ms.map (fun m => (m, none)) ++ ownL (f S kids).2)
    (a.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  exact b.perm (perm_of_count (fun a => by simp [List.count_append]; try omega))

/-- Shows the content of `later` nodes (transition.intro.async): the new content is instantiated
    and its intros performed like any instantiation. -/
theorem inv_resolveL : ∀ (ns : List UNode) (is : List INode) (S : UState F) (E : List (Nat × Option Nat)),
    Inv S (E ++ ownL is) → Inv (resolveL C S ns is).1 (E ++ ownL (resolveL C S ns is).2)
  | [], is, S, E, I => by rw [resolveL.eq_1]; exact I
  | _ :: _, [], S, E, I => by rw [resolveL.eq_5]; exact I
  | .el id dirs an td kidsT :: restT, .el iid ms kids :: rest, S, E, I => by
    rw [resolveL.eq_2]
    exact el_case (fun S is => resolveL C S kidsT is) (fun S is => resolveL C S restT is) I
      (fun E' h => inv_resolveL kidsT kids S E' h)
      (fun E' h => inv_resolveL restT rest _ E' h)
  | .later kidsT :: restT, .slot sc [] :: rest, S, E, I => by
    rw [resolveL.eq_3]
    simp only
    have I0 : Inv ({ S with ie := S.mountIntro } : UState F) (E ++ ownL rest) :=
      (I.perm (by simp [ownL, ownU])).of_eq rfl rfl rfl rfl rfl
    obtain ⟨h1, h2, h3⟩ := inst_facts kidsT none [] ({ S with ie := S.mountIntro } : UState F) (C := C)
    have I1 := (I0.ext h1 h2).of_eq (S' := ({ (instL C { S with ie := S.mountIntro } none [] kidsT).1 with ie := S.ie } : UState F))
      rfl rfl rfl rfl rfl
    have I2 := inv_intros C _ _ I1 (fun m hm => List.mem_append_right _ (h3 m hm))
    have I3 := inv_resolveL restT rest _ (E ++ ownL (instL C { S with ie := S.mountIntro } none [] kidsT).2.1)
      (I2.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
    simp only [intros] at I3 ⊢
    refine I3.perm (perm_of_count (fun a => ?_))
    simp [ownL, ownU, stOwner, liftC_none, List.count_append]
  | .later kidsT :: restT, .slot sc (u :: us) :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .later kidsT :: restT, .el iid ms kids :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .el id dirs an td kidsT :: restT, .slot sc us :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .ifb id v kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .each id v kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .keyb id v kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .dyn id v dirs td kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)
  | .nested :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact keep_case I (fun E' h => inv_resolveL restT rest S E' h)

theorem Inv.empty {S : UState F} (hr : S.runs = []) (hm : S.mgrs = []) (hp : S.pends = []) (ha : S.anims = []) :
    Inv S [] := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_, by simp, by simp⟩⟩
  all_goals intros
  all_goals simp_all [liveb]

/-- `mount` (and `hydrate`) reach a state of the invariant (transition.intro.mount-option,
    sec-maybescheduleintro). -/
theorem tinv_mount (C : UCtx F) (env0 : List (Nat × Val)) (intro : Bool) :
    TInv (mount C env0 intro) ∧ Dead (mount C env0 intro) := by
  unfold MotionU.mount
  apply tinv_finishStep
  show Inv _ (ownL _)
  rw [intros_tree]
  obtain ⟨h1, h2, h3⟩ := inst_facts C.prog none [] (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [],
    false, 0, [], [], [], []⟩ : UState F) (C := C)
  have I0 : Inv (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩ : UState F) [] :=
    Inv.empty rfl rfl rfl rfl
  have I1 := (I0.ext h1 h2).of_eq (S' := ({ (instL C (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [],
    false, 0, [], [], [], []⟩ : UState F) none [] C.prog).1 with tree := (instL C (⟨0, env0, [], intro, intro, [], [], [], [],
    [], [], [], [], [], [], false, 0, [], [], [], []⟩ : UState F) none [] C.prog).2.1, ie := true } : UState F))
    rfl rfl rfl rfl rfl
  have I2 := inv_intros C _ _ I1 (fun m hm => List.mem_append_right _ (h3 m hm))
  simp only [List.nil_append] at I2
  exact I2

/-- The step at which `later` content is shown keeps the invariant (transition.intro.async). -/
theorem tinv_resolve {S : UState F} (I : TInv S) (hd : Dead S) : TInv (resolve C S) ∧ Dead (resolve C S) := by
  unfold MotionU.resolve
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply tinv_finishStep
    have := inv_resolveL (C := C) C.prog S.tree S [] (by have I : Inv S (ownL S.tree) := I; simpa using I)
    simp only [List.nil_append] at this
    exact this.of_eq rfl rfl rfl rfl rfl
  · simp only [↓reduceIte]; exact ⟨I, hd⟩

/-! ## Updates of blocks (sec-updatebranchslot, sec-createeachblock) -/

theorem perm_swap3 {α : Type} (A B C : List α) : (A ++ B ++ C).Perm (A ++ C ++ B) := by
  simpa [List.append_assoc] using List.Perm.append_left A (List.perm_append_comm (l₁ := B) (l₂ := C))

theorem perm_mid {α : Type} (A B X C : List α) : (A ++ B ++ X ++ C).Perm (A ++ X ++ (B ++ C)) := by
  have h1 := perm_swap3 A B X
  have h2 := h1.append_right C
  simpa [List.append_assoc] using h2

/-- (sec-updatebranchslot, sec-createeachblock) The units of a block processed one after the
    other: each step keeps the invariant and the property `R` of the units it outputs, for a unit
    with the property `Q`. -/
theorem fold_units {α : Type} (st : α → UState F) (ou : α → List IUnit) (step : α → IUnit → α)
    (Q R : IUnit → Prop)
    (hs : ∀ acc u E, Q u → (∀ v ∈ ou acc, R v) → Inv (st acc) (E ++ ownU (ou acc) ++ ownU [u]) →
      Inv (st (step acc u)) (E ++ ownU (ou (step acc u))) ∧ ∀ v ∈ ou (step acc u), R v) :
    ∀ (us : List IUnit) (acc : α) (E : List (Nat × Option Nat)), (∀ u ∈ us, Q u) → (∀ v ∈ ou acc, R v) →
      Inv (st acc) (E ++ ownU (ou acc) ++ ownU us) →
      Inv (st (us.foldl step acc)) (E ++ ownU (ou (us.foldl step acc))) ∧ ∀ v ∈ ou (us.foldl step acc), R v
  | [], acc, E, _, hr, I => ⟨by simpa [ownU] using I, hr⟩
  | u :: us, acc, E, hq, hr, I => by
    simp only [List.foldl_cons]
    obtain ⟨h1, r1⟩ := hs acc u (E ++ ownU us) (hq u (by simp)) hr (I.perm (by
      rw [show u :: us = [u] ++ us from rfl, ownU_append]
      exact perm_of_count (fun a => by simp [List.count_append]; try omega)))
    exact fold_units st ou step Q R hs us _ E (fun v hv => hq v (by simp [hv])) r1
      (h1.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))

theorem ownU_one (k : Val) (st : USt) (g : Option Nat) (kids : List INode) :
    ownU [IUnit.mk k st g kids] = liftC (stOwner st) (ownL kids) := by simp [ownU]

theorem mem_snoc_of {α : Type} {R : α → Prop} {out : List α} {u : α} (h : ∀ v ∈ out, R v) (hu : R u) :
    ∀ v ∈ out ++ [u], R v := by
  intro v hv
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | hv
  · exact h v hv
  · subst hv; exact hu

/-- UpdateBranchSlot (sec-updatebranchslot) keeps the invariant, and the units it outputs keep the
    property `P` of their content that the creation and the update of content keep. -/
theorem inv_slotUpd (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (P : List INode → Prop)
    (hc : ∀ S E k, Inv S E → Inv (create S k).1 (E ++ ownL (create S k).2) ∧ P (create S k).2)
    (hu : ∀ S E ks, P ks → Inv S (E ++ ownL ks) → Inv (upd S ks).1 (E ++ ownL (upd S ks).2) ∧ P (upd S ks).2)
    (us : List IUnit) (hP : ∀ u ∈ us, P u.kids) (S : UState F) (E : List (Nat × Option Nat))
    (I : Inv S (E ++ ownU us)) :
    Inv (slotUpd C S want create upd us).1 (E ++ ownU (slotUpd C S want create upd us).2) ∧
    ∀ u ∈ (slotUpd C S want create upd us).2, P u.kids := by
  unfold MotionU.slotUpd
  simp only
  have h23 : Inv (match want with
        | none => (S, us)
        | some k =>
          if (us.any fun u => u.key == k) = true then
            List.foldl
              (fun (acc : UState F × List IUnit) (u : IUnit) =>
                if (u.key == k) = true then
                  match u.st with
                  | USt.leaving _ => ((resumeUnit C acc.fst u).fst, acc.snd ++ [(resumeUnit C acc.fst u).snd])
                  | USt.on => (acc.fst, acc.snd ++ [u])
                else (acc.fst, acc.snd ++ [u]))
              (S, []) us
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])).1
      (E ++ ownU (match want with
        | none => (S, us)
        | some k =>
          if (us.any fun u => u.key == k) = true then
            List.foldl
              (fun (acc : UState F × List IUnit) (u : IUnit) =>
                if (u.key == k) = true then
                  match u.st with
                  | USt.leaving _ => ((resumeUnit C acc.fst u).fst, acc.snd ++ [(resumeUnit C acc.fst u).snd])
                  | USt.on => (acc.fst, acc.snd ++ [u])
                else (acc.fst, acc.snd ++ [u]))
              (S, []) us
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])).2) ∧ ∀ u ∈ ((match want with
        | none => (S, us)
        | some k =>
          if (us.any fun u => u.key == k) = true then
            List.foldl
              (fun (acc : UState F × List IUnit) (u : IUnit) =>
                if (u.key == k) = true then
                  match u.st with
                  | USt.leaving _ => ((resumeUnit C acc.fst u).fst, acc.snd ++ [(resumeUnit C acc.fst u).snd])
                  | USt.on => (acc.fst, acc.snd ++ [u])
                else (acc.fst, acc.snd ++ [u]))
              (S, []) us
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])) : UState F × List IUnit).2, P u.kids := by
    split
    · exact ⟨I, hP⟩
    · rename_i k
      split
      · refine fold_units Prod.fst Prod.snd _ (fun u => P u.kids) (fun u => P u.kids) ?_ us (S, []) E hP
          (by simp) (by simpa [ownU] using I)
        intro acc u E' hq hr I'
        obtain ⟨S1, out⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [IUnit.st, IUnit.key, IUnit.kids] at I' hq hr ⊢
        by_cases hk : (k' == k) = true
        · simp only [hk, ↓reduceIte]
          cases st with
          | leaving p =>
            simp only
            rw [ownU_one] at I'
            simp only [stOwner] at I'
            obtain ⟨h1, h3⟩ := inv_resumeUnit C (E := E' ++ ownU out) k' p g kids I'
            rw [h3, ownU_append, ownU_one]
            exact ⟨by simpa [stOwner, liftC_none, List.append_assoc] using h1, mem_snoc_of hr hq⟩
          | on =>
            simp only
            rw [ownU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          rw [ownU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
      · obtain ⟨h1, h2⟩ := hc S (E ++ ownU us) k I
        refine ⟨?_, mem_snoc_of hP h2⟩
        simp only [ownU_append, ownU_one, stOwner, liftC_none]
        simpa [List.append_assoc] using h1
  have hs : ∀ (acc : UState F × List IUnit) (u : IUnit) (E' : List (Nat × Option Nat)), P u.kids →
      (∀ v ∈ acc.2, P v.kids) → Inv acc.1 (E' ++ ownU acc.2 ++ ownU [u]) →
      Inv (if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])).1
        (E' ++ ownU (if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])).2) ∧ ∀ v ∈ ((if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])) : UState F × List IUnit).2, P v.kids := by
    intro acc u E' hq hr I'
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.withKids, IUnit.key] at I' hq hr ⊢
    by_cases hk : (some k == want) = true
    · simp only [hk, ↓reduceIte]
      cases st with
      | on =>
        simp only
        rw [ownU_one] at I'
        simp only [stOwner, liftC_none] at I'
        obtain ⟨h, hp⟩ := hu S1 (E' ++ ownU out) kids hq I'
        rw [ownU_append, ownU_one]
        exact ⟨by simpa [stOwner, liftC_none, List.append_assoc] using h, mem_snoc_of hr hp⟩
      | leaving p =>
        simp only
        rw [ownU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | on =>
        simp only
        rw [ownU_one] at I'
        simp only [stOwner, liftC_none] at I'
        obtain ⟨h1, -, h3⟩ := inv_pauseUnit C (E := E' ++ ownU out) none k .on g kids I'
        rw [h3, ownU_append, ownU_one]
        exact ⟨by simpa [stOwner, List.append_assoc] using h1, mem_snoc_of hr hq⟩
      | leaving p =>
        simp only
        rw [ownU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
  obtain ⟨h0, p0⟩ := h23
  exact fold_units Prod.fst Prod.snd _ (fun u => P u.kids) (fun u => P u.kids) hs _ (_, []) E p0 (by simp)
    (by simp only [ownU.eq_1, List.append_nil]; exact h0)

theorem Acc.of_eq' {S S' : UState F} {T : List (Nat × Option Nat)} (a : Acc S T) (hr : S'.runs = S.runs)
    (hp : S'.pends = S.pends) (hm : S'.mgrs = S.mgrs) : Acc S' T := by
  have hl : ∀ q, liveb S' q = liveb S q := fun q => by simp [liveb, hp]
  have hrl : ∀ q, remL S' q = remL S q := fun q => by simp [remL, hp]
  have hc : ∀ q, cnt S' q = cnt S q := fun q => by simp [MotionU.cnt, hr]
  refine ⟨fun q hq => by rw [hrl, hc]; exact a.lb q (by rw [← hl]; exact hq), ?_, a.nd, fun e he => by
    rw [hm]; exact a.bd e he⟩
  intro m r x q hx hmx ho hq
  exact a.own m r x q (by rw [← hr]; exact hx) hmx ho (by rw [← hl]; exact hq)

/-- ApplyAnimation (sec-applyanimation, animate.abort, animate.play) keeps the invariant: an
    animation reports to no removal. -/
theorem inv_applyAnimation (C : UCtx F) {S : UState F} {T : List (Nat × Option Nat)} (I : Inv S T) (iid a f t : Nat) :
    Inv (applyAnimation C S iid a f t) T := by
  unfold MotionU.applyAnimation
  have quietAnim : ∀ (S : UState F), Struct S → ∀ r, S.anims.lookup iid = some r → Quiet S r := by
    intro S st r hr
    apply Quiet.of_pend
    intro x hx
    have hm := (st.an iid r (lookup_mem _ _ _ hr)).2 x hx
    cases hp : x.pend
    · rfl
    · have := (st.good.rp r x hx (by simp [hp])).2; rw [hm] at this; cases this
  have I1 : Inv (match S.anims.lookup iid with
      | some r => { abortRun S r with anims := S.anims.filter (·.1 != iid) }
      | none => S) T := by
    split
    · rename_i r hr
      have s := Step.abortOpt I.st.good (some r) (fun r' e => by cases e; exact quietAnim S I.st r hr)
      have s2 := s.trans (Step.of_eq (S' := ({ abortRun S r with anims := S.anims.filter (·.1 != iid) } : UState F))
        s.good rfl rfl rfl rfl (fun e r h => (List.mem_filter.mp h).1))
      exact I.of_step (s2.mono (fun _ _ _ => by simp)) (NewCp.of_len (by simp [MotionU.abortRun, UState.setRun]))
    · exact I
  have tail : ∀ S1 : UState F, Inv S1 T → Inv (if (f == t) = true then S1 else
      match runTransition C (S1.addLog iid (.anim f t)) iid none a false true none none with
      | (S, r) => { S with anims := S.anims.filter (·.1 != iid) ++ [(iid, r)] }) T := by
    intro S1 I1
    split
    · exact I1
    have s1 := Step.addLog I1.st.good iid (.anim f t)
    have I2 := I1.of_step s1 (NewCp.of_len rfl)
    generalize S1.addLog iid (.anim f t) = S2 at I2
    have hcp : ∀ q, (none : Option Nat) = some q → q < S2.runs.length ∧ Quiet S2 q := fun q e => by cases e
    have hp : ∀ q, (none : Option Nat) = some q → q < S2.pends.length := fun q e => by cases e
    have hr : (none : Option Nat) ≠ none → true = false ∧ (none : Option Nat).isSome := fun e => (e rfl).elim
    have hl : ∀ q, (none : Option Nat) = some q → liveb S2 q = true → pendb S2 q = true ∧ 1 ≤ rem S2 q :=
      fun q e => by cases e
    have s := Step.runTransition C I2.st.good iid none a false true none none hcp hp hr hl
    obtain ⟨f1, f2, ⟨z, hz, mz⟩, -⟩ := runTransition_facts C I2.st.good iid none a false true none none hcp hp hr hl
    have ncp : NewCp S2 (runTransition C S2 iid none a false true none none).1 := by
      intro i z' hi hz'
      have : i = S2.runs.length := by
        have := (List.getElem?_eq_some_iff.mp hz').1; omega
      subst this
      rw [hz] at hz'; cases hz'
      exact ⟨mz.pend, fun c hc => by rw [mz.cp] at hc; cases hc⟩
    have I3 := I2.of_step (s.mono (fun q _ _ => by simp [outb])) ncp
    generalize runTransition C S2 iid none a false true none none = R at I3 hz f1 f2
    obtain ⟨S3, r⟩ := R
    simp only at I3 hz f1 f2 ⊢
    subst f1
    refine ⟨⟨I3.st.good.of_eq rfl rfl rfl, I3.st.cpi, ?_, I3.st.oi, I3.st.om⟩, fun hf => (I3.acc hf).of_eq' rfl rfl rfl⟩
    intro e r he
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at he
    rcases he with ⟨he, -⟩ | he
    · exact I3.st.an e r he
    · cases he
      refine ⟨by show S2.runs.length < S3.runs.length; omega, fun z' hz' => ?_⟩
      have hz'' : S3.runs[S2.runs.length]? = some z' := hz'
      rw [hz] at hz''; cases hz''; exact mz.mgr
  exact tail _ I1

theorem foldl_inv {β : Type} {T : List (Nat × Option Nat)} (f : UState F → β → UState F)
    (hf : ∀ S b, Inv S T → Inv (f S b) T) : ∀ (l : List β) (S : UState F), Inv S T → Inv (l.foldl f S) T
  | [], _, I => I
  | b :: l, S, I => foldl_inv f hf l _ (hf S b I)

theorem fold_keys {E : List (Nat × Option Nat)} (R : IUnit → Prop)
    (step : UState F × List IUnit → Nat → UState F × List IUnit)
    (hs : ∀ acc k, (∀ v ∈ acc.2, R v) → Inv acc.1 (E ++ ownU acc.2) →
      Inv (step acc k).1 (E ++ ownU (step acc k).2) ∧ ∀ v ∈ (step acc k).2, R v) :
    ∀ (l : List Nat) (acc : UState F × List IUnit), (∀ v ∈ acc.2, R v) → Inv acc.1 (E ++ ownU acc.2) →
      Inv (l.foldl step acc).1 (E ++ ownU (l.foldl step acc).2) ∧ ∀ v ∈ (l.foldl step acc).2, R v
  | [], _, hr, I => ⟨I, hr⟩
  | k :: l, acc, hr, I => by
    obtain ⟨I1, r1⟩ := hs acc k hr I
    exact fold_keys R step hs l _ r1 I1

theorem inv_eachUpd (anim : Option Nat) (oldKs ks : List Nat) (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (P : List INode → Prop)
    (hc : ∀ S E k, Inv S E → Inv (create S k).1 (E ++ ownL (create S k).2) ∧ P (create S k).2)
    (hu : ∀ S E k ks, P ks → Inv S (E ++ ownL ks) → Inv (upd S k ks).1 (E ++ ownL (upd S k ks).2) ∧ P (upd S k ks).2)
    (us : List IUnit) (hP : ∀ u ∈ us, P u.kids) (S : UState F) (E : List (Nat × Option Nat))
    (I : Inv S (E ++ ownU us)) :
    Inv (eachUpd C S anim oldKs ks create upd us).1 (E ++ ownU (eachUpd C S anim oldKs ks create upd us).2) ∧
    ∀ u ∈ (eachUpd C S anim oldKs ks create upd us).2, P u.kids := by
  -- the step of the items (sec-createeachblock step 3.d.v and 3.f)
  have hstep : ∀ (g : Nat) (acc : UState F × List IUnit × List Val) (u : IUnit) (E' : List (Nat × Option Nat)),
      P u.kids → (∀ v ∈ acc.2.1, P v.kids) → Inv acc.1 (E' ++ ownU acc.2.1 ++ ownU [u]) →
      Inv (if selected ks u = true then
            match u.st with
            | USt.leaving _ =>
              ((resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).1,
                acc.2.1 ++ [(resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).2], acc.2.2 ++ [u.key])
            | USt.on =>
              ((upd acc.1 (u.key.headD 0) u.kids).1, acc.2.1 ++ [u.withKids (upd acc.1 (u.key.headD 0) u.kids).2],
                acc.2.2)
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.1 (some g) u).1, acc.2.1 ++ [(pauseUnit C acc.1 (some g) u).2], acc.2.2)
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)).1
        (E' ++ ownU (if selected ks u = true then
            match u.st with
            | USt.leaving _ =>
              ((resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).1,
                acc.2.1 ++ [(resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).2], acc.2.2 ++ [u.key])
            | USt.on =>
              ((upd acc.1 (u.key.headD 0) u.kids).1, acc.2.1 ++ [u.withKids (upd acc.1 (u.key.headD 0) u.kids).2],
                acc.2.2)
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.1 (some g) u).1, acc.2.1 ++ [(pauseUnit C acc.1 (some g) u).2], acc.2.2)
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)).2.1) ∧
      ∀ v ∈ ((if selected ks u = true then
            match u.st with
            | USt.leaving _ =>
              ((resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).1,
                acc.2.1 ++ [(resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).2], acc.2.2 ++ [u.key])
            | USt.on =>
              ((upd acc.1 (u.key.headD 0) u.kids).1, acc.2.1 ++ [u.withKids (upd acc.1 (u.key.headD 0) u.kids).2],
                acc.2.2)
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.1 (some g) u).1, acc.2.1 ++ [(pauseUnit C acc.1 (some g) u).2], acc.2.2)
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)) : UState F × List IUnit × List Val).2.1, P v.kids := by
    intro g acc u E' hq hr I'
    obtain ⟨S1, out, res⟩ := acc
    obtain ⟨k, st, g0, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.withKids, IUnit.key] at I' hq hr ⊢
    by_cases hk : selected ks (IUnit.mk k st g0 kids) = true
    · simp only [hk, ↓reduceIte]
      cases st with
      | leaving p =>
        simp only
        rw [ownU_one] at I'
        simp only [stOwner] at I'
        have I0 : Inv (match itemEl kids with
            | some iid => { S1 with fixed := S1.fixed.filter (· != iid) }
            | none => S1) (E' ++ ownU out ++ liftC (some p) (ownL kids)) := by
          split
          · exact I'.of_eq rfl rfl rfl rfl rfl
          · exact I'
        obtain ⟨h1, h3⟩ := inv_resumeUnit C (E := E' ++ ownU out) k p g0 kids I0
        rw [h3, ownU_append, ownU_one]
        exact ⟨by simpa [stOwner, liftC_none, List.append_assoc] using h1, mem_snoc_of hr hq⟩
      | on =>
        simp only
        rw [ownU_one] at I'
        simp only [stOwner, liftC_none] at I'
        obtain ⟨h, hp⟩ := hu S1 (E' ++ ownU out) (k.headD 0) kids hq I'
        rw [ownU_append, ownU_one]
        exact ⟨by simpa [stOwner, liftC_none, List.append_assoc] using h, mem_snoc_of hr hp⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | on =>
        simp only
        rw [ownU_one] at I'
        simp only [stOwner, liftC_none] at I'
        obtain ⟨h1, -, h3⟩ := inv_pauseUnit C (E := E' ++ ownU out) (some g) k .on g0 kids I'
        rw [h3, ownU_append, ownU_one]
        exact ⟨by simpa [stOwner, List.append_assoc] using h1, mem_snoc_of hr hq⟩
      | leaving p =>
        simp only
        rw [ownU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
  -- the creation of the new items (step 3.d.vi)
  have hcr : ∀ (E : List (Nat × Option Nat)) (acc : UState F × List IUnit) (k : Nat), (∀ v ∈ acc.2, P v.kids) →
      Inv acc.1 (E ++ ownU acc.2) →
      Inv (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).1
      (E ++ ownU (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).2) ∧
      ∀ v ∈ ((if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])) : UState F × List IUnit).2, P v.kids := by
    intro E acc k hr I'
    split
    · exact ⟨I', hr⟩
    · obtain ⟨h1, h2⟩ := hc acc.1 (E ++ ownU acc.2) k I'
      refine ⟨?_, mem_snoc_of hr h2⟩
      simp only [ownU_append, ownU_one, stOwner, liftC_none]
      simpa [List.append_assoc] using h1
  -- the fixing of the removed items and the group (animate.fix, transition.outro.each-group)
  have hfix : ∀ (S1 : UState F), Inv S1 (E ++ ownU us) → ∀ (rm : List IUnit),
      Inv (rm.foldl (fun S u => match itemEl u.kids with
        | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
          else { S with fixed := S.fixed ++ [iid] }
        | none => S) S1) (E ++ ownU us) := by
    intro S1 I1 rm
    refine foldl_inv _ (fun S u I => ?_) rm S1 I1
    split
    · split
      · exact I.of_eq rfl rfl rfl rfl rfl
      · exact I.of_eq rfl rfl rfl rfl rfl
    · exact I
  have hg : Inv (if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
      else { S with ngroups := S.ngroups + 1 }) (E ++ ownU us) := by
    split
    · exact I
    · exact I.of_eq rfl rfl rfl rfl rfl
  unfold MotionU.eachUpd
  cases anim with
  | none =>
    simp only
    obtain ⟨h, hr⟩ := fold_units (fun (a : UState F × List IUnit × List Val) => a.1) (fun a => a.2.1) _
      (fun u => P u.kids) (fun u => P u.kids)
      (hstep S.ngroups) us ((if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
        else { S with ngroups := S.ngroups + 1 }), [], []) E hP (by simp)
      (by simp only [ownU.eq_1, List.append_nil]; exact hg)
    exact fold_keys (E := E) (fun u => P u.kids) _ (hcr E) ks (_, _) hr h
  | some a =>
    simp only
    have hanim : ∀ (T : List (Nat × Option Nat)) (o : Option IUnit) (cnd : Bool) (f t : Nat) (S1 : UState F),
        Inv S1 T → Inv (match o with
          | some u => match itemEl u.kids with
            | some iid => if cnd = true then applyAnimation C S1 iid a f t else S1
            | none => S1
          | none => S1) T := by
      intro T o cnd f t S1 I1
      rcases o with _ | u
      · exact I1
      · simp only
        rcases itemEl u.kids with _ | iid
        · exact I1
        · simp only
          cases cnd
          · exact I1
          · exact inv_applyAnimation C I1 _ _ _ _
    obtain ⟨h, hr⟩ := fold_units (fun (a : UState F × List IUnit × List Val) => a.1) (fun a => a.2.1) _
      (fun u => P u.kids) (fun u => P u.kids)
      (hstep S.ngroups) us ((List.filter (fun u => u.st == USt.on && !selected ks u) us).foldl
        (fun S u => match itemEl u.kids with
          | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
            else { S with fixed := S.fixed ++ [iid] }
          | none => S)
        (if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
          else { S with ngroups := S.ngroups + 1 }), [], []) E hP (by simp)
      (by simp only [ownU.eq_1, List.append_nil]; exact hfix _ hg _)
    obtain ⟨h2, r2⟩ := fold_keys (E := E) (fun u => P u.kids) _ (hcr E) ks (_, _) hr h
    exact ⟨foldl_inv _ (fun S k I => hanim _ _ _ _ _ _ I) ks _ h2, r2⟩

/-! ## The shape of the content (sec-instantiatefragment) -/

/-- (sec-instantiatefragment, sec-createifblock, sec-createkeyblock, sec-createeachblock,
    sec-createsvelteelement, transition.intro.async) The instantiated content `is` has the shape of
    the template `ns`: an element instance for each element, a block for each block whose units
    each hold content of the shape of the block's template, the unit of a `<svelte:element>`
    holding exactly one element instance, and a nested `mount` holding no unit. -/
def ConfL : List UNode → List INode → Prop
  | [], is => is = []
  | .el _ _ _ _ kT :: rT, .el _ _ kids :: rest => ConfL kT kids ∧ ConfL rT rest
  | .ifb _ _ kT :: rT, .slot _ us :: rest => (∀ u ∈ us, ConfL kT u.kids) ∧ ConfL rT rest
  | .keyb _ _ kT :: rT, .slot _ us :: rest => (∀ u ∈ us, ConfL kT u.kids) ∧ ConfL rT rest
  | .each _ _ body :: rT, .slot _ us :: rest => (∀ u ∈ us, ConfL body u.kids) ∧ ConfL rT rest
  | .dyn _ _ _ _ kT :: rT, .slot _ us :: rest =>
    (∀ u ∈ us, ∃ iid ms kids, u.kids = [.el iid ms kids] ∧ ConfL kT kids) ∧ ConfL rT rest
  | .later kT :: rT, .slot _ us :: rest => (∀ u ∈ us, ConfL kT u.kids) ∧ ConfL rT rest
  | .nested :: rT, .slot _ us :: rest => us = [] ∧ ConfL rT rest
  | _, _ => False

/-- Instantiation gives content of the shape of its template (sec-instantiatefragment). -/
theorem conf_instL : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    ConfL ns (instL C S inn path ns).2.1
  | [], inn, path, S => by simp [instL, ConfL]
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [instL, ConfL]
    exact ⟨conf_instL kids inn path _, conf_instL rest inn path _⟩
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [instL, ConfL]
    refine ⟨?_, conf_instL rest inn path _⟩
    split
    · intro u hu; simp at hu; subst hu; exact conf_instL kids _ _ _
    · simp
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [instL, ConfL]
    refine ⟨?_, conf_instL rest inn path _⟩
    intro u hu; simp at hu; subst hu; exact conf_instL kids _ _ _
  | .each id v body :: rest, inn, path, S => by
    simp only [instL, ConfL]
    refine ⟨?_, conf_instL rest inn path _⟩
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat), (∀ u ∈ P.2.1, ConfL body u.kids) →
        ∀ u ∈ (ks.foldl (fun acc k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P).2.1, ConfL body u.kids := by
      intro ks
      induction ks with
      | nil => intro P h; exact h
      | cons k ks ih =>
        intro P h
        apply ih
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | hu
        · exact h u hu
        · subst hu; exact conf_instL body _ _ _
    exact key _ _ (by simp)
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [instL, ConfL]
    refine ⟨?_, conf_instL rest inn path _⟩
    split
    · intro u hu; simp at hu; subst hu
      exact ⟨_, _, _, rfl, conf_instL kids _ _ _⟩
    · simp
  | .later kids :: rest, inn, path, S => by
    simp only [instL, ConfL]
    exact ⟨fun u hu => by simp at hu, conf_instL rest inn path _⟩
  | .nested :: rest, inn, path, S => by
    simp only [instL, ConfL]
    exact ⟨trivial, conf_instL rest inn path _⟩


/-- The units that the sweep keeps are units of the block, with their content swept (sec-outros). -/
theorem sweepU_mem (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), ∀ u ∈ (sweepU S all us).2,
    ∃ v ∈ us, ∃ S' : UState F, u = IUnit.mk v.key v.st v.grp (sweepL S' v.kids).2
  | [], S => by simp [sweepU]
  | .mk k st g kids :: rest, S => by
    intro u hu
    simp only [sweepU] at hu
    split at hu
    · obtain ⟨v, hv, S', e⟩ := sweepU_mem all rest _ u hu
      exact ⟨v, by simp [hv], S', e⟩
    · simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · exact ⟨.mk k st g kids, by simp, S, by rw [hu]; rfl⟩
      · obtain ⟨v, hv, S', e⟩ := sweepU_mem all rest _ u hu
        exact ⟨v, by simp [hv], S', e⟩

/-- The sweep keeps the shape of the content (sec-outros). -/
theorem conf_sweepL : ∀ (ns : List UNode) (is : List INode) (S : UState F), ConfL ns is → ConfL ns (sweepL S is).2
  | [], is, S, h => by simp only [ConfL] at h; subst h; simp [sweepL, ConfL]
  | n :: ns, [], S, h => by cases n <;> simp [ConfL] at h
  | .el _ _ _ _ kT :: rT, .el iid ms kids :: rest, S, h => by
    simp only [ConfL] at h
    simp only [sweepL, ConfL]
    exact ⟨conf_sweepL kT kids S h.1, conf_sweepL rT rest _ h.2⟩
  | .ifb _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [ConfL] at h
    simp only [sweepL, ConfL]
    refine ⟨fun u hu => ?_, conf_sweepL rT rest _ h.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact conf_sweepL kT v.kids S' (h.1 v hv)
  | .keyb _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [ConfL] at h
    simp only [sweepL, ConfL]
    refine ⟨fun u hu => ?_, conf_sweepL rT rest _ h.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact conf_sweepL kT v.kids S' (h.1 v hv)
  | .each _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [ConfL] at h
    simp only [sweepL, ConfL]
    refine ⟨fun u hu => ?_, conf_sweepL rT rest _ h.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact conf_sweepL kT v.kids S' (h.1 v hv)
  | .later kT :: rT, .slot sc us :: rest, S, h => by
    simp only [ConfL] at h
    simp only [sweepL, ConfL]
    refine ⟨fun u hu => ?_, conf_sweepL rT rest _ h.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    exact conf_sweepL kT v.kids S' (h.1 v hv)
  | .dyn _ _ _ _ kT :: rT, .slot sc us :: rest, S, h => by
    simp only [ConfL] at h
    simp only [sweepL, ConfL]
    refine ⟨fun u hu => ?_, conf_sweepL rT rest _ h.2⟩
    obtain ⟨v, hv, S', rfl⟩ := sweepU_mem us us S u hu
    obtain ⟨iid, ms, kids, e, hc⟩ := h.1 v hv
    refine ⟨iid, ms, (sweepL S' kids).2, ?_, conf_sweepL kT kids S' hc⟩
    show (sweepL S' v.kids).2 = _
    rw [e]; simp [sweepL]
  | .nested :: rT, .slot sc us :: rest, S, h => by
    simp only [ConfL] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [sweepL, sweepU, ConfL]
    exact ⟨trivial, conf_sweepL rT rest _ h2⟩
  | .el _ _ _ _ _ :: _, .slot _ _ :: _, S, h => by simp [ConfL] at h
  | .ifb _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [ConfL] at h
  | .keyb _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [ConfL] at h
  | .each _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [ConfL] at h
  | .dyn _ _ _ _ _ :: _, .el _ _ _ :: _, S, h => by simp [ConfL] at h
  | .later _ :: _, .el _ _ _ :: _, S, h => by simp [ConfL] at h
  | .nested :: _, .el _ _ _ :: _, S, h => by simp [ConfL] at h

/-! ## The update of content (sec-createifblock, sec-createkeyblock, sec-createsvelteelement,
    sec-createeachblock) -/

theorem el_caseC {S : UState F} {E : List (Nat × Option Nat)} {iid : Nat} {ms : List Nat} {kids rest : List INode}
    {kT rT : List UNode}
    (f g : UState F → List INode → UState F × List INode) (I : Inv S (E ++ ownL (.el iid ms kids :: rest)))
    (h1 : ∀ E', Inv S (E' ++ ownL kids) → Inv (f S kids).1 (E' ++ ownL (f S kids).2) ∧ ConfL kT (f S kids).2)
    (h2 : ∀ E' S', Inv S' (E' ++ ownL rest) → Inv (g S' rest).1 (E' ++ ownL (g S' rest).2) ∧ ConfL rT (g S' rest).2) :
    Inv (g (f S kids).1 rest).1 (E ++ ownL (.el iid ms (f S kids).2 :: (g (f S kids).1 rest).2)) ∧
      (ConfL kT (f S kids).2 ∧ ConfL rT (g (f S kids).1 rest).2) := by
  simp only [ownL] at I ⊢
  obtain ⟨a, ca⟩ := h1 (E ++ ms.map (fun m => (m, none)) ++ ownL rest)
    (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  obtain ⟨b, cb⟩ := h2 (E ++ ms.map (fun m => (m, none)) ++ ownL (f S kids).2) _
    (a.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  exact ⟨b.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)), ca, cb⟩

theorem slot_caseC {S : UState F} {E : List (Nat × Option Nat)} {sc : Bool} {us : List IUnit} {rest : List INode}
    {rT : List UNode} (Q : List IUnit → Prop)
    (R : UState F × List IUnit) (g : UState F → List INode → UState F × List INode)
    (I : Inv S (E ++ ownL (.slot sc us :: rest)))
    (h1 : ∀ E', Inv S (E' ++ ownU us) → Inv R.1 (E' ++ ownU R.2) ∧ Q R.2)
    (h2 : ∀ E' S', Inv S' (E' ++ ownL rest) → Inv (g S' rest).1 (E' ++ ownL (g S' rest).2) ∧ ConfL rT (g S' rest).2) :
    Inv (g R.1 rest).1 (E ++ ownL (.slot sc R.2 :: (g R.1 rest).2)) ∧ (Q R.2 ∧ ConfL rT (g R.1 rest).2) := by
  simp only [ownL] at I ⊢
  obtain ⟨a, ca⟩ := h1 (E ++ ownL rest) (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  obtain ⟨b, cb⟩ := h2 (E ++ ownU R.2) _
    (a.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  exact ⟨b.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)), ca, cb⟩

theorem keep_caseC {S : UState F} {E : List (Nat × Option Nat)} {i : INode} {rest : List INode}
    {R : UState F × List INode} {rT : List UNode} (I : Inv S (E ++ ownL (i :: rest)))
    (ih : ∀ E', Inv S (E' ++ ownL rest) → Inv R.1 (E' ++ ownL R.2) ∧ ConfL rT R.2) :
    Inv R.1 (E ++ ownL (i :: R.2)) ∧ ConfL rT R.2 := by
  rw [ownL_cons] at I ⊢
  obtain ⟨h, c⟩ := ih (E ++ ownL [i]) (by simpa [List.append_assoc] using I)
  exact ⟨by simpa [List.append_assoc] using h, c⟩

/-- The destruction of the shown units of a `<svelte:element>` whose tag changes
    (transition.svelte-element.replace). -/
theorem inv_destroyOn : ∀ (us : List IUnit) (S : UState F) (E : List (Nat × Option Nat)),
    Inv S (E ++ ownU us) →
    Inv (us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S)
      (E ++ ownU (us.filter (fun u => u.st != USt.on)))
  | [], S, E, I => by simpa using I
  | .mk k st g kids :: us, S, E, I => by
    simp only [List.foldl_cons, List.filter_cons, IUnit.st.eq_1, IUnit.kids.eq_1]
    cases st with
    | on =>
      simp only [ownU, stOwner, liftC_none] at I
      have I2 : Inv S (E ++ ownU us ++ liftC none (ownL kids)) := by
        rw [liftC_none]
        exact I.perm (by simpa [List.append_assoc] using perm_swap3 E (ownL kids) (ownU us))
      have h := inv_destroyL S.view kids S (E ++ ownU us) none I2 (fun _ q e => by cases e)
      have := inv_destroyOn us _ E h.1
      have e1 : (USt.on == USt.on) = true := rfl
      have e2 : (USt.on != USt.on) = false := rfl
      simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
      exact this
    | leaving p =>
      have h := inv_destroyOn us S (E ++ ownU [IUnit.mk k (.leaving p) g kids])
        (by rw [show IUnit.mk k (.leaving p) g kids :: us = [IUnit.mk k (.leaving p) g kids] ++ us from rfl,
          ownU_append] at I; simpa [List.append_assoc] using I)
      have e1 : (USt.leaving p == USt.on) = false := rfl
      have e2 : (USt.leaving p != USt.on) = true := rfl
      simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
      rw [show IUnit.mk k (.leaving p) g kids :: us.filter (fun u => u.st != USt.on) =
        [IUnit.mk k (.leaving p) g kids] ++ us.filter (fun u => u.st != USt.on) from rfl, ownU_append]
      simpa [List.append_assoc] using h

theorem ite_and {α : Type} {c : Prop} [Decidable c] {A B : α} (P : α → Prop) (ha : P A) (hb : P B) :
    P (if c then A else B) := by
  split
  · exact ha
  · exact hb

theorem inv_createDyn (C : UCtx F) {S : UState F} {E : List (Nat × Option Nat)} (I : Inv S E) (id : Nat)
    (path : List Nat) (td : Option Nat) (dirs : List UDir) (kidsT : List UNode) :
    Inv (intros C (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1 (some true)
        path kidsT).1 ((newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).2.2 ++
        (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1 (some true)
          path kidsT).2.2))
      (E ++ ownL [INode.el (newEl S id path td).2 (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs
        (some true)).2.1 (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1
          (some true) path kidsT).2.1]) := by
  obtain ⟨a, b, c⟩ := newMgrs_ext' S id path td dirs (some true)
  have h := IF.el (iid := (newEl S id path td).2) a b c (inst_facts (C := C) kidsT (some true) path _)
    (B := ((instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1 (some true)
      path kidsT).1, [], [])) ⟨Ext.refl _, by simp [ownL]; exact NO.nil _ _, by simp⟩
  simp only [List.append_nil] at h
  obtain ⟨e1, e2, e3⟩ := h
  exact inv_intros C _ _ (I.ext e1 e2) (fun m hm => List.mem_append_right _ (e3 m hm))

/-- (sec-createsvelteelement) The content of a `<svelte:element>` unit: one element instance
    whose content has the shape of the template. -/
def DynP (kT : List UNode) (ks : List INode) : Prop := ∃ iid ms kids, ks = [INode.el iid ms kids] ∧ ConfL kT kids

theorem inv_updDyn (C : UCtx F) (p : List Nat) (kidsT : List UNode)
    (ih : ∀ S E ks, ConfL kidsT ks → Inv S (E ++ ownL ks) →
      Inv (updL C S p kidsT ks).1 (E ++ ownL (updL C S p kidsT ks).2) ∧ ConfL kidsT (updL C S p kidsT ks).2)
    (S : UState F) (E : List (Nat × Option Nat)) (ks : List INode) (hk : DynP kidsT ks) (I : Inv S (E ++ ownL ks)) :
    Inv (match firstEl ks with
        | some (iid, ms, kids) => ((updL C S p kidsT kids).1, [INode.el iid ms (updL C S p kidsT kids).2])
        | none => (S, ks)).1
      (E ++ ownL (match firstEl ks with
        | some (iid, ms, kids) => ((updL C S p kidsT kids).1, [INode.el iid ms (updL C S p kidsT kids).2])
        | none => (S, ks)).2) ∧
    DynP kidsT (match firstEl ks with
        | some (iid, ms, kids) => ((updL C S p kidsT kids).1, [INode.el iid ms (updL C S p kidsT kids).2])
        | none => (S, ks)).2 := by
  obtain ⟨iid, ms, kids, rfl, hc⟩ := hk
  simp only [firstEl]
  simp only [ownL] at I ⊢
  obtain ⟨h, c⟩ := ih S (E ++ ms.map (fun m => (m, none))) kids hc
    (I.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)))
  exact ⟨h.perm (perm_of_count (fun a => by simp [List.count_append]; try omega)), ⟨_, _, _, rfl, c⟩⟩

/-- The update of content keeps the invariant and the shape of the content (sec-updatebranchslot,
    sec-createeachblock, sec-createsvelteelement, sec-createifblock, sec-createkeyblock). -/
theorem inv_updL : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : UState F) (E : List (Nat × Option Nat)),
    ConfL ns is → Inv S (E ++ ownL is) →
    Inv (updL C S path ns is).1 (E ++ ownL (updL C S path ns is).2) ∧ ConfL ns (updL C S path ns is).2
  | [], path, is, S, E, hc, I => by rw [updL.eq_1]; exact ⟨I, hc⟩
  | n :: ns, path, [], S, E, hc, I => by cases n <;> simp [ConfL] at hc
  | .el id dirs an td kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by
    rw [updL.eq_2]
    simp only [ConfL] at hc ⊢
    exact el_caseC (fun S is => updL C S path kidsT is) (fun S is => updL C S path restT is) I
      (fun E' h => inv_updL kidsT path kids S E' hc.1 h) (fun E' S' h => inv_updL restT path rest S' E' hc.2 h)
  | .ifb id v kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_3]
    simp only [ConfL] at hc ⊢
    refine slot_caseC (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => inv_updL restT path rest S' E' hc.2 h)
    intro E' I'
    exact inv_slotUpd (C := C) _ _ _ (ConfL kidsT)
      (fun S E k h => ⟨inv_create (C := C) h (some true) path kidsT, conf_instL (C := C) _ _ _ _⟩)
      (fun S E ks hk h => inv_updL kidsT path ks S E hk h) us hc.1 S E' I'
  | .keyb id v kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_4]
    simp only [ConfL] at hc ⊢
    refine slot_caseC (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => inv_updL restT path rest S' E' hc.2 h)
    intro E' I'
    exact inv_slotUpd (C := C) _ _ _ (ConfL kidsT)
      (fun S E k h => ⟨inv_create (C := C) h (some true) _ kidsT, conf_instL (C := C) _ _ _ _⟩)
      (fun S E ks hk h => inv_updL kidsT _ ks S E hk h) us hc.1 S E' I'
  | .dyn id v dirs td kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_5]
    simp only [ConfL] at hc ⊢
    refine slot_caseC (fun us => ∀ u ∈ us, DynP kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => inv_updL restT path rest S' E' hc.2 h)
    intro E' I'
    let cr := fun (S : UState F) (k : Val) =>
      (intros C (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
          (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).1
        ((newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.2 ++
          (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
            (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).2.2),
       [INode.el (newEl S id (path ++ [k.headD 0]) td).2 (newMgrs (newEl S id (path ++ [k.headD 0]) td).1
          (newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.1
          (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
            (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).2.1])
    have hc' : ∀ (S : UState F) (E : List (Nat × Option Nat)) (k : Val), Inv S E →
        Inv (cr S k).1 (E ++ ownL (cr S k).2) ∧ DynP kidsT (cr S k).2 :=
      fun S E k h => ⟨inv_createDyn C h id (path ++ [k.headD 0]) td dirs kidsT,
        ⟨_, _, _, rfl, conf_instL (C := C) _ _ _ _⟩⟩
    have hu := inv_updDyn C (path ++ [List.headD (S.var v) 0]) kidsT
      (fun S E ks hk h => inv_updL kidsT _ ks S E hk h)
    have hP : ∀ u ∈ us, DynP kidsT u.kids := hc.1
    refine ite_and (fun (R : UState F × List IUnit) => Inv R.1 (E' ++ ownU R.2) ∧ ∀ u ∈ R.2, DynP kidsT u.kids) ?_ ?_
    · have h1 := inv_destroyOn us S E' I'
      obtain ⟨h3, c3⟩ := inv_slotUpd (C := C) _ cr _ (DynP kidsT) hc' hu _
        (fun u hu => hP u (List.mem_filter.mp hu).1) _ E' (h1.of_eq (S' := { (us.foldl (fun S u =>
        if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S) with ie := false }) rfl rfl rfl rfl rfl)
      exact ⟨h3.of_eq rfl rfl rfl rfl rfl, c3⟩
    · exact inv_slotUpd (C := C) _ cr _ (DynP kidsT) hc' hu us hP S E' I'
  | .each id v body :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_def]
    simp only [ConfL] at hc ⊢
    refine slot_caseC (fun us => ∀ u ∈ us, ConfL body u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => inv_updL restT path rest S' E' hc.2 h)
    intro E' I'
    exact inv_eachUpd (C := C) _ _ _ _ _ (ConfL body)
      (fun S E k h => ⟨inv_create (C := C) h (some true) _ body, conf_instL (C := C) _ _ _ _⟩)
      (fun S E k ks hk h => inv_updL body _ ks S E hk h) us hc.1 S E' I'
  | .later kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_8]
    simp only [ConfL] at hc ⊢
    refine slot_caseC (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => inv_updL restT path rest S' E' hc.2 h)
    intro E' I'
    refine fold_units Prod.fst Prod.snd _ (fun u => ConfL kidsT u.kids) (fun u => ConfL kidsT u.kids) ?_ us (S, []) E'
      hc.1 (by simp) (by simpa [ownU] using I')
    intro acc u E'' hq hr I''
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    simp only [IUnit.st.eq_1, IUnit.kids.eq_1, IUnit.withKids] at I'' hq hr ⊢
    cases st with
    | on =>
      simp only
      rw [ownU_one] at I''
      simp only [stOwner, liftC_none] at I''
      obtain ⟨h, c⟩ := inv_updL kidsT path kids S1 (E'' ++ ownU out) hq I''
      rw [ownU_append, ownU_one]
      exact ⟨by simpa [stOwner, liftC_none, List.append_assoc] using h, mem_snoc_of hr c⟩
    | leaving p =>
      simp only
      rw [ownU_append]; exact ⟨by simpa [List.append_assoc] using I'', mem_snoc_of hr hq⟩
  | .el id dirs an td kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .ifb id v kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .keyb id v kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .dyn id v dirs td kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .each id v body :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .later kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .nested :: restT, path, i :: rest, S, E, hc, I => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at hc
    | slot sc us =>
      simp only [ConfL] at hc ⊢
      obtain ⟨h1, h2⟩ := keep_caseC (rT := restT) I (fun E' h => inv_updL restT path rest S E' hc.2 h)
      exact ⟨h1, hc.1, h2⟩

/-- (sec-instantiatefragment) The tree of a state whose boundary has not failed has the shape of
    the template (`ConfL`). -/
def Shape (C : UCtx F) (S : UState F) : Prop := S.failed = false → ConfL C.prog S.tree

/-- A flush (sec-flush) keeps the invariant: the blocks are updated, then finished units are
    destroyed and the runs without delay start. -/
theorem tinv_flush {S : UState F} (I : TInv S) (hd : Dead S) (hs : Shape C S) (writes : List (Nat × Val)) :
    TInv (flush C S writes) ∧ Dead (flush C S writes) := by
  unfold MotionU.flush
  simp only
  have I : Inv S (ownL S.tree) := I
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply tinv_finishStep
    have hc : ConfL C.prog S.tree := hs hf
    have key : ∀ (S' : UState F), S'.tree = S.tree → Inv S' (ownL S'.tree) →
        TInv ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F) := by
      intro S' et I'
      have h := (inv_updL (C := C) C.prog [] S'.tree S' [] (by rw [et]; exact hc) (by simpa using I')).1
      simp only [List.nil_append] at h
      exact h.of_eq rfl rfl rfl rfl rfl
    exact key _ rfl (I.of_eq rfl rfl rfl (by simp [hf]) rfl)
  · simp only [↓reduceIte]
    exact ⟨I.of_eq rfl rfl rfl (by simp [hf]) rfl, hd.of_eq rfl (by simp [hf])⟩

/-! ## The shape of the tree on reachable states (sec-instantiatefragment) -/

theorem decr_failed (S : UState F) (p : Nat) : (decr S p).failed = S.failed := by
  unfold MotionU.decr
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem abortOpt_failed (S : UState F) (o : Option Nat) : (abortOpt S o).failed = S.failed := by
  cases o <;> rfl

theorem finishRun_failed (S : UState F) (r : Nat) : (finishRun C S r).failed = S.failed := by
  unfold MotionU.finishRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp [UState.setRun, UState.addLog, UState.setMgr, MotionU.abortRun, decr_failed, abortOpt_failed, apply_ite]

theorem startRun_failed (S : UState F) (r : Nat) : (startRun C S r).failed = S.failed := by
  unfold MotionU.startRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> simp [finishRun_failed, UState.setRun, UState.addLog, abortOpt_failed, apply_ite]

/-- The sweep keeps the shape of the tree (sec-outros). -/
theorem shape_sweep {S : UState F} (I : TInv S) (hs : Shape C S) : Shape C (sweep S) := by
  intro hf
  have d := (tinv_sweep I).2
  have hf0 : S.failed = false := by rw [← d.w.fl]; exact hf
  show ConfL C.prog (sweepL S S.tree).2
  exact conf_sweepL C.prog S.tree S (hs hf0)

/-- Processing the due runs keeps the shape of the tree (sec-startrun, sec-finishrun, sec-outros). -/
theorem shape_settle (T : F) : ∀ (fuel : Nat) (S : UState F), TInv S → Dead S → Shape C S →
    Shape C (settle C S T fuel)
  | 0, S, I, hd, hs => by simp only [settle]; exact hs
  | fuel + 1, S, I, hd, hs => by
    simp only [settle]
    split
    · exact hs
    · rename_i r d hn
      obtain ⟨x, hx, ha, hfin⟩ := nextDue_spec S T hn
      have I0 : Inv S (ownL S.tree) := I
      generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
      have s1 : Step S S1 (fun _ => 0) := by rw [← hS1]; exact Step.of_eq I0.st.good rfl rfl rfl rfl (fun _ _ h => h)
      have I1 : TInv S1 := by
        have := Inv.of_step I0 s1 (NewCp.of_len (by rw [← hS1]))
        show Inv S1 (ownL S1.tree)
        rw [← hS1]; rw [← hS1] at this; exact this
      have hd1 := hd.of_step s1
      have hs1 : Shape C S1 := by rw [← hS1]; exact hs
      have hx1 : S1.runs[r]? = some x := by rw [← hS1]; exact hx
      have h2 : (TInv (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => startRun C S1 r
            | _ => finishRun C S1 r
          | none => S1) ∧ Dead (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => startRun C S1 r
            | _ => finishRun C S1 r
          | none => S1)) ∧ Shape C (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => startRun C S1 r
            | _ => finishRun C S1 r
          | none => S1) := by
        simp only [UState.run?, hx1]
        split
        · refine ⟨tinv_start I1 hd1 hx1 ha hfin, fun hf => ?_⟩
          rw [startRun_failed] at hf; rw [startRun_tree]; exact hs1 hf
        · refine ⟨tinv_finish I1 hd1 hx1 ha hfin, fun hf => ?_⟩
          rw [finishRun_failed] at hf; rw [finishRun_tree]; exact hs1 hf
      obtain ⟨⟨I2, hd2⟩, hs2⟩ := h2
      obtain ⟨I3, d3⟩ := tinv_sweep I2
      exact shape_settle T fuel _ I3 (hd2.of_dstep d3) (shape_sweep I2 hs2)

/-- A failed boundary leaves nothing to check; otherwise `failCheck` changes nothing
    (transition.fn.error). -/
theorem shape_failCheck {S : UState F} (I : TInv S) (hs : Shape C S) : Shape C (failCheck S) := by
  unfold MotionU.failCheck
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hs
  · simp only [↓reduceIte]
    intro e
    obtain ⟨-, d1⟩ := inv_destroyL S.view S.tree S [] none (by have I : Inv S (ownL S.tree) := I; simpa [liftC_none] using I)
      (fun e => by rw [hf] at e; cases e)
    have : (destroyL S S.view S.tree).failed = true := by rw [d1.w.fl, hf]
    simp only at e; rw [this] at e; cases e

theorem shape_finish {S : UState F} (I : TInv S) (hs : Shape C S) : Shape C (finish C S) := by
  unfold MotionU.finish
  obtain ⟨I1, h1⟩ := tinv_failCheck I
  have s1 := shape_failCheck I hs
  obtain ⟨I2, d2⟩ := tinv_sweep I1
  exact shape_settle _ _ _ I2 (h1.of_dstep d2) (shape_sweep I1 s1)

theorem shape_frame {S : UState F} (I : TInv S) (hd : Dead S) (hs : Shape C S) (T : F) : Shape C (frame C S T) := by
  unfold MotionU.frame
  have h1 := shape_settle T (fuelOf S) S I hd hs (C := C)
  generalize settle C S T (fuelOf S) = S1 at h1
  have key : ∀ S2 : UState F, S2.failed = S1.failed → S2.tree = S1.tree → Shape C S2 := by
    intro S2 a b hf; rw [b]; exact h1 (by rw [← a]; exact hf)
  obtain ⟨-, -, -, e4, -, e6⟩ := frame_tail C T (List.range ({ S1 with now := T } : UState F).runs.length)
    ({ S1 with now := T } : UState F)
  exact key _ e4 e6

theorem shape_mount (C : UCtx F) (env0 : List (Nat × Val)) (intro : Bool) : Shape C (mount C env0 intro) := by
  unfold MotionU.mount
  refine shape_finish ?_ ?_
  · show Inv _ (ownL _)
    rw [intros_tree]
    obtain ⟨h1, h2, h3⟩ := inst_facts C.prog none [] (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [],
      false, 0, [], [], [], []⟩ : UState F) (C := C)
    have I0 : Inv (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩ : UState F) [] :=
      Inv.empty rfl rfl rfl rfl
    have I1 := (I0.ext h1 h2).of_eq (S' := ({ (instL C (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [],
      false, 0, [], [], [], []⟩ : UState F) none [] C.prog).1 with tree := (instL C (⟨0, env0, [], intro, intro, [], [], [], [],
      [], [], [], [], [], [], false, 0, [], [], [], []⟩ : UState F) none [] C.prog).2.1, ie := true } : UState F))
      rfl rfl rfl rfl rfl
    have I2 := inv_intros C _ _ I1 (fun m hm => List.mem_append_right _ (h3 m hm))
    simp only [List.nil_append] at I2
    exact I2
  · intro _
    rw [intros_tree]
    exact conf_instL _ _ _ _

/-- The update of the blocks keeps the shape of the tree (sec-flush). -/
theorem shape_flush {S : UState F} (I : TInv S) (hs : Shape C S) (writes : List (Nat × Val)) :
    Shape C (flush C S writes) := by
  unfold MotionU.flush
  simp only
  have I : Inv S (ownL S.tree) := I
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hc : ConfL C.prog S.tree := hs hf
    have key : ∀ (S' : UState F), S'.tree = S.tree → Inv S' (ownL S'.tree) →
        Shape C (finish C ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F)) := by
      intro S' et I'
      have h := inv_updL (C := C) C.prog [] S'.tree S' [] (by rw [et]; exact hc) (by simpa using I')
      simp only [List.nil_append] at h
      exact shape_finish (h.1.of_eq rfl rfl rfl rfl rfl) (fun _ => h.2)
    exact key _ rfl (I.of_eq rfl rfl rfl (by simp [hf]) rfl)
  · simp only [↓reduceIte]
    intro e; simp at e

/-- Showing `later` content keeps the shape of the tree (transition.intro.async). -/
theorem conf_resolveL : ∀ (ns : List UNode) (is : List INode) (S : UState F), ConfL ns is →
    ConfL ns (resolveL C S ns is).2
  | [], is, S, h => by rw [resolveL.eq_1]; exact h
  | n :: ns, [], S, h => by cases n <;> simp [ConfL] at h
  | .el id dirs an td kidsT :: restT, .el iid ms kids :: rest, S, h => by
    rw [resolveL.eq_2]
    simp only [ConfL] at h ⊢
    exact ⟨conf_resolveL kidsT kids S h.1, conf_resolveL restT rest _ h.2⟩
  | .later kidsT :: restT, .slot sc [] :: rest, S, h => by
    rw [resolveL.eq_3]
    simp only [ConfL] at h ⊢
    refine ⟨?_, conf_resolveL restT rest _ h.2⟩
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact conf_instL _ _ _ _
  | .later kidsT :: restT, .slot sc (u :: us) :: rest, S, h => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    simp only [ConfL] at h ⊢
    exact ⟨h.1, conf_resolveL restT rest S h.2⟩
  | .later kidsT :: restT, .el iid ms kids :: rest, S, h => by simp [ConfL] at h
  | .el id dirs an td kidsT :: restT, .slot sc us :: rest, S, h => by simp [ConfL] at h
  | .ifb id v kidsT :: restT, i :: rest, S, h => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h ⊢
      exact ⟨h.1, conf_resolveL restT rest S h.2⟩
  | .each id v kidsT :: restT, i :: rest, S, h => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h ⊢
      exact ⟨h.1, conf_resolveL restT rest S h.2⟩
  | .keyb id v kidsT :: restT, i :: rest, S, h => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h ⊢
      exact ⟨h.1, conf_resolveL restT rest S h.2⟩
  | .dyn id v dirs td kidsT :: restT, i :: rest, S, h => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h ⊢
      exact ⟨h.1, conf_resolveL restT rest S h.2⟩
  | .nested :: restT, i :: rest, S, h => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h ⊢
      exact ⟨h.1, conf_resolveL restT rest S h.2⟩

theorem shape_resolve {S : UState F} (I : TInv S) (hs : Shape C S) : Shape C (resolve C S) := by
  unfold MotionU.resolve
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := inv_resolveL (C := C) C.prog S.tree S [] (by have I : Inv S (ownL S.tree) := I; simpa using I)
    simp only [List.nil_append] at this
    exact shape_finish (this.of_eq rfl rfl rfl rfl rfl) (fun _ => conf_resolveL _ _ _ (hs hf))
  · simp only [↓reduceIte]; exact hs

/-- The states of the client that `mount` (or `hydrate`) and then any sequence of flushes, animation
    frames and settlements of `later` content reach (sec-flush, transition.intro.async). -/
inductive Reach (C : UCtx F) : UState F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) : Reach C (mount C env0 intro)
  | flush {S : UState F} (writes : List (Nat × Val)) : Reach C S → Reach C (flush C S writes)
  | frame {S : UState F} (T : F) : Reach C S → Reach C (frame C S T)
  | resolve {S : UState F} : Reach C S → Reach C (resolve C S)

/-- **The invariant and the shape of the tree hold on every reachable state.** -/
theorem reach_all {S : UState F} (h : Reach C S) : (TInv S ∧ Dead S) ∧ Shape C S := by
  induction h with
  | mount env0 intro => exact ⟨tinv_mount C env0 intro, shape_mount C env0 intro⟩
  | flush writes _ ih => exact ⟨tinv_flush ih.1.1 ih.1.2 ih.2 writes, shape_flush ih.1.1 ih.2 writes⟩
  | frame T _ ih => exact ⟨tinv_frame ih.1.1 ih.1.2 T, shape_frame ih.1.1 ih.1.2 ih.2 T⟩
  | resolve _ ih => exact ⟨tinv_resolve ih.1.1 ih.1.2, shape_resolve ih.1.1 ih.2⟩

/-- **The invariant holds on every reachable state**: the accounting of every removal with the
    managers of the tree as they are, with no manager outside the tree. -/
theorem reach_inv {S : UState F} (h : Reach C S) : TInv S ∧ Dead S := (reach_all h).1

/-- **The tree of a reachable state has the shape of the template** while the boundary has not
    failed (sec-instantiatefragment): in particular the unit of a `<svelte:element>` holds exactly
    one element instance, so its update never drops content. -/
theorem reach_shape {S : UState F} (h : Reach C S) : Shape C S := (reach_all h).2

/-! ## The theorems on reachable states (sec-pausetransitions, sec-finishrun, transition.outro.wait,
    transition.outro.each-group)

Each theorem is stated for a state of the invariant (`TInv S ∧ Dead S`), which holds on every
reachable state (`reach_inv`) and on every intermediate state at which `settle` starts or finishes a
run and sweeps (`tinv_settle`), and then for the reachable states. -/

/-- **Every pending removal counts its outstanding outros** (sec-pausetransitions,
    transition.outro.wait) while the boundary has not failed: the counter of PauseTransitions equals
    the number of outros that report to it and are active, not aborted and not finished. This is
    `pauseUnit_counts` as an invariant: it holds after every PauseTransitions, ResumeTransitions,
    TransitionIn, destruction, StartRun and FinishRun the machine performs. -/
theorem inv_counts {S : UState F} (h : TInv S ∧ Dead S) (hf : S.failed = false) (q : Nat) (hq : pendb S q = true) :
    rem S q = cnt S q := by
  obtain ⟨I, -⟩ := h
  have I : Inv S (ownL S.tree) := I
  have e := (I.acc hf).lb q (pendb_live S q hq)
  unfold remL at e; unfold pendb at hq; unfold rem
  cases hx : S.pends[q]? with
  | none => rw [hx] at hq; cases hq
  | some x =>
    rw [hx] at hq e
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    simpa [hq.2] using e

theorem reach_counts {S : UState F} (h : Reach C S) (hf : S.failed = false) (q : Nat) (hq : pendb S q = true) :
    rem S q = cnt S q := inv_counts (reach_inv h) hf q hq

/-- **A completed removal has no outstanding outro** (sec-pausetransitions step 4.a, sec-outros):
    once `done` has been called for a removal that was not cancelled, no outro reports to it any
    more. -/
theorem inv_done_quiet {S : UState F} (h : TInv S ∧ Dead S) (hf : S.failed = false) (q : Nat) (x : UPend)
    (hx : S.pends[q]? = some x) (hl : x.live = true) (hd : x.done = true) : cnt S q = 0 := by
  obtain ⟨I, -⟩ := h
  have I : Inv S (ownL S.tree) := I
  have e := (I.acc hf).lb q (by simp [liveb, hx, hl])
  simp [remL, hx, hd] at e
  omega

theorem reach_done_quiet {S : UState F} (h : Reach C S) (hf : S.failed = false) (q : Nat) (x : UPend)
    (hx : S.pends[q]? = some x) (hl : x.live = true) (hd : x.done = true) : cnt S q = 0 :=
  inv_done_quiet (reach_inv h) hf q x hx hl hd

/-- **After a failure no removal is waiting** (transition.fn.error, sec-invokeerrorboundary): on a
    reachable state whose boundary failed, every removal is cancelled. The boundary fails only in
    TransitionIn or TransitionOut, inside a `mount`, `flush` or `resolve` whose `failCheck` cancels
    every removal; the invariant is that no later step (StartRun, FinishRun, the sweep, a frame, a
    flush or `resolve` of the failed boundary) makes a cancelled removal live again (`Dead.of_step`). -/
theorem reach_failed {S : UState F} (h : Reach C S) (hf : S.failed = true) (q : Nat) : liveb S q = false :=
  (reach_inv h).2 hf q

/-- **An outstanding outro is waited for** (transition.outro.wait): the removal that an
    outstanding outro reports to, unless it was cancelled, is pending and its counter is
    positive. -/
theorem inv_outro_pending {S : UState F} (h : TInv S ∧ Dead S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) : pendb S p = true ∧ 1 ≤ rem S p := by
  obtain ⟨I, hd⟩ := h
  have I : Inv S (ownL S.tree) := I
  cases hf : S.failed
  · have e := (I.acc hf).lb p hl
    have := cnt_pos hx ho
    exact remL_pos S p hl (by omega)
  · rw [hd hf p] at hl; cases hl

theorem reach_outro_pending {S : UState F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) : pendb S p = true ∧ 1 ≤ rem S p :=
  inv_outro_pending (reach_inv h) hx ho hl

/-- **Each outro calls the closure once, when it finishes** (sec-pausetransitions step 4.a,
    sec-transitionout step 4.b, sec-finishrun, transition.outro.wait): when an outstanding outro of
    a removal that is not cancelled finishes, `done` is called exactly when it was the last
    outstanding outro of that removal, and otherwise the removal stays pending with a counter equal
    to its outstanding outros. Unlike `finishRun_closure`, no hypothesis is made on the state
    besides the invariant. -/
theorem inv_finishRun_closure {S : UState F} (h : TInv S ∧ Dead S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) :
    (pendb (finishRun C S r) p = false ↔ cnt S p = 1) ∧
    (pendb (finishRun C S r) p = true → rem (finishRun C S r) p = cnt (finishRun C S r) p) := by
  have hp := (inv_outro_pending h hx ho hl).1
  obtain ⟨I, hd⟩ := h
  have I : Inv S (ownL S.tree) := I
  have hf : S.failed = false := by
    cases e : S.failed
    · rfl
    · rw [hd e p] at hl; cases hl
  have := MotionU.finishRun_closure C S I.st.good r x hx p ho hp (inv_counts ⟨I, hd⟩ hf p hp)
  exact ⟨this.1, this.2.1⟩

theorem reach_finishRun_closure {S : UState F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) :
    (pendb (finishRun C S r) p = false ↔ cnt S p = 1) ∧
    (pendb (finishRun C S r) p = true → rem (finishRun C S r) p = cnt (finishRun C S r) p) :=
  inv_finishRun_closure (reach_inv h) hx ho hl

/-- A lemma on one sweep of one block (transition.outro.each-group, sec-createeachblock step 3.f):
    for any list `all` of units, if an item of the outro group `g` in `all` is being removed and
    one of its outros is outstanding, `sweepU S all all` keeps every item of the group. The
    property of the tree of a reachable state, with the sweep that the machine performs, is
    `reach_swept` and `reach_item_waits` (`MotionIntTree.lean`). -/
theorem inv_sweepU_group {S : UState F} (h : TInv S ∧ Dead S) (all : List IUnit) (g : Nat) (k : Val) (p : Nat)
    (kids : List INode) (hv : IUnit.mk k (.leaving p) (some g) kids ∈ all) {r : Nat} {x : URun F}
    (hx : S.runs[r]? = some x) (ho : outb p x = true) :
    ∀ u ∈ all, u.grp = some g → ∃ u' ∈ (sweepU S all all).2, u'.key = u.key ∧ u'.st = u.st ∧ u'.grp = u.grp := by
  have hnd : unitDone S (IUnit.mk k (.leaving p) (some g) kids) = false := by
    simp only [unitDone, IUnit.st]
    cases hy : S.pends[p]? with
    | none => rfl
    | some y =>
      simp only
      cases hl : y.live
      · rfl
      · have hp := (inv_outro_pending h hx ho (by simp [liveb, hy, hl])).1
        simp [pendb, hy] at hp
        simp [hp.2]
  exact MotionU.sweepU_group all g _ hv rfl all S hnd

end Live
end MotionU
end SvelteRender
