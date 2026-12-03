/-
  Annex D.6 (SvelteRender), area motion-live: the invariants `POk` and `gL` of
  `MotionLiveInv.lean` through the updates of the tree (sec-updatebranchslot, sec-createeachblock,
  sec-createsvelteelement, sec-instantiatefragment, sec-outros), and on every reachable state.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-live.
-/
import SvelteRender.MotionLiveInv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Liveness

open Lean.Grind
open Live

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {C : UCtx F}

/-! ## Shown units belong to no outro group (transition.outro.each-group-resume) -/

mutual
/-- Every shown unit of the content belongs to no outro group (transition.outro.each-group,
    transition.outro.each-group-resume). -/
def gL : List INode → Prop
  | [] => True
  | .el _ _ kids :: rest => gL kids ∧ gL rest
  | .slot _ us :: rest => gU us ∧ gL rest
/-- Every shown unit of a block, and of the content of its units, belongs to no outro group
    (transition.outro.each-group, transition.outro.each-group-resume). -/
def gU : List IUnit → Prop
  | [] => True
  | .mk _ st g kids :: rest => (st = .on → g = none) ∧ gL kids ∧ gU rest
end

/-- A unit that is shown belongs to no outro group, and so do the shown units of its content
    (transition.outro.each-group-resume). -/
def gUnit : IUnit → Prop
  | .mk _ st g kids => (st = .on → g = none) ∧ gL kids

theorem gU_iff : ∀ (us : List IUnit), gU us ↔ ∀ u ∈ us, gUnit u
  | [] => by simp [gU]
  | .mk k st g kids :: rest => by
    rw [List.forall_mem_cons]
    simp only [gU]
    rw [gU_iff rest, show gUnit (IUnit.mk k st g kids) = ((st = .on → g = none) ∧ gL kids) from rfl]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem gL_nil : gL [] := by simp [gL]
theorem gU_nil : gU [] := by simp [gU]

theorem j_fold_units {α : Type} (st : α → UState F) (ou : α → List IUnit) (step : α → IUnit → α)
    (Q R : IUnit → Prop)
    (hs : ∀ acc u, Q u → (∀ v ∈ ou acc, R v) → PK (st acc) (st (step acc u)) ∧ ∀ v ∈ ou (step acc u), R v) :
    ∀ (us : List IUnit) (acc : α), (∀ u ∈ us, Q u) → (∀ v ∈ ou acc, R v) →
      PK (st acc) (st (us.foldl step acc)) ∧ ∀ v ∈ ou (us.foldl step acc), R v
  | [], acc, _, hr => ⟨PK.refl _, hr⟩
  | u :: us, acc, hq, hr => by
    simp only [List.foldl_cons]
    obtain ⟨h1, r1⟩ := hs acc u (hq u (by simp)) hr
    obtain ⟨h2, r2⟩ := j_fold_units st ou step Q R hs us _ (fun v hv => hq v (by simp [hv])) r1
    exact ⟨h1.trans h2, r2⟩

theorem j_fold_keys (R : IUnit → Prop) (step : UState F × List IUnit → Nat → UState F × List IUnit)
    (hs : ∀ acc k, (∀ v ∈ acc.2, R v) → PK acc.1 (step acc k).1 ∧ ∀ v ∈ (step acc k).2, R v) :
    ∀ (l : List Nat) (acc : UState F × List IUnit), (∀ v ∈ acc.2, R v) →
      PK acc.1 (l.foldl step acc).1 ∧ ∀ v ∈ (l.foldl step acc).2, R v
  | [], _, hr => ⟨PK.refl _, hr⟩
  | k :: l, acc, hr => by
    obtain ⟨h1, r1⟩ := hs acc k hr
    obtain ⟨h2, r2⟩ := j_fold_keys R step hs l _ r1
    exact ⟨h1.trans h2, r2⟩

theorem mem_snoc_of' {α : Type} {R : α → Prop} {out : List α} {u : α} (h : ∀ v ∈ out, R v) (hu : R u) :
    ∀ v ∈ out ++ [u], R v := by
  intro v hv
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | hv
  · exact h v hv
  · subst hv; exact hu

/-- Instantiated content has no unit in an outro group (sec-instantiatefragment). -/
theorem g_instL : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    gL (instL C S inn path ns).2.1
  | [], inn, path, S => by simp [instL, gL]
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [instL, gL]
    exact ⟨g_instL kids inn path _, g_instL rest inn path _⟩
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [instL, gL]
    refine ⟨?_, g_instL rest inn path _⟩
    split
    · have := g_instL kids (some false) path S; simp [gU, this]
    · simp [gU]
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [instL, gL]
    refine ⟨?_, g_instL rest inn path _⟩
    have := g_instL kids (some false) (path ++ [(S.var v).headD 0]) S; simpa [gU] using this
  | .each id v body :: rest, inn, path, S => by
    simp only [instL, gL]
    refine ⟨?_, g_instL rest inn path _⟩
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat), gU P.2.1 →
        gU (ks.foldl (fun acc k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P).2.1 := by
      intro ks
      induction ks with
      | nil => intro P h; exact h
      | cons k ks ih =>
        intro P h
        apply ih
        rw [gU_iff] at h ⊢
        exact mem_snoc_of' h (by simpa [gUnit] using g_instL body (some false) (path ++ [k]) P.1)
    exact key _ _ (by simp [gU])
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [instL, gL]
    refine ⟨?_, g_instL rest inn path _⟩
    split
    · have := g_instL kids inn (path ++ [(S.var v).headD 0])
        (newMgrs (newEl S id (path ++ [(S.var v).headD 0]) td).1 (newEl S id (path ++ [(S.var v).headD 0]) td).2 dirs inn).1
      simpa [gU, gL] using this
    · simp [gU]
  | .later kids :: rest, inn, path, S => by
    simp only [instL, gL]
    exact ⟨gU_nil, g_instL rest inn path _⟩
  | .nested :: rest, inn, path, S => by
    simp only [instL, gL]
    exact ⟨gU_nil, g_instL rest inn path _⟩

/-- Destruction and the sweep keep the units they do not destroy (sec-outros). -/
theorem g_sweep_both : (∀ (ns : List INode) (S : UState F), gL ns → gL (sweepL S ns).2) ∧
    (∀ (all us : List IUnit) (S : UState F), gU us → gU (sweepU S all us).2) := by
  refine ⟨fun ns => ?_, fun all us => ?_⟩
  · exact gsL ns
  · exact gsU all us
where
  gsL : ∀ (ns : List INode) (S : UState F), gL ns → gL (sweepL S ns).2
    | [], S, h => by simp [MotionU.sweepL, gL]
    | .el iid ms kids :: rest, S, h => by
      simp only [MotionU.sweepL, gL] at h ⊢
      exact ⟨gsL kids S h.1, gsL rest _ h.2⟩
    | .slot sc us :: rest, S, h => by
      simp only [MotionU.sweepL, gL] at h ⊢
      exact ⟨gsU us us S h.1, gsL rest _ h.2⟩
  gsU : ∀ (all us : List IUnit) (S : UState F), gU us → gU (sweepU S all us).2
    | all, [], S, h => by simp [MotionU.sweepU, gU]
    | all, .mk k st g kids :: rest, S, h => by
      simp only [gU] at h
      simp only [MotionU.sweepU]
      split
      · exact gsU all rest _ h.2.2
      · simp only [gU]
        exact ⟨h.1, gsL kids S h.2.1, gsU all rest _ h.2.2⟩

theorem j_slotUpd (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (P : List INode → Prop)
    (hc : ∀ S k, PK S (create S k).1 ∧ gL (create S k).2 ∧ P (create S k).2)
    (hu : ∀ S ks, P ks → gL ks → PK S (upd S ks).1 ∧ gL (upd S ks).2 ∧ P (upd S ks).2)
    (us : List IUnit) (hP : ∀ u ∈ us, gUnit u ∧ P u.kids) (S : UState F) :
    PK S (slotUpd C S want create upd us).1 ∧ ∀ u ∈ (slotUpd C S want create upd us).2, gUnit u ∧ P u.kids := by
  unfold MotionU.slotUpd
  simp only
  have h23 : PK S (match want with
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
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])).1 ∧
      ∀ u ∈ ((match want with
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
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])) : UState F × List IUnit).2,
        gUnit u ∧ P u.kids := by
    split
    · exact ⟨PK.refl S, hP⟩
    · rename_i k
      split
      · refine j_fold_units Prod.fst Prod.snd _ (fun u => gUnit u ∧ P u.kids) (fun u => gUnit u ∧ P u.kids) ?_
          us (S, []) hP (by simp)
        intro acc u hq hr
        obtain ⟨S1, out⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [IUnit.st, IUnit.key] at hq hr ⊢
        by_cases hk : (k' == k) = true
        · simp only [hk, ↓reduceIte]
          cases st with
          | leaving p =>
            simp only
            refine ⟨pk_resumeUnit S1 _, mem_snoc_of' hr ?_⟩
            rw [resumeUnit_snd]
            exact ⟨⟨fun _ => rfl, hq.1.2⟩, hq.2⟩
          | on => exact ⟨PK.refl _, mem_snoc_of' hr hq⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          exact ⟨PK.refl _, mem_snoc_of' hr hq⟩
      · obtain ⟨h1, h2, h3⟩ := hc S k
        exact ⟨h1, mem_snoc_of' hP ⟨⟨fun _ => rfl, h2⟩, h3⟩⟩
  have hs : ∀ (acc : UState F × List IUnit) (u : IUnit), gUnit u ∧ P u.kids →
      (∀ v ∈ acc.2, gUnit v ∧ P v.kids) →
      PK acc.1 (if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])).1 ∧
      ∀ v ∈ ((if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])) : UState F × List IUnit).2, gUnit v ∧ P v.kids := by
    intro acc u hq hr
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.withKids, IUnit.key] at hq hr ⊢
    by_cases hk : (some k == want) = true
    · simp only [hk, ↓reduceIte]
      cases st with
      | on =>
        simp only
        obtain ⟨h1, h2, h3⟩ := hu S1 kids hq.2 hq.1.2
        exact ⟨h1, mem_snoc_of' hr ⟨⟨hq.1.1, h2⟩, h3⟩⟩
      | leaving p => exact ⟨PK.refl _, mem_snoc_of' hr hq⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | on =>
        simp only
        refine ⟨pk_pauseUnit S1 none _, mem_snoc_of' hr ?_⟩
        rw [pauseUnit_snd]
        exact ⟨⟨(fun e => by cases e), hq.1.2⟩, hq.2⟩
      | leaving p => exact ⟨PK.refl _, mem_snoc_of' hr hq⟩
  obtain ⟨h0, p0⟩ := h23
  obtain ⟨h1, p1⟩ := j_fold_units Prod.fst Prod.snd _ (fun u => gUnit u ∧ P u.kids) (fun u => gUnit u ∧ P u.kids)
    hs _ (_, []) p0 (by simp)
  exact ⟨h0.trans h1, p1⟩

theorem j_eachUpd (anim : Option Nat) (oldKs ks : List Nat) (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (P : List INode → Prop)
    (hc : ∀ S k, PK S (create S k).1 ∧ gL (create S k).2 ∧ P (create S k).2)
    (hu : ∀ S k ks, P ks → gL ks → PK S (upd S k ks).1 ∧ gL (upd S k ks).2 ∧ P (upd S k ks).2)
    (us : List IUnit) (hP : ∀ u ∈ us, gUnit u ∧ P u.kids) (S : UState F) :
    PK S (eachUpd C S anim oldKs ks create upd us).1 ∧
    ∀ u ∈ (eachUpd C S anim oldKs ks create upd us).2, gUnit u ∧ P u.kids := by
  -- the step of the items (sec-createeachblock step 3.d.v and 3.f)
  have hstep : ∀ (g : Nat) (acc : UState F × List IUnit × List Val) (u : IUnit),
      gUnit u ∧ P u.kids → (∀ v ∈ acc.2.1, gUnit v ∧ P v.kids) →
      PK acc.1 (if selected ks u = true then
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
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)).1 ∧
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
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)) : UState F × List IUnit × List Val).2.1,
        gUnit v ∧ P v.kids := by
    intro g acc u hq hr
    obtain ⟨S1, out, res⟩ := acc
    obtain ⟨k, st, g0, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.withKids, IUnit.key] at hq hr ⊢
    by_cases hk : selected ks (IUnit.mk k st g0 kids) = true
    · simp only [hk, ↓reduceIte]
      cases st with
      | leaving p =>
        simp only
        have e0 : PK S1 (match itemEl kids with
            | some iid => { S1 with fixed := S1.fixed.filter (· != iid) }
            | none => S1) := by
          split
          · exact PK.of_eq rfl
          · exact PK.refl _
        refine ⟨e0.trans (pk_resumeUnit _ _), mem_snoc_of' hr ?_⟩
        rw [resumeUnit_snd]
        exact ⟨⟨fun _ => rfl, hq.1.2⟩, hq.2⟩
      | on =>
        simp only
        obtain ⟨h1, h2, h3⟩ := hu S1 (k.headD 0) kids hq.2 hq.1.2
        exact ⟨h1, mem_snoc_of' hr ⟨⟨hq.1.1, h2⟩, h3⟩⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | on =>
        simp only
        refine ⟨pk_pauseUnit S1 (some g) _, mem_snoc_of' hr ?_⟩
        rw [pauseUnit_snd]
        exact ⟨⟨(fun e => by cases e), hq.1.2⟩, hq.2⟩
      | leaving p => exact ⟨PK.refl _, mem_snoc_of' hr hq⟩
  -- the creation of the new items (step 3.d.vi)
  have hcr : ∀ (acc : UState F × List IUnit) (k : Nat), (∀ v ∈ acc.2, gUnit v ∧ P v.kids) →
      PK acc.1 (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).1 ∧
      ∀ v ∈ ((if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])) : UState F × List IUnit).2,
        gUnit v ∧ P v.kids := by
    intro acc k hr
    split
    · exact ⟨PK.refl _, hr⟩
    · obtain ⟨h1, h2, h3⟩ := hc acc.1 k
      exact ⟨h1, mem_snoc_of' hr ⟨⟨fun _ => rfl, h2⟩, h3⟩⟩
  have hfix : ∀ (S1 : UState F) (rm : List IUnit),
      PK S1 (rm.foldl (fun S u => match itemEl u.kids with
        | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
          else { S with fixed := S.fixed ++ [iid] }
        | none => S) S1) := by
    intro S1 rm
    refine pk_foldl _ (fun S u => ?_) rm S1
    split
    · split
      · exact PK.of_eq rfl
      · exact PK.of_eq rfl
    · exact PK.refl _
  have hg : PK S (if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
      else { S with ngroups := S.ngroups + 1 }) := by
    split
    · exact PK.refl _
    · exact PK.of_eq rfl
  unfold MotionU.eachUpd
  cases anim with
  | none =>
    simp only
    obtain ⟨h, hr⟩ := j_fold_units (fun (a : UState F × List IUnit × List Val) => a.1) (fun a => a.2.1) _
      (fun u => gUnit u ∧ P u.kids) (fun u => gUnit u ∧ P u.kids)
      (hstep S.ngroups) us ((if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
        else { S with ngroups := S.ngroups + 1 }), [], []) hP (by simp)
    obtain ⟨h2, r2⟩ := j_fold_keys (fun u => gUnit u ∧ P u.kids) _ hcr ks (_, _) hr
    exact ⟨(hg.trans h).trans h2, r2⟩
  | some a =>
    simp only
    have hanim : ∀ (o : Option IUnit) (cnd : Bool) (f t : Nat) (S1 : UState F),
        PK S1 (match o with
          | some u => match itemEl u.kids with
            | some iid => if cnd = true then applyAnimation C S1 iid a f t else S1
            | none => S1
          | none => S1) := by
      intro o cnd f t S1
      rcases o with _ | u
      · exact PK.refl _
      · simp only
        rcases itemEl u.kids with _ | iid
        · exact PK.refl _
        · simp only
          cases cnd
          · exact PK.refl _
          · exact pk_applyAnimation _ _ _ _ _
    obtain ⟨h, hr⟩ := j_fold_units (fun (a : UState F × List IUnit × List Val) => a.1) (fun a => a.2.1) _
      (fun u => gUnit u ∧ P u.kids) (fun u => gUnit u ∧ P u.kids)
      (hstep S.ngroups) us ((List.filter (fun u => u.st == USt.on && !selected ks u) us).foldl
        (fun S u => match itemEl u.kids with
          | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
            else { S with fixed := S.fixed ++ [iid] }
          | none => S)
        (if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
          else { S with ngroups := S.ngroups + 1 }), [], []) hP (by simp)
    obtain ⟨h2, r2⟩ := j_fold_keys (fun u => gUnit u ∧ P u.kids) _ hcr ks (_, _) hr
    refine ⟨((hg.trans (hfix _ _)).trans h).trans (h2.trans ?_), r2⟩
    exact pk_foldl _ (fun S k => hanim _ _ _ _ _) ks _

theorem j_destroyOn : ∀ (us : List IUnit) (S : UState F),
    PK S (us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S)
  | [], S => PK.refl S
  | u :: us, S => by
    simp only [List.foldl_cons]
    refine PK.trans ?_ (j_destroyOn us _)
    split
    · exact pk_destroyL _ _ _
    · exact PK.refl _

theorem pk_newEl (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) : PK S (newEl S id path td).1 :=
  PK.of_eq rfl

theorem pk_newMgrs (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) : PK S (newMgrs S iid dirs inn).1 :=
  PK.of_eq rfl

theorem j_slot_case {S : UState F} {rest : List INode} {rT : List UNode} (Q : List IUnit → Prop)
    (R : UState F × List IUnit) (g : UState F → List INode → UState F × List INode)
    (h1 : PK S R.1 ∧ gU R.2 ∧ Q R.2)
    (h2 : ∀ S', PK S' (g S' rest).1 ∧ gL (g S' rest).2 ∧ ConfL rT (g S' rest).2) :
    PK S (g R.1 rest).1 ∧ (gU R.2 ∧ gL (g R.1 rest).2) ∧ (Q R.2 ∧ ConfL rT (g R.1 rest).2) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2 R.1
  exact ⟨a1.trans b1, ⟨a2, b2⟩, ⟨a3, b3⟩⟩

theorem j_conv {S : UState F} {R : UState F × List IUnit} {P : List INode → Prop}
    (h : PK S R.1 ∧ ∀ u ∈ R.2, gUnit u ∧ P u.kids) : PK S R.1 ∧ gU R.2 ∧ ∀ u ∈ R.2, P u.kids :=
  ⟨h.1, (gU_iff _).mpr (fun u hu => (h.2 u hu).1), fun u hu => (h.2 u hu).2⟩

/-- The update of content (sec-updatebranchslot, sec-createeachblock, sec-createsvelteelement)
    keeps `POk`, takes no shown unit into an outro group, and keeps the shape of the content. -/
theorem j_updL : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : UState F),
    ConfL ns is → gL is →
    PK S (updL C S path ns is).1 ∧ gL (updL C S path ns is).2 ∧ ConfL ns (updL C S path ns is).2
  | [], path, is, S, hc, hg => by rw [updL.eq_1]; exact ⟨PK.refl _, hg, hc⟩
  | n :: ns, path, [], S, hc, _ => by cases n <;> simp [ConfL] at hc
  | .el id dirs an td kidsT :: restT, path, .el iid ms kids :: rest, S, hc, hg => by
    rw [updL.eq_2]
    simp only [ConfL] at hc ⊢
    simp only [gL] at hg ⊢
    obtain ⟨a1, a2, a3⟩ := j_updL kidsT path kids S hc.1 hg.1
    obtain ⟨b1, b2, b3⟩ := j_updL restT path rest _ hc.2 hg.2
    exact ⟨a1.trans b1, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  | .ifb id v kidsT :: restT, path, .slot sc us :: rest, S, hc, hg => by
    rw [updL.eq_3]
    simp only [ConfL] at hc ⊢
    simp only [gL] at hg ⊢
    refine j_slot_case (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) ?_
      (fun S' => j_updL restT path rest S' hc.2 hg.2)
    exact j_conv (j_slotUpd (C := C) _ _ _ (ConfL kidsT)
      (fun S k => ⟨pk_create S (some true) path kidsT, g_instL (C := C) _ _ _ _, conf_instL (C := C) _ _ _ _⟩)
      (fun S ks hk hg => j_updL kidsT path ks S hk hg) us
      (fun u hu => ⟨(gU_iff us).mp hg.1 u hu, hc.1 u hu⟩) S)
  | .keyb id v kidsT :: restT, path, .slot sc us :: rest, S, hc, hg => by
    rw [updL.eq_4]
    simp only [ConfL] at hc ⊢
    simp only [gL] at hg ⊢
    refine j_slot_case (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) ?_
      (fun S' => j_updL restT path rest S' hc.2 hg.2)
    exact j_conv (j_slotUpd (C := C) _ _ _ (ConfL kidsT)
      (fun S k => ⟨pk_create S (some true) _ kidsT, g_instL (C := C) _ _ _ _, conf_instL (C := C) _ _ _ _⟩)
      (fun S ks hk hg => j_updL kidsT _ ks S hk hg) us
      (fun u hu => ⟨(gU_iff us).mp hg.1 u hu, hc.1 u hu⟩) S)
  | .dyn id v dirs td kidsT :: restT, path, .slot sc us :: rest, S, hc, hg => by
    rw [updL.eq_5]
    simp only [ConfL] at hc ⊢
    simp only [gL] at hg ⊢
    refine j_slot_case (fun us => ∀ u ∈ us, DynP kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) ?_
      (fun S' => j_updL restT path rest S' hc.2 hg.2)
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
    have hc' : ∀ (S : UState F) (k : Val), PK S (cr S k).1 ∧ gL (cr S k).2 ∧ DynP kidsT (cr S k).2 := by
      intro S k
      refine ⟨((pk_newEl _ _ _ _).trans (pk_newMgrs _ _ _ _)).trans ((pk_instL _ _ _ _).trans (pk_intros _ _)),
        ?_, ⟨_, _, _, rfl, conf_instL (C := C) _ _ _ _⟩⟩
      simp only [cr, gL]
      exact ⟨g_instL (C := C) _ _ _ _, trivial⟩
    have hu : ∀ (S' : UState F) (ks : List INode), DynP kidsT ks → gL ks →
        PK S' (match firstEl ks with
          | some (iid, ms, kids) =>
            ((updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).1,
              [INode.el iid ms (updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).2])
          | none => (S', ks)).1 ∧
        gL (match firstEl ks with
          | some (iid, ms, kids) =>
            ((updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).1,
              [INode.el iid ms (updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).2])
          | none => (S', ks)).2 ∧
        DynP kidsT (match firstEl ks with
          | some (iid, ms, kids) =>
            ((updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).1,
              [INode.el iid ms (updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).2])
          | none => (S', ks)).2 := by
      intro S' ks hk hg'
      obtain ⟨iid, ms, kids, rfl, hck⟩ := hk
      simp only [firstEl]
      simp only [gL] at hg'
      obtain ⟨a1, a2, a3⟩ := j_updL kidsT _ kids S' hck hg'.1
      refine ⟨a1, ?_, ⟨_, _, _, rfl, a3⟩⟩
      simp only [gL]; exact ⟨a2, trivial⟩
    have hP : ∀ u ∈ us, gUnit u ∧ DynP kidsT u.kids := fun u hu => ⟨(gU_iff us).mp hg.1 u hu, hc.1 u hu⟩
    refine ite_and (fun (R : UState F × List IUnit) => PK S R.1 ∧ gU R.2 ∧ ∀ u ∈ R.2, DynP kidsT u.kids) ?_ ?_
    · have h1 := j_destroyOn us S
      have h3 := j_slotUpd (C := C) (if truthy (S.var v) then some (S.var v) else none) cr _ (DynP kidsT) hc' hu (us.filter (fun u => u.st != USt.on))
        (fun u hu => hP u (List.mem_filter.mp hu).1)
        ({ (us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S) with ie := false })
      have h4 := j_conv h3
      exact ⟨(h1.trans (PK.of_eq rfl)).trans (h4.1.trans (PK.of_eq rfl)), h4.2⟩
    · exact j_conv (j_slotUpd (C := C) _ cr _ (DynP kidsT) hc' hu us hP S)
  | .each id v body :: restT, path, .slot sc us :: rest, S, hc, hg => by
    rw [updL.eq_def]
    simp only [ConfL] at hc ⊢
    simp only [gL] at hg ⊢
    refine j_slot_case (fun us => ∀ u ∈ us, ConfL body u.kids) _ (fun S' rest => updL C S' path restT rest) ?_
      (fun S' => j_updL restT path rest S' hc.2 hg.2)
    exact j_conv (j_eachUpd (C := C) _ _ _ _ _ (ConfL body)
      (fun S k => ⟨pk_create S (some true) _ body, g_instL (C := C) _ _ _ _, conf_instL (C := C) _ _ _ _⟩)
      (fun S k ks hk hg => j_updL body _ ks S hk hg) us
      (fun u hu => ⟨(gU_iff us).mp hg.1 u hu, hc.1 u hu⟩) S)
  | .later kidsT :: restT, path, .slot sc us :: rest, S, hc, hg => by
    rw [updL.eq_8]
    simp only [ConfL] at hc ⊢
    simp only [gL] at hg ⊢
    refine j_slot_case (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) ?_
      (fun S' => j_updL restT path rest S' hc.2 hg.2)
    refine j_conv ?_
    refine j_fold_units Prod.fst Prod.snd _ (fun u => gUnit u ∧ ConfL kidsT u.kids)
      (fun u => gUnit u ∧ ConfL kidsT u.kids) ?_ us (S, []) (fun u hu => ⟨(gU_iff us).mp hg.1 u hu, hc.1 u hu⟩)
      (by simp)
    intro acc u hq hr
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    simp only [IUnit.st.eq_1, IUnit.kids.eq_1, IUnit.withKids] at hq hr ⊢
    cases st with
    | on =>
      simp only
      obtain ⟨h1, h2, h3⟩ := j_updL kidsT path kids S1 hq.2 hq.1.2
      exact ⟨h1, mem_snoc_of' hr ⟨⟨hq.1.1, h2⟩, h3⟩⟩
    | leaving p => exact ⟨PK.refl _, mem_snoc_of' hr hq⟩
  | .el id dirs an td kidsT :: restT, path, .slot sc us :: rest, S, hc, _ => by simp [ConfL] at hc
  | .ifb id v kidsT :: restT, path, .el iid ms kids :: rest, S, hc, _ => by simp [ConfL] at hc
  | .keyb id v kidsT :: restT, path, .el iid ms kids :: rest, S, hc, _ => by simp [ConfL] at hc
  | .dyn id v dirs td kidsT :: restT, path, .el iid ms kids :: rest, S, hc, _ => by simp [ConfL] at hc
  | .each id v body :: restT, path, .el iid ms kids :: rest, S, hc, _ => by simp [ConfL] at hc
  | .later kidsT :: restT, path, .el iid ms kids :: rest, S, hc, _ => by simp [ConfL] at hc
  | .nested :: restT, path, i :: rest, S, hc, hg => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at hc
    | slot sc us =>
      simp only [ConfL] at hc ⊢
      simp only [gL] at hg ⊢
      obtain ⟨b1, b2, b3⟩ := j_updL restT path rest S hc.2 hg.2
      exact ⟨b1, ⟨hg.1, b2⟩, ⟨hc.1, b3⟩⟩

/-- Showing `later` content (transition.intro.async) keeps `POk` and adds no unit to an outro
    group. -/
theorem j_resolveL : ∀ (ns : List UNode) (is : List INode) (S : UState F), ConfL ns is → gL is →
    PK S (resolveL C S ns is).1 ∧ gL (resolveL C S ns is).2
  | [], is, S, _, hg => by rw [resolveL.eq_1]; exact ⟨PK.refl _, hg⟩
  | n :: ns, [], S, h, _ => by cases n <;> simp [ConfL] at h
  | .el id dirs an td kidsT :: restT, .el iid ms kids :: rest, S, h, hg => by
    rw [resolveL.eq_2]
    simp only [ConfL] at h
    simp only [gL] at hg ⊢
    obtain ⟨a1, a2⟩ := j_resolveL kidsT kids S h.1 hg.1
    obtain ⟨b1, b2⟩ := j_resolveL restT rest _ h.2 hg.2
    exact ⟨a1.trans b1, a2, b2⟩
  | .later kidsT :: restT, .slot sc [] :: rest, S, h, hg => by
    rw [resolveL.eq_3]
    simp only [ConfL] at h
    simp only [gL] at hg ⊢
    obtain ⟨b1, b2⟩ := j_resolveL restT rest _ h.2 hg.2
    refine ⟨?_, ?_, b2⟩
    · refine PK.trans ?_ b1
      have e1 := pk_instL (C := C) ({ S with ie := S.mountIntro } : UState F) none [] kidsT
      refine PK.trans ?_ (pk_intros _ _)
      exact ((PK.of_eq rfl).trans e1).trans (PK.of_eq rfl)
    · have := g_instL (C := C) kidsT none [] { S with ie := S.mountIntro }
      simpa [gU] using this
  | .later kidsT :: restT, .slot sc (u :: us) :: rest, S, h, hg => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    simp only [ConfL] at h
    simp only [gL] at hg ⊢
    obtain ⟨b1, b2⟩ := j_resolveL restT rest S h.2 hg.2
    exact ⟨b1, hg.1, b2⟩
  | .later kidsT :: restT, .el iid ms kids :: rest, S, h, _ => by simp [ConfL] at h
  | .el id dirs an td kidsT :: restT, .slot sc us :: rest, S, h, _ => by simp [ConfL] at h
  | .ifb id v kidsT :: restT, i :: rest, S, h, hg => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h
      simp only [gL] at hg ⊢
      obtain ⟨b1, b2⟩ := j_resolveL restT rest S h.2 hg.2
      exact ⟨b1, hg.1, b2⟩
  | .each id v kidsT :: restT, i :: rest, S, h, hg => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h
      simp only [gL] at hg ⊢
      obtain ⟨b1, b2⟩ := j_resolveL restT rest S h.2 hg.2
      exact ⟨b1, hg.1, b2⟩
  | .keyb id v kidsT :: restT, i :: rest, S, h, hg => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h
      simp only [gL] at hg ⊢
      obtain ⟨b1, b2⟩ := j_resolveL restT rest S h.2 hg.2
      exact ⟨b1, hg.1, b2⟩
  | .dyn id v dirs td kidsT :: restT, i :: rest, S, h, hg => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h
      simp only [gL] at hg ⊢
      obtain ⟨b1, b2⟩ := j_resolveL restT rest S h.2 hg.2
      exact ⟨b1, hg.1, b2⟩
  | .nested :: restT, i :: rest, S, h, hg => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at h
    | slot sc us =>
      simp only [ConfL] at h
      simp only [gL] at hg ⊢
      obtain ⟨b1, b2⟩ := j_resolveL restT rest S h.2 hg.2
      exact ⟨b1, hg.1, b2⟩

/-! ## The invariants on the states of the machine -/

/-- The two invariants of a state: every removal with a counter of 0 has called `done`
    (sec-pausetransitions), and every shown unit of the tree belongs to no outro group
    (transition.outro.each-group-resume). -/
def LInv (S : UState F) : Prop := POk S.pends ∧ gL S.tree

theorem linv_sweep {S : UState F} (h : LInv S) : LInv (sweep S) := by
  unfold MotionU.sweep
  exact ⟨(pk_sweepL S.tree S) h.1, g_sweep_both.1 S.tree S h.2⟩

theorem linv_settle (T : F) : ∀ (fuel : Nat) (S : UState F), LInv S → LInv (settle C S T fuel)
  | 0, S, h => by simp only [settle]; exact h
  | fuel + 1, S, h => by
    simp only [settle]
    split
    · exact h
    · rename_i r d hn
      have IH : ∀ X : UState F, LInv X → LInv (settle C X T fuel) := fun X hx => linv_settle T fuel X hx
      apply IH
      apply linv_sweep
      refine ⟨?_, ?_⟩
      · refine (PK.trans ?_ (PK.refl _)) h.1
        split
        · split
          · exact (pk_now S d _).trans (pk_startRun _ r)
          · exact (pk_now S d _).trans (pk_finishRun _ r)
        · exact pk_now S d _
      · split
        · split
          · rw [startRun_tree]; exact h.2
          · rw [finishRun_tree]; exact h.2
        · exact h.2

theorem linv_failCheck {S : UState F} (h : LInv S) : LInv (failCheck S) := by
  refine ⟨pk_failCheck S h.1, ?_⟩
  unfold MotionU.failCheck
  split
  · exact gL_nil
  · exact h.2

theorem linv_finish {S : UState F} (h : LInv S) : LInv (finish C S) := by
  unfold MotionU.finish
  exact linv_settle _ _ _ (linv_sweep (linv_failCheck h))

theorem linv_frame {S : UState F} (h : LInv S) (T : F) : LInv (frame C S T) := by
  unfold MotionU.frame
  have h1 := linv_settle (C := C) T (fuelOf S) S h
  generalize settle C S T (fuelOf S) = S1 at h1
  have key : ∀ S2 : UState F, (S2.runs = S1.runs ∧ S2.pends = S1.pends ∧ S2.mgrs = S1.mgrs ∧
      S2.failed = S1.failed ∧ S2.anims = S1.anims ∧ S2.tree = S1.tree) → LInv S2 := by
    intro S2 ⟨_, b, _, _, _, f⟩
    exact ⟨by rw [b]; exact h1.1, by rw [f]; exact h1.2⟩
  exact key _ (frame_tail C T _ _)

theorem linv_flush {S : UState F} (h : LInv S) (hs : Shape C S) (writes : List (Nat × Val)) :
    LInv (flush C S writes) := by
  unfold MotionU.flush
  simp only
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply linv_finish
    have hc : ConfL C.prog S.tree := hs hf
    have key : ∀ (S' : UState F), S'.tree = S.tree → S'.pends = S.pends →
        LInv ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F) := by
      intro S' et ep
      obtain ⟨a1, a2, -⟩ := j_updL (C := C) C.prog [] S'.tree S' (by rw [et]; exact hc) (by rw [et]; exact h.2)
      exact ⟨a1 (by rw [ep]; exact h.1), a2⟩
    exact key _ rfl rfl
  · simp only [↓reduceIte]
    exact h

theorem linv_resolve {S : UState F} (h : LInv S) (hs : Shape C S) : LInv (resolve C S) := by
  unfold MotionU.resolve
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply linv_finish
    obtain ⟨a1, a2⟩ := j_resolveL (C := C) C.prog S.tree S (hs hf) h.2
    exact ⟨a1 h.1, a2⟩
  · simp only [↓reduceIte]; exact h

theorem linv_mount (C : UCtx F) (env0 : List (Nat × Val)) (intro : Bool) : LInv (mount C env0 intro) := by
  unfold MotionU.mount
  apply linv_finish
  refine ⟨?_, ?_⟩
  · refine (pk_intros (C := C) _ _) ?_
    refine (pk_instL (C := C) (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩ :
      UState F) none [] C.prog) ?_
    intro x hx; simp at hx
  · rw [intros_tree]
    exact g_instL _ _ _ _

/-- **The invariants hold on every reachable state** (sec-pausetransitions,
    transition.outro.each-group-resume). -/
theorem reach_linv {S : UState F} (h : Reach C S) : LInv S := by
  induction h with
  | mount env0 intro => exact linv_mount C env0 intro
  | flush writes hr ih => exact linv_flush ih (reach_shape hr) writes
  | frame T _ ih => exact linv_frame ih T
  | resolve hr ih => exact linv_resolve ih (reach_shape hr)

end Liveness
end MotionU
end SvelteRender
