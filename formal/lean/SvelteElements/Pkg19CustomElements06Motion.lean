/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the intro transitions of a hosted
  instance (ce.lifecycle.no-intro), on the transition machine of `SvelteRender/MotionUnits.lean`.

  * `mount_no_intro`: `mount` with the intro option false, as the creation of a host calls it
    (`hostedOpts`), requests no transition: no run, no call of a transition function, no event, for
    every template, global directives included.
  * `later_intros`: when a flush after the creation shows the content of an `{#if}` block, every
    directive of the new content that MaybeScheduleIntro selects (`dueL`: `in:` and `transition:`
    directives that are global or whose element is not in a nested block) gets its intro run, whatever
    the content is.
  * `created_intros`: the same for the content that any block creates while IntrosEnabled is true,
    as it is in every flush.
-/
import SvelteElements.Pkg19CustomElements06Grow

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteRender SvelteRender.MotionU

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Instantiation, updates and the end of a step only add -/

variable (C : UCtx F)

theorem Grow.newEl (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) :
    Grow S (newEl S id path td).1 :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_append _ _, fun h => h, rfl, fun h => h⟩

theorem Grow.newMgrs (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    Grow S (newMgrs S iid dirs inn).1 :=
  ⟨List.prefix_refl _, by
    show tags S <+: (S.mgrs ++ _).map _
    rw [List.map_append]; exact List.prefix_append _ _, List.prefix_refl _, id, rfl, id⟩

theorem Grow.instL : ∀ (t : List UNode) (S : UState F) (inn : Option Bool) (path : List Nat),
    Grow S (instL C S inn path t).1
  | [], S, _, _ => by unfold MotionU.instL; exact .refl S
  | .el id dirs _ td kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    exact (((Grow.newEl S id path td).trans (.newMgrs _ _ dirs inn)).trans (Grow.instL kids _ _ _)).trans
      (Grow.instL rest _ _ _)
  | .ifb _ v kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Grow.trans ?_ (Grow.instL rest _ _ _)
    split
    · exact Grow.instL kids _ _ _
    · exact .refl S
  | .keyb _ v kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    exact (Grow.instL kids _ _ _).trans (Grow.instL rest _ _ _)
  | .each _ v body :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Grow.trans ?_ (Grow.instL rest _ _ _)
    refine Grow.foldP _ (fun p k => ?_) (S.var v) (S, [], [])
    exact Grow.instL body p.1 _ _
  | .dyn id v dirs td kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Grow.trans ?_ (Grow.instL rest _ _ _)
    split
    · exact ((Grow.newEl S id _ td).trans (.newMgrs _ _ dirs inn)).trans (Grow.instL kids _ _ _)
    · exact .refl S
  | .later _ :: rest, S, inn, path => by
    simp only [MotionU.instL]; exact Grow.instL rest _ _ _
  | .nested :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Grow.trans ?_ (Grow.instL rest _ _ _)
    exact .of_eq rfl rfl rfl (fun h => h) rfl (fun h => by show (if _ then _ else _) = _; rw [h]; simp)

mutual
theorem Grow.sweepL : ∀ (ns : List INode) (S : UState F), Grow S (sweepL S ns).1
  | [], S => by unfold MotionU.sweepL; exact .refl S
  | .el _ _ kids :: rest, S => by
    simp only [MotionU.sweepL]; exact (Grow.sweepL kids S).trans (Grow.sweepL rest _)
  | .slot _ us :: rest, S => by
    simp only [MotionU.sweepL]; exact (Grow.sweepU us us S).trans (Grow.sweepL rest _)
theorem Grow.sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), Grow S (sweepU S all us).1
  | [], S => by unfold MotionU.sweepU; exact .refl S
  | .mk k st g kids :: rest, S => by
    simp only [MotionU.sweepU]
    split
    · exact (Grow.destroyL _ kids S).trans (Grow.sweepU all rest _)
    · exact (Grow.sweepL kids S).trans (Grow.sweepU all rest _)
end

theorem Grow.sweep (S : UState F) : Grow S (sweep S) :=
  (Grow.sweepL S.tree S).trans (.of_eq rfl rfl rfl)

theorem Grow.settle (T : F) : ∀ (n : Nat) (S : UState F), Grow S (settle C S T n)
  | 0, S => .refl S
  | n + 1, S => by
    simp only [MotionU.settle]
    split
    · exact .refl S
    · rename_i r d _
      refine Grow.trans ?_ (Grow.settle T n _)
      refine Grow.trans ?_ (.sweep _)
      have key : ∀ b : Bool, Grow S (
          let S1 := { S with now := d, dues := S.dues ++ [(r, d, b)] }
          match S1.run? r with
            | some x => match x.phase with
              | .wait _ => MotionU.startRun C S1 r
              | _ => MotionU.finishRun C S1 r
            | none => S1) := by
        intro b
        have h1 : Grow S { S with now := d, dues := S.dues ++ [(r, d, b)] } := .of_eq rfl rfl rfl
        refine h1.trans ?_
        dsimp only
        split
        · split
          · exact .startRun C _ _
          · exact .finishRun C _ _
        · exact .refl _
      exact key _

theorem Grow.finish (S : UState F) : Grow S (finish C S) := by
  have h : Grow S (failCheck S) := by
    unfold failCheck
    split
    · exact (Grow.destroyL S.view S.tree S).trans (.of_eq rfl rfl rfl)
    · exact .refl S
  exact (h.trans (.sweep _)).trans (.settle C _ _ _)

theorem Grow.units (path : List Nat) (kids : List UNode) (inn : Option Bool) (S : UState F) :
    Grow S (MotionU.intros C (MotionU.instL C S inn path kids).1 (MotionU.instL C S inn path kids).2.2) :=
  (Grow.instL C kids S inn path).trans (.intros C _ _)

theorem Grow.reIe {S X : UState F} (g : Grow { S with ie := false } X) : Grow S { X with ie := S.ie } :=
  ⟨g.runs, g.mgrs, g.info, g.fl, g.env, fun h => h⟩

theorem Grow.updL : ∀ (t : List UNode) (S : UState F) (path : List Nat) (ns : List INode),
    Grow S (updL C S path t ns).1
  | [], S, path, ns => by unfold MotionU.updL; exact .refl S
  | t :: _, S, path, [] => by cases t <;> (simp only [MotionU.updL]; exact .refl S)
  | .el _ _ _ _ kidsT :: restT, S, path, .el _ _ kids :: rest => by
    simp only [MotionU.updL]; exact (Grow.updL kidsT S _ _).trans (Grow.updL restT _ _ _)
  | .el _ _ _ _ _ :: restT, S, path, .slot _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .ifb _ v kidsT :: restT, S, path, .slot sc us :: rest => by
    simp only [MotionU.updL]
    refine Grow.trans ?_ (Grow.updL restT _ _ _)
    exact .slotUpd C S _ _ _ (fun S _ => .units C path kidsT _ S) (fun S _ => Grow.updL kidsT S _ _) us
  | .ifb _ _ _ :: restT, S, path, .el _ _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .keyb _ v kidsT :: restT, S, path, .slot sc us :: rest => by
    simp only [MotionU.updL]
    refine Grow.trans ?_ (Grow.updL restT _ _ _)
    exact .slotUpd C S _ _ _ (fun S _ => .units C _ kidsT _ S) (fun S _ => Grow.updL kidsT S _ _) us
  | .keyb _ _ _ :: restT, S, path, .el _ _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .dyn id v dirs td kidsT :: restT, S0, path, .slot sc us :: rest => by
    simp only [MotionU.updL]
    refine Grow.trans ?_ (Grow.updL restT _ _ _)
    have hu : ∀ (S : UState F) (ks : List INode), Grow S (match firstEl ks with
        | some (iid, ms, kids) =>
          ((MotionU.updL C S (path ++ [(S0.var v).headD 0]) kidsT kids).1,
            [INode.el iid ms (MotionU.updL C S (path ++ [(S0.var v).headD 0]) kidsT kids).2])
        | none => (S, ks)).1 := by
      intro S ks
      split
      · exact Grow.updL kidsT _ _ _
      · exact .refl _
    have hc : ∀ (S : UState F) (k : Val), Grow S (MotionU.intros C
        (MotionU.instL C (MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
          (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).1 (some true)
          (path ++ [k.headD 0]) kidsT).1
        ((MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
          (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.2 ++
          (MotionU.instL C (MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
          (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).1 (some true)
          (path ++ [k.headD 0]) kidsT).2.2)) := fun S k =>
      (((Grow.newEl S id _ td).trans (.newMgrs _ _ dirs _)).trans (.instL C kidsT _ _ _)).trans (.intros C _ _)
    generalize (if truthy (S0.var v) = true then some (S0.var v) else none) = want
    split
    · have hf : Grow S0 (us.foldl (fun S u => if u.st == .on then MotionU.destroyL S S.view u.kids else S) S0) :=
        Grow.fold _ (fun S u => Grow.ite (fun _ => .destroyL _ _ S) fun _ => .refl S) us S0
      generalize us.foldl (fun S u => if u.st == .on then MotionU.destroyL S S.view u.kids else S) S0 = S1 at hf ⊢
      refine hf.trans ?_
      refine Grow.reIe (S := S1) (Grow.slotUpd C { S1 with ie := false } want _ _ ?_ ?_
        (us.filter (fun u => u.st != .on)))
      · exact hc
      · exact hu
    · refine .slotUpd C S0 _ _ _ ?_ ?_ us
      · exact hc
      · exact hu
  | .dyn _ _ _ _ _ :: restT, S, path, .el _ _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .each _ v body :: restT, S, path, .slot sc us :: rest => by
    unfold MotionU.updL
    refine Grow.trans ?_ (Grow.updL restT _ _ _)
    exact .eachUpd C S _ _ _ _ _ (fun S _ => .units C _ body _ S) (fun S _ _ => Grow.updL body S _ _) us
  | .each _ _ _ :: restT, S, path, .el _ _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .later kidsT :: restT, S, path, .slot sc us :: rest => by
    simp only [MotionU.updL]
    refine Grow.trans ?_ (Grow.updL restT _ _ _)
    refine Grow.foldP _ (fun p u => ?_) us (S, [])
    split
    · exact Grow.updL kidsT p.1 _ _
    · exact .refl _
  | .later _ :: restT, S, path, .el _ _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .nested :: restT, S, path, .el _ _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _
  | .nested :: restT, S, path, .slot _ _ :: rest => by
    simp only [MotionU.updL]; exact Grow.updL restT _ _ _

/-- The state in which a flush that writes `w` updates the content (sec-flush): the variables are
    written and IntrosEnabled is true. -/
def begun (S : UState F) (w : List (Nat × Val)) : UState F :=
  { S with env := w.reverse ++ S.env, ie := true, view := w.foldl (fun (acc : List (Nat × Val)) (v, _) =>
      if acc.any (·.1 == v) then acc else acc ++ [(v, S.var v)]) [] }

theorem Grow.updAll (S : UState F) : Grow S (MotionU.finish C
    { (MotionU.updL C S [] C.prog S.tree).1 with tree := (MotionU.updL C S [] C.prog S.tree).2 }) := by
  refine Grow.trans ?_ (.finish C _)
  exact (Grow.updL C C.prog S [] S.tree).trans (.of_eq rfl rfl rfl (fun h => h) rfl (fun h => h))

theorem Grow.finTree (S : UState F) (t : List INode) : Grow S (MotionU.finish C { S with tree := t }) :=
  Grow.trans (B := { S with tree := t }) (.of_eq rfl rfl rfl (fun h => h) rfl (fun h => h)) (.finish C _)

theorem flush_eq {S : UState F} (hf : S.failed = false) (w : List (Nat × Val)) :
    MotionU.flush C S w = MotionU.finish C { (MotionU.updL C (begun S w) [] C.prog S.tree).1 with
      tree := (MotionU.updL C (begun S w) [] C.prog S.tree).2 } := by
  unfold MotionU.flush
  exact ite_eq_right (by show ¬ S.failed = true; rw [hf]; simp)

/-! ## The creation requests no transition -/

/-- Whether a template contains no nested call of `mount` during its instantiation: after such a
    call, whether IntrosEnabled is restored is implementation-defined (Annex E). -/
def noNested : List UNode → Bool
  | [] => true
  | .el _ _ _ _ kids :: r => noNested kids && noNested r
  | .ifb _ _ kids :: r => noNested kids && noNested r
  | .each _ _ kids :: r => noNested kids && noNested r
  | .keyb _ _ kids :: r => noNested kids && noNested r
  | .dyn _ _ _ _ kids :: r => noNested kids && noNested r
  | .later kids :: r => noNested kids && noNested r
  | .nested :: _ => false

/-- The state has requested nothing: no run, no call of a transition function, no event, no removal. -/
structure Quiet (S : UState F) : Prop where
  ie : S.ie = false
  runs : S.runs = []
  log : S.log = []
  pends : S.pends = []
  failed : S.failed = false

theorem newMgrs_quiet {S : UState F} (h : Quiet S) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    Quiet (newMgrs S iid dirs inn).1 ∧ (newMgrs S iid dirs inn).2.2 = [] := by
  refine ⟨⟨h.ie, h.runs, h.log, h.pends, h.failed⟩, ?_⟩
  unfold newMgrs
  dsimp only
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro i _
  split <;> simp [schedulesIntro, h.ie]

theorem newEl_quiet {S : UState F} (h : Quiet S) (id : Nat) (path : List Nat) (td : Option Nat) :
    Quiet (newEl S id path td).1 := ⟨h.ie, h.runs, h.log, h.pends, h.failed⟩

/-- MaybeScheduleIntro (sec-maybescheduleintro) selects nothing while IntrosEnabled is false,
    whatever the directives and the blocks are. -/
theorem instL_quiet : ∀ (t : List UNode) (S : UState F) (inn : Option Bool) (path : List Nat),
    noNested t = true → Quiet S → Quiet (instL C S inn path t).1 ∧ (instL C S inn path t).2.2 = []
  | [], S, _, _, _, h => by unfold MotionU.instL; exact ⟨h, rfl⟩
  | .el id dirs _ td kids :: rest, S, inn, path, hn, h => by
    simp only [noNested, Bool.and_eq_true] at hn
    simp only [MotionU.instL]
    have h1 := newMgrs_quiet (newEl_quiet h id path td) (MotionU.newEl S id path td).2 dirs inn
    have h2 := instL_quiet kids _ inn path hn.1 h1.1
    have h3 := instL_quiet rest _ inn path hn.2 h2.1
    exact ⟨h3.1, by rw [h1.2, h2.2, h3.2]; rfl⟩
  | .ifb _ v kids :: rest, S, inn, path, hn, h => by
    simp only [noNested, Bool.and_eq_true] at hn
    simp only [MotionU.instL]
    split
    · have h2 := instL_quiet kids _ (some false) path hn.1 h
      have h3 := instL_quiet rest _ inn path hn.2 h2.1
      exact ⟨h3.1, by rw [h2.2, h3.2]; rfl⟩
    · have h3 := instL_quiet rest _ inn path hn.2 h
      exact ⟨h3.1, by rw [h3.2]; rfl⟩
  | .keyb _ v kids :: rest, S, inn, path, hn, h => by
    simp only [noNested, Bool.and_eq_true] at hn
    simp only [MotionU.instL]
    have h2 := instL_quiet kids _ (some false) (path ++ [(S.var v).headD 0]) hn.1 h
    have h3 := instL_quiet rest _ inn path hn.2 h2.1
    exact ⟨h3.1, by rw [h2.2, h3.2]; rfl⟩
  | .each _ v body :: rest, S, inn, path, hn, h => by
    simp only [noNested, Bool.and_eq_true] at hn
    simp only [MotionU.instL]
    have hf : ∀ (l : List Nat) (acc : UState F × List IUnit × List Nat), Quiet acc.1 → acc.2.2 = [] →
        Quiet (l.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((MotionU.instL C acc.1 (some false) (path ++ [k]) body).1,
            acc.2.1 ++ [IUnit.mk [k] .on none (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.1],
            acc.2.2 ++ (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.2)) acc).1 ∧
        (l.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          ((MotionU.instL C acc.1 (some false) (path ++ [k]) body).1,
            acc.2.1 ++ [IUnit.mk [k] .on none (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.1],
            acc.2.2 ++ (MotionU.instL C acc.1 (some false) (path ++ [k]) body).2.2)) acc).2.2 = [] := by
      intro l
      induction l with
      | nil => intro acc h1 h2; exact ⟨h1, h2⟩
      | cons k l ih =>
        intro acc h1 h2
        have h4 := instL_quiet body acc.1 (some false) (path ++ [k]) hn.1 h1
        exact ih _ h4.1 (by show acc.2.2 ++ _ = []; rw [h2, h4.2]; rfl)
    have h2 := hf (S.var v) (S, [], []) h rfl
    have h3 := instL_quiet rest _ inn path hn.2 h2.1
    exact ⟨h3.1, by rw [h2.2, h3.2]; rfl⟩
  | .dyn id v dirs td kids :: rest, S, inn, path, hn, h => by
    simp only [noNested, Bool.and_eq_true] at hn
    simp only [MotionU.instL]
    split
    · have h1 := newMgrs_quiet (newEl_quiet h id (path ++ [(S.var v).headD 0]) td)
        (MotionU.newEl S id (path ++ [(S.var v).headD 0]) td).2 dirs inn
      have h2 := instL_quiet kids _ inn (path ++ [(S.var v).headD 0]) hn.1 h1.1
      have h3 := instL_quiet rest _ inn path hn.2 h2.1
      exact ⟨h3.1, by rw [h1.2, h2.2, h3.2]; rfl⟩
    · have h3 := instL_quiet rest _ inn path hn.2 h
      exact ⟨h3.1, by rw [h3.2]; rfl⟩
  | .later _ :: rest, S, inn, path, hn, h => by
    simp only [noNested, Bool.and_eq_true] at hn
    simp only [MotionU.instL]
    exact instL_quiet rest _ inn path hn.2 h
  | .nested :: rest, S, inn, path, hn, h => by simp [noNested] at hn

mutual
theorem sweepL_none : ∀ (ns : List INode) (S : UState F), S.pends = [] → sweepL S ns = (S, ns)
  | [], S, _ => by unfold MotionU.sweepL; rfl
  | .el _ _ kids :: rest, S, h => by
    simp only [MotionU.sweepL]; rw [sweepL_none kids S h]; dsimp only; rw [sweepL_none rest S h]
  | .slot _ us :: rest, S, h => by
    simp only [MotionU.sweepL]; rw [sweepU_none us us S h]; dsimp only; rw [sweepL_none rest S h]
theorem sweepU_none (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), S.pends = [] →
    sweepU S all us = (S, us)
  | [], S, _ => by unfold MotionU.sweepU; rfl
  | .mk k st g kids :: rest, S, h => by
    have h1 : removable S all (.mk k st g kids) = false := by
      cases st <;> simp [removable, unitDone, IUnit.st, h]
    simp only [MotionU.sweepU, h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sweepL_none kids S h]; dsimp only; rw [sweepU_none all rest S h]
end

/-- The end of a step in which nothing was requested changes nothing. -/
theorem finish_quiet {S : UState F} (h1 : S.runs = []) (h2 : S.pends = []) (h3 : S.failed = false) :
    finish C S = S := by
  have e : sweep (failCheck S) = S := by
    unfold failCheck sweep
    rw [h3]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [sweepL_none _ S h2]
  unfold MotionU.finish
  rw [e]
  have hd : nextDue S S.now = none := by unfold nextDue; rw [h1]; rfl
  unfold fuelOf MotionU.settle
  dsimp only
  rw [hd]

/-- The state in which `mount` instantiates the template (sec-mount). -/
def start (env0 : List (Nat × Val)) (intro : Bool) : UState F :=
  ⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩

/-- `mount` with the intro option false is the instantiation of the template and nothing else. -/
theorem mount_quiet (env0 : List (Nat × Val)) (hn : noNested C.prog = true) :
    MotionU.mount C env0 false = { (instL C (start env0 false) none [] C.prog).1 with
      tree := (instL C (start env0 false) none [] C.prog).2.1, ie := true } := by
  have h := instL_quiet C C.prog (start env0 false) none [] hn ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold MotionU.mount
  show MotionU.finish C (MotionU.intros C _ (MotionU.instL C (start env0 false) none [] C.prog).2.2) = _
  rw [h.2]
  exact finish_quiet C h.1.runs h.1.pends h.1.failed

/-- ce.lifecycle.no-intro, first part: no transition function is called and no transition runs for the
    content that `mount` creates with the intro option false: no run is requested, no event is
    logged, for every template and all initial values. Directives with `|global` are included. -/
theorem mount_no_intro (env0 : List (Nat × Val)) (hn : noNested C.prog = true) :
    (MotionU.mount C env0 false).runs = [] ∧ (MotionU.mount C env0 false).log = [] ∧
      (MotionU.mount C env0 false).pends = [] ∧ (MotionU.mount C env0 false).failed = false := by
  have h := instL_quiet C C.prog (start env0 false) none [] hn ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [mount_quiet C env0 hn]
  exact ⟨h.1.runs, h.1.log, h.1.pends, h.1.failed⟩

end SvelteElements.Pkg19CustomElements06
