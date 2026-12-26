/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: content that is selected again while it is being removed
  is kept, not recreated (transition.reverse.outro-to-intro). `Sel val t l iid ms` says that the element `iid` with the
  managers `ms` of the content `l` of the template `t` is in content that the values `val` select: every block around it
  has a unit with the key that the value of its expression gives, whether this unit is shown or being removed.
  `Shn l iid ms` says that the element is in content that is shown. `flush_kept`: a flush keeps every element that the
  new values select, the same element with the same managers, and its content is shown afterwards.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Reach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions07

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (It itsL itsU mansI mansI_append mem_mansI cl_itsL cl_itsU tOfL_sub lvI Cl itsL_cons)
open SvelteRender.Pkg13Transitions06

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## The values of the variables do not change inside a flush -/

theorem env_abortOpt (u : UState F) (o : Option Nat) : (MotionU.abortOpt u o).env = u.env := by cases o <;> rfl
theorem env_deact (u : UState F) (o : Option Nat) : (deactCp u o).env = u.env := by cases o <;> rfl
theorem env_decr (u : UState F) (p : Nat) : (MotionU.decr u p).env = u.env := by
  unfold MotionU.decr; repeat' split
  all_goals rfl
theorem env_config (u : UState F) (m : Nat) : (MotionU.getConfig C.u u m).1.env = u.env := by
  unfold MotionU.getConfig; split
  · rfl
  · split
    · rfl
    · dsimp only; split <;> rfl

theorem env_finish1 (u : UState F) (r : Nat) : (MotionU.finishRun C.u u r).env = u.env := by
  unfold MotionU.finishRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).env = u.env := by
      intro b u k l; cases b <;> rfl
    split
    · rw [e]; rfl
    · split
      · show UState.env (ite _ _ _) = _; rw [e]; rfl
      · split
        · simp only [UState.setMgr]
          split
          · rw [env_abortOpt]; show UState.env (ite _ _ _) = _; rw [e]; rfl
          · show UState.env (ite _ _ _) = _; rw [e]; rfl
        · split
          · rw [env_decr]; show UState.env (ite _ _ _) = _; rw [e]; rfl
          · show UState.env (ite _ _ _) = _; rw [e]; rfl

theorem env_start (u : UState F) (r : Nat) : (MotionU.startRun C.u u r).env = u.env := by
  unfold MotionU.startRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).env = u.env := by
      intro b u k l; cases b <;> rfl
    generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    split
    · rw [env_finish1]; show UState.env (MotionU.abortOpt _ _) = _; rw [env_abortOpt, e]
    · show UState.env (MotionU.abortOpt _ _) = _; rw [env_abortOpt, e]

theorem env_launch (S : St F) (r : Nat) : (launch C S r).u.env = S.u.env := by
  unfold launch
  split
  · rfl
  · split
    · unfold startRun
      split
      · rfl
      · exact env_start _ _
    · rfl

theorem env_run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) :
    (runTransition C S el m c d i cp p).u.env = S.u.env := by
  have h : (pushRun C S el m c d i cp p).u.env = S.u.env := by
    show UState.env (ite _ _ _) = _
    split
    · rfl
    · rw [env_deact]
  unfold runTransition
  dsimp only
  split
  · exact h
  · exact (env_launch _ _).trans h

theorem env_in (S : St F) (m : Nat) : (transitionIn C S m).u.env = S.u.env := by
  unfold transitionIn
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · split
    · unfold resetRun
      split
      · split <;> rfl
      · rfl
    · rfl
  · have h : ∀ (b : Bool) (u : UState F) (o : Option Nat), (if b = true then MotionU.abortOpt u o else u).env = u.env := by
      intro b u o; cases b
      · rfl
      · exact env_abortOpt u o
    split
    · exact (env_config _ _).trans (h _ _ _)
    · exact (env_run _ _ _ _ _ _ _ _).trans ((env_config _ _).trans (h _ _ _))

theorem env_doTask (S : St F) (t : Task) : (doTask C S t).u.env = S.u.env := by
  unfold doTask
  split
  · rfl
  · split
    · rfl
    · split
      · exact (env_launch _ _).trans (env_deact _ _)
      · split <;> rfl

theorem instL_env : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    (MotionU.instL C.u S inn path ns).1.env = S.env
  | [], inn, path, S => by simp only [MotionU.instL]
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest, instL_env kids]; rfl
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest]
    split
    · exact instL_env kids _ _ _
    · rfl
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest, instL_env kids]
  | .each id v body :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest]
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat),
        (ks.foldl (fun acc k =>
          ((MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).2.snd)) P).1.env = P.1.env := by
      intro ks
      induction ks with
      | nil => intro P; rfl
      | cons k ks ih => intro P; simp only [List.foldl_cons]; rw [ih]; exact instL_env body _ _ _
    exact key _ _
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest]
    split
    · rw [instL_env kids]; rfl
    · rfl
  | .later kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest]
  | .nested :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_env rest]


theorem env_out (p : Nat) (S : St F) (m : Nat) : (transitionOut C p S m).u.env = S.u.env := by
  unfold transitionOut
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · exact env_decr _ _
  · split
    · exact env_config _ _
    · exact (env_run _ _ _ _ _ _ _ _).trans (env_config _ _)

theorem env_stop (u : UState F) (iid : Nat) : (stopAnim u iid).env = u.env := by
  unfold stopAnim; split <;> rfl

theorem env_anim (S : St F) (iid a f t : Nat) : (applyAnimation C S iid a f t).u.env = S.u.env := by
  unfold applyAnimation
  dsimp only
  split
  · exact env_stop _ _
  · exact (env_run _ _ _ _ _ _ _ _).trans (env_stop _ _)

theorem env_foldl {β : Type} (f : St F → β → St F) (hf : ∀ S b, (f S b).u.env = S.u.env) : ∀ (l : List β) (S : St F), (l.foldl f S).u.env = S.u.env
  | [], _ => rfl
  | b :: l, S => by rw [List.foldl_cons]; exact (env_foldl f hf l _).trans (hf S b)

theorem env_create (S : St F) (inn : Option Bool) (path : List Nat) (t : List UNode) : (create C S inn path t).1.u.env = S.u.env :=
  instL_env t inn path S.u

theorem env_pause (g : Option Nat) (S : St F) (u : IUnit) : (pauseUnit C g S u).1.u.env = S.u.env := by
  obtain ⟨k, st, g', kids⟩ := u
  exact (env_foldl _ (env_out _) _ _)

theorem env_resume (S : St F) (u : IUnit) : (resumeUnit C S u).1.u.env = S.u.env := by
  obtain ⟨k, st, g', kids⟩ := u
  cases st with
  | on => rfl
  | leaving p => exact (env_foldl _ env_in _ _)

theorem env_mapU {f : St F → IUnit → St F × IUnit} (hf : ∀ S u, (f S u).1.u.env = S.u.env) :
    ∀ (us : List IUnit) (S : St F), (mapU f S us).1.u.env = S.u.env
  | [], _ => rfl
  | u :: us, S => by simp only [mapU]; exact (env_mapU hf us _).trans (hf S u)

/-- `mapU` performs its operation on every unit, with the values of the variables at the start. -/
theorem mem_mapU {f : St F → IUnit → St F × IUnit} (hf : ∀ S u, (f S u).1.u.env = S.u.env) :
    ∀ (us : List IUnit) (S : St F) (u : IUnit), u ∈ us → ∃ S1, S1.u.env = S.u.env ∧ (f S1 u).2 ∈ (mapU f S us).2
  | v :: us, S, u, h => by
    simp only [mapU]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨S, rfl, List.mem_cons_self ..⟩
    · obtain ⟨S1, a, b⟩ := mem_mapU hf us (f S v).1 u h
      exact ⟨S1, a.trans (hf S v), List.mem_cons_of_mem _ b⟩

theorem env_addU {create : St F → Val → St F × List INode} (hc : ∀ S k, (create S k).1.u.env = S.u.env) :
    ∀ (ks : List Val) (S : St F) (us : List IUnit), (addU create S us ks).1.u.env = S.u.env
  | [], _, _ => rfl
  | k :: ks, S, us => by
    unfold addU
    split
    · exact env_addU hc ks S us
    · exact (env_addU hc ks _ _).trans (hc S k)

theorem mem_addU {create : St F → Val → St F × List INode} :
    ∀ (ks : List Val) (S : St F) (us : List IUnit) (u : IUnit), u ∈ us → u ∈ (addU create S us ks).2
  | [], _, _, _, h => h
  | k :: ks, S, us, u, h => by
    unfold addU
    split
    · exact mem_addU ks S us u h
    · exact mem_addU ks _ _ u (List.mem_append_left _ h)

section Block
variable {want : List Val} {grp : Option Nat} {create : St F → Val → St F × List INode} {upd : St F → Val → List INode → St F × List INode}

theorem env_block (hc : ∀ S k, (create S k).1.u.env = S.u.env) (hu : ∀ S k ks, (upd S k ks).1.u.env = S.u.env) (S : St F) (us : List IUnit) :
    (blockUpd C S want grp create upd us).1.u.env = S.u.env := by
  unfold blockUpd
  dsimp only
  rw [env_addU hc, env_mapU, env_mapU, env_mapU]
  · intro S u; split
    · exact env_resume S u
    · rfl
  · intro S u; split
    · rfl
    · split
      · exact env_pause grp S u
      · rfl
  · intro S u; split
    · exact hu _ _ _
    · rfl

/-- **A block keeps the unit of a key that is selected** (sec-updatebranchslot step 2, sec-createeachblock), shown
    or being removed: afterwards it is shown, with the updated content that it had. -/
theorem block_keeps (hu : ∀ S k ks, (upd S k ks).1.u.env = S.u.env) (S : St F) {us : List IUnit}
    {k : Val} {st : USt} {g : Option Nat} {kids : List INode} (h : .mk k st g kids ∈ us) (hk : want.contains k = true) :
    ∃ S1 g', S1.u.env = S.u.env ∧ IUnit.mk k .on g' (upd S1 k kids).2 ∈ (blockUpd C S want grp create upd us).2 := by
  unfold blockUpd
  dsimp only
  have e1 : ∀ (S : St F) (u : IUnit), (if want.contains u.key then resumeUnit C S u else (S, u)).1.u.env = S.u.env := by
    intro S u; split
    · exact env_resume S u
    · rfl
  have e2 : ∀ (S : St F) (u : IUnit), (if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)).1.u.env = S.u.env := by
    intro S u; split
    · rfl
    · split
      · exact env_pause grp S u
      · rfl
  have e3 : ∀ (S : St F) (u : IUnit), (if want.contains u.key then
      ((upd S u.key u.kids).1, u.withKids (upd S u.key u.kids).2) else (S, u)).1.u.env = S.u.env := by
    intro S u; split
    · exact hu _ _ _
    · rfl
  obtain ⟨S1, a1, h1⟩ := mem_mapU e1 us S _ h
  have r1 : ∃ g1, (if want.contains (IUnit.mk k st g kids).key then resumeUnit C S1 (.mk k st g kids) else (S1, .mk k st g kids)).2 = .mk k .on g1 kids := by
    rw [ite_eq_left (show want.contains (IUnit.mk k st g kids).key = true from hk)]
    cases st with
    | on => exact ⟨g, rfl⟩
    | leaving p => exact ⟨none, rfl⟩
  obtain ⟨g1, r1⟩ := r1
  rw [r1] at h1
  obtain ⟨S2, a2, h2⟩ := mem_mapU e2 _ (mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us).1 _ h1
  rw [ite_eq_left (show want.contains (IUnit.mk k .on g1 kids).key = true from hk)] at h2
  obtain ⟨S3, a3, h3⟩ := mem_mapU e3 _ (mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) (mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us).1 _).1 _ h2
  rw [ite_eq_left (show want.contains (IUnit.mk k .on g1 kids).key = true from hk)] at h3
  exact ⟨S3, g1, a3.trans ((env_mapU e2 _ _).trans (env_mapU e1 _ _)), mem_addU _ _ _ _ h3⟩
end Block

theorem env_items (S : St F) (a : Nat) (old ks : List Nat) (us : List IUnit) : (animateItems C S a old ks us).u.env = S.u.env := by
  unfold animateItems
  apply env_foldl
  intro S k
  repeat' split
  all_goals first | exact env_anim _ _ _ _ _ | rfl

theorem env_updL : ∀ (t : List UNode) (S : St F) (path : List Nat) (is : List INode), (updL C S path t is).1.u.env = S.u.env
  | [], S, path, is => by rw [updL]
  | t :: ts, S, path, [] => by cases t <;> simp [updL]
  | t :: ts, S, path, i :: is => by
    cases t with
    | el id dirs an td kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; rw [env_updL ts, env_updL kidsT]
      | slot sc us => simp only [updL]; exact env_updL ts _ _ _
    | ifb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact env_updL ts _ _ _
      | slot sc us =>
        simp only [updL]; rw [env_updL ts]
        exact env_block (fun S k => env_create S _ _ _) (fun S k ks => env_updL kidsT _ _ _) _ _
    | keyb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact env_updL ts _ _ _
      | slot sc us =>
        simp only [updL]; rw [env_updL ts]
        exact env_block (fun S k => env_create S _ _ _) (fun S k ks => env_updL kidsT _ _ _) _ _
    | each id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact env_updL ts _ _ _
      | slot sc us =>
        simp only [updL]; rw [env_updL ts]
        have h := env_block (C := C) (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups) (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
          (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks) (fun S k => env_create S _ _ _) (fun S k ks => env_updL kidsT _ _ _)
          { S with u := { S.u with ngroups := S.u.ngroups + 1 } } us
        split
        · exact (env_items _ _ _ _ _).trans h
        · exact h
    | dyn id v dirs td kidsT => simp only [updL]; exact env_updL ts _ _ _
    | later kidsT => simp only [updL]; exact env_updL ts _ _ _
    | nested => simp only [updL]; exact env_updL ts _ _ _

theorem env_finishR (S : St F) (r : Nat) : (stepAt C S r).u.env = S.u.env := by
  unfold stepAt
  split
  · split
    · unfold startRun
      split
      · rfl
      · exact env_start _ _
    · unfold finishRun
      split
      · rfl
      · exact env_finish1 _ _
  · rfl

theorem env_destroyFold : ∀ (l : List Nat) (u : UState F), (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u).env = u.env
  | [], _ => rfl
  | m :: l, u => by
    rw [List.foldl_cons]
    refine (env_destroyFold l _).trans ?_
    dsimp only
    split
    · exact (env_abortOpt _ _).trans (env_abortOpt _ _)
    · rfl

theorem env_destroyEl (u : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) : (MotionU.destroyEl u v iid ms).env = u.env := by
  unfold MotionU.destroyEl
  dsimp only
  repeat' split
  all_goals first | exact env_destroyFold _ _ | exact (env_abortOpt _ _).trans (env_destroyFold _ _) | skip

mutual
theorem env_destroyL (v : List (Nat × Val)) : ∀ (l : List INode) (u : UState F), (MotionU.destroyL u v l).env = u.env
  | [], u => by rw [MotionU.destroyL]
  | .el iid ms kids :: l, u => by rw [MotionU.destroyL, env_destroyL v l, env_destroyL v kids, env_destroyEl]
  | .slot sc us :: l, u => by rw [MotionU.destroyL, env_destroyL v l, env_destroyU v us]
theorem env_destroyU (v : List (Nat × Val)) : ∀ (l : List IUnit) (u : UState F), (MotionU.destroyU u v l).env = u.env
  | [], u => by rw [MotionU.destroyU]
  | .mk k st g kids :: l, u => by
    cases st <;> (rw [MotionU.destroyU, env_destroyU v l, env_destroyL v kids]; try rfl)
end

mutual
theorem env_sweepL : ∀ (l : List INode) (u : UState F), (MotionU.sweepL u l).1.env = u.env
  | [], u => by rw [MotionU.sweepL]
  | .el iid ms kids :: l, u => by rw [MotionU.sweepL]; dsimp only; rw [env_sweepL l, env_sweepL kids]
  | .slot sc us :: l, u => by rw [MotionU.sweepL]; dsimp only; rw [env_sweepL l, env_sweepU us us]
theorem env_sweepU : ∀ (l all : List IUnit) (u : UState F), (MotionU.sweepU u all l).1.env = u.env
  | [], all, u => by rw [MotionU.sweepU]
  | .mk k st g kids :: l, all, u => by
    rw [MotionU.sweepU]
    split
    · dsimp only; rw [env_sweepU l all, env_destroyL]
    · dsimp only; rw [env_sweepU l all, env_sweepL kids]
end

theorem env_settle (T : F) : ∀ (fuel : Nat) (S : St F), (settle C S T fuel).u.env = S.u.env
  | 0, _ => rfl
  | fuel + 1, S => by
    simp only [settle]
    split
    · rfl
    · refine (env_settle T fuel _).trans ((env_sweepL _ _).trans ?_)
      exact env_finishR _ _

theorem env_finish (S : St F) : (finish C S).u.env = S.u.env := by
  unfold finish
  dsimp only
  have hd : ∀ S : St F, (drain1 C S).u.env = S.u.env := fun S => env_foldl _ env_doTask _ _
  refine (env_settle _ _ _).trans ((env_sweepL _ _).trans ((hd _).trans ((hd _).trans ((env_sweepL _ _).trans ?_))))
  have h1 : (MotionU.failCheck (runEffs C S).u).env = (runEffs C S).u.env := by
    unfold MotionU.failCheck
    split
    · exact env_destroyL _ _ _
    · rfl
  exact h1.trans (env_foldl _ env_in _ _)

/-! ## Selected and shown elements -/

/-- See the head of the file. -/
inductive Sel (val : Nat → Val) : List UNode → List INode → Nat → List Nat → Prop
  | here {id dirs an td kidsT t iid ms kids l} : Sel val (.el id dirs an td kidsT :: t) (.el iid ms kids :: l) iid ms
  | kids {id dirs an td kidsT t iid' ms' kids l iid ms} (h : Sel val kidsT kids iid ms) : Sel val (.el id dirs an td kidsT :: t) (.el iid' ms' kids :: l) iid ms
  | rest {n t i l iid ms} (h : Sel val t l iid ms) : Sel val (n :: t) (i :: l) iid ms
  | ifb {id v kidsT t sc us l st g kids iid ms} (hv : truthy (val v) = true) (hu : .mk [1] st g kids ∈ us) (h : Sel val kidsT kids iid ms) :
      Sel val (.ifb id v kidsT :: t) (.slot sc us :: l) iid ms
  | keyb {id v kidsT t sc us l st g kids iid ms} (hu : .mk (val v) st g kids ∈ us) (h : Sel val kidsT kids iid ms) :
      Sel val (.keyb id v kidsT :: t) (.slot sc us :: l) iid ms
  | each {id v kidsT t sc us l k st g kids iid ms} (hv : k ∈ val v) (hu : .mk [k] st g kids ∈ us) (h : Sel val kidsT kids iid ms) :
      Sel val (.each id v kidsT :: t) (.slot sc us :: l) iid ms

/-- See the head of the file. -/
inductive Shn : List INode → Nat → List Nat → Prop
  | here {iid ms kids l} : Shn (.el iid ms kids :: l) iid ms
  | kids {iid' ms' kids l iid ms} (h : Shn kids iid ms) : Shn (.el iid' ms' kids :: l) iid ms
  | rest {i l iid ms} (h : Shn l iid ms) : Shn (i :: l) iid ms
  | unit {sc us l k g kids iid ms} (hu : .mk k .on g kids ∈ us) (h : Shn kids iid ms) : Shn (.slot sc us :: l) iid ms

theorem updL_rest (S : St F) (path : List Nat) (n : UNode) (t : List UNode) (i : INode) (l : List INode) :
    ∃ S1 i', S1.u.env = S.u.env ∧ (updL C S path (n :: t) (i :: l)).2 = i' :: (updL C S1 path t l).2 := by
  cases n with
  | el id dirs an td kidsT =>
    cases i with
    | el iid ms kids => simp only [updL]; exact ⟨_, _, env_updL kidsT _ _ _, rfl⟩
    | slot sc us => simp only [updL]; exact ⟨_, _, rfl, rfl⟩
  | ifb id v kidsT =>
    cases i with
    | el iid ms kids => simp only [updL]; exact ⟨_, _, rfl, rfl⟩
    | slot sc us => simp only [updL]; exact ⟨_, _, env_block (fun S k => env_create S _ _ _) (fun S k ks => env_updL kidsT _ _ _) _ _, rfl⟩
  | keyb id v kidsT =>
    cases i with
    | el iid ms kids => simp only [updL]; exact ⟨_, _, rfl, rfl⟩
    | slot sc us => simp only [updL]; exact ⟨_, _, env_block (fun S k => env_create S _ _ _) (fun S k ks => env_updL kidsT _ _ _) _ _, rfl⟩
  | each id v kidsT =>
    cases i with
    | el iid ms kids => simp only [updL]; exact ⟨_, _, rfl, rfl⟩
    | slot sc us =>
      simp only [updL]
      refine ⟨_, _, ?_, rfl⟩
      have h := env_block (C := C) (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups) (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
        (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks) (fun S k => env_create S _ _ _) (fun S k ks => env_updL kidsT _ _ _)
        { S with u := { S.u with ngroups := S.u.ngroups + 1 } } us
      split
      · exact (env_items _ _ _ _ _).trans h
      · exact h
  | dyn id v dirs td kidsT => simp only [updL]; exact ⟨_, _, rfl, rfl⟩
  | later kidsT => simp only [updL]; exact ⟨_, _, rfl, rfl⟩
  | nested => simp only [updL]; exact ⟨_, _, rfl, rfl⟩

/-- **The update of content keeps the selected elements** and shows them. -/
theorem updL_keeps {val : Nat → Val} {t : List UNode} {l : List INode} {iid : Nat} {ms : List Nat} (h : Sel val t l iid ms) :
    ∀ (S : St F) (path : List Nat), (∀ v, S.u.var v = val v) → Shn (updL C S path t l).2 iid ms := by
  have ve : ∀ {S S1 : St F}, S1.u.env = S.u.env → (∀ v, S.u.var v = val v) → ∀ v, S1.u.var v = val v := by
    intro S S1 e hv v; rw [← hv v]; unfold UState.var; rw [e]
  induction h with
  | here => intro S path _; simp only [updL]; exact .here
  | kids h ih => intro S path hv; simp only [updL]; exact .kids (ih _ _ hv)
  | rest h ih =>
    intro S path hv
    obtain ⟨S1, i', a, b⟩ := updL_rest (C := C) S path _ _ _ _
    rw [b]; exact .rest (ih _ _ (ve a hv))
  | @ifb id v kidsT t sc us l st g kids iid ms ht hu h ih =>
    intro S path hv
    simp only [updL]
    obtain ⟨S1, g', a, b⟩ := block_keeps (C := C) (want := if truthy (S.u.var v) then [[1]] else []) (grp := none)
      (create := fun S _ => create C S (some true) path kidsT) (upd := fun S _ ks => updL C S path kidsT ks) (fun S k ks => env_updL kidsT _ _ _) S hu
      (by rw [hv, ht]; rfl)
    exact .unit b (ih _ _ (ve a hv))
  | @keyb id v kidsT t sc us l st g kids iid ms hu h ih =>
    intro S path hv
    simp only [updL]
    obtain ⟨S1, g', a, b⟩ := block_keeps (C := C) (want := [S.u.var v]) (grp := none)
      (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT) (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
      (fun S k ks => env_updL kidsT _ _ _) S hu (by rw [hv]; simp)
    exact .unit b (ih _ _ (ve a hv))
  | @each id v kidsT t sc us l k st g kids iid ms hk hu h ih =>
    intro S path hv
    simp only [updL]
    obtain ⟨S1, g', a, b⟩ := block_keeps (C := C) (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups)
      (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT) (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
      (fun S k ks => env_updL kidsT _ _ _) { S with u := { S.u with ngroups := S.u.ngroups + 1 } } hu (by rw [hv]; simpa using hk)
    exact .unit b (ih _ _ (ve a hv))

/-! ## Destroying finished units -/

theorem mem_sweepU {k : Val} {g : Option Nat} {kids : List INode} (all : List IUnit) : ∀ (us : List IUnit) (u : UState F), .mk k .on g kids ∈ us →
    ∃ u1 : UState F, IUnit.mk k .on g (MotionU.sweepL u1 kids).2 ∈ (MotionU.sweepU u all us).2
  | .mk k' st' g' kids' :: us, u, h => by
    rcases List.mem_cons.mp h with e | h
    · cases e
      have nr : MotionU.removable u all (.mk k .on g kids) = false := by simp [MotionU.removable, MotionU.unitDone, MotionU.IUnit.st]
      rw [MotionU.sweepU, nr]
      exact ⟨u, List.mem_cons_self ..⟩
    · rw [MotionU.sweepU]
      split
      · exact mem_sweepU all us _ h
      · obtain ⟨u1, a⟩ := mem_sweepU all us (MotionU.sweepL u kids').1 h
        exact ⟨u1, List.mem_cons_of_mem _ a⟩

theorem Shn.sweepL {l : List INode} {iid : Nat} {ms : List Nat} (h : Shn l iid ms) : ∀ u : UState F, Shn (MotionU.sweepL u l).2 iid ms := by
  induction h with
  | here => intro u; rw [MotionU.sweepL]; exact .here
  | kids h ih => intro u; rw [MotionU.sweepL]; exact .kids (ih u)
  | @rest i l iid ms h ih =>
    intro u
    cases i with
    | el a b c => rw [MotionU.sweepL]; exact .rest (ih _)
    | slot a b => rw [MotionU.sweepL]; exact .rest (ih _)
  | @unit sc us l k g kids iid ms hu h ih =>
    intro u
    rw [MotionU.sweepL]
    obtain ⟨u1, b⟩ := mem_sweepU us us u hu
    exact .unit b (ih u1)

theorem Shn.sweep {u : UState F} {iid : Nat} {ms : List Nat} (h : Shn u.tree iid ms) : Shn (MotionU.sweep u).tree iid ms := h.sweepL u

/-! ## The end of a flush -/

theorem fail_abortOpt (u : UState F) (o : Option Nat) : (MotionU.abortOpt u o).failed = u.failed := by cases o <;> rfl
theorem fail_deact (u : UState F) (o : Option Nat) : (deactCp u o).failed = u.failed := by cases o <;> rfl
theorem fail_decr (u : UState F) (p : Nat) : (MotionU.decr u p).failed = u.failed := by
  unfold MotionU.decr; repeat' split
  all_goals rfl
theorem fail_config (u : UState F) (m : Nat) : (MotionU.getConfig C.u u m).1.failed = u.failed := by
  unfold MotionU.getConfig; split
  · rfl
  · split
    · rfl
    · dsimp only; split <;> rfl

theorem fail_finish (u : UState F) (r : Nat) : (MotionU.finishRun C.u u r).failed = u.failed := by
  unfold MotionU.finishRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).failed = u.failed := by
      intro b u k l; cases b <;> rfl
    split
    · rw [e]; rfl
    · split
      · show UState.failed (ite _ _ _) = _; rw [e]; rfl
      · split
        · simp only [UState.setMgr]
          split
          · rw [fail_abortOpt]; show UState.failed (ite _ _ _) = _; rw [e]; rfl
          · show UState.failed (ite _ _ _) = _; rw [e]; rfl
        · split
          · rw [fail_decr]; show UState.failed (ite _ _ _) = _; rw [e]; rfl
          · show UState.failed (ite _ _ _) = _; rw [e]; rfl

theorem fail_start (u : UState F) (r : Nat) : (MotionU.startRun C.u u r).failed = u.failed := by
  unfold MotionU.startRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).failed = u.failed := by
      intro b u k l; cases b <;> rfl
    generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    split
    · rw [fail_finish]; show UState.failed (MotionU.abortOpt _ _) = _; rw [fail_abortOpt, e]
    · show UState.failed (MotionU.abortOpt _ _) = _; rw [fail_abortOpt, e]

theorem fail_launch (S : St F) (r : Nat) : (launch C S r).u.failed = S.u.failed := by
  unfold launch
  split
  · rfl
  · split
    · unfold startRun
      split
      · rfl
      · exact fail_start _ _
    · rfl

theorem fail_run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) :
    (runTransition C S el m c d i cp p).u.failed = S.u.failed := by
  have h : (pushRun C S el m c d i cp p).u.failed = S.u.failed := by
    show UState.failed (ite _ _ _) = _
    split
    · rfl
    · rw [fail_deact]
  unfold runTransition
  dsimp only
  split
  · exact h
  · exact (fail_launch _ _).trans h

theorem fail_doTask (S : St F) (t : Task) : (doTask C S t).u.failed = S.u.failed := by
  unfold doTask
  split
  · rfl
  · split
    · rfl
    · split
      · exact (fail_launch _ _).trans (fail_deact _ _)
      · split <;> rfl


/-- A step that fails or keeps the elements that are shown. -/
def Keep (S S' : St F) : Prop := S'.u.failed = false → S.u.failed = false ∧ ∀ iid ms, Shn S.u.tree iid ms → Shn S'.u.tree iid ms

theorem Keep.trans {S1 S2 S3 : St F} (h1 : Keep S1 S2) (h2 : Keep S2 S3) : Keep S1 S3 := fun h =>
  ⟨(h1 (h2 h).1).1, fun i ms a => (h2 h).2 i ms ((h1 (h2 h).1).2 i ms a)⟩

theorem Keep.of_eq {S S' : St F} (h1 : S'.u.failed = S.u.failed) (h2 : S'.u.tree = S.u.tree) : Keep S S' := fun h =>
  ⟨h1 ▸ h, fun i ms a => by rw [h2]; exact a⟩

theorem Keep.foldl {β : Type} (f : St F → β → St F) (hf : ∀ S b, Keep S (f S b)) : ∀ (l : List β) (S : St F), Keep S (l.foldl f S)
  | [], _ => .of_eq rfl rfl
  | b :: l, S => by rw [List.foldl_cons]; exact (hf S b).trans (Keep.foldl f hf l _)

theorem keep_sweep (S : St F) : Keep S { S with u := MotionU.sweep S.u } := fun h =>
  ⟨(dd_sweep (C := (⟨[], [], [], fun _ => 1⟩ : Ctx F)) S.u).1.fl h, fun _ _ a => a.sweep⟩

theorem keep_in (S : St F) (m : Nat) : Keep S (transitionIn C S m) := by
  intro h
  refine ⟨?_, fun i ms a => by rw [tree_in]; exact a⟩
  cases hf : S.u.failed with
  | false => rfl
  | true => unfold transitionIn at h; rw [ite_eq_left hf, hf] at h; cases h

theorem keep_stepAt (S : St F) (r : Nat) : Keep S (stepAt C S r) := by
  unfold stepAt
  split
  · split
    · unfold startRun
      split
      · exact .of_eq rfl rfl
      · exact .of_eq (fail_start _ _) (tree_start _ _)
    · unfold finishRun
      split
      · exact .of_eq rfl rfl
      · exact .of_eq (fail_finish _ _) (tree_finish _ _)
  · exact .of_eq rfl rfl

theorem keep_settle (T : F) : ∀ (fuel : Nat) (S : St F), Keep S (settle C S T fuel)
  | 0, _ => .of_eq rfl rfl
  | fuel + 1, S => by
    simp only [settle]
    split
    · exact .of_eq rfl rfl
    · refine Keep.trans (S2 := { S with u := { S.u with now := T, dues := _ } }) (.of_eq rfl rfl) ((keep_stepAt (C := C) _ _).trans ((keep_sweep _).trans (keep_settle T fuel _)))

theorem keep_drain1 (S : St F) : Keep S (drain1 C S) :=
  Keep.trans (S2 := { S with tasks := [] }) (.of_eq rfl rfl) (.foldl _ (fun S t => .of_eq (fail_doTask S t) (tree_doTask S t)) _ _)

theorem keep_finish (S : St F) : Keep S (finish C S) := by
  unfold finish
  dsimp only
  have h1 : Keep S (runEffs C S) := Keep.trans (S2 := { S with effs := [] }) (.of_eq rfl rfl) (.foldl _ keep_in _ _)
  have h2 : Keep (runEffs C S) { runEffs C S with u := MotionU.failCheck (runEffs C S).u } := by
    intro h
    have hf := (dd_failCheck (C := C) (runEffs C S).u).1.fl h
    refine ⟨hf, fun i ms a => ?_⟩
    show Shn (MotionU.failCheck (runEffs C S).u).tree i ms
    unfold MotionU.failCheck; rw [hf]; exact a
  exact h1.trans (h2.trans ((keep_sweep _).trans (((keep_drain1 _).trans (keep_drain1 _)).trans ((keep_sweep _).trans (keep_settle _ _ _)))))

/-- **A flush keeps the elements that the new values select** (transition.reverse.outro-to-intro: "the content is kept, not
    recreated"), for every template and every state: an element whose content the values after the flush select, and that is
    in the tree before it, shown or being removed, is in the tree after it, with the same transition managers, in content that is
    shown. (`failed` is an exception of a transition function, after which the machine stops.) -/
theorem flush_kept {S : St F} (writes : List (Nat × Val)) (hf : (flush C S writes).u.failed = false) {iid : Nat} {ms : List Nat}
    (h : Sel (flush C S writes).u.var C.prog S.u.tree iid ms) : Shn (flush C S writes).u.tree iid ms := by
  revert hf h
  unfold flush
  dsimp only
  generalize List.foldl _ _ writes = view
  split
  · rename_i h1; intro h2; rw [show S.u.failed = true from h1] at h2; cases h2
  · intro hf h
    refine ((keep_finish _) hf).2 iid ms ?_
    refine updL_keeps h _ _ (fun v => ?_)
    unfold UState.var
    rw [env_finish]
    show _ = ((updL C _ [] C.prog S.u.tree).1.u.env.lookup v).getD []
    rw [env_updL]

/-- An animation frame keeps the elements that are shown. -/
theorem frame_kept {S : St F} {T : F} (hf : (frame C S T).u.failed = false) {iid : Nat} {ms : List Nat} (h : Shn S.u.tree iid ms) :
    Shn (frame C S T).u.tree iid ms := by
  revert hf
  unfold frame
  dsimp only
  intro hf
  have k1 : Keep S (settle C { S with step := S.step + 1, u := { S.u with now := T } } T (MotionU.fuelOf S.u)) :=
    Keep.trans (S2 := { S with step := S.step + 1, u := { S.u with now := T } }) (.of_eq rfl rfl) (keep_settle _ _ _)
  refine ((k1.trans (.foldl _ (fun S r => ?_) _ _)) hf).2 iid ms h
  unfold tickRun
  repeat' split
  all_goals exact .of_eq rfl rfl

/-! ## Shown content is not being removed -/

mutual
theorem shn_man : ∀ {l : List INode} {iid : Nat} {ms : List Nat}, Shn l iid ms → .node iid ms ∈ itsL l
  | _, _, _, .here => by simp [itsL]
  | _, _, _, .kids h => by simp [itsL, shn_man h]
  | .el .. :: _, _, _, .rest h => by simp [itsL, shn_man h]
  | .slot .. :: _, _, _, .rest h => by simp [itsL, shn_man h]
  | _, _, _, .unit hu h => by
    simp only [itsL]
    obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
    rw [Pkg13Transitions03.itsU_append]
    simp [itsU, shn_man h]
end

/-- An element in content that is shown is in no unit that is being removed. -/
theorem shn_lv {l : List INode} {iid : Nat} {ms : List Nat} (h : Shn l iid ms) : (mansI (itsL l)).Nodup → ∀ m ∈ ms, ∀ kids, .lv kids ∈ itsL l →
    m ∉ mansI (itsL kids) := by
  induction h with
  | @here iid ms kids l =>
    intro hn m hm k hk h
    simp only [itsL] at hn hk
    have hk : .lv k ∈ itsL kids ++ itsL l := by simpa using hk
    rw [mansI_append] at hn
    refine (List.nodup_append.mp hn).2.2 m (by simpa [mansI, It.ms] using hm) m ?_ rfl
    exact (show Cl (itsL kids ++ itsL l) from fun k hk m h => by
      rw [mansI_append]
      rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ (cl_itsL _ k hk m h)
      · exact List.mem_append_right _ (cl_itsL _ k hk m h)) k hk m h
  | @kids iid' ms' kids l iid ms h ih =>
    intro hn m hm k hk h'
    simp only [itsL] at hn hk
    have hk : .lv k ∈ itsL kids ++ itsL l := by simpa using hk
    rw [mansI_append, mansI_append] at hn
    have hn := (List.nodup_append.mp hn).2.1
    rcases List.mem_append.mp hk with hk | hk
    · exact ih (List.nodup_append.mp hn).1 m hm k hk h'
    · exact (List.nodup_append.mp hn).2.2 m (mem_mansI.mpr ⟨iid, ms, shn_man h, hm⟩) m (cl_itsL _ k hk m h') rfl
  | @rest i l iid ms h ih =>
    intro hn m hm k hk h'
    rw [itsL_cons] at hn hk
    rw [mansI_append] at hn
    rcases List.mem_append.mp hk with hk | hk
    · exact (List.nodup_append.mp hn).2.2 m (cl_itsL _ k hk m h') m (mem_mansI.mpr ⟨iid, ms, shn_man h, hm⟩) rfl
    · exact ih (List.nodup_append.mp hn).2.1 m hm k hk h'
  | @unit sc us l k0 g kids iid ms hu h ih =>
    intro hn m hm k hk h'
    simp only [itsL] at hn hk
    obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
    have hin : m ∈ mansI (itsL kids) := mem_mansI.mpr ⟨iid, ms, shn_man h, hm⟩
    rw [Pkg13Transitions03.itsU_append, Pkg13Transitions03.itsU_cons] at hn hk
    have e : itsU [IUnit.mk k0 .on g kids] = itsL kids := by simp [itsU, lvI]
    rw [e] at hn hk
    simp only [mansI_append] at hn
    have h1 := (List.nodup_append.mp hn)
    have h2 := (List.nodup_append.mp h1.1)
    have h3 := (List.nodup_append.mp h2.2.1)
    rcases List.mem_append.mp hk with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact h2.2.2 m (cl_itsU _ k hk m h') m (List.mem_append_left _ hin) rfl
      · rcases List.mem_append.mp hk with hk | hk
        · exact ih h3.1 m hm k hk h'
        · exact h3.2.2 m hin m (cl_itsU _ k hk m h') rfl
    · exact h1.2.2 m (List.mem_append_right _ (List.mem_append_left _ hin)) m (cl_itsL _ k hk m h') rfl

/-- The transitions of an element that is shown are not being removed. -/
theorem shown_not_removing {S : St F} (h : Reach C S) {iid : Nat} {ms : List Nat} (hs : Shn S.u.tree iid ms) {m : Nat} (hm : m ∈ ms) :
    m ∈ mansI (itsL S.u.tree) ∧ ¬ Removing S m :=
  ⟨mem_mansI.mpr ⟨iid, ms, shn_man hs, hm⟩, fun ⟨kids, hk, h1⟩ => shn_lv hs (reach_rest h).ti.1 m hm kids hk (tOfL_sub _ _ _ _ h1)⟩

end SvelteRender.Pkg13Transitions07
