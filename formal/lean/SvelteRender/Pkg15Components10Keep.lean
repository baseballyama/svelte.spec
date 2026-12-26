/-
  Annex D.6 (SvelteRender), work package 15-components-10: what the operations of the transition machine
  (`MotionUnits.lean`) add and keep.

  * `Adds S S' a`: the step requests exactly the runs `a` (element, manager, direction, removal that it reports to) and
    changes no manager, element, variable or number of removals. `transitionIn` requests the intro of an `in:` or `transition:`
    directive, `transitionOut` the outro of an `out:` or `transition:` directive, and nothing else requests a run.
  * `Keeps S S'`: a longer step only adds instances, managers and runs, and its new runs do not report to an old removal.
-/
import SvelteRender.Pkg15Components10
import SvelteRender.MotionLiveReach


set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- What identifies a run: element, manager, direction (`true`: an intro) and the removal that it reports to. -/
abbrev Sig := Nat × Option Nat × Bool × Option Nat

/-- The identity of a run. -/
def sig (x : URun F) : Sig := (x.el, x.mgr, x.intro, x.pend)

/-- The runs requested so far. -/
def sigs (S : UState F) : List Sig := S.runs.map sig

/-- The transition managers created so far, with their element and directive. -/
def tags (S : UState F) : List (Nat × UDir) := S.mgrs.map fun x => (x.el, x.dir)

/-- The elements that have been destroyed, in this order: the entries of the log for their teardowns. -/
def tds (S : UState F) : List Nat := S.log.filterMap (fun e => match e with
  | (i, _, .teardown _) => some i
  | _ => none)

/-- The step requests exactly the runs `a` and keeps everything else that is listed. -/
structure Adds (S S' : UState F) (a : List Sig) : Prop where
  runs : sigs S' = sigs S ++ a
  mgrs : tags S' = tags S
  info : S'.info = S.info
  fl : S'.failed = S.failed
  env : S'.env = S.env
  ie : S'.ie = S.ie
  els : S'.els = S.els
  tds : tds S' = tds S
  dec : Dec S.pends S'.pends

theorem Adds.refl (S : UState F) : Adds S S [] := ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩

theorem Adds.trans {A B D : UState F} {a b : List Sig} (h1 : Adds A B a) (h2 : Adds B D b) : Adds A D (a ++ b) :=
  ⟨by rw [h2.runs, h1.runs, List.append_assoc], h2.mgrs.trans h1.mgrs, h2.info.trans h1.info, h2.fl.trans h1.fl,
    h2.env.trans h1.env, h2.ie.trans h1.ie, h2.els.trans h1.els, h2.tds.trans h1.tds, h1.dec.trans h2.dec⟩

theorem Adds.q {A B D : UState F} {b : List Sig} (h1 : Adds A B []) (h2 : Adds B D b) : Adds A D b := h1.trans h2

theorem Adds.eq {S S' : UState F} (h1 : S'.runs = S.runs := by rfl) (h2 : S'.mgrs = S.mgrs := by rfl)
    (h3 : S'.info = S.info := by rfl) (h4 : S'.failed = S.failed := by rfl) (h5 : S'.env = S.env := by rfl)
    (h6 : S'.ie = S.ie := by rfl) (h7 : S'.els = S.els := by rfl) (h8 : Pkg15Components10.tds S' = Pkg15Components10.tds S := by rfl)
    (h9 : S'.pends = S.pends := by rfl) : Adds S S' [] :=
  ⟨by simp [sigs, h1], by unfold tags; rw [h2], h3, h4, h5, h6, h7, h8, .of_eq h9⟩

theorem map_modify_keep {A B : Type} (g : A → B) (f : A → A) (h : ∀ x, g (f x) = g x) :
    ∀ (l : List A) (i : Nat), (l.modify i f).map g = l.map g
  | [], i => by cases i <;> rfl
  | a :: l, 0 => by simp [h]
  | a :: l, i + 1 => by simp [map_modify_keep g f h l i]

theorem Adds.setRun (S : UState F) (r : Nat) (f : URun F → URun F) (h : ∀ x, sig (f x) = sig x) :
    Adds S (S.setRun r f) [] :=
  ⟨by simp only [sigs, UState.setRun, map_modify_keep sig f h, List.append_nil], rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩

theorem Adds.setMgr (S : UState F) (m : Nat) (f : UMgr → UMgr) (h : ∀ x, ((f x).el, (f x).dir) = (x.el, x.dir)) :
    Adds S (S.setMgr m f) [] :=
  ⟨by simp [sigs, UState.setMgr], by
    simp only [tags, UState.setMgr, map_modify_keep (fun x : UMgr => (x.el, x.dir)) f h], rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩

theorem Adds.log (S : UState F) (el : Nat) (e : ULog F) (h : ∀ v, e ≠ .teardown v) : Adds S (S.addLog el e) [] :=
  .eq (h8 := by
    unfold Pkg15Components10.tds UState.addLog
    rw [List.filterMap_append]
    cases e <;> first | exact absurd rfl (h _) | simp)

theorem Adds.abortRun (S : UState F) (r : Nat) : Adds S (abortRun S r) [] := .setRun _ _ _ (by intro _; rfl)

theorem Adds.abortOpt (S : UState F) : ∀ o, Adds S (abortOpt S o) []
  | none => .refl S
  | some r => .abortRun S r

theorem Adds.decr (S : UState F) (p : Nat) : Adds S (decr S p) [] := by
  have hd := Dec.cl S p
  revert hd
  unfold MotionU.decr
  split
  · split
    · split <;> exact fun hd => ⟨by simp [sigs, UState.setPend], rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd⟩
    · exact fun _ => .refl S
  · exact fun _ => .refl S

theorem Adds.ite {S A B : UState F} {p : Prop} [Decidable p] {a : List Sig} (h1 : Adds S A a) (h2 : Adds S B a) :
    Adds S (if p then A else B) a := by
  split
  · exact h1
  · exact h2

variable (C : UCtx F)

theorem Adds.finishRun (S : UState F) (r : Nat) : Adds S (finishRun C S r) [] := by
  unfold MotionU.finishRun
  split
  · exact .refl S
  · rename_i x _
    dsimp only
    have h1 : Adds S (S.setRun r fun x => { x with phase := .fin }) [] := .setRun _ _ _ (by intro _; rfl)
    have h2 : Adds S (if (C.cfg x.cfg).tick then
        (S.setRun r fun x => { x with phase := .fin }).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r fun x => { x with phase := .fin }) [] :=
      .ite (h1.q (.log _ _ _ (by intro v h; cases h))) h1
    generalize (if (C.cfg x.cfg).tick then
        (S.setRun r fun x => { x with phase := .fin }).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r fun x => { x with phase := .fin }) = S2 at h2 ⊢
    split
    · exact h2
    · split
      · exact h2.q ((Adds.abortRun S2 r).q .eq)
      · split
        · refine (h2.q (Adds.log S2 x.el (.event "introend") (by intro v h; cases h))).q ?_
          refine Adds.q ?_ (.setMgr _ _ _ (by intro _; rfl))
          split
          · exact .abortOpt _ _
          · exact .refl _
        · refine (h2.q (Adds.log S2 x.el (.event "outroend") (by intro v h; cases h))).q ?_
          split
          · exact .decr _ _
          · exact .refl _

theorem Adds.startRun (S : UState F) (r : Nat) : Adds S (startRun C S r) [] := by
  unfold MotionU.startRun
  split
  · exact .refl S
  · rename_i x _
    dsimp only
    have h1 : Adds S { S with starts := S.starts ++ [(x.el, S.now)] } [] := .eq
    have h2 : Adds S (if x.mgr.isSome then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog
        x.el (.event (if x.intro then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) [] :=
      .ite (h1.q (.log _ _ _ (by intro v h; cases h))) h1
    generalize (if x.mgr.isSome then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog
        x.el (.event (if x.intro then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = S2 at h2 ⊢
    refine (h2.q (Adds.abortOpt S2 x.cp)).q (Adds.ite ?_ ?_)
    · exact Adds.q (.setRun _ r _ (by intro _; rfl)) (.finishRun C _ r)
    · exact .setRun _ _ _ (by intro _; rfl)

theorem Adds.getConfig (S : UState F) (m : Nat) : Adds S (getConfig C S m).1 [] := by
  unfold MotionU.getConfig
  split
  · exact .refl S
  · split
    · exact .refl S
    · dsimp only
      split
      · exact .log _ _ _ (by intro v h; cases h)
      · exact (Adds.log _ _ _ (by intro v h; cases h)).q (.setMgr _ _ _ (by intro _; rfl))

/-- RunTransition requests one run. -/
theorem Adds.runTransition (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) :
    Adds S (runTransition C S el m c d i cp p).1 [(el, m, i, p)] := by
  unfold MotionU.runTransition
  dsimp only
  have h0 : Adds S (if d then S.addLog el (.deferred i) else S) [] :=
    .ite (.log _ _ _ (by intro v h; cases h)) (.refl S)
  refine h0.q ?_
  generalize (if d then S.addLog el (.deferred i) else S) = S1
  generalize hn : (URun.mk el m i c cp (Phase.wait (S1.now + (C.cfg c).delay)) true false false p) = nr
  have hs : sig nr = (el, m, i, p) := by subst hn; rfl
  have g2 : Adds S1 ({ S1 with runs := S1.runs ++ [nr] } : UState F) [(el, m, i, p)] :=
    ⟨by simp [sigs, hs], rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩
  rw [show [(el, m, i, p)] = [(el, m, i, p)] ++ ([] : List Sig) by simp]
  refine g2.trans ?_
  generalize ({ S1 with runs := S1.runs ++ [nr] } : UState F) = S2
  have h3 : ∀ S3 : UState F, Adds S2 S3 [] → ∀ (P Q : Bool),
      let R : UState F × Nat := if P = true then (MotionU.startRun C S3 S1.runs.length, S1.runs.length)
        else if Q = true then
          ((if (C.cfg c).tick then S3.addLog el (.tick 0) else S3).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (S3, S1.runs.length)
      Adds S2 R.1 [] := by
    intro S3 g P Q
    dsimp only
    split
    · exact g.q (.startRun C _ _)
    · split
      · exact g.q (Adds.q (.ite (.log _ _ _ (by intro v h; cases h)) (.refl _)) (.setRun _ _ _ (by intro _; rfl)))
      · exact g
  cases cp with
  | none => exact h3 S2 (.refl _) (C.cfg c).immediate (i && true)
  | some q =>
    exact h3 (S2.setRun q fun x => { x with active := false }) (.setRun S2 q _ (by intro _; rfl))
      (C.cfg c).immediate (i && false)

/-- No transition function throws. -/
def NoThrow : Prop := ∀ f, (C.fn f).throws = false

theorem getConfig_some {C : UCtx F} (hC : NoThrow C) (S : UState F) (m : Nat) :
    ∃ c, (getConfig C S m).2 = some c := by
  unfold MotionU.getConfig
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · dsimp only
      rw [hC]
      exact ⟨_, rfl⟩

/-- The run that TransitionIn requests for the manager `m`. -/
def inSig (T : List (Nat × UDir)) (m : Nat) : List Sig := match T[m]? with
  | some (e, d) => if d.isIn then [(e, some m, true, none)] else []
  | none => []

/-- The run that TransitionOut requests for the manager `m` and the removal `p`. -/
def outSig (p : Nat) (T : List (Nat × UDir)) (m : Nat) : List Sig := match T[m]? with
  | some (e, d) => if d.isOut then [(e, some m, false, some p)] else []
  | none => []

theorem tag_of {S : UState F} {m : Nat} {o : Option UMgr} (h : S.mgr? m = o) :
    (tags S)[m]? = o.map (fun x => (x.el, x.dir)) := by
  subst h; simp [tags, UState.mgr?]

variable {C}

/-- TransitionIn requests exactly the intro of a directive that has one. -/
theorem Adds.transitionIn (hC : NoThrow C) (S : UState F) (hf : S.failed = false) (m : Nat) :
    Adds S (transitionIn C S m) (inSig (tags S) m) := by
  unfold MotionU.transitionIn
  rw [ite_eq_right (by simp [hf])]
  split
  · rename_i h; rw [inSig, tag_of h]; exact .refl S
  · rename_i x h
    rw [inSig, tag_of h]
    simp only [Option.map]
    refine Adds.q (B := { S with inert := S.inert.filter (· != x.el) }) .eq ?_
    generalize ({ S with inert := S.inert.filter (· != x.el) } : UState F) = S1
    cases hi : x.dir.isIn with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      split
      · rename_i r _
        refine (Adds.abortRun S1 r).q ?_
        split
        · exact .ite (.log _ _ _ (by intro v h; cases h)) (.refl _)
        · exact .refl _
      · exact .refl _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h2 : Adds S1 (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) [] :=
        .ite (.abortOpt _ _) (.refl _)
      refine h2.q ?_
      generalize (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) = S2
      have h3 := Adds.getConfig C S2 m
      obtain ⟨c, hc⟩ := getConfig_some hC S2 m
      split
      · rename_i e; rw [e] at hc; cases hc
      · rename_i e; rw [e] at h3
        refine h3.q ?_
        have h4 := Adds.runTransition C (MotionU.getConfig C S2 m).1 x.el (some m)
        rw [e] at h4
        rw [show ([(x.el, some m, true, none)] : List Sig) = [(x.el, some m, true, none)] ++ [] by simp]
        exact (h4 _ _ _ _ _).trans (.setMgr _ _ _ (by intro _; rfl))

/-- TransitionOut requests exactly the outro of a directive that has one, and this reports to the removal. -/
theorem Adds.transitionOut (hC : NoThrow C) (S : UState F) (hf : S.failed = false) (m p : Nat) :
    Adds S (transitionOut C S m p) (outSig p (tags S) m) := by
  unfold MotionU.transitionOut
  rw [ite_eq_right (by simp [hf])]
  split
  · rename_i h; rw [outSig, tag_of h]; exact .refl S
  · rename_i x h
    rw [outSig, tag_of h]
    simp only [Option.map]
    cases hi : x.dir.isOut with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact (Adds.decr S p).q (.setMgr _ _ _ (by intro _; rfl))
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h1 : Adds S (if (!x.dir.isIn && x.cfg.isSome) = true then
          { ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
            reuses := S.reuses ++ [(x.el, S.now)] }
          else { S with inert := x.el :: S.inert.filter (· != x.el) }) [] := .ite .eq .eq
      refine h1.q ?_
      generalize (if (!x.dir.isIn && x.cfg.isSome) = true then
          { ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
            reuses := S.reuses ++ [(x.el, S.now)] }
          else { S with inert := x.el :: S.inert.filter (· != x.el) }) = S2
      have h3 := Adds.getConfig C S2 m
      obtain ⟨c, hc⟩ := getConfig_some hC S2 m
      split
      · rename_i e; rw [e] at hc; cases hc
      · rename_i e; rw [e] at h3
        refine h3.q ?_
        have h4 := Adds.runTransition C (MotionU.getConfig C S2 m).1 x.el (some m)
        rw [e] at h4
        rw [show ([(x.el, some m, false, some p)] : List Sig) = [(x.el, some m, false, some p)] ++ [] by simp]
        exact (h4 _ _ _ _ _).trans (.setMgr _ _ _ (by intro _; rfl))

theorem Adds.intros (hC : NoThrow C) : ∀ (ms : List Nat) (S : UState F), S.failed = false →
    Adds S (intros C S ms) (ms.flatMap (inSig (tags S)))
  | [], S, _ => .refl S
  | m :: ms, S, hf => by
    have h1 := Adds.transitionIn hC S hf m
    have h2 := Adds.intros hC ms _ (h1.fl.trans hf)
    rw [h1.mgrs] at h2
    exact h1.trans h2

theorem Adds.outs (hC : NoThrow C) (p : Nat) : ∀ (ms : List Nat) (S : UState F), S.failed = false →
    Adds S (ms.foldl (fun S m => MotionU.transitionOut C S m p) S) (ms.flatMap (outSig p (tags S)))
  | [], S, _ => .refl S
  | m :: ms, S, hf => by
    have h1 := Adds.transitionOut hC S hf m p
    have h2 := Adds.outs hC p ms _ (h1.fl.trans hf)
    rw [h1.mgrs] at h2
    exact h1.trans h2

/-! ## Longer steps -/

/-- `S'` has the instances, managers and runs of `S`, and possibly more after them; a new run does not report to a
    removal of `S`; a removal that has been cancelled stays cancelled, and one that is done stays done. -/
structure Keeps (S S' : UState F) : Prop where
  runs : ∃ a, sigs S' = sigs S ++ a ∧ ∀ x ∈ a, ∀ q, x.2.2.2 = some q → S.pends.length ≤ q ∧ q < S'.pends.length
  mgrs : tags S <+: tags S'
  info : S.info <+: S'.info
  fl : S.failed = false → S'.failed = false
  env : S'.env = S.env
  ie : S'.ie = S.ie
  pl : S.pends.length ≤ S'.pends.length
  live : ∀ p, p < S.pends.length → liveb S' p = true → liveb S p = true
  pend : ∀ p, p < S.pends.length → MotionU.pendb S' p = true → MotionU.pendb S p = true

theorem Keeps.refl (S : UState F) : Keeps S S :=
  ⟨⟨[], by simp, by simp⟩, List.prefix_refl _, List.prefix_refl _, id, rfl, rfl, Nat.le_refl _, fun _ _ h => h, fun _ _ h => h⟩

theorem Keeps.trans {A B D : UState F} (h1 : Keeps A B) (h2 : Keeps B D) : Keeps A D := by
  obtain ⟨a, ha, ha'⟩ := h1.runs
  obtain ⟨b, hb, hb'⟩ := h2.runs
  refine ⟨⟨a ++ b, by rw [hb, ha, List.append_assoc], ?_⟩, h1.mgrs.trans h2.mgrs, h1.info.trans h2.info,
    h2.fl ∘ h1.fl, h2.env.trans h1.env, h2.ie.trans h1.ie, Nat.le_trans h1.pl h2.pl,
    fun p hp h => h1.live p hp (h2.live p (Nat.lt_of_lt_of_le hp h1.pl) h),
    fun p hp h => h1.pend p hp (h2.pend p (Nat.lt_of_lt_of_le hp h1.pl) h)⟩
  intro x hx q hq
  rcases List.mem_append.mp hx with h | h
  · exact ⟨(ha' x h q hq).1, Nat.lt_of_lt_of_le (ha' x h q hq).2 h2.pl⟩
  · exact ⟨Nat.le_trans h1.pl (hb' x h q hq).1, (hb' x h q hq).2⟩

theorem Adds.keeps {S S' : UState F} {a : List Sig} (h : Adds S S' a)
    (ha : ∀ x ∈ a, ∀ q, x.2.2.2 = some q → S.pends.length ≤ q ∧ q < S'.pends.length) : Keeps S S' :=
  ⟨⟨a, h.runs, ha⟩, by rw [h.mgrs]; exact List.prefix_refl _, by rw [h.info]; exact List.prefix_refl _,
    fun hf => h.fl.trans hf, h.env, h.ie, by rw [h.dec.1]; exact Nat.le_refl _,
    fun p _ hp => by rw [Dec.live_eq h.dec] at hp; exact hp, fun p _ hp => Dec.pend_of h.dec p hp⟩

theorem Adds.keeps0 {S S' : UState F} (h : Adds S S' []) : Keeps S S' := h.keeps (by simp)

theorem inSig_pend {T : List (Nat × UDir)} {m : Nat} {x : Sig} (h : x ∈ inSig T m) : x.2.2.2 = none := by
  unfold inSig at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  · cases h

theorem outSig_pend {p : Nat} {T : List (Nat × UDir)} {m : Nat} {x : Sig} (h : x ∈ outSig p T m) : x.2.2.2 = some p := by
  unfold outSig at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  · cases h

theorem Keeps.intros (hC : NoThrow C) (S : UState F) (hf : S.failed = false) (ms : List Nat) :
    Keeps S (intros C S ms) := (Adds.intros hC ms S hf).keeps (by
  intro x hx q hq
  obtain ⟨m, _, h⟩ := List.mem_flatMap.mp hx
  rw [inSig_pend h] at hq; cases hq)

theorem Keeps.newEl (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) : Keeps S (newEl S id path td).1 :=
  ⟨⟨[], by simp [sigs, MotionU.newEl], by simp⟩, List.prefix_refl _, List.prefix_append _ _, fun h => h, rfl, rfl, Nat.le_refl _, fun _ _ h => h, fun _ _ h => h⟩

theorem Keeps.newMgrs (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    Keeps S (newMgrs S iid dirs inn).1 :=
  ⟨⟨[], by simp [sigs, MotionU.newMgrs], by simp⟩, by
    show tags S <+: (S.mgrs ++ _).map _
    rw [List.map_append]; exact List.prefix_append _ _, List.prefix_refl _, id, rfl, rfl, Nat.le_refl _, fun _ _ h => h, fun _ _ h => h⟩

theorem Keeps.setDead (S : UState F) (p : Nat) : Keeps S (S.setPend p (fun x => { x with live := false })) := by
  have hp : ∀ q, (S.setPend p (fun x => { x with live := false })).pends[q]? =
      if p = q then (S.pends[q]?).map (fun x => { x with live := false }) else S.pends[q]? := by
    intro q
    simp only [UState.setPend, List.getElem?_modify]
    split <;> simp
  refine ⟨⟨[], by simp [sigs, UState.setPend], by simp⟩, List.prefix_refl _, List.prefix_refl _, id, rfl, rfl,
    by simp [UState.setPend], fun q _ hl => ?_, fun q _ hl => ?_⟩
  · unfold liveb at hl ⊢
    rw [hp] at hl
    by_cases e : p = q
    · rw [ite_eq_left e] at hl
      cases hx : S.pends[q]? with
      | none => rw [hx] at hl; exact hl
      | some x => rw [hx] at hl; simp at hl
    · rw [ite_eq_right e] at hl; exact hl
  · unfold MotionU.pendb at hl ⊢
    rw [hp] at hl
    by_cases e : p = q
    · rw [ite_eq_left e] at hl
      cases hx : S.pends[q]? with
      | none => rw [hx] at hl; exact hl
      | some x => rw [hx] at hl; simp at hl
    · rw [ite_eq_right e] at hl; exact hl

/-- PauseTransitions starts a new removal, and requests the outros of TransitionsOf the unit that have one. -/
theorem pause_adds (hC : NoThrow C) (S : UState F) (hf : S.failed = false) (g : Option Nat) (k : Val) (st : USt)
    (g0 : Option Nat) (kids : List INode) :
    sigs (pauseUnit C S g (.mk k st g0 kids)).1 =
        sigs S ++ (tOfL S true kids).flatMap (outSig S.pends.length (tags S)) ∧
      Keeps S (pauseUnit C S g (.mk k st g0 kids)).1 ∧
      (pauseUnit C S g (.mk k st g0 kids)).1.els = S.els ∧ tds (pauseUnit C S g (.mk k st g0 kids)).1 = tds S ∧
      (pauseUnit C S g (.mk k st g0 kids)).1.info = S.info := by
  let S1 : UState F := { S with pends := S.pends ++
      [⟨(tOfL S true kids).length, true, (tOfL S true kids).isEmpty, S.view⟩] }
  have h := Adds.outs hC S.pends.length (tOfL S true kids) S1 hf
  have h1 : Keeps S S1 := ⟨⟨[], by simp [sigs, S1], by simp⟩, List.prefix_refl _, List.prefix_refl _, id, rfl, rfl,
    by simp [S1], fun p hp hl => by
      simpa [liveb, S1, List.getElem?_append_left hp] using hl, fun p hp hl => by
      simpa [MotionU.pendb, S1, List.getElem?_append_left hp] using hl⟩
  refine ⟨h.runs, ?_, h.els, h.tds, h.info⟩
  obtain ⟨⟨a, ha, _⟩, x2, x3, x4, x5, x6, x7, x8, x9⟩ := h1
  have hd := h.dec
  refine ⟨⟨_, h.runs, ?_⟩, by rw [pauseUnit_fst, h.mgrs]; exact x2, by rw [pauseUnit_fst, h.info]; exact x3,
    fun hf => h.fl.trans hf, h.env, h.ie, ?_, ?_, ?_⟩
  · intro x hx q hq
    obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hx
    rw [outSig_pend hm] at hq; cases hq
    exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_eq (by simp [S1]) hd.1.symm⟩
  · have := hd.1
    rw [pauseUnit_fst]
    exact Nat.le_trans x7 (Nat.le_of_eq this.symm)
  · intro p hp hl
    rw [pauseUnit_fst, Dec.live_eq hd] at hl
    exact x8 p hp hl
  · intro p hp hl
    rw [pauseUnit_fst] at hl
    exact x9 p hp (Dec.pend_of hd p hl)

theorem resume_adds (hC : NoThrow C) (S : UState F) (hf : S.failed = false) : ∀ u : IUnit,
    Keeps S (resumeUnit C S u).1 ∧ (resumeUnit C S u).1.els = S.els ∧ tds (resumeUnit C S u).1 = tds S ∧
      (resumeUnit C S u).1.info = S.info
  | .mk k (.leaving p) g kids => by
    let S1 : UState F := S.setPend p (fun x => { x with live := false })
    have h := Adds.intros hC (tOfL S1 true kids) S1 hf
    have h1 : Keeps S S1 := .setDead S p
    exact ⟨h1.trans (Keeps.intros hC S1 hf _), h.els, h.tds, h.info⟩
  | .mk _ .on _ _ => ⟨.refl S, rfl, rfl, rfl⟩

/-! ## Destruction -/

/-- The destruction of an element keeps the records, takes the element out of the document and runs its teardown. -/
theorem destroyEl_spec (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    Keeps S (destroyEl S v iid ms) ∧ (destroyEl S v iid ms).info = S.info ∧
      (destroyEl S v iid ms).pends = S.pends ∧
      (destroyEl S v iid ms).els = S.els.filter (· != iid) ∧
      tds (destroyEl S v iid ms) = tds S ++ (if (infoOf S iid).2.2.isSome then [iid] else []) := by
  have hp := Live.destroyEl_pends S v iid ms
  rw [destroyEl_eq] at hp ⊢
  have h1 : ∀ (ms : List Nat) (S : UState F), Adds S (ms.foldl (fun S m =>
      (match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S).setMgr m (fun x => { x with alive := false })) S) [] := by
    intro ms
    induction ms with
    | nil => exact fun S => .refl S
    | cons m ms ih =>
      intro S
      refine Adds.q ?_ (ih _)
      refine Adds.q ?_ (.setMgr _ _ _ (by intro _; rfl))
      split
      · exact (Adds.abortOpt _ _).q (.abortOpt _ _)
      · exact .refl _
  have h1 := h1 ms S
  dsimp only at hp ⊢
  generalize (ms.foldl _ S) = S1 at h1 hp ⊢
  have h2 : Adds S1 (dAnim S1 iid) [] := by
    unfold dAnim
    split
    · exact (Adds.abortRun S1 _).q .eq
    · exact .refl _
  have h3 := h1.q h2
  generalize dAnim S1 iid = S2 at h3 hp ⊢
  have hi : infoOf S2 iid = infoOf S iid := by unfold infoOf; rw [h3.info]
  unfold dTd dRec at hp ⊢
  rw [hi] at hp ⊢
  have key : ∀ S3 : UState F, S3.runs = S2.runs → S3.mgrs = S2.mgrs → S3.info = S2.info → S3.failed = S2.failed →
      S3.env = S2.env → S3.ie = S2.ie → S3.pends = S2.pends → Keeps S S3 := by
    intro S3 e1 e2 e3 e4 e5 e6 e7
    refine ⟨⟨[], by rw [← h3.runs]; unfold sigs; rw [e1], by simp⟩, ?_, ?_, fun hf => e4.trans (h3.fl.trans hf),
      e5.trans h3.env, e6.trans h3.ie, ?_, ?_, ?_⟩
    · have : tags S3 = tags S2 := by unfold tags; rw [e2]
      rw [this, h3.mgrs]; exact List.prefix_refl _
    · rw [e3, h3.info]; exact List.prefix_refl _
    · rw [e7, h3.dec.1]; exact Nat.le_refl _
    · intro p _ h
      rw [← Dec.live_eq h3.dec]
      unfold liveb at h ⊢; rw [e7] at h; exact h
    · intro p _ h
      refine Dec.pend_of h3.dec p ?_
      unfold MotionU.pendb at h ⊢; rw [e7] at h; exact h
  cases hw : (infoOf S iid).2.2 with
  | none =>
    rw [hw] at hp
    exact ⟨key _ rfl rfl rfl rfl rfl rfl rfl, h3.info, hp, by rw [← h3.els], by simpa [tds] using h3.tds⟩
  | some w =>
    rw [hw] at hp
    refine ⟨key _ rfl rfl rfl rfl rfl rfl rfl, h3.info, hp, by rw [← h3.els]; rfl, ?_⟩
    have := h3.tds
    simp only [tds, UState.addLog, List.filterMap_append, Option.isSome_some, ↓reduceIte] at this ⊢
    rw [this]; simp

mutual
theorem Keeps.destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), Keeps S (destroyL S v ns)
  | [], S => by unfold MotionU.destroyL; exact .refl S
  | .el iid ms kids :: rest, S => by
    unfold MotionU.destroyL
    exact ((destroyEl_spec S v iid ms).1.trans (Keeps.destroyL v kids _)).trans (Keeps.destroyL v rest _)
  | .slot _ us :: rest, S => by
    unfold MotionU.destroyL
    exact (Keeps.destroyU v us S).trans (Keeps.destroyL v rest _)
theorem Keeps.destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), Keeps S (destroyU S v us)
  | [], S => by unfold MotionU.destroyU; exact .refl S
  | .mk _ st _ kids :: rest, S => by
    unfold MotionU.destroyU
    dsimp only
    refine Keeps.trans ?_ ((Keeps.destroyL v kids _).trans (Keeps.destroyU v rest _))
    split
    · exact .setDead _ _
    · exact .refl _
end

mutual
theorem Keeps.sweepL : ∀ (ns : List INode) (S : UState F), Keeps S (sweepL S ns).1
  | [], S => by unfold MotionU.sweepL; exact .refl S
  | .el _ _ kids :: rest, S => by simp only [MotionU.sweepL]; exact (Keeps.sweepL kids S).trans (Keeps.sweepL rest _)
  | .slot _ us :: rest, S => by simp only [MotionU.sweepL]; exact (Keeps.sweepU us us S).trans (Keeps.sweepL rest _)
theorem Keeps.sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), Keeps S (sweepU S all us).1
  | [], S => by unfold MotionU.sweepU; exact .refl S
  | .mk k st g kids :: rest, S => by
    simp only [MotionU.sweepU]
    split
    · exact (Keeps.destroyL _ kids S).trans (Keeps.sweepU all rest _)
    · exact (Keeps.sweepL kids S).trans (Keeps.sweepU all rest _)
end

theorem Keeps.sweep (S : UState F) : Keeps S (sweep S) := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := Keeps.sweepL S.tree S
  exact ⟨a, b, c, d, e, f, g, h, i⟩

end SvelteRender.Pkg15Components10
