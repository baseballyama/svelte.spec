/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the machine keeps the sources that
  CreateSource will create fresh, so the hypotheses of the theorems about Get and Set of proxies
  that concern the next source hold in every state of the extended system that programs of the
  model reach.

  `PReach` restricts `SReach` (Theorem S) to the steps that a program of the model performs: no
  write by the machine of an arbitrary source (a Set of the runtime is a step of a proxy program,
  in an effect or at the top level), effects whose functions are reactions whose bodies keep the
  memory fresh (`FreshOp`, proved for every internal method in `StateExtFresh.lean`), and no
  teardown (the reactions of this model return none). In every such state the memory cell holds a
  memory that is fresh for the values of the machine (`preach_fresh`), so each run of a reaction
  and each program at the top level starts from a fresh memory (`run_fresh`), and
  `pget_missing_fresh` applies to the reads of the reactions on the machine
  (`react_missing_dep`).

  Clause references: sec-createsource, sec-updatereaction, sec-runeffect, sec-flushbatch,
  sec-destroyeffect, sec-createeffect, sec-reactivity-agent-state, sec-stateproxyget,
  state.proxy.get-missing.
-/
import SvelteReactivity.StateExtFresh

namespace SvelteReactivity.StateExt

open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### A property of the values of the sources that only the runs of effects can break -/

section generic
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- `J` holds of the values of the sources and no effect has a teardown (sec-createsource). -/
def SrcOk (J : (Nat → V) → Prop) (st : St V) : Prop := J st.src.val ∧ ∀ e, st.td e = none

theorem SrcOk.congr {J : (Nat → V) → Prop} {st st' : St V} (h : SrcOk J st)
    (hs : st'.src = st.src) (ht : st'.td = st.td) : SrcOk J st' :=
  ⟨by rw [hs]; exact h.1, fun e => by rw [ht]; exact h.2 e⟩

theorem selfInval_src (e : Nat) : ∀ (ws : List Nat) (st : St V), (selfInval e ws st).src = st.src
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).src = st.src
    rw [selfInval_src e ws]
    unfold siStep
    split
    · rfl
    · split <;> rfl

theorem recheck_src (e : Nat) (st : St V) : (recheck e st).src = st.src := by
  unfold recheck; split <;> rfl

theorem selfInvalIf_src (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    (selfInvalIf e acc ws st).src = st.src := by
  unfold selfInvalIf; split
  · exact selfInval_src e ws st
  · rfl

theorem runEff_src (e : Nat) (st : St V) :
    (runEff g e st).src = (execEff g e (g.eff e) [] [] (runStart e st)).1.src := by
  unfold runEff
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r
  dsimp only
  split
  · rfl
  · show (recheck e (selfInvalIf e _ _ (commitEff g e _ _))).src = _
    rw [recheck_src, selfInvalIf_src]; rfl

theorem runEff_td (e : Nat) (st : St V) : (runEff g e st).td = st.td :=
  congrArg (fun x => x.2.2.2.2.1) (runEff_life g e st)

variable {J : (Nat → V) → Prop}
  (hT : ∀ e deps, g.teardown e deps = none)
  (hR : ∀ e st, SrcOk J st → J (runEff g e st).src.val)
include hT hR

theorem ok_runEff (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (runEff g e st) :=
  ⟨hR e st h, fun x => by rw [runEff_td]; exact h.2 x⟩

omit hR in
theorem runTeardown_none (d : Bool) (e : Nat) (st : St V) (h : st.td e = none) :
    runTeardown g d e st = st := by
  unfold runTeardown; rw [h]

omit hR in
theorem ok_destroyTail (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (destroyTail g e st) := by
  unfold destroyTail runTeardown
  dsimp only
  rw [h.2 e]
  exact h.congr rfl rfl

omit hR in
theorem ok_destroy : ∀ (n e : Nat) (st : St V), g.nEff - e = n → SrcOk J st →
    SrcOk J (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [destroy_eq]
  refine ok_destroyTail g hT e _ ?_
  unfold destroyKids
  exact foldl_induct (I := SrcOk J) _ _ h (by
    intro b c hc hb
    dsimp only
    split
    · have := ((mem_children g).mp hc)
      exact ih (g.nEff - c) (by omega) c b rfl hb
    · exact hb)

omit hR in
theorem ok_destroyKids (P : Nat → Bool) (e : Nat) (st : St V) (h : SrcOk J st) :
    SrcOk J (destroyKids g P e st) := by
  unfold destroyKids
  exact foldl_induct (I := SrcOk J) _ _ h (by
    intro b c _ hb
    split
    · exact ok_destroy g hT _ c b rfl hb
    · exact hb)

omit hT hR in
theorem ok_fresh (c : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (fresh c st) := by
  refine ⟨h.1, fun x => ?_⟩
  simp only [fresh]
  by_cases hx : x = c
  · subst hx; simp
  · rw [fset_ne _ _ hx]; exact h.2 x

theorem ok_runBody (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (runBody g e st) := by
  unfold runBody
  dsimp only
  have h1 := ok_destroyKids g hT (destroyable g e) e st h
  rw [runTeardown_none g hT false e _ (h1.2 e)]
  have h3 := ok_runEff g hT hR e _ h1
  refine ⟨h3.1, fun x => ?_⟩
  simp only
  by_cases hx : x = e
  · subst hx; simp only [fset_same]; split
    · rfl
    · exact hT _ _
  · rw [fset_ne _ _ hx]; exact h3.2 x

omit hR in
theorem ok_boundaryUp : ∀ (a : Nat) (st : St V), SrcOk J st → SrcOk J (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st h
  unfold boundaryUp
  split
  · split
    · exact ok_destroyKids g hT _ a _ (h.congr rfl rfl)
    · exact h
  · split
    · exact h
    · split
      · split
        · exact h
        · exact ih _ (by assumption) st h
      · exact h

omit hR in
theorem ok_invokeBoundary (a : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact h.congr rfl rfl
  · exact ok_boundaryUp g hT a st h

omit hR in
theorem ok_handleError (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (handleError g e st) := by
  unfold handleError
  split
  · have d := ok_destroy g hT _ e { st with exc := false } rfl (h.congr rfl rfl)
    dsimp only
    split
    · exact d.congr rfl rfl
    · exact ok_invokeBoundary g hT _ _ (d.congr rfl rfl)
  · exact ok_invokeBoundary g hT e st h

theorem ok_runEffect : ∀ (n e : Nat) (st : St V), g.nEff - e = n → SrcOk J st →
    SrcOk J (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [runEffect_eq]
  split
  · exact h
  · have b := ok_runBody g hT hR e st h
    split
    · exact ok_handleError g hT e _ b
    · exact foldl_induct (I := SrcOk J) _ _ b (by
        intro a c hc ha
        obtain ⟨hcn, hec, _⟩ := (mem_children g).mp hc
        split
        · unfold createStep
          split
          · split
            · exact (ok_fresh c a ha).congr rfl rfl
            · exact ih (g.nEff - c) (by omega) c _ rfl (ok_fresh c a ha)
          · exact ha
        · exact ha)

omit hT hR in
theorem isDirtyEff_src (st : St V) (e : Nat) : (isDirtyEff g st e).2.src = st.src := by
  unfold isDirtyEff
  split
  · rfl
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

omit hT hR in
theorem isDirtyEff_td (st : St V) (e : Nat) : (isDirtyEff g st e).2.td = st.td :=
  congrArg (fun x => x.2.2.2.2.1) (isDirtyEff_life g st e)

theorem ok_visit (st : St V) (e : Nat) (h : SrcOk J st) : SrcOk J (visit g st e) := by
  unfold visit
  split
  · exact h
  · split
    · have h1 : SrcOk J (isDirtyEff g st e).2 := h.congr (isDirtyEff_src g st e) (isDirtyEff_td g st e)
      dsimp only
      split
      · exact ok_runEffect g hT hR _ e _ rfl h1
      · exact h1
    · exact h

theorem ok_visits (l : List Nat) (st : St V) (h : SrcOk J st) : SrcOk J (l.foldl (visit g) st) :=
  foldl_induct (I := SrcOk J) _ _ h (fun b e _ hb => ok_visit g hT hR b e hb)

theorem ok_step (st : St V) (h : SrcOk J st) : SrcOk J (step g st) := by
  unfold step
  have h1 : SrcOk J (pass g st) := ok_visits g hT hR _ _ (h.congr rfl rfl)
  dsimp only
  split
  · exact h1
  · split
    · exact h1.congr rfl rfl
    · unfold commit
      dsimp only
      exact (ok_visits g hT hR (userRun g (pass g st)) { pass g st with prev := fun _ => none }
        (h1.congr rfl rfl)).congr rfl rfl

theorem ok_flushOk (n : Nat) (st st' : St V) (h : SrcOk J st) (hf : flush g n st = .ok st') :
    SrcOk J st' :=
  (flush_ok_props g (SrcOk J) (ok_step g hT hR) (fun s _ _ _ hs => hs.congr rfl rfl) n st st'
    (h.congr rfl rfl) hf).1

theorem ok_flushDepth (n : Nat) (st st' : St V) (h : SrcOk J st)
    (hf : flush g n st = .depthExceeded st') : SrcOk J st' :=
  flush_depth_props g (SrcOk J) (ok_step g hT hR) (SrcOk J) (fun s hs => hs.congr rfl rfl)
    (fun s _ _ _ hs => hs.congr rfl rfl) n st st' (h.congr rfl rfl) hf

theorem ok_flushError (n : Nat) (st st' : St V) (h : SrcOk J st)
    (hf : flush g n st = .error st') : SrcOk J st' :=
  flush_error_props g (SrcOk J) (ok_step g hT hR) (SrcOk J) (fun s hs => hs.congr rfl rfl)
    (fun s _ _ _ hs => hs.congr rfl rfl) n st st' (h.congr rfl rfl) hf

omit hR in
theorem ok_destroyTop (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (destroyTop g e st) := by
  unfold destroyTop
  split
  · exact h
  · exact ok_destroy g hT _ e st rfl h

omit hT hR in
theorem ok_createTop (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (createTop g e st) := by
  unfold createTop
  split
  · exact (ok_fresh e st h).congr rfl rfl
  · exact h

omit hT hR in
theorem ok_pause (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (pause g e st) := by
  unfold pause
  split
  · exact h
  · obtain ⟨I, h1, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
    rw [h1]; exact h.congr rfl rfl

omit hT hR in
theorem ok_resumeRec (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n → SrcOk J st →
    SrcOk J (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [resumeRec_eq]
  split
  · exact h
  · refine foldl_induct (I := SrcOk J) _ _ ?_ ?_
    · split
      · split
        · exact h.congr rfl rfl
        · exact h.congr rfl rfl
      · exact h
    · intro a c hc h1
      have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl h1

omit hT hR in
theorem ok_resume (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (resume g e st) :=
  ok_resumeRec g e _ e _ rfl (h.congr rfl rfl)

omit hT hR in
theorem ok_suspend (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (suspend g e st) := by
  unfold suspend
  split
  · exact h
  · rw [h.2 e]; exact h

theorem ok_resumeOwned (e : Nat) (st : St V) (h : SrcOk J st) : SrcOk J (resumeOwned g e st) := by
  unfold resumeOwned
  split
  · exact (ok_runEffect g hT hR _ e st rfl h).congr rfl rfl
  · exact h

end generic

/-! ### The memory cell stays a fresh memory -/

variable {P : Type} [DecidableEq P]

/-- The memory cell holds a memory that is fresh for the values of the sources (sec-createsource). -/
def CellFresh (σ : Nat → SV P) : Prop := ∃ h, σ cell = .mem h ∧ Fresh h σ

/-- The graphs of the extended system that programs of the model build: every effect is a
  reaction whose body keeps the memory fresh (`FreshOp`, which `StateExtFresh.lean` proves for
  every internal method, given `EnvFresh`), no effect has a teardown, and the [[Equals]] of the
  memory cell is identity on memories (`svEq`, `svEq_mem`) (sec-updatereaction). -/
structure PGraph (g : Graph (SV P)) : Prop where
  eff : ∀ e, ∃ k body, g.eff e = react k body ∧ FreshOp body
  teardown : ∀ e deps, g.teardown e deps = none
  cell : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v

/-- The [[Equals]] of the sources (`svEq`) is identity on memories. -/
theorem svEq_mem (O : POracle P) (v : H P) (w : SV P) (h : svEq O (.mem v) w = true) : w = .mem v := by
  cases w with
  | mem x => simp [svEq] at h; rw [h]
  | _ => simp [svEq] at h

/-- The start and the end of a run keep freshness (no owned source yet). -/
theorem Fresh.startRun {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) (k : RK) : Fresh (startRun k h) σ :=
  ⟨hf.unset, hf.inits, fun s hs => absurd hs List.not_mem_nil, hf.pos⟩

theorem Fresh.endRun {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) : Fresh (endRun h) σ :=
  ⟨hf.unset, hf.inits, fun s hs => absurd hs List.not_mem_nil, hf.pos⟩

/-- The end of a run (`finish`): the memory is written back to the memory cell. -/
theorem cellFresh_finish (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (σ : Nat → SV P) (h' : H P) (hf : Fresh h' σ) :
    CellFresh (if g.srcEquals cell (.mem (endRun h')) (σ cell) = true then σ
      else fset σ cell (.mem (endRun h'))) := by
  have hfe := hf.endRun
  split
  · rename_i he
    exact ⟨endRun h', hc _ _ he, hfe⟩
  · refine ⟨endRun h', by simp, ⟨fun s hs => ?_, hfe.inits, hfe.owned, hfe.pos⟩⟩
    have : s ≠ cell := by have := hfe.pos; unfold cell; omega
    rw [fset_ne _ _ this]; exact hfe.unset s hs

/-- **A run of a reaction keeps the memory cell fresh** (sec-updatereaction). -/
theorem cellFresh_runEff (g : Graph (SV P)) (hg : PGraph g) (e : Nat) (st : St (SV P))
    (h : CellFresh st.src.val) : CellFresh (runEff g e st).src.val := by
  obtain ⟨k, body, hge, hb⟩ := hg.eff e
  obtain ⟨h0, hm, hf⟩ := h
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, h3, _⟩ := execEff_toEff g e finish (body (startRun k h0)) [] []
    { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  have hf' := hb g.srcEquals (runStart e st).src.val (startRun k h0) (hf.startRun k)
  have hs : st'.src.val = ((body (startRun k h0)).exec g.srcEquals (runStart e st).src.val).2.2 := h3
  generalize (body (startRun k h0)).exec g.srcEquals (runStart e st).src.val = r at hs hf' ⊢
  obtain ⟨res, acts, σ1⟩ := r
  cases res with
  | ok a h' =>
    simp only [finish, execEff]
    rw [set_src_val_eq, hs]
    exact cellFresh_finish g hg.cell σ1 h' hf'
  | err x h' =>
    simp only [finish, execEff]
    rw [set_src_val_eq, hs]
    exact cellFresh_finish g hg.cell σ1 h' hf'

/-- A program at the top level, from a state whose sources are `σ`: its reads see the values of
  the sources and its writes are Set, so it ends with the values of its run (`Prg.exec`). -/
theorem topRun_toEff {α : Type} (g : Graph (SV P)) (fin : α → Eff (SV P)) :
    ∀ (p : Prg (SV P) α) (st : St (SV P)), ∃ st', topRun g (p.toEff fin) st =
      topRun g (fin (p.exec g.srcEquals st.src.val).1) st' ∧
      st'.src.val = (p.exec g.srcEquals st.src.val).2.2 ∧ st'.td = st.td
  | .ret a, st => ⟨st, rfl, rfl, rfl⟩
  | .get s k, st => by
    obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g fin (k (st.src.val s))
      { st with ds := (get g st.src (.src s) st.ds).1 }
    exact ⟨st', h1, h2, h3⟩
  | .peek s k, st => by
    obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g fin (k (st.src.val s))
      { st with ds := (get g st.src (.src s) st.ds).1 }
    exact ⟨st', h1, h2, h3⟩
  | .set s v k, st => by
    obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g fin k (set g st s v)
    refine ⟨st', ?_, ?_, ?_⟩
    · simp only [Prg.toEff, topRun]; rw [h1]; simp only [Prg.exec, set_src_val_eq]
    · rw [h2]; simp only [Prg.exec, set_src_val_eq]
    · rw [h3]; exact (set_life g st s v).2.2.2.2.1

/-- **A program at the top level keeps the memory cell fresh** (sec-reactivity-agent-state). -/
theorem cellFresh_top (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (body : M P Unit) (hb : FreshOp body) (st : St (SV P)) (h : SrcOk CellFresh st) :
    SrcOk CellFresh (topRun g (top body) st) := by
  obtain ⟨⟨h0, hm, hf⟩, htd⟩ := h
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g finish (body (endRun h0))
    { st with ds := (get g st.src (.src cell) st.ds).1 }
  rw [h1]
  have hf' := hb g.srcEquals st.src.val (endRun h0) hf.endRun
  have hs : st'.src.val = ((body (endRun h0)).exec g.srcEquals st.src.val).2.2 := h2
  generalize (body (endRun h0)).exec g.srcEquals st.src.val = r at hs hf'
  obtain ⟨res, acts, σ1⟩ := r
  cases res with
  | ok a h' =>
    simp only [finish, topRun]
    refine ⟨?_, fun e => ?_⟩
    · rw [set_src_val_eq, hs]; exact cellFresh_finish g hc σ1 h' hf'
    · rw [(set_life g st' _ _).2.2.2.2.1, h3]; exact htd e
  | err x h' =>
    simp only [finish, topRun]
    refine ⟨?_, fun e => ?_⟩
    · rw [set_src_val_eq, hs]; exact cellFresh_finish g hc σ1 h' hf'
    · rw [(set_life g st' _ _).2.2.2.2.1, h3]; exact htd e

/-- The states that programs of the model reach: the steps of `SReach` without an arbitrary write
  of the machine, from an initial state whose memory cell holds a fresh memory, with programs at
  the top level that keep the memory fresh (sec-reactivity-agent-state). -/
inductive PReach (g : Graph (SV P)) : St (SV P) → Prop
  | init (vals : Nat → SV P) (h0 : H P) : vals cell = .mem h0 → Fresh h0 vals → PReach g (init g vals)
  | get {st : St (SV P)} (s : Sig) : PReach g st → PReach g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St (SV P)} (n : Nat) : PReach g st → flush g n st = .ok st' → PReach g st'
  | flushDepth {st st' : St (SV P)} (n : Nat) : PReach g st → flush g n st = .depthExceeded st' →
      PReach g st'
  | flushError {st st' : St (SV P)} (n : Nat) : PReach g st → flush g n st = .error st' →
      PReach g st'
  | destroy {st : St (SV P)} (e : Nat) : PReach g st → PReach g (destroyTop g e st)
  | createTop {st : St (SV P)} (e : Nat) : PReach g st → PReach g (createTop g e st)
  | pause {st : St (SV P)} (e : Nat) : PReach g st → PReach g (pause g e st)
  | resume {st : St (SV P)} (e : Nat) : PReach g st → PReach g (resume g e st)
  | suspend {st : St (SV P)} (e : Nat) : PReach g st → PReach g (suspend g e st)
  | resumeOwned {st : St (SV P)} (e : Nat) : PReach g st → PReach g (resumeOwned g e st)
  | top {st : St (SV P)} (body : M P Unit) : FreshOp body → PReach g st →
      PReach g (topRun g (top body) st)

/-- Every state that programs of the model reach is a state of the extended system, so Theorem S
  and the theorems of the machine apply to it. -/
theorem preach_sreach {g : Graph (SV P)} {st : St (SV P)} (h : PReach g st) : SReach g st := by
  induction h with
  | init vals h0 hv _ => exact .init vals h0 hv
  | get s _ ih => exact .get s ih
  | flushOk n _ hf ih => exact .flushOk n ih hf
  | flushDepth n _ hf ih => exact .flushDepth n ih hf
  | flushError n _ hf ih => exact .flushError n ih hf
  | destroy e _ ih => exact .destroy e ih
  | createTop e _ ih => exact .createTop e ih
  | pause e _ ih => exact .pause e ih
  | resume e _ ih => exact .resume e ih
  | suspend e _ ih => exact .suspend e ih
  | resumeOwned e _ ih => exact .resumeOwned e ih
  | top body _ _ ih => exact .top body ih

/-- **The machine keeps the memory fresh.** In every state that programs of the model reach, the
  memory cell holds a memory that is fresh for the values of the sources of the machine: the
  sources that CreateSource will create have never been written, have no initial value and are
  not owned (sec-createsource). -/
theorem preach_fresh {g : Graph (SV P)} (hg : PGraph g) {st : St (SV P)} (h : PReach g st) :
    SrcOk CellFresh st := by
  have hR : ∀ e st, SrcOk CellFresh st → CellFresh (runEff g e st).src.val :=
    fun e st h => cellFresh_runEff g hg e st h.1
  induction h with
  | init vals h0 hv hf => exact ⟨⟨h0, hv, hf⟩, fun _ => rfl⟩
  | get s _ ih => exact ih.congr rfl rfl
  | flushOk n _ hf ih => exact ok_flushOk g hg.teardown hR n _ _ ih hf
  | flushDepth n _ hf ih => exact ok_flushDepth g hg.teardown hR n _ _ ih hf
  | flushError n _ hf ih => exact ok_flushError g hg.teardown hR n _ _ ih hf
  | destroy e _ ih => exact ok_destroyTop g hg.teardown e _ ih
  | createTop e _ ih => exact ok_createTop g e _ ih
  | pause e _ ih => exact ok_pause g e _ ih
  | resume e _ ih => exact ok_resume g e _ ih
  | suspend e _ ih => exact ok_suspend g e _ ih
  | resumeOwned e _ ih => exact ok_resumeOwned g hg.teardown hR e _ ih
  | top body hb _ ih => exact cellFresh_top g hg.cell body hb _ ih

/-- **Each run starts from a fresh memory.** In every state that programs of the model reach, the
  memory with which a run of a reaction of any kind starts (step 2 and 3 of sec-updatereaction),
  and the memory with which a program at the top level starts, are fresh for the values of the
  machine. -/
theorem run_fresh {g : Graph (SV P)} (hg : PGraph g) {st : St (SV P)} (hr : PReach g st)
    {h : H P} (hm : st.src.val cell = .mem h) (k : RK) :
    Fresh (startRun k h) st.src.val ∧ Fresh (endRun h) st.src.val := by
  obtain ⟨⟨h0, hm0, hf⟩, _⟩ := preach_fresh hg hr
  rw [hm] at hm0
  cases hm0
  exact ⟨hf.startRun k, hf.endRun⟩

/-- **A reaction that reads a missing key depends on it, on the machine
  (state.proxy.get-missing).** In every state that programs of the model reach, a run of an effect
  whose function is a reaction that reads, first, a key that neither the proxy nor its target has,
  of a proxy that the run did not create, records exactly one dependency: the source that the read
  creates. With Theorem E' (`propagation_effects`), adding the key later re-runs the effect.
  The hypotheses about the next source of `pget_missing` are discharged by `run_fresh`. -/
theorem react_missing_dep {E : Env P} {g : Graph (SV P)} (hg : PGraph g) (hv : g.variant = .spec)
    {st : St (SV P)} (hr : PReach g st) {h : H P} (hm : st.src.val cell = .mem h) (e : Nat) (k : RK)
    (i : Nat) (key : PKey) (r : PR P)
    (hge : g.eff e = react k (M.bind (pget E i key) (fun _ => M.pure ())))
    (hpr : prxAt (startRun k h) i = some r) (hs : srcOf r.sources key = none)
    (hx : tHas E h.objs r.target key = false) (hown : r.born ≠ h.run + 1) :
    sigs ((runEff g e st).effDeps e) = [.src h.nsrc] := by
  rw [react_run_deps g hv e k _ hge st h hm]
  have hf := (run_fresh hg hr hm k).1
  have hown' : ownAs (startRun k h) r.born = false := by simp [ownAs, startRun, hown]
  obtain ⟨h1, _⟩ := pget_missing_fresh E g.srcEquals st.src.val (startRun k h) i r key hf hpr hs hx rfl hown'
  have : ((M.bind (pget E i key) (fun _ => M.pure ()) (startRun k h)).exec g.srcEquals st.src.val).2.1 =
      ((pget E i key (startRun k h)).exec g.srcEquals st.src.val).2.1 ++ [] := by
    unfold M.bind
    rw [Prg.exec_bind]
    generalize ((pget E i key (startRun k h)).exec g.srcEquals st.src.val) = q
    obtain ⟨res, acts, σ1⟩ := q
    cases res <;> rfl
  rw [this, List.append_nil, h1]
  rfl

end SvelteReactivity.StateExt
