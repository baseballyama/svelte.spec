/-
  Annex D.6 (SvelteRender), area render-motion-units: the accounting of PauseTransitions on the
  machine of `MotionUnits.lean` (sec-pausetransitions, sec-transitionout, transition.outro.wait).

  A run is *outstanding* for the removal `p` when it is an outro that reports to `p`, is still
  active, not aborted and not finished; a removal is *pending* when it has been neither cancelled
  nor completed. `pauseUnit_counts` proves that PauseTransitions leaves the counter of the new
  removal equal to its number of outstanding outros, and `finishRun_closure` that finishing an
  outstanding outro keeps that equality and calls `done` exactly when it was the last one;
  `decr_idle` that the closure does nothing afterwards (the guard of the closure, by its
  definition). The steps (`Step`) are the operations of the machine that these use: FinishRun,
  StartRun, RunTransition, TransitionOut, the closure. These are operation-level results under
  the hypotheses `Good` and `rem = cnt`: that the other operations (`mount`, `flush`, `frame`,
  `resolve`, ResumeTransitions, TransitionIn, the destruction and update of units, the sweep)
  keep them, so that they hold on every reachable state, is proved in `MotionIntReach.lean` and
  `MotionIntTree.lean` (sec-annex-d-render-motion-int), with the ownership of outros by the units
  being removed. The conformance tests check the machine on the generated cases. `sweepU_group` proves that the sweep keeps an outro group while one of its items is not
  finished; `getConfig_cached` and `failCheck_cancels` restate definitions.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-units.
-/
import SvelteRender.MotionUnits

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace MotionU

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Outstanding runs and pending removals -/

/-- Whether a phase is finished (FinishRun has run, sec-finishrun). -/
def Phase.isFin : Phase F → Bool
  | .fin => true
  | _ => false

/-- An outstanding outro of the removal `p` (sec-pausetransitions step 4.a: its closure has not
    been called and will be called when it finishes, sec-transitionout step 4.b). -/
def outb (p : Nat) (x : URun F) : Bool :=
  x.pend == some p && x.active && !x.aborted && !x.phase.isFin

/-- The number of outstanding outros of the removal `p`. -/
def cnt (S : UState F) (p : Nat) : Nat := S.runs.countP (outb p)

/-- A pending removal: neither cancelled (sec-resumetransitions) nor completed (`done` called). -/
def pendb (S : UState F) (p : Nat) : Bool :=
  match S.pends[p]? with
  | some x => x.live && !x.done
  | none => false

/-- The counter of the removal `p` (sec-pausetransitions step 2). -/
def rem (S : UState F) (p : Nat) : Nat :=
  match S.pends[p]? with
  | some x => x.remaining
  | none => 0

/-- Run `r` is an outstanding outro of the pending removal `p`. -/
def PP (S : UState F) (r p : Nat) : Prop :=
  (∃ x, S.runs[r]? = some x ∧ outb p x = true) ∧ pendb S p = true

/-! ## countP over modified and extended lists -/

theorem countP_modify {α : Type} (P : α → Bool) (f : α → α) :
    ∀ (l : List α) (r : Nat) (x : α), l[r]? = some x →
      (l.modify r f).countP P + (if P x then 1 else 0) = l.countP P + (if P (f x) then 1 else 0)
  | [], _, _, h => by simp at h
  | a :: l, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.modify_zero_cons, List.countP_cons]
    split <;> split <;> omega
  | a :: l, r + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have := countP_modify P f l r x h
    simp only [List.modify_succ_cons, List.countP_cons]
    omega

theorem countP_modify_none {α : Type} (P : α → Bool) (f : α → α) :
    ∀ (l : List α) (r : Nat), l[r]? = none → (l.modify r f).countP P = l.countP P := by
  intro l r h
  rw [List.modify_eq_self (by simpa using h)]

/-! ## Balance -/

/-- A step moves the counters and the outstanding outros of the pending removals in balance, up
    to `k`: a removal that is pending after the step was pending before it, and its counter minus
    its number of outstanding outros fell by `k`. -/
def BalK (S S' : UState F) (k : Nat → Int) : Prop :=
  ∀ q, pendb S' q = true → pendb S q = true ∧
    (rem S' q : Int) + cnt S q + k q = rem S q + cnt S' q

/-- The balance of a step: for every pending removal, the counter minus the number of outstanding
    outros does not change. -/
def Bal (S S' : UState F) : Prop := BalK S S' (fun _ => 0)

/-- The amount `k` for removal `p` only. -/
def at1 (p : Nat) (k : Int) : Nat → Int := fun q => if q = p then k else 0

theorem BalK.trans {S1 S2 S3 : UState F} {k1 k2 : Nat → Int} (h1 : BalK S1 S2 k1)
    (h2 : BalK S2 S3 k2) : BalK S1 S3 (fun q => k1 q + k2 q) := by
  intro q hq
  obtain ⟨hq2, e2⟩ := h2 q hq
  obtain ⟨hq1, e1⟩ := h1 q hq2
  refine ⟨hq1, ?_⟩
  dsimp only
  omega

theorem BalK.mono {S S' : UState F} {k k' : Nat → Int} (h : BalK S S' k) (e : ∀ q, k q = k' q) :
    BalK S S' k' := by
  intro q hq
  obtain ⟨a, b⟩ := h q hq
  exact ⟨a, by rw [← e q]; exact b⟩

theorem Bal.trans {S1 S2 S3 : UState F} (h1 : Bal S1 S2) (h2 : Bal S2 S3) : Bal S1 S3 :=
  (BalK.trans h1 h2).mono (fun _ => by simp)

theorem Bal.refl (S : UState F) : Bal S S := fun _ h => ⟨h, by dsimp only; omega⟩

/-- A step that keeps the runs and the removals is balanced. -/
theorem Bal.of_eq {S S' : UState F} (hr : S'.runs = S.runs) (hp : S'.pends = S.pends) : Bal S S' := by
  intro q h
  simp only [pendb, rem, MotionU.cnt, hr, hp] at h ⊢
  exact ⟨h, by omega⟩

theorem cnt_setRun (S : UState F) (r : Nat) (f : URun F → URun F) (x : URun F)
    (hx : S.runs[r]? = some x) (q : Nat) :
    cnt (S.setRun r f) q + (if outb q x then 1 else 0) = cnt S q + (if outb q (f x) then 1 else 0) :=
  countP_modify (outb q) f S.runs r x hx

/-- A change of run `r` that does not change whether it is outstanding for a pending removal is
    balanced. -/
theorem Bal.setRun (S : UState F) (r : Nat) (f : URun F → URun F)
    (h : ∀ x, S.runs[r]? = some x → ∀ q, pendb S q = true → outb q (f x) = outb q x) :
    Bal S (S.setRun r f) := by
  intro q hq
  have hq' : pendb S q = true := by simpa [pendb, UState.setRun] using hq
  refine ⟨hq', ?_⟩
  have er : rem (S.setRun r f) q = rem S q := by simp [rem, UState.setRun]
  rw [er]
  cases hx : S.runs[r]? with
  | none =>
    have e : cnt (S.setRun r f) q = cnt S q := countP_modify_none (outb q) f S.runs r hx
    rw [e]; dsimp only; omega
  | some x =>
    have := cnt_setRun S r f x hx q
    rw [h x hx q hq'] at this
    dsimp only
    omega

/-- A run that is not outstanding for any pending removal. -/
def Quiet (S : UState F) (r : Nat) : Prop :=
  ∀ x, S.runs[r]? = some x → ∀ q, pendb S q = true → outb q x = false

/-- A run that reports to no removal is quiet. -/
theorem Quiet.of_pend {S : UState F} {r : Nat} (h : ∀ x, S.runs[r]? = some x → x.pend = none) :
    Quiet S r := by
  intro x hx q _
  simp [outb, h x hx]

/-- AbortRun of a quiet run is balanced. -/
theorem Bal.abortRun (S : UState F) (r : Nat) (h : Quiet S r) : Bal S (abortRun S r) := by
  apply Bal.setRun
  intro x hx q hq
  rw [h x hx q hq]
  simp [outb]

theorem Bal.abortOpt (S : UState F) (o : Option Nat) (h : ∀ r, o = some r → Quiet S r) :
    Bal S (abortOpt S o) := by
  cases o with
  | none => exact Bal.refl S
  | some r => exact Bal.abortRun S r (h r rfl)

/-! ## The closure of PauseTransitions -/

/-- The closure does nothing once its removal is cancelled or completed: `done` is called at
    most once (sec-pausetransitions step 4.a, transition.outro.wait). -/
theorem decr_idle (S : UState F) (p : Nat) (h : pendb S p = false) : decr S p = S := by
  unfold decr
  unfold pendb at h
  cases hx : S.pends[p]? with
  | none => rfl
  | some x => simp only [hx] at h; simp [h]

/-- The closure on a pending removal: when the counter is at most 1 it calls `done`, and the
    removal is no longer pending; otherwise the counter falls by one. Other removals do not
    change. -/
theorem decr_pend (S : UState F) (p : Nat) (h : pendb S p = true) :
    (rem S p ≤ 1 → pendb (decr S p) p = false) ∧
    (1 < rem S p → pendb (decr S p) p = true ∧ rem (decr S p) p + 1 = rem S p) ∧
    (∀ q, q ≠ p → pendb (decr S p) q = pendb S q ∧ rem (decr S p) q = rem S q) ∧
    (decr S p).runs = S.runs ∧ (decr S p).mgrs = S.mgrs ∧ (decr S p).pends.length = S.pends.length := by
  unfold pendb at h
  cases hx : S.pends[p]? with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h
    have hd : decr S p = if x.remaining ≤ 1 then
        S.setPend p (fun x => { x with remaining := 0, done := true })
        else S.setPend p (fun x => { x with remaining := x.remaining - 1 }) := by
      unfold decr; simp [hx, h]
    have hr : rem S p = x.remaining := by simp [rem, hx]
    rw [hr, hd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h1; simp [h1, pendb, UState.setPend, hx]
    · intro h1
      have : ¬ x.remaining ≤ 1 := by omega
      simp only [this, ite_false]
      simp only [pendb, rem, UState.setPend, List.getElem?_modify, hx, Option.map_eq_map,
        Option.map_some]
      refine ⟨by simpa using h, ?_⟩
      simp
      omega
    · intro q hq
      split <;> simp [pendb, rem, UState.setPend, Ne.symm hq]
    · split <;> rfl
    · split <;> rfl
    · split <;> simp [UState.setPend]

/-- The closure is balanced with one step for its removal. -/
theorem BalK.closure (S : UState F) (p : Nat) : BalK S (MotionU.decr S p) (at1 p 1) := by
  by_cases h : pendb S p = true
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := decr_pend S p h
    have hc : ∀ q, cnt (MotionU.decr S p) q = cnt S q := by intro q; simp [MotionU.cnt, h4]
    intro q hq
    by_cases e : q = p
    · subst e
      by_cases r1 : rem S q ≤ 1
      · rw [h1 r1] at hq; cases hq
      · obtain ⟨-, h5⟩ := h2 (by omega)
        refine ⟨h, ?_⟩; simp only [at1, ite_true, hc]; omega
    · obtain ⟨h5, h6⟩ := h3 q e
      rw [h5] at hq
      refine ⟨hq, ?_⟩; simp only [at1, e, ite_false, hc, h6]; omega
  · rw [decr_idle S p (by simpa using h)]
    intro q hq
    refine ⟨hq, ?_⟩
    by_cases e : q = p
    · subst e; exact absurd hq h
    · simp [at1, e]

/-! ## Facts about runs and managers -/

/-- The facts that the accounting needs (sec-transition-run-record, sec-transition-manager):
    [[IntroRun]] is a run that reports to no removal; a run that reports to a removal is an
    outro of a manager, and the removal exists. -/
structure Good (S : UState F) : Prop where
  iq : ∀ (m : Nat) (x : UMgr) (r : Nat) (y : URun F), S.mgrs[m]? = some x → x.introRun = some r →
    S.runs[r]? = some y → y.pend = none
  iv : ∀ (m : Nat) (x : UMgr) (r : Nat), S.mgrs[m]? = some x → x.introRun = some r → r < S.runs.length
  pl : ∀ (r : Nat) (x : URun F) (q : Nat), S.runs[r]? = some x → x.pend = some q → q < S.pends.length
  rp : ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.pend ≠ none → x.intro = false ∧ x.mgr.isSome

theorem Good.of_eq {S S' : UState F} (h : Good S) (hr : S'.runs = S.runs) (hm : S'.mgrs = S.mgrs)
    (hp : S'.pends.length = S.pends.length) : Good S' := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hr, hm, hp] <;> assumption

/-- A change of a run that keeps its direction, manager and removal. -/
def Keeps (f : URun F → URun F) : Prop := ∀ x, (f x).pend = x.pend ∧ (f x).intro = x.intro ∧ (f x).mgr = x.mgr

theorem setRun_get (S : UState F) (r : Nat) (f : URun F → URun F) (i : Nat) (y : URun F)
    (hy : (S.setRun r f).runs[i]? = some y) : ∃ x, S.runs[i]? = some x ∧ (y = x ∨ (r = i ∧ y = f x)) := by
  simp only [UState.setRun, List.getElem?_modify] at hy
  cases hx : S.runs[i]? with
  | none => simp [hx] at hy
  | some x =>
    simp only [hx] at hy
    refine ⟨x, rfl, ?_⟩
    split at hy
    · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy
      right; exact ⟨by assumption, hy.symm⟩
    · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy
      left; exact hy.symm

theorem Good.setRun {S : UState F} (h : Good S) (r : Nat) (f : URun F → URun F) (hf : Keeps f) :
    Good (S.setRun r f) := by
  obtain ⟨a, b, c, d⟩ := h
  have key : ∀ (i : Nat) (y : URun F), (S.setRun r f).runs[i]? = some y → ∃ x, S.runs[i]? = some x ∧
      y.pend = x.pend ∧ y.intro = x.intro ∧ y.mgr = x.mgr := by
    intro i y hy
    obtain ⟨x, hx, e | ⟨-, e⟩⟩ := setRun_get S r f i y hy
    · subst e; exact ⟨y, hx, rfl, rfl, rfl⟩
    · subst e; exact ⟨x, hx, hf x⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m x i y hm hi hy
    obtain ⟨w, hw, e1, -, -⟩ := key i y hy
    rw [e1]; exact a m x i w hm hi hw
  · intro m x i hm hi
    simpa [UState.setRun] using b m x i hm hi
  · intro i y q hy hq
    obtain ⟨w, hw, e1, -, -⟩ := key i y hy
    exact c i w q hw (by rw [← e1]; exact hq)
  · intro i y hy hn
    obtain ⟨w, hw, e1, e2, e3⟩ := key i y hy
    rw [e2, e3]; exact d i w hw (by rw [← e1]; exact hn)

theorem Good.setMgr {S : UState F} (h : Good S) (m : Nat) (f : UMgr → UMgr)
    (hi : ∀ x, (f x).introRun = x.introRun ∨ (f x).introRun = none) : Good (S.setMgr m f) := by
  have get : ∀ (i : Nat) (x : UMgr), (S.setMgr m f).mgrs[i]? = some x → ∃ y, S.mgrs[i]? = some y ∧
      (x.introRun = y.introRun ∨ x.introRun = none) := by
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
    rcases h1 with h1 | h1
    · exact a i w r y hw (by rw [← h1]; exact hr) hy
    · rw [h1] at hr; cases hr
  · intro i x r hx hr
    obtain ⟨w, hw, h1⟩ := get i x hx
    rcases h1 with h1 | h1
    · exact b i w r hw (by rw [← h1]; exact hr)
    · rw [h1] at hr; cases hr

theorem Good.abortOpt {S : UState F} (h : Good S) (o : Option Nat) : Good (abortOpt S o) := by
  cases o with
  | none => exact h
  | some r => exact h.setRun r _ (fun _ => ⟨rfl, rfl, rfl⟩)

theorem Good.decr {S : UState F} (h : Good S) (p : Nat) : Good (MotionU.decr S p) := by
  by_cases hp : pendb S p = true
  · obtain ⟨-, -, -, h4, h5, h6⟩ := decr_pend S p hp
    exact h.of_eq h4 h5 h6
  · rw [decr_idle S p (by simpa using hp)]; exact h

/-- The introRun of a manager is quiet. -/
theorem Good.quiet_intro {S : UState F} (h : Good S) (m : Nat) (x : UMgr) (hm : S.mgrs[m]? = some x) :
    ∀ r, x.introRun = some r → Quiet S r :=
  fun r hr => Quiet.of_pend (fun y hy => h.iq m x r y hm hr hy)

/-! ## Steps -/

variable (C : UCtx F)

/-- A step of the machine from a state with the facts: it is balanced up to `k`, keeps the facts,
    the numbers of managers and removals, and the failure flag. -/
structure Step (S S' : UState F) (k : Nat → Int) : Prop where
  bal : BalK S S' k
  good : Good S'
  ml : S'.mgrs.length = S.mgrs.length
  pl : S'.pends.length = S.pends.length
  fl : S'.failed = S.failed

theorem BalK.mono' {S S' : UState F} {k k' : Nat → Int} (h : BalK S S' k)
    (e : ∀ q, pendb S' q = true → pendb S q = true → k q = k' q) : BalK S S' k' := by
  intro q hq
  obtain ⟨a, b⟩ := h q hq
  exact ⟨a, by rw [← e q hq a]; exact b⟩

theorem Step.trans {S1 S2 S3 : UState F} {k1 k2 : Nat → Int} (h1 : Step S1 S2 k1)
    (h2 : Step S2 S3 k2) : Step S1 S3 (fun q => k1 q + k2 q) :=
  ⟨h1.bal.trans h2.bal, h2.good, by rw [h2.ml, h1.ml], by rw [h2.pl, h1.pl], by rw [h2.fl, h1.fl]⟩

theorem Step.mono {S S' : UState F} {k k' : Nat → Int} (h : Step S S' k)
    (e : ∀ q, pendb S' q = true → pendb S q = true → k q = k' q) : Step S S' k' :=
  ⟨h.bal.mono' e, h.good, h.ml, h.pl, h.fl⟩

theorem Step.refl {S : UState F} (g : Good S) : Step S S (fun _ => 0) :=
  ⟨Bal.refl S, g, rfl, rfl, rfl⟩

theorem Step.of_eq {S S' : UState F} (g : Good S) (hr : S'.runs = S.runs) (hp : S'.pends = S.pends)
    (hm : S'.mgrs = S.mgrs) (hf : S'.failed = S.failed) : Step S S' (fun _ => 0) :=
  ⟨Bal.of_eq hr hp, g.of_eq hr hm (by rw [hp]), by rw [hm], by rw [hp], hf⟩

theorem Step.addLog {S : UState F} (g : Good S) (el : Nat) (e : ULog F) :
    Step S (S.addLog el e) (fun _ => 0) := Step.of_eq g rfl rfl rfl rfl

theorem Step.ite {S S1 S2 : UState F} {k : Nat → Int} (c : Bool) (h1 : Step S S1 k) (h2 : Step S S2 k) :
    Step S (if c then S1 else S2) k := by
  cases c <;> assumption

theorem Step.itep {S S1 S2 : UState F} {k : Nat → Int} (c : Prop) [Decidable c] (h1 : Step S S1 k)
    (h2 : Step S S2 k) : Step S (if c then S1 else S2) k := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact h1
  · simp only [h, ↓reduceIte]; exact h2

theorem Step.setMgr {S : UState F} (g : Good S) (m : Nat) (f : UMgr → UMgr)
    (hi : ∀ x, (f x).introRun = x.introRun ∨ (f x).introRun = none) :
    Step S (S.setMgr m f) (fun _ => 0) :=
  ⟨Bal.of_eq rfl rfl, g.setMgr m f hi, by simp [UState.setMgr], rfl, rfl⟩

theorem Step.abortOpt {S : UState F} (g : Good S) (o : Option Nat) (h : ∀ r, o = some r → Quiet S r) :
    Step S (abortOpt S o) (fun _ => 0) := by
  refine ⟨Bal.abortOpt S o h, g.abortOpt o, ?_, ?_, ?_⟩ <;>
    cases o <;> simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun]

theorem Step.closure {S : UState F} (g : Good S) (p : Nat) : Step S (MotionU.decr S p) (at1 p 1) := by
  refine ⟨BalK.closure S p, g.decr p, ?_, ?_, ?_⟩
  · by_cases hp : pendb S p = true
    · rw [(decr_pend S p hp).2.2.2.2.1]
    · rw [decr_idle S p (by simpa using hp)]
  · by_cases hp : pendb S p = true
    · rw [(decr_pend S p hp).2.2.2.2.2]
    · rw [decr_idle S p (by simpa using hp)]
  · unfold MotionU.decr; split <;> (try split) <;> (try split) <;> rfl

/-- A change of a run that keeps whether it is outstanding. -/
theorem Step.setRun {S : UState F} (g : Good S) (r : Nat) (f : URun F → URun F) (hf : Keeps f)
    (h : ∀ x, S.runs[r]? = some x → ∀ q, pendb S q = true → outb q (f x) = outb q x) :
    Step S (S.setRun r f) (fun _ => 0) :=
  ⟨Bal.setRun S r f h, g.setRun r f hf, rfl, rfl, rfl⟩

/-- Finishing a run (setting its phase): an outstanding outro is no longer outstanding. -/
theorem Step.fin {S : UState F} (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x) :
    Step S (S.setRun r (fun x => { x with phase := .fin }))
      (fun q => -(if outb q x then 1 else 0)) := by
  refine ⟨?_, g.setRun r _ (fun _ => ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl⟩
  intro q hq
  have hq' : pendb S q = true := by simpa [pendb, UState.setRun] using hq
  refine ⟨hq', ?_⟩
  have er : rem (S.setRun r (fun x => { x with phase := .fin })) q = rem S q := by
    simp [rem, UState.setRun]
  rw [er]
  have := cnt_setRun S r (fun x => { x with phase := .fin }) x hx q
  have hf : outb q ({ x with phase := .fin } : URun F) = false := by simp [outb, Phase.isFin]
  rw [hf] at this
  split at this <;> simp_all <;> omega

theorem setRun_self (S : UState F) (r : Nat) (f : URun F → URun F) (x : URun F)
    (hx : S.runs[r]? = some x) : (S.setRun r f).runs[r]? = some (f x) := by
  simp [UState.setRun, hx]

/-- FinishRun (sec-finishrun) of a run that is neither aborted nor finished is balanced: an
    outstanding outro is no longer outstanding and its removal's counter falls by one (the
    closure of PauseTransitions, TransitionOut step 4.b); an intro aborts [[IntroRun]], which
    reports to no removal; an animation aborts itself. -/
theorem Step.finishRun {S : UState F} (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hn : x.phase.isFin = false) :
    Step S (finishRun C S r) (fun _ => 0) := by
  have s1 := Step.fin g r x hx
  have s2 := Step.ite (C.cfg x.cfg).tick (s1.trans (Step.addLog s1.good x.el
      (.tick (if x.intro then 1 else 0)))) (s1.trans (Step.refl s1.good))
  have hout : ∀ q, outb q x = true → x.pend = some q ∧ x.active = true := by
    intro q h; simp [outb] at h; exact ⟨h.1.1.1, h.1.1.2⟩
  have hfx : ∀ q, outb q ({ x with phase := .fin } : URun F) = false := by
    intro q; simp [outb, Phase.isFin]
  unfold MotionU.finishRun
  simp only [UState.run?, hx]
  have hTr : (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
      x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }).runs
      = (S.setRun r fun x => { x with phase := Phase.fin }).runs := by
    split <;> rfl
  generalize (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
    x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin })
    = T at s2 hTr ⊢
  have qT : Quiet T r := by
    intro y hy q _
    rw [hTr, setRun_self S r _ x hx, Option.some.injEq] at hy
    subst hy; exact hfx q
  cases hact : x.active
  · simp only [Bool.not_false, ite_true]
    refine s2.mono (fun q _ _ => ?_)
    have : outb q x = false := by
      cases h : outb q x
      · rfl
      · rw [(hout q h).2] at hact; cases hact
    simp [this]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hm : x.mgr with
    | none =>
      have hp : x.pend = none := by
        cases hpx : x.pend
        · rfl
        · have := (g.rp r x hx (by simp [hpx])).2; rw [hm] at this; cases this
      have hz : ∀ q, outb q x = false := by intro q; simp [outb, hp]
      simp only
      have s3 := s2.trans (Step.abortOpt s2.good (some r) (fun r' e => by cases e; exact qT))
      refine (s3.trans (Step.of_eq s3.good ?_ ?_ ?_ ?_)).mono ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · intro q _ _; simp [hz]
    | some m =>
      simp only
      cases hi : x.intro
      · simp only [Bool.false_eq_true, ite_false]
        have s3 := s2.trans (Step.addLog s2.good x.el (.event "outroend"))
        cases hp : x.pend with
        | none =>
          have hz : ∀ q, outb q x = false := by intro q; simp [outb, hp]
          exact s3.mono (fun q _ _ => by simp [hz])
        | some p =>
          refine (s3.trans (Step.closure s3.good p)).mono (fun q _ _ => ?_)
          by_cases e : q = p
          · subst e
            have : outb q x = true := by simp [outb, hp, hact, ha, hn]
            simp [this, at1]
          · have : outb q x = false := by simp [outb, hp, Ne.symm e]
            simp [this, at1, e]
      · simp only [ite_true]
        have hp : x.pend = none := by
          cases hpx : x.pend
          · rfl
          · have := (g.rp r x hx (by simp [hpx])).1; rw [hi] at this; cases this
        have hz : ∀ q, outb q x = false := by intro q; simp [outb, hp]
        have s3 := s2.trans (Step.addLog s2.good x.el (.event "introend"))
        generalize T.addLog x.el (.event "introend") = T3 at s3 ⊢
        have s4 : Step S (match T3.mgr? m with
            | some y => MotionU.abortOpt T3 y.introRun
            | none => T3) (fun q => (fun q => -(if outb q x then 1 else 0) + 0) q + 0) := by
          cases hy : T3.mgr? m with
          | none => exact s3
          | some y =>
            exact (s3.trans (Step.abortOpt s3.good y.introRun
              (s3.good.quiet_intro m y hy))).mono (fun q _ _ => by simp)
        exact (s4.trans (Step.setMgr s4.good m _ (fun _ => Or.inr rfl))).mono
          (fun q _ _ => by simp [hz])
theorem Quiet.of_eq {S S' : UState F} {r : Nat} (h : Quiet S r) (hr : S'.runs = S.runs)
    (hp : S'.pends = S.pends) : Quiet S' r := by
  intro x hx q hq
  rw [hr] at hx
  exact h x hx q (by simpa [pendb, hp] using hq)

theorem abortOpt_runs_ne (S : UState F) (o : Option Nat) (r : Nat) (h : ∀ c, o = some c → c ≠ r) :
    (abortOpt S o).runs[r]? = S.runs[r]? := by
  cases o with
  | none => rfl
  | some c =>
    simp only [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify]
    have := h c rfl
    cases S.runs[r]? <;> simp [this]

/-- StartRun (sec-startrun) of a run that waits, whose counterpart is another run that is quiet
    (an intro, or an outro that RunTransition deactivated), is balanced. -/
theorem Step.startRun {S : UState F} (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hn : x.phase.isFin = false)
    (hcp : ∀ c, x.cp = some c → c ≠ r ∧ Quiet S c) :
    Step S (startRun C S r) (fun _ => 0) := by
  unfold MotionU.startRun
  simp only [UState.run?, hx]
  -- the record of the start and the start event change neither runs nor removals
  have s2 : Step S (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }) (fun _ => 0) := by
    split
    · exact Step.of_eq g rfl rfl rfl rfl
    · exact Step.of_eq g rfl rfl rfl rfl
  have e2 : (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }).runs = S.runs ∧
      (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }).pends = S.pends := by
    split <;> exact ⟨rfl, rfl⟩
  generalize (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }) = S2 at s2 e2 ⊢
  have hq : ∀ c, x.cp = some c → Quiet S2 c := fun c hc => (hcp c hc).2.of_eq e2.1 e2.2
  have s3 := s2.trans (Step.abortOpt s2.good x.cp hq)
  have hx3 : (MotionU.abortOpt S2 x.cp).runs[r]? = some x := by
    rw [abortOpt_runs_ne S2 x.cp r (fun c hc => (hcp c hc).1), e2.1, hx]
  generalize MotionU.abortOpt S2 x.cp = S3 at s3 hx3 ⊢
  refine Step.itep _ ?_ ?_
  · have s4 := s3.trans (Step.setRun s3.good r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun y _ q _ => by simp [outb]))
    have hx4 := setRun_self S3 r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro }) x hx3
    refine (s4.trans (Step.finishRun C s4.good r _ hx4 ha hn)).mono (fun q _ _ => ?_)
    simp
  · refine (s3.trans (Step.setRun s3.good r _ ?_ ?_)).mono ?_
    · intro y; exact ⟨rfl, rfl, rfl⟩
    rotate_left
    · intro q _ _; simp
    intro y hy q _
    rw [hx3, Option.some.injEq] at hy
    subst hy
    simp only [outb, hn]
    simp [Phase.isFin]

/-- GetTransitionConfiguration (sec-gettransitionconfiguration) changes neither runs, removals nor
    [[IntroRun]]. -/
theorem Step.getConfig {S : UState F} (g : Good S) (m : Nat) :
    Step S (getConfig C S m).1 (fun _ => 0) ∧ (getConfig C S m).1.failed = S.failed ∧
    (getConfig C S m).1.runs = S.runs := by
  unfold MotionU.getConfig
  cases hm : S.mgr? m with
  | none => exact ⟨Step.refl g, rfl, rfl⟩
  | some x =>
    simp only
    cases x.cfg with
    | some cd => exact ⟨Step.refl g, rfl, rfl⟩
    | none =>
      simp only
      split
      · exact ⟨Step.addLog g _ _, rfl, rfl⟩
      · refine ⟨((Step.addLog g _ _).trans (Step.setMgr (Step.addLog g _ _).good m _ ?_)).mono ?_, rfl, rfl⟩
        · intro _; exact Or.inl rfl
        · intro _ _ _; simp

theorem cnt_push (S : UState F) (nr : URun F) (q : Nat) :
    cnt ({ S with runs := S.runs ++ [nr] } : UState F) q = cnt S q + (if outb q nr then 1 else 0) := by
  simp [MotionU.cnt, List.countP_append]

/-- A new run: the outstanding outro of its removal, if any. -/
theorem Step.push {S : UState F} (g : Good S) (nr : URun F)
    (hp : ∀ q, nr.pend = some q → q < S.pends.length)
    (hr : nr.pend ≠ none → nr.intro = false ∧ nr.mgr.isSome) :
    Step S ({ S with runs := S.runs ++ [nr] } : UState F) (fun q => if outb q nr then 1 else 0) := by
  have get : ∀ (i : Nat) (y : URun F), (S.runs ++ [nr])[i]? = some y →
      S.runs[i]? = some y ∨ (i = S.runs.length ∧ y = nr) := by
    intro i y hy
    rcases Nat.lt_or_ge i S.runs.length with h | h
    · left; rw [List.getElem?_append_left h] at hy; exact hy
    · right
      rw [List.getElem?_append_right h] at hy
      cases e : i - S.runs.length with
      | zero => rw [e] at hy; simp at hy; exact ⟨by omega, hy.symm⟩
      | succ n => rw [e] at hy; simp at hy
  obtain ⟨a, b, c, d⟩ := g
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro q hq
    have hq' : pendb S q = true := by simpa [pendb] using hq
    refine ⟨hq', ?_⟩
    rw [cnt_push]
    have : rem ({ S with runs := S.runs ++ [nr] } : UState F) q = rem S q := rfl
    rw [this]
    by_cases h : outb q nr = true
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false, Bool.false_eq_true]; omega
  · intro m x r y hm hi hy
    have := b m x r hm hi
    simp only at hy
    rw [List.getElem?_append_left this] at hy
    exact a m x r y hm hi hy
  · intro m x r hm hi
    have := b m x r hm hi
    simp; omega
  · intro r y q hy hq
    rcases get r y hy with h | ⟨-, h⟩
    · exact c r y q h hq
    · subst h; exact hp q hq
  · intro r y hy hn
    rcases get r y hy with h | ⟨-, h⟩
    · exact d r y h hn
    · subst h; exact hr hn

/-- The end of RunTransition (sec-runtransition steps 5 and 6): a run that starts at once, or an
    intro without counterpart that waits with the initial state of the transition. -/
theorem Step.tail {S S3 : UState F} {k : Nat → Int} (s3 : Step S S3 k) (r : Nat) (nr : URun F)
    (hx : S3.runs[r]? = some nr) (ha : nr.aborted = false) (hn : nr.phase.isFin = false)
    (hcp : ∀ q, nr.cp = some q → q ≠ r ∧ Quiet S3 q) (b1 b2 : Bool) (cf : Motion.Config F) (el : Nat) :
    Step S (if b1 = true then (MotionU.startRun C S3 r, r) else if b2 = true then
      ((if cf.tick = true then S3.addLog el (.tick 0) else S3).setRun r
        (fun x => { x with styled := cf.css }), r) else (S3, r)).1 k := by
  cases b1
  · cases b2
    · exact s3
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      have s4 : Step S (if cf.tick = true then S3.addLog el (.tick 0) else S3) k :=
        Step.ite cf.tick ((s3.trans (Step.addLog s3.good _ _)).mono (fun _ _ _ => by simp))
          ((s3.trans (Step.refl s3.good)).mono (fun _ _ _ => by simp))
      have e4 : (if cf.tick = true then S3.addLog el (.tick 0) else S3).runs = S3.runs ∧
          (if cf.tick = true then S3.addLog el (.tick 0) else S3).pends = S3.pends := by
        split <;> exact ⟨rfl, rfl⟩
      generalize (if cf.tick = true then S3.addLog el (.tick 0) else S3) = S4 at s4 e4 ⊢
      refine (s4.trans (Step.setRun s4.good r _ ?_ ?_)).mono ?_
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro y _ q _; simp [outb]
      · intro _ _ _; simp
  · simp only [ite_true]
    exact (s3.trans (Step.startRun C s3.good r nr hx ha hn hcp)).mono (fun _ _ _ => by simp)

/-- RunTransition (sec-runtransition) with a counterpart that is a quiet run created before: the new
    run is the only change of the outstanding runs. -/
theorem Step.runTransition {S : UState F} (g : Good S) (el : Nat) (m : Option Nat) (c : Nat)
    (deferred intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → q < S.runs.length ∧ Quiet S q)
    (hp : ∀ q, pend = some q → q < S.pends.length)
    (hr : pend ≠ none → intro = false ∧ m.isSome) :
    Step S (runTransition C S el m c deferred intro cp pend).1
      (fun q => if outb q (⟨el, m, intro, c, cp, .wait (S.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)
        then 1 else 0) := by
  unfold MotionU.runTransition
  simp only
  have s1 : Step S (if deferred = true then S.addLog el (.deferred intro) else S) (fun _ => 0) :=
    Step.ite deferred (Step.addLog g _ _) (Step.refl g)
  have e1 : (if deferred = true then S.addLog el (.deferred intro) else S).runs = S.runs ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).pends = S.pends ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).now = S.now := by
    split <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if deferred = true then S.addLog el (.deferred intro) else S) = S1 at s1 e1 ⊢
  obtain ⟨er, ep, -⟩ := e1
  have hnr : ∀ q, (⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F).pend
      = some q → q < S1.pends.length := by rw [ep]; exact hp
  have s2 := s1.trans (Step.push s1.good _ hnr hr)
  have hlen : ∀ nr : URun F, ({ S1 with runs := S1.runs ++ [nr] } : UState F).runs[S1.runs.length]? = some nr := by
    intro nr; simp
  cases cp with
  | none =>
    simp only [Option.isNone_none, Bool.and_true]
    refine (Step.tail C s2 _ _ (hlen _) rfl rfl (fun q h => by cases h) _ _ _ _).mono
      (fun _ _ _ => by simp [outb, Phase.isFin])
  | some q =>
    simp only [Option.isNone_some, Bool.and_false]
    obtain ⟨h1, h2⟩ := hcp q rfl
    have hQ : Quiet ({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F) q := by
      intro y hy q' hq'
      simp only at hy
      rw [List.getElem?_append_left (by rw [er]; exact h1), er] at hy
      exact h2 y hy q' (by simpa [pendb, ep] using hq')
    have s3 := s2.trans (Step.setRun s2.good q (fun x => { x with active := false }) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun y hy q' hq' => by rw [hQ y hy q' hq']; simp [outb]))
    have hx3 := hlen (⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)
    have hne : q ≠ S1.runs.length := by rw [er]; omega
    have hx3' : (({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F).setRun q (fun x => { x with active := false })).runs[S1.runs.length]?
        = some ⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ := by
      simp only [UState.setRun, List.getElem?_modify, hx3, hne, ite_false]
      simp
    refine (Step.tail C s3 _ _ hx3' rfl rfl ?_ _ _ _ _).mono (fun _ _ _ => by simp [outb, Phase.isFin])
    intro q' hq'
    cases hq'
    refine ⟨hne, ?_⟩
    intro y hy q'' hq''
    obtain ⟨y0, hy0, e | ⟨-, e⟩⟩ := setRun_get _ q _ q y hy
    · subst e; exact hQ _ hy0 q'' (by simpa [pendb, UState.setRun] using hq'')
    · subst e; simp [outb]
/-- The effect of TransitionOut (sec-transitionout) reporting to the removal `p`: either the
    boundary fails (transition.fn.error), or the removal moves by one step: the closure is called
    at once (a manager without an `out` part, sec-transitionout step 2) or the manager has a new
    outstanding outro (step 4, which may finish at once). Once the boundary failed nothing
    happens. -/
structure OStep (S S' : UState F) (p : Nat) (k n : Int) : Prop where
  bal : BalK S S' (at1 p k)
  good : Good S'
  ml : S'.mgrs.length = S.mgrs.length
  pl : S'.pends.length = S.pends.length
  ok : S'.failed = false → S.failed = false ∧ k = n
  stuck : S.failed = true → S' = S

theorem OStep.of_step {S S' : UState F} {p : Nat} (hf : S.failed = false) (h : Step S S' (at1 p 1)) :
    OStep S S' p 1 1 :=
  ⟨h.bal, h.good, h.ml, h.pl, fun _ => ⟨hf, rfl⟩, fun e => by rw [hf] at e; cases e⟩

theorem OStep.transitionOut {S : UState F} (g : Good S) (m p : Nat) (hm : (S.mgrs[m]?).isSome)
    (hp : p < S.pends.length) : ∃ k, OStep S (transitionOut C S m p) p k 1 := by
  unfold MotionU.transitionOut
  by_cases hft : S.failed = true
  · refine ⟨0, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hft)]
    exact ⟨(Bal.refl S).mono' (fun q _ _ => by simp [at1]), g, rfl, rfl,
      (fun e => by rw [hft] at e; cases e), (fun _ => rfl)⟩
  have hf : S.failed = false := by simpa using hft
  rw [ite_eq_right_of_eq_false _ _ (eq_false hft)]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
  simp only [UState.mgr?, hx]
  cases hout : x.dir.isOut
  · simp only [Bool.not_false, ite_true]
    refine ⟨1, OStep.of_step hf ?_⟩
    refine ((Step.closure g p).trans (Step.setMgr (Step.closure g p).good m _ ?_)).mono ?_
    · intro _; exact Or.inl rfl
    · intro _ _ _; simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    -- the inert element and the record of a reused configuration
    have s2 : Step S (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)) (fun _ => 0) := by
      split
      · exact Step.of_eq g rfl rfl rfl rfl
      · exact Step.of_eq g rfl rfl rfl rfl
    have e2 : (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)).mgrs = S.mgrs ∧
        (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)).failed = false := by
      split <;> exact ⟨rfl, hf⟩
    generalize (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)) = S2 at s2 e2 ⊢
    obtain ⟨s3, -, -⟩ := Step.getConfig C s2.good m
    have s3 := s2.trans s3
    have hf3 : (getConfig C S2 m).1.failed = false := by rw [s3.fl, hf]
    have hl3 : (getConfig C S2 m).1.pends.length = S.pends.length := s3.pl
    generalize getConfig C S2 m = R at s3 hf3 hl3 ⊢
    obtain ⟨S3, res⟩ := R
    simp only at s3 hf3 hl3 ⊢
    cases res with
    | none =>
      refine ⟨0, ⟨?_, s3.good.of_eq rfl rfl rfl, s3.ml, s3.pl, (fun e => by cases e),
        (fun e => by rw [hf] at e; cases e)⟩⟩
      exact (s3.bal.trans (Bal.of_eq (S' := { S3 with failed := true }) rfl rfl)).mono'
        (fun q _ _ => by simp [at1])
    | some cd =>
      obtain ⟨c, d⟩ := cd
      simp only
      refine ⟨1, OStep.of_step hf ?_⟩
      have hcp : ∀ q, (match S3.mgr? m with
          | some y => y.introRun
          | none => none) = some q → q < S3.runs.length ∧ Quiet S3 q := by
        intro q hq
        cases hy : S3.mgr? m with
        | none => rw [hy] at hq; cases hq
        | some y =>
          rw [hy] at hq
          exact ⟨s3.good.iv m y q hy hq, s3.good.quiet_intro m y hy q hq⟩
      have s4 := s3.trans (Step.runTransition C s3.good x.el (some m) c d false _ (some p) hcp
        (fun q e => by cases e; rw [hl3]; exact hp) (fun _ => ⟨rfl, rfl⟩))
      refine (s4.trans (Step.setMgr s4.good m _ ?_)).mono ?_
      · intro _; exact Or.inl rfl
      · intro q _ _
        by_cases e : q = p
        · subst e; simp [outb, at1, Phase.isFin]
        · simp [outb, at1, e, Ne.symm e, Phase.isFin]

theorem OStep.trans {S1 S2 S3 : UState F} {p : Nat} {k1 n1 k2 n2 : Int} (h1 : OStep S1 S2 p k1 n1)
    (h2 : OStep S2 S3 p k2 n2) : OStep S1 S3 p (k1 + k2) (n1 + n2) := by
  refine ⟨(h1.bal.trans h2.bal).mono' (fun q _ _ => ?_), h2.good, by rw [h2.ml, h1.ml],
    by rw [h2.pl, h1.pl], ?_, ?_⟩
  · simp only [at1]; split <;> omega
  · intro e
    obtain ⟨e2, k2e⟩ := h2.ok e
    obtain ⟨e1, k1e⟩ := h1.ok e2
    exact ⟨e1, by omega⟩
  · intro e
    have := h1.stuck e
    subst this
    exact h2.stuck e

/-- Step 4 of PauseTransitions (sec-pausetransitions): TransitionOut for each manager of the
    unit, reporting to the removal `p`. -/
theorem OStep.fold (p : Nat) : ∀ (ms : List Nat) (S : UState F), Good S →
    (∀ m ∈ ms, (S.mgrs[m]?).isSome) → p < S.pends.length →
    ∃ k, OStep S (ms.foldl (fun S m => MotionU.transitionOut C S m p) S) p k ms.length
  | [], S, g, _, _ => ⟨0, (Bal.refl S).mono' (fun q _ _ => by simp [at1]), g, rfl, rfl,
      (fun e => ⟨e, rfl⟩), (fun _ => rfl)⟩
  | m :: ms, S, g, hm, hp => by
    obtain ⟨k1, h1⟩ := OStep.transitionOut C g m p (hm m (by simp)) hp
    obtain ⟨k2, h2⟩ := OStep.fold p ms (MotionU.transitionOut C S m p) h1.good
      (fun m' hm' => by
        have := hm m' (by simp [hm'])
        have hl := h1.ml
        simp at this ⊢
        omega) (by rw [h1.pl]; exact hp)
    refine ⟨k1 + k2, ?_⟩
    have := h1.trans h2
    simp only [List.foldl_cons, List.length_cons]
    push_cast
    rw [Int.add_comm (ms.length : Int) 1]
    exact this

mutual
/-- Every entry of TransitionsOf (sec-transitionsof) is a manager of the state (that the list has
    no duplicates is not proved; the balance of `pauseUnit_counts` does not need it, since the
    counter is the length of the list and each entry performs TransitionOut once). -/
theorem tOfL_mgr (S : UState F) (d : Bool) : ∀ (ns : List INode) (m : Nat), m ∈ tOfL S d ns → (S.mgrs[m]?).isSome
  | [], m, h => by simp [tOfL] at h
  | .el _ ms kids :: rest, m, h => by
    simp only [tOfL, List.mem_append, List.mem_filter] at h
    rcases h with (⟨_, h⟩ | h) | h
    · revert h; simp only [UState.mgr?]; split <;> simp_all
    · exact tOfL_mgr S d kids m h
    · exact tOfL_mgr S d rest m h
  | .slot sc us :: rest, m, h => by
    simp only [tOfL, List.mem_append] at h
    rcases h with h | h
    · exact tOfU_mgr S (d && !sc) us m h
    · exact tOfL_mgr S d rest m h
theorem tOfU_mgr (S : UState F) (d : Bool) : ∀ (us : List IUnit) (m : Nat), m ∈ tOfU S d us → (S.mgrs[m]?).isSome
  | [], m, h => by simp [tOfU] at h
  | .mk _ st _ kids :: rest, m, h => by
    simp only [tOfU, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact tOfL_mgr S d kids m h
      · simp at h
    · exact tOfU_mgr S d rest m h
end

/-! ## PauseTransitions and the closure -/

/-- A new removal has no outstanding outros. -/
theorem cnt_new (S : UState F) (g : Good S) : cnt S S.pends.length = 0 := by
  unfold MotionU.cnt
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  have hx' : S.runs[i]? = some x := by rw [List.getElem?_eq_getElem hi, e]
  cases h : outb S.pends.length x
  · simp
  · simp only [outb, Bool.and_eq_true, beq_iff_eq] at h
    have := g.pl i x _ hx' h.1.1.1
    omega

/-- **PauseTransitions counts the outros** (sec-pausetransitions, transition.outro.wait): after
    PauseTransitions of a unit, unless the boundary failed, the new removal, while pending, has a
    counter equal to its number of outstanding outros (each of which calls the closure once when
    it finishes, `finishRun_closure`); the other removals keep their balance, and the facts hold. -/
theorem pauseUnit_counts (S : UState F) (g : Good S) (grp : Option Nat) (u : IUnit) :
    Good (pauseUnit C S grp u).1 ∧
    (∀ q, q ≠ S.pends.length → pendb (pauseUnit C S grp u).1 q = true →
      pendb S q = true ∧ rem (pauseUnit C S grp u).1 q + cnt S q = rem S q + cnt (pauseUnit C S grp u).1 q) ∧
    ((pauseUnit C S grp u).1.failed = false → pendb (pauseUnit C S grp u).1 S.pends.length = true →
      rem (pauseUnit C S grp u).1 S.pends.length = cnt (pauseUnit C S grp u).1 S.pends.length) := by
  obtain ⟨key, st, g0, kids⟩ := u
  unfold MotionU.pauseUnit
  simp only
  generalize hms : tOfL S true kids = ms
  have hmgr : ∀ m ∈ ms, (S.mgrs[m]?).isSome := by
    intro m hm; rw [← hms] at hm; exact tOfL_mgr S true kids m hm
  generalize hS1 : ({ S with pends := S.pends ++ [⟨ms.length, true, ms.isEmpty, S.view⟩] } : UState F) = S1
  have g1 : Good S1 := by
    subst hS1
    obtain ⟨a, b, c, d⟩ := g
    refine ⟨a, b, ?_, d⟩
    intro r x q hx hq
    have := c r x q hx hq
    simp; omega
  have hp1 : S.pends.length < S1.pends.length := by subst hS1; simp
  have get1 : ∀ q, q ≠ S.pends.length → pendb S1 q = pendb S q ∧ rem S1 q = rem S q := by
    intro q hq
    subst hS1
    rcases Nat.lt_or_ge q S.pends.length with h | h
    · simp [pendb, rem, List.getElem?_append_left h]
    · have h' : S.pends.length < q := by omega
      have e1 : S.pends[q]? = none := List.getElem?_eq_none (by omega)
      have e2 : (S.pends ++ [(⟨ms.length, true, ms.isEmpty, S.view⟩ : UPend)])[q]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [pendb, rem, e1, e2]
  have c1 : ∀ q, cnt S1 q = cnt S q := by intro q; subst hS1; rfl
  have r1 : rem S1 S.pends.length = ms.length := by subst hS1; simp [rem]
  have hm1 : ∀ m ∈ ms, (S1.mgrs[m]?).isSome := by subst hS1; exact hmgr
  obtain ⟨K, hK⟩ := OStep.fold C S.pends.length ms S1 g1 hm1 hp1
  refine ⟨hK.good, ?_, ?_⟩
  · intro q hq hq'
    obtain ⟨a, b⟩ := hK.bal q hq'
    obtain ⟨e1, e2⟩ := get1 q hq
    rw [e1] at a
    refine ⟨a, ?_⟩
    rw [e2, c1] at b
    simp only [at1, hq, ite_false] at b
    omega
  · intro hf hq
    obtain ⟨a, b⟩ := hK.bal _ hq
    obtain ⟨-, hk⟩ := hK.ok hf
    rw [c1, cnt_new S g, r1] at b
    simp only [at1, ite_true] at b
    omega

/-- The closure depends only on the removals. -/
theorem decr_pends {S S' : UState F} (h : S'.pends = S.pends) (p : Nat) :
    (MotionU.decr S' p).pends = (MotionU.decr S p).pends := by
  unfold MotionU.decr
  rw [h]
  split <;> (try split) <;> (try split) <;> simp [UState.setPend, h]

/-- FinishRun of an outro that reports to the removal `p` calls the closure of PauseTransitions on
    `p` (TransitionOut step 4.b). -/
theorem finishRun_outro_pends (S : UState F) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x)
    (ha : x.active = true) (m : Nat) (hm : x.mgr = some m) (hi : x.intro = false) (p : Nat)
    (hp : x.pend = some p) : (finishRun C S r).pends = (MotionU.decr S p).pends := by
  unfold MotionU.finishRun
  simp only [UState.run?, hx, ha, hm, hi, hp, Bool.not_true, Bool.false_eq_true, ite_false]
  apply decr_pends
  split <;> rfl

/-- **Each outro calls the closure once, when it finishes** (sec-pausetransitions step 4.a,
    sec-transitionout step 4.b, transition.outro.wait): when an outstanding outro of a pending
    removal whose counter is its number of outstanding outros finishes, `done` is called exactly
    when it was the last outstanding outro; otherwise the removal stays pending and the counter
    is still the number of outstanding outros. Every other pending removal keeps its balance. -/
theorem finishRun_closure (S : UState F) (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x)
    (p : Nat) (ho : outb p x = true) (hp : pendb S p = true) (hinv : rem S p = cnt S p) :
    (pendb (finishRun C S r) p = false ↔ cnt S p = 1) ∧
    (pendb (finishRun C S r) p = true → rem (finishRun C S r) p = cnt (finishRun C S r) p) ∧
    Bal S (finishRun C S r) := by
  have ho' := ho
  simp only [outb, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho'
  obtain ⟨⟨⟨hpend, hact⟩, hab⟩, hfin⟩ := ho'
  obtain ⟨hi, hmg⟩ := g.rp r x hx (by simp [hpend])
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hmg
  have st := Step.finishRun C g r x hx hab hfin
  have hpe := finishRun_outro_pends C S r x hx hact m hm hi p hpend
  have hc1 : 1 ≤ cnt S p := by
    unfold MotionU.cnt
    have hmem : x ∈ S.runs := List.mem_of_getElem? hx
    have := List.countP_pos_iff.mpr ⟨x, hmem, ho⟩
    omega
  have hpd : pendb (finishRun C S r) p = pendb (MotionU.decr S p) p := by simp [pendb, hpe]
  refine ⟨?_, ?_, st.bal⟩
  · obtain ⟨d1, d2, -⟩ := decr_pend S p hp
    rw [hpd]
    constructor
    · intro h
      rcases Nat.lt_or_ge 1 (cnt S p) with h1 | h1
      · have := (d2 (by omega)).1
        rw [h] at this; cases this
      · omega
    · intro h; exact d1 (by omega)
  · intro h
    obtain ⟨-, b⟩ := st.bal p h
    dsimp only at b
    omega

/-! ## Configurations and errors -/

/-- Step 1 of GetTransitionConfiguration (sec-gettransitionconfiguration) restated: once it has
    returned a configuration for a manager, the next call returns the same configuration and
    changes nothing. This is a property of the definition, not a theorem about reversal
    (transition.fn.reuse is not proved on this machine, sec-annex-d-render-motion-units-not-proved). -/
theorem getConfig_cached (S : UState F) (m : Nat) (cd : Nat × Bool)
    (h : (getConfig C S m).2 = some cd) (hm : (S.mgrs[m]?).isSome) :
    getConfig C (getConfig C S m).1 m = ((getConfig C S m).1, some cd) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
  revert h
  unfold MotionU.getConfig
  simp only [UState.mgr?, hx]
  cases hc : x.cfg with
  | some cd' => simp [hx, hc]
  | none =>
    simp only
    split
    · simp
    · intro h
      simp only [Option.some.injEq] at h
      subst h
      simp [UState.setMgr, UState.addLog, hx]

theorem abortOpt_failed (S : UState F) (o : Option Nat) : (MotionU.abortOpt S o).failed = S.failed := by
  cases o <;> rfl

theorem destroyEl_failed (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    (destroyEl S v iid ms).failed = S.failed := by
  have hf : ∀ (ms : List Nat) (S : UState F), (ms.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S).failed = S.failed := by
    intro ms
    induction ms with
    | nil => intro S; rfl
    | cons m ms ih =>
      intro S
      simp only [List.foldl_cons]
      rw [ih]
      simp only [UState.setMgr]
      split <;> simp [abortOpt_failed]
  unfold destroyEl
  simp only
  rw [← hf ms S]
  generalize (ms.foldl _ S) = T
  split <;> split <;> rfl

mutual
theorem destroyL_failed (S : UState F) (v : List (Nat × Val)) :
    ∀ (ns : List INode), (destroyL S v ns).failed = S.failed
  | [] => by simp [destroyL]
  | .el iid ms kids :: rest => by
    simp only [destroyL]
    rw [destroyL_failed _ v rest, destroyL_failed _ v kids, destroyEl_failed]
  | .slot _ us :: rest => by
    simp only [destroyL]
    rw [destroyL_failed _ v rest, destroyU_failed _ v us]
theorem destroyU_failed (S : UState F) (v : List (Nat × Val)) :
    ∀ (us : List IUnit), (destroyU S v us).failed = S.failed
  | [] => by simp [destroyU]
  | .mk _ st _ kids :: rest => by
    cases st <;> simp only [destroyU] <;> rw [destroyU_failed _ v rest, destroyL_failed _ v kids] <;> rfl
end

/-- The failure of the one boundary of the model restated (`failCheck`, `transitionIn` and
    `transitionOut` begin with it): after it, no removal is pending, the closure does nothing and
    TransitionIn and TransitionOut do nothing. This holds by the definitions; which boundary
    receives the exception (transition.fn.error) is not modelled, since the template has one
    boundary. -/
theorem failCheck_cancels (S : UState F) (h : S.failed = true) (p : Nat) :
    pendb (failCheck S) p = false ∧ MotionU.decr (failCheck S) p = failCheck S ∧
    (∀ m, transitionIn C (failCheck S) m = failCheck S) ∧
    (∀ m q, MotionU.transitionOut C (failCheck S) m q = failCheck S) := by
  have hp : pendb (failCheck S) p = false := by
    unfold MotionU.failCheck
    simp only [h, ite_true, pendb, List.getElem?_map]
    cases (destroyL S S.view S.tree).pends[p]? <;> simp
  have hf : (failCheck S).failed = true := by
    unfold MotionU.failCheck
    simp only [h, ite_true]
    rw [destroyL_failed S S.view S.tree, h]
  refine ⟨hp, decr_idle _ p hp, ?_, ?_⟩
  · intro m; unfold MotionU.transitionIn; simp [hf]
  · intro m q; unfold MotionU.transitionOut; simp [hf]

/-! ## The sweep of outro groups (transition.outro.each-group) -/

/-- Whether the removal `p` has called `done` and has not been cancelled (the condition of
    `unitDone`, sec-pausetransitions). -/
def doneAt (S : UState F) (p : Nat) : Bool :=
  match S.pends[p]? with
  | some x => x.live && x.done
  | none => false

theorem unitDone_eq (S : UState F) (u : IUnit) :
    unitDone S u = match u.st with | .leaving p => doneAt S p | .on => false := by
  unfold unitDone doneAt; rfl

/-- `S'` has no finished removal that `S` does not have: destruction only cancels removals
    (sec-destroyeffect); it never calls `done`. -/
def NoNewDone (S S' : UState F) : Prop := ∀ p, doneAt S' p = true → doneAt S p = true

theorem NoNewDone.refl (S : UState F) : NoNewDone S S := fun _ h => h

theorem NoNewDone.trans {S1 S2 S3 : UState F} (h1 : NoNewDone S1 S2) (h2 : NoNewDone S2 S3) :
    NoNewDone S1 S3 := fun p h => h1 p (h2 p h)

theorem NoNewDone.of_pends {S S' : UState F} (h : S'.pends = S.pends) : NoNewDone S S' := by
  intro p hp; unfold doneAt at *; rw [h] at hp; exact hp

theorem NoNewDone.cancel (S : UState F) (p : Nat) :
    NoNewDone S (S.setPend p (fun x => { x with live := false })) := by
  intro q hq
  unfold doneAt UState.setPend at *
  simp only [List.getElem?_modify] at hq
  cases h : S.pends[q]? with
  | none => rw [h] at hq; simp at hq
  | some x =>
    rw [h] at hq
    by_cases e : p = q
    · simp [e] at hq
    · simp [e] at hq; simpa using hq

theorem unitDone_mono {S S' : UState F} (h : NoNewDone S S') (u : IUnit) (hu : unitDone S' u = true) :
    unitDone S u = true := by
  rw [unitDone_eq] at *
  cases hs : u.st with
  | on => rw [hs] at hu; cases hu
  | leaving p => rw [hs] at hu; exact h p hu

theorem destroyEl_pends (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    (destroyEl S v iid ms).pends = S.pends := by
  have ha : ∀ (S : UState F) (o : Option Nat), (MotionU.abortOpt S o).pends = S.pends := by
    intro S o; cases o <;> rfl
  have hf : ∀ (ms : List Nat) (S : UState F), (ms.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S).pends = S.pends := by
    intro ms
    induction ms with
    | nil => intro S; rfl
    | cons m ms ih =>
      intro S
      simp only [List.foldl_cons]
      rw [ih]
      simp only [UState.setMgr]
      split <;> simp [ha]
  unfold destroyEl
  simp only
  rw [← hf ms S]
  generalize (ms.foldl _ S) = T
  split <;> split <;> rfl

mutual
/-- Destroying content never finishes a removal. -/
theorem destroyL_mono (S : UState F) (v : List (Nat × Val)) :
    ∀ (ns : List INode), NoNewDone S (destroyL S v ns)
  | [] => by simp only [destroyL]; exact NoNewDone.refl S
  | .el iid ms kids :: rest => by
    simp only [destroyL]
    exact ((NoNewDone.of_pends (destroyEl_pends S v iid ms)).trans
      (destroyL_mono _ v kids)).trans (destroyL_mono _ v rest)
  | .slot _ us :: rest => by
    simp only [destroyL]
    exact (destroyU_mono S v us).trans (destroyL_mono _ v rest)
theorem destroyU_mono (S : UState F) (v : List (Nat × Val)) :
    ∀ (us : List IUnit), NoNewDone S (destroyU S v us)
  | [] => by simp only [destroyU]; exact NoNewDone.refl S
  | .mk _ st _ kids :: rest => by
    cases st with
    | on =>
      simp only [destroyU]
      exact (destroyL_mono S v kids).trans (destroyU_mono _ v rest)
    | leaving p =>
      simp only [destroyU]
      exact ((NoNewDone.cancel S p).trans (destroyL_mono _ v kids)).trans (destroyU_mono _ v rest)
end

mutual
/-- The sweep never finishes a removal. -/
theorem sweepL_mono (S : UState F) : ∀ (ns : List INode), NoNewDone S (sweepL S ns).1
  | [] => by simp only [sweepL]; exact NoNewDone.refl S
  | .el iid ms kids :: rest => by
    simp only [sweepL]
    exact (sweepL_mono S kids).trans (sweepL_mono _ rest)
  | .slot sc us :: rest => by
    simp only [sweepL]
    exact (sweepU_mono S us us).trans (sweepL_mono _ rest)
theorem sweepU_mono (S : UState F) (all : List IUnit) :
    ∀ (us : List IUnit), NoNewDone S (sweepU S all us).1
  | [] => by simp only [sweepU]; exact NoNewDone.refl S
  | .mk k st g kids :: rest => by
    simp only [sweepU]
    split
    · exact (destroyL_mono S _ kids).trans (sweepU_mono _ all rest)
    · exact (sweepL_mono S kids).trans (sweepU_mono _ all rest)
end

/-- **Outro groups are removed together** (transition.outro.each-group, sec-createeachblock step
    3.f, sec-outros): while an item `v` of the outro group `g` of a block is not finished (its
    removal has not called `done`, or was cancelled), the sweep of the units of the block keeps
    every item of that group, with its key, its state and its group: no item of the group is
    destroyed, whether or not its own removal is finished, and also when the sweep of the
    content of other items cancels removals on the way (destruction never finishes a removal,
    `destroyL_mono`, `sweepU_mono`). -/
theorem sweepU_group (all : List IUnit) (g : Nat) (v : IUnit) (hv : v ∈ all) (hvg : v.grp = some g) :
    ∀ (us : List IUnit) (S : UState F), unitDone S v = false →
      ∀ u ∈ us, u.grp = some g → ∃ u' ∈ (sweepU S all us).2, u'.key = u.key ∧ u'.st = u.st ∧ u'.grp = u.grp
  | [], _, _, u, hu, _ => by simp at hu
  | .mk k st g' kids :: rest, S, hnd, u, hu, hug => by
    have blocked : removable S all (.mk k st g' kids) = true → g' ≠ some g := by
      intro h e
      have hg' : (IUnit.mk k st g' kids).grp = some g := e
      unfold removable at h
      rw [hg', Bool.and_eq_true, List.all_eq_true] at h
      have := h.2 v hv
      rw [hvg, hnd] at this
      simp at this
    simp only [sweepU]
    split
    · rename_i hrem
      rcases List.mem_cons.mp hu with e | e
      · subst e; exact absurd hug (blocked hrem)
      · have hnd' : unitDone (destroyL S (viewOf S (.mk k st g' kids)) kids) v = false := by
          cases h : unitDone (destroyL S (viewOf S (.mk k st g' kids)) kids) v
          · rfl
          · rw [unitDone_mono (destroyL_mono S _ kids) v h] at hnd; cases hnd
        exact sweepU_group all g v hv hvg rest _ hnd' u e hug
    · rcases List.mem_cons.mp hu with e | e
      · subst e; exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
      · have hnd' : unitDone (sweepL S kids).1 v = false := by
          cases h : unitDone (sweepL S kids).1 v
          · rfl
          · rw [unitDone_mono (sweepL_mono S kids) v h] at hnd; cases hnd
        obtain ⟨u', h1, h2⟩ := sweepU_group all g v hv hvg rest _ hnd' u e hug
        exact ⟨u', List.mem_cons_of_mem _ h1, h2⟩

end MotionU
end SvelteRender
