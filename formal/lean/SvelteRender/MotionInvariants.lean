/-
  Annex D.6 (SvelteRender), area render-motion: theorems about the machine of
  `MotionMachine.lean` as a whole, over its own functions:

  * the closure of PauseTransitions (`decr`) removes the branch at its n-th call and not before
    (sec-pausetransitions, transition.outro.wait);
  * a removal that ResumeTransitions cancelled stays cancelled through every later flush and
    animation frame of the machine, so its closure never removes the branch
    (sec-resumetransitions, transition.outro.resume);
  * the intros that `instList` schedules are those that MaybeScheduleIntro schedules
    (sec-maybescheduleintro, transition.intro.local, transition.intro.global), and `mount` with
    the intro option false starts no run (transition.intro.mount-option,
    transition.intro.hydrate-option).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion.
-/
import SvelteRender.MotionProofs

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Motion

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [Lean.Grind.OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The closure of PauseTransitions (sec-pausetransitions) -/

/-- The state after `k` calls of the closure of the pending removal `p` of PauseTransitions
    (sec-pausetransitions step 4.a), with nothing else happening in between. -/
def decrN (C : MCtx F) (S : MSt F) (p : Nat) : Nat → MSt F
  | 0 => S
  | k + 1 => decr C (decrN C S p k) p

theorem setPend_pends_self (S : MSt F) (p : Nat) (f : MPend → MPend) (x : MPend)
    (hp : S.pends[p]? = some x) : (S.setPend p f).pends[p]? = some (f x) := by
  simp [MSt.setPend, hp]

theorem setPend_pends_other (S : MSt F) (p q : Nat) (f : MPend → MPend) (h : q ≠ p) :
    (S.setPend q f).pends[p]? = S.pends[p]? := by
  simp only [MSt.setPend, List.getElem?_modify, h, ite_false]
  cases S.pends[p]? <;> rfl

/-- **The branch stays until the last outro has finished** (transition.outro.wait,
    sec-pausetransitions): while fewer than `remaining` closures of a live pending removal have
    been called, the machine has only decremented its counter: the blocks, the elements and the
    runs are unchanged, so the branch is still in the document. -/
theorem decr_before_last (C : MCtx F) (S : MSt F) (p : Nat) (x : MPend)
    (hp : S.pends[p]? = some x) (hl : x.live = true) :
    ∀ k, k < x.remaining →
      (decrN C S p k).blks = S.blks ∧ (decrN C S p k).els = S.els ∧ (decrN C S p k).runs = S.runs ∧
        (decrN C S p k).pends[p]? = some { x with remaining := x.remaining - k }
  | 0, _ => by simp [decrN, hp]
  | k + 1, hk => by
    obtain ⟨h1, h2, h3, h4⟩ := decr_before_last C S p x hp hl k (by omega)
    have hnot : ¬ ({ x with remaining := x.remaining - k } : MPend).remaining ≤ 1 := by
      simp only; omega
    simp only [decrN, decr, h4, hl, hnot, ite_false, ite_true]
    refine ⟨h1, h2, h3, ?_⟩
    rw [setPend_pends_self _ _ _ _ h4]
    simp only [Option.some.injEq]
    obtain ⟨xb, xr, xl⟩ := x
    simp only at hl ⊢
    subst hl
    rw [Nat.sub_sub]

/-- **The branch is removed by the last closure** (transition.outro.wait, sec-pausetransitions
    step 4.a): the `remaining`-th call of the closure of a live pending removal calls `done`, which
    destroys the branch and leaves the block showing nothing. -/
theorem decr_last_removes (C : MCtx F) (S : MSt F) (p : Nat) (x : MPend)
    (hp : S.pends[p]? = some x) (hl : x.live = true) (hr : 0 < x.remaining) :
    (decrN C S p x.remaining).blk x.blk = some .off := by
  obtain ⟨_, _, _, h4⟩ := decr_before_last C S p x hp hl (x.remaining - 1) (by omega)
  have hle : ({ x with remaining := x.remaining - (x.remaining - 1) } : MPend).remaining ≤ 1 := by
    simp only; omega
  have hn : x.remaining = (x.remaining - 1) + 1 := by omega
  rw [hn, decrN, decr, h4]
  simp only [hl, hle, ite_true, removeBranch, MSt.blk, MSt.setBlk, List.lookup_cons, beq_self_eq_true]

/-! ## A cancelled removal stays cancelled (sec-resumetransitions) -/

/-- The pending removal `p` exists and has been cancelled (sec-resumetransitions, or the
    destruction of an enclosing branch, sec-destroyeffect). -/
def Cancelled (S : MSt F) (p : Nat) : Prop := ∃ x, S.pends[p]? = some x ∧ x.live = false

theorem Cancelled.of_pends {S S' : MSt F} {p : Nat} (h : S'.pends = S.pends)
    (hc : Cancelled S p) : Cancelled S' p := by
  unfold Cancelled at *; rw [h]; exact hc

theorem Cancelled.setPend {S : MSt F} {p q : Nat} {f : MPend → MPend}
    (hf : ∀ x : MPend, x.live = false → (f x).live = false) (hc : Cancelled S p) :
    Cancelled (S.setPend q f) p := by
  obtain ⟨x, hx, hl⟩ := hc
  by_cases hq : q = p
  · subst hq; exact ⟨f x, setPend_pends_self _ _ _ _ hx, hf x hl⟩
  · exact ⟨x, by rw [setPend_pends_other _ _ _ _ hq, hx], hl⟩

theorem foldl_pends {α : Type} (g : MSt F → α → MSt F) (hg : ∀ S a, (g S a).pends = S.pends) :
    ∀ (l : List α) (S : MSt F), (l.foldl g S).pends = S.pends
  | [], _ => rfl
  | a :: l, S => by simp only [List.foldl_cons]; rw [foldl_pends g hg l, hg]

theorem foldl_cancelled {α : Type} {p : Nat} (g : MSt F → α → MSt F)
    (hg : ∀ S a, Cancelled S p → Cancelled (g S a) p) :
    ∀ (l : List α) (S : MSt F), Cancelled S p → Cancelled (l.foldl g S) p
  | [], _, h => h
  | a :: l, S, h => by simp only [List.foldl_cons]; exact foldl_cancelled g hg l _ (hg S a h)

theorem abortOpt_pends (S : MSt F) (o : Option Nat) : (abortOpt S o).pends = S.pends := by
  cases o <;> rfl

theorem stopRuns_pends (S : MSt F) (m : Nat) : (stopRuns S m).pends = S.pends := by
  unfold stopRuns
  refine foldl_pends _ (fun S r => ?_) _ S
  split
  · split <;> rfl
  · rfl

theorem getConfig_pends (S : MSt F) (m : Nat) : (getConfig S m).pends = S.pends := by
  unfold getConfig; split
  · split <;> rfl
  · rfl

theorem ite_cancelled {c : Prop} [Decidable c] {a b : MSt F} {p : Nat}
    (ha : Cancelled a p) (hb : Cancelled b p) : Cancelled (if c then a else b) p := by
  split <;> assumption

theorem destroyList_cancelled {p : Nat} : ∀ (S : MSt F) (ts : List TNode),
    Cancelled S p → Cancelled (destroyList S ts) p
  | _, [], h => by simpa [destroyList] using h
  | S, .el id _ kids :: rest, h => by
    simp only [destroyList]
    apply destroyList_cancelled; apply destroyList_cancelled
    refine Cancelled.of_pends ?_ h
    show (List.foldl _ S (mgrsOf S id)).pends = S.pends
    apply foldl_pends
    intro S' m
    exact stopRuns_pends S' m
  | S, .ifb b _ kids :: rest, h => by
    simp only [destroyList]
    apply destroyList_cancelled
    refine Cancelled.of_pends (S := destroyList _ kids) rfl ?_
    apply destroyList_cancelled
    split
    · exact Cancelled.setPend (fun _ _ => rfl) h
    · exact h

theorem removeBranch_cancelled (C : MCtx F) (S : MSt F) (b p : Nat) (h : Cancelled S p) :
    Cancelled (removeBranch C S b) p :=
  Cancelled.of_pends (S := destroyList S _) rfl (destroyList_cancelled _ _ h)

theorem decr_cancelled_stays (C : MCtx F) (S : MSt F) (q p : Nat) (h : Cancelled S p) :
    Cancelled (decr C S q) p := by
  unfold decr
  split
  · split
    · split
      · exact removeBranch_cancelled _ _ _ _ (Cancelled.setPend (fun _ _ => rfl) h)
      · exact Cancelled.setPend (fun _ h => h) h
    · exact h
  · exact h

theorem finishRun_cancelled (C : MCtx F) (S : MSt F) (r p : Nat) (h : Cancelled S p) :
    Cancelled (finishRun C S r) p := by
  unfold finishRun
  split
  · exact h
  · dsimp only
    have h1 : ∀ S' : MSt F, S'.pends = S.pends → Cancelled S' p := fun S' e => Cancelled.of_pends e h
    have e0 : ∀ (c : Bool) (S' : MSt F) (el : Nat) (t : LogE F),
        (if c = true then S'.addLog el t else S').pends = S'.pends := by
      intro c S' el t; split <;> rfl
    refine ite_cancelled (h1 _ (by rw [e0]; rfl)) (ite_cancelled ?_ ?_)
    · apply h1
      simp only [MSt.setMgr]
      split <;> simp [abortOpt_pends, MSt.addLog, MSt.setRun, apply_ite MSt.pends]
    · split
      · exact decr_cancelled_stays _ _ _ _ (h1 _ (by simp [MSt.addLog, MSt.setRun, apply_ite MSt.pends]))
      · exact h1 _ (by simp [MSt.addLog, MSt.setRun, apply_ite MSt.pends])

theorem startRun_cancelled (C : MCtx F) (S : MSt F) (r p : Nat) (h : Cancelled S p) :
    Cancelled (startRun C S r) p := by
  unfold startRun
  split
  · exact h
  · dsimp only
    refine ite_cancelled ?_ ?_
    · exact finishRun_cancelled _ _ _ _
        (Cancelled.of_pends (by simp [MSt.setRun, abortOpt_pends, MSt.addLog]) h)
    · exact Cancelled.of_pends (by simp [MSt.setRun, abortOpt_pends, MSt.addLog]) h

theorem runTransition_cancelled (C : MCtx F) (S : MSt F) (m : Nat) (intro : Bool)
    (cp pend : Option Nat) (p : Nat) (h : Cancelled S p) :
    Cancelled (runTransition C S m intro cp pend).1 p := by
  have h' : ∀ S' : MSt F, S'.pends = S.pends → Cancelled S' p := fun S' e => Cancelled.of_pends e h
  unfold runTransition
  dsimp only
  repeat' split
  all_goals first
    | (apply startRun_cancelled; apply h'; simp [MSt.setRun])
    | (apply h'; simp [MSt.setRun, MSt.addLog])

theorem transitionIn_cancelled (C : MCtx F) (S : MSt F) (m p : Nat) (h : Cancelled S p) :
    Cancelled (transitionIn C S m) p := by
  unfold transitionIn
  repeat' split
  all_goals try dsimp only
  repeat' split
  all_goals first
    | exact Cancelled.of_pends (by simp [abortRun, MSt.setRun, MSt.addLog]) h
    | exact Cancelled.of_pends rfl (runTransition_cancelled _ _ _ _ _ _ _
         (Cancelled.of_pends (by simp [getConfig_pends, abortOpt_pends]) h))
    | exact Cancelled.of_pends rfl (runTransition_cancelled _ _ _ _ _ _ _
         (Cancelled.of_pends (by simp [getConfig_pends]) h))

theorem transitionOut_cancelled (C : MCtx F) (S : MSt F) (m q p : Nat) (h : Cancelled S p) :
    Cancelled (transitionOut C S m q) p := by
  unfold transitionOut
  repeat' split
  all_goals try dsimp only
  repeat' split
  all_goals first
    | exact h
    | exact Cancelled.of_pends rfl (decr_cancelled_stays _ _ _ _ h)
    | exact Cancelled.of_pends rfl (runTransition_cancelled _ _ _ _ _ _ _
         (Cancelled.of_pends (by simp [getConfig_pends]) h))

theorem instList_pends (ie : Bool) : ∀ (S : MSt F) (inn : Option Bool) (ts : List TNode),
    (instList S ie inn ts).1.pends = S.pends
  | _, _, [] => by simp [instList]
  | S, inn, .el id dirs kids :: rest => by
    simp only [instList]
    rw [instList_pends, instList_pends]
  | S, inn, .ifb b v kids :: rest => by
    simp only [instList]
    rw [instList_pends]
    split
    · rw [instList_pends]; rfl
    · rfl

theorem addBranch_cancelled (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode)
    (h : Cancelled S p) : Cancelled (addBranch C S b kids) p := by
  unfold addBranch
  dsimp only
  apply foldl_cancelled _ (fun S m h => transitionIn_cancelled C S m p h)
  exact Cancelled.of_pends (by rw [instList_pends]; rfl) h

theorem pauseBranch_cancelled (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode)
    (h : Cancelled S p) : Cancelled (pauseBranch C S b kids) p := by
  unfold pauseBranch
  dsimp only
  split
  · exact removeBranch_cancelled _ _ _ _ h
  · apply foldl_cancelled _ (fun S m h => transitionOut_cancelled C S m _ p h)
    obtain ⟨x, hx, hl⟩ := h
    refine ⟨x, ?_, hl⟩
    have hlt : p < S.pends.length := by
      rcases Nat.lt_or_ge p S.pends.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    simp only [MSt.setBlk]
    rw [List.getElem?_append_left hlt, hx]

/-- **ResumeTransitions cancels the removal** (sec-resumetransitions, transition.outro.resume):
    after `resumeBranch` the pending removal of the branch is cancelled. -/
theorem resumeBranch_cancels (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode) (x : MPend)
    (hp : S.pends[p]? = some x) : Cancelled (resumeBranch C S b p kids) p := by
  unfold resumeBranch
  dsimp only
  apply foldl_cancelled _ (fun S m h => transitionIn_cancelled C S m p h)
  exact ⟨{ x with live := false }, by
    simp only [MSt.setBlk]; exact setPend_pends_self _ _ _ _ hp, rfl⟩

theorem resumeBranch_cancelled (C : MCtx F) (S : MSt F) (b q p : Nat) (kids : List TNode)
    (h : Cancelled S p) : Cancelled (resumeBranch C S b q kids) p := by
  unfold resumeBranch
  dsimp only
  apply foldl_cancelled _ (fun S m h => transitionIn_cancelled C S m p h)
  exact Cancelled.of_pends (S := S.setPend q _) rfl (Cancelled.setPend (fun _ _ => rfl) h)

theorem updList_cancelled (C : MCtx F) {p : Nat} : ∀ (S : MSt F) (ts : List TNode),
    Cancelled S p → Cancelled (updList C S ts) p
  | _, [], h => by simpa [updList] using h
  | S, .el _ _ kids :: rest, h => by
    simp only [updList]
    exact updList_cancelled C _ rest (updList_cancelled C S kids h)
  | S, .ifb b v kids :: rest, h => by
    simp only [updList]
    apply updList_cancelled C _ rest
    split
    · split
      · exact updList_cancelled C S kids h
      · exact pauseBranch_cancelled C S b p kids h
    · split
      · exact addBranch_cancelled C S b p kids h
      · exact h
    · split
      · exact resumeBranch_cancelled C S b _ p kids h
      · exact h
    · exact h

theorem settle_cancelled (C : MCtx F) (T : F) {p : Nat} : ∀ (fuel : Nat) (S : MSt F),
    Cancelled S p → Cancelled (settle C S T fuel) p
  | 0, _, h => by simpa [settle] using h
  | fuel + 1, S, h => by
    unfold settle
    split
    · exact h
    · apply settle_cancelled C T fuel
      try dsimp only
      repeat' split
      all_goals first
        | exact startRun_cancelled _ _ _ _ (Cancelled.of_pends rfl h)
        | exact finishRun_cancelled _ _ _ _ (Cancelled.of_pends rfl h)
        | exact Cancelled.of_pends rfl h

/-- **A cancelled removal stays cancelled across an animation frame** (sec-resumetransitions):
    `frame` starts and finishes runs and calls `tick`, and never revives a cancelled removal. -/
theorem frame_cancelled (C : MCtx F) (S : MSt F) (T : F) (p : Nat) (h : Cancelled S p) :
    Cancelled (frame C S T) p := by
  unfold frame
  dsimp only
  apply foldl_cancelled
  · intro S' r h'
    refine Cancelled.of_pends ?_ h'
    repeat' split
    all_goals rfl
  · exact Cancelled.of_pends rfl (settle_cancelled C T _ S h)

/-- **A cancelled removal stays cancelled across a flush** (sec-resumetransitions): an update
    of the conditions (`setVar`), with the outros, intros and resumptions it performs and the
    runs it starts, never revives a cancelled removal. -/
theorem setVar_cancelled (C : MCtx F) (S : MSt F) (v : Nat) (val : Bool) (p : Nat)
    (h : Cancelled S p) : Cancelled (setVar C S v val) p := by
  unfold setVar
  dsimp only
  exact settle_cancelled C _ _ _ (updList_cancelled C _ _ (Cancelled.of_pends rfl h))

/-- **A cancelled removal never removes its branch** (transition.outro.resume,
    sec-resumetransitions: the `done` of the cancelled PauseTransitions is never called): when
    the removal `p` is cancelled, a later call of its closure (the [[OnFinish]] of one of its
    outros, which may still finish) leaves the state unchanged. -/
theorem decr_of_cancelled (C : MCtx F) (S : MSt F) (p : Nat) (h : Cancelled S p) :
    decr C S p = S := by
  obtain ⟨x, hx, hl⟩ := h
  exact decr_cancelled C S p x hx hl

/-- A sequence of steps of the machine: flushes that set a condition and animation frames. -/
inductive Step (F : Type) where
  | set (v : Nat) (val : Bool)
  | tick (T : F)

/-- The state after the steps (sec-annex-d-render-motion-executable: the steps of the command
    `motion`, without the frames at intermediate due times, which are also frames). -/
def runSteps (C : MCtx F) (S : MSt F) : List (Step F) → MSt F
  | [] => S
  | .set v val :: rest => runSteps C (setVar C S v val) rest
  | .tick T :: rest => runSteps C (frame C S T) rest

/-- **Resumption is permanent** (transition.outro.resume, sec-resumetransitions): once
    `resumeBranch` has cancelled the removal `p`, the closure of `p` does nothing after any
    sequence of later flushes and animation frames, so the outros that were started for that
    removal can no longer remove the branch. -/
theorem resume_never_removes (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode) (x : MPend)
    (hp : S.pends[p]? = some x) (steps : List (Step F)) :
    let S' := runSteps C (resumeBranch C S b p kids) steps
    decr C S' p = S' := by
  intro S'
  apply decr_of_cancelled
  suffices H : ∀ (steps : List (Step F)) (S : MSt F), Cancelled S p → Cancelled (runSteps C S steps) p from
    H steps _ (resumeBranch_cancels C S b p kids x hp)
  intro steps
  induction steps with
  | nil => intro S h; exact h
  | cons st rest ih =>
    intro S h
    cases st with
    | set v val => exact ih _ (setVar_cancelled C S v val p h)
    | tick T => exact ih _ (frame_cancelled C S T p h)

/-- **ResumeTransitions performs TransitionIn for TransitionsOf the branch**
    (sec-resumetransitions, transition.outro.resume): `resumeBranch` cancels the removal, shows
    the branch again, and performs TransitionIn, in document order, for the managers of the
    declarative TransitionsOf of the branch (`tOfSpec`, `tOf_eq_spec`). -/
theorem resumeBranch_spec (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode) :
    let S' := (S.setPend p (fun x => { x with live := false })).setBlk b .on
    resumeBranch C S b p kids = (tOfSpec S' true kids).foldl (transitionIn C) S' := by
  intro S'
  show List.foldl (transitionIn C) S' (tOf S' true kids) = _
  rw [tOf_eq_spec]

/-! ## MaybeScheduleIntro in `instList` and `mount` (sec-maybescheduleintro) -/

theorem instList_mgrs (ie : Bool) : ∀ (S : MSt F) (inn : Option Bool) (ts : List TNode),
    ∃ l, (instList S ie inn ts).1.mgrs = S.mgrs ++ l
  | _, _, [] => ⟨[], by simp [instList]⟩
  | S, inn, .el id dirs kids :: rest => by
    simp only [instList]
    obtain ⟨l1, h1⟩ := instList_mgrs ie
      { S with els := S.els ++ [id], mgrs := S.mgrs ++ dirs.map (fun d => ⟨id, d, true, false, none, none⟩) } inn kids
    obtain ⟨l2, h2⟩ := instList_mgrs ie (instList { S with els := S.els ++ [id], mgrs := S.mgrs ++ dirs.map (fun d => ⟨id, d, true, false, none, none⟩) } ie inn kids).1 inn rest
    exact ⟨_, by rw [h2, h1, List.append_assoc, List.append_assoc]⟩
  | S, inn, .ifb b v kids :: rest => by
    simp only [instList]
    split
    · obtain ⟨l1, h1⟩ := instList_mgrs ie (S.setBlk b .on) (some false) kids
      obtain ⟨l2, h2⟩ := instList_mgrs ie (instList (S.setBlk b .on) ie (some false) kids).1 inn rest
      exact ⟨_, by rw [h2, h1, List.append_assoc]; rfl⟩
    · obtain ⟨l2, h2⟩ := instList_mgrs ie (S.setBlk b .off) inn rest
      exact ⟨_, by rw [h2]; rfl⟩

theorem instList_mgr (ie : Bool) (S : MSt F) (inn : Option Bool) (ts : List TNode) (m : Nat)
    (x : MMgr) (h : S.mgr? m = some x) : (instList S ie inn ts).1.mgr? m = some x := by
  obtain ⟨l, hl⟩ := instList_mgrs ie S inn ts
  have hlt : m < S.mgrs.length := by
    rcases Nat.lt_or_ge m S.mgrs.length with h' | h'
    · exact h'
    · simp only [MSt.mgr?] at h; rw [List.getElem?_eq_none h'] at h; cases h
  simp only [MSt.mgr?, hl, List.getElem?_append_left hlt]
  exact h

/-- **The intros that the machine schedules are those of MaybeScheduleIntro**
    (sec-maybescheduleintro, transition.intro.global, transition.intro.local,
    transition.intro.mount-option): every manager that `instList` returns, and whose intro
    `mount` and `addBranch` therefore play, exists, IntrosEnabled is true, its directive has an
    intro, and it is global or its element is directly in the content (no nested block encloses
    it) and the innermost scoping block of the content has completed its first run or there is
    none (`inn`). -/
theorem instList_sound (ie : Bool) : ∀ (S : MSt F) (inn : Option Bool) (ts : List TNode) (m : Nat),
    m ∈ (instList S ie inn ts).2 → ∃ x, (instList S ie inn ts).1.mgr? m = some x ∧ ie = true ∧
      x.dir.isIn = true ∧ (x.dir.global = true ∨ ((x.el, []) ∈ elemsIn ts ∧ inn.getD true = true))
  | _, _, [], m, hm => by simp [instList] at hm
  | S, inn, .el id dirs kids :: rest, m, hm => by
    simp only [instList] at hm ⊢
    generalize hS1 : ({ S with els := S.els ++ [id], mgrs := S.mgrs ++ dirs.map (fun d => ⟨id, d, true, false, none, none⟩) } : MSt F) = S1 at hm ⊢
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · -- a manager of this element
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hm
      obtain ⟨i, ⟨hi, hd⟩, rfl⟩ := hm
      have hdi : ∃ d, dirs[i]? = some d := ⟨dirs[i], List.getElem?_eq_getElem hi⟩
      obtain ⟨d, hdd⟩ := hdi
      rw [hdd] at hd
      have hx : S1.mgr? (i + S.mgrs.length) = some ⟨id, d, true, false, none, none⟩ := by
        subst hS1
        simp only [MSt.mgr?]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hdd]
        rfl
      refine ⟨_, instList_mgr ie _ inn rest _ _ (instList_mgr ie _ inn kids _ _ hx), ?_⟩
      simp only [schedulesIntro, Bool.and_eq_true, Bool.or_eq_true] at hd
      obtain ⟨⟨hie, hin⟩, hg⟩ := hd
      refine ⟨hie, hin, ?_⟩
      rcases hg with hg | hg
      · exact Or.inl hg
      · exact Or.inr ⟨by simp [elemsIn], hg⟩
    · obtain ⟨x, hx, hie, hin, hg⟩ := instList_sound ie S1 inn kids m hm
      refine ⟨x, instList_mgr ie _ inn rest _ _ hx, hie, hin, ?_⟩
      rcases hg with hg | ⟨he, hg⟩
      · exact Or.inl hg
      · exact Or.inr ⟨by simp [elemsIn, he], hg⟩
    · obtain ⟨x, hx, hie, hin, hg⟩ := instList_sound ie _ inn rest m hm
      refine ⟨x, hx, hie, hin, ?_⟩
      rcases hg with hg | ⟨he, hg⟩
      · exact Or.inl hg
      · exact Or.inr ⟨by simp [elemsIn, he], hg⟩
  | S, inn, .ifb b v kids :: rest, m, hm => by
    simp only [instList] at hm ⊢
    split at hm
    · rename_i hv
      simp only [hv, ite_true] at ⊢
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨x, hx, hie, hin, hg⟩ := instList_sound ie _ (some false) kids m hm
        refine ⟨x, instList_mgr ie _ inn rest _ _ hx, hie, hin, ?_⟩
        rcases hg with hg | ⟨_, hg⟩
        · exact Or.inl hg
        · simp at hg
      · obtain ⟨x, hx, hie, hin, hg⟩ := instList_sound ie _ inn rest m hm
        refine ⟨x, hx, hie, hin, ?_⟩
        rcases hg with hg | ⟨he, hg⟩
        · exact Or.inl hg
        · exact Or.inr ⟨by simp [elemsIn, he], hg⟩
    · rename_i hv
      simp only [hv] at ⊢
      simp only [List.nil_append] at hm
      obtain ⟨x, hx, hie, hin, hg⟩ := instList_sound ie _ inn rest m hm
      refine ⟨x, hx, hie, hin, ?_⟩
      rcases hg with hg | ⟨he, hg⟩
      · exact Or.inl hg
      · exact Or.inr ⟨by simp [elemsIn, he], hg⟩

theorem instList_runs_log (ie : Bool) : ∀ (S : MSt F) (inn : Option Bool) (ts : List TNode),
    (instList S ie inn ts).1.runs = S.runs ∧ (instList S ie inn ts).1.log = S.log
  | _, _, [] => by simp [instList]
  | S, inn, .el id dirs kids :: rest => by
    simp only [instList]
    obtain ⟨a1, a2⟩ := instList_runs_log ie
      { S with els := S.els ++ [id], mgrs := S.mgrs ++ dirs.map (fun d => ⟨id, d, true, false, none, none⟩) } inn kids
    obtain ⟨b1, b2⟩ := instList_runs_log ie (instList { S with els := S.els ++ [id], mgrs := S.mgrs ++ dirs.map (fun d => ⟨id, d, true, false, none, none⟩) } ie inn kids).1 inn rest
    exact ⟨by rw [b1, a1], by rw [b2, a2]⟩
  | S, inn, .ifb b v kids :: rest => by
    simp only [instList]
    split
    · obtain ⟨a1, a2⟩ := instList_runs_log ie (S.setBlk b .on) (some false) kids
      obtain ⟨b1, b2⟩ := instList_runs_log ie (instList (S.setBlk b .on) ie (some false) kids).1 inn rest
      exact ⟨by rw [b1, a1]; rfl, by rw [b2, a2]; rfl⟩
    · obtain ⟨b1, b2⟩ := instList_runs_log ie (S.setBlk b .off) inn rest
      exact ⟨by rw [b1]; rfl, by rw [b2]; rfl⟩

/-- **With the intro option false, `mount` and `hydrate` play no intro**
    (transition.intro.mount-option, transition.intro.hydrate-option): `mount` with `intro` false
    starts no run and calls no transition function, emits no event and calls no `tick`. -/
theorem mount_no_intro (C : MCtx F) : (mount C false).runs = [] ∧ (mount C false).log = [] := by
  have hnil : (instList (⟨0, [], [], [], [], [], [], [], [], [], []⟩ : MSt F) false none C.prog).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    obtain ⟨_, _, hie, _⟩ := instList_sound false _ none C.prog m hm
    cases hie
  obtain ⟨h1, h2⟩ := instList_runs_log false (⟨0, [], [], [], [], [], [], [], [], [], []⟩ : MSt F) none C.prog
  unfold mount
  simp only [hnil, List.foldl_nil]
  unfold settle fuelOf
  simp only [nextDue, MSt.run?, h1, List.length_nil, List.range_zero, List.foldl_nil]
  exact ⟨trivial, h2⟩

/-- **At the top level of the component, local intros play at mount** (transition.intro.local:
    there is no enclosing scoping block, sec-maybescheduleintro step 2): with the intro option
    true, `instList` at the top level schedules the intro of every directive with an intro of an
    element directly at the top level, local or global. -/
theorem mount_top_level_intro (S : MSt F) (id : Nat) (dirs : List TDir) (kids rest : List TNode)
    (i : Nat) (d : TDir) (hd : dirs[i]? = some d) (hin : d.isIn = true) :
    i + S.mgrs.length ∈ (instList S true none (.el id dirs kids :: rest)).2 := by
  simp only [instList, List.mem_append]
  left; left
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨i, ⟨?_, ?_⟩, rfl⟩
  · rcases Nat.lt_or_ge i dirs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hd; cases hd
  · simp [hd, schedulesIntro, hin]

end Motion
end SvelteRender
