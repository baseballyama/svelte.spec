/-
  Annex D (SvelteStdlib, area "full"): the theorems on movements of a `Tween` that supersede each
  other (sec-tween-set) and on the `tweened` store (sec-legacy-tweened).
-/
import SvelteStdlib.FullTween

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullTween

open Lean.Grind Motion

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- The invariant of `Inv`, for the list of active tasks during a frame. -/
def LInv (tgt cur : F) (L : List (Task F)) : Prop :=
  (∀ t ∈ L.tail, t.started = false) ∧ (L = [] → cur = tgt) ∧ (∀ t, L.getLast? = some t → t.value = tgt)

theorem getLast?_app_cons {α : Type} (a : List α) (t : α) (r : List α) :
    (a ++ t :: r).getLast? = (t :: r).getLast? := by
  induction a with
  | nil => rfl
  | cons x a ih => cases a <;> simp_all [List.getLast?_cons]

theorem mem_tail_app_cons {α : Type} (a : List α) (t : α) (r : List α) (x : α) (hx : x ∈ r) :
    x ∈ (a ++ t :: r).tail := by
  cases a with
  | nil => simp [hx]
  | cons y a => simp [hx]

theorem started_kept_nil (tgt cur : F) (kept rest : List (Task F)) (t : Task F)
    (h : LInv tgt cur (kept ++ t :: rest)) (hs : t.started = true) : kept = [] := by
  cases kept with
  | nil => rfl
  | cons k ks =>
    have := h.1 t (by simp)
    rw [hs] at this; cases this

theorem linv_end (tgt : F) (rest : List (Task F)) (t : Task F)
    (hrest : ∀ x ∈ rest, x.started = false) (hlast : ∀ x, (t :: rest).getLast? = some x → x.value = tgt) :
    LInv tgt t.value rest := by
  refine ⟨fun x hx => hrest x (List.mem_of_mem_tail hx), fun he => ?_, fun x hx => ?_⟩
  · subst he; exact hlast t (by simp)
  · apply hlast; cases rest with
    | nil => simp at hx
    | cons y r => simp only [List.getLast?_cons] at hx ⊢; exact hx

theorem linv_cont (tgt x : F) (rest : List (Task F)) (t t' : Task F) (hv : t'.value = t.value)
    (hrest : ∀ x ∈ rest, x.started = false) (hlast : ∀ x, (t :: rest).getLast? = some x → x.value = tgt) :
    LInv tgt x (t' :: rest) := by
  refine ⟨fun y hy => hrest y (by simpa using hy), fun he => absurd he (List.cons_ne_nil _ _), fun y hy => ?_⟩
  cases rest with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy; rw [hv]; exact hlast t (by simp)
  | cons z r =>
    apply hlast
    simp only [List.getLast?_cons] at hy ⊢
    exact hy

/-- One task keeps the invariant. -/
theorem runTask_inv (tgt now cur : F) (kept rest : List (Task F)) (t : Task F)
    (h : LInv tgt cur (kept ++ t :: rest)) :
    LInv tgt (runTask .spec now cur kept t).1
      ((match (runTask .spec now cur kept t).2.2 with
        | some t' => (runTask .spec now cur kept t).2.1 ++ [t'] | none => (runTask .spec now cur kept t).2.1) ++ rest) := by
  have hrest : ∀ x ∈ rest, x.started = false := fun x hx => h.1 x (mem_tail_app_cons _ _ _ x hx)
  have hlast := h.2.2
  rw [getLast?_app_cons] at hlast
  by_cases hlt : now < t.start
  · simp only [runTask, hlt, ite_true]
    simpa using h
  · cases hst : t.started
    · by_cases hd : t.dur < now - t.start
      · simp only [runTask, hlt, hst, hd, ite_false, ite_true, Bool.false_eq_true, List.nil_append]
        exact linv_end tgt rest t hrest hlast
      · simp only [runTask, hlt, hst, hd, ite_false, Bool.false_eq_true, List.nil_append,
          List.singleton_append]
        exact linv_cont tgt _ rest t _ rfl hrest hlast
    · have hk := started_kept_nil tgt cur kept rest t h hst
      subst hk
      by_cases hd : t.dur < now - t.start
      · simp only [runTask, hlt, hst, hd, ite_false, ite_true, List.nil_append]
        exact linv_end tgt rest t hrest hlast
      · simp only [runTask, hlt, hst, hd, ite_false, ite_true, List.nil_append, List.singleton_append]
        exact linv_cont tgt _ rest t _ rfl hrest hlast

/-- The tasks of a frame keep the invariant. -/
theorem runTasks_inv (tgt now cur : F) (kept rest : List (Task F)) (h : LInv tgt cur (kept ++ rest)) :
    LInv tgt (runTasks .spec now cur kept rest).1 (runTasks .spec now cur kept rest).2 := by
  induction rest generalizing cur kept with
  | nil => simpa [runTasks] using h
  | cons t rest ih =>
    simp only [runTasks]
    exact ih _ _ (runTask_inv tgt now cur kept rest t h)

theorem inv_iff (σ : St F) : Inv σ ↔ LInv σ.tgt σ.cur σ.tasks :=
  ⟨fun h => ⟨h.head, h.idle, h.lastv⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem frame_inv (σ : St F) (hi : Inv σ) (now : F) : Inv (frame .spec σ now) := by
  rw [inv_iff] at hi ⊢
  exact runTasks_inv σ.tgt now σ.cur [] σ.tasks (by simpa using hi)

theorem set_inv (σ : St F) (hi : Inv σ) (now v d dur : F) (e : F → F) : Inv (set .spec σ now v d dur e) := by
  unfold set
  split
  · exact ⟨fun t ht => by simp at ht, fun _ => rfl, fun t ht => by simp at ht⟩
  · refine ⟨fun t ht => ?_, fun he => by simp at he, fun t ht => ?_⟩
    · cases hts : σ.tasks with
      | nil => rw [hts] at ht; simp at ht
      | cons x xs =>
        rw [hts] at ht
        simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | ht
        · exact hi.head t (by rw [hts]; exact ht)
        · subst ht; rfl
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at ht
      subst ht; rfl

/-- The invariant holds in every state reached from a new `Tween`. -/
theorem inv_run (v : F) (es : List (Ev F)) : Inv (run .spec (init v) es) := by
  suffices ∀ σ, Inv σ → Inv (run .spec σ es) from this _ ⟨fun t ht => by simp [init] at ht, fun _ => rfl, fun t ht => by simp [init] at ht⟩
  induction es with
  | nil => exact fun σ h => h
  | cons e es ih =>
    intro σ h
    apply ih
    cases e with
    | set now v d dur ease => exact set_inv σ h now v d dur ease
    | frame now => exact frame_inv σ h now

/-- lib.motion.tween.supersede and lib.motion.tween.duration-zero (with lib.motion.tween.end): in
    every state reached from a new `Tween` by any `set` calls and animation frames, when no
    movement is active, `current` is the target of the last `set`. -/
theorem idle_target (v : F) (es : List (Ev F)) (h : (run .spec (init v) es).tasks = []) :
    (run .spec (init v) es).cur = (run .spec (init v) es).tgt :=
  (inv_run v es).idle h

theorem runTasks_append (pol : Pol) (now cur : F) (kept a b : List (Task F)) :
    runTasks pol now cur kept (a ++ b) =
      runTasks pol now (runTasks pol now cur kept a).1 (runTasks pol now cur kept a).2 b := by
  induction a generalizing cur kept with
  | nil => rfl
  | cons t a ih => simp only [List.cons_append, runTasks]; exact ih _ _

theorem runTasks_inv_suffix (tgt now cur : F) (kept a b : List (Task F)) (h : LInv tgt cur (kept ++ a ++ b)) :
    LInv tgt (runTasks .spec now cur kept a).1 ((runTasks .spec now cur kept a).2 ++ b) := by
  induction a generalizing cur kept with
  | nil => simpa [runTasks] using h
  | cons t a ih =>
    simp only [runTasks]
    apply ih
    have := runTask_inv tgt now cur kept (a ++ b) t (by simpa using h)
    rw [List.append_assoc]; exact this

/-- lib.motion.tween.end and lib.motion.tween.supersede: in a frame later than the end of the
    movement of the last `set` (whose duration is not 0), every movement ends and `current` is the
    target. -/
theorem frame_done (σ : St F) (hi : Inv σ) (now : F) (t : Task F) (ht : σ.tasks.getLast? = some t)
    (hd : 0 < t.dur) (hnow : t.start + t.dur < now) :
    (frame .spec σ now).tasks = [] ∧ (frame .spec σ now).cur = σ.tgt := by
  obtain ⟨pre, hpre⟩ : ∃ pre, σ.tasks = pre ++ [t] := List.getLast?_eq_some_iff.mp ht
  have hv := hi.lastv t ht
  rw [inv_iff] at hi
  have hl := runTasks_inv_suffix σ.tgt now σ.cur [] pre [t] (by rw [hpre] at hi; simpa using hi)
  have hge : ¬ now < t.start := by grind
  have hend : t.dur < now - t.start := by grind
  simp only [frame, hpre, runTasks_append]
  generalize runTasks .spec now σ.cur [] pre = r at hl
  cases hst : t.started
  · simp [runTasks, runTask, hge, hst, hend, hv]
  · have hk := started_kept_nil _ _ r.2 [] t hl hst
    simp [runTasks, runTask, hge, hst, hend, hk, hv]

/-! ### The `tweened` store -/

theorem runTaskT_eq (now cur : F) (kept : List (Task F)) (t : Task F) (h : t.started = true → kept = []) :
    runTaskT now cur kept t = runTask .spec now cur kept t := by
  unfold runTaskT runTask
  by_cases hlt : now < t.start
  · simp [hlt]
  · cases hst : t.started
    · simp [hlt, hst]
    · have := h hst; subst this; simp [hlt, hst]

theorem runTasksT_eq (tgt now cur : F) (kept rest : List (Task F)) (h : LInv tgt cur (kept ++ rest)) :
    runTasksT now cur kept rest = runTasks .spec now cur kept rest := by
  induction rest generalizing cur kept with
  | nil => rfl
  | cons t rest ih =>
    simp only [runTasksT, runTasks]
    rw [runTaskT_eq now cur kept t (started_kept_nil tgt cur kept rest t h)]
    exact ih _ _ (runTask_inv tgt now cur kept rest t h)

/-- lib.motion.legacy.tweened.frames and lib.motion.legacy.tweened.promise: for values that are
    numbers, a `tweened` store goes through the same values as a `Tween` with the same `set` calls
    and animation frames (step 7.c, which aborts the earlier movements in every frame, aborts
    nothing after the first frame of a movement, by the invariant). The theorem is about the
    values only: that the subscribers of the store are called with those of them that differ from
    the previous one follows from StoreSet (sec-storeset, SafeNotEqual of numbers other than NaN),
    and is not stated here. -/
theorem tweened_eq_tween (v : F) (es : List (Ev F)) : runT (init v) es = run .spec (init v) es := by
  suffices ∀ σ, Inv σ → runT σ es = run .spec σ es from
    this _ ⟨fun t ht => by simp [init] at ht, fun _ => rfl, fun t ht => by simp [init] at ht⟩
  induction es with
  | nil => intro σ _; rfl
  | cons e es ih =>
    intro σ hi
    have hs : stepT σ e = step .spec σ e := by
      cases e with
      | set now v d dur ease => rfl
      | frame now =>
        simp only [stepT, step, frameT, frame]
        rw [runTasksT_eq σ.tgt now σ.cur [] σ.tasks (by rw [inv_iff] at hi; simpa using hi)]
    simp only [runT, run, hs]
    apply ih
    cases e with
    | set now v d dur ease => exact set_inv σ hi now v d dur ease
    | frame now => exact frame_inv σ hi now

/-! ### The reference implementation -/

/-- The program of the note of sec-tween-set: `set(100)` at time 0 (A, duration 400), `set(-100,
    { delay: 5000 })` at time 100 (B), `set(0, { duration: 50 })` at time 200 (C), with linear
    easing, and animation frames at 16, 116, 216, 266, 300 and 500 ms. -/
def supersedeProgram : List (Ev Rat) :=
  [.set 0 100 0 400 id, .frame 16, .set 100 (-100) 5000 400 id, .frame 116, .set 200 0 0 50 id,
   .frame 216, .frame 266, .frame 300, .frame 500]

/-- The divergence of the reference implementation (the note of sec-tween-set, Annex F): in the
    machine of the reference, C stops B but not A, and after every movement has ended `current`
    is 100 while `target` is 0; in the machine of this document `current` is 0. -/
theorem ref_supersede_diverges :
    (run .ref (init 0) supersedeProgram).tasks.isEmpty = true ∧
      (run .ref (init 0) supersedeProgram).cur = 100 ∧ (run .ref (init 0) supersedeProgram).tgt = 0 ∧
      (run .spec (init 0) supersedeProgram).tasks.isEmpty = true ∧
      (run .spec (init 0) supersedeProgram).cur = 0 := by
  decide +kernel

end FullTween
end SvelteStdlib
