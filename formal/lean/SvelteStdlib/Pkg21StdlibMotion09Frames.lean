/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: frame tasks (sec-frame-tasks), for any object that uses them.

  A `Host` is the object with its frame tasks and the log of the callbacks that were called, each with the time that it got. The
  callback is a parameter: it changes the object and its own variables, may abort tasks, and returns whether it continues. The
  order of the callbacks in a frame is implementation-defined (Annex E), so a frame has a schedule, any list of tasks.
  The class `Tween` of Pkg21StdlibMotion09.lean is an instance.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion07

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-- A frame task (sec-frame-tasks): the variables of [[Callback]], [[Active]] and [[Promise]]. -/
structure Task (C : Type) where
  cb : C
  active : Bool
  promise : PState

/-- An object with the frame tasks created so far, in order, and the calls of their callbacks: the task and the time. (sec-frame-tasks) -/
structure Host (S C : Type) where
  obj : S
  tasks : List (Task C)
  calls : List (Nat × Dbl)

/-- What a callback does: the object and the variables of the callback afterwards, the tasks that it aborts, and the Boolean that it
    returns. (sec-frame-tasks) -/
structure Ret (S C : Type) where
  obj : S
  cb : C
  aborts : List Nat
  more : Bool

/-- The callback of a task, for its index, the time, the object and its variables; `none` when it throws. (sec-frame-tasks) -/
abbrev Callback (S C : Type) := Nat → Dbl → S → C → Option (Ret S C)

variable {S C : Type}

/-- CreateFrameTask(callback) (sec-createframetask). -/
def create (h : Host S C) (c : C) : Host S C := { h with tasks := h.tasks ++ [⟨c, true, .pending⟩] }

/-- AbortFrameTask(task) (sec-abortframetask). -/
def abort (h : Host S C) (i : Nat) : Host S C := { h with tasks := h.tasks.modify i fun t => { t with active := false } }

/-- The task after its callback: [[Active]] becomes false and [[Promise]] is resolved if the callback returned false.
    (sec-runframetasks) -/
def finish (r : Ret S C) (t : Task C) : Task C :=
  if r.more then { t with cb := r.cb } else ⟨r.cb, false, if t.promise = .pending then .fulfilled else t.promise⟩

/-- RunFrameTask(task, now) for the task `i`, if it is active; `none` when the callback throws. (sec-runframetasks) -/
def runTask (cb : Callback S C) (now : Dbl) (h : Host S C) (i : Nat) : Option (Host S C) :=
  match h.tasks[i]? with
  | none => some h
  | some t =>
    if t.active then
      (cb i now h.obj t.cb).map fun r =>
        let h' := r.aborts.foldl abort { h with obj := r.obj, calls := h.calls ++ [(i, now)] }
        { h' with tasks := h'.tasks.modify i (finish r) }
    else some h

/-- RunFrameTasks (sec-runframetasks) with the tasks in the order of a schedule. What follows a callback that throws is
    implementation-defined, so the frame has no result then. -/
def runFrame (cb : Callback S C) (now : Dbl) : List Nat → Host S C → Option (Host S C)
  | [], h => some h
  | i :: is, h => (runTask cb now h i).bind (runFrame cb now is)

/-- What a program does with its frame tasks: create one, abort one, change the object, or let an animation frame run. (sec-frame-tasks) -/
inductive HOp (S C : Type) where
  | create (c : C)
  | abort (i : Nat)
  | obj (f : S → S)
  | frame (now : Dbl) (sched : List Nat)

/-- An animation frame. (sec-runframetasks) -/
def HOp.isFrame : HOp S C → Bool
  | .frame _ _ => true
  | _ => false

/-- One operation. (sec-frame-tasks) -/
def hstep (cb : Callback S C) (h : Host S C) : HOp S C → Option (Host S C)
  | .create c => some (Pkg21StdlibMotion09.create h c)
  | .abort i => some (Pkg21StdlibMotion09.abort h i)
  | .obj f => some { h with obj := f h.obj }
  | .frame now sched => runFrame cb now sched h

/-- A program; `none` when a callback throws. (sec-frame-tasks) -/
def hrun (cb : Callback S C) (h : Host S C) : List (HOp S C) → Option (Host S C)
  | [] => some h
  | op :: ops => (hstep cb h op).bind fun h => hrun cb h ops

/-! ### Pointwise descriptions -/

theorem create_get (h : Host S C) (c : C) (j : Nat) :
    (create h c).tasks[j]? = if j = h.tasks.length then some ⟨c, true, .pending⟩ else h.tasks[j]? := by
  simp only [create]
  by_cases hj : j < h.tasks.length
  · rw [List.getElem?_append_left hj, ite_eq_right (by omega)]
  · by_cases e : j = h.tasks.length
    · subst e; simp
    · rw [ite_eq_right e, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem aborts_get (l : List Nat) (h : Host S C) (j : Nat) :
    (l.foldl abort h).tasks[j]? = (h.tasks[j]?).map (fun t => if j ∈ l then { t with active := false } else t) := by
  induction l generalizing h with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    simp only [abort, List.getElem?_modify, List.mem_cons]
    cases h.tasks[j]? with
    | none => rfl
    | some t => by_cases e : i = j <;> by_cases m : j ∈ l <;> simp_all [eq_comm]

theorem aborts_rest (l : List Nat) (h : Host S C) :
    (l.foldl abort h).obj = h.obj ∧ (l.foldl abort h).calls = h.calls ∧ (l.foldl abort h).tasks.length = h.tasks.length := by
  induction l generalizing h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i l ih => simpa [abort] using ih (abort h i)

/-- What RunFrameTask does for an active task, task by task. (sec-runframetasks) -/
structure Ran (cb : Callback S C) (now : Dbl) (h h' : Host S C) (i : Nat) (t : Task C) (r : Ret S C) : Prop where
  at_i : h.tasks[i]? = some t
  act : t.active = true
  ret : cb i now h.obj t.cb = some r
  obj : h'.obj = r.obj
  calls : h'.calls = h.calls ++ [(i, now)]
  len : h'.tasks.length = h.tasks.length
  self : h'.tasks[i]? = some (finish r (if i ∈ r.aborts then { t with active := false } else t))
  other : ∀ j, j ≠ i → h'.tasks[j]? = (h.tasks[j]?).map (fun u => if j ∈ r.aborts then { u with active := false } else u)

/-- RunFrameTask does nothing for a task that is not active, and else calls its callback once. (sec-runframetasks) -/
theorem runTask_cases {cb : Callback S C} {now : Dbl} {h h' : Host S C} {i : Nat} (e : runTask cb now h i = some h') :
    (h' = h ∧ ∀ t, h.tasks[i]? = some t → t.active = false) ∨ ∃ t r, Ran cb now h h' i t r := by
  unfold runTask at e
  cases ht : h.tasks[i]? with
  | none => rw [ht] at e; exact .inl ⟨(Option.some.inj e).symm, fun t h => by cases h⟩
  | some t =>
    rw [ht] at e
    cases ha : t.active with
    | false => simp [ha] at e; exact .inl ⟨e.symm, fun u hu => by cases hu; exact ha⟩
    | true =>
      simp only [ha, ite_true, Option.map_eq_some_iff] at e
      obtain ⟨r, hr, e⟩ := e
      subst e
      have g := aborts_get r.aborts { h with obj := r.obj, calls := h.calls ++ [(i, now)] }
      have q := aborts_rest r.aborts { h with obj := r.obj, calls := h.calls ++ [(i, now)] }
      refine .inr ⟨t, r, ht, ha, hr, q.1, q.2.1, by simp [q.2.2], ?_, fun j hj => ?_⟩
      · simp only [List.getElem?_modify, g, ht]; simp
      · simp only [List.getElem?_modify, g]
        cases h.tasks[j]? <;> simp [Ne.symm hj]

theorem runFrame_append (cb : Callback S C) (now : Dbl) (l l' : List Nat) (h : Host S C) :
    runFrame cb now (l ++ l') h = (runFrame cb now l h).bind (runFrame cb now l') := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    simp only [List.cons_append, runFrame]
    cases runTask cb now h i with
    | none => rfl
    | some h => exact ih h

theorem hrun_append (cb : Callback S C) (l l' : List (HOp S C)) (h : Host S C) :
    hrun cb h (l ++ l') = (hrun cb h l).bind fun h => hrun cb h l' := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    simp only [List.cons_append, hrun]
    cases hstep cb h i with
    | none => rfl
    | some h => exact ih h

/-- What holds of the state before a frame and is kept by every callback holds after it. -/
theorem runFrame_ind {cb : Callback S C} {now : Dbl} {P : Host S C → Prop}
    (hs : ∀ h h' i, P h → runTask cb now h i = some h' → P h') :
    ∀ (l : List Nat) (h h' : Host S C), P h → runFrame cb now l h = some h' → P h' := by
  intro l
  induction l with
  | nil => intro h h' p e; cases e; exact p
  | cons i l ih =>
    intro h h' p e
    simp only [runFrame, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    exact ih h1 h' (hs h h1 i p e1) e2

/-! ### Stopped tasks -/

/-- The calls of the task `i` in the log. (sec-frame-tasks) -/
def callsOf (h : Host S C) (i : Nat) : List (Nat × Dbl) := h.calls.filter (fun c => c.1 == i)

theorem stopped_task {cb : Callback S C} {now : Dbl} {h h' : Host S C} {i j : Nat} {t : Task C}
    (ht : h.tasks[i]? = some t) (ha : t.active = false) (e : runTask cb now h j = some h') :
    h'.tasks[i]? = some t ∧ callsOf h' i = callsOf h i := by
  rcases runTask_cases e with ⟨rfl, _⟩ | ⟨u, r, R⟩
  · exact ⟨ht, rfl⟩
  · have hij : i ≠ j := by
      intro e; subst e
      have := R.at_i; rw [ht] at this; cases this
      exact absurd R.act (by simp [ha])
    refine ⟨?_, ?_⟩
    · rw [R.other i hij, ht]
      cases t; simp_all
    · simp [callsOf, R.calls, List.filter_append, Ne.symm hij]

theorem stopped_step {cb : Callback S C} {h h' : Host S C} {i : Nat} {t : Task C} {op : HOp S C}
    (ht : h.tasks[i]? = some t) (ha : t.active = false) (e : hstep cb h op = some h') :
    h'.tasks[i]? = some t ∧ callsOf h' i = callsOf h i := by
  cases op with
  | create c =>
    cases e
    refine ⟨?_, rfl⟩
    have : i < h.tasks.length := (List.getElem?_eq_some_iff.1 ht).1
    rw [create_get, ite_eq_right (by omega), ht]
  | abort j =>
    cases e
    refine ⟨?_, rfl⟩
    simp only [abort, List.getElem?_modify, ht]
    cases t; simp_all
  | obj f => cases e; exact ⟨ht, rfl⟩
  | frame now l =>
    exact runFrame_ind (P := fun x => x.tasks[i]? = some t ∧ callsOf x i = callsOf h i)
      (fun x x' j p q => have s := stopped_task p.1 ha q; ⟨s.1, s.2.trans p.2⟩) l h h' ⟨ht, rfl⟩ e

/-- lib.motion.frame.abort (any frame task that is not active): in every program that follows, with any callbacks, frames and aborts, it is
    not called, and nothing about it changes, its promise included. -/
theorem stopped_forever {cb : Callback S C} {h h' : Host S C} {i : Nat} {t : Task C} {ops : List (HOp S C)}
    (ht : h.tasks[i]? = some t) (ha : t.active = false) (e : hrun cb h ops = some h') :
    h'.tasks[i]? = some t ∧ callsOf h' i = callsOf h i := by
  induction ops generalizing h with
  | nil => cases e; exact ⟨ht, rfl⟩
  | cons op ops ih =>
    simp only [hrun, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    have s := stopped_step ht ha e1
    have := ih s.1 e2
    exact ⟨this.1, this.2.trans s.2⟩

/-- lib.motion.frame.abort: after AbortFrameTask of a task whose promise is pending, its callback is not called again and its promise is
    pending, in every program that follows. -/
theorem frame_abort {cb : Callback S C} {h h' : Host S C} {i : Nat} {t : Task C} (ops : List (HOp S C))
    (ht : h.tasks[i]? = some t) (hp : t.promise = .pending) (e : hrun cb h (.abort i :: ops) = some h') :
    callsOf h' i = callsOf h i ∧ (h'.tasks[i]?).map (·.promise) = some .pending := by
  simp only [hrun, hstep, Option.bind_some] at e
  have g : (abort h i).tasks[i]? = some { t with active := false } := by simp [abort, ht]
  have s := stopped_forever g rfl e
  exact ⟨s.2, by rw [s.1]; simp [hp]⟩

/-- lib.motion.frame.abort, for a task that a callback aborts during a frame: the same holds from the end of that callback. -/
theorem frame_abort_callback {cb : Callback S C} {h h1 h' : Host S C} {i j : Nat} {t u : Task C} {r : Ret S C} {now : Dbl}
    (R : Ran cb now h h1 j u r) (hij : i ≠ j) (hr : i ∈ r.aborts) (ht : h.tasks[i]? = some t) (hp : t.promise = .pending)
    {l : List Nat} {ops : List (HOp S C)} (e : (runFrame cb now l h1).bind (fun x => hrun cb x ops) = some h') :
    callsOf h' i = callsOf h i ∧ (h'.tasks[i]?).map (·.promise) = some .pending := by
  have g : h1.tasks[i]? = some { t with active := false } := by rw [R.other i hij, ht]; simp [hr]
  have s := stopped_forever (ops := .frame now l :: ops) g rfl e
  exact ⟨by rw [s.2]; simp [callsOf, R.calls, List.filter_append, Ne.symm hij], by rw [s.1]; simp [hp]⟩

/-! ### The first call -/

/-- Only existing tasks are in the log. (sec-frame-tasks) -/
def LogOk (h : Host S C) : Prop := ∀ c ∈ h.calls, c.1 < h.tasks.length

theorem logOk_task {cb : Callback S C} {now : Dbl} {h h' : Host S C} {i : Nat} (p : LogOk h) (e : runTask cb now h i = some h') : LogOk h' := by
  rcases runTask_cases e with ⟨rfl, _⟩ | ⟨t, r, R⟩
  · exact p
  · intro c hc
    rw [R.calls, List.mem_append, List.mem_singleton] at hc
    rw [R.len]
    rcases hc with hc | rfl
    · exact p c hc
    · exact (List.getElem?_eq_some_iff.1 R.at_i).1

theorem logOk_run {cb : Callback S C} {h h' : Host S C} {ops : List (HOp S C)} (p : LogOk h) (e : hrun cb h ops = some h') : LogOk h' := by
  induction ops generalizing h with
  | nil => cases e; exact p
  | cons op ops ih =>
    simp only [hrun, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    refine ih ?_ e2
    cases op with
    | create c => cases e1; intro c hc; have := p c hc; simp [create]; omega
    | abort i => cases e1; intro c hc; have := p c hc; simpa [abort] using this
    | obj f => cases e1; exact p
    | frame now l => exact runFrame_ind (P := LogOk) (fun _ _ _ => logOk_task) l h h1 p e1

/-- Without an animation frame no callback is called. (sec-frame-tasks) -/
theorem no_frame_no_call {cb : Callback S C} {h h' : Host S C} {ops : List (HOp S C)} (hf : ∀ op ∈ ops, op.isFrame = false)
    (e : hrun cb h ops = some h') : h'.calls = h.calls := by
  induction ops generalizing h with
  | nil => cases e; rfl
  | cons op ops ih =>
    simp only [hrun, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    rw [ih (fun o ho => hf o (by simp [ho])) e2]
    have := hf op (by simp)
    cases op with
    | create c => cases e1; rfl
    | abort i => cases e1; rfl
    | obj f => cases e1; rfl
    | frame now l => cases this

/-- A frame only appends calls of tasks that were active before it, with the time of the frame; each active task of the schedule is called, or
    was aborted by a callback that ran before it in the same frame. (sec-runframetasks) -/
theorem frame_calls {cb : Callback S C} {now : Dbl} {h h' : Host S C} {l : List Nat} (e : runFrame cb now l h = some h') :
    ∃ new, h'.calls = h.calls ++ new ∧
      (∀ c ∈ new, c.2 = now ∧ c.1 ∈ l ∧ ∃ t, h.tasks[c.1]? = some t ∧ t.active = true) ∧
      ∀ i ∈ l, ∀ t, h.tasks[i]? = some t → t.active = true →
        (i, now) ∈ new ∨ h'.tasks[i]? = some { t with active := false } := by
  induction l generalizing h with
  | nil => cases e; exact ⟨[], by simp, by simp, by simp⟩
  | cons j l ih =>
    simp only [runFrame, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    obtain ⟨new, c1, c2, c3⟩ := ih e2
    rcases runTask_cases e1 with ⟨rfl, hn⟩ | ⟨t, r, R⟩
    · refine ⟨new, c1, fun c hc => ?_, fun i hi t ht ha => ?_⟩
      · obtain ⟨a, b, d⟩ := c2 c hc; exact ⟨a, by simp [b], d⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact absurd ha (by simp [hn t ht])
        · exact c3 i hi t ht ha
    · refine ⟨(j, now) :: new, by rw [c1, R.calls]; simp, fun c hc => ?_, fun i hi u hu ha => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨rfl, by simp, t, R.at_i, R.act⟩
        · obtain ⟨a, b, v, hv, av⟩ := c2 c hc
          refine ⟨a, by simp [b], ?_⟩
          by_cases hcj : c.1 = j
          · rw [hcj]; exact ⟨t, R.at_i, R.act⟩
          · rw [R.other _ hcj] at hv
            obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 hv
            refine ⟨w, hw, ?_⟩
            split at e
            · subst e; cases av
            · subst e; exact av
      · by_cases hij : i = j
        · subst hij; exact .inl (by simp)
        · have hi : i ∈ l := by rcases List.mem_cons.1 hi with h | h; exact absurd h hij; exact h
          by_cases hab : i ∈ r.aborts
          · have g : h1.tasks[i]? = some { u with active := false } := by rw [R.other i hij, hu]; simp [hab]
            have := (stopped_step (op := .frame now l) g rfl e2).1
            exact .inr this
          · have g : h1.tasks[i]? = some u := by rw [R.other i hij, hu]; simp [hab]
            rcases c3 i hi u g ha with c | c
            · exact .inl (by simp [c])
            · exact .inr c

/-- lib.motion.frame.next-frame: CreateFrameTask calls no callback, and neither does anything else before the next animation frame. In that frame,
    whose schedule has every active task, the callback of the new task is called with the time of the frame, unless the task was aborted
    before its turn, and then it has not been called at all; a call at that time is its first one. -/
theorem frame_next_frame {cb : Callback S C} {h h1 h2 : Host S C} (hl : LogOk h) (c : C) {ops : List (HOp S C)}
    (hf : ∀ op ∈ ops, op.isFrame = false) (e1 : hrun cb h (.create c :: ops) = some h1)
    {now : Dbl} {l : List Nat} (hc : ∀ i t, h1.tasks[i]? = some t → t.active = true → i ∈ l) (e2 : hstep cb h1 (.frame now l) = some h2) :
    (create h c).calls = h.calls ∧ h1.calls = h.calls ∧ callsOf h1 h.tasks.length = [] ∧
    (∀ x ∈ callsOf h2 h.tasks.length, x = (h.tasks.length, now)) ∧
    ((h.tasks.length, now) ∈ callsOf h2 h.tasks.length ∨
      callsOf h2 h.tasks.length = [] ∧ ∃ t, h2.tasks[h.tasks.length]? = some t ∧ t.active = false) := by
  have k : h1.calls = h.calls := no_frame_no_call (fun op hop => by rcases List.mem_cons.1 hop with rfl | h; rfl; exact hf op h) e1
  have z : callsOf h1 h.tasks.length = [] := by
    simp only [callsOf, k, List.filter_eq_nil_iff]
    intro x hx; have := hl x hx; simp; omega
  obtain ⟨new, n1, n2, n3⟩ := frame_calls (h := h1) e2
  have z2 : callsOf h2 h.tasks.length = new.filter (fun x => x.1 == h.tasks.length) := by
    have : callsOf h2 h.tasks.length = callsOf h1 h.tasks.length ++ new.filter (fun x => x.1 == h.tasks.length) := by
      simp [callsOf, n1, List.filter_append]
    rw [this, z]; rfl
  have q : ∀ x ∈ callsOf h2 h.tasks.length, x = (h.tasks.length, now) := by
    intro x hx
    rw [z2, List.mem_filter] at hx
    have := (n2 x hx.1).1
    have h2 : x.1 = h.tasks.length := by simpa using hx.2
    exact Prod.ext h2 this
  refine ⟨rfl, k, z, q, ?_⟩
  by_cases hm : (h.tasks.length, now) ∈ callsOf h2 h.tasks.length
  · exact .inl hm
  · refine .inr ⟨List.eq_nil_iff_forall_not_mem.2 fun x hx => hm (q x hx ▸ hx), ?_⟩
    -- the task exists in h1
    have ex : ∃ t, h1.tasks[h.tasks.length]? = some t := by
      have : ∀ (ops : List (HOp S C)) (x y : Host S C), hrun cb x ops = some y → x.tasks.length ≤ y.tasks.length := by
        intro ops
        induction ops with
        | nil => intro x y e; cases e; exact Nat.le_refl _
        | cons op ops ih =>
          intro x y e
          simp only [hrun, Option.bind_eq_some_iff] at e
          obtain ⟨x1, e1, e2⟩ := e
          refine Nat.le_trans ?_ (ih x1 y e2)
          cases op with
          | create c => cases e1; simp [create]
          | abort i => cases e1; simp [abort]
          | obj f => cases e1; exact Nat.le_refl _
          | frame now l =>
            exact runFrame_ind (P := fun z => x.tasks.length ≤ z.tasks.length) (fun a b i p q => by
              rcases runTask_cases q with ⟨rfl, _⟩ | ⟨t, r, R⟩
              · exact p
              · rw [R.len]; exact p) l x x1 (Nat.le_refl _) e1
      simp only [hrun, hstep, Option.bind_some] at e1
      have := this ops _ _ e1
      simp only [create, List.length_append, List.length_singleton] at this
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨t, ht⟩ := ex
    cases ha : t.active with
    | false => exact ⟨t, (stopped_step ht ha e2).1, ha⟩
    | true =>
      rcases n3 _ (hc _ t ht ha) t ht ha with m | m
      · exact absurd (by rw [z2, List.mem_filter]; exact ⟨m, by simp⟩) hm
      · exact ⟨_, m, rfl⟩

end Pkg21StdlibMotion09
end SvelteStdlib
