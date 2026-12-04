/-
  Annex D.10 (SvelteStdlib), area "r1920b": the later calls of the `set` that the start function of
  a writable store received, run by the event loop (sec-store-writable, sec-storeset,
  sec-store-readonly, lib.store.readonly). See spec/93-annex-d-formal/10-stdlib.md
  (sec-annex-d-stdlib-r1920b).

  `R20Readonly.lean` proves `readonly_async_mem` for every program that interleaves the actions of
  user code with later calls of `set`, given as actions of the program. Here the later calls are
  not given: they are tasks of an event loop
  ([HTML event loop processing model](https://html.spec.whatwg.org/multipage/webappapis.html#event-loop-processing-model),
  an external standard, as far as this model needs it). The start function of the store schedules
  them (a timer, a promise reaction) with values of its closure, at any time; the event loop runs
  one task at a time, and only when the work of the previous task, its subscriber callbacks
  included, is done (the control stack of the store machine is empty: run to completion). The
  tasks of user code are the actions of a program, in order. Theorem `loop_value_mem`: in every
  state that the event loop reaches, the value of the store is its initial value, a value its start
  function sets synchronously, or a value that it scheduled, whatever the order in which the
  timers fire and the user tasks are interleaved with them.
-/
import SvelteStdlib.R20Readonly

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace R1920B
open Store ELIntReadonly R20Readonly

variable {V : Type} [Inhabited V]

/-- The state of the event loop: the store machine (its state `σ` and the control stack `k` of the
    task that runs), the tasks of user code that have not run yet (in order), and the pending tasks
    that call the `set` of the start function of the store (timers and promise reactions, with
    their values). -/
structure ESt (V : Type) where
  σ : St V
  k : List (Ctl V)
  user : List (Act V)
  later : List V

/-- A step of the event loop (HTML event loop, sec-store-writable):

  * `run`: a step of the store machine within the task that runs (sec-svelte-store);
  * `user`: when the control stack is empty, the next task of user code;
  * `fire`: when the control stack is empty, a pending later call of `set` on `s0`, whichever one;
  * `schedule`: the start function's closure schedules a later call with a value of `A`. -/
inductive EStep (c : Cfg V) (s0 : Nat) (A : List V) : ESt V → ESt V → Prop
  | run {e σ' k'} : step c e.σ e.k = some (σ', k') → EStep c s0 A e { e with σ := σ', k := k' }
  | user {e a as} : e.k = [] → e.user = a :: as → EStep c s0 A e { e with k := [.act a], user := as }
  | fire {e} (i : Nat) {v : V} : e.k = [] → e.later[i]? = some v →
      EStep c s0 A e { e with k := [.act (.set s0 v)], later := e.later.eraseIdx i }
  | schedule {e v} : v ∈ A → EStep c s0 A e { e with later := e.later ++ [v] }

/-- The states that the event loop reaches from the initial state of the store machine and the
    tasks `prog` of user code. -/
inductive EReach (c : Cfg V) (s0 : Nat) (A : List V) (prog : List (Act V)) : ESt V → Prop
  | init : EReach c s0 A prog ⟨Store.init c, [], prog, []⟩
  | step {e e'} : EReach c s0 A prog e → EStep c s0 A e e' → EReach c s0 A prog e'

/-- A step of the store machine does not read the control stack below its head. -/
theorem step_append (c : Cfg V) (σ : St V) (k : List (Ctl V)) (σ' : St V) (k' : List (Ctl V))
    (T : List (Ctl V)) (h : step c σ k = some (σ', k')) : step c σ (k ++ T) = some (σ', k' ++ T) := by
  match k, h with
  | .act a :: k, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; simp
  | .deliver :: k, h =>
    simp only [step] at h ⊢
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp
  | .sync p :: k, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; simp
  | .bind h' sid :: k, h =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; simp

/-- A reachable configuration of a program stays reachable, with the actions `X` appended below
    its control stack, from the program followed by `X`. -/
theorem reachP_append (c : Cfg V) (prog X : List (Act V)) {σ : St V} {k : List (Ctl V)}
    (h : ReachP c prog σ k) : ReachP c (prog ++ X) σ (k ++ X.map .act) := by
  induction h with
  | init => simpa using (ReachP.init : ReachP c (prog ++ X) (Store.init c) ((prog ++ X).map .act))
  | step _ hs ih => exact ReachP.step ih (step_append c _ _ _ _ _ hs)

/-- Every state that the event loop reaches is a reachable configuration of the program made of
    the tasks it ran, in order: the user tasks it took (a prefix of `prog`) interleaved with the
    later calls of `set` on `s0` that fired, with values of `A`. -/
theorem eReach_reachP (c : Cfg V) (s0 : Nat) (A : List V) (prog : List (Act V)) {e : ESt V}
    (h : EReach c s0 A prog e) :
    ∃ ran : List (Act V), ReachP c ran e.σ e.k ∧
      (∀ a ∈ ran, a ∈ prog ∨ ∃ v ∈ A, a = .set s0 v) ∧ (∀ v ∈ e.later, v ∈ A) ∧
      (∀ a ∈ e.user, a ∈ prog) := by
  induction h with
  | init => exact ⟨[], ReachP.init, by simp, by simp, fun a ha => ha⟩
  | step _ hs ih =>
    obtain ⟨ran, hr, hran, hl, hu⟩ := ih
    cases hs with
    | run hst => exact ⟨ran, ReachP.step hr hst, hran, hl, hu⟩
    | @user a as hk hus =>
      refine ⟨ran ++ [a], ?_, ?_, hl, ?_⟩
      · have := reachP_append c ran [a] hr
        rw [hk] at this; simpa using this
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hran x hx
        · simp at hx; subst hx; exact Or.inl (hu _ (by rw [hus]; simp))
      · intro x hx; exact hu x (by rw [hus]; simp [hx])
    | @fire i v hk hv =>
      refine ⟨ran ++ [.set s0 v], ?_, ?_, ?_, hu⟩
      · have := reachP_append c ran [.set s0 v] hr
        rw [hk] at this; simpa using this
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hran x hx
        · simp at hx; subst hx; exact Or.inr ⟨v, hl v (List.mem_of_getElem? hv), rfl⟩
      · intro w hw; exact hl w ((List.eraseIdx_sublist _ _).subset hw)
    | @schedule v hv =>
      refine ⟨ran, hr, hran, ?_, hu⟩
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hl w hw
      · simp at hw; subst hw; exact hv

/-- **readonly with a start function whose later `set` calls the event loop runs**
    (lib.store.readonly, sec-store-readonly, sec-store-writable, sec-storeset, sec-storesubscribe,
    sec-store-get). For every program of user tasks that hold only readonly handles of the writable
    store `s0` (no `set` on `s0`, neither in the tasks nor in any subscriber callback), and every
    run of the event loop in which the start function's closure schedules later calls of its `set`
    with values in `A`, fired in any order between the user tasks, in every reached state the value
    of `s0` is its initial value, a value its start function sets synchronously, or a value of
    `A`. -/
theorem loop_value_mem (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) (A : List V)
    {prog : List (Act V)} (hp : NoSet s0 prog) {e : ESt V} (h : EReach c s0 A prog e) :
    (e.σ.store s0).value ∈ v0 :: start ++ A := by
  obtain ⟨ran, hr, hran, _, _⟩ := eReach_reachP c s0 A prog h
  apply readonly_async_mem c s0 hk hcb A _ hr
  intro v hv
  rcases hran _ hv with h1 | ⟨w, hw, he⟩
  · exact absurd h1 (hp v)
  · cases he; exact hw

/-- Without scheduled calls (`A = []`), the event loop reaches only the values of
    `readonly_value_mem`. -/
theorem loop_value_nil (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0)
    {prog : List (Act V)} (hp : NoSet s0 prog) {e : ESt V} (h : EReach c s0 [] prog e) :
    (e.σ.store s0).value ∈ v0 :: start := by
  simpa using loop_value_mem c s0 hk hcb [] hp h

end R1920B
end SvelteStdlib
