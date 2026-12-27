/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: when boundary tasks run (`svelte-boundary.timing`), and boundaries that are
  destroyed before (`svelte-boundary.destroyed-before-handled`).
-/
import SvelteAsync.Pkg16SpecialElements12Theorems

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type} [DecidableEq V]

theorem fail_handles (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) (t : Task X) (v : X) {e : Ev V X} {n b : Nat} (he : e ∈ (p.fail cfg t v).st.log)
    (hh : e.handles = some (n, b)) : e ∈ p.st.log ∨ (n = t.n ∧ b = t.b) := by
  obtain ⟨h1, h2, _⟩ := handles_num hh
  obtain ⟨w, h3, h4⟩ := fail_word cfg p h t v
  rcases h4.mem he h2 with h5 | h5
  · exact .inl h5
  · refine .inr ⟨?_, ?_⟩
    · have := h3.nums e h5; rw [h1] at this; exact Option.some.inj this
    · cases e with
      | onerror =>
        obtain ⟨h6, _⟩ := h3.of_onerror h5
        simp only [Ev.handles, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.2 ▸ h6
      | shown n' b' a' k' =>
        simp only [Ev.handles, Option.some.injEq, Prod.mk.injEq] at hh
        have sw : ∀ {a : Args X} {w : List (Ev V X)}, ShowW cfg t a w → .shown n' b' a' k' ∈ w → b = t.b := fun hw hm => by
          have := (hw.of_shown hm).2.1; exact hh.2 ▸ this
        cases h3 with
        | gone | junk | threw => simp at h5
        | nullish _ hw => exact sw hw h5
        | called _ _ _ hw =>
          simp only [List.mem_cons, reduceCtorEq, false_or] at h5
          exact sw hw h5
      | _ => simp [Ev.handles] at hh

/-- `svelte-boundary.timing`: `onerror` is called and the failed snippet is rendered only by a boundary task: only the step that runs the first task of the
    queue, and the callback of a settled thenable, do so, for their own exception; and only if the boundary exists. -/
theorem step_handles {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (s : Step σ X) {e : Ev V X} {n b : Nat} (he : e ∈ (p.step cfg s).st.log)
    (hh : e.handles = some (n, b)) :
    e ∈ p.st.log ∨ ∃ t, t.n = n ∧ t.b = b ∧ b ∈ p.root.bids ∧
      ((s = .task ∧ ∃ q, p.st.queue = t :: q) ∨ (t ∈ p.waiting ∧ ∃ v, s = .settle t.n (.ok v))) := by
  have hw := reach_wf h
  obtain ⟨h1, h2, _⟩ := handles_num hh
  have quiet : ∀ {q : Page σ V X}, Doing p q [] → e ∈ q.st.log → e ∈ p.st.log := fun d hm => (d.mem hm h2).elim id (by simp)
  cases s with
  | write u => exact .inl he
  | task =>
    cases hq : p.st.queue with
    | nil => simp only [Page.step, Page.task, hq] at he; exact .inl he
    | cons t q =>
      by_cases hb : t.b ∈ p.root.bids
      · obtain ⟨d, hd⟩ := look_some [] hb
        have w0 := (emit_ok (pop_wf hw q) (e := .trans t.n t.x) rfl).wf
        have w1 : ∀ env, (p.popped t q env).WF := fun env => w0.same rfl rfl
        have old : ∀ env, e ∈ (p.popped t q env).st.log → e ∈ p.st.log := fun env hm => by
          rcases List.mem_append.1 hm with hm | hm
          · exact hm
          · rw [List.mem_singleton.1 hm] at hh; cases hh
        rcases ht : cfg.tf t.x p.env with ⟨env, v | y | _⟩
        · rw [task_val hq hd ht] at he
          rcases fail_handles cfg (w1 env) t v he hh with h3 | ⟨rfl, rfl⟩
          · exact .inl (old env h3)
          · exact .inr ⟨t, rfl, rfl, hb, .inl ⟨rfl, q, rfl⟩⟩
        · rw [task_throw hq hd ht] at he
          rcases (raise_word _ (w1 env) t y).mem he h2 with h3 | h3
          · exact .inl (old env h3)
          · rw [List.mem_singleton.1 h3] at hh; cases hh
        · rw [task_wait hq hd ht] at he
          exact .inl (old env he)
      · rw [task_gone hq hb] at he
        rcases List.mem_append.1 he with hm | hm
        · exact .inl hm
        · rw [List.mem_singleton.1 hm] at hh; cases hh
  | pass => exact .inl (quiet (pass_doing p) he)
  | settle m r =>
    simp only [Page.step] at he
    cases hf : p.waiting.find? (·.n == m) with
    | none => simp only [Page.settle, hf] at he; exact .inl he
    | some t =>
      have ht := List.mem_of_find?_eq_some hf
      have hm : t.n = m := by simpa using List.find?_some hf
      subst hm
      have w1 : (p.settled t r).WF := (emit_ok hw (e := .settled t.n r) rfl).wf.same rfl rfl
      have old : e ∈ (p.settled t r).st.log → e ∈ p.st.log := fun hm => by
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · rw [List.mem_singleton.1 hm] at hh; cases hh
      cases r with
      | ok v =>
        have he' : e ∈ ((p.settled t (.ok v)).fail cfg t v).st.log := by rw [← settle_fulfilled h ht v]; exact he
        rcases fail_handles cfg w1 t v he' hh with h3 | ⟨rfl, rfl⟩
        · exact .inl (old h3)
        · by_cases hb : t.b ∈ p.root.bids
          · exact .inr ⟨t, rfl, rfl, hb, .inr ⟨ht, v, rfl⟩⟩
          · have : (p.settled t (.ok v)).fail cfg t v = (p.settled t (.ok v)).emit (.drop t.n) := by
              have h4 : (p.settled t (.ok v)).root.props t.b = none := props_none.2 hb
              simp only [Page.fail, h4]
            rw [this] at he'
            rcases List.mem_append.1 he' with hm | hm
            · exact .inl (old hm)
            · rw [List.mem_singleton.1 hm] at hh; cases hh
      | error y =>
        have he' : e ∈ ((p.settled t (.error y)).raise t y).st.log := by rw [← settle_rejected h ht y]; exact he
        rcases (raise_word _ w1 t y).mem he' h2 with h3 | h3
        · exact .inl (old h3)
        · rw [List.mem_singleton.1 h3] at hh; cases hh
  | reset r => exact .inl (quiet (reset_doing hw r) he)
  | fork u => exact .inl he
  | commit i => exact .inl (quiet (commit_doing hw i) he)
  | discard i => exact .inl he
  | unmount =>
    obtain ⟨l, h3, h4⟩ := kill_log p.st p.root
    have he' : e ∈ (p.st.kill p.root).log := he
    rw [h3] at he'
    rcases List.mem_append.1 he' with hm | hm
    · exact .inl hm
    · obtain ⟨_, _, rfl⟩ := h4 e hm; cases hh

/-- `svelte-boundary.timing`, "MUST NOT happen synchronously during the throw": if a boundary takes the exception of `t` in a step (the task is new in the log),
    then this step neither calls `onerror` nor renders the failed snippet for it. -/
theorem not_during_throw {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (s : Step σ X) {t : Task X} (h1 : .took t ∈ (p.step cfg s).st.log)
    (h2 : .took t ∉ p.st.log) : ∀ e ∈ (p.step cfg s).st.log, ∀ b, e.handles ≠ some (t.n, b) := fun e he b hh => by
  have hs := reach_story h
  obtain ⟨l, h3, h4⟩ := step_log cfg (reach_wf h) s
  have h5 : p.st.n ≤ t.n := by
    rw [h3] at h1
    exact (List.mem_append.1 h1).elim (fun h => absurd h h2) (h4 t)
  rcases step_handles h s he hh with h6 | ⟨t', h6, _, _, h7⟩
  · have := hs.num e h6 t.n (handles_num hh).1
    omega
  · have h8 : t'.n < p.st.n := by
      rcases h7 with ⟨_, q, h7⟩ | ⟨h7, _⟩
      · exact hs.num _ (mem_of_word (hs.queued t' (by rw [h7]; exact List.mem_cons_self ..)) (List.mem_singleton_self _)) _ rfl
      · exact hs.num _ (mem_of_word (hs.waiting t' h7).1 (List.mem_cons_self ..)) _ rfl
    omega

omit [DecidableEq V] in
/-- The same for the exceptions of `mount`. -/
theorem not_during_mount (env : σ) (t : T σ V X) : ∀ e ∈ (mount env t).st.log, e.handles = none := fun e he => by
  cases hh : e.handles with
  | none => rfl
  | some c =>
    obtain ⟨_, h2, _⟩ := handles_num (n := c.1) (b := c.2) hh
    obtain ⟨l, a⟩ := mk_adds env t [] none (⟨0, [], []⟩ : St V X)
    have key : ∀ e' ∈ (mk env t [] none (⟨0, [], []⟩ : St V X)).1.log, e'.quiet = true := fun e' h' => by
      rw [a.log] at h'
      cases hq : e'.quiet with
      | true => rfl
      | false =>
        have : e' ∈ ([] : List (Ev V X)) := by rw [← a.own]; exact List.mem_filter.2 ⟨by simpa using h', by simp [hq]⟩
        simp at this
    simp only [mount] at he
    split at he <;> rename_i hm <;> rw [hm] at key
    · rw [key e he] at h2; cases h2
    · next s' k' y =>
      obtain ⟨l, h3, h4⟩ := kill_log s' k'
      simp only [St.emit, h3, List.mem_append, List.mem_singleton] at he
      rcases he with (he | he) | rfl
      · rw [key e he] at h2; cases h2
      · obtain ⟨_, _, rfl⟩ := h4 e he; cases hh
      · cases hh

/-- `svelte-boundary.destroyed-before-handled`: if the boundary of an exception does not exist any more, then for this exception nothing is done from then on: no call of
    `onerror`, no failed snippet, whatever steps follow. -/
theorem destroyed {cfg : Cfg σ X} : ∀ (l : List (Step σ X)) {p : Page σ V X}, Reach cfg p → ∀ {t : Task X}, .took t ∈ p.st.log → t.b ∉ p.root.bids →
    ∀ e ∈ (p.run cfg l).st.log, e.handles = some (t.n, t.b) → e ∈ p.st.log
  | [], _, _, _, _, _, _, he, _ => he
  | s :: l, p, h, t, ht, hb, e, he, hh => by
    have hw := reach_wf h
    have hg := (step_ok cfg hw s).grow
    obtain ⟨l1, h1, _⟩ := step_log cfg hw s
    have hb' : t.b ∉ (p.step cfg s).root.bids := fun hm => by
      rcases hg.mem _ hm with h2 | h2
      · exact hb h2
      · have := (hw.inv.tlt t ht).2; omega
    have h3 := destroyed l (h.step s) (t := t) (by rw [h1]; exact List.mem_append_left _ ht) hb' e he hh
    rcases step_handles h s h3 hh with h4 | ⟨_, _, _, h4, _⟩
    · exact h4
    · exact absurd h4 hb

/-! ## Flush -/

omit [DecidableEq V] in
theorem run_append (cfg : Cfg σ X) [DecidableEq V] (p : Page σ V X) (l1 l2 : List (Step σ X)) : p.run cfg (l1 ++ l2) = (p.run cfg l1).run cfg l2 := by
  simp [Page.run]

/-- A flush is a run of boundary tasks and traversals; if it comes to its end, no task is left. -/
theorem flush_run (cfg : Cfg σ X) (sync : Bool) : ∀ (k : Nat) (p : Page σ V X), ∃ l : List (Step σ X), (∀ s ∈ l, s = .task ∨ s = .pass) ∧
    (p.flush cfg sync k).1 = p.run cfg l ∧ ((p.flush cfg sync k).2 = true → (p.flush cfg sync k).1.st.queue = [])
  | 0, p => ⟨[], by simp, rfl, by simp [Page.flush]⟩
  | k + 1, p => by
    simp only [Page.flush]
    split
    · split
      · exact ⟨[.pass], by simp, rfl, by simp⟩
      · split
        · next h => exact ⟨[.pass], by simp, rfl, fun _ => by simpa using h⟩
        · obtain ⟨l, h1, h2, h3⟩ := flush_run cfg sync k p.pass
          exact ⟨.pass :: l, by simpa using h1, h2, h3⟩
    · split
      · exact ⟨[.task], by simp, rfl, by simp⟩
      · obtain ⟨l, h1, h2, h3⟩ := flush_run cfg sync k (p.task cfg)
        exact ⟨.task :: l, by simpa using h1, h2, h3⟩

/-- `svelte-boundary.timing`: when a flush has come to its end (`flushSync()` returns, `sync`; or the flush of a microtask is done), every exception that a
    boundary took before or during it has been handled: the events of its task are those of a task that has ended (`Fin`: `transformError`,
    then `onerror`, then the failed snippet); only a task whose thenable is pending still waits. -/
theorem flush_handles {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (sync : Bool) (k : Nat) (hf : (p.flush cfg sync k).2 = true) {t : Task X}
    (ht : .took t ∈ (p.flush cfg sync k).1.st.log) :
    t ∈ (p.flush cfg sync k).1.waiting ∨ ∃ w, Fin cfg t w ∧ word t.n (p.flush cfg sync k).1.st.log = .took t :: w := by
  obtain ⟨l, _, h1, h2⟩ := flush_run cfg sync k p
  have h3 := h2 hf
  rw [h1] at ht h3 ⊢
  rcases (reach_story (h.run l)).done t ht with h4 | h4 | ⟨_, h4⟩ | h4
  · rw [h3] at h4; simp at h4
  · exact .inl h4
  · cases h4
  · exact .inr h4

theorem task_queue (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) {t : Task X} {q : List (Task X)} (hq : p.st.queue = t :: q) :
    ∃ e, (p.task cfg).st.queue = q ++ e ∧ p.st.n ≤ (p.task cfg).st.n ∧ ∀ t' ∈ e, p.st.n ≤ t'.n := by
  simp only [Page.task, hq]
  rcases start_word cfg _ (pop_wf h q) t with ⟨w, _, h2⟩ | ⟨_, h2⟩
  · obtain ⟨l, a⟩ := h2.adds
    exact ⟨_, a.queue, a.le, fun t' ht => (a.num t' ht).1⟩
  · rw [h2]; exact ⟨[], by simp [Page.emit, St.emit], Nat.le_refl _, by simp⟩

theorem tasks_queue (cfg : Cfg σ X) : ∀ (q0 e : List (Task X)) (N : Nat) {p : Page σ V X}, p.WF → p.st.queue = q0 ++ e → N ≤ p.st.n → (∀ t ∈ e, N ≤ t.n) →
    ∀ t ∈ (p.run cfg (List.replicate q0.length .task)).st.queue, N ≤ t.n
  | [], e, N, p, _, hq, _, he => by simpa [Page.run, hq] using he
  | t :: q0, e, N, p, h, hq, hn, he => by
    obtain ⟨e', h1, h2, h3⟩ := task_queue cfg h hq
    exact tasks_queue cfg q0 (e ++ e') N (step_ok cfg h .task).wf (by rw [← List.append_assoc]; exact h1) (Nat.le_trans hn h2) fun t' ht => by
      rcases List.mem_append.1 ht with ht | ht
      · exact he t' ht
      · exact Nat.le_trans hn (h3 t' ht)

/-- `svelte-boundary.timing`, without the assumption that the flush comes to its end: the tasks that are queued when a flush starts are the first that it runs, and
    after as many steps each of them has ended, or waits for its thenable; also if some of them throw. -/
theorem queued_handled {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {t : Task X} (ht : t ∈ p.st.queue) :
    let p' := p.run cfg (List.replicate p.st.queue.length .task)
    t ∈ p'.waiting ∨ ∃ w, Fin cfg t w ∧ word t.n p'.st.log = .took t :: w := by
  intro p'
  have h1 := mem_of_word ((reach_story h).queued t ht) (List.mem_singleton_self _)
  have h2 : t.n < p.st.n := (reach_story h).num _ h1 t.n rfl
  obtain ⟨l, h3⟩ := run_log cfg (List.replicate p.st.queue.length .task) (reach_wf h)
  rcases (reach_story (h.run (List.replicate p.st.queue.length .task))).done t (by rw [h3]; exact List.mem_append_left _ h1) with h4 | h4 | ⟨_, h4⟩ | h4
  · have := tasks_queue cfg p.st.queue [] p.st.n (reach_wf h) (by simp) (Nat.le_refl _) (by simp) t h4
    omega
  · exact .inl h4
  · cases h4
  · exact .inr h4

/-- A flush in a microtask starts with the queued tasks. -/
theorem flush_tasks (cfg : Cfg σ X) : ∀ (q0 e : List (Task X)) (k : Nat) {p : Page σ V X}, p.WF → p.st.queue = q0 ++ e →
    p.flush cfg false (q0.length + k) = (p.run cfg (List.replicate q0.length .task)).flush cfg false k
  | [], _, k, _, _, _ => by simp [Page.run]
  | t :: q0, e, k, p, h, hq => by
    obtain ⟨e', h1, _, _⟩ := task_queue cfg h hq
    have h2 := flush_tasks cfg q0 (e ++ e') k (step_ok cfg h .task).wf (by rw [← List.append_assoc]; exact h1)
    have h3 : (t :: q0).length + k = q0.length + k + 1 := by simp only [List.length_cons]; omega
    rw [h3]
    simp only [Page.flush, hq, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ite_false, Bool.false_and]
    exact h2

end SvelteAsync.Pkg16SpecialElements12
