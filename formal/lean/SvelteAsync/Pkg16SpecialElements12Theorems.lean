/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: the requirements of sec-svelte-boundary-client-requirements about the
  handling of an exception. All theorems are about every program (`Cfg`, template, state) and every run (`Reach`, `Safe`) of the model
  that `svelte-model pkg-16-special-elements-12` runs.
-/
import SvelteAsync.Pkg16SpecialElements12Handle

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-- The events with which a boundary handles an exception. -/
def Ev.handles : Ev V X → Option (Nat × Nat)
  | .onerror n b _ _ _ _ => some (n, b)
  | .shown n b _ _ => some (n, b)
  | _ => none

theorem handles_num {e : Ev V X} {n b : Nat} (h : e.handles = some (n, b)) : e.num = some n ∧ e.quiet = false ∧ ∀ t : Task X, e ≠ .took t := by
  cases e <;> simp_all [Ev.handles, Ev.num, Ev.quiet]

/-- From `p` to `q` the log only grows, and new tasks have new numbers. -/
def Ext (p q : Page σ V X) : Prop := ∃ l, q.st.log = p.st.log ++ l ∧ ∀ t : Task X, .took t ∈ l → p.st.n ≤ t.n

theorem Doing.log {p q : Page σ V X} {w : List (Ev V X)} (h : Doing p q w) : Ext p q := by
  obtain ⟨l, a⟩ := h.adds; exact ⟨l, a.log, fun t ht => (a.num t (task_mem.2 ht)).1⟩

theorem Ext.refl {p q : Page σ V X} (h : q.st = p.st) : Ext p q := ⟨[], by simp [h], by simp⟩

theorem Doing.mem {p q : Page σ V X} {w : List (Ev V X)} (h : Doing p q w) {e : Ev V X} (he : e ∈ q.st.log) (hq : e.quiet = false) :
    e ∈ p.st.log ∨ e ∈ w := by
  obtain ⟨l, a⟩ := h.adds
  rw [a.log] at he
  rcases List.mem_append.1 he with he | he
  · exact .inl he
  · exact .inr (by rw [← a.own]; exact List.mem_filter.2 ⟨he, by simp [hq]⟩)

variable [DecidableEq V]

/-! ## The log only grows -/

theorem step_log (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) (s : Step σ X) : Ext p (p.step cfg s) := by
  cases s with
  | write u => exact .refl rfl
  | task =>
    simp only [Page.step, Page.task]
    split
    · exact .refl rfl
    · next t q _ =>
      rcases start_word cfg _ (pop_wf h q) t with ⟨w, _, h2⟩ | ⟨_, h2⟩
      · exact h2.log
      · rw [h2]; exact ⟨[.trans t.n t.x], rfl, by simp⟩
  | pass => exact (pass_doing p).log
  | settle n r =>
    simp only [Page.step, Page.settle]
    split
    · exact .refl rfl
    · next t _ =>
      have w1 : Page.WF { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) } := (emit_ok h (e := .settled t.n r) rfl).wf.same rfl rfl
      have key : ∀ {q : Page σ V X}, Ext { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) } q → Ext p q := fun ⟨l, hl, hn⟩ =>
        ⟨.settled t.n r :: l, by rw [hl]; simp [Page.emit, St.emit], fun t' ht => hn t' (by simpa using ht)⟩
      split
      · next v => obtain ⟨w, _, h2⟩ := fail_word cfg _ w1 t v; exact key h2.log
      · next y => exact key (raise_word _ w1 t y).log
  | reset r => exact (reset_doing h r).log
  | fork u => exact .refl rfl
  | commit i => exact (commit_doing h i).log
  | discard i => exact .refl rfl
  | unmount =>
    obtain ⟨l, h1, h2⟩ := kill_log p.st p.root
    exact ⟨l, h1, fun t ht => by obtain ⟨_, _, h3⟩ := h2 _ ht; cases h3⟩

theorem run_log (cfg : Cfg σ X) : ∀ (l : List (Step σ X)) {p : Page σ V X}, p.WF → ∃ l', (p.run cfg l).st.log = p.st.log ++ l'
  | [], p, _ => ⟨[], (List.append_nil _).symm⟩
  | s :: l, p, h => by
    obtain ⟨l1, h1, _⟩ := step_log cfg h s
    obtain ⟨l2, h2⟩ := run_log cfg l (step_ok cfg h s).wf
    exact ⟨l1 ++ l2, by rw [← List.append_assoc, ← h1]; exact h2⟩

theorem Reach.step {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (s : Step σ X) : Reach cfg (p.step cfg s) := by
  obtain ⟨env, t, l, rfl⟩ := h
  exact ⟨env, t, l ++ [s], by simp [Page.run]⟩

theorem Reach.run {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (l : List (Step σ X)) : Reach cfg (p.run cfg l) := by
  obtain ⟨env, t, l', rfl⟩ := h
  exact ⟨env, t, l' ++ l, by simp [Page.run]⟩

/-- After the last event of a task the run adds no event of it. -/
theorem word_stable {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {e : Ev V X} {m : Nat} (he : e ∈ p.st.log) (hl : e.last = true) (hm : e.num = some m)
    (l : List (Step σ X)) : word m (p.run cfg l).st.log = word m p.st.log := by
  obtain ⟨l', h1⟩ := run_log cfg l (reach_wf h)
  obtain ⟨u, u', h2⟩ := List.append_of_mem he
  rw [h1, word_append]
  have h3 := last_event (h.run l) (l1 := u) (l2 := u' ++ l') (e := e) (m := m) (by rw [h1, h2]; simp) hl hm
  rw [word_nil_of (l := l') fun e' he' => h3 e' (List.mem_append_right _ he'), List.append_nil]

/-- A task has at most one last event. -/
theorem last_unique {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {e e' : Ev V X} {m : Nat} (he : e ∈ p.st.log) (he' : e' ∈ p.st.log)
    (hl : e.last = true) (hl' : e'.last = true) (hm : e.num = some m) (hm' : e'.num = some m) : e = e' := by
  obtain ⟨u, u', h1⟩ := List.append_of_mem he
  have h2 : e' ∈ u ++ e :: u' := h1 ▸ he'
  rcases List.mem_append.1 h2 with h3 | h3
  · obtain ⟨v, v', h4⟩ := List.append_of_mem h3
    exact absurd hm (last_event h (l1 := v) (l2 := v' ++ e :: u') (by rw [h1, h4]; simp) hl' hm' e (by simp))
  · rcases List.mem_cons.1 h3 with h4 | h4
    · exact h4.symm
    · exact absurd hm' (last_event h h1 hl hm e' h4)

/-- The snippet is not rendered for an exception for which a function threw, now or later. -/
theorem raised_not_shown {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {n : Nat} {y : X} (he : .raised n y ∈ p.st.log) (l : List (Step σ X)) :
    ∀ b a k, .shown n b a k ∉ (p.run cfg l).st.log := fun b a k hm => by
  obtain ⟨l', h1⟩ := run_log cfg l (reach_wf h)
  have := last_unique (h.run l) (e := .raised n y) (by rw [h1]; exact List.mem_append_left _ he) hm rfl rfl rfl rfl
  cases this

/-! ## Boundaries take exceptions -/

/-- `svelte-boundary.onerror-only`: a boundary is able to handle errors if `onerror` is a function, also without a `failed` snippet. -/
theorem able_of_fn {pr : Props σ X} {env : σ} {h : String} {g : X → σ → σ × Bool × Option X} (ho : pr.onerror env = .fn h g) : pr.able env = true := by
  simp [Props.able, ho, HV.truthy]

/-- `svelte-boundary.remove-content`, `svelte-boundary.onerror-only`, `svelte-boundary.failed-read`, `svelte-boundary.failed-effect-error`: when an exception `y` of
    an update or an effect inside a boundary that is able to handle errors reaches it, the walk goes on after the boundary; what the boundary
    showed is destroyed (`s'.kill k'`: the teardown functions run), it shows nothing, and it has queued one new task with `y` and the value
    that `failed` has now. `m` is what the boundary showed: its content, or its failed snippet (`.failed a`), so an
    exception in the failed snippet after it has been rendered goes to the same boundary again. -/
theorem update_takes (env : σ) (ph : Phase X) (hp : ph = .render ∨ ph = .effects) {b : Nat} {p : Props σ X} (sn : Nat → T σ V X) (t : T σ V X) (ev : Option (Args X)) (m : Mode X)
    {k k' nx : F σ V X} {S : List Nat} {s s' : St V X} {y : X} (hw : walk env ph k (b :: S) s = (s', k', some y)) (ha : p.able env = true) :
    let s1 := (s'.kill k').take b y (p.failed env)
    walk env ph (.bnd b p sn t ev m k nx) S s =
        ((walk env ph nx S s1).1, .bnd b p sn t ev .hold .nil (walk env ph nx S s1).2.1, (walk env ph nx S s1).2.2) ∧
      s1.queue = s'.queue ++ [⟨s'.n, b, y, p.failed env⟩] ∧ s.n ≤ s'.n := by
  have hn : ∀ c, ph.act c = none := fun c => by rcases hp with rfl | rfl <;> rfl
  refine ⟨?_, rfl, ?_⟩
  · simp only [walk, hn, hw, guard, ha, ite_true]
  · obtain ⟨l, a⟩ := walk_adds env ph hn k (b :: S) s
    rw [hw] at a
    exact a.le

omit [DecidableEq V] in
/-- The same when the content is created. -/
theorem create_takes (env : σ) {p : Props σ X} (sn : Nat → T σ V X) {k nx : T σ V X} {S : List Nat} {ev : Option (Args X)} {s s' : St V X} {k' : F σ V X} {y : X}
    (hw : mk env k (s.n :: S) ev s.next = (s', k', some y)) (ha : p.able env = true) :
    let s1 := (s'.kill k').take s.n y (p.failed env)
    mk env (.bnd p sn k nx) S ev s = ((mk env nx S ev s1).1, .bnd s.n p sn k ev .hold .nil (mk env nx S ev s1).2.1, (mk env nx S ev s1).2.2) := by
  simp only [mk, hw, ha, ite_true]

/-! ## A task runs -/

/-- `svelte-boundary.remove-content`, the document: while the task of an exception is in progress, its boundary shows nothing. The document is
    `fill b [] root`, the page with nothing in the place of the content of `b`. -/
theorem content_gone {cfg : Cfg σ X} {p : Page σ V X} (h : Safe cfg p) {t : Task X} (ht : t ∈ p.st.queue ∨ t ∈ p.waiting) {d : Nd σ V X}
    (hd : look t.b p.root [] = some d) : d.m = .hold ∧ d.k = .nil ∧ p.root.dom = fill t.b [] p.root := by
  have h1 : t.b ∈ p.st.queue.map (·.b) ++ p.waiting.map (·.b) := by
    simp only [List.mem_append]
    exact ht.imp (List.mem_map_of_mem ·) (List.mem_map_of_mem ·)
  obtain ⟨h2, h3⟩ := look_hold hd ((safe_hold h).1.no _ h1)
  refine ⟨h2, h3, ?_⟩
  have := dom_look (reach_wf h.reach).nodup hd
  rw [h3] at this
  exact this

omit [DecidableEq V] in
theorem Mid.mem {cfg : Cfg σ X} {p p' : Page σ V X} {t : Task X} {s : Step σ X} {v : X} (hm : Mid cfg p t s v p') : t ∈ p.st.queue ∨ t ∈ p.waiting := by
  cases hm with
  | val hq _ _ => exact .inl (by rw [hq]; exact List.mem_cons_self ..)
  | fulfilled v ht => exact .inr ht

section
variable {cfg : Cfg σ X} {p p' : Page σ V X} {t : Task X} {s : Step σ X} {v : X} {d : Nd σ V X}

/-- `svelte-boundary.onerror`, `svelte-boundary.remove-content`: when a step gives the task `t` its transformed exception `v`, and `onerror` is a function `g`, then `g`
    is called with `v` and a new reset function of the boundary; at this time the document has nothing in the place of the content. If the call neither
    throws nor unmounts, the rest of the step is the rendering of the failed snippet with the same arguments. -/
theorem onerror_called (h : Safe cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) {hn : String} {g : X → σ → σ × Bool × Option X}
    (ho : d.p.onerror p'.env = .fn hn g) {env : σ} (hg : g v p'.env = (env, false, none)) :
    ∃ p1 : Page σ V X, p.step cfg s = p1.show cfg t (v, p.st.n) ∧ p1.st.log = p'.st.log ++ [.onerror t.n t.b hn v p.st.n (fill t.b [] p.root)] ∧
      (p.st.n, t.b) ∈ p1.resets ∧ p1.env = env ∧ p1.root = p.root ∧ p1.WF := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.step h.reach
  rw [← h3] at hd
  obtain ⟨_, _, h5⟩ := content_gone h hm.mem (h3 ▸ hd)
  have h6 := fail_fn (cfg := cfg) (t := t) hd ho hg
  rw [h4] at h6
  refine ⟨_, by rw [h1, h6], ?_, ?_, rfl, ?_, ?_⟩
  · rw [← h5, ← h3, ← h4]; rfl
  · rw [← h4]; exact List.mem_cons_self ..
  · exact h3
  · exact (called_ok (emit_ok (newReset_ok h2 t.b).wf rfl).wf _).wf

/-- The same when `onerror` is undefined or null. -/
theorem no_onerror (h : Safe cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) (ho : d.p.onerror p'.env = .nullish) :
    ∃ p1 : Page σ V X, p.step cfg s = p1.show cfg t (v, p.st.n) ∧ p1.st.log = p'.st.log ∧
      (p.st.n, t.b) ∈ p1.resets ∧ p1.env = p'.env ∧ p1.root = p.root ∧ p1.WF := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.step h.reach
  rw [← h3] at hd
  have h6 := fail_nullish (cfg := cfg) (t := t) (v := v) hd ho
  rw [h4] at h6
  exact ⟨p'.newReset t.b, by rw [h1, h6], rfl, by rw [← h4]; exact List.mem_cons_self .., rfl, h3, (newReset_ok h2 t.b).wf⟩

/-- `svelte-boundary.failed`: the rest of the step after `onerror` (`onerror_called`, `no_onerror`) renders the snippet that `failed` was, in the place of
    the content, with the exception and the reset function: the new document is `fill b k'.dom root`, for the new instance `k'` of the snippet, and all
    that shows the parameters shows these arguments. -/
theorem failed_rendered {p1 : Page σ V X} (h : Safe cfg p) (ht : t ∈ p.st.queue ∨ t ∈ p.waiting) (hd : look t.b p.root [] = some d) (h1 : p1.root = p.root)
    (hw : p1.WF) {j : Nat} (hj : t.f = .snip j) {a : Args X} {s1 : St V X} {k' : F σ V X} (hk : mk p1.env (d.sn j) (t.b :: d.S) (some a) p1.st = (s1, k', none)) :
    (p1.show cfg t a).root.dom = fill t.b k'.dom p.root ∧ (p1.show cfg t a).st.log = s1.log ++ [.shown t.n t.b a j] ∧ ∀ c ∈ DN.args.go k'.dom, c = a := by
  have h2 := (content_gone h ht hd).2.1
  rw [← h1] at hd
  obtain ⟨_, h3, h4, _, h5⟩ := show_snip hw hd h2 hj hk
  exact ⟨by rw [h3, h1], by rw [h4]; rfl, h5⟩

/-- `svelte-boundary.failed-falsy`, `svelte-boundary.onerror-only`: if `failed` was falsy, nothing is rendered in the place of the content after `onerror`. -/
theorem nothing_rendered {p1 : Page σ V X} (h : Safe cfg p) (ht : t ∈ p.st.queue ∨ t ∈ p.waiting) (hd : look t.b p.root [] = some d) (h1 : p1.root = p.root)
    (hf : t.f = .falsy) (a : Args X) :
    (p1.show cfg t a).root = p.root ∧ (p1.show cfg t a).root.dom = fill t.b [] p.root ∧ (p1.show cfg t a).st.log = p1.st.log ++ [.empty t.n] := by
  have h2 := (content_gone h ht hd).2.2
  rw [← h1] at hd
  rw [show_falsy hd hf]
  exact ⟨h1, by rw [← h2, ← h1]; rfl, rfl⟩

omit [DecidableEq V] in
theorem Passed.raised {q : Page σ V X} {E : List (Nat × Props σ X)} {y : X} (h : Passed p q E t y) : .raised t.n y ∈ q.st.log := by
  cases hc : firstAble p.env E with
  | none => rw [(h.escaped hc).2.2]; simp
  | some c => obtain ⟨_, _, l, h1, _⟩ := h.taken c hc; rw [h1]; simp

/-- `svelte-boundary.onerror-throws`: if `onerror` throws `y`, the exception goes to the next enclosing boundary that is able to handle errors, or leaves the
    operation (`Passed`), and the failed snippet is never rendered for this exception. -/
theorem onerror_throws (h : Reach cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) {hn : String} {g : X → σ → σ × Bool × Option X}
    (ho : d.p.onerror p'.env = .fn hn g) {env : σ} {y : X} (hg : g v p'.env = (env, false, some y)) :
    Passed ((p'.calling t v hn).called (env, false)) (p.step cfg s) d.E t y ∧ ∀ l b a k, .shown t.n b a k ∉ ((p.step cfg s).run cfg l).st.log := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.step h
  rw [← h3] at hd
  have h5 : Passed ((p'.calling t v hn).called (env, false)) (p.step cfg s) d.E t y := by
    rw [h1, fail_fn_throws hd ho hg]
    exact raise_passed (called_ok (emit_ok (newReset_ok h2 t.b).wf rfl).wf _).wf t y hd
  exact ⟨h5, fun l => raised_not_shown (h.step s) h5.raised l⟩

/-- `svelte-boundary.onerror-throws`, "also because its value is neither undefined, null nor callable": the TypeError of the call takes the same way. -/
theorem onerror_junk (h : Reach cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) (ho : d.p.onerror p'.env = .falsy ∨ d.p.onerror p'.env = .junk) :
    Passed (p'.newReset t.b) (p.step cfg s) d.E t cfg.te ∧ ∀ l b a k, .shown t.n b a k ∉ ((p.step cfg s).run cfg l).st.log := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.step h
  rw [← h3] at hd
  have h5 : Passed (p'.newReset t.b) (p.step cfg s) d.E t cfg.te := by
    rw [h1, fail_junk hd ho]
    exact raise_passed (newReset_ok h2 t.b).wf t _ hd
  exact ⟨h5, fun l => raised_not_shown (h.step s) h5.raised l⟩

/-- `svelte-boundary.destroyed-before-handled`, a boundary that `onerror` destroys (it unmounts the component): the failed snippet is never rendered. -/
theorem onerror_unmounts (h : Reach cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) {hn : String} {g : X → σ → σ × Bool × Option X}
    (ho : d.p.onerror p'.env = .fn hn g) {env : σ} (hg : g v p'.env = (env, true, none)) :
    (p.step cfg s).root = .nil ∧ ∀ l b a k, .shown t.n b a k ∉ ((p.step cfg s).run cfg l).st.log := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.step h
  rw [← h3] at hd
  have h5 : p.step cfg s = ((p'.calling t v hn).called (env, true)).emit (.drop t.n) := by rw [h1, fail_fn hd ho hg]; rfl
  refine ⟨by rw [h5]; rfl, fun l b a k he => ?_⟩
  obtain ⟨l', h6⟩ := run_log cfg l (reach_wf (h.step s))
  have := last_unique ((h.step s).run l) (e := .drop t.n) (by rw [h6, h5]; simp [Page.emit, St.emit]) he rfl rfl rfl rfl
  cases this

omit [DecidableEq V] in
theorem adds_word {o : List (Ev V X)} {s s' : St V X} (h : Adds o s s') {m : Nat} (hm : m < s.n) : word m s'.log = word m s.log ++ word m o := by
  obtain ⟨l, a⟩ := h
  rw [a.log, word_append, word_own a.own]
  intro t ht e
  have := (a.num t (task_mem.2 ht)).1
  omega

/-- `svelte-boundary.transform-error-throws`: if `transformError` throws `y`, the exception goes to the next enclosing boundary that is able to handle errors, whose new
    task calls `transformError` with `y` in turn, or leaves the operation; and there is nothing else for the first exception, now or later: no call
    of `onerror`, no failed snippet. -/
theorem transform_throws (h : Reach cfg p) {q : List (Task X)} (hq : p.st.queue = t :: q) (hd : look t.b p.root [] = some d) {env : σ} {y : X}
    (ht : cfg.tf t.x p.env = (env, .throw y)) :
    Passed (p.popped t q env) (p.step cfg .task) d.E t y ∧
      ∀ l, word t.n ((p.step cfg .task).run cfg l).st.log = [.took t, .trans t.n t.x, .raised t.n y] := by
  have w0 := (emit_ok (pop_wf (reach_wf h) q) (e := .trans t.n t.x) rfl).wf
  have w1 : (p.popped t q env).WF := w0.same rfl rfl
  have h1 := task_throw hq hd ht
  have h2 : Passed (p.popped t q env) (p.step cfg .task) d.E t y := by rw [h1]; exact raise_passed w1 t y hd
  refine ⟨h2, fun l => ?_⟩
  rw [word_stable (h.step .task) h2.raised rfl rfl l, h1]
  have h3 := (reach_story h).queued t (by rw [hq]; exact List.mem_cons_self ..)
  have h4 : t.n < p.st.n := (reach_story h).num _ (mem_of_word h3 (List.mem_singleton_self _)) t.n rfl
  rw [adds_word (raise_word _ w1 t y).adds h4]
  have h5 : word t.n (p.popped t q env).st.log = word t.n p.st.log ++ word t.n [.trans t.n t.x] := word_append ..
  rw [h5, h3]
  simp [word, Ev.num]

/-- `svelte-boundary.transform-error-rejects`: the same if the thenable that `transformError` returned is rejected with `y`. -/
theorem transform_rejects (h : Reach cfg p) (hw : t ∈ p.waiting) (hd : look t.b p.root [] = some d) (y : X) :
    Passed (p.settled t (.error y)) (p.step cfg (.settle t.n (.error y))) d.E t y ∧
      ∀ l, word t.n ((p.step cfg (.settle t.n (.error y))).run cfg l).st.log = [.took t, .trans t.n t.x, .settled t.n (.error y), .raised t.n y] := by
  have w1 : (p.settled t (.error y)).WF := (emit_ok (reach_wf h) (e := .settled t.n (.error y)) rfl).wf.same rfl rfl
  have h1 := settle_rejected h hw y
  have h2 : Passed (p.settled t (.error y)) (p.step cfg (.settle t.n (.error y))) d.E t y := by rw [h1]; exact raise_passed w1 t y hd
  refine ⟨h2, fun l => ?_⟩
  rw [word_stable (h.step _) h2.raised rfl rfl l, h1]
  have h3 := ((reach_story h).waiting t hw).1
  have h4 : t.n < p.st.n := (reach_story h).num _ (mem_of_word h3 (List.mem_cons_self ..)) t.n rfl
  rw [adds_word (raise_word _ w1 t y).adds h4]
  have h5 : word t.n (p.settled t (.error y)).st.log = word t.n p.st.log ++ word t.n [.settled t.n (.error y)] := word_append ..
  rw [h5, h3]
  simp [word, Ev.num]

/-- `svelte-boundary.failed-throws`: if creating the failed snippet throws `y`, the exception goes to the boundaries around the boundary, not to the boundary
    itself (it is not one of `d.E`), and the snippet is not rendered for this exception, now or later. `p1` is the page after `onerror` (`onerror_called`, `no_onerror`). -/
theorem failed_throws {p1 : Page σ V X} (h : Reach cfg p) {a : Args X} (hs : p.step cfg s = p1.show cfg t a) (hw : p1.WF) (hd : look t.b p1.root [] = some d)
    {j : Nat} (hj : t.f = .snip j) {s1 : St V X} {k' : F σ V X} {y : X} (hk : mk p1.env (d.sn j) (t.b :: d.S) (some a) p1.st = (s1, k', some y)) :
    Passed { p1 with st := s1.kill k' } (p.step cfg s) d.E t y ∧ (∀ q ∈ d.E, q.1 ≠ t.b) ∧ ∀ l b a k, .shown t.n b a k ∉ ((p.step cfg s).run cfg l).st.log := by
  obtain ⟨h1, h2⟩ := show_throws (cfg := cfg) hw hd hj hk
  rw [← hs] at h1
  exact ⟨h1, h2, fun l => raised_not_shown (h.step s) h1.raised l⟩

end

omit [DecidableEq V] in
/-- Without the option `transformError` the value is the exception itself. -/
theorem value_absent {cfg : Cfg σ X} (hc : cfg.tf = noTransform) {t : Task X} {l : List (Ev V X)} {v : X} (h : Value cfg t l v) : v = t.x := by
  rcases h with ⟨env, h⟩ | ⟨⟨env, h⟩, _⟩ <;> rw [hc] at h <;> simp only [noTransform, reduceCtorEq, TR.val.injEq] at h
  exact h.symm

end SvelteAsync.Pkg16SpecialElements12
