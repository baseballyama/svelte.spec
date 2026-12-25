/-
  Annex D.6 (SvelteRender), work package 12-events-04: the requirements of the handler functions of an element
  without spread attributes (sec-event-handler-functions).

  All theorems are about `Made P d name e y a c`: from a state `a` that a program reaches, the creation of the
  element `y` with the event attribute `name={e}` leads to the state `c`; and about every state `s` that moves
  lead to from there (`Moves P c s`: after any further operations, and also in the middle of one, for example in
  an effect of a flush), and every dispatch, on `y` or on a descendant, of an event of the type of the attribute.
  `Handled` gives the state `s0` in which the handler function is called, the result `q` of the evaluation of the
  handler expression, and the result `r0` of the handler function. The mode (`Pr.dev`) and the choice of the
  implementation to memoize (`Pr.memo`, sec-annex-e-events) are arbitrary.

  * event.handler.function: `handler_function`
  * event.handler.arrow-lexical: `handler_arrow_lexical`, `handler_nested_arrow`
  * event.handler.reevaluated: `handler_reevaluated`, `reevaluated_state`, `reevaluated_derived`,
    `assigned_state`
  * event.handler.imports: `handler_imports`, `assigned_import`
  * event.handler.memoized: `memoized_not_at_creation`, `memoized_first_dispatch`, `memoized_current`
  * event.handler.nullish: `handler_nullish`
  * event.handler.not-callable: `handler_not_callable`
  * event.handler.dev-warning: `handler_dev_warning`, `production_no_warning`
  * event.handler.untracked: `handler_untracked`, `dispatch_untracked`, `handler_context`
-/
import SvelteRender.Pkg12Events04Dispatch

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread (evKey ElS)

variable {P : Pr}

/-! ## The setting -/

/-- From the state `a`, which the program reaches, the element `y` is created with the event attribute
    `name={e}`, without spread attributes; `c` is the state afterwards. -/
structure Made (P : Pr) (d : Decl) (name : String) (e : Ex) (y : Nat) (a c : St) : Prop where
  reach : Reach P a
  regular : d.merges = false
  names : (d.events.map (·.1)).Nodup
  attr : (name, e) ∈ d.events
  el : y = a.ne
  eq : c = step P 0 a (.create d)
  oof : c.oof = false

/-- The creation of an element without spread attributes does not depend on the fuel. -/
theorem create_fuel {d : Decl} (h : d.merges = false) (n : Nat) (a : St) :
    step P n a (.create d) = step P 0 a (.create d) := by simp [step, create, h]

/-- A dispatch of an event of the type of the attribute `name`, on `x` from the state `s` with the result `r`,
    runs the handler function `h` of the attribute of `y` in the state `s0`: `q` is the result of the evaluation
    of the handler expression `e`, `r0` that of the handler function. -/
structure Handled (P : Pr) (s : St) (x y : Nat) (name : String) (e : Ex) (h : HFn) (s0 : St) (q r0 r : R) :
    Prop where
  called : CalledAt P s x (eventAttributeTarget name).type y (lisOf name h) s0 r0 r
  before : Moves P s s0
  same : Le P s s0
  fin : ∃ n, q = evalH P n h (s0.start y name) ∧ q.1.oof = false ∧
    r0 = restore s0 (finishH P (go P n) y name e q) ∧ r0.1.oof = false

theorem Made.moves {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St} (m : Made P d name e y a c) :
    Moves P a c := by
  have hm := step_moves (P := P) 0 a (.create d) (by rw [← m.eq]; exact m.oof)
  rw [← m.eq] at hm; exact hm

/-- The expression of a `$derived` of the program is the one of the program in every state. -/
theorem der_expr {s : St} (h : Moves P P.init s) (j : Nat) : (s.ders (.der j)).e = P.ders j := by
  induction h with
  | refl => rfl
  | @tail s s' _ m ih =>
    refine Eq.trans ?_ ih
    cases m with
    | eval e ho => exact (e.core.expr _).1
    | regular d hm hn ho =>
      exact congrArg DRec.e ((attachAll_alloc (P := P) s.ne d.events s).old _ fun _ h => by cases h)
    | merged d hm ho => exact congrArg DRec.e ((mkEnts_ok (P := P) d.entries s).1.old _ fun _ h => by cases h)
    | effect j hj ho => rfl
    | job n f hf ho =>
      obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f s ho
      rw [e]; exact (l.expr _).1
    | listen he t c lb ho => rfl

theorem Made.listens {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St} (m : Made P d name e y a c) :
    ∃ h, HOK P c y name e h ∧ h.newIn a ∧ ∀ s, Moves P c s → WF P s ∧ Listens P s y name e h := by
  obtain ⟨h, h1, h2⟩ := listens_create (P := P) (s := a) 0 d m.regular m.names m.attr
  rw [← m.eq, ← m.el] at h1
  have hw : WF P c := by
    have hm := step_moves (P := P) 0 a (.create d) (by rw [← m.eq]; exact m.oof)
    rw [← m.eq] at hm
    exact wf_moves hm (wf_reach m.reach)
  exact ⟨h, h1.choose_spec.2.2.2, h2, fun s ms => ⟨wf_moves ms hw, listens_moves ms hw (evKey_ne (event_key m.attr)) h1⟩⟩

/-- Every dispatch whose event path has the element runs its handler function, once. -/
theorem handled {s : St} (w : WF P s) {y : Nat} {name : String} {e : Ex} {h : HFn} (hl : Listens P s y name e h)
    {x : Nat} (hy : y ∈ path s.els s.ne x) {r : R}
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r) :
    ∃ s0 q r0, Handled P s x y name e h s0 q r0 r := by
  obtain ⟨el, h1, _, h3, h4⟩ := hl
  obtain ⟨s0, r0, hc⟩ := called_once (P := P) (l := lisOf name h) (fun x el he => (w.els x el he).par) hy h1 rfl h3 hr
  obtain ⟨hev, hle, ho⟩ := hc.before
  obtain ⟨_, _, _, _, _, h5, h6⟩ := hc
  obtain ⟨n, h7, h8⟩ := hnd_listens h4 h5
  exact ⟨s0, _, r0, ⟨_, _, by assumption, by assumption, by assumption, h5, h6⟩, .ev hev ho, hle, n, rfl, h7, h8,
    h5.choose_spec.2⟩

/-- The dispatch of an event by code, `x.dispatchEvent(...)`, in whatever evaluation it occurs, is the dispatch that
    the theorems are about. -/
theorem fire_dispatch {u : Val} {x : Nat} {t : String} {s : St} {r : R} (h : Runs P (.ex u (.fire x t)) s r) :
    Runs P (.disp (handlersAt s x t)) s r := by
  obtain ⟨n, h1, h2⟩ := h
  cases n with
  | zero => rw [← h1] at h2; simp [go] at h2
  | succ n => exact ⟨n, h1, h2⟩

/-! ## The value of the handler expression is called -/

/-- When the value is a function, the handler function calls it with the element as the this value. -/
theorem Handled.calls {s : St} {x y : Nat} {name : String} {e : Ex} {h : HFn} {s0 : St} {q r0 r : R}
    (hh : Handled P s x y name e h s0 q r0 r) {f : Nat} (hq : q.2 = .ok (.fn f)) :
    ∃ r1, Runs P (.call f (.el y)) q.1 r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨n, _, _, h1, h2⟩ := hh.fin
  have e1 : finishH P (go P n) y name e q = go P n (.call f (.el y)) q.1 := by
    unfold finishH
    simp [hq, warns, Val.callable, Val.nullish, callVal]
  rw [e1] at h1
  exact ⟨_, ⟨n, rfl, by rw [h1] at h2; exact h2⟩, h1⟩

/-- **The handler function is the function of the handler expression, created once** (event.handler.function):
    when the handler expression is a function expression or an arrow function, the creation of the element creates
    the function object `f` (it did not exist in `a`, and it exists in `c`); it is the same afterwards, and every
    dispatch calls `f`, in the state in which the handler function starts: no other code runs and no other
    function object is created before. -/
theorem handler_function {d : Decl} {name : String} {arrow : Bool} {b y : Nat} {a c : St}
    (m : Made P d name (.func arrow b) y a c) :
    ∃ f, a.nc ≤ f ∧ f < c.nc ∧ ∀ s, Moves P c s → s.clos f = ⟨arrow, b, .undef⟩ ∧
      ∀ x r, y ∈ path s.els s.ne x → Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r →
        ∃ s0 r0 r1, CalledAt P s x (eventAttributeTarget name).type y (lisOf name (.value (.fn f))) s0 r0 r ∧
          Runs P (.call f (.el y)) (s0.start y name) r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨h, h1, h2, h3⟩ := m.listens
  cases h1 with
  | @func _ _ f hc _ =>
    refine ⟨f, h2.1 f rfl, hc, fun s ms => ?_⟩
    obtain ⟨w, hl⟩ := h3 s ms
    refine ⟨?_, fun x r hy hr => ?_⟩
    · obtain ⟨_, _, _, _, hk⟩ := hl
      cases hk with | func _ h => exact h
    · obtain ⟨s0, q, r0, hh⟩ := handled w hl hy hr
      have hq : q = (s0.start y name, .ok (.fn f)) := by obtain ⟨n, h, _⟩ := hh.fin; exact h
      obtain ⟨r1, h4, h5⟩ := hh.calls (f := f) (by rw [hq])
      rw [hq] at h4
      exact ⟨s0, r0, r1, hh.called, h4, h5⟩
  | reread hf _ => cases hf
  | memo hf _ _ _ _ => cases hf

/-- **An arrow function keeps its lexical this value** (event.handler.arrow-lexical): the body of a handler
    expression that is an arrow function runs with the this value undefined, in production and in dev mode
    (`P.dev` is arbitrary), and the body of a function expression with the element as the this value. -/
theorem handler_arrow_lexical {d : Decl} {name : String} {arrow : Bool} {b y : Nat} {a c : St}
    (m : Made P d name (.func arrow b) y a c) {s : St} (ms : Moves P c s) {x : Nat} {r : R}
    (hy : y ∈ path s.els s.ne x) (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r) :
    ∃ f s0 r0 r1, CalledAt P s x (eventAttributeTarget name).type y (lisOf name (.value (.fn f))) s0 r0 r ∧
      Runs P (.ex (if arrow then .undef else .el y) (P.bodies b))
        ((s0.start y name).obs [.enter f (if arrow then .undef else .el y)]) r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨f, _, hf, h⟩ := handler_function m
  obtain ⟨_, h1⟩ := h s ms
  obtain ⟨s0, r0, r1, h2, ⟨n, h3, h4⟩, h5⟩ := h1 x r hy hr
  have hcl := (h s0 (ms.trans (.ev h2.before.1 h2.before.2.2))).1
  cases n with
  | zero => rw [← h3] at h4; simp [go] at h4
  | succ n =>
    refine ⟨f, s0, r0, r1, h2, ⟨n, ?_, h4⟩, h5⟩
    rw [← h3]
    have hcl' : (s0.start y name).clos f = ⟨arrow, b, .undef⟩ := hcl
    simp [go, hcl']

/-! ## Expressions that are evaluated anew -/

/-- **A handler expression without a call is evaluated at each call of the handler function**
    (event.handler.reevaluated), in the state `s0` in which the handler function is called, and the function that
    this evaluation gives is called. The state of the listener has no value of the expression (`.reread e`). -/
theorem handler_reevaluated {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St} (m : Made P d name e y a c)
    (hf : e.isFunc = false) (hc : e.hasCall = false) {s : St} (ms : Moves P c s) {x : Nat} {r : R}
    (hy : y ∈ path s.els s.ne x) (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r) :
    ∃ s0 q r0, Handled P s x y name e (.reread e) s0 q r0 r ∧ Runs P (.ex .undef e) (s0.start y name) q ∧
      ∀ f, q.2 = .ok (.fn f) → ∃ r1, Runs P (.call f (.el y)) q.1 r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨h, h1, _, h3⟩ := m.listens
  obtain ⟨w, hl⟩ := h3 s ms
  cases h1 with
  | func _ _ => cases hf
  | memo _ h' _ _ _ => rw [hc] at h'; cases h'
  | reread _ _ =>
    obtain ⟨s0, q, r0, hh⟩ := handled w hl hy hr
    obtain ⟨n, h4, h5, _⟩ := id hh.fin
    exact ⟨s0, q, r0, hh, ⟨n, h4.symm, h5⟩, fun f hq => hh.calls hq⟩

theorem runs_read {i : Nat} {s : St} {q : R} (h : Runs P (.ex .undef (.sv i)) s q) : q.2 = .ok (s.src i) := by
  obtain ⟨n, rfl, ho⟩ := h
  match n, ho with
  | 0, ho => simp [go] at ho
  | 1, ho => simp [go] at ho
  | n + 2, _ => rfl

theorem runs_cell {i : Nat} {s : St} {q : R} (h : Runs P (.ex .undef (.cell i)) s q) :
    q = (s, .ok (s.cells i)) := by
  obtain ⟨n, rfl, ho⟩ := h
  match n, ho with
  | 0, ho => simp [go] at ho
  | n + 1, _ => rfl

/-- **`onclick={state}`** (event.handler.reevaluated): the function called is the value that the `$state`
    variable has when the handler function is called. -/
theorem reevaluated_state {d : Decl} {name : String} {i y : Nat} {a c : St} (m : Made P d name (.sv i) y a c)
    {s : St} (ms : Moves P c s) {x : Nat} {r : R} (hy : y ∈ path s.els s.ne x)
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r) :
    ∃ s0 q r0, Handled P s x y name (.sv i) (.reread (.sv i)) s0 q r0 r ∧ q.2 = .ok (s0.src i) ∧
      ∀ f, s0.src i = .fn f → ∃ r1, Runs P (.call f (.el y)) q.1 r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨s0, q, r0, h1, h2, h3⟩ := handler_reevaluated m rfl rfl ms hy hr
  have hq := runs_read h2
  exact ⟨s0, q, r0, h1, hq, fun f hf => h3 f (by rw [hq]; exact congrArg _ hf)⟩

/-- The value `v` is the result of an evaluation of the expression `e` in the run that led to `s` (`EvalOf`) that read
    signals only with the values they have in the state `s`: each recorded read is up to date (sec-isdirty), and has the
    value of the signal. -/
def CurrentValue (P : Pr) (e : Ex) (s : St) (v : Except Val Val) : Prop :=
  ∃ k deps, EvalOf P s k e deps v ∧ ∀ d ∈ deps, UpToDate s s.busy d ∧ s.cur d.sig = d.val

/-- The evaluation of `e` threw because it read a derived that was being evaluated (`derived_references_self`,
    sec-executederived step 3): the event was dispatched by the evaluation of that derived. -/
def SelfRead (P : Pr) (e : Ex) (s : St) (v : Except Val Val) : Prop :=
  (∃ y, v = .error y) ∧ ∃ k deps, EvalOf P s k e deps v ∧ ∃ d ∈ deps, d.val = none

theorem EvalOf.current {s : St} {k : DId} {e : Ex} {deps : List Dep} {v : Except Val Val} (h : EvalOf P s k e deps v)
    (hu : ∀ d ∈ deps, UpToDate s s.busy d ∧ DOK s d) : CurrentValue P e s v ∨ SelfRead P e s v := by
  by_cases hn : ∃ d ∈ deps, d.val = none
  · refine .inr ⟨?_, k, deps, h, hn⟩
    cases v with
    | error y => exact ⟨y, rfl⟩
    | ok v => obtain ⟨d, h1, h2⟩ := hn; exact absurd h2 (h.some d h1)
  · refine .inl ⟨k, deps, h, fun d hd => ⟨(hu d hd).1, ?_⟩⟩
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp fun e => hn ⟨d, hd, e⟩
    rw [hw]; exact (hu d hd).2.2 (hu d hd).1.1 w hw

/-- Get of a derived that is not being evaluated gives a current value, unless its evaluation, by a nested
    dispatch, changed state or read a derived that was being evaluated (`St.ch`). -/
theorem get_current {n : Nat} {k : DId} {s : St} (hi : SInv P s) (hb : k ∉ s.busy)
    (ho : (go P n (.get (.d k)) s).1.oof = false) :
    (∃ deps, EvalOf P (go P n (.get (.d k)) s).1 k (s.ders k).e deps (go P n (.get (.d k)) s).2) ∧
      ((go P n (.get (.d k)) s).1.ch = s.ch →
        CurrentValue P (s.ders k).e (go P n (.get (.d k)) s).1 (go P n (.get (.d k)) s).2 ∨
          SelfRead P (s.ders k).e (go P n (.get (.d k)) s).1 (go P n (.get (.d k)) s).2) := by
  have h := go_spec n (.get (.d k)) s hi ho
  have l := go_le (P := P) n (.get (.d k)) s
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h2 hb
  have h5 := h1.inv.run k _ h3
  rw [(l.expr k).1] at h5
  exact ⟨⟨_, h5⟩, fun e => h5.current fun d hd => ⟨by rw [l.busy]; exact (h4 e).dep hd, h1.inv.deps k d hd⟩⟩

/-- **`onclick={derived}`** (event.handler.reevaluated): the value of a `$derived` variable is current for the
    state when the handler function is called, also when its dependencies were changed and no flush has run. The
    exceptions are those of `memoized_current`. -/
theorem reevaluated_derived {d : Decl} {name : String} {j y : Nat} {a c : St} (m : Made P d name (.dv j) y a c)
    {s : St} (ms : Moves P c s) {x : Nat} {r : R} (hy : y ∈ path s.els s.ne x)
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r) (hb : .der j ∉ s.busy) :
    ∃ s0 q r0, Handled P s x y name (.dv j) (.reread (.dv j)) s0 q r0 r ∧
      (q.1.ch = s0.ch → CurrentValue P (P.ders j) q.1 q.2 ∨ SelfRead P (P.ders j) q.1 q.2) ∧
      ∀ f, q.2 = .ok (.fn f) → ∃ r1, Runs P (.call f (.el y)) q.1 r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨_, _, _, hw⟩ := m.listens
  obtain ⟨s0, q, r0, h1, ⟨n, h2, h3⟩, h4⟩ := handler_reevaluated m rfl rfl ms hy hr
  refine ⟨s0, q, r0, h1, ?_, h4⟩
  cases n with
  | zero => rw [← h2] at h3; simp [go] at h3
  | succ n =>
    have e : go P (n + 1) (.ex .undef (.dv j)) (s0.start y name) = go P n (.get (.d (.der j))) (s0.start y name) := rfl
    rw [e] at h2
    have hi : SInv P (s0.start y name) := (hw s0 (ms.trans h1.before)).1.inv.quiet _
    have := (get_current (n := n) (k := .der j) hi (by show _ ∉ s0.busy; rw [h1.same.busy]; exact hb)
      (by rw [h2]; exact h3)).2
    rw [h2] at this
    have hj : (s0.ders (.der j)).e = P.ders j :=
      der_expr ((reach_moves m.reach).trans ((m.moves.trans ms).trans h1.before)) j
    rw [← hj]; exact this

/-- An assignment to a `$state` variable outside a derived has its effect at once, before any flush, so a
    dispatch that follows calls the new value (event.handler.reevaluated, `reevaluated_state`). -/
theorem assigned_state {s : St} (h : Reach P s) (n i : Nat) (v : Val)
    (ho : (step P n s (.run (.setS i (.lit v)))).oof = false) : (step P n s (.run (.setS i (.lit v)))).src i = v := by
  have ht := (reach_top h).1
  match n, ho with
  | 0, ho => simp [step, go, report] at ho
  | 1, ho => simp [step, go, report, R.andThen] at ho
  | n + 2, _ =>
    by_cases e : v = s.src i
    · simp [step, go, report, R.andThen, writeS, inDerived, ht, ← e]
    · simp [step, go, report, R.andThen, writeS, inDerived, ht, e, upd]

/-! ## Imported bindings -/

/-- **An imported binding is read when the event is dispatched** (event.handler.imports): the value used is the
    one that the binding has when the handler function is called, and if it is a function it is called. -/
theorem handler_imports {d : Decl} {name : String} {i y : Nat} {a c : St} (m : Made P d name (.cell i) y a c)
    {s : St} (ms : Moves P c s) {x : Nat} {r : R} (hy : y ∈ path s.els s.ne x)
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r) :
    ∃ s0 r0, Handled P s x y name (.cell i) (.reread (.cell i)) s0 (s0.start y name, .ok (s0.cells i)) r0 r ∧
      ∀ f, s0.cells i = .fn f → ∃ r1, Runs P (.call f (.el y)) (s0.start y name) r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨s0, q, r0, h1, h2, h3⟩ := handler_reevaluated m rfl rfl ms hy hr
  have hq := runs_cell h2
  subst hq
  exact ⟨s0, r0, h1, fun f hf => h3 f (congrArg Except.ok hf)⟩

/-- A reassignment of the binding by its module has its effect at once, for the dispatches that follow
    (event.handler.imports, `handler_imports`). -/
theorem assigned_import (s : St) (n i : Nat) (v : Val) (ho : (step P n s (.run (.setC i (.lit v)))).oof = false) :
    (step P n s (.run (.setC i (.lit v)))).cells i = v := by
  match n, ho with
  | 0, ho => simp [step, go, report] at ho
  | 1, ho => simp [step, go, report, R.andThen] at ho
  | n + 2, _ => simp [step, go, report, R.andThen, upd]

/-! ## Expressions with a call -/

/-- **A handler expression with a call is not evaluated when the element is created** (event.handler.memoized):
    the creation evaluates nothing. It logs nothing, writes nothing, reports no exception, evaluates and reads no
    derived; it creates function objects (for the function expressions among the attributes) and memos without a
    value, and adds the element. -/
theorem memoized_not_at_creation {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St}
    (m : Made P d name e y a c) :
    (∃ clos nc ders nm el, c = { a with clos, nc, ders, nm, els := upd a.els y (some el), ne := a.ne + 1 }) ∧
      (∀ j, c.ders (.der j) = a.ders (.der j)) ∧ (∀ i, i < a.nm → c.ders (.memo i) = a.ders (.memo i)) ∧
      ∀ i, a.nm ≤ i → i < c.nm → (c.ders (.memo i)).val = none := by
  have al := attachAll_alloc (P := P) a.ne d.events a
  have e1 : c = (attachAll P a.ne d.events a).1.addEl
      ⟨d.par a, false, [], (attachAll P a.ne d.events a).2, [], ElS.init⟩ := by
    rw [m.eq]; simp [step, create, m.regular, m.names]
  have hnE : (attachAll P a.ne d.events a).1.ne = a.ne := by rw [al.eq]
  have hnm : c.nm = (attachAll P a.ne d.events a).1.nm := by rw [e1]; rfl
  have hd : c.ders = (attachAll P a.ne d.events a).1.ders := by rw [e1]; rfl
  refine ⟨⟨c.clos, c.nc, c.ders, c.nm, ⟨d.par a, false, [], (attachAll P a.ne d.events a).2, [], ElS.init⟩, ?_⟩, fun j => ?_,
    fun i hi => ?_, fun i h1 h2 => ?_⟩
  · have h2 := al.eq
    generalize attachAll P a.ne d.events a = q at e1 h2 hnE ⊢
    rw [m.el, e1]
    unfold St.addEl
    rw [h2]
  · rw [hd]; exact al.old _ fun _ h => by cases h
  · rw [hd]; exact al.old _ fun _ h => by cases h; exact .inl hi
  · obtain ⟨_, _, h3, _⟩ := al.new i h1 (hnm ▸ h2)
    rw [hd, h3]

/-- **It is first evaluated when the event is first dispatched** (event.handler.memoized): if the implementation
    evaluates the expression at every call, the listener holds the expression only (`.reread e`). If it memoizes
    it, the memo `i` has no value in every later state, unless the handler function has run. -/
theorem memoized_first_dispatch {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St} (m : Made P d name e y a c)
    (hf : e.isFunc = false) (hc : e.hasCall = true) :
    (P.memo = false ∧ ∀ s, Moves P c s → Listens P s y name e (.reread e)) ∨
      (P.memo = true ∧ ∃ i, a.nm ≤ i ∧ i < c.nm ∧ ∀ s, Moves P c s → Listens P s y name e (.memo i e) ∧
        ∃ lg, s.log = c.log ++ lg ∧ (Obs.run y name ∈ lg ∨ (s.ders (.memo i)).val = none)) := by
  obtain ⟨h, h1, h2, h3⟩ := m.listens
  cases h1 with
  | func _ _ => cases hf
  | reread _ hp => exact .inl ⟨by simpa [hc] using hp, fun s ms => (h3 s ms).2⟩
  | @memo _ i _ _ hp hi ho =>
    have hn : a.nm ≤ i := h2.2 i e rfl
    refine .inr ⟨hp, i, hn, hi, fun s ms => ⟨(h3 s ms).2, ?_⟩⟩
    have wc := (h3 c .refl).1
    have wa := wf_reach m.reach
    have hu : Un (· = i) c := by
      have e1 : c = (attachAll P a.ne d.events a).1.addEl
          ⟨d.par a, false, [], (attachAll P a.ne d.events a).2, [], ElS.init⟩ := by
        rw [m.eq]; simp [step, create, m.regular, m.names]
      have hua : Un (· = i) a := by
        have hb := wa.bound
        exact ⟨fun m hm => hb.val m (hm ▸ hn), fun m hm => hb.ver m (hm ▸ hn), fun k d hd m hm => hb.deps k d hd m (hm ▸ hn),
          fun d hd m hm => hb.acc d hd m (hm ▸ hn), fun f d hd m hm => hb.eff f d hd m (hm ▸ hn)⟩
      rw [e1]
      exact Un.congr ((attachAll_alloc (P := P) a.ne d.events a).un hua) rfl rfl rfl
    obtain ⟨lg, h4, h5⟩ := moves_un ms wc hi ho.2 hu
    exact ⟨lg, h4, h5.imp id fun h => h.val i rfl⟩

/-- **The value used for a dispatch is current** (event.handler.memoized): it is the result of an evaluation of
    the handler expression that is performed by this call, or, when the implementation memoizes, of one that read
    signals only with the values that they have now (`CurrentValue`); if it is a function, it is called. The condition
    `hb` says that the dispatch does not come from the evaluation of the expression itself; between operations it holds
    (`reach_top`). The condition `q.1.ch = s0.ch` says that the evaluation of the handler expression does not itself, by
    a dispatch of another event, change state or read a derived that is being evaluated. `SelfRead` is an exception: the
    memo was evaluated by an event that the evaluation of a derived dispatched, and read that derived. The memo then
    keeps the exception `derived_references_self` until the derived has another version
    (reactivity.derived.error-value), as the reference does. -/
theorem memoized_current {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St} (m : Made P d name e y a c)
    (hf : e.isFunc = false) {s : St} (ms : Moves P c s) {x : Nat} {r : R} (hy : y ∈ path s.els s.ne x)
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r)
    (hb : ∀ i, (s.ders (.memo i)).owner = some (y, name) → .memo i ∉ s.busy) :
    ∃ h s0 q r0, Handled P s x y name e h s0 q r0 r ∧
      (Runs P (.ex .undef e) (s0.start y name) q ∨ (P.memo = true ∧ e.hasCall = true ∧
        (∃ k deps, EvalOf P q.1 k e deps q.2) ∧
        (q.1.ch = s0.ch → CurrentValue P e q.1 q.2 ∨ SelfRead P e q.1 q.2))) ∧
      ∀ f, q.2 = .ok (.fn f) → ∃ r1, Runs P (.call f (.el y)) q.1 r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨h, h1, _, h3⟩ := m.listens
  obtain ⟨w, hl⟩ := h3 s ms
  obtain ⟨s0, q, r0, hh⟩ := handled w hl hy hr
  refine ⟨h, s0, q, r0, hh, ?_, fun f hq => hh.calls hq⟩
  obtain ⟨n, h4, h5, _⟩ := hh.fin
  obtain ⟨_, _, _, _, hk⟩ := hl
  cases hk with
  | func _ _ => cases hf
  | reread _ _ => exact .inl ⟨n, h4.symm, h5⟩
  | @memo _ i _ hc hp _ ho =>
    refine .inr ⟨hp, hc, ?_⟩
    have hi : SInv P (s0.start y name) := (h3 s0 (ms.trans hh.before)).1.inv.quiet _
    have he : ((s0.start y name).ders (.memo i)).e = e := (hh.same.expr _).1.trans ho.1
    have hb' : .memo i ∉ (s0.start y name).busy := by
      show _ ∉ s0.busy; rw [hh.same.busy]; exact hb i ho.2
    have := get_current (n := n) (k := .memo i) hi hb' (by rw [h4] at h5; exact h5)
    rw [he] at this
    subst h4
    exact ⟨⟨_, this.1⟩, this.2⟩

/-- The bodies of the function expressions and arrow functions that can be the value of an expression, with whether each is an
    arrow function; none if the value can come from anything else than a literal or a function that this evaluation creates:
    `enabled ? () => f(this) : null`, `(log(), () => f(this))`. (event.handler.arrow-lexical) -/
def Ex.made : Ex → Option (List (Bool × Nat))
  | .lit v => if v.callable then none else some []
  | .func a b => some [(a, b)]
  | .out _ e | .pick e => e.made
  | .seq _ b => b.made
  | .cond _ a b => match a.made, b.made with
    | some l, some l' => some (l ++ l')
    | _, _ => none
  | _ => none

/-- A function that the evaluation of an expression with the this value `t` creates outside every function, and that is the
    value of the expression, keeps `t` (event.handler.arrow-lexical). -/
theorem made_value : ∀ (n : Nat) (e : Ex) (t : Val) (s : St) (l : List (Bool × Nat)) (f : Nat), e.made = some l →
    (go P n (.ex t e) s).1.oof = false → (go P n (.ex t e) s).2 = .ok (.fn f) →
    f < (go P n (.ex t e) s).1.nc ∧ ∃ a b, (a, b) ∈ l ∧ (go P n (.ex t e) s).1.clos f = ⟨a, b, t⟩
  | 0, e, t, s, l, f, _, ho, _ => by simp [go] at ho
  | n + 1, e, t, s, l, f, hl, ho, hv => by
    cases e with
    | lit v =>
      simp only [go, Except.ok.injEq] at hv
      subst hv; simp [Ex.made, Val.callable] at hl
    | func a b =>
      simp only [go, Except.ok.injEq, Val.fn.injEq] at hv
      simp only [Ex.made, Option.some.injEq] at hl
      subst hl; subst hv
      exact ⟨by simp [go], a, b, List.mem_singleton.mpr rfl, by simp [go, upd]⟩
    | pick a => exact made_value n a t s l f hl ho hv
    | out lb a =>
      have ih := made_value n a t s l f hl
      simp only [go, R.andThen] at ho hv ⊢
      generalize go P n (.ex t a) s = q at ho hv ih ⊢
      obtain ⟨s1, v⟩ := q
      cases v with
      | error y => cases hv
      | ok v => exact ih ho hv
    | seq a b =>
      simp only [go, R.andThen] at ho hv ⊢
      generalize go P n (.ex t a) s = q at ho hv ⊢
      obtain ⟨s1, v⟩ := q
      cases v with
      | error y => cases hv
      | ok v => exact made_value n b t s1 l f hl ho hv
    | cond c a b =>
      simp only [go, R.andThen] at ho hv ⊢
      simp only [Ex.made] at hl
      generalize go P n (.ex t c) s = q at ho hv ⊢
      obtain ⟨s1, v⟩ := q
      cases v with
      | error y => cases hv
      | ok v =>
        split at hl
        · rename_i l1 l2 h1 h2
          cases hl
          simp only at ho hv ⊢
          cases hb : v.truthy with
          | true =>
            simp only [hb, ite_true] at ho hv ⊢
            obtain ⟨h3, a', b', h4, h5⟩ := made_value n a t s1 l1 f h1 ho hv
            exact ⟨h3, a', b', List.mem_append_left _ h4, h5⟩
          | false =>
            simp only [hb, Bool.false_eq_true, ite_false] at ho hv ⊢
            obtain ⟨h3, a', b', h4, h5⟩ := made_value n b t s1 l2 f h2 ho hv
            exact ⟨h3, a', b', List.mem_append_right _ h4, h5⟩
        · cases hl
    | _ => simp [Ex.made] at hl

/-- **An arrow function nested in a handler expression keeps its lexical this value** (event.handler.arrow-lexical): when
    the value of the handler expression `e` is a function that `e` itself creates (`Ex.made`), as in
    `enabled ? () => f(this) : null`, the body of an arrow function runs with the this value undefined, and that of a function
    expression with the element, in production and in dev mode, whether the implementation memoizes the expression or evaluates
    it at each call. The condition `hb` is that of `memoized_current`. -/
theorem handler_nested_arrow {d : Decl} {name : String} {e : Ex} {y : Nat} {a c : St} (m : Made P d name e y a c)
    (hf : e.isFunc = false) {l : List (Bool × Nat)} (hl : e.made = some l) {s : St} (ms : Moves P c s) {x : Nat} {r : R}
    (hy : y ∈ path s.els s.ne x) (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget name).type)) s r)
    (hb : ∀ i, (s.ders (.memo i)).owner = some (y, name) → .memo i ∉ s.busy) :
    ∃ h s0 q r0, Handled P s x y name e h s0 q r0 r ∧
      ∀ f, q.2 = .ok (.fn f) → ∃ arrow b r1, (arrow, b) ∈ l ∧
        Runs P (.ex (if arrow then .undef else .el y) (P.bodies b))
          (q.1.obs [.enter f (if arrow then .undef else .el y)]) r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨h, s0, q, r0, hh, h1, h2⟩ := memoized_current m hf ms hy hr hb
  refine ⟨h, s0, q, r0, hh, fun f hq => ?_⟩
  obtain ⟨r1, ⟨n, h3, h4⟩, h5⟩ := h2 f hq
  have key : ∃ arrow b, (arrow, b) ∈ l ∧ q.1.clos f = ⟨arrow, b, .undef⟩ := by
    rcases h1 with ⟨k, rfl, ho⟩ | ⟨_, _, ⟨k, deps, n', s1, s2, _, _, hg, ho, _, hp⟩, _⟩
    · exact (made_value k e .undef _ l f hl ho hq).2
    · have := made_value (P := P) n' e .undef s1 l f hl
      rw [hg] at this
      obtain ⟨h6, arrow, b, h7, h8⟩ := this ho hq
      exact ⟨arrow, b, h7, (hp.2.1 f h6).trans h8⟩
  obtain ⟨arrow, b, h6, h7⟩ := key
  refine ⟨arrow, b, r1, h6, ?_, h5⟩
  cases n with
  | zero => rw [← h3] at h4; simp [go] at h4
  | succ n => exact ⟨n, by rw [← h3]; simp [go, h7], h4⟩

/-! ## Values that are not functions -/

/-- **A nullish value does nothing** (event.handler.nullish): when the value of the handler expression is
    undefined or null, the handler function returns undefined without an exception (so none is reported), and it
    changes nothing after the evaluation of the expression (nothing is called), except for the warning of dev mode
    when the expression has side effects. -/
theorem handler_nullish {s : St} {x y : Nat} {name : String} {e : Ex} {h : HFn} {s0 : St} {q r0 r : R}
    (hh : Handled P s x y name e h s0 q r0 r) {v : Val} (hq : q.2 = .ok v) (hv : v = .undef ∨ v = .null) :
    r0.2 = .ok .undef ∧ (report r0).errs = q.1.errs ∧
      (e.sideEffects = false → r0 = restore s0 (q.1, .ok .undef)) := by
  obtain ⟨n, _, _, h1, _⟩ := hh.fin
  have hn : v.nullish = true := by rcases hv with rfl | rfl <;> rfl
  have e1 : finishH P (go P n) y name e q =
      (if warns P e q.2 then q.1.obs [.warn y name] else q.1, .ok .undef) := by
    unfold finishH; simp [hq, hn]
  rw [e1] at h1
  subst h1
  refine ⟨rfl, ?_, fun hs => ?_⟩
  · simp only [report, restore]; split <;> rfl
  · have : warns P e q.2 = false := by simp [warns, hq, hn, hs]
    rw [this]; rfl

/-- **A value that is not callable is a TypeError** (event.handler.not-callable): when the value of the handler
    expression is neither undefined, null nor callable (a String, a number, a Boolean, an object), and is not an
    object with a `call` or `apply` property (`.obj true`, implementation-defined), the handler function throws a
    TypeError, and the host reports it. -/
theorem handler_not_callable {s : St} {x y : Nat} {name : String} {e : Ex} {h : HFn} {s0 : St} {q r0 r : R}
    (hh : Handled P s x y name e h s0 q r0 r) {v : Val} (hq : q.2 = .ok v) (hn : v ≠ .undef ∧ v ≠ .null)
    (hc : ∀ f, v ≠ .fn f) (ho : v ≠ .obj true) :
    r0.2 = .error typeError ∧ (report r0).errs = q.1.errs ++ [typeError] := by
  obtain ⟨n, _, _, h1, _⟩ := hh.fin
  have hn' : v.nullish = false := by cases v <;> simp_all [Val.nullish]
  have e1 : (finishH P (go P n) y name e q).2 = .error typeError ∧
      (finishH P (go P n) y name e q).1.errs = q.1.errs := by
    unfold finishH
    simp only [hq, hn', Bool.false_eq_true, ↓reduceIte]
    unfold callVal
    split
    · exact absurd rfl (hc _)
    · exact absurd rfl ho
    · refine ⟨rfl, ?_⟩; dsimp only; split <;> rfl
  subst h1
  refine ⟨e1.1, ?_⟩
  simp only [report, restore, e1.1, e1.2]

/-- The condition of the warning, in the words of event.handler.dev-warning: the value of the handler expression
    is not callable and it is neither undefined nor null, or the evaluation threw, or the handler expression has
    side effects. -/
def BadHandler (e : Ex) (c : Except Val Val) : Prop :=
  (∀ f, c ≠ .ok (.fn f)) ∧ ((∃ v, c = .ok v ∧ v ≠ .undef ∧ v ≠ .null) ∨ (∃ y, c = .error y) ∨ e.sideEffects = true)

theorem warns_iff (e : Ex) (c : Except Val Val) : warns P e c = true ↔ P.dev = true ∧ BadHandler e c := by
  unfold warns BadHandler
  cases P.dev
  · simp
  · cases c with
    | error y => simp
    | ok v => cases v <;> simp [Val.callable, Val.nullish]

/-- **The warning `event_handler_invalid`** (event.handler.dev-warning): in dev mode, a handler function adds the
    warning to the log, after the evaluation of the handler expression, exactly when the value is not callable and
    one of the conditions holds (`BadHandler`), each time that it is called. When the value is not a function, the
    rest of the handler function adds no warning; when the evaluation threw, the exception is rethrown after the
    warning, and nothing else happens. -/
theorem handler_dev_warning {s : St} {x y : Nat} {name : String} {e : Ex} {h : HFn} {s0 : St} {q r0 r : R}
    (hh : Handled P s x y name e h s0 q r0 r) :
    (∃ w l, r0.1.log = q.1.log ++ w ++ l ∧
      (P.dev = true ∧ BadHandler e q.2 → w = [.warn y name]) ∧ (¬ (P.dev = true ∧ BadHandler e q.2) → w = []) ∧
      ((∀ f, q.2 ≠ .ok (.fn f)) → ∀ x k, Obs.warn x k ∉ l) ∧ (∀ v, q.2 = .error v → l = [])) ∧
      ∀ v, q.2 = .error v → r0.2 = .error v := by
  obtain ⟨n, _, _, h1, _⟩ := hh.fin
  subst h1
  have hw := warns_iff (P := P) e q.2
  have h0 : (if warns P e q.2 then q.1.obs [.warn y name] else q.1).log =
      q.1.log ++ if warns P e q.2 then [.warn y name] else [] := by split <;> simp [St.obs]
  refine ⟨?_, fun v hv => by simp [restore, finishH, hv]⟩
  have key : ∃ l, (finishH P (go P n) y name e q).1.log =
      q.1.log ++ (if warns P e q.2 then [.warn y name] else []) ++ l ∧
      ((∀ f, q.2 ≠ .ok (.fn f)) → ∀ x k, Obs.warn x k ∉ l) ∧ (∀ v, q.2 = .error v → l = []) := by
    unfold finishH
    dsimp only
    split
    · exact ⟨[], by rw [h0]; simp, by simp, by simp⟩
    · rename_i v hv
      split
      · exact ⟨[], by rw [h0]; simp, by simp, by simp⟩
      · unfold callVal
        split
        · rename_i f _
          obtain ⟨l, h2, _⟩ := (go_le (P := P) n (.call f (.el y))
            (if warns P e q.2 then q.1.obs [.warn y name] else q.1)).log
          exact ⟨l, by rw [h2, h0], fun h => absurd hv (h f), fun v h => by rw [hv] at h; cases h⟩
        · exact ⟨[.unspecified], by simp only [St.obs]; rw [← h0]; rfl, by simp, fun v h => by rw [hv] at h; cases h⟩
        · exact ⟨[], by rw [h0]; simp, by simp, by simp⟩
  obtain ⟨l, h2, h3, h4⟩ := key
  exact ⟨_, l, h2, fun h => by rw [hw.mpr h]; rfl, fun h => by rw [ite_eq_right (fun h' => h (hw.mp h'))], h3, h4⟩

/-- **In production mode the warning is not emitted** (event.handler.dev-warning), in any state of any run,
    also in the middle of an operation. -/
theorem production_no_warning (hd : P.dev = false) {a s : St} (h : Reach P a) (ms : Moves P a s) (x : Nat)
    (key : String) : Obs.warn x key ∉ s.log :=
  noWarn_moves hd ((reach_moves h).trans ms) (fun _ _ h => by cases h) x key

/-! ## Handlers are untracked -/

/-- **A handler function runs without a reaction** (event.handler.untracked): the run of a listener of any kind
    (of an event attribute, of a spread attribute, native) from any state, also in the middle of the evaluation of
    an effect, a derived or a template expression, is the run from the same state with ActiveReaction and
    ActiveEffect null (`St.quiet`), after which ActiveReaction, with exactly the reads that it had recorded, and
    ActiveEffect are restored. It holds whether the handler function returns or throws. -/
theorem handler_untracked {s : St} {x : Nat} {l : Lis} {r : R} (h : Runs P (.hnd x l) s r) :
    (∃ r', Runs P (.hnd x l) s.quiet r' ∧ r = ({ r'.1 with act := s.act, aeff := s.aeff }, r'.2)) ∧
      r.1.act = s.act ∧ r.1.aeff = s.aeff := by
  obtain ⟨n, rfl, ho⟩ := h
  cases n with
  | zero => simp [go] at ho
  | succ n => exact ⟨⟨_, ⟨n + 1, rfl, ho⟩, rfl⟩, rfl, rfl⟩

/-- **No signal that a handler reads becomes a dependency** (event.handler.untracked): a whole dispatch leaves
    ActiveReaction, its recorded reads, and ActiveEffect as they were, also when handlers throw. So the
    dependencies of an effect, a derived or a template expression that dispatches an event do not contain what the
    handlers read. -/
theorem dispatch_untracked {hs : List (Nat × Lis)} {s : St} {r : R} (h : Runs P (.disp hs) s r) :
    r.1.act = s.act ∧ r.1.aeff = s.aeff := by
  obtain ⟨n, rfl, ho⟩ := h
  revert s
  induction n generalizing hs with
  | zero => intro s ho; simp [go] at ho
  | succ n ih =>
    intro s ho
    cases hs with
    | nil => exact ⟨rfl, rfl⟩
    | cons p hs =>
      obtain ⟨x, l⟩ := p
      have e : go P (n + 1) (.disp ((x, l) :: hs)) s = go P n (.disp hs) (report (go P n (.hnd x l) s)) := rfl
      rw [e] at ho ⊢
      obtain ⟨h1, h2⟩ := ih ho
      have ho1 := oof_before ho
      have ho2 : (go P n (.hnd x l) s).1.oof = false := by
        unfold report at ho1; split at ho1 <;> exact ho1
      obtain ⟨_, h3, h4⟩ := handler_untracked ⟨n, rfl, ho2⟩
      have h5 : (report (go P n (.hnd x l) s)).act = s.act ∧ (report (go P n (.hnd x l) s)).aeff = s.aeff := by
        unfold report; split <;> exact ⟨h3, h4⟩
      exact ⟨h1.trans h5.1, h2.trans h5.2⟩

/-- **What the code of a handler observes** (event.handler.untracked): in every state in which ActiveReaction and
    ActiveEffect are null, any further code keeps them null; `$effect.tracking()` is false, and creating an effect
    is an error (sec-effect-rune). -/
theorem handler_context {t : Task} {s : St} {r : R} (h : Runs P t s r) (ha : s.act = none) (he : s.aeff = false) :
    r.1.act = none ∧ r.1.aeff = false ∧ (∀ u, t = .ex u .tracking → r.2 = .ok (.bool false)) ∧
      ∀ u, t = .ex u .mkEffect → r.2 = .error (.err "effect_orphan") := by
  have l := h.le
  obtain ⟨n, rfl, ho⟩ := h
  refine ⟨?_, l.aeff.trans he, fun u hu => ?_, fun u hu => ?_⟩
  · have := l.act; rw [ha] at this; exact this
  · subst hu; cases n with
    | zero => simp [go] at ho
    | succ n => simp [go, ha]
  · subst hu; cases n with
    | zero => simp [go] at ho
    | succ n => simp [go, he]

end SvelteRender.Pkg12Events04
