/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): the requirements of sec-legacy-state,
  sec-legacy-select-indirect and sec-legacy-template-expressions, stated on `Cfg.mount` and
  `Cfg.step`, which the command `legacy-state` runs, for every component of the model language, every
  reachable state and every event.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy04Static

namespace SvelteLegacy.Pkg91AnnexBLegacy04

open SvelteCore
open Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq isObj addB bump setProp)

variable {g : Cfg}

/-! ## What an event does to the template -/

/-- Whether the signal `d` changed in the event `ev` in the state `m`, for an expression that was in
    the iterations `os` before the event and is in `fs` after it. -/
def Cfg.Changed (g : Cfg) (m : MState) (ev : Event) (os fs : List RFrame) (d : Dep) : Bool :=
  changedSig m.rs.env (g.step m ev).rs.env (g.fire m ev).log d || itemsChg os fs d

/-- **What an event does to each template expression**: it is evaluated again exactly when a signal
    that its last evaluation recorded changed; at a new place it is evaluated for the first time. -/
theorem step_at (m : MState) (ev : Event) (p : List Dir) (fs : List RFrame) (k : Kind) (e : Expr)
    (l' : Leaf) (h : g.at (g.step m ev) p = some (fs, k, e, l')) :
    (∃ os l, g.at m p = some (os, k, e, l) ∧ scopeOf os = scopeOf fs ∧ ipath os = ipath fs ∧
        l' = if l.deps.any (g.Changed m ev os fs) then g.fresh (g.step m ev).snap fs k e l.runs
          else l) ∨
      (g.at m p = none ∧ l' = g.fresh (g.step m ev).snap fs k e 0) :=
  leafAt_update g _ _ g.c.tpl [0] [] [] m.dom p fs k e l' rfl rfl h

/-- The state in which an expression of the template was last evaluated: a state `m0` of the
    instance, with the iterations `fs0`, at the same place. -/
structure LastEval (g : Cfg) (p : List Dir) (fs : List RFrame) (k : Kind) (e : Expr) (l : Leaf)
    (m0 : MState) (fs0 : List RFrame) : Prop where
  reach : Reach g m0
  leaf : g.at m0 p = some (fs0, k, e, l)
  scope : scopeOf fs0 = scopeOf fs
  path : ipath fs0 = ipath fs
  eval : (l.v, l.deps) = g.evalT m0.snap fs0 k e

/-- Every expression shows the value and has the dependencies of its last evaluation. -/
theorem last_eval {m : MState} (h : Reach g m) : ∀ (p : List Dir) (fs : List RFrame) (k : Kind)
    (e : Expr) (l : Leaf), g.at m p = some (fs, k, e, l) → ∃ m0 fs0, LastEval g p fs k e l m0 fs0 := by
  induction h with
  | mount =>
    intro p fs k e l h
    refine ⟨g.mount, fs, .mount, h, rfl, rfl, ?_⟩
    have := leafAt_mount g g.mount.snap g.c.tpl [0] [] p fs k e l h
    rw [this]; rfl
  | @step m ev hm ih =>
    intro p fs k e l h
    rcases step_at m ev p fs k e l h with ⟨os, l0, h0, hs, hi, hl⟩ | ⟨_, hl⟩
    · split at hl
      · exact ⟨g.step m ev, fs, .step ev hm, h, rfl, rfl, by rw [hl]; rfl⟩
      · subst hl
        obtain ⟨m0, fs0, h1⟩ := ih p os k e l h0
        exact ⟨m0, fs0, h1.reach, h1.leaf, h1.scope.trans hs, h1.path.trans hi, h1.eval⟩
    · exact ⟨g.step m ev, fs, .step ev hm, h, rfl, rfl, by rw [hl]; rfl⟩

/-- Whether the source of `n` was invalidated by the event. -/
def Cfg.Invalidated (g : Cfg) (m : MState) (ev : Event) (n : String) : Prop :=
  (m.rs.env n).2 < ((g.step m ev).rs.env n).2

theorem invalidated_changed {m : MState} {ev : Event} {n : String} (h : g.Invalidated m ev n)
    (os fs : List RFrame) : g.Changed m ev os fs (.src n) = true := by
  have : (m.rs.env n).2 ≠ ((g.step m ev).rs.env n).2 := Nat.ne_of_lt h
  simp [Cfg.Changed, changedSig, veq, this]

/-- The names that every evaluation of the expression reads: those that are not in a branch of a
    conditional. -/
def Expr.always : Expr → List String
  | .lit _ => []
  | .path r _ => [r]
  | .call f a => f :: a.always
  | .add a b => a.always ++ b.always
  | .cond c _ _ => c.always

/-- Whether the expression reads the binding `n` of a script in the scope `sc`: a static dependency
    (sec-legacytemplatedependencies) references it, or, without static dependencies, every
    evaluation reads it. -/
def Comp.Reads (c : Comp) (sc : List SFrame) (e : Expr) (n : String) : Prop :=
  ∃ r ∈ if c.marked && e.coarse then e.refs else e.always, resolve sc r = .inst n

theorem rd_inst (s : Snap) {fs : List RFrame} {r n : String} (h : resolve (scopeOf fs) r = .inst n) :
    r = n ∧ g.rd s fs r = g.top s n := by
  induction fs with
  | nil => simp only [scopeOf, List.map_nil, resolve, Bind.inst.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    simp only [scopeOf, List.map_cons, resolve] at h
    split at h
    · cases h
    · rename_i hn
      have := ih h
      exact ⟨this.1, by simp [Cfg.rd, hn, this.2]⟩

theorem always_reads (pr : List Nat) (h : Heap) (callee : Nat → Val → Ev) (rd : Rd) (d : Dep) :
    ∀ (e : Expr) (r : String), r ∈ e.always → d ∈ (rd r).2 → d ∈ (evalE pr h callee rd e).2 := by
  intro e
  induction e with
  | lit v => intro r hr; simp [Expr.always] at hr
  | path r ks =>
    intro r' hr hd
    simp only [Expr.always, List.mem_singleton] at hr
    subst hr
    simp [evalE, hd]
  | call f a ih =>
    intro r hr hd
    have : d ∈ (rd f).2 ∨ d ∈ (evalE pr h callee rd a).2 := by
      simp only [Expr.always, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact Or.inl hd
      · exact Or.inr (ih r hr hd)
    simp only [evalE]
    split <;> simp only [List.mem_append]
    · exact Or.inl this
    · exact this
  | add a b iha ihb =>
    intro r hr hd
    simp only [Expr.always, List.mem_append] at hr
    simp only [evalE, List.mem_append]
    rcases hr with hr | hr
    · exact Or.inl (iha r hr hd)
    · exact Or.inr (ihb r hr hd)
  | cond c a b ihc _ _ =>
    intro r hr hd
    have := ihc r hr hd
    simp only [evalE]
    split
    · exact this
    · simp only [List.mem_append]; exact Or.inl this

/-- An expression that reads a reactive binding depends on it. -/
theorem reads_dep (s : Snap) (fs : List RFrame) (k : Kind) (e : Expr) (n : String)
    (hr : g.c.reactive n = true) (h : g.c.Reads (scopeOf fs) e n) :
    .src n ∈ (g.evalT s fs k e).2 := by
  obtain ⟨r, hmem, hres⟩ := h
  have htop : Dep.src n ∈ (g.top s n).2 := by simp [Cfg.top, hr]
  simp only [Cfg.evalT, Cfg.exprDeps, List.mem_append]
  left
  split at hmem
  · rename_i hc
    simp only [hc, ↓reduceIte, List.mem_append]
    left
    refine List.mem_flatMap.mpr ⟨.inst n, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hmem, hres⟩, reactive_isDependency hr⟩
    · simp only [Cfg.bindSignals, Cfg.readB, List.mem_append]
      exact Or.inl htop
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine always_reads _ _ _ _ _ e r hmem ?_
    rw [(rd_inst s hres).2]; exact htop

/-- The effect of an invalidation of `n` on the template: every expression that depended on `n` when
    it was last evaluated, and every expression that reads `n`, shows the current value and has
    the current dependencies. -/
structure Updated (g : Cfg) (m : MState) (ev : Event) (n : String) : Prop where
  invalidated : g.Invalidated m ev n
  template : ∀ p fs k e l, g.at (g.step m ev) p = some (fs, k, e, l) →
    (.src n ∈ l.deps ∨ g.c.Reads (scopeOf fs) e n) →
      (l.v, l.deps) = g.evalT (g.step m ev).snap fs k e

theorem updated_of_invalidated {m : MState} (hm : Reach g m) {ev : Event} {n : String}
    (hr : g.c.reactive n = true) (h : g.Invalidated m ev n) : Updated g m ev n := by
  refine ⟨h, fun p fs k e l hl hd => ?_⟩
  have hdep : .src n ∈ l.deps := by
    rcases hd with hd | hd
    · exact hd
    · obtain ⟨m0, fs0, h0⟩ := last_eval (.step ev hm) p fs k e l hl
      have : l.deps = (g.evalT m0.snap fs0 k e).2 := congrArg Prod.snd h0.eval
      rw [this]
      exact reads_dep _ _ _ _ _ hr (by rw [h0.scope]; exact hd)
  rcases step_at m ev p fs k e l hl with ⟨os, l0, _, _, _, he⟩ | ⟨_, he⟩
  · split at he
    · rw [he]; rfl
    · rename_i hn
      subst he
      refine absurd (List.any_eq_true.mpr ⟨_, hdep, invalidated_changed h os fs⟩) hn
  · rw [he]; rfl

/-- A mutation that an event performs invalidates every reactive binding that it affects and that
    holds an object. -/
theorem mutation_invalidates (m : MState) (ev : Event) (t : Target)
    (ht : t ∈ (g.fire m ev).targets) (hm : t.member = true) (n : String) (ha : t.Affects g.c n)
    (hr : g.c.reactive n = true) (ho : isObj (t.env n).1 = true) : g.Invalidated m ev n :=
  Nat.lt_of_lt_of_le ((steps_fire m ev).hit t ht hm n ha hr ho) (flush_later _ _ n).le

/-- A mutation rooted at a reactive binding updates every template expression that reads it. -/
theorem mutation_updates {m : MState} (hm : Reach g m) (ev : Event) (t : Target)
    (ht : t ∈ (g.fire m ev).targets) (hmem : t.member = true) (n : String) (hb : t.bind = .inst n)
    (hr : g.c.reactive n = true) : Updated g m ev n :=
  updated_of_invalidated hm hr (mutation_invalidates m ev t ht hmem n (Or.inl hb) hr
    ((good_fire m ev t ht hmem).2 n hb))

/-! ## legacy.state.classification, legacy.state.module-script -/

/-- The event `ev` in the state `m` updates nothing: the template is the same (no expression is
    evaluated, no node changes), no reactive statement runs, the `beforeUpdate` and `afterUpdate`
    callbacks do not run, and no reactive binding changes. -/
structure NoUpdate (g : Cfg) (m : MState) (ev : Event) : Prop where
  dom : (g.step m ev).dom = m.dom
  statements : (g.step m ev).rs.trace = m.rs.trace
  callbacks : (g.step m ev).cb = m.cb
  bindings : ∀ n, g.c.reactive n = true → (g.step m ev).rs.env n = m.rs.env n

/-- Whether no reactive statement is already waiting to run in the state `m`. -/
def MState.Settled (m : MState) : Prop := ∀ r, m.rs.dirty r = false

/-- Every state between events is settled, unless a binding that a reactive statement both reads and
    assigns is assigned by another reactive statement. -/
theorem reach_settled (hu : g.c.UniqueAssigns) {m : MState} (hm : Reach g m) : m.Settled :=
  fun r => (reach_clean hu hm r).2

/-- An event whose assignments and mutations affect no reactive binding, and that changes no deeply
    reactive object, updates nothing. `hc`: a statement that was already waiting to run is not run
    because of the event (`reach_settled`). -/
theorem no_update {m : MState} (hc : m.Settled) (ev : Event)
    (ht : ∀ t ∈ (g.fire m ev).targets, ∀ n, t.Affects g.c n → g.c.reactive n = false)
    (hl : (g.fire m ev).log = []) : NoUpdate g m ev := by
  have hs := steps_fire (g := g) m ev
  have hver : ∀ n, (m.rs.env n).2 = ((g.fire m ev).rs.env n).2 := by
    intro n
    cases hr : g.c.reactive n
    · exact (hs.core.fixed n hr).symm
    · refine Decidable.byContradiction fun hne => ?_
      obtain ⟨t, htm, ha⟩ := hs.core.only n hne
      rw [ht t htm n ha] at hr; cases hr
  have hdirty : ∀ r, (g.fire m ev).rs.dirty r = false := by
    intro r
    cases hd : (g.fire m ev).rs.dirty r
    · rfl
    · rcases hs.core.dirty r hd with h | ⟨_, n, _, h⟩
      · have h' := hc r; simp only [MState.start] at h; rw [h'] at h; cases h
      · have := hver n; simp only [MState.start] at h; omega
  obtain ⟨htr, henv⟩ := flush_idle veq g.c.order (g.body (g.fire m ev).heap) (g.fire m ev).rs hdirty
  have henv' : (g.step m ev).rs.env = (g.fire m ev).rs.env := henv
  have hchg : ∀ d, changedSig m.rs.env (g.step m ev).rs.env (g.fire m ev).log d = false := by
    intro d
    rw [henv', hl]
    cases d <;> simp [changedSig, veq, hver]
  refine ⟨updateT_idle g _ _ hchg _ _ _ _, htr.trans hs.core.trace, ?_, ?_⟩
  · have : m.cb.deps.any (changedSig m.rs.env (g.step m ev).rs.env (g.fire m ev).log) = false := by
      simp [hchg]
    show (if m.cb.deps.any (changedSig m.rs.env (g.step m ev).rs.env (g.fire m ev).log) then _ else _) = _
    rw [this]; rfl
  · intro n hr
    rw [henv']
    exact ((hs.core.later n hr).eq_of_version (hver n)).symm

/-- A component without deeply reactive objects, in an event that does not assign the context of an
    each block, changes no signal other than sources. -/
theorem log_nil (m : MState) (ev : Event) (hp : g.c.proxies = [])
    (hc : ∀ t ∈ (g.fire m ev).targets, ∃ n, t.bind = .inst n) : (g.fire m ev).log = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun d hd => ?_
  rcases (steps_fire (g := g) m ev).core.logOnly d hd with h | ⟨r, h, _⟩ | ⟨t, ht, p, x, h⟩
  · simp [MState.start] at h
  · simp [hp] at h
  · obtain ⟨n, hn⟩ := hc t ht; rw [hn] at h; cases h

/-- **Bindings that are not legacy state are not reactive** (legacy.state.classification). An event
    whose assignments, made in the handler or in the functions that it calls, are all assignments to
    bindings for which IsLegacyState is false (and that are not reactive as a prop or an implicitly
    declared binding, step 2 of sec-islegacystate, or a store subscription, which is not a binding of
    the component; an import cannot be assigned) updates nothing:
    no template expression is evaluated, no `beforeUpdate` or `afterUpdate` callback and no reactive
    statement runs. `hl`: the event does not write a deeply reactive object of a module, which is
    not one of the bindings (`log_nil`). IsLegacyState is computed from the source
    (`isLegacyState_iff`). -/
theorem classification {m : MState} (hc : m.Settled) (ev : Event)
    (ht : ∀ t ∈ (g.fire m ev).targets, t.member = false ∧ ∃ n, t.bind = .inst n ∧
      isLegacyState g.c n = false ∧ g.c.isProp n = false ∧ g.c.implicit n = false ∧
      g.c.isStore n = false ∧ g.c.isImport n = false)
    (hl : (g.fire m ev).log = []) : NoUpdate g m ev := by
  refine no_update hc ev (fun t htm x ha => ?_) hl
  obtain ⟨hmem, n, hb, h1, h2, h3, h4, h5⟩ := ht t htm
  rcases ha with ha | ⟨ha, _⟩ | ⟨p, y, ha, _⟩
  · rw [hb] at ha; cases ha; exact not_reactive_of h1 h2 h3 h4 h5
  · rw [hmem] at ha; cases ha
  · rw [hb] at ha; cases ha

/-- `classification` in a component without deeply reactive objects. -/
theorem classification_plain {m : MState} (hc : m.Settled) (ev : Event)
    (hp : g.c.proxies = [])
    (ht : ∀ t ∈ (g.fire m ev).targets, t.member = false ∧ ∃ n, t.bind = .inst n ∧
      isLegacyState g.c n = false ∧ g.c.isProp n = false ∧ g.c.implicit n = false ∧
      g.c.isStore n = false ∧ g.c.isImport n = false) : NoUpdate g m ev :=
  classification hc ev ht (log_nil m ev hp fun t h => (ht t h).2.imp fun _ h => h.1)

/-- **Bindings of the module script** (legacy.state.module-script): an event whose assignments are
    all rooted at bindings of the module script updates nothing, also when the handler is in the
    template. (A mutation rooted at a module binding that is the value of a `select` is covered by
    legacy.state.select-indirect.) -/
theorem module_script {m : MState} (hc : m.Settled) (ev : Event)
    (ht : ∀ t ∈ (g.fire m ev).targets, ∃ n d, t.bind = .inst n ∧ g.c.decl? n = some d ∧
      d.modScript = true ∧ (t.member = true → g.c.indirect t.bind = []))
    (hl : (g.fire m ev).log = []) : NoUpdate g m ev := by
  refine no_update hc ev (fun t htm x ha => ?_) hl
  obtain ⟨n, d, hb, hd, hmod, hi⟩ := ht t htm
  rcases ha with ha | ⟨ha, hx⟩ | ⟨p, y, ha, _⟩
  · rw [hb] at ha; cases ha; exact (module_not_reactive _ _ d hd hmod).2
  · rw [hi ha] at hx; simp at hx
  · rw [hb] at ha; cases ha

/-! ## legacy.state.const-mutation, legacy.state.import-mutation -/

/-- **Mutations of constants** (legacy.state.const-mutation). Let `n` be a `const` binding of the
    instance script that is referenced in the template. When an event mutates it, in the template or
    in a function of the script, then the binding is legacy state (it is mutated in the source), it
    is invalidated, and every template expression that reads it shows the current value. -/
theorem const_mutation {m : MState} (hm : Reach g m) (ev : Event) (n : String) (d : Decl)
    (hd : g.c.decl? n = some d) (hk : d.kind = .const_) (hi : d.modScript = false)
    (hp : d.prop = false) (href : g.c.inTemplate n = true) (t : Target)
    (ht : t ∈ (g.fire m ev).targets) (hmem : t.member = true) (hb : t.bind = .inst n) :
    isLegacyState g.c n = true ∧ Updated g m ev n := by
  have h := const_isLegacyState g.c n d hd hk hi hp (fired_mutated ht hmem hb) href
  exact ⟨h, mutation_updates hm ev t ht hmem n hb (by simp [Comp.reactive, h])⟩

/-- **Mutations of imports** (legacy.state.import-mutation). When an event mutates an import of the
    instance script, in the template or in a function of the script, the import is invalidated and
    every template expression that reads it shows the current value. -/
theorem import_mutation {m : MState} (hm : Reach g m) (ev : Event) (n : String) (d : Decl)
    (hd : g.c.decl? n = some d) (hk : d.kind = .import_) (hi : d.modScript = false) (t : Target)
    (ht : t ∈ (g.fire m ev).targets) (hmem : t.member = true) (hb : t.bind = .inst n) :
    Updated g m ev n := by
  refine mutation_updates hm ev t ht hmem n hb ?_
  have : g.c.mutatedImport n = true := by
    simp only [Comp.mutatedImport, Bool.and_eq_true, inst_iff]
    exact ⟨⟨d, hd, hi, by simp [hk]⟩, fired_mutated ht hmem hb⟩
  simp [Comp.reactive, this]

/-! ## legacy.state.method-call -/

/-- **A call of a method is not an assignment** (legacy.state.method-call). A statement
    `root.k1....m(e)` changes no source, marks no reactive statement and performs no assignment,
    whatever the binding is and whatever the method does to the array: only the array in the heap
    changes, with the signals of a deeply reactive array. -/
theorem method_call (callee : Nat → Val → HState → HState) (fs : List RFrame) (st : HState)
    (r : String) (ks : List String) (mt : Method) :
    let st' := g.execOp callee fs st (.method r ks mt)
    st'.rs = st.rs ∧ st'.targets = st.targets ∧
      (st'.ok = true → ∃ q v, (walk g.c.proxies st.heap (g.hrd fs st r).1 ks).1 = some (.ref q) ∧
        st'.heap = st.heap.modify q fun _ => mt.apply ((st.heap[q]?).getD []) v) := by
  dsimp only
  unfold Cfg.execOp
  split
  · rename_i h; exact ⟨rfl, rfl, fun h' => by simp [h'] at h⟩
  · dsimp only
    split
    · rename_i q v hq _
      split
      · exact ⟨rfl, rfl, fun _ => ⟨q, v, hq, rfl⟩⟩
      · exact ⟨rfl, rfl, fun h => by cases h⟩
    · exact ⟨rfl, rfl, fun h => by cases h⟩

/-- **Only assignments invalidate** (legacy.state.method-call): when an event changes the source of
    a binding before the flush, it performed an assignment or a mutation that affects the binding.
    Together with `method_call`: calls of methods, next to any other statements, invalidate
    nothing. -/
theorem invalidated_by_assignment (m : MState) (ev : Event) (n : String)
    (h : ((g.fire m ev).rs.env n).2 ≠ (m.rs.env n).2) :
    ∃ t ∈ (g.fire m ev).targets, t.Affects g.c n :=
  (steps_fire (g := g) m ev).core.only n (Ne.symm h)

/-- **An event that performs no assignment updates nothing** (legacy.state.method-call), when it
    changes no deeply reactive object (`hl`, `log_nil`), whatever methods it calls, in the handler or
    in the functions that it runs: by `method_call` a call of a method is not among `targets`. The
    template keeps showing the old elements. -/
theorem no_assignment_event {m : MState} (hc : m.Settled) (ev : Event)
    (ht : (g.fire m ev).targets = []) (hl : (g.fire m ev).log = []) : NoUpdate g m ev :=
  no_update hc ev (fun t h => by rw [ht] at h; simp at h) hl

/-- `no_assignment_event` for a handler whose statements are all calls of methods, on arrays that are
    not deeply reactive. -/
theorem method_event {m : MState} (hset : m.Settled) (k : Nat)
    (fs : List RFrame) (ops : List Op) (hc : (controls g.c.tpl [0] [] m.dom)[k]? = some (fs, ops))
    (hops : ∀ o ∈ ops, ∃ r ks mt, o = .method r ks mt) (hp : g.c.proxies = []) :
    NoUpdate g m (.click k) := by
  have key : ∀ (L : List Op) (st : HState), (∀ o ∈ L, ∃ r ks mt, o = .method r ks mt) →
      (L.foldl (g.execOp (g.callProc depth) fs) st).targets = st.targets := by
    intro L
    induction L with
    | nil => intro st _; rfl
    | cons o L ih =>
      intro st h
      obtain ⟨r, ks, mt, rfl⟩ := h o (List.mem_cons_self ..)
      rw [List.foldl_cons, ih _ fun o ho => h o (List.mem_cons_of_mem _ ho)]
      exact (method_call _ _ _ _ _ _).2.1
  have ht : (g.fire m (.click k)).targets = [] := by
    simp only [Cfg.fire, hc, Cfg.handler]
    exact key ops m.start hops
  exact no_assignment_event hset _ ht (log_nil m _ hp fun t h => by rw [ht] at h; simp at h)

/-! ## legacy.state.select-indirect -/

/-- **Mutations of the binding of a select** (legacy.state.select-indirect). When an event performs a
    mutation rooted at the binding `s` of a `select` with `bind:value` (`s`, or `s.k`), every
    legacy state binding other than `s` that is referenced in the `select`, nested scopes included,
    and that holds an object is invalidated, and every template expression that reads it shows the
    current value. A binding that holds a primitive value is not invalidated by a write of the same
    value (legacy.state.equality). -/
theorem select_indirect {m : MState} (hm : Reach g m) (ev : Event) (t : Target)
    (ht : t ∈ (g.fire m ev).targets) (hmem : t.member = true)
    (sc : List SFrame) (root : String) (content : List Site)
    (hs : (sc, root, content) ∈ selects g.c.tpl [0] []) (hroot : resolve sc root = t.bind)
    (n : String) (hne : Bind.inst n ≠ t.bind) (hl : isLegacyState g.c n = true)
    (s : Site) (hsc : s ∈ content) (r : String) (hr : r ∈ s.refs)
    (hres : resolve s.scope r = .inst n) (ho : isObj (t.env n).1 = true) : Updated g m ev n := by
  have hreact : g.c.reactive n = true := by simp [Comp.reactive, hl]
  refine updated_of_invalidated hm hreact (mutation_invalidates m ev t ht hmem n ?_ hreact ho)
  exact Or.inr (Or.inl ⟨hmem, (mem_indirect_iff _ _ _).mpr
    ⟨hl, hne, sc, root, content, hs, hroot, s, hsc, r, hr, hres⟩⟩)

/-- **Assigning the binding itself does not** (legacy.state.select-indirect), **nor does a mutation
    without `bind:value`**: when every assignment of an event is rooted at a binding of a script and
    is either an assignment of the binding itself or a mutation of one that is not the value of a
    `select`, a binding whose source changes before the flush is one of those that were assigned. -/
theorem select_only (m : MState) (ev : Event)
    (h : ∀ t ∈ (g.fire m ev).targets, (∃ s, t.bind = .inst s) ∧ (t.member = true →
      ∀ x ∈ selects g.c.tpl [0] [], resolve x.1 x.2.1 ≠ t.bind))
    (n : String) (hn : ((g.fire m ev).rs.env n).2 ≠ (m.rs.env n).2) :
    ∃ t ∈ (g.fire m ev).targets, t.bind = .inst n := by
  obtain ⟨t, ht, ha⟩ := invalidated_by_assignment m ev n hn
  refine ⟨t, ht, ?_⟩
  obtain ⟨⟨s, hs⟩, hm⟩ := h t ht
  rcases ha with ha | ⟨hmem, ha⟩ | ⟨p, x, ha, _⟩
  · exact ha
  · rw [indirect_none _ _ (hm hmem)] at ha; simp at ha
  · rw [hs] at ha; cases ha

/-! ## legacy.template.coarse, legacy.template.unmarked -/

theorem hasCall_coarse : ∀ {e : Expr}, e.hasCall = true → e.coarse = true := by
  intro e
  induction e with
  | lit v => intro h; cases h
  | path r ks => intro h; cases h
  | call f a _ => intro _; rfl
  | add a b iha ihb =>
    intro h
    simp only [Expr.hasCall, Expr.coarse, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb
  | cond c a b ihc iha ihb =>
    intro h
    simp only [Expr.hasCall, Expr.coarse, Bool.or_eq_true] at h ⊢
    exact h.imp (Or.imp ihc iha) ihb

/-- **When an expression is evaluated again**: an expression at a place that exists before and after
    an event is evaluated once more, in the new state, when a signal recorded by its last evaluation
    changed, and is left as it is otherwise. The recorded signals are those that `evalT` gives in
    the state `m0` of the last evaluation. -/
theorem expression_update {m : MState} (hm : Reach g m) (ev : Event) (p : List Dir)
    (os fs : List RFrame) (k k' : Kind) (e e' : Expr) (l l' : Leaf)
    (h : g.at m p = some (os, k, e, l)) (h' : g.at (g.step m ev) p = some (fs, k', e', l')) :
    k' = k ∧ e' = e ∧ ∃ m0 fs0, LastEval g p fs k e l m0 fs0 ∧
      ((∃ d ∈ (g.evalT m0.snap fs0 k e).2, g.Changed m ev os fs d = true) →
        l' = g.fresh (g.step m ev).snap fs k e l.runs) ∧
      ((¬ ∃ d ∈ (g.evalT m0.snap fs0 k e).2, g.Changed m ev os fs d = true) → l' = l) := by
  rcases step_at m ev p fs k' e' l' h' with ⟨os', l0, h0, hs, hi, he⟩ | ⟨h0, _⟩
  · rw [h] at h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    obtain ⟨m0, fs0, h1⟩ := last_eval hm p os k e l h
    refine ⟨rfl, rfl, m0, fs0, ⟨h1.reach, h1.leaf, h1.scope.trans hs, h1.path.trans hi, h1.eval⟩,
      ?_, ?_⟩
    all_goals
      have hd : l.deps = (g.evalT m0.snap fs0 k e).2 := congrArg Prod.snd h1.eval
      rw [← hd, he]
      intro hx
    · rw [ite_eq_left (List.any_eq_true.mpr hx)]
    · rw [ite_eq_right fun hy => hx (List.any_eq_true.mp hy)]
  · rw [h] at h0; cases h0

/-- Whether a static dependency of the expression `e` changed (sec-legacytemplatedependencies):
    a signal of one of the bindings of LegacyTemplateDependencies, that is its source and, for
    props, bindings of the template and imports, the signals of every property read recursively,
    as they were in the state `s0` of the last evaluation. -/
def Cfg.StaticChange (g : Cfg) (m : MState) (ev : Event) (os fs : List RFrame) (s0 : Snap)
    (fs0 : List RFrame) (e : Expr) : Prop :=
  ∃ b ∈ g.c.legacyTemplateDeps (scopeOf fs) e, ∃ d ∈ g.bindSignals s0 fs0 b,
    g.Changed m ev os fs d = true

/-- **Static dependencies** (legacy.template.coarse). In a marked component, a text that contains a
    call is evaluated again in the flush of an event when one of its static dependencies changed,
    and then shows the current value; and only then: otherwise it is left as it is, whatever else
    changed. -/
theorem coarse_update {m : MState} (hm : Reach g m) (ev : Event) (hmark : g.c.marked = true)
    (p : List Dir) (os fs : List RFrame) (k : Kind) (e e' : Expr) (l l' : Leaf)
    (hcall : e.hasCall = true) (h : g.at m p = some (os, .text, e, l))
    (h' : g.at (g.step m ev) p = some (fs, k, e', l')) :
    ∃ m0 fs0, LastEval g p fs .text e l m0 fs0 ∧
      (g.StaticChange m ev os fs m0.snap fs0 e →
        l'.runs = l.runs + 1 ∧ l'.v = (g.eval (g.step m ev).snap fs e).1) ∧
      (¬ g.StaticChange m ev os fs m0.snap fs0 e → l' = l) := by
  obtain ⟨_, _, m0, fs0, hl, h1, h2⟩ := expression_update hm ev p os fs .text k e e' l l' h h'
  have hiff : (∃ d ∈ (g.evalT m0.snap fs0 .text e).2, g.Changed m ev os fs d = true) ↔
      g.StaticChange m ev os fs m0.snap fs0 e := by
    simp only [Cfg.evalT, Cfg.exprDeps, hmark, hasCall_coarse hcall, collReads, Cfg.staticSignals,
      Cfg.StaticChange, hl.scope, Bool.and_self, ↓reduceIte, List.append_nil, List.mem_flatMap,
      reduceCtorEq, Bool.false_and, decide_false, Bool.false_eq_true]
    constructor
    · rintro ⟨d, ⟨b, hb, hd⟩, hc⟩; exact ⟨b, hb, d, hd, hc⟩
    · rintro ⟨b, hb, d, hd, hc⟩; exact ⟨d, ⟨b, hb, hd⟩, hc⟩
  refine ⟨m0, fs0, hl, fun hs => ?_, fun hs => h2 fun hx => hs (hiff.mp hx)⟩
  rw [h1 (hiff.mpr hs)]; exact ⟨rfl, rfl⟩

theorem deepReads_not_src (pr : List Nat) (h : Heap) (v : Val) (n : String) :
    .src n ∉ deepReads pr h v := by
  intro hd
  simp only [deepReads, List.mem_flatMap, objSignals] at hd
  obtain ⟨r, _, hd⟩ := hd
  split at hd
  · simp at hd
  · simp at hd

theorem bindSignals_src {s : Snap} {fs : List RFrame} {b : Bind} {n : String}
    (h : .src n ∈ g.bindSignals s fs b) : b = .inst n := by
  have h1 : .src n ∈ (g.readB s fs b).2 := by
    simp only [Cfg.bindSignals, List.mem_append] at h
    rcases h with h | h
    · exact h
    · split at h
      · exact absurd h (deepReads_not_src _ _ _ _)
      · simp at h
  cases b with
  | inst x =>
    have : .src n ∈ (g.top s x).2 := by cases fs <;> simpa [Cfg.readB] using h1
    simp only [Cfg.top] at this
    split at this <;> simp at this
    rw [this]
  | ctx q x =>
    induction fs with
    | nil => simp [Cfg.readB] at h1
    | cons f fs ih =>
      simp only [Cfg.readB] at h1
      split at h1
      · simp at h1
      · refine ih ?_ h1
        simp only [Cfg.bindSignals, List.mem_append]
        exact Or.inl h1

/-- **State read only inside a called function** (legacy.template.coarse). In a marked component,
    when the only signals that an event changes are sources of bindings that the text does not
    reference by an identifier, the text is not evaluated, also when a function that it calls reads
    those bindings. -/
theorem coarse_inner_state {m : MState} (hm : Reach g m) (ev : Event) (hmark : g.c.marked = true)
    (p : List Dir) (os fs : List RFrame) (k : Kind) (e e' : Expr) (l l' : Leaf)
    (hcall : e.hasCall = true) (h : g.at m p = some (os, .text, e, l))
    (h' : g.at (g.step m ev) p = some (fs, k, e', l'))
    (hc : ∀ d, g.Changed m ev os fs d = true →
      ∃ n, d = .src n ∧ ∀ r ∈ e.refs, resolve (scopeOf fs) r ≠ .inst n) : l' = l := by
  obtain ⟨m0, fs0, _, _, h2⟩ := coarse_update hm ev hmark p os fs k e e' l l' hcall h h'
  refine h2 ?_
  rintro ⟨b, hb, d, hd, hx⟩
  obtain ⟨n, rfl, hn⟩ := hc d hx
  obtain ⟨⟨r, hr, hres⟩, _⟩ := (mem_legacyTemplateDeps_iff _ _ _ _).mp hb
  exact hn r hr (hres.trans (bindSignals_src hd))

/-- **The `this` expression of `svelte:element` and `svelte:component`** (legacy.template.coarse): in
    a marked component,
    one that contains a call is evaluated again when one of its static dependencies changed, for
    both choices of the implementation-defined part (`Cfg.thisFine`: whether the signals read inside
    called functions are dependencies too, sec-annex-e-legacy); and when they are not, only then. -/
theorem this_update {m : MState} (hm : Reach g m) (ev : Event) (hmark : g.c.marked = true)
    (p : List Dir) (os fs : List RFrame) (k : Kind) (e e' : Expr) (l l' : Leaf)
    (hcall : e.hasCall = true) (h : g.at m p = some (os, .this, e, l))
    (h' : g.at (g.step m ev) p = some (fs, k, e', l')) :
    ∃ m0 fs0, LastEval g p fs .this e l m0 fs0 ∧
      (g.StaticChange m ev os fs m0.snap fs0 e →
        l'.runs = l.runs + 1 ∧ l'.v = (g.eval (g.step m ev).snap fs e).1) ∧
      (g.thisFine = false → ¬ g.StaticChange m ev os fs m0.snap fs0 e → l' = l) := by
  obtain ⟨_, _, m0, fs0, hl, h1, h2⟩ := expression_update hm ev p os fs .this k e e' l l' h h'
  refine ⟨m0, fs0, hl, ?_, fun hf hs => h2 ?_⟩
  · rintro ⟨b, hb, d, hd, hc⟩
    rw [h1 ⟨d, ?_, hc⟩]
    · exact ⟨rfl, rfl⟩
    · simp only [Cfg.evalT, Cfg.exprDeps, hmark, hasCall_coarse hcall, Cfg.staticSignals, hl.scope,
        Bool.and_self, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨b, hb, hd⟩))
  · rintro ⟨d, hd, hc⟩
    simp only [Cfg.evalT, Cfg.exprDeps, hmark, hasCall_coarse hcall, collReads, Cfg.staticSignals,
      hl.scope, hf, Bool.and_self, ↓reduceIte, List.append_nil, List.mem_flatMap, reduceCtorEq,
      Bool.and_false, Bool.false_eq_true] at hd
    obtain ⟨b, hb, hd⟩ := hd
    exact hs ⟨b, hb, d, hd, hc⟩

/-- **Dynamic dependencies** (legacy.template.unmarked). In an unmarked component, a text is
    evaluated again in the flush of an event when, and only when, one of the signals that its last
    evaluation read changed, and then shows the current value. The reads of an evaluation include
    those of the functions that it calls (`eval_call_reads`), and they determine its value
    (`eval_congr`). -/
theorem unmarked_update {m : MState} (hm : Reach g m) (ev : Event) (hmark : g.c.marked = false)
    (p : List Dir) (os fs : List RFrame) (k : Kind) (e e' : Expr) (l l' : Leaf)
    (h : g.at m p = some (os, .text, e, l)) (h' : g.at (g.step m ev) p = some (fs, k, e', l')) :
    ∃ m0 fs0, LastEval g p fs .text e l m0 fs0 ∧
      ((∃ d ∈ (g.eval m0.snap fs0 e).2, g.Changed m ev os fs d = true) →
        l'.runs = l.runs + 1 ∧ l'.v = (g.eval (g.step m ev).snap fs e).1) ∧
      ((¬ ∃ d ∈ (g.eval m0.snap fs0 e).2, g.Changed m ev os fs d = true) → l' = l) := by
  obtain ⟨_, _, m0, fs0, hl, h1, h2⟩ := expression_update hm ev p os fs .text k e e' l l' h h'
  have hd : (g.evalT m0.snap fs0 .text e).2 = (g.eval m0.snap fs0 e).2 := by
    simp [Cfg.evalT, Cfg.exprDeps, hmark, collReads]
  rw [hd] at h1 h2
  refine ⟨m0, fs0, hl, fun hs => ?_, h2⟩
  rw [h1 hs]; exact ⟨rfl, rfl⟩

/-- **Collection expressions** (legacy.template.coarse): in a marked component, the collection
    expression of an each block that contains a call is evaluated again when one of its static
    dependencies changed. Only then, unless the collection is a deeply reactive array whose keys or
    elements changed: the each block lists the elements and depends on them itself
    (sec-each-block-runtime). -/
theorem coarse_collection {m : MState} (hm : Reach g m) (ev : Event) (hmark : g.c.marked = true)
    (p : List Dir) (os fs : List RFrame) (k : Kind) (e e' : Expr) (l l' : Leaf)
    (hcall : e.hasCall = true) (h : g.at m p = some (os, .coll, e, l))
    (h' : g.at (g.step m ev) p = some (fs, k, e', l')) :
    ∃ m0 fs0, LastEval g p fs .coll e l m0 fs0 ∧
      (g.StaticChange m ev os fs m0.snap fs0 e →
        l'.runs = l.runs + 1 ∧ l'.v = (g.eval (g.step m ev).snap fs e).1) ∧
      ((∀ d ∈ (refsOf (l.v.getD .undef)).flatMap (objSignals g.c.proxies m0.heap),
          g.Changed m ev os fs d = false) →
        ¬ g.StaticChange m ev os fs m0.snap fs0 e → l' = l) := by
  obtain ⟨_, _, m0, fs0, hl, h1, h2⟩ := expression_update hm ev p os fs .coll k e e' l l' h h'
  have hdeps : (g.evalT m0.snap fs0 .coll e).2 =
      (g.c.legacyTemplateDeps (scopeOf fs) e).flatMap (g.bindSignals m0.snap fs0) ++
        (refsOf (l.v.getD .undef)).flatMap (objSignals g.c.proxies m0.heap) := by
    have hv : l.v = (g.eval m0.snap fs0 e).1 := congrArg Prod.fst hl.eval
    simp [Cfg.evalT, Cfg.exprDeps, hmark, hasCall_coarse hcall, collReads, Cfg.staticSignals,
      hl.scope, hv, MState.snap]
  rw [hdeps] at h1 h2
  refine ⟨m0, fs0, hl, ?_, fun hel hs => h2 ?_⟩
  · rintro ⟨b, hb, d, hd, hc⟩
    rw [h1 ⟨d, List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, hb, hd⟩), hc⟩]
    exact ⟨rfl, rfl⟩
  · rintro ⟨d, hd, hc⟩
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨b, hb, hd⟩ := List.mem_flatMap.mp hd
      exact hs ⟨b, hb, d, hd, hc⟩
    · rw [hel d hd] at hc; cases hc

/-- **Dynamic dependencies of the other expressions** (legacy.template.unmarked): the same for
    the `this` expression of `svelte:element`, and for the collection expression of an each block,
    which also depends on the elements of a deeply reactive array that it lists. -/
theorem unmarked_update_any {m : MState} (hm : Reach g m) (ev : Event)
    (hmark : g.c.marked = false) (p : List Dir) (os fs : List RFrame) (k k' : Kind) (e e' : Expr)
    (l l' : Leaf) (h : g.at m p = some (os, k, e, l))
    (h' : g.at (g.step m ev) p = some (fs, k', e', l')) :
    ∃ m0 fs0, LastEval g p fs k e l m0 fs0 ∧
      ((∃ d ∈ (g.eval m0.snap fs0 e).2, g.Changed m ev os fs d = true) →
        l'.runs = l.runs + 1 ∧ l'.v = (g.eval (g.step m ev).snap fs e).1) ∧
      ((k = .coll → ∀ d ∈ (refsOf (l.v.getD .undef)).flatMap (objSignals g.c.proxies m0.heap),
          g.Changed m ev os fs d = false) →
        (¬ ∃ d ∈ (g.eval m0.snap fs0 e).2, g.Changed m ev os fs d = true) → l' = l) := by
  obtain ⟨_, _, m0, fs0, hl, h1, h2⟩ := expression_update hm ev p os fs k k' e e' l l' h h'
  have hdeps : (g.evalT m0.snap fs0 k e).2 = (g.eval m0.snap fs0 e).2 ++
      if k = .coll then (refsOf (l.v.getD .undef)).flatMap (objSignals g.c.proxies m0.heap)
      else [] := by
    have hv : l.v = (g.eval m0.snap fs0 e).1 := congrArg Prod.fst hl.eval
    simp [Cfg.evalT, Cfg.exprDeps, hmark, collReads, hv, MState.snap]
  rw [hdeps] at h1 h2
  refine ⟨m0, fs0, hl, ?_, fun hel hs => h2 ?_⟩
  · rintro ⟨d, hd, hc⟩
    rw [h1 ⟨d, List.mem_append_left _ hd, hc⟩]; exact ⟨rfl, rfl⟩
  · rintro ⟨d, hd, hc⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact hs ⟨d, hd, hc⟩
    · split at hd
      · rename_i hk; rw [hel hk d hd] at hc; cases hc
      · simp at hd

/-- **Reads inside called functions** (legacy.template.unmarked): the evaluation of a call `f(a)` of
    a function with the parameter `q` and the body `return b` reads the signals of `f`, those of the
    argument and those that the evaluation of the body reads. -/
theorem eval_call_reads (s : Snap) (fs : List RFrame) (f : String) (a : Expr) (i : Nat) (v : Val)
    (q : String) (b : Expr) (hf : (g.rd s fs f).1 = .fn i) (ha : (g.eval s fs a).1 = some v)
    (hi : g.c.fns[i]? = some ⟨q, .ret b⟩) :
    (g.eval s fs (.call f a)).2 = (g.rd s fs f).2 ++ (g.eval s fs a).2 ++
      (evalE g.c.proxies s.heap (callFn g.c s.heap (g.top s) (depth - 1))
        (withParam (g.top s) q v) b).2 := by
  unfold Cfg.eval at ha ⊢
  simp only [evalE, hf, ha]
  simp [depth, callFn, hi]

/-! ### The reads determine the value -/

/-- The states `(rd, h)` and `(rd', h')` agree on the signals `D`: a name whose read reads only
    signals of `D` has the same value and the same signal, a property of a deeply reactive object
    that is in `D` has the same value, and so has every property of the other objects. -/
structure Agree (pr : List Nat) (D : Dep → Prop) (rd rd' : Rd) (h h' : Heap) : Prop where
  names : ∀ n, (∀ d ∈ (rd n).2, D d) → rd' n = rd n
  props : ∀ r k, (r ∈ pr → D (.prop r k)) → h'.get r k = h.get r k

theorem walk_congr {pr : List Nat} {D : Dep → Prop} {h h' : Heap}
    (hp : ∀ r k, (r ∈ pr → D (.prop r k)) → h'.get r k = h.get r k) : ∀ (ks : List String) (v : Val),
    (∀ d ∈ (walk pr h v ks).2, D d) → walk pr h' v ks = walk pr h v ks := by
  intro ks
  induction ks with
  | nil => intro v _; cases v <;> rfl
  | cons k ks ih =>
    intro v hd
    cases v with
    | undef => rfl
    | ref r =>
      simp only [walk, List.mem_append] at hd ⊢
      have : h'.get r k = h.get r k := hp r k fun hr => hd _ (Or.inl (by simp [hr]))
      rw [this, ih _ fun d h => hd d (Or.inr h)]
    | num n => exact ih .undef (by simpa [walk] using hd)
    | str n => exact ih .undef (by simpa [walk] using hd)
    | fn n => exact ih .undef (by simpa [walk] using hd)

theorem evalE_congr {pr : List Nat} {D : Dep → Prop} {rd rd' : Rd} {h h' : Heap}
    {callee callee' : Nat → Val → Ev} (ha : Agree pr D rd rd' h h')
    (hc : ∀ i v, (∀ d ∈ (callee i v).2, D d) → callee' i v = callee i v) : ∀ (e : Expr),
    (∀ d ∈ (evalE pr h callee rd e).2, D d) →
      evalE pr h' callee' rd' e = evalE pr h callee rd e := by
  intro e
  induction e with
  | lit v => intro _; rfl
  | path r ks =>
    intro hd
    simp only [evalE, List.mem_append] at hd ⊢
    rw [ha.names r fun d h => hd d (Or.inl h), walk_congr ha.props ks _ fun d h => hd d (Or.inr h)]
  | call f a ih =>
    intro hd
    simp only [evalE] at hd ⊢
    have h1 : ∀ d ∈ (rd f).2 ++ (evalE pr h callee rd a).2, D d := by
      intro d h; refine hd d ?_
      split
      · exact List.mem_append_left _ h
      · exact h
    rw [ha.names f fun d h => h1 d (List.mem_append_left _ h),
      ih fun d h => h1 d (List.mem_append_right _ h)]
    split
    · rename_i i v hf hv
      simp only [hf, hv, List.mem_append] at hd
      rw [hc i v fun d h => hd d (Or.inr h)]
    · rfl
  | add a b iha ihb =>
    intro hd
    simp only [evalE, List.mem_append] at hd ⊢
    rw [iha fun d h => hd d (Or.inl h), ihb fun d h => hd d (Or.inr h)]
  | cond c a b ihc iha ihb =>
    intro hd
    simp only [evalE] at hd ⊢
    have h1 : ∀ d ∈ (evalE pr h callee rd c).2, D d := by
      intro d h; refine hd d ?_
      split
      · exact h
      · exact List.mem_append_left _ h
    rw [ihc h1]
    split
    · rfl
    · rename_i v hv
      simp only [hv, List.mem_append] at hd
      cases ht : truthy v
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        rw [ihb fun d h => hd d (Or.inr h)]
      · simp only [ht, ↓reduceIte] at hd ⊢
        rw [iha fun d h => hd d (Or.inr h)]

theorem callFn_congr {c : Comp} {D : Dep → Prop} {top top' : Rd} {h h' : Heap}
    (ha : Agree c.proxies D top top' h h') : ∀ (k i : Nat) (v : Val),
    (∀ d ∈ (callFn c h top k i v).2, D d) → callFn c h' top' k i v = callFn c h top k i v := by
  intro k
  induction k with
  | zero => intro i v _; rfl
  | succ k ih =>
    intro i v hd
    simp only [callFn] at hd ⊢
    split
    · rename_i q b hi
      simp only [hi] at hd
      refine evalE_congr ⟨?_, ha.props⟩ ih b hd
      intro n hn
      unfold withParam at hn ⊢
      split
      · rfl
      · rename_i hq; simp only [hq, ↓reduceIte] at hn; exact ha.names n hn
    · rfl

/-- **The signals read determine the value** (legacy.template.unmarked). Let `s'` be a state in
    which every signal that the evaluation of `e` in `s` read has the value that it had, as have
    the bindings and objects that are not signals. Then `e` has the same value and the same
    dependencies in `s'`: an expression that `unmarked_update` does not evaluate again shows the
    current value, unless a variable or an object that is not reactive changed. -/
theorem eval_congr (s s' : Snap) (fs fs' : List RFrame) (e : Expr) (D : Dep → Prop)
    (ht : Agree g.c.proxies D (g.top s) (g.top s') s.heap s'.heap)
    (hr : ∀ n, (∀ d ∈ (g.rd s fs n).2, D d) → g.rd s' fs' n = g.rd s fs n)
    (hd : ∀ d ∈ (g.eval s fs e).2, D d) : g.eval s' fs' e = g.eval s fs e :=
  evalE_congr ⟨hr, ht.props⟩ (callFn_congr ht depth) e hd

/-! ## legacy.state.mutated-class -/

/-- The value of an expression as JavaScript evaluates it when every name is a plain variable. -/
def plainEval (c : Comp) (s : Snap) (fs : List RFrame) (e : Expr) : Option Val :=
  let top : Rd := fun n => ((s.env n).1, [])
  let rec rd : List RFrame → Rd
    | [], n => top n
    | f :: fs, n => if f.sf.ctx = n then (f.item.1, []) else rd fs n
  (evalE c.proxies s.heap (callFn c s.heap top depth) (rd fs) e).1

theorem evalE_values {pr : List Nat} {h : Heap} {rd rd' : Rd} {callee callee' : Nat → Val → Ev}
    (hn : ∀ n, (rd' n).1 = (rd n).1) (hc : ∀ i v, (callee' i v).1 = (callee i v).1) : ∀ (e : Expr),
    (evalE pr h callee' rd' e).1 = (evalE pr h callee rd e).1 := by
  intro e
  induction e with
  | lit v => rfl
  | path r ks => simp only [evalE, hn]
  | call f a ih =>
    simp only [evalE, hn, ih]
    split
    · exact hc _ _
    · rfl
  | add a b iha ihb => simp only [evalE, iha, ihb]
  | cond c a b ihc iha ihb =>
    simp only [evalE, ihc]
    split
    · rfl
    · split
      · exact iha
      · exact ihb

theorem callFn_values {c : Comp} {h : Heap} {top top' : Rd} (hn : ∀ n, (top' n).1 = (top n).1) :
    ∀ (k i : Nat) (v : Val), (callFn c h top' k i v).1 = (callFn c h top k i v).1 := by
  intro k
  induction k with
  | zero => intro i v; rfl
  | succ k ih =>
    intro i v
    simp only [callFn]
    split
    · refine evalE_values (fun n => ?_) ih _
      unfold withParam; split
      · rfl
      · exact hn n
    · rfl

/-- With a source for every binding of legacy state, a template expression has the value that
    JavaScript gives it, whatever the classification of the bindings that it reads. -/
theorem eval_plain (hc : g.classSource = true) (s : Snap) (fs : List RFrame) (e : Expr) :
    (g.eval s fs e).1 = plainEval g.c s fs e := by
  have htop : ∀ n, (g.top s n).1 = (s.env n).1 := by
    intro n; simp [Cfg.top, Cfg.noSource, hc]
  refine evalE_values (fun n => ?_) (callFn_values htop depth) e
  induction fs with
  | nil => simp only [Cfg.rd, plainEval.rd]; exact htop n
  | cons f fs ih =>
    simp only [Cfg.rd, plainEval.rd]
    split
    · rfl
    · exact ih

theorem okT_mount (s : Snap) : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame),
    (∀ p fs' k e l, leafAt t pos fs (g.mountT s t pos fs) p = some (fs', k, e, l) →
      l.v.isSome = true) → okT t (g.mountT s t pos fs) = true := by
  intro t
  induction t with
  | nil => intro pos fs _; rfl
  | text e nx ih =>
    intro pos fs h
    simp only [Cfg.mountT, okT, Bool.and_eq_true]
    exact ⟨h [] _ _ _ _ rfl, ih _ _ fun p _ _ _ _ hl => h (.next :: p) _ _ _ _ hl⟩
  | elem e nx ih =>
    intro pos fs h
    simp only [Cfg.mountT, okT, Bool.and_eq_true]
    exact ⟨h [] _ _ _ _ rfl, ih _ _ fun p _ _ _ _ hl => h (.next :: p) _ _ _ _ hl⟩
  | button ops nx ih =>
    intro pos fs h
    simp only [Cfg.mountT, okT]
    exact ih _ _ fun p _ _ _ _ hl => h (.next :: p) _ _ _ _ hl
  | select r ks b nx ihb ih =>
    intro pos fs h
    simp only [Cfg.mountT, okT, Bool.and_eq_true]
    exact ⟨ihb _ _ fun p _ _ _ _ hl => h (.into 0 :: p) _ _ _ _ hl,
      ih _ _ fun p _ _ _ _ hl => h (.next :: p) _ _ _ _ hl⟩
  | each c x b nx ihb ih =>
    intro pos fs h
    simp only [Cfg.mountT, okT, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨h [] _ _ _ _ rfl, fun y hy => ?_⟩, ih _ _ fun p _ _ _ _ hl => h (.next :: p) _ _ _ _ hl⟩
    obtain ⟨⟨v, i⟩, hv, rfl⟩ := List.mem_map.mp hy
    refine ihb _ _ fun p fs' k e l hl => h (.into i :: p) fs' k e l ?_
    have := List.mem_zipIdx_iff_getElem?.mp hv
    simp only [Cfg.mountT, leafAt, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
    simp only at this
    simp only [this, Option.map_some]
    exact hl

/-- The initial flush does not change a binding that no reactive statement assigns. -/
theorem mount_env (n : String) (h : ∀ s ∈ g.c.stmts, n ∉ s.reactiveRefs.targets) :
    g.mount.rs.env n = g.c.env0 n := by
  have hstep : ∀ (st : RState VV) (r : RStmt),
      (stepR veq g.c.order (g.body g.c.heap) st r).env n = st.env n := by
    intro st r
    unfold stepR
    split
    · simp only [runEffect]
      split
      · rfl
      · rw [writes_env]
        intro w hw
        unfold Cfg.body at hw
        split at hw
        · rename_i x e hs
          simp only [List.mem_singleton] at hw
          have := h _ (List.mem_of_getElem? hs)
          simp only [Stmt.reactiveRefs, List.mem_singleton] at this
          subst hw; exact fun hx => this hx.symm
        · rename_i x e hs
          simp only [List.mem_singleton] at hw
          have := h _ (List.mem_of_getElem? hs)
          simp only [Stmt.reactiveRefs, List.mem_singleton] at this
          subst hw; exact fun hx => this hx.symm
        · simp at hw
    · rfl
  have hfold : ∀ (L : List RStmt) (st : RState VV),
      (L.foldl (stepR veq g.c.order (g.body g.c.heap)) st).env n = st.env n := by
    intro L
    induction L with
    | nil => intro st; rfl
    | cons r L ih => intro st; rw [List.foldl_cons, ih, hstep]
  show (flush veq g.c.order (g.body g.c.heap) (initial g.c.order g.c.env0)).env n = _
  simp only [flush, pass]
  rw [hfold, hfold]; rfl

/-- **A mutated class** (legacy.state.mutated-class). Let `n` be a class declaration of the instance
    script that is mutated in the component and referenced in the template. It is legacy state
    (step 3 of sec-islegacystate). When its declaration creates its source, as
    sec-legacy-state-runtime says of every binding of legacy state (`classSource`), the component is
    instantiated normally: the class is read as the declared class (when no reactive statement
    assigns it), every template expression has the value that JavaScript gives it, and the
    instantiation throws nothing unless the expression of a reactive statement (`hr`) or of the
    template (`ho`) itself throws when JavaScript evaluates it with plain variables. -/
theorem mutated_class (hc : g.classSource = true) (n : String) (d : Decl)
    (hd : g.c.decl? n = some d) (hk : d.kind = .class_) (hi : d.modScript = false)
    (hp : d.prop = false) (hm : g.c.mutated n = true) (href : g.c.inTemplate n = true) :
    isLegacyState g.c n = true ∧
      ((∀ s ∈ g.c.stmts, n ∉ s.reactiveRefs.targets) → (g.top g.mount.snap n).1 = d.val) ∧
      (∀ p fs k e l, g.at g.mount p = some (fs, k, e, l) →
        l.v = plainEval g.c g.mount.snap fs e) ∧
      ((∀ x ∈ g.mount.rs.trace, ∀ s, g.c.stmts[x.1.id]? = some s →
          (plainEval g.c ⟨x.2, g.c.heap⟩ [] s.expr).isSome = true) →
        (∀ p fs k e l, g.at g.mount p = some (fs, k, e, l) →
          (plainEval g.c g.mount.snap fs e).isSome = true) → g.mount.ok = true) := by
  have hval : ∀ p fs k e l, g.at g.mount p = some (fs, k, e, l) →
      l.v = plainEval g.c g.mount.snap fs e := by
    intro p fs k e l h
    rw [leafAt_mount g g.mount.snap g.c.tpl [0] [] p fs k e l h]
    exact eval_plain hc _ _ _
  refine ⟨(isLegacyState_iff g.c n).mpr ⟨d, hd, hi, hp, by simp [hk], Or.inl ⟨mutated_updated hm, Or.inl href⟩⟩,
    fun hs => ?_, hval, fun hr ho => ?_⟩
  · simp only [Cfg.top, Cfg.noSource, hc, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, MState.snap]
    rw [mount_env n hs]
    simp [Comp.env0, hd]
  · have : okT g.c.tpl g.mount.dom = true :=
      okT_mount g.mount.snap g.c.tpl [0] [] fun p fs k e l h => by
        rw [hval p fs k e l h]; exact ho p fs k e l h
    have hrun : g.runsOk g.c.heap g.mount.rs.trace = true := by
      simp only [Cfg.runsOk, List.all_eq_true]
      intro x hx
      split
      · rename_i s hs; rw [eval_plain hc]; exact hr x hx s hs
      · rfl
    show (g.runsOk g.c.heap g.mount.rs.trace && okT g.c.tpl g.mount.dom) = true
    simp [hrun, this]

/-- **The defect of the reference implementation** (the NOTE of sec-islegacystate): when the
    declaration of a class creates no source, and the class is legacy state, a component that shows
    a member of the class throws when it is instantiated. -/
theorem class_without_source_throws (hc : g.classSource = false) (n : String) (d : Decl)
    (hd : g.c.decl? n = some d) (hk : d.kind = .class_) (hl : isLegacyState g.c n = true)
    (fs : List RFrame) (hr : resolve (scopeOf fs) n = .inst n) (s : Snap) (key : String)
    (ks : List String) : (g.eval s fs (.path n (key :: ks))).1 = none := by
  obtain ⟨d', hd', hi, _⟩ := (isLegacyState_iff g.c n).mp hl
  rw [hd] at hd'; cases hd'
  have : g.noSource n = true := by
    simp only [Cfg.noSource, hc, hl, Bool.not_false, Bool.true_and, inst_iff]
    exact ⟨d, hd, hi, by simp [hk]⟩
  simp only [Cfg.eval, evalE]
  rw [(rd_inst s hr).2]
  simp [Cfg.top, this, walk]

end SvelteLegacy.Pkg91AnnexBLegacy04
