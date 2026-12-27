/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): the requirements of sec-legacy-lifecycle about
  when the callbacks of `beforeUpdate` and `afterUpdate` run, for every program and every execution.

  `Calls p i k st st'` says that between the states `st` and `st'` every callback of the list `k` of
  instance `i` was called, in order; `NoCalls i k st st'` that none was. Both speak about the log that
  the executable prints.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Runs

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (jsSet setAt)
open Pkg91AnnexBLegacy07 (Val O seq)

variable {p : Prog}

/-! ## The update signals (legacy.lifecycle.update-signals) -/

theorem which_reads {l : Lab} {k : Which} (hr : l.role = k.role) (env : E) :
    readsL p .client l env = updateSignals p l env ++ (k.cbs p l.i).flatMap (cbReads p l.i env) := by
  cases k <;> simp only [readsL, hr, Which.role, Which.cbs]

/-- **The callbacks depend on the update signals that exist when they run**
    (legacy.lifecycle.update-signals): in every reachable state, what the effect of a list of callbacks has
    recorded are the update signals (in the words of `mem_updateSignals`) at the values of its last run, and
    what the code of the callbacks read then. -/
theorem update_signals {st : St} (h : p.Reach st) {e : Nat} {l : Lab} {k : Which}
    (hl : (p.entries .client)[e]? = some l) (hr : l.role = k.role) {env : E} (he : st.last e = some env) :
    st.deps e = updateSignals p l env ++ (k.cbs p l.i).flatMap (cbReads p l.i env) := by
  rcases h.recorded e with ⟨h1, _⟩ | ⟨env', h1, h2⟩
  · rw [he] at h1; cases h1
  · rw [he] at h1; cases h1
    rw [h2, sys_reads hl, which_reads hr]

/-- **An event makes the callbacks run exactly when it changes one of those signals**
    (legacy.lifecycle.update-signals, legacy.lifecycle.triggers). -/
theorem update_signals_dirty {st : St} (h : p.Reach st) (hs : Settled p st) {e : Nat} {l : Lab} {k : Which}
    (hl : (p.entries .client)[e]? = some l) (hr : l.role = k.role) (ev : Ev) :
    ∃ env, st.last e = some env ∧ ((p.event ev st).stale e = true ↔ ∃ s ∈ changed st.env (evW p ev st.env),
      s ∈ updateSignals p l env ∨ s ∈ (k.cbs p l.i).flatMap (cbReads p l.i env)) := by
  have ha : At p e l.i k.role := ⟨l, hl, rfl, hr⟩
  have hc := hs.clean ha.lt (ha.once k.ne_script)
  rcases recorded_or_stale h ha k.ne_script with h1 | ⟨env, h1, h2⟩
  · rw [hc] at h1; cases h1
  · refine ⟨env, h1, ?_⟩
    have := external_stale (sysOf p) (evW p ev st.env) st e ha.lt
    rw [update_signals h hl hr h1, hc] at this
    simp only [Bool.false_eq_true, false_or, List.mem_append] at this
    exact this

/-- **Imports are not among the update signals** (legacy.lifecycle.update-signals,
    legacy.state.import-mutation), although a mutated import has a source. -/
theorem update_signals_imports {l : Lab} {env : E} {x : String} (hx : (p.comp l.i).mutImport x = true)
    (hp : ∀ a ∈ argsAt p l, a.1 ≠ l.i) : Src.var l.i x ∉ updateSignals p l env := by
  simp only [Comp.mutImport, Bool.and_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨⟨h1, _⟩, h3⟩, _⟩ := hx
  rw [mem_updateSignals]
  rintro (⟨y, h, h4, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, a, ha, h | h⟩ | ⟨_, _, h⟩)
  · cases h4
    rcases h with ⟨h, _⟩ | h
    · rw [h3] at h; cases h
    · simp only [Comp.implicit, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [h1] at h; exact absurd h.1.2 (by decide)
  · cases h
  · cases h
  · rcases mem_sigT h with ⟨y, _, h⟩ | ⟨_, _, h⟩
    · rcases src_cases p a.1 y with ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> rw [h2] at h <;>
        simp only [List.mem_singleton, List.not_mem_nil, reduceCtorEq] at h
      simp only [Src.var.injEq] at h; exact hp a ha h.1.symm
    · cases h
  · obtain ⟨_, _, h⟩ := nestedProxy_signal h; cases h
  · cases h

/-- When the comparison of the props of an immutable instance finds no change. -/
theorem propsChanged_false : ∀ {old vs : List Val}, propsChanged (some (.vals old)) vs = false ↔
    old = vs ∧ ∀ v ∈ vs, v ≠ .nan := by
  intro old vs
  simp only [propsChanged, Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq]
  induction old generalizing vs with
  | nil => cases vs <;> simp
  | cons a old ih =>
    cases vs with
    | nil => simp
    | cons b vs =>
      have := @ih vs
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.any_cons,
        Bool.or_eq_false_iff, List.cons.injEq, List.mem_cons, forall_eq_or_imp, seq, Bool.not_eq_false',
        Bool.and_eq_true, decide_eq_true_eq] at this ⊢
      constructor
      · rintro ⟨h1, ⟨rfl, h2⟩, h3⟩
        obtain ⟨h4, h5⟩ := this.mp ⟨h1, h3⟩
        exact ⟨⟨rfl, h4⟩, h2, h5⟩
      · rintro ⟨⟨rfl, h4⟩, h2, h5⟩
        obtain ⟨h1, h3⟩ := this.mpr ⟨h4, h5⟩
        exact ⟨h1, ⟨rfl, h2⟩, h3⟩

/-- **The props of an immutable component count as changed only when the value of some prop is not the same**
    as before (legacy.lifecycle.update-signals): the version, which stands for the props in the update
    signals, changes exactly then. (`NaN` is not StrictEquals to itself, sec-strictequals.) -/
theorem update_signals_version (l : Lab) (env : E) {vs : List Val} (hp : env (.prev l.i) = some (.vals vs)) :
    Src.ver l.i ∈ changed env (verW p l env) ↔
      ¬ (vs = propVals p l env ∧ ∀ v ∈ propVals p l env, v ≠ .nan) := by
  rw [← propsChanged_false, ← hp]
  unfold verW
  cases h : propsChanged (env (.prev l.i)) (propVals p l env)
  · simp [changed]
  · simp only [↓reduceIte, Bool.true_eq_false, not_false_eq_true, iff_true]
    have : ∀ env' : E, env' (.ver l.i) = env (.ver l.i) → Src.ver l.i ∈ changed env'
        [(.ver l.i, match env (.ver l.i) with | some (.val v n) => Cell.val v (n + 1) | _ => .val (.num 0) 0)] := by
      intro env' he
      simp only [changed, he]
      rw [ite_eq_right]
      · simp
      · split
        · rename_i v n h; rw [h]; simp
        · rename_i h; intro hc; exact h _ _ hc
    simp only [changed]
    split
    · exact this env rfl
    · exact List.mem_cons_of_mem _ (this _ (by simp [upd]))

/-! ## When the callbacks run (legacy.lifecycle.triggers) -/

/-- **The callbacks run again when legacy state changes** (legacy.lifecycle.triggers): if an event changes
    the source of a variable that is legacy state of the instance (or implicitly declared), every callback of
    both lists is called in the next flush. -/
theorem triggers_state {st : St} (h : p.Reach st) {i : Nat} (hi : i ∈ p.tree.ids) {k : Which}
    (hk : k.cbs p i ≠ []) {x : String} (hx : StateVar p i x) {ev : Ev}
    (hc : Src.var i x ∈ changed st.env (evW p ev st.env)) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event ev st)) := by
  obtain ⟨e, he⟩ := at_which hi hk
  refine Calls.of_event (stale_calls he (change_dirties h he k.ne_script (s := .var i x) (fun env hl => ?_) hc) f)
  obtain ⟨l, h1, rfl, h2⟩ := id he
  rw [sys_reads h1, which_reads h2]
  exact List.mem_append_left _ (mem_updateSignals.mpr
    (Or.inl ⟨x, hx, rfl, (state_exists h he k.rank hx).2 env hl⟩))

/-- **The callbacks run again when the component assigns its own prop** (legacy.lifecycle.triggers): if an
    event changes the derived of a declared prop of the instance, such as an assignment or a mutation in a
    function of the instance, every callback of both lists is called in the next flush, in an immutable
    component too. (svelte 5.59.2 calls none, sec-annex-f-lifecycle-own-prop.) -/
theorem triggers_own {st : St} (h : p.Reach st) {i : Nat} (hi : i ∈ p.tree.ids) {k : Which}
    (hk : k.cbs p i ≠ []) {x : String} (hx : (p.comp i).props.contains x = true) {ev : Ev}
    (hc : Src.prop i x ∈ changed st.env (evW p ev st.env)) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event ev st)) := by
  obtain ⟨e, he⟩ := at_which hi hk
  refine Calls.of_event (stale_calls he (change_dirties h he k.ne_script (s := .prop i x) (fun env _ => ?_) hc) f)
  obtain ⟨l, h1, rfl, h2⟩ := id he
  rw [sys_reads h1, which_reads h2]
  exact List.mem_append_left _ (mem_updateSignals.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩)))))

theorem event_env (ev : Ev) (st : St) : (p.event ev st).env = applyW st.env (evW p ev st.env) := by
  unfold Prog.event; rw [external_eq]

/-- An event after which a legacy state variable has another value, in particular. -/
theorem triggers_state_value {st : St} (h : p.Reach st) {i : Nat} (hi : i ∈ p.tree.ids) {k : Which}
    (hk : k.cbs p i ≠ []) {x : String} (hx : StateVar p i x) {ev : Ev}
    (hc : valOf (p.event ev st).env (src p i x) ≠ valOf st.env (src p i x)) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event ev st)) := by
  refine triggers_state h hi hk hx (changed_of_ne fun he => hc ?_) f
  rw [hx.src.1]; exact valOf_congr (by rw [event_env]; exact he)

theorem par_kids {l : Lab} {q : Nat} (hl : l ∈ p.entries .client) (hp : l.par = some q) : l.i ∈ p.tree.kids q := by
  rcases (flat_mem hl).2.2 with ⟨h, _⟩ | ⟨q', h, h2⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h; exact h2

theorem roots_ids : ∀ {t : Tree} {i : Nat}, i ∈ t.roots → i ∈ t.ids
  | .nil, _, h => by cases h
  | .node j ks nx, i, h => by
    simp only [Tree.roots, Tree.ids, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp id fun h => Or.inr (roots_ids h)

/-- A child is another instance than its parent. -/
theorem kids_ne : ∀ {t : Tree} {q i : Nat}, t.ids.Nodup → i ∈ t.kids q → q ∈ t.ids ∧ i ∈ t.ids ∧ i ≠ q
  | .nil, _, _, _, h => by cases h
  | .node j ks nx, q, i, hn, h => by
    simp only [Tree.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn
    simp only [Tree.kids, Tree.ids, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · split at h
      · rename_i hj; subst hj
        have := roots_ids h
        exact ⟨Or.inl rfl, Or.inr (Or.inl this), fun e => h1 (e ▸ this)⟩
      · cases h
    · obtain ⟨a, b, c⟩ := kids_ne h3 h; exact ⟨Or.inr (Or.inl a), Or.inr (Or.inl b), c⟩
    · obtain ⟨a, b, c⟩ := kids_ne h4 h; exact ⟨Or.inr (Or.inr a), Or.inr (Or.inr b), c⟩

/-- An instance that is a child has entries that know its parent. -/
theorem flat_par {sd : Side} : ∀ {t : Tree} {par : Option Nat} {q i : Nat}, i ∈ t.kids q → ∀ {r : Role},
    InPre p sd i r ∨ InPost p sd i r → (⟨some q, i, r⟩ : Lab) ∈ flat p sd par t
  | .nil, _, _, _, h, _, _ => by cases h
  | .node j ks nx, par, q, i, h, r, hr => by
    have root : ∀ {t : Tree} {par : Option Nat}, i ∈ t.roots → (⟨par, i, r⟩ : Lab) ∈ flat p sd par t := by
      intro t
      induction t with
      | nil => intro _ h; cases h
      | node j ks nx _ ih =>
        intro par h
        simp only [Tree.roots, List.mem_cons] at h
        simp only [flat, List.mem_append]
        rcases h with rfl | h
        · exact hr.elim (fun h => Or.inl (mem_preE.mpr ⟨rfl, rfl, h⟩))
            fun h => Or.inr (Or.inr (Or.inl (mem_postE.mpr ⟨rfl, rfl, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (ih h)))
    simp only [Tree.kids, List.mem_append] at h
    simp only [flat, List.mem_append]
    rcases h with h | h | h
    · split at h
      · rename_i hj; subst hj; exact Or.inr (Or.inl (root h))
      · cases h
    · exact Or.inr (Or.inl (flat_par h hr))
    · exact Or.inr (Or.inr (Or.inr (flat_par h hr)))

/-- The entry of a list of a child instance, with its parent. -/
theorem child_entry {q i : Nat} (hq : i ∈ p.tree.kids q) {k : Which} (hk : k.cbs p i ≠ []) :
    ∃ e : Nat, (p.entries .client)[e]? = some ⟨some q, i, k.role⟩ := by
  have := flat_par (p := p) (sd := .client) (par := none) hq (r := k.role)
    (by cases k <;> first | exact Or.inl hk | exact Or.inr hk)
  obtain ⟨e, he, h⟩ := List.getElem_of_mem this
  exact ⟨e, by rw [← h]; exact List.getElem?_eq_getElem he⟩

/-- The general form of `triggers_prop`, for every attribute expression. It is a fact about attributes that
    are getters (CreateComponentProps): for an expression that is neither an identifier nor a member
    expression and whose value stays the same primitive, the reference, which memoizes it, calls nothing. The
    requirements use it only for simple attributes (`triggers_prop`) and for other values
    (`triggers_prop_value`), where both agree. -/
theorem triggers_getter {st : St} (h : p.Reach st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (him : (p.comp i).immutable = false) {k : Which} (hk : k.cbs p i ≠ []) {a : String × Expr} (ha : a ∈ p.args i)
    {x : String} (hx : x ∈ a.2.refs) {s : Src} (hs : s ∈ sig p q x) {ev : Ev}
    (hc : s ∈ changed st.env (evW p ev st.env)) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event ev st)) := by
  obtain ⟨e, he⟩ := child_entry hq hk
  have hat : At p e i k.role := ⟨_, he, rfl, rfl⟩
  refine Calls.of_event (stale_calls hat (change_dirties h hat k.ne_script (s := s) (fun env _ => ?_) hc) f)
  rw [sys_reads he, which_reads rfl]
  refine List.mem_append_left _ (mem_updateSignals.mpr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨him, (q, a.2), ?_, Or.inl ?_⟩)))))
  · simp only [argsAt]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · exact sigT_mem hx hs

/-- **The callbacks run again when a prop changes** (legacy.lifecycle.triggers,
    legacy.lifecycle.immutable-props for a component that is not immutable): if an event changes a signal of
    the variable of the parent `q` in an attribute `n={x}` or `n={x.k}` of the component element of instance
    `i`, every callback of both lists of `i` is called in the next flush. A mutation of the object of a
    variable changes its signal (`mutation_changes`). For other attributes see `triggers_prop_value`. -/
theorem triggers_prop {st : St} (h : p.Reach st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (him : (p.comp i).immutable = false) {k : Which} (hk : k.cbs p i ≠ []) {a : String × Expr} (ha : a ∈ p.args i)
    (_simple : a.2.simple = true) {x : String} (hx : x ∈ a.2.refs) {s : Src} (hs : s ∈ sig p q x) {ev : Ev}
    (hc : s ∈ changed st.env (evW p ev st.env)) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event ev st)) :=
  triggers_getter h hq him hk ha hx hs hc f

/-- A variable that an attribute of a child references is in the template of the parent. -/
theorem inTemplate_attr {q i : Nat} (hq : i ∈ p.tree.kids q) {a : String × Expr} (ha : a ∈ p.args i) {x : String}
    (hx : x ∈ a.2.refs) : p.inTemplate q x = true := by
  simp only [Prog.inTemplate, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨i, hq, a, ha, List.contains_iff_mem.mpr hx⟩

/-- An event does not change a variable that has no source and is never assigned. -/
theorem event_raw {q : Nat} {x : String} (hn : q < p.insts.length) (hu : (p.comp q).assigned x = false) (ev : Ev)
    (st : St) : (p.event ev st).env (.raw q x) = st.env (.raw q x) := by
  rw [event_env]
  refine applyW_keep fun w hw e => ?_
  have hw := (ev_target hw).resolve_right fun ⟨_, _, _, ht⟩ => ht.ne.2.1 _ _ e
  obtain ⟨i, s, ht, hs⟩ := hw
  rw [e] at ht
  generalize h : Src.raw q x = t at ht
  cases ht with
  | set y hy =>
    obtain ⟨rfl, rfl⟩ := src_eq_raw h.symm
    rcases hs with hs | hs
    · have : (p.comp i).assigned y = true := by
        simp only [Comp.assigned, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨s, hs, hy⟩
      rw [hu] at this; cases this
    · omega
  | inval y _ hn => exact hn _ _ h.symm
  | _ => cases h

/-- **A prop with another value** (legacy.lifecycle.triggers): if after an event the value of an attribute
    without member expressions is another one, every callback of both lists of the child is called in the next
    flush. -/
theorem triggers_prop_value (hw : p.Wf) {st : St} (h : p.Reach st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (him : (p.comp i).immutable = false) {k : Which} (hk : k.cbs p i ≠ []) {a : String × Expr} (ha : a ∈ p.args i)
    (hm : a.2.hasMem = false) {ev : Ev}
    (hc : evalE p q (p.event ev st).env a.2 ≠ evalE p q st.env a.2) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event ev st)) := by
  have hqi := (kids_ne hw.distinct hq).1
  apply Classical.byContradiction
  intro hn
  refine hc (evalE_congr hm fun x hx => valOf_congr ?_)
  have hnc : ∀ s ∈ sig p q x, (p.event ev st).env s = st.env s := by
    intro s hs
    rw [event_env]
    exact not_changed fun hc => hn (triggers_getter h hq him hk ha hx hs hc f)
  rcases src_cases p q x with ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _⟩
  · rw [h1]; exact hnc _ (by rw [h2]; simp)
  · rw [h1]; exact hnc _ (by rw [h2]; simp)
  · rw [h1]
    exact event_raw (hw.insts q hqi) (raw_unassigned hw hqi (inTemplate_attr hq ha hx) h1) ev st

/-- A `let` variable that is not legacy state has no source. -/
theorem not_state_raw {i : Nat} {x : String} (hl : (p.comp i).lets.contains x = true)
    (hp : (p.comp i).props.contains x = false) (hs : isLegacyState p i x = false) : src p i x = .raw i x := by
  rcases src_cases p i x with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩
  · rw [hp] at h; cases h
  · simp only [reactive, hs, Comp.implicit, Comp.mutImport, hl, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.false_eq_true] at h
  · exact h

/-- **Nothing runs when variables that are not legacy state are assigned** (legacy.lifecycle.triggers): if
    every statement of an event assigns a `let` variable of the instance that is not legacy state, then
    nothing happens after the event: no callback of any instance is called, and no template changes. -/
theorem triggers_not {st : St} (h : p.Reach st) (hs : Settled p st) {ev : Ev}
    (hx : ∀ s ∈ (evStmts p ev).2, ∃ x a, s = .set x a ∧ (p.comp (evStmts p ev).1).lets.contains x = true ∧
      (p.comp (evStmts p ev).1).props.contains x = false ∧ isLegacyState p (evStmts p ev).1 x = false) (f : Nat) :
    p.flush f (p.event ev st) = p.event ev st ∧ logOf (p.event ev st).env = logOf st.env ∧
      ∀ i, domOf (p.event ev st).env i = domOf st.env i := by
  have hraw : ∀ env, ∀ w ∈ evW p ev env, ∃ i x, w.1 = .raw i x := by
    have h0 : ∀ env, ∀ w ∈ evW0 p ev env, ∃ i x, w.1 = .raw i x := by
      intro env w hw
      obtain ⟨g, hg, env', hw⟩ := mem_seqW hw
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
      obtain ⟨x, a, rfl, h1, h2, h3⟩ := hx s hs
      exact ⟨_, x, (assignW_fst hw).trans (not_state_raw h1 h2 h3)⟩
    intro env w hw
    unfold evW at hw
    rw [total_eq fun w hw => by obtain ⟨_, _, h⟩ := h0 env w hw; rw [h]; simp] at hw
    exact h0 env w hw
  refine ⟨flush_idle f _ ?_, ?_, fun i => ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨e, he, ho, hst⟩ := (pending_iff _).mp hp
    rcases (external_stale (sysOf p) _ st e he).mp hst with h1 | ⟨s, h1, h2⟩
    · rw [hs.clean he ho] at h1; cases h1
    · obtain ⟨w, hw, rfl⟩ := changed_mem h1
      obtain ⟨i, x, hw⟩ := hraw _ _ hw
      rcases h.recorded e with ⟨_, h3⟩ | ⟨env, _, h3⟩
      · rw [h3] at h2; cases h2
      · obtain ⟨l, hl⟩ := sys_label he
        rw [h3, sys_reads hl] at h2
        have := reads_signal h2
        rw [hw] at this; cases this
  · unfold logOf
    rw [event_env, applyW_keep fun w hw => ?_]
    obtain ⟨i, x, h⟩ := hraw _ _ hw; rw [h]; simp
  · unfold domOf
    rw [event_env, applyW_keep fun w hw => ?_]
    obtain ⟨i, x, h⟩ := hraw _ _ hw; rw [h]; simp

/-- **The callbacks run for no other reason** (legacy.lifecycle.triggers): if a callback of the list is called
    after an event, then the event, or a later run of another effect, changed a signal that the effect of the
    list had recorded at that time (`update_signals`). -/
theorem triggers_cause {st : St} (h : p.Reach st) (hs : Settled p st) {e i : Nat} {k : Which}
    (he : At p e i k.role) {ev : Ev} {f : Nat} {l} (hp : Path (sysOf p) (p.event ev st) l (p.flush f (p.event ev st)))
    (hm : e ∈ l.map Prod.snd) :
    (∃ s ∈ changed st.env (evW p ev st.env), s ∈ st.deps e) ∨
      ∃ s' j, (s', j) ∈ l ∧ j ≠ e ∧ Hits (sysOf p) s' j e := by
  obtain ⟨⟨s, e'⟩, h1, h2⟩ := List.mem_map.mp hm
  simp only at h2; subst h2
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h1
  rcases hp.cause rfl with ⟨h2, _⟩ | ⟨a', s', j, b', rfl, hj, hh, _⟩
  · rw [Reach.next (event_reach h ev) e'] at h2
    rcases (external_stale (sysOf p) _ st e' he.lt).mp (h2.resolve_right (by simp)) with h3 | h3
    · rw [hs.clean he.lt (he.once k.ne_script)] at h3; cases h3
    · exact Or.inl h3
  · exact Or.inr ⟨s', j, by simp, hj, hh⟩

/-! ## Stores (legacy.lifecycle.store) -/

/-- **`afterUpdate` runs again when the value of a store subscription changes** (legacy.lifecycle.store),
    wherever the component subscribes: in the script, in a reactive statement or in the template. -/
theorem store_after {st : St} (h : p.Reach st) {i : Nat} (hi : i ∈ p.tree.ids) (hk : Which.after.cbs p i ≠ [])
    {t : String} (ht : t ∈ (p.comp i).subs) {ev : Ev}
    (hc : Src.sub i t ∈ changed st.env (evW p ev st.env)) (f : Nat) :
    Calls p i .after st (p.flush (f + 1) (p.event ev st)) := by
  obtain ⟨e, he⟩ := at_which hi hk
  refine Calls.of_event (stale_calls he (change_dirties h he Which.after.ne_script (s := .sub i t)
    (fun env hl => ?_) hc) f)
  obtain ⟨l, h1, rfl, h2⟩ := id he
  rw [sys_reads h1, which_reads h2]
  exact List.mem_append_left _ (mem_updateSignals.mpr
    (Or.inr (Or.inl ⟨t, ht, rfl, (sub_exists h hi ht).2 e he env hl⟩)))

/-- A subscription is recorded by a list of callbacks only if it is one of the instance and existed. -/
theorem sub_recorded {l : Lab} {k : Which} (hr : l.role = k.role) {env : E} {j : Nat} {t : String} :
    Src.sub j t ∈ readsL p .client l env ↔ j = l.i ∧ t ∈ (p.comp l.i).subs ∧ (env (.sub l.i t)).isSome := by
  have nosig : ∀ q x, Src.sub j t ∉ sig p q x := by
    intro q x h
    rcases src_cases p q x with ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> rw [h2] at h <;> simp at h
  have nosigC : ∀ e : Expr, Src.sub j t ∉ sigC p l.i env e := by
    intro e
    induction e with
    | lit _ => simp [sigC]
    | var x => exact nosig _ _
    | mem x k =>
      simp only [sigC, List.mem_append, not_or]
      refine ⟨nosig _ _, ?_⟩
      split
      · split <;> simp
      · simp
    | add a b iha ihb => simp only [sigC, List.mem_append, not_or]; exact ⟨iha, ihb⟩
    | min a b iha ihb => simp only [sigC, List.mem_append, not_or]; exact ⟨iha, ihb⟩
  rw [which_reads hr, List.mem_append, mem_updateSignals]
  constructor
  · rintro ((⟨_, _, h, _⟩ | ⟨t', h1, h2, h3⟩ | ⟨_, h⟩ | ⟨_, a, _, h | h⟩ | ⟨_, _, h⟩) | h)
    · cases h
    · cases h2; exact ⟨rfl, h1, h3⟩
    · cases h
    · rcases mem_sigT h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact absurd h (nosig _ _)
      · cases h
    · obtain ⟨_, _, h⟩ := nestedProxy_signal h; cases h
    · cases h
    · exfalso
      obtain ⟨cb, _, h⟩ := List.mem_flatMap.mp h
      simp only [cbReads, List.mem_append, List.mem_flatMap] at h
      rcases h with ⟨x, _, h⟩ | ⟨s, _, h⟩
      · exact nosig _ _ h
      · cases s with
        | «mut» x k e => exact (List.mem_append.mp h).elim (nosig _ _) (nosigC _)
        | _ => exact nosigC _ h
  · rintro ⟨rfl, h1, h2⟩
    exact Or.inl (Or.inr (Or.inl ⟨t, h1, rfl, h2⟩))

theorem stores_changed {t : String} {ev : Ev} {q : Nat} {a : Expr} (hev : evStmts p ev = (q, [.setStore t a]))
    {env : E} {s : Src} (h : s ∈ changed env (evW p ev env)) : s = .store t ∨ ∃ j, s = .sub j t := by
  have h0 : ∀ w ∈ evW0 p ev env, w.1 = .store t ∨ ∃ j, w.1 = .sub j t := by
    intro w hw
    obtain ⟨g, hg, env', hw⟩ := mem_seqW hw
    rw [hev] at hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hg
    subst hg
    simp only [stmtW, storeW, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | ⟨j, _, hw⟩
    · exact Or.inl rfl
    · split at hw
      · simp only [List.mem_singleton] at hw; subst hw; exact Or.inr ⟨j, rfl⟩
      · cases hw
  obtain ⟨w, hw, rfl⟩ := changed_mem h
  unfold evW at hw
  rw [total_eq fun w hw => by rcases h0 w hw with h | ⟨_, h⟩ <;> rw [h] <;> simp] at hw
  exact h0 w hw

/-- **`beforeUpdate` depends on a subscription only if it existed when the callbacks last ran**
    (legacy.lifecycle.store): after an event that sets the store and changes the subscription, the effect of
    the `beforeUpdate` callbacks is dirty if and only if the subscription existed at their last run. -/
theorem store_before {st : St} (h : p.Reach st) (hs : Settled p st) {e i : Nat} (he : At p e i Which.before.role)
    {t : String} (ht : t ∈ (p.comp i).subs) {ev : Ev} {q : Nat} {a : Expr}
    (hev : evStmts p ev = (q, [.setStore t a])) (hc : Src.sub i t ∈ changed st.env (evW p ev st.env)) :
    ∃ env, st.last e = some env ∧ ((p.event ev st).stale e = true ↔ (env (.sub i t)).isSome) := by
  obtain ⟨l, hl, rfl, hr⟩ := id he
  rcases recorded_or_stale h he Which.before.ne_script with h1 | ⟨env, h1, h2⟩
  · rw [hs.clean he.lt (he.once Which.before.ne_script)] at h1; cases h1
  · refine ⟨env, h1, ?_⟩
    have hst := external_stale (sysOf p) (evW p ev st.env) st e he.lt
    rw [hs.clean he.lt (he.once Which.before.ne_script), h2, sys_reads hl] at hst
    simp only [Bool.false_eq_true, false_or] at hst
    refine hst.trans ⟨?_, fun h => ⟨_, hc, (sub_recorded hr).mpr ⟨rfl, ht, h⟩⟩⟩
    rintro ⟨s, h3, h4⟩
    rcases stores_changed hev h3 with rfl | ⟨j, rfl⟩
    · exact absurd (reads_signal h4) (by simp [Src.isSignal])
    · obtain ⟨rfl, _, h⟩ := (sub_recorded hr).mp h4; exact h

/-- So the callbacks are called if the subscription existed at their last run. -/
theorem store_before_runs {st : St} (h : p.Reach st) (hs : Settled p st) {e i : Nat}
    (he : At p e i Which.before.role) {t : String} (ht : t ∈ (p.comp i).subs) {ev : Ev} {q : Nat} {a : Expr}
    (hev : evStmts p ev = (q, [.setStore t a])) (hc : Src.sub i t ∈ changed st.env (evW p ev st.env))
    {env : E} (hl : st.last e = some env) (hx : (env (.sub i t)).isSome) (f : Nat) :
    Calls p i .before st (p.flush (f + 1) (p.event ev st)) := by
  obtain ⟨env', h1, h2⟩ := store_before h hs he ht hev hc
  rw [hl] at h1; cases h1
  exact Calls.of_event (stale_calls he (h2.mpr hx) f)

/-! ### Programs whose effects make no other changes -/

/-- No component has reactive statements, and only the callbacks in `ex` have statements: in such a program
    there is no other change than those that the event and the callbacks in `ex` make. -/
def Silent (p : Prog) (ex : Nat → Kind → Prop) : Prop :=
  ∀ i, (p.comp i).stmts = [] ∧
    (¬ ex i .before → ∀ cb ∈ (regs .client (p.comp i)).before, cb.body = []) ∧
    (¬ ex i .mount → ∀ cb ∈ (regs .client (p.comp i)).mount, cb.body = []) ∧
    (¬ ex i .after → ∀ cb ∈ (regs .client (p.comp i)).after, cb.body = [])

/-- What a run of an effect outside `ex` can change: what its template shows, the log, and the subscriptions
    that it creates. -/
inductive SilentTgt (l : Lab) (env : E) : Src → Prop where
  | dom : SilentTgt l env (.dom l.i)
  | log : SilentTgt l env .log
  | sub (t : String) : (env (.sub l.i t)).isSome = false → SilentTgt l env (.sub l.i t)

theorem mem_seqW_inv (Q : E → Prop) {w : Src × Cell} : ∀ {fs : List (E → W)} {env : E}, Q env →
    (∀ f ∈ fs, ∀ env, Q env → Q (applyW env (f env))) → w ∈ seqW fs env → ∃ f ∈ fs, ∃ env', Q env' ∧ w ∈ f env'
  | [], _, _, _, h => by cases h
  | f :: fs, env, hq, hf, h => by
    simp only [seqW, List.mem_append] at h
    rcases h with h | h
    · exact ⟨f, List.mem_cons_self, env, hq, h⟩
    · obtain ⟨g, hg, env', h1, h2⟩ := mem_seqW_inv Q (hf f List.mem_cons_self _ hq)
        (fun g hg => hf g (List.mem_cons_of_mem _ hg)) h
      exact ⟨g, List.mem_cons_of_mem _ hg, env', h1, h2⟩

theorem silent_calls {i : Nat} {k : Kind} : ∀ {cbs : List CB} {n : Nat} {env : E} {w : Src × Cell},
    (∀ cb ∈ cbs, cb.body = []) → w ∈ seqW (callsW p i k n cbs) env → w.1 = .log := by
  intro cbs n env w hb h
  obtain ⟨g, hg, env', h⟩ := mem_seqW h
  rcases mem_callsW hg with ⟨c, rfl⟩ | ⟨cb, h1, s, h2, _⟩
  · simp only [logW, List.mem_singleton] at h; subst h; rfl
  · rw [hb cb h1] at h2; cases h2

/-- The kind of the calls of an entry. -/
def Role.kind? : Role → Option Kind
  | .before => some .before
  | .mount => some .mount
  | .after => some .after
  | _ => none

theorem silent_target0 {ex : Nat → Kind → Prop} (hq : Silent p ex) {l : Lab} (hr : l.role ≠ .script)
    (hd : l.role.isDer = false) (hx : ∀ k, l.role.kind? = some k → ¬ ex l.i k) {env : E} {w : Src × Cell}
    (h : w ∈ bodyL p .client l env) : SilentTgt l env w.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hq l.i
  cases hr' : l.role with
  | prop k => rw [hr'] at hd; cases hd
  | ver => rw [hr'] at hd; cases hd
  | script => exact absurd hr' hr
  | stmt k => simp [bodyL, hr', h1] at h
  | before =>
    simp only [bodyL, hr'] at h
    rw [silent_calls (h2 (hx _ (by rw [hr']; rfl))) h]; exact .log
  | mount =>
    simp only [bodyL, hr'] at h
    rw [silent_calls (h3 (hx _ (by rw [hr']; rfl))) h]; exact .log
  | after =>
    simp only [bodyL, hr'] at h
    rw [silent_calls (h4 (hx _ (by rw [hr']; rfl))) h]; exact .log
  | tmpl =>
    simp only [bodyL, hr'] at h
    obtain ⟨g, hg, env', hsub, h⟩ := mem_seqW_inv (fun e => ∀ s, (env s).isSome → (e s).isSome) (fun _ h => h)
      (fun f _ e he s hs => applyW_some (he s hs)) h
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨te, _, rfl⟩ | rfl
    · cases te with
      | expr _ => cases h
      | sub t =>
        simp only [teSubW, subW] at h
        split at h
        · cases h
        · rename_i hn
          simp only [List.mem_singleton] at h; subst h
          refine .sub t (Bool.eq_false_iff.mpr fun hc => hn (hsub _ hc))
    · simp only [domW, List.mem_singleton] at h; subst h; exact .dom

/-- Such a run causes no change of a derived. -/
theorem silent_target {ex : Nat → Kind → Prop} (hq : Silent p ex) {l : Lab} (hr : l.role ≠ .script)
    (hd : l.role.isDer = false) (hx : ∀ k, l.role.kind? = some k → ¬ ex l.i k) {env : E} {w : Src × Cell}
    (h : w ∈ bodyT p l env) : SilentTgt l env w.1 := by
  have h0 := fun (w : Src × Cell) (hw : w ∈ bodyL p .client l env) => silent_target0 hq hr hd hx hw
  unfold bodyT at h
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true), total_eq fun w hw => ?_] at h
  · exact h0 w h
  · have := h0 w hw
    generalize w.1 = s at this
    cases this <;> simp

/-! ### Deriveds are not effects -/

theorem der_quiet {e : Nat} {l : Lab} (hl : (p.entries .client)[e]? = some l) (hd : l.role.isDer = true) :
    Quiet (sysOf p) e := by
  refine ⟨?_, fun env => ?_⟩
  · rw [sys_user hl]; cases hr : l.role <;> rw [hr] at hd <;> first | rfl | cases hd
  · rw [sys_reads hl]; cases hr : l.role <;> rw [hr] at hd <;> first | (simp only [readsL, hr]; done) | cases hd

/-- **What runs in a flush is an effect**: a reactive statement, a template, or a list of callbacks; neither a
    derived nor a script. -/
theorem path_effect {st st' : St} (h : p.Reach st) {l} (hp : Path (sysOf p) st l st') {s : St} {j : Nat}
    (hj : (s, j) ∈ l) {l' : Lab} (hl' : (p.entries .client)[j]? = some l') :
    l'.role.isDer = false ∧ l'.role ≠ .script := by
  constructor
  · cases hd : l'.role.isDer
    · rfl
    · have hq := der_quiet hl' hd
      exact absurd (List.mem_map.mpr ⟨_, hj, rfl⟩) (hp.quiet (h.quiet (sys_lt hl') hq)).1
  · intro hr
    have := hp.effects _ hj
    rw [sys_once hl', hr] at this; cases this

/-- **A list of callbacks that an event does not reach is not called**: in a program whose effects change
    nothing else, if an event changes no signal that the list `k` of the instance `i` has recorded, no callback
    of the list is called in the next flush. -/
theorem silent_no_run {ex : Nat → Kind → Prop} (hq : Silent p ex) (hex : ∀ i k, ¬ ex i k)
    {st : St} (h : p.Reach st) (hs : Settled p st) {i : Nat} {k : Which} {ev : Ev}
    (hn : ∀ e, At p e i k.role → ∀ s ∈ changed st.env (evW p ev st.env), s ∉ st.deps e) (f : Nat) :
    NoCalls i k st (p.flush f (p.event ev st)) := by
  refine NoCalls.of_event (p := p) (ev := ev) ?_
  obtain ⟨runs, hp⟩ := flush_path (M := sysOf p) f (p.event ev st)
  refine path_noCalls hp fun e he hmem => ?_
  obtain ⟨l, hle, rfl, hr⟩ := id he
  have hevd : ∀ j, (p.event ev st).deps j = st.deps j := by intro j; unfold Prog.event; rw [external_eq]
  -- the effects that can run: templates and lists of callbacks, but not this one
  let C : Nat → Prop := fun j => j ≠ e ∧ ∀ l', (p.entries .client)[j]? = some l' →
    l'.role.isDer = false ∧ l'.role ≠ .script
  let I : E → Prop := fun env' => ∀ env, st.last e = some env → ∀ s, (env s).isSome → (env' s).isSome
  have key := hp.closed C I (fun env hl s hs' => by
      rw [event_env]; exact applyW_some (h.exist e env hl s hs')) ?_ ?_ ?_
  · obtain ⟨x, hx1, hx2⟩ := List.mem_map.mp hmem
    exact (key.1 x hx1).1 hx2
  · intro j hj ho hst
    refine ⟨?_, fun l' hl' => ⟨?_, fun hr' => by rw [sys_once hl', hr'] at ho; cases ho⟩⟩
    · rintro rfl
      rw [Reach.next (event_reach h ev) j] at hst
      rcases (external_stale (sysOf p) _ st j hj).mp (hst.resolve_right (by simp)) with h1 | ⟨s, h1, h2⟩
      · rw [hs.clean hj ho] at h1; cases h1
      · exact hn j he s h1 h2
    · cases hd' : l'.role.isDer
      · rfl
      · have := (event_reach h ev).quiet hj (der_quiet hl' hd')
        rw [this.1, this.2.1] at hst; simp at hst
  · intro j _ _ _ env' hI env hl s hs'; exact applyW_some (hI env hl s hs')
  · rintro j hj ho ⟨_, hC1⟩ env' hI j' hj' ho' hC s hs' hdep
    rw [hevd] at hdep
    obtain ⟨l', hl'⟩ := sys_label hj
    obtain ⟨w, hw, rfl⟩ := changed_mem hs'
    rw [sys_body hl'] at hw
    have ht := silent_target hq (hC1 l' hl').2 (hC1 l' hl').1 (fun k _ => hex _ k) hw
    obtain ⟨l2, hl2⟩ := sys_label hj'
    have hsig : ∃ env2, st.last j' = some env2 ∧ w.1 ∈ readsL p .client l2 env2 := by
      rcases h.recorded j' with ⟨_, h3⟩ | ⟨env2, h4, h3⟩
      · rw [h3] at hdep; cases hdep
      · rw [h3, sys_reads hl2] at hdep; exact ⟨env2, h4, hdep⟩
    obtain ⟨env2, hl, hsig⟩ := hsig
    generalize hs1 : w.1 = s1 at ht hdep hsig
    cases ht with
    | dom => exact absurd (reads_signal hsig) (by simp [Src.isSignal])
    | log => exact absurd (reads_signal hsig) (by simp [Src.isSignal])
    | sub t' hn =>
      by_cases hje : j' = e
      · subst hje
        rw [hle] at hl2; cases hl2
        obtain ⟨h5, _, h6⟩ := (sub_recorded hr).mp hsig
        rw [← h5] at h6
        rw [hI env2 hl _ h6] at hn; cases hn
      · apply hC
        refine ⟨hje, fun l3 hl3 => ?_⟩
        rw [hl2] at hl3; cases hl3
        refine ⟨?_, fun hr' => by rw [sys_once hl2, hr'] at ho'; cases ho'⟩
        cases hd' : l2.role.isDer
        · rfl
        · have := (der_quiet hl2 hd').2 env2
          rw [sys_reads hl2] at this
          rw [this] at hsig; cases hsig

/-- **`beforeUpdate` does not run for a subscription that did not exist at its last run**
    (legacy.lifecycle.store): in a program whose effects change nothing else, an event that sets the store
    calls no `beforeUpdate` callback of the instance if the subscription did not exist when they last ran.
    (With other changes, `triggers_cause` says which of them make the callbacks run.) -/
theorem store_before_not {ex : Nat → Kind → Prop} (hq : Silent p ex) (hex : ∀ i k, ¬ ex i k) (hd : p.Distinct)
    {st : St} (h : p.Reach st) (hs : Settled p st) {e i : Nat} (he : At p e i Which.before.role) {t : String}
    {ev : Ev} {q : Nat} {a : Expr} (hev : evStmts p ev = (q, [.setStore t a])) {env : E}
    (hl : st.last e = some env) (hx : (env (.sub i t)).isSome = false) (f : Nat) :
    NoCalls i .before st (p.flush f (p.event ev st)) := by
  refine silent_no_run hq hex h hs (k := .before) (fun e' he' s h1 h2 => ?_) f
  cases At.unique hd he' he
  obtain ⟨l, hle, rfl, hr⟩ := id he
  rcases h.recorded e with ⟨h3, _⟩ | ⟨env', h3, h4⟩
  · rw [hl] at h3; cases h3
  · rw [hl] at h3; cases h3
    rw [h4, sys_reads hle] at h2
    rcases stores_changed hev h1 with rfl | ⟨j', rfl⟩
    · exact absurd (reads_signal h2) (by simp [Src.isSignal])
    · obtain ⟨rfl, _, h3⟩ := (sub_recorded hr).mp h2
      rw [hx] at h3; cases h3

/-! ### Subscriptions that only the template makes -/

theorem subW_keeps {i j : Nat} {s t : String} {env : E} (h : env (.sub i t) = none) (hn : ¬ (j = i ∧ s = t)) :
    applyW env (subW j s env) (.sub i t) = none := by
  unfold subW; split
  · exact h
  · simp only [applyW, List.foldl_cons, List.foldl_nil, upd]
    rw [ite_eq_right]
    · exact h
    · intro e; cases e; exact hn ⟨rfl, rfl⟩

theorem keep_of {i : Nat} {t : String} {env : E} {ws : W} (h : env (.sub i t) = none) (hw : ∀ w ∈ ws, w.1 ≠ .sub i t) :
    applyW env ws (.sub i t) = none := by rw [applyW_keep hw]; exact h

theorem stmtW_no_sub {i j : Nat} {t : String} {s : Stmt} {env : E} (h : env (.sub i t) = none) :
    applyW env (stmtW p j s env) (.sub i t) = none := by
  cases s with
  | set x e => exact keep_of h fun w hw => by rw [assignW_fst hw]; exact src_ne.2.2.2.2 _ _
  | «mut» x k e =>
    refine keep_of h fun w hw => ?_
    simp only [stmtW] at hw
    split at hw
    · obtain ⟨g, hg, env', hw⟩ := mem_seqW hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp only [fieldW, List.mem_singleton] at hw; subst hw; simp
      · rw [(invalidateW_fst hw).1]; exact src_ne.2.2.2.2 _ _
    · cases hw
  | setStore s e =>
    refine keep_of h fun w hw => ?_
    simp only [stmtW, storeW, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | ⟨j', _, hw⟩
    · simp
    · split at hw
      · rename_i hs
        simp only [List.mem_singleton] at hw; subst hw
        intro hc; cases hc; rw [h] at hs; cases hs
      · cases hw
  | setField r k e => exact keep_of h fun w hw => by simp only [stmtW, fieldW, List.mem_singleton] at hw; subst hw; simp

theorem calls_no_sub {i j : Nat} {t : String} {k : Kind} {n : Nat} {cbs : List CB} {env : E}
    (h : env (.sub i t) = none) : applyW env (seqW (callsW p j k n cbs) env) (.sub i t) = none := by
  refine seqW_inv (fun e => e (.sub i t) = none) (fun f hf e he => ?_) h
  rcases mem_callsW hf with ⟨c, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact keep_of he fun w hw => by simp only [logW, List.mem_singleton] at hw; subst hw; simp
  · exact stmtW_no_sub he

/-- **The first run of the `beforeUpdate` callbacks does not see a subscription that only the template makes**
    (legacy.lifecycle.store, legacy.lifecycle.update-signals). -/
theorem store_template_only (hd : p.Distinct) {e i : Nat} (he : At p e i Which.before.role) {t : String}
    (ht : t ∉ (p.comp i).scriptSubs) :
    ∃ env, p.mounted.last e = some env ∧ env (.sub i t) = none := by
  refine creation_absent (M := sysOf p) he.lt he.user rfl fun j hj env hn => ?_
  obtain ⟨l, hl⟩ := sys_label (Nat.lt_trans hj he.lt)
  rw [sys_body hl, bodyT_keep fun l h => h.ne.2.2.2.2.1 _ _ rfl]
  simp only [Comp.scriptSubs, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at ht
  have hte : ∀ {te : TE}, (l.i = i → t ∉ te.subs) → ∀ {env : E}, env (.sub i t) = none →
      applyW env (teSubW l.i te env) (.sub i t) = none := by
    intro te h env hn
    cases te with
    | expr _ => exact hn
    | sub s => exact subW_keeps hn fun ⟨h1, h2⟩ => h h1 (by simp [TE.subs, h2])
  cases hr : l.role with
  | prop k =>
    refine keep_of hn fun w hw => ?_
    simp only [bodyL, hr] at hw
    split at hw
    · simp only [propW, List.mem_singleton] at hw; subst hw; simp
    · cases hw
  | ver =>
    refine keep_of hn fun w hw => ?_
    simp only [bodyL, hr, verW] at hw
    split at hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp
    · cases hw
  | script =>
    simp only [bodyL, hr]
    refine seqW_inv (fun e => e (.sub i t) = none) (fun f hf e he => ?_) hn
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hf
    rcases hf with rfl | ⟨y, _, rfl⟩ | ⟨it, hit, rfl⟩
    · exact keep_of he fun w hw => by simp only [logW, List.mem_singleton] at hw; subst hw; simp
    · exact keep_of he fun w hw => by simp only [implicitW, List.mem_singleton] at hw; subst hw; simp
    · cases it with
      | letD x te =>
        refine seqW_inv (fun e => e (.sub i t) = none) (fun f hf e he => ?_) he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hte (fun h => by subst h; exact ht.1 _ hit) he
        · exact keep_of he fun w hw => by
            simp only [declW, List.mem_singleton] at hw; subst hw; exact src_ne.2.2.2.2 _ _
      | imp x r =>
        exact keep_of he fun w hw => by
          simp only [itemW, List.mem_singleton] at hw; subst hw; exact src_ne.2.2.2.2 _ _
      | before _ => exact he
      | after _ => exact he
      | mount _ => exact he
  | stmt k =>
    simp only [bodyL, hr]
    split
    · rename_i x te hk
      refine seqW_inv (fun e => e (.sub i t) = none) (fun f hf e he => ?_) hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact hte (fun h => by subst h; exact ht.2 _ (List.mem_of_getElem? hk)) he
      · exact keep_of he fun w hw => by rw [assignW_fst hw]; exact src_ne.2.2.2.2 _ _
    · exact hn
  | before => simp only [bodyL, hr]; exact calls_no_sub hn
  | mount => simp only [bodyL, hr]; exact calls_no_sub hn
  | after => simp only [bodyL, hr]; exact calls_no_sub hn
  | tmpl =>
    simp only [bodyL, hr]
    have hne : l.i ≠ i := by
      intro hli
      obtain ⟨j', hj', a, h1, h2, h3⟩ := (flat_order hl).1 .before (by
        obtain ⟨l0, h1, h2, h3⟩ := id he
        have := (flat_mem (List.mem_of_getElem? h1)).2.1
        rw [h3, h2, ← hli] at this
        exact this.resolve_right id) (by rw [hr]; decide)
      have := At.unique hd he ⟨a, h1, h2.trans hli, h3⟩
      omega
    refine seqW_inv (fun e => e (.sub i t) = none) (fun f hf e he => ?_) hn
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with ⟨te, _, rfl⟩ | rfl
    · exact hte (fun h => absurd h hne) he
    · exact keep_of he fun w hw => by simp only [domW, List.mem_singleton] at hw; subst hw; simp

/-- **Until the callbacks have run again for another change** (legacy.lifecycle.store): when the `beforeUpdate`
    callbacks run in a flush after `mount`, every subscription of the instance exists for them, so
    `store_before` applies from then on. -/
theorem store_after_rerun {st : St} (h : p.Reach st) {e i : Nat} (he : At p e i Which.before.role) {t : String}
    (ht : t ∈ (p.comp i).subs) {f : Nat} {l} (hp : Path (sysOf p) st l (p.flush f st)) (hm : e ∈ l.map Prod.snd) :
    ∃ env, (p.flush f st).last e = some env ∧ (env (.sub i t)).isSome :=
  (hp.last_some (sub_exists h he.ids ht).1).2 e hm

/-! ## Writes made by the callbacks (legacy.lifecycle.self-write) -/

/-- **The callbacks of a list do not run again because of their own writes** (legacy.lifecycle.self-write):
    between two runs of a list of callbacks in one flush, a run of another effect (a reactive statement, a
    template or another list of callbacks) changed a signal that the list had recorded. This holds for every
    program and every write. A change of a prop that the writes of the list cause belongs to the run of the
    list (`total`), so it is not such a change. -/
theorem self_write {st : St} (h : p.Reach st) {f : Nat} {l a m b} {s1 s2 : St} {e : Nat}
    (hp : Path (sysOf p) st l (p.flush f st)) (hl : l = a ++ (s1, e) :: (m ++ (s2, e) :: b)) :
    ∃ m1 s j m2 l', m = m1 ++ (s, j) :: m2 ∧ j ≠ e ∧ Hits (sysOf p) s j e ∧
      (p.entries .client)[j]? = some l' ∧ l'.role.isDer = false ∧ l'.role ≠ .script := by
  obtain ⟨m1, s, j, m2, h1, h2, h3⟩ := hp.rerun hl
  have hj : j < (sysOf p).n := by
    apply Classical.byContradiction; intro hn
    obtain ⟨s', h4, _⟩ := h3
    rw [sys_body_none hn] at h4; cases h4
  obtain ⟨l', hl'⟩ := sys_label hj
  exact ⟨m1, s, j, m2, l', h1, h2, h3, hl', path_effect h hp (s := s) (by rw [hl, h1]; simp) hl'⟩

theorem count_flatMap_le {α : Type} [BEq α] [LawfulBEq α] {t : Nat → List α} {x : α} {e : Nat}
    (h0 : ∀ e', e' ≠ e → x ∉ t e') (h1 : (t e).count x ≤ 1) : ∀ (L : List Nat), (L.flatMap t).count x ≤ L.count e
  | [] => by simp
  | e' :: L => by
    have ih := count_flatMap_le h0 h1 L
    simp only [List.flatMap_cons, List.count_append, List.count_cons]
    by_cases he : e' = e
    · subst he; simp; omega
    · rw [List.count_eq_zero_of_not_mem (h0 e' he)]; simp [he]; exact ih

theorem count_cbTags (i : Nat) (k : Kind) (x : Nat × Kind × Nat) : ∀ (m n : Nat), (cbTags i k n m).count x ≤ 1 := by
  intro m n
  have hn : (cbTags i k n m).Nodup := by
    unfold cbTags
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_range' (s := n) (n := m) (step := 1)).imp fun h e => h (by simpa using e)
  exact List.nodup_iff_count.mp hn x

theorem two_runs {L : List (St × Nat)} {e : Nat} (h : 2 ≤ (L.map Prod.snd).count e) :
    ∃ a s1 m s2 b, L = a ++ (s1, e) :: (m ++ (s2, e) :: b) := by
  have split : ∀ {L : List (St × Nat)}, 1 ≤ (L.map Prod.snd).count e →
      ∃ a s b, L = a ++ (s, e) :: b ∧ (a.map Prod.snd).count e = 0 := by
    intro L
    induction L with
    | nil => intro h; simp at h
    | cons x L ih =>
      intro h
      by_cases hx : x.2 = e
      · exact ⟨[], x.1, L, by simp [← hx], by simp⟩
      · obtain ⟨a, s, b, rfl, h2⟩ := ih (by simpa [List.count_cons, hx] using h)
        exact ⟨x :: a, s, b, by simp, by simp [hx, h2]⟩
  obtain ⟨a, s1, b, rfl, h2⟩ := split (Nat.le_of_succ_le h)
  obtain ⟨m, s2, b', rfl, _⟩ := split (L := b) (by
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, h2] at h
    simp only [beq_self_eq_true, ↓reduceIte] at h; omega)
  exact ⟨a, s1, m, s2, b', rfl⟩

/-- In a program in which only the list `k` of the instance `i` has statements, only a run of that list makes a
    list of callbacks run again. -/
theorem silent_rerun {i : Nat} {k : Which} (hq : Silent p fun j k' => j = i ∧ k' = k.kind)
    {st : St} (h : p.Reach st) {f : Nat} {l a m b} {s1 s2 : St} {e i' : Nat} {k' : Which}
    (he : At p e i' k'.role) (hp : Path (sysOf p) st l (p.flush f st))
    (hl : l = a ++ (s1, e) :: (m ++ (s2, e) :: b)) : ∃ s j, (s, j) ∈ m ∧ At p j i k.role ∧ j ≠ e := by
  obtain ⟨m1, s, j, m2, l', rfl, hje, ⟨s0, h1, h2⟩, hl', hder, hrs⟩ := self_write h hp hl
  by_cases hat : At p j i k.role
  · exact ⟨s, j, by simp, hat, hje⟩
  exfalso
  obtain ⟨le, hle, rfl, hre⟩ := id he
  -- what holds in every state of the flush
  have hinv := hp.inv (fun st => ((st.last e = none ∧ st.deps e = []) ∨
      ∃ env, st.last e = some env ∧ st.deps e = (sysOf p).reads e env) ∧
      ∀ env, st.last e = some env → ∀ s, (env s).isSome → (st.env s).isSome)
    ⟨h.recorded e, h.exist e⟩ (by
      intro ph j st hj _ ⟨i1, i2⟩
      refine ⟨?_, fun env hl s hs => ?_⟩
      · rw [runEff_last, runEff_deps]
        by_cases hi : e = j
        · subst hi; exact Or.inr ⟨st.env, by simp [setAt], by simp [setAt]⟩
        · simpa [setAt, hi] using i1
      · rw [runEff_env]; apply applyW_some
        rw [runEff_last] at hl
        by_cases hi : e = j
        · simp only [setAt, hi, ↓reduceIte, Option.some.injEq] at hl; rw [hl]; exact hs
        · simp only [setAt, hi, ↓reduceIte] at hl; exact i2 env hl s hs)
    (fun _ h => h)
  obtain ⟨r1, r2⟩ := hinv.2 (s, j) (by rw [hl]; simp)
  simp only at r1 r2
  obtain ⟨w, hw, rfl⟩ := changed_mem h1
  rw [sys_body hl'] at hw
  have ht := silent_target hq hrs hder (fun k' hk' ⟨h3, h4⟩ => hat ⟨l', hl', h3, by
      subst h4; cases hr : l'.role <;> rw [hr] at hk' <;> cases k <;> simp_all [Role.kind?, Which.kind, Which.role]⟩) hw
  rcases r1 with ⟨_, r1⟩ | ⟨env, r3, r1⟩
  · rw [r1] at h2; cases h2
  rw [r1, sys_reads hle] at h2
  generalize w.1 = s1 at ht h2
  cases ht with
  | dom => exact absurd (reads_signal h2) (by simp [Src.isSignal])
  | log => exact absurd (reads_signal h2) (by simp [Src.isSignal])
  | sub t hn =>
    obtain ⟨h4, _, h5⟩ := (sub_recorded hre).mp h2
    rw [← h4] at h5
    rw [r2 env r3 _ h5] at hn; cases hn

/-- The calls of one callback in a flush are at most the runs of its list. -/
theorem calls_le_runs {i : Nat} {k : Which} (hd : p.Distinct) {st st' : St} {e : Nat} (he : At p e i k.role) {runs}
    (hp : Path (sysOf p) st runs st') : ∃ T, tagsOf st'.env = tagsOf st.env ++ T ∧
      ∀ n, T.count (i, k.kind, n) ≤ (runs.map Prod.snd).count e := by
  refine ⟨_, path_tags hp, fun n => count_flatMap_le (e := e) (fun e' hne hm => ?_) ?_ _⟩
  · exact hne (At.unique hd (mem_labTags hm rfl rfl) he)
  · rw [he.tags]; exact count_cbTags _ _ _ _ _

/-- **Each callback is called at most once per flush, whatever the callbacks of its list write**
    (legacy.lifecycle.self-write): for every instance of the tree, immutable or not, in a program without
    reactive statements in which only this list of callbacks has statements. So a write made by the callbacks
    never makes the list run again, not even through the templates and the props that it changes. -/
theorem self_write_once {i : Nat} {k : Which} (hq : Silent p fun j k' => j = i ∧ k' = k.kind) (hd : p.Distinct)
    {st : St} (h : p.Reach st) (hi : i ∈ p.tree.ids) (f : Nat) :
    ∃ T, tagsOf (p.flush f st).env = tagsOf st.env ++ T ∧ ∀ n, T.count (i, k.kind, n) ≤ 1 := by
  obtain ⟨runs, hp⟩ := flush_path (M := sysOf p) f st
  by_cases hk : k.cbs p i = []
  · refine ⟨_, path_tags hp, fun n => ?_⟩
    rw [List.count_eq_zero_of_not_mem]
    · exact Nat.zero_le _
    · intro hm
      obtain ⟨e, _, h2⟩ := List.mem_flatMap.mp hm
      have ha := mem_labTags (k := k) h2 rfl rfl
      rw [ha.tags, hk] at h2; simp [cbTags] at h2
  · obtain ⟨e, he⟩ := at_which hi hk
    obtain ⟨T, h1, h2⟩ := calls_le_runs hd he hp
    refine ⟨T, h1, fun n => Nat.le_trans (h2 n) ?_⟩
    apply Classical.byContradiction
    intro hc
    obtain ⟨a, s1, m, s2, b, rfl⟩ := two_runs (Nat.lt_of_not_le hc)
    obtain ⟨_, j, _, hj, hne⟩ := silent_rerun hq h he hp rfl
    exact hne (At.unique hd hj he)

/-- **The writes of the `afterUpdate` callbacks run the `beforeUpdate` callbacks at most once more**
    (legacy.lifecycle.self-write): in such a program, for the lists of any instance `j`, each `beforeUpdate`
    callback is called at most twice in a flush. `self_write_after` says that the second call happens. -/
theorem self_write_before_twice {i j : Nat} (hq : Silent p fun j k' => j = i ∧ k' = Which.after.kind)
    (hd : p.Distinct) {st : St} (h : p.Reach st) {e : Nat} (he : At p e j Which.before.role) (f : Nat) :
    ∃ T, tagsOf (p.flush f st).env = tagsOf st.env ++ T ∧ ∀ n, T.count (j, .before, n) ≤ 2 := by
  obtain ⟨runs, hp⟩ := flush_path (M := sysOf p) f st
  obtain ⟨T, h1, h2⟩ := calls_le_runs hd he hp
  refine ⟨T, h1, fun n => Nat.le_trans (h2 n) ?_⟩
  apply Classical.byContradiction
  intro hc
  have h3 : 3 ≤ (runs.map Prod.snd).count e := Nat.lt_of_not_le hc
  obtain ⟨a, s1, m, s2, b, hr⟩ := two_runs (Nat.le_of_succ_le h3)
  -- a third run, before, between or after the two
  have three : ∃ a s1 m s2 m' s3 b, runs = a ++ (s1, e) :: (m ++ (s2, e) :: (m' ++ (s3, e) :: b)) := by
    have cat : ∀ {L : List (St × Nat)}, 1 ≤ (L.map Prod.snd).count e → ∃ x s y, L = x ++ (s, e) :: y := by
      intro L hL
      obtain ⟨⟨s, e'⟩, hx, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hL)
      obtain ⟨x, y, rfl⟩ := List.append_of_mem hx
      exact ⟨x, s, y, rfl⟩
    by_cases h4 : 1 ≤ (a.map Prod.snd).count e
    · obtain ⟨x, s, y, rfl⟩ := cat h4
      exact ⟨x, s, y, s1, m, s2, b, by rw [hr]; simp⟩
    · by_cases h5 : 1 ≤ (m.map Prod.snd).count e
      · obtain ⟨x, s, y, rfl⟩ := cat h5
        exact ⟨a, s1, x, s, y, s2, b, by rw [hr]; simp⟩
      · by_cases h6 : 1 ≤ (b.map Prod.snd).count e
        · obtain ⟨x, s, y, rfl⟩ := cat h6
          exact ⟨a, s1, m, s2, x, s, y, by rw [hr]⟩
        · exfalso
          rw [hr] at h3
          simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, beq_self_eq_true,
            ↓reduceIte] at h3
          omega
  obtain ⟨a, s1, m, s2, m', s3, b, hr⟩ := three
  obtain ⟨t1, j1, g1, ha1, _⟩ := silent_rerun (k := .after) hq h he hp hr
  obtain ⟨t2, j2, g2, ha2, _⟩ := silent_rerun (k := .after) hq h he hp
    (a := a ++ (s1, e) :: m) (s1 := s2) (m := m') (s2 := s3) (b := b) (by rw [hr]; simp)
  cases At.unique hd ha1 ha2
  obtain ⟨x, y, rfl⟩ := List.append_of_mem g1
  obtain ⟨x', y', rfl⟩ := List.append_of_mem g2
  obtain ⟨_, j, _, hj, hne⟩ := silent_rerun (k := .after) hq h ha1 hp
    (a := a ++ (s1, e) :: x) (s1 := t1) (m := y ++ (s2, e) :: x') (s2 := t2) (b := y' ++ (s3, e) :: b)
    (by rw [hr]; simp)
  exact hne (At.unique hd hj ha1)

/-- **A write by an `afterUpdate` callback makes the `beforeUpdate` callbacks run once more, and the template**
    (legacy.lifecycle.self-write): if, in a flush that ends, a run of the `afterUpdate` callbacks of an
    instance changes a variable that is legacy state of the instance, then later in the same flush the
    `beforeUpdate` callbacks run, and, if the template shows the variable, the effect of the template runs. -/
theorem self_write_after {st : St} (h : p.Reach st) {f : Nat} (hs : Settled p (p.flush f st)) {l}
    (hp : Path (sysOf p) st l (p.flush f st)) {i a : Nat} (ha : At p a i Which.after.role) {x y} {s : St}
    (hl : l = x ++ (s, a) :: y) {v : String} (hv : StateVar p i v)
    (hc : Src.var i v ∈ changed s.env ((sysOf p).body a s.env)) :
    (∀ b, At p b i Which.before.role → b ∈ y.map Prod.snd) ∧
      (∀ b te, At p b i .tmpl → te ∈ (p.comp i).texts → v ∈ te.refs → b ∈ y.map Prod.snd) := by
  have key : ∀ b r, At p b i r → r.isUser = false → 2 < r.rank →
      (∀ env, (env (.var i v)).isSome → .var i v ∈ (sysOf p).reads b env) → b ∈ y.map Prod.snd := by
    intro b r hb hu hr hrd
    have hrs : r ≠ .script := by rintro rfl; exact absurd hr (by decide)
    have hab : b ≠ a := by
      rintro rfl
      have := ha.user; rw [hb.user, hu] at this; cases this
    have hinv := hp.inv (fun st => (∃ env, st.last b = some env ∧ st.deps b = (sysOf p).reads b env ∧
        (env (.var i v)).isSome) ∧ (st.env (.var i v)).isSome) (by
        obtain ⟨env, h1⟩ := h.ran hb.lt (by rw [hb.user, hu])
        obtain ⟨h2, h3⟩ := state_exists h hb hr hv
        refine ⟨⟨env, h1, ?_, h3 env h1⟩, h2⟩
        rcases h.recorded b with ⟨h4, _⟩ | ⟨env', h4, h5⟩
        · rw [h1] at h4; cases h4
        · rw [h1] at h4; cases h4; exact h5) (by
        rintro ph j st hj _ ⟨⟨env, i1, i2, i3⟩, i4⟩
        refine ⟨?_, by rw [runEff_env]; exact applyW_some i4⟩
        rw [runEff_last, runEff_deps]
        by_cases hi : b = j
        · subst hi; exact ⟨st.env, by simp [setAt], by simp [setAt], i4⟩
        · exact ⟨env, by simpa [setAt, hi] using i1, by simpa [setAt, hi] using i2, i3⟩)
      (fun _ h => h)
    obtain ⟨⟨env, _, h2, h3⟩, _⟩ := hinv.2 (s, a) (by rw [hl]; simp)
    rcases hp.hit_later hl hb.lt (hb.once hrs) hab ⟨_, hc, by rw [h2]; exact hrd env h3⟩ with h4 | h4 | h4
    · exact h4
    · rw [hs.clean hb.lt (hb.once hrs)] at h4; cases h4
    · have := Reach.next (flush_reach h f) b
      rw [this] at h4; cases h4
  refine ⟨fun b hb => key b _ hb rfl (by decide) fun env he => ?_, fun b te hb hte hve => key b _ hb rfl (by decide)
    fun env _ => ?_⟩
  · obtain ⟨l0, hl0, rfl, hr⟩ := hb
    rw [sys_reads hl0, which_reads hr]
    exact List.mem_append_left _ (mem_updateSignals.mpr (Or.inl ⟨v, hv, rfl, he⟩))
  · obtain ⟨l0, hl0, rfl, hr⟩ := hb
    rw [sys_reads hl0]
    simp only [readsL, hr, List.mem_flatMap]
    refine ⟨te, hte, ?_⟩
    cases te with
    | sub _ => cases hve
    | expr e =>
      refine sigT_mem hve ?_
      rcases src_cases p l0.i v with ⟨h1, _⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _⟩
      · rw [hv.src.1] at h1; cases h1
      · rw [h2]; simp
      · rw [hv.src.1] at h1; cases h1

/-! ## The server (legacy.lifecycle.server) -/

theorem server_regs (c : Comp) : regs .server c = ⟨[], [], []⟩ := by
  unfold regs
  generalize (⟨[], [], []⟩ : Regs) = r
  induction c.script generalizing r with
  | nil => rfl
  | cons it its ih => simp only [List.foldl_cons, register]; exact ih r

/-- **During server rendering the lifecycle functions do nothing** (legacy.lifecycle.server): the call of
    `beforeUpdate` or `afterUpdate` in the script writes nothing and registers nothing, the output has no
    effect of a list of callbacks, and the only calls are those of the instance scripts. -/
theorem server_none (p : Prog) :
    (∀ i cb env, itemW p i (.before cb) env = [] ∧ itemW p i (.after cb) env = []) ∧
    (∀ c, regs .server c = ⟨[], [], []⟩) ∧
    (∀ l ∈ p.entries .server, l.role ≠ .before ∧ l.role ≠ .after ∧ l.role ≠ .mount) ∧
    ∀ t ∈ tagsOf p.server, t.2.1 = .script := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, server_regs, ?_, ?_⟩
  · intro l hl
    have := (flat_mem hl).2.1
    refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩ <;> rw [hr] at this <;>
      simp [InPre, InPost, server_regs] at this
  · have key : ∀ (L : List Lab) (env : E), (∀ t ∈ tagsOf env, t.2.1 = .script) →
        ∀ t ∈ tagsOf (L.foldl (fun env l => applyW env (bodyL p .server l env)) env), t.2.1 = .script := by
      intro L
      induction L with
      | nil => intro _ h; exact h
      | cons l L ih =>
        intro env h
        refine ih _ fun t ht => ?_
        rw [body_tags, List.mem_append] at ht
        rcases ht with ht | ht
        · exact h t ht
        · unfold entryTags at ht
          simp only [server_regs, List.length_nil, cbTags, List.range'_zero, List.map_nil] at ht
          split at ht
          · simp only [List.mem_singleton] at ht; subst ht; rfl
          all_goals cases ht
    exact key _ _ (by intro t ht; cases ht)

/-! ## The executable -/

/-- **The subcommand runs these executions**: every state that `legacy-update-callbacks` prints is a
    reachable state. -/
theorem states_reach (f : Nat) : ∀ (evs : List Ev) {st : St}, p.Reach st → ∀ st' ∈ states p f st evs, p.Reach st'
  | [], _, _, _, h => by cases h
  | ev :: evs, st, h, st', hm => by
    have h1 := flush_reach (event_reach h ev) f
    simp only [states, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h1
    · exact states_reach f evs h1 st' hm

end SvelteLegacy.Pkg91AnnexBLegacy13
