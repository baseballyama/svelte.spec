/-
  Annex D.1, chapters 04 and 06 on the machine, third part (sec-annex-d-lean-rows-04-06-fin): a key
  of the `$props()` pattern read through the rest object is not a dependency, as a property of the
  machine (props.rest.contents, props.rest.reactive).

  `child_rest_hidden_deps` of sec-annex-d-lean-rows-04-06 compared the dependencies of two runs,
  and its proof unfolds step 2.a of sec-createrestprops. Here the child's effect runs on the
  machine (`runEff`, as a flush runs it) and then the parent's event handler writes the state
  variable behind the hidden key: the converse of Theorem W (`top_quiet`) shows that the handler
  does not schedule the child's effect, while a write of the state behind a key that the pattern
  does not destructure does (`child_rest_visible_reruns`, from Theorem D and Theorem W).

  * `child_rest_hidden_quiet`: a child effect `console.log(rest.k)` for a key `k` of the pattern
    has no dependency after its run, and no event handler of the parent schedules it;
  * `child_rest_mixed_quiet`: a child effect `console.log(rest.k, rest.j)`, with `k` hidden and `j`
    passed as `j={t}`, depends exactly on `t` after its run; an assignment of the parent to the
    variable `s` behind `k` (`s ≠ t`) does not schedule it;
  * `child_rest_visible_reruns`: in the state after the same run, an assignment to `t` that changes
    it does schedule it (props.rest.reactive), when that state is a state of the extended system.

  Clause references: sec-createrestprops, sec-props-runtime, sec-updatereaction, sec-get, sec-set,
  sec-markreactions, sec-state-variables, props.rest.contents, props.rest.reactive.
-/
import SvelteReactivity.Rows46FinQuiet

namespace SvelteReactivity.StateExt.Rows46Fin

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The body of the child's effect `console.log(rest.k)` (sec-createrestprops, sec-props-runtime). -/
def logRest1 (A : Attrs P) (hidden : List PKey) (k : PKey) : M P Unit :=
  M.bind (restGet (propsOf A) hidden k) (fun v => nativeLog [v])

/-- The body of the child's effect `console.log(rest.k, rest.j)` (sec-createrestprops). -/
def logRest2 (A : Attrs P) (hidden : List PKey) (k j : PKey) : M P Unit :=
  M.bind (restGet (propsOf A) hidden k) (fun v =>
    M.bind (restGet (propsOf A) hidden j) (fun w => nativeLog [v, w]))

/-- A list of dependencies whose signals are `[s]` holds only `s` (sec-adddependency). -/
theorem deps_of_sigs (l : List (Dep (SV P))) (s : Sig) (h : sigs l = [s]) : ∀ d ∈ l, d.sig = s := by
  intro d hd
  have : d.sig ∈ sigs l := List.mem_map.mpr ⟨d, hd, rfl⟩
  rw [h] at this
  simpa using this

/-- **A hidden key of the rest object is not a dependency, on the machine (props.rest.contents).**
  After a run of the child's effect `console.log(rest.k)`, for a key `k` that the pattern
  destructures (or a reserved key), the effect has no dependency: this is the content of the
  theorem, computed by Theorem D from the run (step 2.a of sec-createrestprops performs no Get). The
  second conjunct, that no event handler of the parent schedules it, then follows at once from
  `top_quiet_nodeps`. The state before the run is any state whose memory cell holds a memory, and
  the memory after the run is a hypothesis (`hm1`); `treach_child_rest_hidden_quiet` of
  Rows46FinReach derives both from Theorem F' for every state of `TReach`. -/
theorem child_rest_hidden_quiet (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (A : Attrs P) (hidden : List PKey) (key : PKey) (hkey : key ∈ hidden)
    (hge : g.eff e = react k (logRest1 A hidden key)) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (m : H P) (hm1 : (runEff g e st).src.val cell = .mem m)
    (body : M P Unit) :
    (runEff g e st).effDeps e = [] ∧
      (e ∈ (topRun g (top body) (runEff g e st)).sched → e ∈ (runEff g e st).sched) := by
  have hd : (runEff g e st).effDeps e = [] := by
    have := react_run_deps g hv e k _ hge st h hm
    have hb : logRest1 A hidden key (startRun k h) = .ret (.ok () { (startRun k h) with
        log := (startRun k h).log ++ ["console.log"] }) := by
      simp [logRest1, restGet, hkey, M.bind, M.pure, Prg.bind, nativeLog]
    rw [hb] at this
    simp only [Prg.exec, Prg.Act.tracked, List.map_nil, addSigs] at this
    exact List.map_eq_nil_iff.mp this
  exact ⟨hd, top_quiet_nodeps _ m hm1 body e hd⟩

/-- An assignment of a primitive to a state variable, outside any reaction, changes no source but
  the variable (sec-state-variables, sec-set, sec-createstateproxy step 1). -/
theorem setVar_changes_only (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (s : Nat) (raw : Bool) (p : P) (hrx : h.rx = none) (x : Nat)
    (hc : (setVar E s raw (.prim p) h).Changes eq x σ) : x = s := by
  have hcm := checkMutation_ok h s (Or.inl hrx)
  have hsv : setVar E s raw (.prim p) h = M.setS s (.js (.prim p)) h := by
    unfold setVar
    cases raw <;> simp [M.bind_eq, M.bind, hcm, Prg.bind, proxify, proxifyO, isStateProxy, kindOf, M.pure]
  rw [hsv] at hc
  simp only [M.setS, Prg.Changes] at hc
  split at hc
  · simp only [Prg.Changes] at hc
    rcases hc with ⟨rfl, _⟩ | hc
    · rfl
    · exact hc.elim
  · exact hc.elim

/-- **Only the visible key is a dependency, and a write behind the hidden key re-runs nothing
  (props.rest.contents, props.rest.reactive).** After a run of the child's effect
  `console.log(rest.k, rest.j)`, where the pattern destructures `k` (or `k` is reserved) and the
  parent passes `j={t}` without destructuring it, every dependency of the effect is the parent's
  variable `t`; an event handler of the parent that assigns a primitive to the variable `s` behind
  `k` (`s ≠ t`) does not schedule the effect. The memory after the run is a hypothesis (`hm1`);
  `treach_child_rest_mixed_quiet` of Rows46FinReach derives it for every state of `TReach`. -/
theorem child_rest_mixed_quiet (E : Env P) (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat)
    (k : RK) (A : Attrs P) (hidden : List PKey) (key key2 : PKey) (hkey : key ∈ hidden)
    (hkey2 : key2 ∉ hidden) (t : Nat) (ht : attrFind A key2 = some (.expr t))
    (hge : g.eff e = react k (logRest2 A hidden key key2)) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (m : H P) (hm1 : (runEff g e st).src.val cell = .mem m)
    (s : Nat) (hst : s ≠ t) (ht0 : t ≠ cell) (raw : Bool) (p : P) :
    (∀ d ∈ (runEff g e st).effDeps e, d.sig = .src t) ∧
      (e ∈ (topRun g (top (setVar E s raw (.prim p))) (runEff g e st)).sched → e ∈ (runEff g e st).sched) := by
  have hd : ∀ d ∈ (runEff g e st).effDeps e, d.sig = .src t := by
    have := react_run_deps g hv e k _ hge st h hm
    have hb : logRest2 A hidden key key2 (startRun k h) = .get t (fun v => .ret (.ok ()
        { (startRun k h) with log := (startRun k h).log ++ ["console.log"] })) := by
      simp [logRest2, restGet, hkey, hkey2, M.bind, M.pure, Prg.bind, nativeLog, propsOf, ht, argGet,
        getVar, M.getS, startRun]
    rw [hb] at this
    simp only [Prg.exec, Prg.Act.tracked, List.map_cons, List.map_nil, addSigs] at this
    exact deps_of_sigs _ _ (by simpa using this)
  refine ⟨hd, top_quiet _ m hm1 _ e (fun d hdm => ⟨t, hd d hdm, ht0, fun hc => ?_⟩)⟩
  exact hst (setVar_changes_only E _ _ _ s raw p rfl t hc).symm

/-- **A write behind a visible key re-runs the child (props.rest.reactive).** In the same state after
  the run, when it is a state of the extended system, the effect is live and not held, an event
  handler of the parent that assigns to `t` a primitive that [[Equals]] finds different from its
  value schedules the effect (Theorem D, `react_run_deps`, and Theorem W, `top_write_schedules`). -/
theorem child_rest_visible_reruns (E : Env P) (g : Graph (SV P)) (hv : g.variant = .spec)
    (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (he : e < g.nEff)
    (k : RK) (A : Attrs P) (hidden : List PKey) (key key2 : PKey) (hkey : key ∈ hidden)
    (hkey2 : key2 ∉ hidden) (t : Nat) (ht : attrFind A key2 = some (.expr t))
    (hge : g.eff e = react k (logRest2 A hidden key key2)) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hx : SReach g (runEff g e st)) (m : H P)
    (hm1 : (runEff g e st).src.val cell = .mem m) (htn : t < m.nsrc) (raw : Bool) (p : P)
    (hne : g.srcEquals t (.js (.prim p)) ((runEff g e st).src.val t) = false)
    (hun : (runEff g e st).src.val t = .unset → M.initOf m.inits t ≠ .js (.prim p))
    (hl : (runEff g e st).live e = true) (hh : e ∉ (runEff g e st).held) :
    e ∈ (topRun g (top (setVar E t raw (.prim p))) (runEff g e st)).sched := by
  have hd : Sig.src t ∈ sigs ((runEff g e st).effDeps e) := by
    have := react_run_deps g hv e k _ hge st h hm
    have hb : logRest2 A hidden key key2 (startRun k h) = .get t (fun v => .ret (.ok ()
        { (startRun k h) with log := (startRun k h).log ++ ["console.log"] })) := by
      simp [logRest2, restGet, hkey, hkey2, M.bind, M.pure, Prg.bind, nativeLog, propsOf, ht, argGet,
        getVar, M.getS, startRun]
    rw [hb] at this
    simp only [Prg.exec, Prg.Act.tracked, List.map_cons, List.map_nil, addSigs] at this
    rw [this]; simp
  have hd' : ∃ d ∈ (runEff g e st).effDeps e, d.sig = .src t := by
    unfold sigs at hd
    obtain ⟨d, hdm, hds⟩ := List.mem_map.mp hd
    exact ⟨d, hdm, hds⟩
  exact top_write_schedules hgr hrm hx hm1 _ t e he hl hh hd'
    (setVar_changes E g.srcEquals _ (endRun m) t p rfl htn hne hun raw)

end SvelteReactivity.StateExt.Rows46Fin
