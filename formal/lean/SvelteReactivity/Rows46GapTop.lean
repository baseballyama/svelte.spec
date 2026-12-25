/-
  Annex D.1, chapters 04 and 06 on the machine, second part (sec-annex-d-lean-rows-04-06-gaps):
  programs at the top level as steps of the machine, and the theorems of
  sec-annex-d-lean-rows-04-06 that were stated for one execution of a body, restated for the state
  of the machine that the program leaves.

  * `top_end`, `top_cell`: a program at the top level (an event handler, sec-reactivity-agent-state)
    leaves the values of its run in the sources, and the memory it ends with, with ActiveReaction
    null, in the memory cell (step 9 of sec-updatereaction, sec-set).
  * `top_nochange`: a program whose Sets all find their value equal ([[Equals]], step 1 of
    sec-internalset) and that leaves the memory as it found it leaves the state of the machine as
    it was, but for the cache of the deriveds: no source changes, no effect is scheduled
    (sec-markreactions).
  * `identity_same_machine` (props.read.reactive, reactivity.equality.object-identity): assigning to
    a `$state.raw` variable the object it holds, or to a `$state` variable the state proxy it holds,
    is such a program: in every state of the machine whose memory is idle, the state after it is
    the state before it. The value the variable holds is its value as the memory resolves it
    (`M.resolve`): the value the machine holds, or the initial value of a variable that no Set has
    written since CreateSource (sec-createsource), as for a variable that is never reassigned.
  * `IReach`, `ireach_inv`, `ireach_idle`: the states of `TReach` from an idle initial memory; the
    memory stays idle in every one of them, since every run of a reaction (`idle_runEff`) and every
    program at the top level (`top_idle`) ends with ActiveReaction null, and teardowns never write
    the memory cell (`idle_runTd`). `ireach_identity_same`: `identity_same_machine` in every such
    state; `treach_identity_same`: in every state that a program leaves from a state of `TReach`.

  Clause references: sec-reactivity-agent-state, sec-updatereaction, sec-set, sec-internalset,
  sec-markreactions, sec-state-variables, sec-createstateproxy, sec-createsource, sec-runteardown,
  props.read.reactive, reactivity.equality.object-identity.
-/
import SvelteReactivity.Rows46Props
import SvelteReactivity.Rows46Dev
import SvelteReactivity.Rows46Define

namespace SvelteReactivity.StateExt.Rows46Gap

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### A program at the top level as a step of the machine -/

/-- **The state after a program at the top level** (sec-reactivity-agent-state, step 9 of
  sec-updatereaction). From a state whose memory cell holds `h`, a program at the top level ends
  with the Set of the memory cell to the memory its body ends with (ActiveReaction null), after a
  state whose sources hold the values of the run of the body and whose teardowns are unchanged. -/
theorem top_end (g : Graph (SV P)) (body : M P Unit) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) :
    ∃ st', topRun g (top body) st =
        set g st' cell (.mem (endRun ((body (endRun h)).exec g.srcEquals st.src.val).1.mem)) ∧
      st'.src.val = ((body (endRun h)).exec g.srcEquals st.src.val).2.2 ∧ st'.td = st.td := by
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this]
  dsimp only
  obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g finish (body (endRun h))
    { st with ds := (get g st.src (.src cell) st.ds).1 }
  refine ⟨st', ?_, h2, h3⟩
  rw [h1]
  show topRun g (finish ((body (endRun h)).exec g.srcEquals st.src.val).1) st' = _
  generalize ((body (endRun h)).exec g.srcEquals st.src.val) = r
  obtain ⟨res, acts, σ1⟩ := r
  cases res <;> rfl

/-- **The memory cell and the sources after a program at the top level** (sec-set): when
  [[Equals]] of the memory cell finds a memory equal only to itself, the memory cell holds the
  memory that the body ends with, and every other source holds the value of the run of the body. -/
theorem top_cell (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (body : M P Unit) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) :
    (topRun g (top body) st).src.val cell =
        .mem (endRun ((body (endRun h)).exec g.srcEquals st.src.val).1.mem) ∧
      ∀ s, s ≠ cell → (topRun g (top body) st).src.val s =
        ((body (endRun h)).exec g.srcEquals st.src.val).2.2 s := by
  obtain ⟨st', h1, h2, _⟩ := top_end g body st h hm
  rw [h1, set_src_val_eq]
  constructor
  · split
    · rename_i he; exact hc _ _ he
    · simp
  · intro s hs
    split
    · rw [h2]
    · rw [fset_ne _ _ hs, h2]

/-- ActiveReaction null, Untracking false, no owned source (step 9 of sec-updatereaction). -/
theorem endRun_idem (h : H P) : endRun (endRun h) = endRun h := rfl

/-- The value of a source that the machine has written is the value the machine holds; one that it
  has not written holds its initial value (sec-createsource). -/
theorem resolve_written (h : H P) (s : Nat) (v : SV P) (hv : v ≠ .unset) : M.resolve h s v = v := by
  cases v <;> simp_all [M.resolve]

/-- [[Equals]] (StrictEquals) against the value of a source as the memory resolves it, split into
  the comparison of step 1 of sec-internalset with the value the machine holds (a value that the
  machine never wrote, `~unset~`, equals nothing) and the case of a source that the machine has
  never written, whose initial value is compared (sec-createsource). The value `v` is assumed equal
  to itself (it is not `NaN`). -/
theorem svEq_resolve_split (O : POracle P) (h : H P) (s : Nat) (σ : Nat → SV P) (v : SV P)
    (hrefl : svEq O v v = true) (hne : svEq O v (M.resolve h s (σ s)) = false) :
    svEq O v (σ s) = false ∧ (σ s = .unset → M.initOf h.inits s ≠ v) := by
  constructor
  · cases hv : σ s with
    | unset => cases v <;> rfl
    | _ => rw [hv] at hne; simpa [M.resolve] using hne
  · intro hu heq
    rw [hu] at hne
    simp only [M.resolve] at hne
    rw [heq, hrefl] at hne
    cases hne

/-- **Every program at the top level leaves an idle memory** (step 9 of sec-updatereaction): in the
  state it leaves, the memory cell holds a memory with ActiveReaction null, Untracking false and no
  owned source. -/
theorem top_idle (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (body : M P Unit) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) :
    ∃ m, (topRun g (top body) st).src.val cell = .mem m ∧ endRun m = m :=
  ⟨_, (top_cell g hc body st h hm).1, rfl⟩

/-! ### Programs that change nothing -/

section nochange
variable {g : Graph (SV P)}

/-- A program whose Sets change nothing, compiled at the top level, leaves the state as it was but
  for the cache of the deriveds (sec-set step 1, sec-get). -/
theorem topRun_nochange {α : Type} (fin : α → Eff (SV P)) :
    ∀ (p : Prg (SV P) α) (st : St (SV P)), (∀ x, ¬ p.Changes g.srcEquals x st.src.val) →
      ∃ ds, topRun g (p.toEff fin) st = topRun g (fin (p.exec g.srcEquals st.src.val).1) { st with ds := ds }
  | .ret a, st, _ => ⟨st.ds, rfl⟩
  | .get t k, st, hn => by
    obtain ⟨ds, h1⟩ := topRun_nochange fin (k (st.src.val t))
      { st with ds := (get g st.src (.src t) st.ds).1 } hn
    exact ⟨ds, h1⟩
  | .peek t k, st, hn => by
    obtain ⟨ds, h1⟩ := topRun_nochange fin (k (st.src.val t))
      { st with ds := (get g st.src (.src t) st.ds).1 } hn
    exact ⟨ds, h1⟩
  | .set t v k, st, hn => by
    have he : g.srcEquals t v (st.src.val t) = true := by
      cases hx : g.srcEquals t v (st.src.val t)
      · exact absurd (Or.inl ⟨rfl, hx⟩) (hn t)
      · rfl
    have hn' : ∀ x, ¬ k.Changes g.srcEquals x st.src.val := by
      intro x hx
      apply hn x
      right
      simp only [he, ite_true]
      exact hx
    obtain ⟨ds, h1⟩ := topRun_nochange fin k st hn'
    refine ⟨ds, ?_⟩
    simp only [Prg.toEff, topRun]
    rw [set_eq_self g st t v he, h1]
    simp only [Prg.exec, he, ite_true]

/-- **A program at the top level that changes nothing leaves the state as it was** (sec-set step 1,
  sec-markreactions). When every Set of its run finds its value equal and its body ends with the
  memory it started from, and [[Equals]] of the memory cell finds that memory equal to itself, the
  state after the program is the state before it, but for the cache of the deriveds: the values
  and versions of the sources, the schedule, the dependencies and the statuses of the effects are
  unchanged, so no effect re-runs. -/
theorem top_nochange (body : M P Unit) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h)
    (hrefl : g.srcEquals cell (.mem h) (.mem h) = true)
    (hnc : ∀ x, ¬ (body (endRun h)).Changes g.srcEquals x st.src.val)
    (hmem : endRun ((body (endRun h)).exec g.srcEquals st.src.val).1.mem = h) :
    ∃ ds, topRun g (top body) st = { st with ds := ds } := by
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this]
  dsimp only
  obtain ⟨ds, h1⟩ := topRun_nochange (g := g) finish (body (endRun h))
    { st with ds := (get g st.src (.src cell) st.ds).1 } hnc
  rw [h1]
  refine ⟨ds, ?_⟩
  have hrefl' : g.srcEquals cell (.mem (endRun ((body (endRun h)).exec g.srcEquals st.src.val).1.mem))
      (({ st with ds := ds } : St (SV P)).src.val cell) = true := by
    rw [hmem]; show g.srcEquals cell (.mem h) (st.src.val cell) = true; rw [hm]; exact hrefl
  show topRun g (finish ((body (endRun h)).exec g.srcEquals st.src.val).1) { st with ds := ds } = _
  revert hrefl'
  generalize ((body (endRun h)).exec g.srcEquals st.src.val) = r
  obtain ⟨res, acts, σ1⟩ := r
  intro hrefl'
  cases res with
  | ok a h' =>
    simp only [finish, topRun]
    exact set_eq_self g _ _ _ hrefl'
  | err x h' =>
    simp only [finish, topRun]
    exact set_eq_self g _ _ _ hrefl'

end nochange

/-! ### Assigning the same object, on the machine -/

/-- The run of an assignment of the value that a state variable holds, outside any reaction: no Set
  changes a source, and the memory is unchanged (sec-state-variables, sec-set step 1,
  sec-internalset step 1, sec-createstateproxy step 1). For `$state.raw` any object; for `$state` a
  state proxy, which CreateStateProxy returns as it is. The value the variable holds is its value as
  the memory resolves it: the value the machine holds, or the initial value of a variable that no
  Set has written (sec-createsource). -/
theorem setVar_same_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (s : Nat) (raw : Bool) (o : XJ P) (hrx : h.rx = none) (hEq : ∀ v w, eq s v w = svEq E.O v w)
    (hso : M.resolve h s (σ s) = .js o) (ho : ∀ p, o ≠ .prim p) (hraw : raw = true ∨ ∃ j, o = .prx j) :
    (∀ x, ¬ (setVar E s raw o h).Changes eq x σ) ∧ ((setVar E s raw o h).exec eq σ).1.mem = h := by
  have hcm := checkMutation_ok h s (Or.inl hrx)
  have hsv : setVar E s raw o h = M.setS s (.js o) h := by
    unfold setVar
    simp only [M.bind_eq, M.bind, hcm, Prg.bind]
    rcases hraw with hraw | ⟨j, rfl⟩
    · subst hraw; rfl
    · cases raw
      · simp [proxify, proxifyO, isStateProxy, M.pure, M.bind, Prg.bind]
      · rfl
  rw [hsv]
  by_cases hu : σ s = .unset
  · -- never written: its initial value is `o`, so InternalSet writes nothing
    have hr : M.resolve h s .unset = .js o := by rw [← hu]; exact hso
    simp only [M.setS, Prg.Changes, Prg.exec, hu, hr, and_self, not_true_eq_false, and_false, ite_false]
    exact ⟨fun x hx => hx, rfl⟩
  · have hjs : σ s = .js o := by rw [← resolve_written h s (σ s) hu]; exact hso
    have hself : eq s (.js o) (σ s) = true := by
      rw [hEq, hjs]
      cases o with
      | prim p => exact absurd rfl (ho p)
      | undef => rfl
      | ext a => simp [svEq, xjEq]
      | prx a => simp [svEq, xjEq]
      | ho a => simp [svEq, xjEq]
    simp only [M.setS, Prg.Changes, Prg.exec]
    constructor
    · intro x
      split <;> simp [Prg.Changes, hself]
    · split <;> simp [Prg.exec, Res.mem, hself]

/-- **Assigning the same object changes nothing, on the machine
  (reactivity.equality.object-identity, props.read.reactive).** In every state of the machine whose
  memory cell holds an idle memory (every state after a run or a program at the top level,
  `top_idle`; in particular every state of `TReach` but the initial ones), when the state variable
  `s` holds an object `o` and an event handler assigns `o` to it again (`$state.raw`, or `$state`
  with `o` a state proxy), the state of the machine after the handler is the state before it but
  for the cache of the deriveds: no source changes and no effect is scheduled, so no reaction of
  the parent or of a child that reads `s` through a prop re-runs. Stated over the states of the
  machine, not over one execution of the body. -/
theorem identity_same_machine (E : Env P) {g : Graph (SV P)}
    (hrefl : ∀ v, g.srcEquals cell (.mem v) (.mem v) = true) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hidle : endRun h = h) (s : Nat) (raw : Bool) (o : XJ P)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hso : M.resolve h s (st.src.val s) = .js o)
    (ho : ∀ p, o ≠ .prim p)
    (hraw : raw = true ∨ ∃ j, o = .prx j) :
    ∃ ds, topRun g (top (setVar E s raw o)) st = { st with ds := ds } := by
  obtain ⟨h1, h2⟩ := setVar_same_exec E g.srcEquals st.src.val (endRun h) s raw o rfl hEq hso ho hraw
  exact top_nochange (g := g) _ st h hm (hrefl h) h1 (by rw [h2, endRun_idem, hidle])

/-- **No effect re-runs (reactivity.equality.object-identity).** The same, for the schedule and the
  values: after the handler, the scheduled effects, the values and versions of the sources and the
  dependencies of every effect are those before it. -/
theorem identity_same_sched (E : Env P) {g : Graph (SV P)}
    (hrefl : ∀ v, g.srcEquals cell (.mem v) (.mem v) = true) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hidle : endRun h = h) (s : Nat) (raw : Bool) (o : XJ P)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hso : M.resolve h s (st.src.val s) = .js o)
    (ho : ∀ p, o ≠ .prim p)
    (hraw : raw = true ∨ ∃ j, o = .prx j) :
    (topRun g (top (setVar E s raw o)) st).sched = st.sched ∧
      (topRun g (top (setVar E s raw o)) st).src = st.src ∧
      (topRun g (top (setVar E s raw o)) st).effDeps = st.effDeps := by
  obtain ⟨ds, hds⟩ := identity_same_machine E hrefl st h hm hidle s raw o hEq hso ho hraw
  rw [hds]
  exact ⟨rfl, rfl, rfl⟩

/-- **The same in every state that programs reach after a first program.** In the state that any
  program at the top level leaves from a state of `TReach`, the memory `m` is idle (`top_idle`), so
  `identity_same_machine` applies to every later assignment of the object that the variable holds
  in that state. -/
theorem treach_identity_same {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hrefl : ∀ v, g.srcEquals cell (.mem v) (.mem v) = true) {st : St (SV P)}
    (hr : TReach E n0 g st) (b : M P Unit) (hb : FreshOp b) (hgd : Good E b) (m : H P)
    (hm1 : (topRun g (top b) st).src.val cell = .mem m) (s : Nat) (raw : Bool)
    (o : XJ P) (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w)
    (hso : M.resolve m s ((topRun g (top b) st).src.val s) = .js o) (ho : ∀ p, o ≠ .prim p)
    (hraw : raw = true ∨ ∃ j, o = .prx j) :
    TReach E n0 g (topRun g (top b) st) ∧
    ∃ ds, topRun g (top (setVar E s raw o)) (topRun g (top b) st) = { topRun g (top b) st with ds := ds } := by
  have hr1 : TReach E n0 g (topRun g (top b) st) := .top b hb hgd hr
  obtain ⟨⟨h0, hm0, _, _, _⟩, _⟩ := treach_inv hg hr
  obtain ⟨m', hm', hid⟩ := top_idle g hg.cell b st h0 hm0
  rw [hm1] at hm'; cases hm'
  exact ⟨hr1, identity_same_machine E hrefl _ m hm1 hid s raw o hEq hso ho hraw⟩

/-! ### The memory is idle in every reachable state -/

/-- The memory cell holds an idle memory: ActiveReaction null, Untracking false, no owned source
  (step 9 of sec-updatereaction). -/
def IdleCell (σ : Nat → SV P) : Prop := ∃ m, σ cell = .mem m ∧ endRun m = m

/-- The end of a run writes an idle memory to the memory cell (step 9 of sec-updatereaction, sec-set). -/
theorem idle_finish (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (σ : Nat → SV P) (m : H P) :
    IdleCell (if g.srcEquals cell (.mem (endRun m)) (σ cell) = true then σ
      else fset σ cell (.mem (endRun m))) := by
  split
  · rename_i he; exact ⟨endRun m, hc _ _ he, rfl⟩
  · exact ⟨endRun m, by simp, rfl⟩

/-- **Every run of a reaction leaves an idle memory** (steps 8 and 9 of sec-updatereaction): whether
  its body completes or throws, the run ends by writing the memory with ActiveReaction null to the
  memory cell. -/
theorem idle_runEff {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) (e : Nat)
    (st : St (SV P)) (h : CellOk E n0 st.src.val) : IdleCell (runEff g e st).src.val := by
  obtain ⟨k, body, hge, hb, hgd⟩ := hg.eff e
  obtain ⟨h0, hm, hw, hf, hn⟩ := h
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, _, _⟩ := execEff_toEff g e finish (body (startRun k h0)) [] []
    { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  generalize (body (startRun k h0)).exec g.srcEquals (runStart e st).src.val = r
  obtain ⟨res, acts, σ1⟩ := r
  cases res with
  | ok a h' =>
    simp only [finish, execEff]
    rw [setBy_src, set_src_val_eq]
    exact idle_finish g hg.cell _ h'
  | err x h' =>
    simp only [finish, execEff]
    rw [setBy_src, set_src_val_eq]
    exact idle_finish g hg.cell _ h'

/-- **A call of a teardown keeps the memory idle** (sec-runteardown): it writes only sources of the
  initial memory other than the memory cell. -/
theorem idle_runTd (n0 : Nat) (g : Graph (SV P)) :
    ∀ (p : Eff (SV P)) (st : St (SV P)), TdWrites n0 p → IdleCell st.src.val →
      IdleCell (runTd g p st).src.val
  | .done, _, _, h => h
  | .throw, _, _, h => h
  | .read s k, st, hp, h => idle_runTd n0 g (k _) st (hp _) h
  | .readU s k, st, hp, h => idle_runTd n0 g (k _) st (hp _) h
  | .write i v next, st, hp, h => by
    simp only [runTd]
    refine idle_runTd n0 g next _ hp.2 ?_
    obtain ⟨⟨hi0, _⟩, _⟩ := hp
    obtain ⟨m, hm, hid⟩ := h
    show IdleCell (set g st i v).src.val
    rw [set_src_val_eq]
    split
    · exact ⟨m, hm, hid⟩
    · have hic : cell ≠ i := by unfold cell; omega
      exact ⟨m, by rw [fset_ne _ _ hic]; exact hm, hid⟩

/-- The states of `TReach` whose initial memory is idle, as the memory is before any program runs
  (ActiveReaction null, Untracking false, no owned source; sec-reactivity-agent-state,
  sec-updatereaction): the same steps as `TReach` (sec-flush, sec-destroyeffect, sec-pauseeffect,
  sec-resumeeffect, sec-reactivity-agent-state). -/
inductive IReach (E : Env P) (n0 : Nat) (g : Graph (SV P)) : St (SV P) → Prop
  | init (vals : Nat → SV P) (h0 : H P) : vals cell = .mem h0 → WF E h0 → Fresh h0 vals →
      n0 ≤ h0.nsrc → endRun h0 = h0 → IReach E n0 g (init g vals)
  | get {st : St (SV P)} (s : Sig) : IReach E n0 g st →
      IReach E n0 g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St (SV P)} (n : Nat) : IReach E n0 g st → flush g n st = .ok st' → IReach E n0 g st'
  | flushDepth {st st' : St (SV P)} (n : Nat) : IReach E n0 g st → flush g n st = .depthExceeded st' →
      IReach E n0 g st'
  | flushError {st st' : St (SV P)} (n : Nat) : IReach E n0 g st → flush g n st = .error st' →
      IReach E n0 g st'
  | destroy {st : St (SV P)} (e : Nat) : IReach E n0 g st → IReach E n0 g (destroyTop g e st)
  | createTop {st : St (SV P)} (e : Nat) : IReach E n0 g st → IReach E n0 g (createTop g e st)
  | pause {st : St (SV P)} (e : Nat) : IReach E n0 g st → IReach E n0 g (pause g e st)
  | resume {st : St (SV P)} (e : Nat) : IReach E n0 g st → IReach E n0 g (resume g e st)
  | suspend {st : St (SV P)} (e : Nat) : IReach E n0 g st → IReach E n0 g (suspend g e st)
  | resumeOwned {st : St (SV P)} (e : Nat) : IReach E n0 g st → IReach E n0 g (resumeOwned g e st)
  | top {st : St (SV P)} (body : M P Unit) : FreshOp body → Good E body → IReach E n0 g st →
      IReach E n0 g (topRun g (top body) st)

/-- Every state of `IReach` is a state of `TReach`, so every theorem of `TReach` applies to it. -/
theorem ireach_treach {E : Env P} {n0 : Nat} {g : Graph (SV P)} {st : St (SV P)} (h : IReach E n0 g st) :
    TReach E n0 g st := by
  induction h with
  | init vals h0 hv hw hf hn _ => exact .init vals h0 hv hw hf hn
  | get s _ ih => exact .get s ih
  | flushOk n _ hf ih => exact .flushOk n ih hf
  | flushDepth n _ hf ih => exact .flushDepth n ih hf
  | flushError n _ hf ih => exact .flushError n ih hf
  | destroy e _ ih => exact .destroy e ih
  | createTop e _ ih => exact .createTop e ih
  | pause e _ ih => exact .pause e ih
  | resume e _ ih => exact .resume e ih
  | suspend e _ ih => exact .suspend e ih
  | resumeOwned e _ ih => exact .resumeOwned e ih
  | top body hb hgd _ ih => exact .top body hb hgd ih

/-- **The memory stays idle (an invariant of the reachable states).** In every state of `IReach`,
  the memory cell holds a well-formed, fresh memory (Theorem F') that is idle: ActiveReaction null,
  Untracking false, no owned source. Every run of a reaction (`idle_runEff`, also inside flushes,
  destructions and resumptions) and every program at the top level (`top_idle`) ends with such a
  memory, and teardowns never write the memory cell (`idle_runTd`) (step 9 of sec-updatereaction,
  sec-runteardown). -/
theorem ireach_inv {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) {st : St (SV P)}
    (h : IReach E n0 g st) :
    SrcOkT (fun σ => CellOk E n0 σ ∧ IdleCell σ) (TdWrites n0) st := by
  have hT : ∀ e deps p, g.teardown e deps = some p → TdWrites n0 p := hg.teardown
  have hR : ∀ e st, SrcOkT (fun σ => CellOk E n0 σ ∧ IdleCell σ) (TdWrites n0) st →
      CellOk E n0 (runEff g e st).src.val ∧ IdleCell (runEff g e st).src.val :=
    fun e st h => ⟨cellOk_runEff E n0 g hg e st h.1.1, idle_runEff hg e st h.1.1⟩
  have hD : ∀ p (st : St (SV P)), TdWrites n0 p → (CellOk E n0 st.src.val ∧ IdleCell st.src.val) →
      CellOk E n0 (runTd g p st).src.val ∧ IdleCell (runTd g p st).src.val :=
    fun p st hp h => ⟨cellOk_runTd E n0 g p st hp h.1, idle_runTd n0 g p st hp h.2⟩
  induction h with
  | init vals h0 hv hw hf hn hid =>
    exact ⟨⟨⟨h0, hv, hw, hf, hn⟩, ⟨h0, hv, hid⟩⟩, fun e p hp => by simp [init] at hp⟩
  | get s _ ih => exact ih.congr rfl rfl
  | flushOk n _ hf ih => exact TD.ok_flushOk g hT hR hD n _ _ ih hf
  | flushDepth n _ hf ih => exact TD.ok_flushDepth g hT hR hD n _ _ ih hf
  | flushError n _ hf ih => exact TD.ok_flushError g hT hR hD n _ _ ih hf
  | destroy e _ ih => exact TD.ok_destroyTop g hD e _ ih
  | createTop e _ ih => exact TD.ok_createTop g e _ ih
  | pause e _ ih => exact TD.ok_pause g e _ ih
  | resume e _ ih => exact TD.ok_resume g e _ ih
  | suspend e _ ih => exact TD.ok_suspend g hD e _ ih
  | resumeOwned e _ ih => exact TD.ok_resumeOwned g hT hR hD e _ ih
  | top body hb hgd _ ih =>
    obtain ⟨⟨hok, _⟩, htd⟩ := ih
    have hc := cellOk_top E n0 g hg.cell body hb hgd _ ⟨hok, htd⟩
    obtain ⟨h0, hm0, _, _, _⟩ := hok
    exact ⟨⟨hc.1, top_idle g hg.cell body _ h0 hm0⟩, hc.2⟩

/-- In every state of `IReach`, the memory cell holds an idle memory. -/
theorem ireach_idle {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) {st : St (SV P)}
    (hr : IReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) : endRun h = h := by
  obtain ⟨⟨_, m, hm', hid⟩, _⟩ := ireach_inv hg hr
  rw [hm] at hm'; cases hm'; exact hid

/-- **Assigning the same object changes nothing, in every reachable state
  (reactivity.equality.object-identity, props.read.reactive).** In every state of `IReach`, an event
  handler that assigns to a state variable the object it holds (`$state.raw`), or the state proxy
  it holds (`$state`), as the memory resolves it, leaves the state as it was but for the cache of
  the deriveds: no source changes and no effect is scheduled, so neither the parent nor a child
  that reads the variable through a prop re-runs. -/
theorem ireach_identity_same {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hrefl : ∀ v, g.srcEquals cell (.mem v) (.mem v) = true) {st : St (SV P)} (hr : IReach E n0 g st)
    {h : H P} (hm : st.src.val cell = .mem h) (s : Nat) (raw : Bool) (o : XJ P)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hso : M.resolve h s (st.src.val s) = .js o)
    (ho : ∀ p, o ≠ .prim p) (hraw : raw = true ∨ ∃ j, o = .prx j) :
    ∃ ds, topRun g (top (setVar E s raw o)) st = { st with ds := ds } :=
  identity_same_machine E hrefl st h hm (ireach_idle hg hr hm) s raw o hEq hso ho hraw

end SvelteReactivity.StateExt.Rows46Gap
