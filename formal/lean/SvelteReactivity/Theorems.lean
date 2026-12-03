/-
  Annex D.1: main theorems. Every theorem is stated for an acyclic graph, the algorithms of
  the specification (`g.variant = .spec`), and the states reachable from an initial state by
  Set, Get, Flush (completed, stopped by the round limit, or ended by an exception that no error
  boundary handles), the creation and destruction of top-level effects, pausing and resumption of
  effects, and the suspension and resumption of owned effects (`Reachable`). Theorems A'', E', G,
  H', H'' and D'''' involve the effects `St.held` that a dropped batch left (a flush stopped by the
  round limit or ended by an exception that no error boundary handled) and that no round has
  visited since, which reactivity.inv.no-lost-updates also leaves out
  (reactivity.error.effect-no-boundary-ends-flush). Theorems H, H' and H'' also leave out the
  effects `St.failed` whose last run threw, which is broader than the exclusions of
  reactivity.inv.no-lost-updates (Annex D.1). Every theorem that assumes `g.Std` assumes that
  [[Equals]] of every derived relates only identical values, which StrictEquals does not (`+0` and
  `-0`): it covers no `$derived` over JavaScript values whose function can give both zeros.
-/
import SvelteReactivity.RoundProofs

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V] {g : Graph V}

/-- **Theorem A (consistency, glitch-freedom).** In every reachable state, the cached
  value of every clean derived is its function evaluated on the current values of the
  signals (reactivity.derived.glitch-free, reactivity.derived.memo). -/
theorem consistency (hg : g.Acyclic) (hrm : g.Std) {st : St V} (hr : Reachable g st)
    (x : Nat) (hc : st.ds.status x = .clean) :
    st.ds.val x = some ((g.fn x).eval (trueVal g st.src)) := by
  rw [← trueDer_eq g hg]
  have hgood := (reachable_inv g hg hrm hr).1
  exact hgood.ok_val hg x (hgood.clean x hc)

/-- **Theorem A' (recorded dependencies are current).** Every dependency recorded by a
  clean derived still has its recorded version and value, and the cached value is the
  function evaluated on those recorded values. -/
theorem consistency_deps (hg : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (x : Nat) (hc : st.ds.status x = .clean) :
    (∀ d ∈ st.ds.deps x, curVer st.src st.ds d.sig = d.ver ∧ trueVal g st.src d.sig = d.val) ∧
    st.ds.val x = some ((g.fn x).eval (oracle (st.ds.deps x))) := by
  have hgood := (reachable_inv g hg hrm hr).1
  obtain ⟨hsome, hver, hok⟩ := (hgood.clean x hc).parts
  refine ⟨fun d hd => ?_, ?_⟩
  · refine ⟨hver d hd, ?_⟩
    rw [← hgood.ghost x d hd (hver d hd)]
    cases hs : d.sig with
    | src i => rfl
    | der j => simp [curVal, trueVal, hgood.ok_val hg j (hok d hd j hs)]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    rw [hv, (hgood.trace x v hv).1]

/-- **Theorem A'' (after Flush).** When a flush completes, nothing is scheduled, every effect
  that exists, is not inert and was not dropped by an earlier flush (`held`) is clean, and every clean derived is consistent (batch.flushsync.applies). -/
theorem flush_consistent (hg : g.Acyclic) (hrm : g.Std) {st st' : St V}
    (hr : Reachable g st) (n : Nat) (hf : flush g n st = .ok st') :
    st'.sched = [] ∧ (∀ e, st'.live e = true → e ∉ st'.held → st'.effStatus e = .clean) ∧
    ∀ x, st'.ds.status x = .clean → st'.ds.val x = some ((g.fn x).eval (trueVal g st'.src)) := by
  have hinv := reachable_inv g hg hrm (.flushOk n hr hf)
  have hs := (flush_ok_props g (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    n st st' trivial hf).2.1
  refine ⟨hs, fun e hl hh => ?_, consistency hg hrm (.flushOk n hr hf)⟩
  by_cases h : st'.effStatus e = .clean
  · exact h
  · rcases (hinv.2.2.1 e h hl).2 with h' | h'
    · rw [hs] at h'; simp at h'
    · exact absurd h' hh

/-- **Theorem B (memoization).** Get of a clean derived leaves the state unchanged (so its
  function is not run: its run counter is unchanged) and returns a value equal to
  recomputing the function on the current values (reactivity.derived.memo). -/
theorem memo (hg : g.Acyclic) (hrm : g.Std) {st : St V} (hr : Reachable g st)
    (x : Nat) (hc : st.ds.status x = .clean) :
    get g st.src (.der x) st.ds = (st.ds, (g.fn x).eval (trueVal g st.src)) := by
  rw [← trueDer_eq g hg]
  exact get_clean g hg (reachable_inv g hg hrm hr).1 x hc

/-- **Theorem B' (pull).** Get of any signal returns its current value, even right after a
  Set and before any flush (reactivity.derived.pull, reactivity.source.read-after-write). -/
theorem pull (hg : g.Acyclic) (hrm : g.Std) {st : St V} (hr : Reachable g st)
    (s : Sig) : (get g st.src s st.ds).2 = trueVal g st.src s :=
  have hinv := reachable_inv g hg hrm hr
  get_val g hg hrm hinv.1 hinv.2.1 s

/-- **Theorem B'' (each derived evaluated at most once per Get).** Whatever the number of
  paths to a derived (for example a diamond), one Get runs its function at most once
  (reactivity.derived.glitch-free). -/
theorem at_most_once_per_get (hg : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (s : Sig) (x : Nat) : (get g st.src s st.ds).1.runs x ≤ st.ds.runs x + 1 :=
  have hinv := reachable_inv g hg hrm hr
  get_runs_le g hg hrm hinv.1 hinv.2.1 s x

/-- **Theorem C (equal writes are not changes).** A Set whose value is equal to the
  current value changes nothing: no version, no status, no schedule
  (reactivity.equality.strict). -/
theorem set_equal (st : St V) (i : Nat) (v : V) (h : g.srcEquals i v (st.src.val i) = true) :
    set g st i v = st ∧ (set g st i v).sched = st.sched :=
  ⟨set_eq_self g st i v h, by rw [set_eq_self g st i v h]⟩

/-- **Theorem D (one run per effect per step).** For effects that are all top-level effects (so
  that no run creates or destroys an effect), one step of a flush (a traversal of a batch, step 5
  of sec-processbatch, followed, if the traversal scheduled nothing in the batch, by the end of the
  batch) runs the effects that are not user effects, in tree order, then the user effects, in tree
  order, each at most once (sec-traverseeffecttree, sec-runusereffects). -/
theorem round_at_most_once (hg : g.Acyclic) (hrm : g.Std) (hf : g.Flat) {st : St V}
    (hr : Reachable g st) :
    ∃ L1 L2 : List Nat, L1.Sublist (travList g) ∧ L2.Sublist (userList g) ∧
      (step g st).log = st.log ++ L1 ++ L2 :=
  (step_flat g hg hrm hf st (reachable_inv g hg hrm hr)).1

/-- **Theorem D' (termination without writes).** For top-level effects only, if no effect and
  no teardown writes a source, Flush completes within any round limit of at least one round,
  and each effect runs at most once during the whole flush, the effects that are not user
  effects first, in tree order. -/
theorem flush_terminates_no_writes (hg : g.Acyclic) (hrm : g.Std) (hf : g.Flat)
    (hw : ∀ e, (g.eff e).NoWrite) (htd : g.TdNoWrite) {st : St V} (hr : Reachable g st) (n : Nat) :
    ∃ st', flush g (n + 1) st = .ok st' ∧ ∃ L1 L2 : List Nat, L1.Sublist (travList g) ∧
      L2.Sublist (userList g) ∧ st'.log = st.log ++ L1 ++ L2 := by
  let st0 : St V := { st with flushing := true, tview := st.prev, mid := false, exc := false }
  have hinv : InvR g st0 st.held :=
    InvR.of_eq g (reachable_inv g hg hrm hr) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hok : TdOK g st0 := (reachable_life g hr).2
  obtain ⟨⟨L1, L2, h1, h2, hlog⟩, hs⟩ := step_flat g hg hrm hf st0 hinv
  unfold flush
  by_cases h : st.sched = []
  · refine ⟨{ st0 with flushing := false, prev := fun _ => none }, ?_, [], [],
      List.nil_sublist _, List.nil_sublist _, by simp; rfl⟩
    have hl : flushLoop g (n + 1) st0 = .ok st0 := by
      rw [flushLoop.eq_2, ite_eq_left ⟨h, rfl⟩]
    show (match flushLoop g (n + 1) st0 with
      | .ok st' => Outcome.ok { st' with flushing := false, prev := fun _ => none }
      | .depthExceeded st' => _
      | .error st' => _) = _
    rw [hl]
  · obtain ⟨hs1, hs2, _, hs4⟩ := hs hw htd hok rfl
    refine ⟨{ step g st0 with flushing := false, prev := fun _ => none }, ?_, L1, L2, h1, h2, hlog⟩
    have hl : flushLoop g (n + 1) st0 = .ok (step g st0) := by
      rw [flushLoop.eq_2, ite_eq_right (fun hh => h hh.1)]
      dsimp only
      rw [ite_eq_right (by simp [hs4])]
      cases n with
      | zero => rw [flushLoop.eq_1, ite_eq_left ⟨hs1, hs2⟩]
      | succ m => rw [flushLoop.eq_2, ite_eq_left ⟨hs1, hs2⟩]
    show (match flushLoop g (n + 1) st0 with
      | .ok st' => Outcome.ok { st' with flushing := false, prev := fun _ => none }
      | .depthExceeded st' => _
      | .error st' => _) = _
    rw [hl]

/-- The batches of a flush end with nothing scheduled, with the round limit, or with an exception
  that no error boundary handles (step 3 of sec-flushbatch, batch.depth-exceeded,
  reactivity.error.effect-no-boundary). -/
theorem flushLoop_terminates (n : Nat) (st : St V) :
    (∃ st', flushLoop g n st = .ok st' ∧ st'.sched = []) ∨
    (∃ st', flushLoop g n st = .depthExceeded st') ∨ ∃ st', flushLoop g n st = .error st' := by
  induction n generalizing st with
  | zero =>
    by_cases h : st.sched = [] ∧ st.mid = false
    · exact Or.inl ⟨st, by rw [flushLoop.eq_1, ite_eq_left h], h.1⟩
    · exact Or.inr (Or.inl ⟨st, by rw [flushLoop.eq_1, ite_eq_right h]⟩)
  | succ n ih =>
    by_cases h : st.sched = [] ∧ st.mid = false
    · exact Or.inl ⟨st, by rw [flushLoop.eq_2, ite_eq_left h], h.1⟩
    · rw [flushLoop.eq_2, ite_eq_right h]
      dsimp only
      split
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact ih _

/-- **Theorem D''' (a dropped batch is not run).** When the round limit stops a flush, or an
  exception that no error boundary handles ends it, the batch is dropped: nothing is scheduled afterwards (step 3.b of sec-flushbatch); and a flush
  with nothing scheduled runs no effect and changes nothing but the teardown view
  (batch.flushsync.idle). So the effects of the dropped batch do not run in a later flush that
  has nothing new to flush (reactivity.error.effect-no-boundary-ends-flush). It holds for every
  state. -/
theorem flush_dropped (n : Nat) (st st' : St V) :
    (flush g n st = .depthExceeded st' → st'.sched = []) ∧
    (flush g n st = .error st' → st'.sched = []) ∧
    (st.sched = [] →
      flush g n st = .ok { st with flushing := false, tview := st.prev, mid := false, exc := false, prev := fun _ => none }) := by
  refine ⟨fun hf => ?_, fun hf => ?_, fun hs => ?_⟩
  · unfold flush at hf
    split at hf
    · cases hf
    · cases hf; rfl
    · cases hf
  · unfold flush at hf
    split at hf
    · cases hf
    · cases hf
    · cases hf; rfl
  · unfold flush
    cases n <;> simp [flushLoop, hs]

/-- A flush that has something to flush visits every effect, also those that an earlier flush
  dropped (stopped by the round limit, or ended by an exception): if it completes, no effect is
  left out of Theorems A'' and H' for being `held` (`held` is empty). It holds for every
  state. -/
theorem flush_clears_held (n : Nat) (st st' : St V) (hs : st.sched ≠ []) (hf : flush g n st = .ok st') :
    st'.held = [] := by
  unfold flush at hf
  cases n with
  | zero => simp [flushLoop, hs] at hf
  | succ n =>
    generalize hst0 : ({ st with flushing := true, tview := st.prev, mid := false, exc := false } : St V) = st0
      at hf
    have hs0 : st0.sched ≠ [] := by rw [← hst0]; exact hs
    have h1 : flushLoop g (n + 1) st0 =
        if (step g st0).exc = true then .error (step g st0) else flushLoop g n (step g st0) := by
      rw [flushLoop.eq_2, ite_eq_right (fun hh => hs0 hh.1)]
    by_cases hx : (step g st0).exc = true
    · rw [h1, ite_eq_left hx] at hf; simp at hf
    rw [h1, ite_eq_right hx] at hf
    generalize hl : flushLoop g n (step g st0) = o at hf
    cases o with
    | ok s =>
      cases hf
      have hstep : ∀ s : St V, ((step g s).exc = true ∨ (step g s).mid = true ∨ (step g s).held = []) := by
        intro s
        show ((if (pass g s).exc = true then pass g s else
            if (pass g s).again = true then { pass g s with mid := true } else commit g (pass g s)).exc = true ∨
          (if (pass g s).exc = true then pass g s else
            if (pass g s).again = true then { pass g s with mid := true } else commit g (pass g s)).mid = true ∨
          (if (pass g s).exc = true then pass g s else
            if (pass g s).again = true then { pass g s with mid := true } else commit g (pass g s)).held = [])
        by_cases hpx : (pass g s).exc = true
        · rw [ite_eq_left hpx]; exact Or.inl hpx
        · rw [ite_eq_right hpx]
          cases (pass g s).again
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
      obtain ⟨a, _, c, d⟩ := flushLoop_ok_props g
        (fun s : St V => s.exc = true ∨ s.mid = true ∨ s.held = [])
        (fun s _ => hstep s) n _ s (hstep _) (by simpa using hx) hl
      rcases a with a | a | a
      · rw [d] at a; cases a
      · rw [c] at a; cases a
      · exact a
    | depthExceeded s => cases hf
    | error s => cases hf

/-- **Theorem D'' (Flush terminates).** Flush always terminates, with the round limit:
  it completes with nothing scheduled, stops with `effect_update_depth_exceeded`
  (batch.depth-exceeded), or ends with an exception of an effect that no error boundary handled
  (reactivity.error.effect-no-boundary). -/
theorem flush_terminates (n : Nat) (st : St V) :
    (∃ st', flush g n st = .ok st' ∧ st'.sched = []) ∨ (∃ st', flush g n st = .depthExceeded st') ∨
    ∃ st', flush g n st = .error st' := by
  unfold flush
  rcases flushLoop_terminates (g := g) n
      { st with flushing := true, tview := st.prev, mid := false, exc := false } with
    ⟨st', h1, h2⟩ | ⟨st', h1⟩ | ⟨st', h1⟩
  · rw [h1]; exact Or.inl ⟨_, rfl, h2⟩
  · rw [h1]; exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rw [h1]; exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- **Theorem E (dirtiness propagation, deriveds).** After a Set that changes the value of a
  source, every derived that transitively depends on it is not clean, and every connected
  derived that depends on it directly is dirty (sec-markreactions). -/
theorem propagation_deriveds (hg : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true) :
    (∀ k, DependsOn st.ds (.src i) k → (set g st i v).ds.status k ≠ .clean) ∧
    (∀ k, st.ds.conn k = true → ∀ d ∈ st.ds.deps k, d.sig = .src i →
      (set g st i v).ds.status k = .dirty) :=
  have hinv := reachable_inv g hg hrm hr
  ⟨fun k hk => set_marks_deriveds g hinv.1 hinv.2.1 i v hv k hk,
   fun k hk d hd hs => set_marks_direct g hinv.2.1 i v hv k hk d hd hs⟩

/-- **Theorem E' (dirtiness propagation, effects).** After a Set that changes the value of a
  source, every effect that exists, is not inert and depends on it, directly or through
  deriveds, is not clean and is scheduled (sec-markreactions, sec-scheduleeffect), unless an
  earlier flush dropped it (`held`): such an effect that is `dirty` is not scheduled again by
  MarkReactions (step 1.d). -/
theorem propagation_effects (hg : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true) (e : Nat) (he : e < g.nEff)
    (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src i) e) :
    (set g st i v).effStatus e ≠ .clean ∧ e ∈ (set g st i v).sched :=
  have hinv := reachable_inv g hg hrm hr
  set_schedules_effects g hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1 i v hv e he hl hd hh

/-- **Theorem E'' (exactness of propagation).** A Set reaches nothing else: a derived that
  does not depend on the source through the dependencies of its last run keeps its status,
  and an effect that does not depend on it keeps its status and is not scheduled
  (reactivity.get.dynamic, reactivity.derived.memo). Holds for every state. It follows from the
  closed form of MarkReactions (`mark`), which follows only the elements of a [[Reactions]] list
  that have recorded the signal; that the reachable states have no other elements is not proved,
  so this theorem does not exclude stale [[Reactions]] entries. -/
theorem propagation_exact (st : St V) (i : Nat) (v : V) :
    (∀ k, ¬ DependsOn st.ds (.src i) k → (set g st i v).ds.status k = st.ds.status k) ∧
    (∀ e, ¬ EffDependsOn st (.src i) e →
      (set g st i v).effStatus e = st.effStatus e ∧ (e ∈ (set g st i v).sched → e ∈ st.sched)) :=
  ⟨fun k hk => set_keeps_deriveds g i v k hk, fun e he => set_keeps_effects g i v e he⟩

/-- **Theorem G (no lost effects).** In every reachable state, an effect that exists, is not
  inert and is not clean is scheduled, so it is visited by the next flush
  (batch.flushsync.applies, batch.cascade), or was dropped by an earlier flush (stopped by the
  round limit or ended by an exception that no error boundary handled) and has not been visited
  since (`held`): it runs when it is next scheduled or when a
  flush that has something to flush visits it (reactivity.error.effect-no-boundary-ends-flush). -/
theorem dirty_scheduled (hg : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (e : Nat) (hl : st.live e = true) (he : st.effStatus e ≠ .clean) :
    e ∈ st.sched ∨ e ∈ st.held :=
  ((reachable_inv g hg hrm hr).2.2.1 e he hl).2

/-- **Theorem F (new version on change).** A Set that changes the value gives the source a
  version different from every version recorded by any derived, so a change followed by
  a change back still invalidates its dependents (reactivity.version.new-on-change). -/
theorem new_version (hg : g.Acyclic) (hrm : g.Std) {st : St V} (hr : Reachable g st)
    (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true) :
    st.src.ver i < (set g st i v).src.ver i ∧ ∀ x, ∀ d ∈ st.ds.deps x, d.ver ≠ (set g st i v).src.ver i := by
  obtain ⟨_, h2, h3⟩ := set_new_version g (reachable_inv g hg hrm hr).1 i v hv
  exact ⟨h2, fun x d hd => Nat.ne_of_lt (h3 x d hd)⟩

/-- In every reachable state, a clean effect that exists, whose last run did not throw
  (`failed`), and is not a suspended effect left with no dependencies by its suspension, has
  run, and each dependency that its last run recorded is
  current, and its dependencies are those of a replay of its program with the current values, up
  to its first write or untracked read (sec-reactivity-invariant-no-lost-updates). -/
theorem clean_effect_current (hgr : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (e : Nat) (he : e < g.nEff) (hd : st.dead e = false)
    (hs : st.susp e = false ∨ st.effDeps e ≠ []) (hc : st.effStatus e = .clean) (hfl : e ∉ st.failed) :
    st.effRan e = true ∧ (∀ d ∈ st.effDeps e,
      curVer st.src st.ds d.sig = d.ver ∧ d.val = trueVal g st.src d.sig) ∧
    (∀ s ∈ (g.eff e).pre (trueVal g st.src), lookup (st.effDeps e) s = some (trueVal g st.src s)) ∧
    ((g.eff e).reachesWrite (trueVal g st.src) = false →
      ∀ d ∈ st.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st.src)) := by
  obtain ⟨hg, _, _, hef, _⟩ := reachable_inv g hgr hrm hr
  obtain ⟨hran, hdeps⟩ := hef.clean e he hd hc hfl
  have hval : ∀ d ∈ st.effDeps e, d.val = trueVal g st.src d.sig := by
    intro d hd'
    have hv := hef.ghost e d hd' (hdeps d hd').1
    rw [← hv]
    cases hs' : d.sig with
    | src i => rfl
    | der j =>
      have := hg.ok_val hgr j ((hdeps d hd').2 j hs')
      simp [curVal, trueVal, this]
  have hlk : ∀ s v, lookup (st.effDeps e) s = some v → v = trueVal g st.src s := by
    intro s v h
    obtain ⟨d, hd', hds, hdv⟩ := lookup_mem h
    rw [← hdv, hval d hd', hds]
  have hpre := Eff.pre_congr (oracle (st.effDeps e)) (trueVal g st.src) (g.eff e) (fun s hs' => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hef.trace e hd hs hran s hs')
    simp only [oracle, hv, Option.getD_some]
    exact hlk s v hv)
  refine ⟨hran, fun d hd' => ⟨(hdeps d hd').1, hval d hd'⟩, fun s hs' => ?_, fun hw d hd' => ?_⟩
  · rw [← hpre.1] at hs'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hef.trace e hd hs hran s hs')
    rw [hv, hlk s v hv]
  · rw [← hpre.1]
    rw [← hpre.2] at hw
    exact hef.exact e hd hs hran hw d hd'

/-- **Theorem H (clean effects saw the current values).** In every reachable state, a clean
  effect that exists, whose last run did not throw (`failed`: such an effect can have read a value
  that is no longer current, see Annex D.1), and is not a suspended effect that has not run since its suspension (which
  left it with no dependencies, step 1.e of sec-suspendownedeffects), has run; every dependency that its last run recorded
  still has the version the run read, and the value the run read is the current value (the
  meaning) of the signal; and the run recorded exactly the reads of its program up to its first
  write or untracked read: a replay of the program in which every read is answered by the current
  value reads, up to its first write or untracked read, only signals that the run recorded, with
  the value it recorded, and if the replay reaches neither, the run recorded nothing else. -/
theorem clean_effects_current (hg : g.Acyclic) (hrm : g.Std) {st : St V}
    (hr : Reachable g st) (e : Nat) (he : e < g.nEff) (hd : st.dead e = false)
    (hs : st.susp e = false ∨ st.effDeps e ≠ []) (hc : st.effStatus e = .clean) (hfl : e ∉ st.failed) :
    st.effRan e = true ∧ (∀ d ∈ st.effDeps e,
      curVer st.src st.ds d.sig = d.ver ∧ d.val = trueVal g st.src d.sig) ∧
    (∀ s ∈ (g.eff e).pre (trueVal g st.src), lookup (st.effDeps e) s = some (trueVal g st.src s)) ∧
    ((g.eff e).reachesWrite (trueVal g st.src) = false →
      ∀ d ∈ st.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st.src)) :=
  clean_effect_current hg hrm hr e he hd hs hc hfl

/-- **Theorem H' (no lost updates).** When a flush completes, every effect that exists, is not
  inert, was not dropped by an earlier flush (`held`), whose last run did not throw (`failed`),
  and is not a suspended effect that has not run since its suspension, is clean and has run; for every signal that its last run read, the
  value it read is the current value of the signal, which Get returns; and a run of the effect
  now, whose reads Get the current values, would read up to its first write or untracked read
  the same signals with the same values as its last run did: each of them was recorded by the
  last run with its current value, and if that run of the effect reaches neither, the last run
  read nothing else
  (reactivity.inv.no-lost-updates, batch.inv.flush-completeness). -/
theorem no_lost_updates (hg : g.Acyclic) (hrm : g.Std) {st st' : St V}
    (hr : Reachable g st) (n : Nat) (hf : flush g n st = .ok st') (e : Nat) (he : e < g.nEff)
    (hl : st'.live e = true) (hh : e ∉ st'.held) (hs : st'.susp e = false ∨ st'.effDeps e ≠ [])
    (hfl : e ∉ st'.failed) :
    st'.effStatus e = .clean ∧ st'.effRan e = true ∧
    (∀ d ∈ st'.effDeps e,
      curVer st'.src st'.ds d.sig = d.ver ∧ d.val = trueVal g st'.src d.sig ∧
      (get g st'.src d.sig st'.ds).2 = d.val) ∧
    (∀ s ∈ (g.eff e).pre (trueVal g st'.src),
      lookup (st'.effDeps e) s = some (trueVal g st'.src s) ∧
      (get g st'.src s st'.ds).2 = trueVal g st'.src s) ∧
    ((g.eff e).reachesWrite (trueVal g st'.src) = false →
      ∀ d ∈ st'.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st'.src)) := by
  have hr' : Reachable g st' := .flushOk n hr hf
  have hc := (flush_consistent hg hrm hr n hf).2.1 e hl hh
  have hd : st'.dead e = false := by simp [St.live] at hl; exact hl.1
  obtain ⟨hran, hdeps, hpre, hexact⟩ := clean_effect_current hg hrm hr' e he hd hs hc hfl
  refine ⟨hc, hran, fun d hd => ⟨(hdeps d hd).1, (hdeps d hd).2, ?_⟩,
    fun s hs => ⟨hpre s hs, pull hg hrm hr' s⟩, hexact⟩
  rw [pull hg hrm hr' d.sig, (hdeps d hd).2]

/-- **Theorem I (lifecycle of effects).** In every reachable state, the events recorded so far
  (creations, runs, teardown calls with their caller, destructions, suspensions) are accepted by
  the lifecycle automaton `Aut`, which ends in the state of the machine, and every teardown held
  is one that a run of its effect returned. So: a destroyed effect does not run
  (reactivity.effect.destroyed-not-run); the teardown of a run is called, at most once, before
  the next run of the effect (reactivity.effect.teardown-before-rerun,
  reactivity.inv.teardown-once), on destruction (reactivity.effect.teardown-on-destroy), or on
  suspension; when RunEffect calls the teardown, the children of step 3 of sec-runeffect are
  already destroyed, and they are when the run starts (reactivity.effect.children-destroyed-first);
  when DestroyEffect calls it, the children that are not root effects are already destroyed, and
  they are when the effect is marked destroyed (reactivity.effect.teardown-on-destroy,
  reactivity.effect.root-independent); and a child is created only while its parent exists
  (sec-createeffect). The automaton does not check the order in which siblings are destroyed. It
  holds for every graph and every variant. The second conjunct holds by the definition of
  `runBody`, which stores the teardown that the graph gives for the run. -/
theorem lifecycle {st : St V} (hr : Reachable g st) :
    Aut.init.run g st.ev = some (aut st) ∧ ∀ e p, st.td e = some p → ∃ acc, g.teardown e acc = some p :=
  reachable_life g hr

/-- **Theorem I' (teardown on destroy).** In every reachable state, a destroyed effect holds
  no teardown: the teardown of its last run has been called (reactivity.effect.teardown-on-destroy,
  reactivity.inv.teardown-once). -/
theorem destroyed_no_teardown {st : St V} (hr : Reachable g st) (e : Nat) (hd : st.dead e = true) :
    st.td e = none := by
  have := (reachable_life g hr).wf.1 e (by simp [aut, hd])
  simpa [aut] using this

/-- **Theorem I'' (children destroyed with their parent).** In every reachable state, when an
  effect is destroyed (or not created), so are its children that are not root effects
  (sec-destroyeffect, sec-destroyeffectchildren, reactivity.effect.root-independent). -/
theorem destroyed_children {st : St V} (hr : Reachable g st) (x c : Nat) (hc : c ∈ children g x)
    (hk : g.kind c ≠ .root) (hd : st.dead x = true) : st.dead c = true := by
  have := (reachable_life g hr).wf.2 x c hc hk (by simp [aut, hd])
  simpa [aut] using this

/-- **Theorem J (effects are tracked).** In every reachable state, an effect that is not
  destroyed is in the [[Reactions]] of every signal that it depends on, and the deriveds it
  depends on are connected (step 4.a of sec-commitdependencies, step 1.e of
  sec-suspendownedeffects): no later write to a dependency is missed. -/
theorem effects_tracked (hg : g.Acyclic) (hrm : g.Std) {st : St V} (hr : Reachable g st)
    (e : Nat) (hd : st.dead e = false) :
    ∀ d ∈ st.effDeps e, Rx.eff e ∈ st.ds.rx d.sig ∧ ∀ j, d.sig = .der j → st.ds.conn j = true :=
  (reachable_inv g hg hrm hr).2.2.2.1.conn e hd

/-- The states that a flush of `st0` goes through between two of its steps (sec-flushbatch): the
  start (step 1 of sec-flushbatch, with no exception propagating), and the state after each step
  (a traversal, step 5 of sec-processbatch, and, if the traversal scheduled nothing in the batch,
  steps 6 to 12, which end the batch and make TraversalUpdates the next batch) while no exception
  propagates. -/
inductive InFlush (g : Graph V) (st0 : St V) : St V → Prop
  | start : InFlush g st0 { st0 with flushing := true, tview := st0.prev, mid := false, exc := false }
  | step {st : St V} : InFlush g st0 st → st.exc = false → InFlush g st0 (step g st)

theorem InFlush.invF (hgr : g.Acyclic) (hrm : g.Std) {st0 st : St V} (hr : Reachable g st0)
    (h : InFlush g st0 st) : InvF g st := by
  induction h with
  | start => exact InvF.start g (reachable_inv g hgr hrm hr)
  | step _ _ ih => exact step_ok g hgr hrm _ ih

/-- **Theorem H'' (no lost updates, for every batch).** Between two batches of a flush (at its
  start, and whenever a batch has ended: steps 6 to 12 of sec-processbatch), every effect that
  exists, is not inert, was not dropped by an earlier flush (`held`) and whose last run did not
  throw (`failed`: broader than the exclusions of reactivity.inv.no-lost-updates, since an effect
  whose exception a boundary handled and that survived is also left out; see Annex D.1) is
  either not clean and
  scheduled in the next batch (TraversalUpdates, sec-scheduleeffect), or clean, has run, and every
  dependency that its last run recorded has its current version and its current value
  (reactivity.inv.no-lost-updates, batch.cascade). At the end of a flush that completes, the
  first case is empty (Theorem H'). -/
theorem no_lost_updates_batch (hgr : g.Acyclic) (hrm : g.Std) {st0 st : St V}
    (hr : Reachable g st0) (h : InFlush g st0 st) (hm : st.mid = false) (hx : st.exc = false)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hfl : e ∉ st.failed) :
    (st.effStatus e ≠ .clean ∧ e ∈ st.sched) ∨
    (st.effStatus e = .clean ∧ st.effRan e = true ∧
      ∀ d ∈ st.effDeps e, curVer st.src st.ds d.sig = d.ver ∧ d.val = trueVal g st.src d.sig) := by
  obtain ⟨hg, _, hs, hef, _⟩ := (h.invF hgr hrm hr).invH g hm hx
  by_cases hc : st.effStatus e = .clean
  · have hd : st.dead e = false := by simp [St.live] at hl; exact hl.1
    obtain ⟨hran, hdeps⟩ := hef.clean e he hd hc hfl
    refine Or.inr ⟨hc, hran, fun d hd' => ⟨(hdeps d hd').1, ?_⟩⟩
    have hv := hef.ghost e d hd' (hdeps d hd').1
    rw [← hv]
    cases hs' : d.sig with
    | src i => rfl
    | der j =>
      have := hg.ok_val hgr j ((hdeps d hd').2 j hs')
      simp [curVal, trueVal, this]
  · refine Or.inl ⟨hc, ?_⟩
    rcases (hs e hc hl).2 with h' | h'
    · exact h'
    · exact absurd h' hh

/-- **Theorem D'''' (an exception that no boundary handles ends the flush).** When an exception
  of an effect propagates out of a flush, the batch is dropped: nothing is scheduled, and every
  effect that exists, is not inert and is not clean is listed in `held`: it runs when it is next
  scheduled, or when a flush that has something to flush visits it
  (reactivity.error.effect-no-boundary, reactivity.error.effect-no-boundary-ends-flush). -/
theorem flush_error_held (hgr : g.Acyclic) (hrm : g.Std) {st st' : St V} (hr : Reachable g st)
    (n : Nat) (hf : flush g n st = .error st') :
    st'.sched = [] ∧ ∀ e, st'.live e = true → st'.effStatus e ≠ .clean → e ∈ st'.held := by
  have hs := (flush_dropped (g := g) n st st').2.1 hf
  refine ⟨hs, fun e hl hc => ?_⟩
  rcases ((reachable_inv g hgr hrm (.flushError n hr hf)).2.2.1 e hc hl).2 with h | h
  · rw [hs] at h; simp at h
  · exact h

end SvelteReactivity
