/-
  Annex D.1: main theorems. Every theorem is stated for an acyclic graph and for the
  states reachable from an initial state by Set, Get and Flush (`Reachable`).
-/
import SvelteReactivity.EffectProofs

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V] {g : Graph V}

/-- **Theorem A (consistency, glitch-freedom).** In every reachable state, the cached
  value of every clean derived is its function evaluated on the current values of the
  signals (reactivity.derived.glitch-free, reactivity.derived.memo). -/
theorem consistency (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (x : Nat)
    (hc : st.ds.status x = .clean) :
    st.ds.val x = some ((g.fn x).eval (trueVal g st.src)) := by
  rw [← trueDer_eq g hg]
  exact (reachable_inv g hg hr).1.clean_val hg x hc

/-- **Theorem A' (recorded dependencies are current).** Every dependency recorded by a
  clean derived still has its recorded version and value, and the cached value is the
  function evaluated on those recorded values. -/
theorem consistency_deps (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (x : Nat)
    (hc : st.ds.status x = .clean) :
    (∀ d ∈ st.ds.deps x, curVer st.src st.ds d.sig = d.ver ∧ trueVal g st.src d.sig = d.val) ∧
    st.ds.val x = some ((g.fn x).eval (oracle (st.ds.deps x))) := by
  have hgood := (reachable_inv g hg hr).1
  obtain ⟨hsome, hdeps⟩ := hgood.clean x hc
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hdeps d hd
    refine ⟨h1, ?_⟩
    rw [← hgood.ghost x d hd h1]
    cases hs : d.sig with
    | src i => rfl
    | der j => simp [curVal, trueVal, hgood.clean_val hg j (h2 j hs)]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    rw [hv, (hgood.trace x v hv).1]

/-- **Theorem A'' (after Flush).** When a flush completes, every effect is clean, nothing
  is scheduled, and every clean derived is consistent (batch.flushsync.applies). -/
theorem flush_consistent (hg : g.Acyclic) {st st' : St V} (hr : Reachable g st) (n : Nat)
    (hf : flush g n st = .ok st') :
    st'.sched = [] ∧ (∀ e, st'.effStatus e = .clean) ∧
    ∀ x, st'.ds.status x = .clean → st'.ds.val x = some ((g.fn x).eval (trueVal g st'.src)) := by
  obtain ⟨hinv, hs⟩ := flush_ok_props g (Inv g) (round_inv g hg) n st st' (reachable_inv g hg hr) hf
  refine ⟨hs, fun e => ?_, consistency hg (.flushOk n hr hf)⟩
  by_cases h : st'.effStatus e = .clean
  · exact h
  · have := (hinv.2 e h).2
    rw [hs] at this; simp at this

/-- **Theorem B (memoization).** Get of a clean derived leaves the state unchanged (so its
  function is not run: its run counter is unchanged) and returns a value equal to
  recomputing the function on the current values (reactivity.derived.memo). -/
theorem memo (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (x : Nat)
    (hc : st.ds.status x = .clean) :
    get g st.src (.der x) st.ds = (st.ds, (g.fn x).eval (trueVal g st.src)) := by
  rw [← trueDer_eq g hg]
  exact get_clean g hg (reachable_inv g hg hr).1 x hc

/-- **Theorem B' (pull).** Get of any signal returns its current value, even right after a
  Set and before any flush (reactivity.derived.pull, reactivity.source.read-after-write). -/
theorem pull (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (s : Sig) :
    (get g st.src s st.ds).2 = trueVal g st.src s :=
  get_val g hg (reachable_inv g hg hr).1 s

/-- **Theorem B'' (each derived evaluated at most once per Get).** Whatever the number of
  paths to a derived (for example a diamond), one Get runs its function at most once
  (reactivity.derived.glitch-free). -/
theorem at_most_once_per_get (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (s : Sig)
    (x : Nat) : (get g st.src s st.ds).1.runs x ≤ st.ds.runs x + 1 :=
  get_runs_le g hg (reachable_inv g hg hr).1 s x

/-- **Theorem C (equal writes are not changes).** A Set whose value is equal to the
  current value changes nothing: no version, no status, no schedule
  (reactivity.equality.strict). -/
theorem set_equal (st : St V) (i : Nat) (v : V) (h : v = st.src.val i) :
    set g st i v = st ∧ (set g st i v).sched = st.sched :=
  ⟨set_eq_self g st i v h, by rw [set_eq_self g st i v h]⟩

/-- **Theorem D (one run per effect per round).** In one round of a flush, each effect runs
  at most once, and only if it was scheduled. -/
theorem round_at_most_once (hg : g.Acyclic) {st : St V} (hr : Reachable g st) :
    ∃ L : List Nat, L.Nodup ∧ (∀ e ∈ L, e ∈ st.sched) ∧ (round g st).log = st.log ++ L := by
  have hinv := reachable_inv g hg hr
  exact (round_props g hg st hinv.1 hinv.2).2.2.1

/-- **Theorem D' (termination without effect writes).** If no effect writes a source, Flush
  completes within any round limit of at least one round, and each effect runs at most
  once during the whole flush. -/
theorem flush_terminates_no_writes (hg : g.Acyclic) (hw : ∀ e, (g.eff e).NoWrite)
    {st : St V} (hr : Reachable g st) (n : Nat) :
    ∃ st', flush g (n + 1) st = .ok st' ∧ ∃ L : List Nat, L.Nodup ∧ st'.log = st.log ++ L := by
  have hinv := reachable_inv g hg hr
  obtain ⟨_, _, ⟨L, hL, _, hlog⟩, hnw⟩ := round_props g hg st hinv.1 hinv.2
  by_cases h : st.sched = []
  · exact ⟨st, by simp [flush, h], [], List.nodup_nil, by simp⟩
  · refine ⟨round g st, ?_, L, hL, hlog⟩
    have hs := hnw hw
    cases n <;> simp [flush, h, hs]

/-- **Theorem D'' (Flush terminates).** Flush always terminates, with the round limit:
  either it completes with nothing scheduled, or it stops with
  `effect_update_depth_exceeded` (batch.depth-exceeded). -/
theorem flush_terminates (n : Nat) (st : St V) :
    (∃ st', flush g n st = .ok st' ∧ st'.sched = []) ∨ ∃ st', flush g n st = .depthExceeded st' := by
  cases h : flush g n st with
  | ok st' => exact Or.inl ⟨st', rfl, (flush_ok_props g (fun _ => True) (fun _ _ => trivial) n st st' trivial h).2⟩
  | depthExceeded st' => exact Or.inr ⟨st', rfl⟩

/-- **Theorem E (dirtiness propagation, deriveds).** After a Set that changes the value of a
  source, every derived that transitively depends on it is not clean, and every derived
  that depends on it directly is dirty (sec-markreactions). -/
theorem propagation_deriveds (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (i : Nat) (v : V)
    (hv : v ≠ st.src.val i) :
    (∀ k, DependsOn st.ds (.src i) k → (set g st i v).ds.status k ≠ .clean) ∧
    (∀ k, ∀ d ∈ st.ds.deps k, d.sig = .src i → (set g st i v).ds.status k = .dirty) :=
  ⟨fun k hk => set_marks_deriveds g (reachable_inv g hg hr).1 i v hv k hk,
   fun k d hd hs => set_marks_direct g i v hv k d hd hs⟩

/-- **Theorem E' (dirtiness propagation, effects).** After a Set that changes the value of a
  source, every effect that depends on it, directly or through deriveds, is not clean and
  is scheduled (sec-markreactions, sec-scheduleeffect). -/
theorem propagation_effects (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (i : Nat) (v : V)
    (hv : v ≠ st.src.val i) (e : Nat) (he : e < g.nEff) (hd : EffDependsOn st (.src i) e) :
    (set g st i v).effStatus e ≠ .clean ∧ e ∈ (set g st i v).sched :=
  have hinv := reachable_inv g hg hr
  set_schedules_effects g hinv.1 hinv.2 i v hv e he hd

/-- **Theorem E'' (exactness of propagation).** A Set reaches nothing else: a derived that
  does not depend on the source through the dependencies of its last run keeps its status,
  and an effect that does not depend on it keeps its status and is not scheduled
  (reactivity.get.dynamic, reactivity.derived.memo). Holds for every state. -/
theorem propagation_exact (st : St V) (i : Nat) (v : V) :
    (∀ k, ¬ DependsOn st.ds (.src i) k → (set g st i v).ds.status k = st.ds.status k) ∧
    (∀ e, ¬ EffDependsOn st (.src i) e →
      (set g st i v).effStatus e = st.effStatus e ∧ (e ∈ (set g st i v).sched → e ∈ st.sched)) :=
  ⟨fun k hk => set_keeps_deriveds g i v k hk, fun e he => set_keeps_effects g i v e he⟩

/-- **Theorem G (no lost effects).** In every reachable state, an effect that is not clean is
  scheduled, so it is visited by the next flush (batch.flushsync.applies, batch.cascade). -/
theorem dirty_scheduled (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (e : Nat)
    (he : st.effStatus e ≠ .clean) : e ∈ st.sched := by
  rcases ((reachable_inv g hg hr).2 e he).2 with h | h
  · exact h
  · cases h

/-- **Theorem F (new version on change).** A Set that changes the value gives the source a
  version different from every version recorded by any derived, so a change followed by
  a change back still invalidates its dependents (reactivity.version.new-on-change). -/
theorem new_version (hg : g.Acyclic) {st : St V} (hr : Reachable g st) (i : Nat) (v : V)
    (hv : v ≠ st.src.val i) :
    st.src.ver i < (set g st i v).src.ver i ∧ ∀ x, ∀ d ∈ st.ds.deps x, d.ver ≠ (set g st i v).src.ver i := by
  obtain ⟨_, h2, h3⟩ := set_new_version g (reachable_inv g hg hr).1 i v hv
  exact ⟨h2, fun x d hd => Nat.ne_of_lt (h3 x d hd)⟩

end SvelteReactivity
