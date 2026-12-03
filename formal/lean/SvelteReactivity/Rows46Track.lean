/-
  Annex D.1, chapters 04 and 06 on the machine (sec-annex-d-lean-rows-04-06): state that a run did
  not create is tracked by every reaction that reads it, wherever the read occurs in the body.

  Theorem D (`react_run_deps`) says that the dependencies of a reaction are the sources that its
  body reads with Get. Whether a read of a state variable is a Get depends on Untracking and on the
  owned sources of the run (sec-get, sec-reactivity-owned-sources). This file proves that a read of
  any source that existed when the run started (state of a module, of a parent component, of another
  instance, a property source of a proxy created earlier) is a tracked Get after any operations of
  the runtime that keep the run (`Keeps`: every internal method, `untrack`, Snapshot), because the
  run starts with no owned source and only owns the sources it creates (`SameRun.newOwned`). So the
  reaction depends on it (`react_reads_dep`), in every state that programs reach with teardowns
  (`treach_reads_dep`, from Theorem F').

  Clause references: sec-get, sec-reactivity-owned-sources, sec-updatereaction, sec-createsource,
  sec-state-variables, sec-stateproxyget, state.module.import-reactive, state.passing.proxy,
  state.passing.accessor, props.read.reactive, props.rest.reactive.
-/
import SvelteReactivity.StateIntEager
import SvelteReactivity.StateIntDev
import SvelteReactivity.StateIntReach

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### Membership in the dependencies -/

/-- AddDependency keeps what it had (sec-adddependency). -/
theorem addSigs_keep : ∀ (acc l : List Sig) (x : Sig), x ∈ acc → x ∈ addSigs acc l
  | acc, [], x, h => h
  | acc, s :: l, x, h => by
    unfold addSigs
    apply addSigs_keep
    split
    · exact h
    · exact List.mem_append_left _ h

/-- Every signal read is recorded once (sec-adddependency, reactivity.get.dedupe). -/
theorem mem_addSigs : ∀ (acc l : List Sig) (x : Sig), x ∈ l → x ∈ addSigs acc l
  | acc, [], x, h => absurd h List.not_mem_nil
  | acc, s :: l, x, h => by
    unfold addSigs
    rcases List.mem_cons.mp h with rfl | h
    · apply addSigs_keep
      split
      · assumption
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact mem_addSigs _ l x h

/-! ### A read after operations that keep the run -/

/-- A memory in which a read of `s` is tracked: Untracking is false and `s` is not owned
  (sec-get steps 1 to 3, sec-reactivity-owned-sources). -/
structure Tracks (s : Nat) (h : H P) : Prop where
  untrack : h.untrack = false
  notOwned : s ∉ h.owned

/-- At the start of a run (steps 2 and 3 of sec-updatereaction) every source is tracked: Untracking is
  false and the run owns no source yet. -/
theorem tracks_startRun (k : RK) (h : H P) (s : Nat) : Tracks s (startRun k h) :=
  ⟨rfl, List.not_mem_nil⟩

/-- Operations that keep the run keep a source below the next source of the start tracked: the run
  only comes to own the sources it creates, which are numbered from that next source on
  (sec-createsource step 3). -/
theorem Tracks.same {s : Nat} {h h' : H P} (ht : Tracks s h) (hs : s < h.nsrc) (hr : SameRun h h') :
    Tracks s h' := by
  refine ⟨by rw [hr.untrack]; exact ht.untrack, fun ho => ?_⟩
  rcases hr.newOwned s ho with h1 | h1
  · exact ht.notOwned h1
  · omega

/-- Get of a tracked source is a Get of the machine (sec-get): one tracked read and nothing else. -/
theorem getS_tracks {s : Nat} {h : H P} (ht : Tracks s h) :
    StateExt.M.getS s h = .get s (fun v => .ret (.ok (M.resolve h s v) h)) := by
  have : ¬ (h.untrack = true ∨ s ∈ h.owned) := by
    rintro (hu | ho)
    · rw [ht.untrack] at hu; cases hu
    · exact ht.notOwned ho
  simp [StateExt.M.getS, this]

/-- A read of a state variable (sec-state-variables) that is tracked starts with a Get of the
  variable. -/
theorem getVar_tracks {s : Nat} {h : H P} (ht : Tracks s h) :
    StateExt.getVar (P := P) s h = .get s (fun v => .ret (.ok (decode (M.resolve h s v)) h)) := by
  simp only [getVar, M.bind_eq, M.bind, getS_tracks ht, Prg.bind, M.pure_eq, M.pure_app']
  rfl

/-- The first operation that the run of `m` performs is a Get of `s`, on every path (sec-get). -/
def StartsGet {α : Type} (s : Nat) (p : Prg (SV P) α) : Prop :=
  ∃ k, p = .get s k

/-- **The read after a prefix is tracked (sec-get, sec-reactivity-owned-sources).** For every
  operation `pre` that keeps the run, from a memory in which `s` is tracked and below the next
  source, if the run of `pre` completes, the run of `pre` followed by an operation that starts with a
  Get of `s` (a read of a state variable, the getter of a prop) records `s` among its tracked reads,
  on every path and for all values of the sources. -/
theorem tracked_after {α β γ : Type} (pre : M P α) (hk : Keeps pre) (rd : M P β)
    (rest : β → M P γ) (s : Nat) (hrd : ∀ h', Tracks s h' → StartsGet s (rd h'))
    (h : H P) (ht : Tracks s h) (hs : s < h.nsrc) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)
    (hok : ∃ a h1, ((pre h).exec eq σ).1 = .ok a h1) :
    s ∈ Prg.Act.tracked ((M.bind pre (fun _ => M.bind rd rest) h).exec eq σ).2.1 := by
  obtain ⟨a, h1, hres⟩ := hok
  have hsame : SameRun h h1 := by
    have := Prg.All.exec eq σ _ (hk h)
    rw [hres] at this; exact this
  have ht1 : Tracks s h1 := ht.same hs hsame
  obtain ⟨k, hkr⟩ := hrd h1 ht1
  unfold M.bind
  rw [Prg.exec_bind, hres, tracked_append]
  apply List.mem_append_right
  simp only
  rw [Prg.exec_bind, hkr]
  simp [Prg.exec, Prg.Act.tracked]

/-- A read of a state variable starts with a Get when it is tracked. -/
theorem getVar_starts (s : Nat) : ∀ h', Tracks s h' → StartsGet s (StateExt.getVar (P := P) s h') :=
  fun h' ht => ⟨_, getVar_tracks ht⟩

/-! ### On the machine -/

/-- **A reaction depends on the state it reads that existed when it started (Theorem D,
  state.module.import-reactive, state.passing.proxy, props.read.reactive).** On the machine, a run of a
  reaction of any kind whose body performs operations that keep the run and complete, then an
  operation that starts with a Get of `s` (a read of a state variable, the getter of a prop that reads
  the parent's state), records `s` among its dependencies whenever `s` is below the next source of
  the memory at the start of the run, whatever the operations before the read created, read or wrote. -/
theorem react_reads_dep {α β : Type} (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (pre : M P α) (hk : Keeps pre) (rd : M P β) (rest : β → M P Unit) (s : Nat)
    (hrd : ∀ h', Tracks s h' → StartsGet s (rd h'))
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind rd rest))) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hs : s < h.nsrc)
    (hok : ∃ a h1, ((pre (startRun k h)).exec g.srcEquals st.src.val).1 = .ok a h1) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  rw [react_run_deps g hv e k _ hge st h hm]
  apply mem_addSigs
  apply List.mem_map_of_mem
  exact tracked_after pre hk rd rest s hrd (startRun k h) (tracks_startRun k h s) hs _ _ hok

namespace TD
open SvelteReactivity.StateExt.TD

/-- **State that existed before the system started is a dependency of every reaction that reads it,
  in every reachable state (state.module.shared, state.module.import-reactive).** In every state that
  programs reach with teardowns (`TReach`, from a memory whose first `n0` sources exist), a run of an
  effect whose body reads a source below `n0` (for example a state variable that a module created
  when it was evaluated, before any component instance) after operations that keep the run and
  complete records that source as a dependency. The memory's next source never goes back below `n0`
  (Theorem F', `treach_inv`). -/
theorem treach_reads_dep {α β : Type} {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hv : g.variant = .spec) {st : St (SV P)} (hr : TReach E n0 g st) (e : Nat) (k : RK)
    (pre : M P α) (hk : Keeps pre) (rd : M P β) (rest : β → M P Unit) (s : Nat) (hs : s < n0)
    (hrd : ∀ h', Tracks s h' → StartsGet s (rd h'))
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind rd rest))) {h : H P}
    (hm : st.src.val cell = .mem h)
    (hok : ∃ a h1, ((pre (startRun k h)).exec g.srcEquals st.src.val).1 = .ok a h1) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  obtain ⟨⟨h0, hm0, _, _, hn⟩, _⟩ := treach_inv hg hr
  rw [hm] at hm0; cases hm0
  exact react_reads_dep g hv e k pre hk rd rest s hrd hge st h hm (Nat.lt_of_lt_of_le hs hn) hok

end TD

end SvelteReactivity.StateExt.Rows46
