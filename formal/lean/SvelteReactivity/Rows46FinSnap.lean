/-
  Annex D.1, chapters 04 and 06 on the machine, third part (sec-annex-d-lean-rows-04-06-fin):
  logging `$state.snapshot` of state as a step of the machine (state.dev.console-log-no-proxy,
  state.snapshot.copy).

  `console_snapshot_quiet` of sec-annex-d-lean-rows-04-06 proved, for one execution from a
  well-formed memory, that a console call of `$state.snapshot(p)` for a state proxy `p` is the
  original call. Here the event handler `console.log($state.snapshot(x))` runs on the machine, in
  every state that programs reach with teardowns, for a state variable `x` holding a state proxy as
  the memory resolves it: the state it leaves is exactly the state that the same handler leaves
  without the check of sec-state-dev-console (`treach_log_snapshot_quiet`), so it adds no
  `console_log_state`, whatever the mode. With `assign_proxy` the variable may hold the proxy that an
  earlier handler `x = o` created (`log_snapshot_after_assign`).

  The congruence that this needs is a lemma of the machine: two programs whose runs from the
  values of the sources perform the same operations and end with the same result leave the same
  state (`topRun_exec_congr`).

  Clause references: sec-state-dev-console, sec-snapshot, sec-snapshot-clone, sec-state-variables,
  sec-reactivity-agent-state, state.dev.console-log, state.dev.console-log-no-proxy,
  state.snapshot.copy.
-/
import SvelteReactivity.Rows46FinQuiet

namespace SvelteReactivity.StateExt.Rows46Fin

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- **Programs with the same run leave the same state (sec-reactivity-agent-state).** Two programs
  whose runs from the values of the sources of the machine perform the same Gets, looks and Sets, in
  the same order, and end with the same result leave the same state of the machine when performed
  at the top level. -/
theorem topRun_exec_congr (g : Graph (SV P)) {α : Type} (fin : α → Eff (SV P)) :
    ∀ (p p' : Prg (SV P) α) (st : St (SV P)), p.exec g.srcEquals st.src.val = p'.exec g.srcEquals st.src.val →
      topRun g (p.toEff fin) st = topRun g (p'.toEff fin) st
  | .ret a, .ret a', st, he => by
    simp only [Prg.exec, Prod.mk.injEq] at he
    rw [he.1]
  | .ret a, .get _ _, _, he => by simp [Prg.exec] at he
  | .ret a, .peek _ _, _, he => by simp [Prg.exec] at he
  | .ret a, .set _ _ _, _, he => by simp [Prg.exec] at he
  | .get s k, .ret _, _, he => by simp [Prg.exec] at he
  | .get s k, .peek _ _, _, he => by simp [Prg.exec] at he
  | .get s k, .set _ _ _, _, he => by simp [Prg.exec] at he
  | .peek s k, .ret _, _, he => by simp [Prg.exec] at he
  | .peek s k, .get _ _, _, he => by simp [Prg.exec] at he
  | .peek s k, .set _ _ _, _, he => by simp [Prg.exec] at he
  | .set t v k, .ret _, _, he => by simp [Prg.exec] at he
  | .set t v k, .get _ _, _, he => by simp [Prg.exec] at he
  | .set t v k, .peek _ _, _, he => by simp [Prg.exec] at he
  | .get s k, .get s' k', st, he => by
    simp only [Prg.exec, Prod.mk.injEq, List.cons.injEq, Prg.Act.get.injEq] at he
    obtain ⟨h1, ⟨rfl, h2⟩, h3⟩ := he
    simp only [Prg.toEff, topRun]
    exact topRun_exec_congr g fin (k (st.src.val s)) (k' (st.src.val s)) _
      (Prod.ext h1 (Prod.ext h2 h3))
  | .peek s k, .peek s' k', st, he => by
    simp only [Prg.exec, Prod.mk.injEq, List.cons.injEq, Prg.Act.peek.injEq] at he
    obtain ⟨h1, ⟨rfl, h2⟩, h3⟩ := he
    simp only [Prg.toEff, topRun]
    exact topRun_exec_congr g fin (k (st.src.val s)) (k' (st.src.val s)) _
      (Prod.ext h1 (Prod.ext h2 h3))
  | .set t v k, .set t' v' k', st, he => by
    simp only [Prg.exec, Prod.mk.injEq, List.cons.injEq, Prg.Act.set.injEq] at he
    obtain ⟨h1, ⟨⟨rfl, rfl⟩, h2⟩, h3⟩ := he
    simp only [Prg.toEff, topRun]
    refine topRun_exec_congr g fin k k' _ ?_
    rw [set_src_val_eq]
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- The event handler `console.log($state.snapshot(x))` for the state variable `s`
  (sec-state-dev-console, sec-snapshot): a read of `s`, the snapshot (with the warning flag `w` of
  state.snapshot.warning), then the call, with the check of `console_log_state`. -/
def logSnap (E : Env P) (fuel : Nat) (w client : Bool) (bound : String → Bool) (s : Nat) : M P Unit :=
  M.bind (getVar s) (fun v => M.bind (snapshot E fuel w v) (fun c =>
    consoleCall E client bound (.member "console" (.dot "log")) [c] (nativeLog [c])))

/-- The same handler without the check of sec-state-dev-console (production mode). -/
def logSnapPlain (E : Env P) (fuel : Nat) (w : Bool) (s : Nat) : M P Unit :=
  M.bind (getVar s) (fun v => M.bind (snapshot E fuel w v) (fun c => nativeLog [c]))

/-- The run of the handler is the run without the check, from a well-formed memory in which `s`
  holds a state proxy of the memory (sec-snapshot-clone steps 1.d and 1.e: the copy is not a state
  proxy, state.dev.console-log-no-proxy). -/
theorem logSnap_exec (E : Env P) (fuel : Nat) (w client : Bool) (bound : String → Bool) (s : Nat)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (hw : WF E h) (j : Nat) (r : PR P)
    (hr : prxAt h j = some r) (hv : M.resolve h s (σ s) = .js (.prx j)) :
    (logSnap E (fuel + 1) w client bound s h).exec eq σ = (logSnapPlain E (fuel + 1) w s h).exec eq σ := by
  unfold logSnap logSnapPlain
  unfold M.bind
  rw [Prg.exec_bind, Prg.exec_bind]
  obtain ⟨g1, g2⟩ := getVar_exec eq σ h s
  rw [g1, g2]
  simp only [hv, decode]
  have hq := Prg.All.exec eq σ _ (console_snapshot_quiet E h hw j r hr fuel w client bound
    (.member "console" (.dot "log")))
  rw [Prg.exec_bind, Prg.exec_bind]
  generalize (snapshot E (fuel + 1) w (.prx j) h).exec eq σ = q at hq
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | ok c h1 =>
    simp only at hq ⊢
    rw [hq]
  | err e h1 => rfl

/-- **Logging a snapshot of state never warns, on the machine (state.dev.console-log-no-proxy,
  state.snapshot.copy).** In every state that programs reach with teardowns, the event handler
  `console.log($state.snapshot(x))`, for a state variable `x` that holds, as the memory resolves it, a
  state proxy of the memory, leaves exactly the state that the same handler without the check of
  sec-state-dev-console leaves: the snapshot is a new ordinary object, so no `console_log_state` is
  added, in development mode or not, on the client or not. -/
theorem treach_log_snapshot_quiet {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (s : Nat)
    (j : Nat) (r : PR P) (hr : prxAt h j = some r) (hv : M.resolve h s (st.src.val s) = .js (.prx j))
    (fuel : Nat) (w client : Bool) (bound : String → Bool) :
    topRun g (top (logSnap E (fuel + 1) w client bound s)) st =
      topRun g (top (logSnapPlain E (fuel + 1) w s)) st := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hwe : WF E (endRun h) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this]
  exact topRun_exec_congr g finish _ _ _
    (logSnap_exec E fuel w client bound s g.srcEquals st.src.val (endRun h) hwe j r hr
      (by simpa [M.resolve, endRun] using hv))

/-- **After an assignment of an object, on the machine (state.dev.console-log,
  state.dev.console-log-no-proxy).** From any state whose memory cell holds a well-formed memory,
  after an event handler `x = o` with `o` a plain object or an array (which leaves a state proxy in
  `x`, `assign_proxy`), the handler `console.log($state.snapshot(x))` leaves exactly the state that
  it leaves without the check: no `console_log_state`, while `console.log(x)` adds exactly one in
  development mode on the client (`console_assign_log`). -/
theorem log_snapshot_after_assign (E : Env P) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hw : WF E h) (s : Nat) (hs0 : s ≠ cell) (hs : s < h.nsrc) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hgood : Good E (setVar E s false o))
    (fuel : Nat) (w client : Bool) (bound : String → Bool) :
    topRun g (top (logSnap E (fuel + 1) w client bound s)) (topRun g (top (setVar E s false o)) st) =
      topRun g (top (logSnapPlain E (fuel + 1) w s)) (topRun g (top (setVar E s false o)) st) := by
  obtain ⟨m, n, hm1, hid, hv, _, _⟩ := assign_proxy E g hc st h hm s hs0 hs o hk hEq
  -- the memory the first handler leaves is well formed, and the proxy it holds is one of its records
  have hwe : WF E (endRun h) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  obtain ⟨c1, _⟩ := top_cell g hc (setVar E s false o) st h hm
  rw [hm1] at c1
  have hall := hgood (endRun h) hwe
  have hres := Prg.All.exec g.srcEquals st.src.val _ hall
  have hmem : m = endRun ((setVar E s false o (endRun h)).exec g.srcEquals st.src.val).1.mem := by
    cases c1; rfl
  have hwm : WF E m := by
    rw [hmem]
    obtain ⟨hw1, _⟩ := hres
    exact ⟨hw1.pos, hw1.prx, hw1.srcs, hw1.nodup⟩
  -- the proxy that `x` holds is a record of that memory
  obtain ⟨n', h1, hpx, hrx1, _, _, hn1⟩ := proxify_ret E o (endRun h) rfl hk
  obtain ⟨r', hr', _⟩ := proxify_target E o (endRun h) rfl hk n' h1 hpx
  have hcm := checkMutation_ok (endRun h) s (Or.inl rfl)
  have hsv : setVar E s false o (endRun h) = M.setS s (.js (.prx n')) h1 := by
    unfold setVar
    simp only [M.bind_eq, M.bind, hcm, Prg.bind, Bool.false_eq_true, ite_false, hpx]
  have hm1' : ((setVar E s false o (endRun h)).exec g.srcEquals st.src.val).1.mem = h1 := by
    rw [hsv]; simp only [M.setS, Prg.exec]; split <;> simp [Prg.exec, Res.mem]
  have hmh : m = endRun h1 := by rw [hmem, hm1']
  have hnn : n = n' := by
    have hv' := hv
    rw [hmh] at hv'
    have := (setS_proxy_value E g.srcEquals st.src.val h1 s (Nat.lt_of_lt_of_le hs hn1) (.prx n') rfl hEq)
    obtain ⟨c1', c2'⟩ := top_cell g hc (setVar E s false o) st h hm
    rw [c2' s hs0, hsv] at hv'
    rw [this] at hv'
    cases hv'; rfl
  subst hnn
  have hrm : prxAt m n = some r' := by rw [hmh]; exact hr'
  generalize topRun g (top (setVar E s false o)) st = S at hm1 hv ⊢
  simp only [top, topRun]
  have : (get g S.src (.src cell) S.ds).2 = .mem m := hm1
  rw [this]
  dsimp only
  rw [hid]
  exact topRun_exec_congr g finish _ _ _
    (logSnap_exec E fuel w client bound s g.srcEquals _ m hwm n r' hrm hv)

end SvelteReactivity.StateExt.Rows46Fin
