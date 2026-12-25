/-
  Annex D.1, state extension, internal methods (sec-annex-d-lean-state-int): freshness and
  well-formedness of the memory as invariants of the machine, with teardowns.

  `StateExtReach.lean` proved that the memory cell holds a fresh memory in the states that programs
  reach (`PReach`), for effects without teardowns. Here the effects may return teardowns: a
  teardown is any function of the machine (`Eff`, sec-runteardown) that writes only sources that
  existed in the initial memory, other than the memory cell (`TGraph.teardown`): for example a
  `$state` variable or a property of a proxy created during the initialization of a component,
  which the teardown reads and assigns. Teardowns are called by RunEffect before a re-run, by
  DestroyEffect and by SuspendOwnedEffects, with the reads of the teardown view
  (sec-teardown-view). The bodies of the reactions and the programs at the top level keep the
  memory fresh (`FreshOp`) and well formed (`Good`), which `StateExtFresh.lean` and
  `StateIntWF.lean` prove for every internal method, `untrack` and Snapshot.

  In every reachable state (`TReach`), the memory cell holds a memory that is well formed (`WF`),
  fresh for the values of the machine (`Fresh`), and whose next source has not gone back below the
  sources the teardowns may write (`treach_inv`). So every run of a reaction and every program at
  the top level starts from a well-formed and fresh memory (`trun_ok`), and a reaction that reads a
  missing key depends on the source that the read creates also when effects have teardowns
  (`treact_missing_dep`).

  Clause references: sec-createsource, sec-updatereaction, sec-runeffect, sec-runteardown,
  sec-teardown-view, sec-destroyeffect, sec-suspendownedeffects, sec-flushbatch, sec-createeffect,
  sec-reactivity-agent-state, sec-state-proxy-records, sec-stateproxyget, state.proxy.get-missing,
  reactivity.effect.teardown-current-values-outside-flush.
-/
import SvelteReactivity.StateIntWF
import SvelteReactivity.StateExtReach

namespace SvelteReactivity.StateExt.TD

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Every write of a function of the machine, on every path, is to a source that satisfies `R`
  (sec-runteardown). -/
def WritesIn {V : Type} (R : Nat → Prop) : Eff V → Prop
  | .done => True
  | .read _ k => ∀ v, WritesIn R (k v)
  | .readU _ k => ∀ v, WritesIn R (k v)
  | .write i _ k => R i ∧ WritesIn R k
  | .throw => True

/-! ### A property of the values of the sources that runs of effects and teardowns keep -/

section generic
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- `J` holds of the values of the sources and every stored teardown satisfies `T` (sec-runteardown). -/
def SrcOkT (J : (Nat → V) → Prop) (T : Eff V → Prop) (st : St V) : Prop :=
  J st.src.val ∧ ∀ e p, st.td e = some p → T p

theorem SrcOkT.congr {J : (Nat → V) → Prop} {T : Eff V → Prop} {st st' : St V} (h : SrcOkT J T st)
    (hs : st'.src = st.src) (ht : st'.td = st.td) : SrcOkT J T st' :=
  ⟨by rw [hs]; exact h.1, fun e p hp => h.2 e p (by rw [← ht]; exact hp)⟩

/-- A call of a teardown changes no teardown (step 4 of sec-runteardown). -/
theorem runTd_td : ∀ (p : Eff V) (st : St V), (runTd g p st).td = st.td
  | .done, _ => rfl
  | .read s k, st => runTd_td (k _) st
  | .readU s k, st => runTd_td (k _) st
  | .write i v next, st => by
    simp only [runTd]
    rw [runTd_td next]
    exact (set_life g st i v).2.2.2.2.1
  | .throw, _ => rfl

variable {J : (Nat → V) → Prop} {T : Eff V → Prop}
  (hT : ∀ e deps p, g.teardown e deps = some p → T p)
  (hR : ∀ e st, SrcOkT J T st → J (runEff g e st).src.val)
  (hD : ∀ p st, T p → J st.src.val → J (runTd g p st).src.val)
include hT hR hD

omit hT hR in
/-- Calling the teardown of `e` and clearing it (step 4 of sec-runeffect, step 5 of
  sec-destroyeffect, step 1.b of sec-suspendownedeffects). -/
theorem ok_runTd_clear (p : Eff V) (e : Nat) (st : St V) (ev : List Event) (h : SrcOkT J T st)
    (hp : st.td e = some p) : SrcOkT J T (runTd g p { st with td := fset st.td e none, ev := ev }) := by
  refine ⟨hD p _ (h.2 e p hp) h.1, fun x q hq => ?_⟩
  rw [runTd_td] at hq
  simp only at hq
  by_cases hx : x = e
  · subst hx; simp at hq
  · rw [fset_ne _ _ hx] at hq; exact h.2 x q hq

omit hT hR in
theorem ok_runTeardown (d : Bool) (e : Nat) (st : St V) (h : SrcOkT J T st) :
    SrcOkT J T (runTeardown g d e st) := by
  unfold runTeardown
  split
  · exact h
  · rename_i p hp
    exact ok_runTd_clear g hD p e st _ h hp

omit hT hD in
theorem ok_runEff (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (runEff g e st) :=
  ⟨hR e st h, fun x p hp => h.2 x p (by rw [runEff_td] at hp; exact hp)⟩

omit hT hR in
theorem ok_destroyTail (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (destroyTail g e st) := by
  unfold destroyTail
  dsimp only
  have := ok_runTeardown g hD true e
    { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } (h.congr rfl rfl)
  exact this.congr rfl rfl

omit hT hR in
theorem ok_destroy : ∀ (n e : Nat) (st : St V), g.nEff - e = n → SrcOkT J T st →
    SrcOkT J T (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [destroy_eq]
  refine ok_destroyTail g hD e _ ?_
  unfold destroyKids
  exact foldl_induct (I := SrcOkT J T) _ _ h (by
    intro b c hc hb
    dsimp only
    split
    · have := ((mem_children g).mp hc)
      exact ih (g.nEff - c) (by omega) c b rfl hb
    · exact hb)

omit hT hR in
theorem ok_destroyKids (P : Nat → Bool) (e : Nat) (st : St V) (h : SrcOkT J T st) :
    SrcOkT J T (destroyKids g P e st) := by
  unfold destroyKids
  exact foldl_induct (I := SrcOkT J T) _ _ h (by
    intro b c _ hb
    split
    · exact ok_destroy g hD _ c b rfl hb
    · exact hb)

omit hT hR hD in
theorem ok_fresh (c : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (fresh c st) := by
  refine ⟨h.1, fun x p hp => ?_⟩
  simp only [fresh] at hp
  by_cases hx : x = c
  · subst hx; simp at hp
  · rw [fset_ne _ _ hx] at hp; exact h.2 x p hp

/-- Steps 3 to 8 of RunEffect (sec-runeffect): the teardown that the run returns is one of the
  graph, so it satisfies `T`. -/
theorem ok_runBody (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (runBody g e st) := by
  unfold runBody
  dsimp only
  have h1 := ok_destroyKids g hD (destroyable g e) e st h
  have h2 := ok_runTeardown g hD false e _ h1
  have h3 := ok_runEff g hR e _ h2
  refine ⟨h3.1, fun x p hp => ?_⟩
  simp only at hp
  by_cases hx : x = e
  · subst hx; simp only [fset_same] at hp; split at hp
    · cases hp
    · exact hT _ _ _ hp
  · rw [fset_ne _ _ hx] at hp; exact h3.2 x p hp

omit hT hR in
theorem ok_boundaryUp : ∀ (a : Nat) (st : St V), SrcOkT J T st → SrcOkT J T (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st h
  unfold boundaryUp
  split
  · split
    · exact ok_destroyKids g hD _ a _ (h.congr rfl rfl)
    · exact h
  · split
    · exact h
    · split
      · split
        · exact h
        · exact ih _ (by assumption) st h
      · exact h

omit hT hR in
theorem ok_invokeBoundary (a : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact h.congr rfl rfl
  · exact ok_boundaryUp g hD a st h

omit hT hR in
theorem ok_handleError (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (handleError g e st) := by
  unfold handleError
  split
  · have d := ok_destroy g hD _ e { st with exc := false } rfl (h.congr rfl rfl)
    dsimp only
    split
    · exact d.congr rfl rfl
    · exact ok_invokeBoundary g hD _ _ (d.congr rfl rfl)
  · exact ok_invokeBoundary g hD e st h

theorem ok_runEffect : ∀ (n e : Nat) (st : St V), g.nEff - e = n → SrcOkT J T st →
    SrcOkT J T (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [runEffect_eq]
  split
  · exact h
  · have b := ok_runBody g hT hR hD e st h
    split
    · exact ok_handleError g hD e _ b
    · exact foldl_induct (I := SrcOkT J T) _ _ b (by
        intro a c hc ha
        obtain ⟨hcn, hec, _⟩ := (mem_children g).mp hc
        split
        · unfold createStep
          split
          · split
            · exact (ok_fresh c a ha).congr rfl rfl
            · exact ih (g.nEff - c) (by omega) c _ rfl (ok_fresh c a ha)
          · exact ha
        · exact ha)

theorem ok_visit (st : St V) (e : Nat) (h : SrcOkT J T st) : SrcOkT J T (visit g st e) := by
  unfold visit
  split
  · exact h
  · split
    · have h1 : SrcOkT J T (isDirtyEff g st e).2 := h.congr (isDirtyEff_src g st e) (isDirtyEff_td g st e)
      dsimp only
      split
      · exact ok_runEffect g hT hR hD _ e _ rfl h1
      · exact h1
    · exact h

theorem ok_visits (l : List Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (l.foldl (visit g) st) :=
  foldl_induct (I := SrcOkT J T) _ _ h (fun b e _ hb => ok_visit g hT hR hD b e hb)

theorem ok_step (st : St V) (h : SrcOkT J T st) : SrcOkT J T (step g st) := by
  unfold step
  have h1 : SrcOkT J T (pass g st) := ok_visits g hT hR hD _ _ (h.congr rfl rfl)
  dsimp only
  split
  · exact h1
  · split
    · exact h1.congr rfl rfl
    · unfold commit
      dsimp only
      exact (ok_visits g hT hR hD (userRun g (pass g st)) { pass g st with prev := fun _ => none }
        (h1.congr rfl rfl)).congr rfl rfl

theorem ok_flushOk (n : Nat) (st st' : St V) (h : SrcOkT J T st) (hf : flush g n st = .ok st') :
    SrcOkT J T st' :=
  (flush_ok_props g (SrcOkT J T) (ok_step g hT hR hD) (fun s _ _ _ hs => hs.congr rfl rfl) n st st'
    (h.congr rfl rfl) hf).1

theorem ok_flushDepth (n : Nat) (st st' : St V) (h : SrcOkT J T st)
    (hf : flush g n st = .depthExceeded st') : SrcOkT J T st' :=
  flush_depth_props g (SrcOkT J T) (ok_step g hT hR hD) (SrcOkT J T) (fun s hs => hs.congr rfl rfl)
    (fun s _ _ _ hs => hs.congr rfl rfl) n st st' (h.congr rfl rfl) hf

theorem ok_flushError (n : Nat) (st st' : St V) (h : SrcOkT J T st)
    (hf : flush g n st = .error st') : SrcOkT J T st' :=
  flush_error_props g (SrcOkT J T) (ok_step g hT hR hD) (SrcOkT J T) (fun s hs => hs.congr rfl rfl)
    (fun s _ _ _ hs => hs.congr rfl rfl) n st st' (h.congr rfl rfl) hf

omit hT hR in
theorem ok_destroyTop (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (destroyTop g e st) := by
  unfold destroyTop
  split
  · exact h
  · exact ok_destroy g hD _ e st rfl h

omit hT hR hD in
theorem ok_createTop (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (createTop g e st) := by
  unfold createTop
  split
  · exact (ok_fresh e st h).congr rfl rfl
  · exact h

omit hT hR hD in
theorem ok_pause (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (pause g e st) := by
  unfold pause
  split
  · exact h
  · obtain ⟨I, h1, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
    rw [h1]; exact h.congr rfl rfl

omit hT hR hD in
theorem ok_resumeRec (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n → SrcOkT J T st →
    SrcOkT J T (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [resumeRec_eq]
  split
  · exact h
  · refine foldl_induct (I := SrcOkT J T) _ _ ?_ ?_
    · split
      · split
        · exact h.congr rfl rfl
        · exact h.congr rfl rfl
      · exact h
    · intro a c hc h1
      have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl h1

omit hT hR hD in
theorem ok_resume (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (resume g e st) :=
  ok_resumeRec g e _ e _ rfl (h.congr rfl rfl)

omit hT hR in
/-- SuspendOwnedEffects (sec-suspendownedeffects) calls the teardown directly. -/
theorem ok_suspend (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (suspend g e st) := by
  unfold suspend
  split
  · exact h
  · split
    · exact h
    · rename_i p hp
      have h1 := ok_runTd_clear g hD p e st (st.ev ++ [.suspend e]) h hp
      dsimp only
      exact ok_destroyKids g hD _ e _ (h1.congr rfl rfl)

theorem ok_resumeOwned (e : Nat) (st : St V) (h : SrcOkT J T st) : SrcOkT J T (resumeOwned g e st) := by
  unfold resumeOwned
  split
  · exact (ok_runEffect g hT hR hD _ e st rfl h).congr rfl rfl
  · exact h

end generic

/-! ### The memory cell stays a well-formed, fresh memory -/

variable {P : Type} [DecidableEq P]

/-- The memory cell holds a memory that is well formed, fresh for the values of the sources, and
  whose next source is at least `n0` (sec-createsource, sec-state-proxy-records). -/
def CellOk (E : Env P) (n0 : Nat) (σ : Nat → SV P) : Prop :=
  ∃ h, σ cell = .mem h ∧ WF E h ∧ Fresh h σ ∧ n0 ≤ h.nsrc

/-- What a teardown may write: a source that existed in the initial memory, other than the
  memory cell (sec-runteardown). -/
def TdWrites (n0 : Nat) (p : Eff (SV P)) : Prop := WritesIn (fun i => 0 < i ∧ i < n0) p

/-- The graphs of the extended system with teardowns: every effect is a reaction whose body keeps
  the memory fresh and well formed, every teardown writes only sources below `n0` other than the
  memory cell, and [[Equals]] of the memory cell is identity on memories (sec-updatereaction,
  sec-runeffect). -/
structure TGraph (E : Env P) (n0 : Nat) (g : Graph (SV P)) : Prop where
  eff : ∀ e, ∃ k body, g.eff e = react k body ∧ FreshOp body ∧ Good E body
  teardown : ∀ e deps p, g.teardown e deps = some p → TdWrites n0 p
  cell : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v

/-- The end of a run (`finish`) of a body that kept the memory well formed and fresh. -/
theorem cellOk_finish (E : Env P) (n0 : Nat) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (σ : Nat → SV P) (h' : H P) (hw : WF E h') (hf : Fresh h' σ) (hn : n0 ≤ h'.nsrc) :
    CellOk E n0 (if g.srcEquals cell (.mem (endRun h')) (σ cell) = true then σ
      else fset σ cell (.mem (endRun h'))) := by
  have hfe := hf.endRun
  have hwe : WF E (endRun h') := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  split
  · rename_i he
    exact ⟨endRun h', hc _ _ he, hwe, hfe, hn⟩
  · refine ⟨endRun h', by simp, hwe, ⟨fun s hs => ?_, hfe.inits, hfe.owned, hfe.pos⟩, hn⟩
    have : s ≠ cell := by have := hfe.pos; unfold cell; omega
    rw [fset_ne _ _ this]; exact hfe.unset s hs

/-- A body that keeps the memory fresh and well formed, run from such a memory: its result. -/
theorem body_ok (E : Env P) {α : Type} (m : M P α) (hb : FreshOp m) (hg : Good E m)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (hw : WF E h) (hf : Fresh h σ) :
    WF E ((m h).exec eq σ).1.mem ∧ Fresh ((m h).exec eq σ).1.mem ((m h).exec eq σ).2.2 ∧
      h.nsrc ≤ ((m h).exec eq σ).1.mem.nsrc := by
  have h1 := Prg.All.exec eq σ _ (hg h hw)
  exact ⟨h1.1, hb eq σ h hf, h1.2.nsrc⟩

/-- **A run of a reaction keeps the memory cell well formed and fresh** (sec-updatereaction). -/
theorem cellOk_runEff (E : Env P) (n0 : Nat) (g : Graph (SV P)) (hg : TGraph E n0 g) (e : Nat)
    (st : St (SV P)) (h : CellOk E n0 st.src.val) : CellOk E n0 (runEff g e st).src.val := by
  obtain ⟨k, body, hge, hb, hgd⟩ := hg.eff e
  obtain ⟨h0, hm, hw, hf, hn⟩ := h
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, h3, _⟩ := execEff_toEff g e finish (body (startRun k h0)) [] []
    { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  have hws : WF E (startRun k h0) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  have hok := body_ok E body hb hgd g.srcEquals (runStart e st).src.val (startRun k h0) hws (hf.startRun k)
  have hs : st'.src.val = ((body (startRun k h0)).exec g.srcEquals (runStart e st).src.val).2.2 := h3
  generalize (body (startRun k h0)).exec g.srcEquals (runStart e st).src.val = r at hs hok ⊢
  obtain ⟨res, acts, σ1⟩ := r
  obtain ⟨hw1, hf1, hn1⟩ := hok
  have hn' : n0 ≤ res.mem.nsrc := Nat.le_trans hn hn1
  cases res with
  | ok a h' =>
    simp only [finish, execEff]
    rw [setBy_src, set_src_val_eq, hs]
    exact cellOk_finish E n0 g hg.cell σ1 h' hw1 hf1 hn'
  | err x h' =>
    simp only [finish, execEff]
    rw [setBy_src, set_src_val_eq, hs]
    exact cellOk_finish E n0 g hg.cell σ1 h' hw1 hf1 hn'

/-- **A call of a teardown keeps the memory cell well formed and fresh** (sec-runteardown): it
  writes only sources below `n0`, which exist, and never the memory cell. -/
theorem cellOk_runTd (E : Env P) (n0 : Nat) (g : Graph (SV P)) :
    ∀ (p : Eff (SV P)) (st : St (SV P)), TdWrites n0 p → CellOk E n0 st.src.val →
      CellOk E n0 (runTd g p st).src.val
  | .done, _, _, h => h
  | .throw, _, _, h => h
  | .read s k, st, hp, h => cellOk_runTd E n0 g (k _) st (hp _) h
  | .readU s k, st, hp, h => cellOk_runTd E n0 g (k _) st (hp _) h
  | .write i v next, st, hp, h => by
    simp only [runTd]
    refine cellOk_runTd E n0 g next _ hp.2 ?_
    obtain ⟨⟨hi0, hin⟩, _⟩ := hp
    obtain ⟨h0, hm, hw, hf, hn⟩ := h
    show CellOk E n0 (set g st i v).src.val
    rw [set_src_val_eq]
    split
    · exact ⟨h0, hm, hw, hf, hn⟩
    · have hic : cell ≠ i := by unfold cell; omega
      refine ⟨h0, by rw [fset_ne _ _ hic]; exact hm, hw, ⟨fun s hs => ?_, hf.inits, hf.owned, hf.pos⟩, hn⟩
      have : s ≠ i := by omega
      rw [fset_ne _ _ this]; exact hf.unset s hs

/-- **A program at the top level keeps the memory cell well formed and fresh**
  (sec-reactivity-agent-state). -/
theorem cellOk_top (E : Env P) (n0 : Nat) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (body : M P Unit) (hb : FreshOp body) (hgd : Good E body) (st : St (SV P))
    (h : SrcOkT (CellOk E n0) (TdWrites n0) st) :
    SrcOkT (CellOk E n0) (TdWrites n0) (topRun g (top body) st) := by
  obtain ⟨⟨h0, hm, hw, hf, hn⟩, htd⟩ := h
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g finish (body (endRun h0))
    { st with ds := (get g st.src (.src cell) st.ds).1 }
  rw [h1]
  have hwe : WF E (endRun h0) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  have hok := body_ok E body hb hgd g.srcEquals st.src.val (endRun h0) hwe hf.endRun
  have hs : st'.src.val = ((body (endRun h0)).exec g.srcEquals st.src.val).2.2 := h2
  generalize (body (endRun h0)).exec g.srcEquals st.src.val = r at hs hok
  obtain ⟨res, acts, σ1⟩ := r
  obtain ⟨hw1, hf1, hn1⟩ := hok
  have hn' : n0 ≤ res.mem.nsrc := Nat.le_trans hn hn1
  cases res with
  | ok a h' =>
    simp only [finish, topRun]
    refine ⟨?_, fun e p hp => ?_⟩
    · rw [set_src_val_eq, hs]; exact cellOk_finish E n0 g hc σ1 h' hw1 hf1 hn'
    · rw [(set_life g st' _ _).2.2.2.2.1, h3] at hp; exact htd e p hp
  | err x h' =>
    simp only [finish, topRun]
    refine ⟨?_, fun e p hp => ?_⟩
    · rw [set_src_val_eq, hs]; exact cellOk_finish E n0 g hc σ1 h' hw1 hf1 hn'
    · rw [(set_life g st' _ _).2.2.2.2.1, h3] at hp; exact htd e p hp

/-- The states that programs of the model reach when effects may have teardowns: the steps of
  `SReach` without an arbitrary write of the machine, from an initial state whose memory cell holds
  a well-formed, fresh memory with at least `n0` sources, with programs at the top level that keep
  the memory fresh and well formed (sec-reactivity-agent-state). -/
inductive TReach (E : Env P) (n0 : Nat) (g : Graph (SV P)) : St (SV P) → Prop
  | init (vals : Nat → SV P) (h0 : H P) : vals cell = .mem h0 → WF E h0 → Fresh h0 vals →
      n0 ≤ h0.nsrc → TReach E n0 g (init g vals)
  | get {st : St (SV P)} (s : Sig) : TReach E n0 g st →
      TReach E n0 g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St (SV P)} (n : Nat) : TReach E n0 g st → flush g n st = .ok st' → TReach E n0 g st'
  | flushDepth {st st' : St (SV P)} (n : Nat) : TReach E n0 g st → flush g n st = .depthExceeded st' →
      TReach E n0 g st'
  | flushError {st st' : St (SV P)} (n : Nat) : TReach E n0 g st → flush g n st = .error st' →
      TReach E n0 g st'
  | destroy {st : St (SV P)} (e : Nat) : TReach E n0 g st → TReach E n0 g (destroyTop g e st)
  | createTop {st : St (SV P)} (e : Nat) : TReach E n0 g st → TReach E n0 g (createTop g e st)
  | pause {st : St (SV P)} (e : Nat) : TReach E n0 g st → TReach E n0 g (pause g e st)
  | resume {st : St (SV P)} (e : Nat) : TReach E n0 g st → TReach E n0 g (resume g e st)
  | suspend {st : St (SV P)} (e : Nat) : TReach E n0 g st → TReach E n0 g (suspend g e st)
  | resumeOwned {st : St (SV P)} (e : Nat) : TReach E n0 g st → TReach E n0 g (resumeOwned g e st)
  | top {st : St (SV P)} (body : M P Unit) : FreshOp body → Good E body → TReach E n0 g st →
      TReach E n0 g (topRun g (top body) st)

/-- Every state reached with teardowns is a state of the extended system, so Theorem S and the
  theorems of the machine apply to it (sec-annex-d-lean-state-ext). -/
theorem treach_sreach {E : Env P} {n0 : Nat} {g : Graph (SV P)} {st : St (SV P)} (h : TReach E n0 g st) :
    SReach g st := by
  induction h with
  | init vals h0 hv _ _ _ => exact .init vals h0 hv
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
  | top body _ _ _ ih => exact .top body ih

/-- **Theorem F' (the memory stays well formed and fresh, with teardowns).** In every state that
  programs of the model reach, effects having teardowns that write state created before, the memory
  cell holds a memory that is well formed (every proxy has a proxyable target of its kind and
  distinct sources of the runtime), fresh for the values of the machine (the sources that
  CreateSource will create have never been written, have no initial value and are not owned), and
  whose next source is at least `n0`; and every stored teardown writes only sources below `n0`
  (sec-createsource, sec-state-proxy-records, sec-runteardown). -/
theorem treach_inv {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) {st : St (SV P)}
    (h : TReach E n0 g st) : SrcOkT (CellOk E n0) (TdWrites n0) st := by
  have hT : ∀ e deps p, g.teardown e deps = some p → TdWrites n0 p := hg.teardown
  have hR : ∀ e st, SrcOkT (CellOk E n0) (TdWrites n0) st → CellOk E n0 (runEff g e st).src.val :=
    fun e st h => cellOk_runEff E n0 g hg e st h.1
  have hD : ∀ p (st : St (SV P)), TdWrites n0 p → CellOk E n0 st.src.val →
      CellOk E n0 (runTd g p st).src.val := fun p st hp h => cellOk_runTd E n0 g p st hp h
  induction h with
  | init vals h0 hv hw hf hn => exact ⟨⟨h0, hv, hw, hf, hn⟩, fun e p hp => by simp [init] at hp⟩
  | get s _ ih => exact ih.congr rfl rfl
  | flushOk n _ hf ih => exact ok_flushOk g hT hR hD n _ _ ih hf
  | flushDepth n _ hf ih => exact ok_flushDepth g hT hR hD n _ _ ih hf
  | flushError n _ hf ih => exact ok_flushError g hT hR hD n _ _ ih hf
  | destroy e _ ih => exact ok_destroyTop g hD e _ ih
  | createTop e _ ih => exact ok_createTop g e _ ih
  | pause e _ ih => exact ok_pause g e _ ih
  | resume e _ ih => exact ok_resume g e _ ih
  | suspend e _ ih => exact ok_suspend g hD e _ ih
  | resumeOwned e _ ih => exact ok_resumeOwned g hT hR hD e _ ih
  | top body hb hgd _ ih => exact cellOk_top E n0 g hg.cell body hb hgd _ ih

/-- **Each run starts from a well-formed, fresh memory, with teardowns.** In every reachable state,
  the memory with which a run of a reaction of any kind starts (steps 2 and 3 of
  sec-updatereaction) and the memory with which a program at the top level starts are well formed
  and fresh for the values of the machine. -/
theorem trun_ok {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) {st : St (SV P)}
    (hr : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (k : RK) :
    WF E (startRun k h) ∧ Fresh (startRun k h) st.src.val ∧ WF E (endRun h) ∧ Fresh (endRun h) st.src.val := by
  obtain ⟨⟨h0, hm0, hw, hf, _⟩, _⟩ := treach_inv hg hr
  rw [hm] at hm0
  cases hm0
  exact ⟨⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩, hf.startRun k, ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩, hf.endRun⟩

/-- **A reaction that reads a missing key depends on it, with teardowns
  (state.proxy.get-missing).** `react_missing_dep` for the states reached when effects have
  teardowns: a run of an effect whose function is a reaction that reads, first, a key that neither
  the proxy nor its target has, of a proxy that the run did not create, records exactly one
  dependency, the source that the read creates. -/
theorem treact_missing_dep {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hv : g.variant = .spec) {st : St (SV P)} (hr : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (e : Nat) (k : RK) (i : Nat) (key : PKey) (r : PR P)
    (hge : g.eff e = react k (M.bind (pget E i key) (fun _ => M.pure ())))
    (hpr : prxAt (startRun k h) i = some r) (hs : srcOf r.sources key = none)
    (hx : tHas E h.objs r.target key = false) (hown : r.born ≠ h.run + 1) :
    sigs ((runEff g e st).effDeps e) = [.src h.nsrc] := by
  rw [react_run_deps g hv e k _ hge st h hm]
  have hf := (trun_ok hg hr hm k).2.1
  have hown' : ownAs (startRun k h) r.born = false := by simp [ownAs, startRun, hown]
  obtain ⟨h1, _⟩ := pget_missing_fresh E g.srcEquals st.src.val (startRun k h) i r key hf hpr hs hx rfl hown'
  have : ((M.bind (pget E i key) (fun _ => M.pure ()) (startRun k h)).exec g.srcEquals st.src.val).2.1 =
      ((pget E i key (startRun k h)).exec g.srcEquals st.src.val).2.1 ++ [] := by
    unfold M.bind
    rw [Prg.exec_bind]
    generalize ((pget E i key (startRun k h)).exec g.srcEquals st.src.val) = q
    obtain ⟨res, acts, σ1⟩ := q
    cases res <;> rfl
  rw [this, List.append_nil, h1]
  rfl

end SvelteReactivity.StateExt.TD
