/-
  Annex D.1, chapters 04 and 06 on the machine (sec-annex-d-lean-rows-04-06): state across
  modules.

  A Svelte module (sec-state-modules) is evaluated once, at the top level, outside any reaction
  (sec-reactivity-agent-state), by the host's module map: every later import of the same module
  receives the same exports (ECMA-262 16.2.1.5, a module record is evaluated at most once; ECMAScript
  is not modelled, the module map is). The model has:
  * the module map `Reg` (each module evaluated, with the exports of its evaluation, or `none` when it
    threw), whose evaluations are programs of the model at the top level of the machine (`top`);
  * reachable states `MReach`: the steps of `TReach` (effects with teardowns, flushes, programs at
    the top level) and the evaluation of a module that is not yet in the map;
  * component instances are effects of the machine whose functions are reactions (`react`) that read
    the exported state variables, wherever the read occurs in their bodies.

  Main results:
  * `mreach_inv` (first part): the map never holds a module twice, so each module is evaluated at
    most once and every import returns the exports of that one evaluation (`import_cached`): one
    state variable per declaration, shared by every instance (state.module.shared). Both hold by the
    construction of `importM` (the map is the model of the host's module map); they are not counted
    as results;
  * `mreach_exports`: in every reachable state, every exported source exists in the memory
    (`CellOk`): it stays below the memory's next source, so no later run owns it;
  * `module_dep`: in every reachable state, a run of any instance's reaction that reads an exported
    state variable records it as a dependency (Theorem D with `Rows46Track.lean`;
    state.module.shared). Properties of an exported state proxy whose sources are created by the
    reading reaction (state.module.import-reactive) are not covered;
  * `module_write_reruns`: in every reachable state, a program at the top level of any instance (an
    event handler) that changes an exported state variable schedules every live effect, of every
    instance, that depends on it (Theorem W; state.module.shared), and `module_shared_runs` gives
    this for an assignment of a primitive by `setVar`. The dependency is a hypothesis of
    `module_shared_runs`: `module_dep` establishes it for a run, but the state after a single run is
    not a step of `MReach` (runs happen inside flushes), so the two are not composed.

  Clause references: sec-state-modules, sec-state-modules-runtime, sec-state-variables, sec-get,
  sec-set, sec-createsource, sec-reactivity-owned-sources, sec-reactivity-agent-state,
  sec-updatereaction, sec-markreactions, state.module.declarations, state.module.shared,
  state.passing.proxy.
-/
import SvelteReactivity.Rows46Track

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### Helpers -/

/-- Every program satisfies the trivial property on every path (sec-annex-d-lean-state-ext). -/
theorem Prg.All.true {S α : Type} : ∀ (p : Prg S α), p.All (fun _ => True)
  | .ret _ => trivial
  | .get _ k => fun v => Prg.All.true (k v)
  | .peek _ k => fun v => Prg.All.true (k v)
  | .set _ _ k => Prg.All.true k

/-- The results of a sequence are those of its second operation, or an exception of the first
  (sec-reactivity-error-operations). -/
theorem all_bind_last {α β : Type} (m : M P α) (f : α → M P β) (Q : Res P β → Prop)
    (hf : ∀ a h, (f a h).All Q) (herr : ∀ e h, Q (.err e h)) : ∀ h, (M.bind m f h).All Q := by
  intro h
  unfold M.bind
  refine Prg.All.bind (Q := fun _ => True) (fun r _ => ?_) _ (Prg.All.true _)
  cases r with
  | ok a h' => exact hf a h'
  | err e h' => exact herr e h'

/-- What a teardown may write grows with the bound (sec-runteardown). -/
theorem writesIn_mono {V : Type} {R R' : Nat → Prop} (hr : ∀ i, R i → R' i) :
    ∀ (p : Eff V), WritesIn R p → WritesIn R' p
  | .done, _ => trivial
  | .throw, _ => trivial
  | .read _ k, h => fun v => writesIn_mono hr (k v) (h v)
  | .readU _ k, h => fun v => writesIn_mono hr (k v) (h v)
  | .write i _ k, h => ⟨hr i h.1, writesIn_mono hr k h.2⟩

theorem tdWrites_mono {n0 n : Nat} (hn : n0 ≤ n) (p : Eff (SV P)) (h : TdWrites n0 p) : TdWrites n p :=
  writesIn_mono (fun i hi => ⟨hi.1, Nat.lt_of_lt_of_le hi.2 hn⟩) p h

/-- A graph whose teardowns write below `n0` writes below every larger bound (sec-runteardown). -/
theorem tgraph_mono {E : Env P} {n0 n : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) (hn : n0 ≤ n) :
    TGraph E n g :=
  ⟨hg.eff, fun e deps p hp => tdWrites_mono hn p (hg.teardown e deps p hp), hg.cell⟩

/-! ### One step of the machine -/

/-- One step of the states that programs reach with teardowns (`TReach`, sec-reactivity-agent-state):
  Get outside a reaction, a flush (whatever its end), the destruction, creation, pausing, resuming
  and suspension of effects, and a program at the top level that keeps the memory fresh and well
  formed. -/
inductive TStep (E : Env P) (g : Graph (SV P)) : St (SV P) → St (SV P) → Prop
  | get {st : St (SV P)} (s : Sig) : TStep E g st { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }
  | flushOk {st st' : St (SV P)} (n : Nat) : flush g n st = .ok st' → TStep E g st st'
  | flushDepth {st st' : St (SV P)} (n : Nat) : flush g n st = .depthExceeded st' → TStep E g st st'
  | flushError {st st' : St (SV P)} (n : Nat) : flush g n st = .error st' → TStep E g st st'
  | destroy {st : St (SV P)} (e : Nat) : TStep E g st (destroyTop g e st)
  | createTop {st : St (SV P)} (e : Nat) : TStep E g st (createTop g e st)
  | pause {st : St (SV P)} (e : Nat) : TStep E g st (pause g e st)
  | resume {st : St (SV P)} (e : Nat) : TStep E g st (resume g e st)
  | suspend {st : St (SV P)} (e : Nat) : TStep E g st (suspend g e st)
  | resumeOwned {st : St (SV P)} (e : Nat) : TStep E g st (resumeOwned g e st)
  | top {st : St (SV P)} (body : M P Unit) : FreshOp body → Good E body →
      TStep E g st (topRun g (top body) st)

theorem TStep.treach {E : Env P} {n0 : Nat} {g : Graph (SV P)} {st st' : St (SV P)}
    (hs : TStep E g st st') (hr : TReach E n0 g st) : TReach E n0 g st' := by
  cases hs with
  | get s => exact .get s hr
  | flushOk n hf => exact .flushOk n hr hf
  | flushDepth n hf => exact .flushDepth n hr hf
  | flushError n hf => exact .flushError n hr hf
  | destroy e => exact .destroy e hr
  | createTop e => exact .createTop e hr
  | pause e => exact .pause e hr
  | resume e => exact .resume e hr
  | suspend e => exact .suspend e hr
  | resumeOwned e => exact .resumeOwned e hr
  | top body hb hg => exact .top body hb hg hr

/-- **Every step keeps every larger bound of the memory (sec-createsource).** From a reachable state
  whose memory cell holds a well-formed, fresh memory with at least `n` sources (`n ≥ n0`), every
  step reaches a state whose memory cell still does: sources are never removed and the next source
  only grows. -/
theorem tstep_cellOk {E : Env P} {n0 n : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) (hn : n0 ≤ n)
    {st st' : St (SV P)} (hr : TReach E n0 g st) (hc : CellOk E n st.src.val) (hs : TStep E g st st') :
    CellOk E n st'.src.val := by
  have hT0 := (treach_inv hg hr).2
  have hgn := tgraph_mono hg hn
  have hS : SrcOkT (CellOk E n) (TdWrites n0) st := ⟨hc, hT0⟩
  have hT : ∀ e deps p, g.teardown e deps = some p → TdWrites n0 p := hg.teardown
  have hR : ∀ e st, SrcOkT (CellOk E n) (TdWrites n0) st → CellOk E n (runEff g e st).src.val :=
    fun e st h => cellOk_runEff E n g hgn e st h.1
  have hD : ∀ p (st : St (SV P)), TdWrites n0 p → CellOk E n st.src.val →
      CellOk E n (runTd g p st).src.val :=
    fun p st hp h => cellOk_runTd E n g p st (tdWrites_mono hn p hp) h
  cases hs with
  | get s => exact hc
  | flushOk k hf => exact (TD.ok_flushOk g hT hR hD k _ _ hS hf).1
  | flushDepth k hf => exact (TD.ok_flushDepth g hT hR hD k _ _ hS hf).1
  | flushError k hf => exact (TD.ok_flushError g hT hR hD k _ _ hS hf).1
  | destroy e => exact (TD.ok_destroyTop g hD e _ hS).1
  | createTop e => exact (TD.ok_createTop g e _ hS).1
  | pause e => exact (TD.ok_pause g e _ hS).1
  | resume e => exact (TD.ok_resume g e _ hS).1
  | suspend e => exact (TD.ok_suspend g hD e _ hS).1
  | resumeOwned e => exact (TD.ok_resumeOwned g hT hR hD e _ hS).1
  | top body hb hgd =>
    exact (cellOk_top E n g hg.cell body hb hgd st ⟨hc, fun e p hp => tdWrites_mono hn p (hT0 e p hp)⟩).1

/-! ### Modules -/

/-- The evaluation of a module as a program at the top level: its body, whose result (the sources of
  its exported state variables) the module map records (sec-state-modules). -/
def modTop (b : M P (List Nat)) : M P Unit := M.bind b (fun _ => M.pure ())

/-- The exports of an evaluation are sources of the memory it leaves (sec-createsource): an exported
  state variable is a source that CreateSource created, below the next source. -/
def ExportsBelow (b : M P (List Nat)) : Prop :=
  ∀ h, (b h).All (fun r => match r with
    | .ok xs h' => ∀ x ∈ xs, x < h'.nsrc
    | .err _ _ => True)

/-- The modules of a program: for each module identifier, the body of the module (its top level),
  which keeps the memory fresh and well formed and whose exports are sources it leaves
  (sec-state-modules). -/
structure Mods (E : Env P) where
  body : Nat → M P (List Nat)
  fresh : ∀ m, FreshOp (body m)
  good : ∀ m, Good E (body m)
  below : ∀ m, ExportsBelow (body m)

/-- The module map of the host: the modules evaluated, in order, with the exports of their
  evaluation, or `none` when the evaluation threw (ECMA-262 records the error, and a later import
  rethrows it without evaluating the module again) (sec-state-modules). -/
abbrev Reg := List (Nat × Option (List Nat))

/-- The entry of a module in the map (sec-state-modules). -/
def regFind : Reg → Nat → Option (Option (List Nat))
  | [], _ => none
  | (m', r) :: l, m => if m' = m then some r else regFind l m

/-- The exports of the evaluation of `b` from the state `st` (the result of its run on the values of
  the machine) (sec-state-modules). -/
def evalRes (g : Graph (SV P)) (st : St (SV P)) (b : M P (List Nat)) : Option (List Nat) :=
  match st.src.val cell with
  | .mem h => match ((b (endRun h)).exec g.srcEquals st.src.val).1 with
    | .ok xs _ => some xs
    | .err _ _ => none
  | _ => none

/-- `import` of module `m` by the host (sec-state-modules): if the map has it, the same result and
  the same state; otherwise the module is evaluated at the top level and recorded. -/
def importM {E : Env P} (D : Mods E) (g : Graph (SV P)) (reg : Reg) (st : St (SV P)) (m : Nat) :
    Reg × St (SV P) × Option (List Nat) :=
  match regFind reg m with
  | some r => (reg, st, r)
  | none => (reg ++ [(m, evalRes g st (D.body m))], topRun g (top (modTop (D.body m))) st,
      evalRes g st (D.body m))

/-- The states of a program with modules: from an initial state of `TReach`, the steps of the
  machine and the imports of the host (sec-state-modules, sec-reactivity-agent-state). -/
inductive MReach (E : Env P) (n0 : Nat) (g : Graph (SV P)) (D : Mods E) : Reg → St (SV P) → Prop
  | init (vals : Nat → SV P) (h0 : H P) : vals cell = .mem h0 → WF E h0 → Fresh h0 vals →
      n0 ≤ h0.nsrc → MReach E n0 g D [] (init g vals)
  | step {reg : Reg} {st st' : St (SV P)} : MReach E n0 g D reg st → TStep E g st st' →
      MReach E n0 g D reg st'
  | imp {reg : Reg} {st : St (SV P)} (m : Nat) : MReach E n0 g D reg st →
      MReach E n0 g D (importM D g reg st m).1 (importM D g reg st m).2.1

theorem fresh_modTop {b : M P (List Nat)} (hb : FreshOp b) : FreshOp (modTop b) :=
  FreshOp.bind hb (fun _ => FreshOp.pure _)

theorem good_modTop {E : Env P} {b : M P (List Nat)} (hb : Good E b) : Good E (modTop b) :=
  Good.bind hb (fun _ => Good.pure _)

/-- The states of a program with modules are states of `TReach`, so Theorems F', S, D and W apply to
  them. -/
theorem mreach_treach {E : Env P} {n0 : Nat} {g : Graph (SV P)} {D : Mods E} {reg : Reg}
    {st : St (SV P)} (h : MReach E n0 g D reg st) : TReach E n0 g st := by
  induction h with
  | init vals h0 hv hw hf hn => exact .init vals h0 hv hw hf hn
  | step _ hs ih => exact hs.treach ih
  | imp m _ ih =>
    unfold importM
    split
    · exact ih
    · exact .top _ (fresh_modTop (D.fresh m)) (good_modTop (D.good m)) ih

/-- The evaluation of a module leaves a memory in which its exports exist (sec-createsource). -/
theorem cellOk_import {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (b : M P (List Nat)) (hb : FreshOp b) (hgd : Good E b) (hx : ExportsBelow b) {st : St (SV P)}
    (hr : TReach E n0 g st) (xs : List Nat) (he : evalRes g st b = some xs) :
    ∀ x ∈ xs, CellOk E (max n0 (x + 1)) (topRun g (top (modTop b)) st).src.val := by
  intro x hxm
  obtain ⟨⟨h0, hm, hw, hf, hn⟩, _⟩ := treach_inv hg hr
  unfold evalRes at he
  rw [hm] at he
  simp only at he
  simp only [top, topRun]
  have : (SvelteReactivity.get g st.src (.src cell) st.ds).2 = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨st', h1, h2, _⟩ := topRun_toEff g finish (modTop b (endRun h0))
    { st with ds := (SvelteReactivity.get g st.src (.src cell) st.ds).1 }
  rw [h1]
  have hwe : WF E (endRun h0) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  have hok := body_ok E b hb hgd g.srcEquals st.src.val (endRun h0) hwe hf.endRun
  have hbelow := Prg.All.exec g.srcEquals st.src.val _ (hx (endRun h0))
  have hs' : st'.src.val = ((modTop b (endRun h0)).exec g.srcEquals st.src.val).2.2 := h2
  have hexec : (modTop b (endRun h0)).exec g.srcEquals st.src.val =
      (match ((b (endRun h0)).exec g.srcEquals st.src.val).1 with
        | .ok _ h' => Res.ok () h'
        | .err e h' => Res.err e h',
       ((b (endRun h0)).exec g.srcEquals st.src.val).2.1,
       ((b (endRun h0)).exec g.srcEquals st.src.val).2.2) := by
    unfold modTop M.bind
    rw [Prg.exec_bind]
    generalize (b (endRun h0)).exec g.srcEquals st.src.val = q
    obtain ⟨res, acts, σ1⟩ := q
    cases res <;> simp [Prg.exec, M.pure]
  rw [hexec] at hs' ⊢
  generalize hq : (b (endRun h0)).exec g.srcEquals st.src.val = q at hok hbelow hs' he
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h' => simp at he
  | ok ys h' =>
    simp only [Option.some.injEq] at he
    subst he
    obtain ⟨hw1, hf1, hn1⟩ := hok
    simp only [Res.mem] at hw1 hf1 hn1
    have hx1 : x < h'.nsrc := hbelow x hxm
    have hn' : max n0 (x + 1) ≤ h'.nsrc := by
      have : n0 ≤ h'.nsrc := Nat.le_trans hn hn1
      omega
    simp only [finish, topRun]
    rw [set_src_val_eq, hs']
    exact cellOk_finish E _ g hg.cell σ1 h' hw1 hf1 hn'

/-- `regFind` finds exactly the modules of the map (sec-state-modules). -/
theorem regFind_none_iff : ∀ (reg : Reg) (m : Nat), regFind reg m = none ↔ m ∉ reg.map (·.1)
  | [], m => by simp [regFind]
  | (m', r) :: l, m => by
    unfold regFind
    by_cases h : m' = m
    · simp [h]
    · simp only [h, ite_false, regFind_none_iff l m, List.map_cons, List.mem_cons]
      constructor
      · intro hn hc; rcases hc with hc | hc
        · exact h hc.symm
        · exact hn hc
      · intro hn hc; exact hn (Or.inr hc)

/-- **Theorem MOD (a module is evaluated once and its state exists in every later state;
  state.module.shared, state.module.declarations).** In every state of a program with modules, the
  module map holds each module at most once (the host evaluated it at most once, so each state
  variable of its top level was created once), and every source exported by an evaluation that
  completed is below the next source of the memory in the memory cell, which is well formed and
  fresh. -/
theorem mreach_inv {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g) {D : Mods E}
    {reg : Reg} {st : St (SV P)} (h : MReach E n0 g D reg st) :
    (reg.map (·.1)).Nodup ∧
      ∀ m xs, (m, some xs) ∈ reg → ∀ x ∈ xs, CellOk E (max n0 (x + 1)) st.src.val := by
  induction h with
  | init vals h0 hv hw hf hn => exact ⟨List.nodup_nil, fun m xs hm => absurd hm List.not_mem_nil⟩
  | step hr hs ih =>
    refine ⟨ih.1, fun m xs hm x hx => ?_⟩
    exact tstep_cellOk hg (Nat.le_max_left _ _) (mreach_treach hr) (ih.2 m xs hm x hx) hs
  | @imp reg st m hr ih =>
    have htr := mreach_treach hr
    unfold importM
    split
    · exact ih
    · rename_i hnone
      refine ⟨?_, fun m' xs hm x hx => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨ih.1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        intro hab; subst hab
        exact (regFind_none_iff reg _).mp hnone ha
      · rcases List.mem_append.mp hm with hm | hm
        · exact tstep_cellOk hg (Nat.le_max_left _ _) htr (ih.2 m' xs hm x hx)
            (.top _ (fresh_modTop (D.fresh m)) (good_modTop (D.good m)))
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, he⟩ := hm
          exact cellOk_import hg (D.body m') (D.fresh m') (D.good m') (D.below m') htr xs he.symm x hx

/-- **Every import of an evaluated module returns the same exports and evaluates nothing
  (state.module.shared).** Importing a module that the map has returns the exports of its one
  evaluation and leaves the map and the machine unchanged. This is the definition of `importM` (the
  host's module map, ECMA-262 16.2.1.5), stated for reference; it is not a result about the
  machine. -/
theorem import_cached {E : Env P} {D : Mods E} {g : Graph (SV P)} (reg : Reg) (st : St (SV P)) (m : Nat)
    (r : Option (List Nat)) (hm : regFind reg m = some r) :
    importM D g reg st m = (reg, st, r) := by
  simp [importM, hm]

/-- The exports in the map are those of the map's entry (sec-state-modules). -/
theorem regFind_mem : ∀ (reg : Reg) (m : Nat) (r : Option (List Nat)), regFind reg m = some r → (m, r) ∈ reg
  | [], _, _, h => by simp [regFind] at h
  | (m', r') :: l, m, r, h => by
    unfold regFind at h
    split at h
    · rename_i hm; cases h; subst hm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (regFind_mem l m r h)

/-- **An instance that reads an exported state variable depends on it, in every state
  (state.module.shared).** In every state of a program with modules,
  for every module in the map whose evaluation completed and every exported source `x`, a run of an
  effect (any component instance) whose function is a reaction that reads `x`, after operations that
  keep the run and complete, records `x` as a dependency: the state of the module is not owned by the
  run, because the module created it before the run started. -/
theorem module_dep {α β : Type} {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hv : g.variant = .spec) {D : Mods E} {reg : Reg} {st : St (SV P)} (hr : MReach E n0 g D reg st)
    (m : Nat) (xs : List Nat) (hm : (m, some xs) ∈ reg) (x : Nat) (hx : x ∈ xs) (e : Nat) (k : RK)
    (pre : M P α) (hk : Keeps pre) (rd : M P β) (rest : β → M P Unit)
    (hrd : ∀ h', Tracks x h' → StartsGet x (rd h'))
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind rd rest))) {h : H P}
    (hmc : st.src.val cell = .mem h)
    (hok : ∃ a h1, ((pre (startRun k h)).exec g.srcEquals st.src.val).1 = .ok a h1) :
    Sig.src x ∈ sigs ((runEff g e st).effDeps e) := by
  obtain ⟨h', hm', _, _, hn⟩ := (mreach_inv hg hr).2 m xs hm x hx
  rw [hmc] at hm'; cases hm'
  have : x < h.nsrc := by have := Nat.le_max_right n0 (x + 1); omega
  exact react_reads_dep g hv e k pre hk rd rest x hrd hge st h hmc this hok

/-- **A write by any instance re-runs the readers of every instance (state.module.shared).** In
  every state of a program with modules, a program at the top level (an event handler of any
  component instance) whose run changes an exported state variable schedules every live effect not
  held by a batch that depends on it, whichever instance it belongs to, so the next flush re-runs
  them (Theorem W). -/
theorem module_write_reruns {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std)
    {D : Mods E} {reg : Reg} {st : St (SV P)} (hr : MReach E n0 g D reg st) {h : H P}
    (hm : st.src.val cell = .mem h) (body : M P Unit) (x : Nat)
    (hc : (body (endRun h)).Changes g.srcEquals x st.src.val) (insts : List Nat)
    (hins : ∀ e ∈ insts, e < g.nEff ∧ st.live e = true ∧ e ∉ st.held ∧ ∃ d ∈ st.effDeps e, d.sig = .src x) :
    ∀ e ∈ insts, e ∈ (topRun g (top body) st).sched := by
  intro e he
  obtain ⟨h1, h2, h3, h4⟩ := hins e he
  exact top_write_schedules hgr hrm (treach_sreach (mreach_treach hr)) hm body x e h1 h2 h3 h4 hc

/-- An assignment of a state variable of the module at the top level with a value that [[Equals]]
  finds different changes it (sec-state-variables, sec-set step 1), when the variable exists. -/
theorem setVar_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (x : Nat) (p : P) (hrx : h.rx = none) (hlt : x < h.nsrc) (hne : eq x (.js (.prim p)) (σ x) = false)
    (hun : σ x = .unset → M.initOf h.inits x ≠ .js (.prim p)) (raw : Bool) :
    (setVar E x raw (.prim p) h).Changes eq x σ := by
  have hcm := checkMutation_ok h x (Or.inl hrx)
  have hni : ¬ (σ x = .unset ∧ M.resolve h x (σ x) = .js (.prim p)) := by
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact hun h1 h2
  cases raw <;>
  simp only [setVar, M.bind_eq, M.bind, hcm, Prg.bind, ↓reduceIte, M.pureStd_app, M.setS, Prg.Changes,
    proxify, proxifyO, isStateProxy, kindOf, M.pure, hlt, hni, not_false_eq_true, and_self,
    Bool.false_eq_true, true_and] <;>
  exact Or.inl hne

/-- **An assignment of an exported state variable schedules its readers (state.module.shared).**
  In every state of a program with modules, let `x` be a state variable exported by a module that
  the host evaluated. An assignment `x = p` of a primitive that [[Equals]] finds different from the
  current value, made at the top level by any instance, schedules every live effect, not held by a
  batch, whose dependencies contain `x`, whichever instance it belongs to. The dependency is a
  hypothesis (`hd`); `module_dep` shows that a run that reads `x` records it. -/
theorem module_shared_runs {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {D : Mods E} {reg : Reg}
    {st : St (SV P)} (hr : MReach E n0 g D reg st) (m : Nat) (xs : List Nat)
    (hm : (m, some xs) ∈ reg) (x : Nat) (hx : x ∈ xs) {h : H P} (hmc : st.src.val cell = .mem h)
    (p : P) (hne : g.srcEquals x (.js (.prim p)) (st.src.val x) = false)
    (hun : st.src.val x = .unset → M.initOf h.inits x ≠ .js (.prim p)) (raw : Bool)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : Sig.src x ∈ sigs (st.effDeps e)) :
    e ∈ (topRun g (top (setVar E x raw (.prim p))) st).sched := by
  obtain ⟨h', hm', _, _, hn⟩ := (mreach_inv hg hr).2 m xs hm x hx
  rw [hmc] at hm'; cases hm'
  have hlt : x < h.nsrc := by have := Nat.le_max_right n0 (x + 1); omega
  have hd' : ∃ d ∈ st.effDeps e, d.sig = .src x := by
    unfold sigs at hd
    obtain ⟨d, hdm, hds⟩ := List.mem_map.mp hd
    exact ⟨d, hdm, hds⟩
  refine module_write_reruns hgr hrm hr hmc _ x ?_ [e] (by simpa using ⟨he, hl, hh, hd'⟩) e
    (List.mem_singleton_self e)
  exact setVar_changes E g.srcEquals st.src.val (endRun h) x p rfl hlt hne hun raw

/-! ### A module that exports one state variable -/

/-- A module whose top level is `export const x = $state(v)` (or `$state.raw`): it creates one state
  variable and exports it (sec-state-variables). -/
def oneVar (E : Env P) (raw : Bool) (v : XJ P) : M P (List Nat) :=
  M.bind (stateVar E raw v) (fun x => M.pure [x])

/-- `$state(v)` returns a source below the next source of the memory it leaves (sec-createsource). -/
theorem stateVar_below (E : Env P) (raw : Bool) (v : XJ P) (h : H P) :
    (stateVar E raw v h).All (fun r => match r with
      | .ok x h' => x < h'.nsrc
      | .err _ _ => True) := by
  unfold stateVar
  simp only [M.bind_eq]
  have hn : ∀ (pv : XJ P) (h1 : H P), (M.bind M.getH (fun h => M.newSrc (P := P) (SV.js pv) (inReaction h)) h1).All
      (fun r => match r with
        | .ok x h' => x < h'.nsrc
        | .err _ _ => True) := by
    intro pv h1
    simp [M.bind, M.getH, M.newSrc, Prg.bind, Prg.All]
  split
  · exact hn v h
  · exact all_bind_last (Q := fun r => match r with
      | .ok x h' => x < h'.nsrc
      | .err _ _ => True) _ _ hn (fun _ _ => trivial) h

/-- A module that exports one state variable exports a source of the memory (`ExportsBelow`). -/
theorem oneVar_below (E : Env P) (raw : Bool) (v : XJ P) : ExportsBelow (oneVar E raw v) := by
  intro h
  unfold oneVar M.bind
  refine Prg.All.bind (Q := fun r => match r with
      | .ok x h' => x < h'.nsrc
      | .err _ _ => True) (fun r hr => ?_) _ (stateVar_below E raw v h)
  cases r with
  | ok x h' => simp only [M.pure, Prg.All]; intro y hy; simp at hy; subst hy; exact hr
  | err e h' => trivial

end SvelteReactivity.StateExt.Rows46
