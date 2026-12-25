/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the reactions whose functions perform
  proxy operations are effects of the machine of `Theorems.lean`, and the theorems of the machine
  hold for them.

  A reaction (`react k body`) reads the memory cell untracked, runs `body` with ActiveReaction of
  kind `k` and a new run number, and writes the memory back. Its Get, looks and Sets are those of
  the machine, so creating a proxy, creating property sources lazily (CreatePropertySource,
  StateProxyHas, StateProxyOwnKeys), and reading and writing proxies inside a reaction are steps of
  the machine. An operation at the top level (an event handler, the initialization of a module,
  sec-reactivity-agent-state) is the same program run outside any reaction (`topRun`).

  Clause references: sec-updatereaction, sec-runeffect, sec-get, sec-set, sec-internalset,
  sec-adddependency, sec-commitdependencies, sec-reactivity-owned-sources,
  sec-reactivity-agent-state, reactivity.inv.no-lost-updates, reactivity.get.dynamic,
  reactivity.get.dedupe.
-/
import SvelteReactivity.StateExtSnapshot

namespace SvelteReactivity.StateExt

open SvelteReactivity

variable {P : Type} [DecidableEq P]

/-- StrictEquals on values (sec-strictequals): primitives by the oracle, `undefined` equal to
  itself, objects by identity (reactivity.equality.object-identity). -/
def xjEq (O : POracle P) : XJ P → XJ P → Bool
  | .prim p, .prim q => O.strictEq p q
  | .undef, .undef => true
  | .ext a, .ext b => decide (a = b)
  | .prx a, .prx b => decide (a = b)
  | .ho a, .ho b => decide (a = b)
  | _, _ => false

/-- [[Equals]] of the sources (sec-createsource, sec-createpropertysource): StrictEquals on
  JavaScript values; a marker, a version and the memory equal only themselves. -/
def svEq (O : POracle P) : SV P → SV P → Bool
  | .js a, .js b => xjEq O a b
  | .missing, .missing => true
  | .ver n, .ver m => decide (n = m)
  | .mem a, .mem b => decide (a = b)
  | _, _ => false

/-- The memory at the start of a run of a reaction of kind `k` (step 2 and 3 of
  sec-updatereaction): ActiveReaction is the reaction, a new run (with no owned source yet), and
  Untracking false. -/
def startRun (k : RK) (h : H P) : H P :=
  { h with rx := some k, run := h.run + 1, untrack := false, owned := [] }

/-- The memory when a run ends: ActiveReaction is null again (step 9 of sec-updatereaction). -/
def endRun (h : H P) : H P := { h with rx := none, untrack := false, owned := [] }

/-- The end of a program: the memory is written back to the memory cell; an exception propagates
  (step 8 of sec-updatereaction). -/
def finish : Res P Unit → Eff (SV P)
  | .ok _ h => .write cell (.mem (endRun h)) .done
  | .err _ h => .write cell (.mem (endRun h)) .throw

/-- The function of a reaction of kind `k` whose body is `body` (sec-updatereaction): it reads
  the memory untracked, runs the body, and writes the memory back. -/
def react (k : RK) (body : M P Unit) : Eff (SV P) :=
  .readU (.src cell) (fun v => match v with
    | .mem h => (body (startRun k h)).toEff finish
    | _ => .done)

/-- A program performed outside any reaction (ActiveReaction null, sec-reactivity-agent-state). -/
def top (body : M P Unit) : Eff (SV P) :=
  .readU (.src cell) (fun v => match v with
    | .mem h => (body (endRun h)).toEff finish
    | _ => .done)

/-- Performs a program outside any reaction on the machine: each read is Get from outside a
  reaction (sec-get: nothing is recorded), each write is Set (sec-set). An exception stops it. -/
def topRun (g : Graph (SV P)) : Eff (SV P) → St (SV P) → St (SV P)
  | .done, st => st
  | .throw, st => st
  | .read s k, st => topRun g (k (get g st.src s st.ds).2) { st with ds := (get g st.src s st.ds).1 }
  | .readU s k, st => topRun g (k (get g st.src s st.ds).2) { st with ds := (get g st.src s st.ds).1 }
  | .write i v k, st => topRun g k (set g st i v)

theorem topRun_reachable (g : Graph (SV P)) : ∀ (p : Eff (SV P)) {st : St (SV P)},
    Reachable g st → Reachable g (topRun g p st)
  | .done, _, h => h
  | .throw, _, h => h
  | .read s k, st, h => topRun_reachable g (k (get g st.src s st.ds).2) (.get s h)
  | .readU s k, st, h => topRun_reachable g (k (get g st.src s st.ds).2) (.get s h)
  | .write i v k, _, h => topRun_reachable g k (.set i v h)

/-- The states of the extended system: from an initial state of the machine whose memory cell holds
  a memory, any steps of the machine (`BStep`: Set, Get, flushes, in which the reactions run their
  proxy programs, destruction, creation, pausing, resuming and suspension of effects) and any
  programs performed outside reactions (sec-reactivity-agent-state). -/
inductive SReach (g : Graph (SV P)) : St (SV P) → Prop
  | init (vals : Nat → SV P) (h0 : H P) : vals cell = .mem h0 → SReach g (init g vals)
  | set {st : St (SV P)} (i : Nat) (v : SV P) : SReach g st → SReach g (set g st i v)
  | get {st : St (SV P)} (s : Sig) : SReach g st → SReach g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St (SV P)} (n : Nat) : SReach g st → flush g n st = .ok st' → SReach g st'
  | flushDepth {st st' : St (SV P)} (n : Nat) : SReach g st → flush g n st = .depthExceeded st' →
      SReach g st'
  | flushError {st st' : St (SV P)} (n : Nat) : SReach g st → flush g n st = .error st' →
      SReach g st'
  | destroy {st : St (SV P)} (e : Nat) : SReach g st → SReach g (destroyTop g e st)
  | createTop {st : St (SV P)} (e : Nat) : SReach g st → SReach g (createTop g e st)
  | pause {st : St (SV P)} (e : Nat) : SReach g st → SReach g (pause g e st)
  | resume {st : St (SV P)} (e : Nat) : SReach g st → SReach g (resume g e st)
  | suspend {st : St (SV P)} (e : Nat) : SReach g st → SReach g (suspend g e st)
  | resumeOwned {st : St (SV P)} (e : Nat) : SReach g st → SReach g (resumeOwned g e st)
  | top {st : St (SV P)} (body : M P Unit) : SReach g st → SReach g (topRun g (top body) st)

/-- **Theorem S (the extended system is the machine).** Every state of the extended system is a
  reachable state of the machine. It holds by construction (a program at the top level is a
  sequence of Get and Set), and the `sx_` theorems below are the theorems of the machine
  instantiated with it: they say nothing specific to proxies. The specific content is Theorem D
  (`react_run_deps`), Theorem W (`top_write_schedules`) and `preach_fresh`. -/
theorem sreach_base {g : Graph (SV P)} {st : St (SV P)} (h : SReach g st) : Reachable g st := by
  induction h with
  | init vals _ _ => exact .init vals
  | set i v _ ih => exact .set i v ih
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
  | top body _ ih => exact topRun_reachable g _ ih

/-- A graph whose deriveds use identity (no derived reads a proxy) and that runs the algorithms of
  the specification satisfies the hypothesis `Graph.Std` of the theorems of the machine. -/
theorem std_of {g : Graph (SV P)} (hv : g.variant = .spec) (hd : g.derEq = none) : g.Std := by
  refine ⟨hv, fun k v w he _ _ => ?_⟩
  simp [Graph.derEquals, hd] at he
  exact he

section theorems
variable {g : Graph (SV P)}

/-- **Theorem H' over the extension (no lost updates).** In every state of the extended system,
  when a flush completes, every effect that is live, not held, not failed and not suspended without
  dependencies is clean and has run, and every dependency that its last run recorded has the
  version and the value that the run read, which is its current value
  (reactivity.inv.no-lost-updates). The effects may be reactions whose functions create proxies,
  read and write them, and create their property sources lazily (`react`). It is Theorem H'
  (`no_lost_updates`) through Theorem S. -/
theorem sx_no_lost_updates (hgr : g.Acyclic) (hrm : g.Std) {st st' : St (SV P)} (hx : SReach g st)
    (n : Nat) (hf : flush g n st = .ok st') (e : Nat) (he : e < g.nEff) (hl : st'.live e = true)
    (hh : e ∉ st'.held) (hs : st'.susp e = false ∨ st'.effDeps e ≠ []) (hfl : e ∉ st'.failed) :
    st'.effStatus e = .clean ∧ st'.effRan e = true ∧
    (∀ d ∈ st'.effDeps e,
      curVer st'.src st'.ds d.sig = d.ver ∧ d.val = trueVal g st'.src d.sig ∧
      (get g st'.src d.sig st'.ds).2 = d.val) ∧
    (∀ s ∈ (g.eff e).pre (trueVal g st'.src),
      lookup (st'.effDeps e) s = some (trueVal g st'.src s) ∧
      (get g st'.src s st'.ds).2 = trueVal g st'.src s) ∧
    ((g.eff e).reachesWrite (trueVal g st'.src) = false →
      ∀ d ∈ st'.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st'.src)) :=
  no_lost_updates hgr hrm (sreach_base hx) n hf e he hl hh hs hfl

/-- **Theorem H over the extension (clean effects saw the current values).** In every state of
  the extended system, a clean effect that exists, has not failed, and is not suspended without
  dependencies, has run, and every dependency that its last run recorded still has the version and
  the value that the run read. It is Theorem H (`clean_effects_current`) through Theorem S. -/
theorem sx_clean_effects_current (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hx : SReach g st)
    (e : Nat) (he : e < g.nEff) (hd : st.dead e = false)
    (hs : st.susp e = false ∨ st.effDeps e ≠ []) (hc : st.effStatus e = .clean) (hfl : e ∉ st.failed) :
    st.effRan e = true ∧ (∀ d ∈ st.effDeps e,
      curVer st.src st.ds d.sig = d.ver ∧ d.val = trueVal g st.src d.sig) ∧
    (∀ s ∈ (g.eff e).pre (trueVal g st.src), lookup (st.effDeps e) s = some (trueVal g st.src s)) ∧
    ((g.eff e).reachesWrite (trueVal g st.src) = false →
      ∀ d ∈ st.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st.src)) :=
  clean_effects_current hgr hrm (sreach_base hx) e he hd hs hc hfl

/-- Theorem G over the extension (no lost effects): a live effect that is not clean is scheduled or
  held (batch.flushsync.applies). -/
theorem sx_dirty_scheduled (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hx : SReach g st)
    (e : Nat) (hl : st.live e = true) (hc : st.effStatus e ≠ .clean) :
    e ∈ st.sched ∨ e ∈ st.held :=
  dirty_scheduled hgr hrm (sreach_base hx) e hl hc

/-- Theorem I over the extension (lifecycle of effects, sec-destroyeffect, sec-runeffect). -/
theorem sx_lifecycle {st : St (SV P)} (hx : SReach g st) :
    Aut.init.run g st.ev = some (aut st) ∧
      ∀ e t, st.td e = some t → ∃ deps, g.teardown e deps = some t :=
  lifecycle (sreach_base hx)

end theorems

/-! ### The dependencies of a run of a reaction -/

/-- AddDependency on lists of signals (sec-adddependency): a signal read again is not recorded
  again (reactivity.get.dedupe). -/
def addSigs : List Sig → List Sig → List Sig
  | acc, [] => acc
  | acc, s :: l => addSigs (if s ∈ acc then acc else acc ++ [s]) l

theorem lookup_isSome_iff {V : Type} : ∀ (l : List (Dep V)) (s : Sig),
    (lookup l s).isSome = true ↔ s ∈ sigs l
  | [], s => by simp [lookup, sigs]
  | d :: l, s => by
    unfold lookup
    by_cases h : d.sig = s
    · simp [h, sigs]
    · have := lookup_isSome_iff l s
      simp only [h, ite_false, this, sigs, List.map_cons, List.mem_cons]
      constructor
      · intro hm; exact Or.inr hm
      · intro hm; rcases hm with hm | hm
        · exact absurd hm.symm h
        · exact hm

theorem sigs_record {V : Type} (acc : List (Dep V)) (s : Sig) (ver : Nat) (x : V) :
    sigs (record acc s ver x) = if s ∈ sigs acc then sigs acc else sigs acc ++ [s] := by
  unfold record
  by_cases h : s ∈ sigs acc
  · have := (lookup_isSome_iff acc s).2 h
    simp [this, h]
  · have : (lookup acc s).isSome = false := by
      cases hl : (lookup acc s).isSome
      · rfl
      · exact absurd ((lookup_isSome_iff acc s).1 hl) h
    have h' : s ∉ List.map (fun x => x.sig) acc := h
    simp only [this, sigs, Bool.false_eq_true, ite_false, List.map_append, List.map_cons,
      List.map_nil, h']

/-- The value of the sources after Set (sec-internalset): unchanged if [[Equals]] finds the value
  equal, the new value otherwise. -/
theorem set_src_val_eq {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V) (st : St V) (i : Nat)
    (v : V) : (set g st i v).src.val =
      if g.srcEquals i v (st.src.val i) = true then st.src.val else fset st.src.val i v := by
  unfold set
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · simp [h]
  · simp only [h]; rfl

/-- **The run of a compiled program.** When the machine runs a program of this model as (part of)
  the function of an effect (sec-updatereaction), each Get reads the current value of its source
  and records the source once (AddDependency), each look records nothing, and each Set changes the
  value as InternalSet does; so the run continues with the result, the sources recorded, and the
  values of the sources, of the run of the program on the values of the machine (`Prg.exec`). -/
theorem execEff_toEff {α : Type} (g : Graph (SV P)) (e : Nat) (fin : α → Eff (SV P)) :
    ∀ (p : Prg (SV P) α) (acc : List (Dep (SV P))) (ws : List Nat) (st : St (SV P)),
    ∃ acc' ws' st', execEff g e (p.toEff fin) acc ws st = execEff g e (fin (p.exec g.srcEquals st.src.val).1) acc' ws' st' ∧
      sigs acc' = addSigs (sigs acc) ((Prg.Act.tracked (p.exec g.srcEquals st.src.val).2.1).map Sig.src) ∧
      st'.src.val = (p.exec g.srcEquals st.src.val).2.2 ∧ st'.exc = st.exc
  | .ret a, acc, ws, st => ⟨acc, ws, st, rfl, by simp [Prg.exec, Prg.Act.tracked, addSigs], rfl, rfl⟩
  | .get s k, acc, ws, st => by
    obtain ⟨acc', ws', st', h1, h2, h3, h4⟩ := execEff_toEff g e fin (k (st.src.val s))
      (record acc (.src s) (curVer st.src st.ds (.src s)) (st.src.val s)) ws st
    refine ⟨acc', ws', st', ?_, ?_, h3, h4⟩
    · simp only [Prg.toEff, execEff, getEff]
      exact h1
    · rw [h2, sigs_record]
      simp [Prg.exec, Prg.Act.tracked, addSigs]
  | .peek s k, acc, ws, st => by
    obtain ⟨acc', ws', st', h1, h2, h3, h4⟩ := execEff_toEff g e fin (k (st.src.val s)) acc ws st
    refine ⟨acc', ws', st', ?_, ?_, h3, h4⟩
    · simp only [Prg.toEff, execEff, getU]
      exact h1
    · rw [h2]; simp [Prg.exec, Prg.Act.tracked]
  | .set s v k, acc, ws, st => by
    have hv : (setBy g e st s v).src.val = _ := set_src_val_eq g st s v
    obtain ⟨acc', ws', st', h1, h2, h3, h4⟩ := execEff_toEff g e fin k acc
      (if ¬ g.srcEquals s v (st.src.val s) = true ∧ (setBy g e st s v).effStatus e = .clean then ws ++ [s] else ws)
      (setBy g e st s v)
    rw [hv] at h1 h2 h3
    refine ⟨acc', ws', st', ?_, ?_, ?_, ?_⟩
    · simp only [Prg.toEff, execEff]
      rw [h1]; simp only [Prg.exec]
    · rw [h2]; simp [Prg.exec, Prg.Act.tracked]
    · rw [h3]; simp only [Prg.exec]
    · rw [h4, setBy_exc]

theorem execEff_finish (g : Graph (SV P)) (e : Nat) (r : Res P Unit) (acc : List (Dep (SV P)))
    (ws : List Nat) (st : St (SV P)) : (execEff g e (finish r) acc ws st).2.1 = acc := by
  cases r <;> simp [finish, execEff]

theorem selfInval_effDeps {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V) (e : Nat) :
    ∀ (ws : List Nat) (st : St V), (selfInval e ws st).effDeps = st.effDeps
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).effDeps = st.effDeps
    rw [selfInval_effDeps g e ws]
    unfold siStep scheduleEffect
    split
    · rfl
    · split <;> rfl

/-- **The dependencies of a reaction (Theorem D).** A run of an effect whose function is a reaction
  (`react k body`, sec-runeffect, sec-updatereaction) records as its dependencies ([[Deps]],
  sec-commitdependencies) exactly the sources that its body reads with Get, in the order of their
  first read and each once (reactivity.get.dynamic, reactivity.get.dedupe), when the body runs on
  the memory of the memory cell and the values of the sources of the machine: what a proxy
  operation reads in a reaction (StateProxyGet, StateProxyHas, StateProxyOwnKeys, CreateStateProxy,
  CreatePropertySource) is what the reaction depends on. The lookups, the reads of owned sources and
  the reads inside `untrack` are not dependencies. This holds whether the body completes or throws. -/
theorem react_run_deps (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (body : M P Unit) (hge : g.eff e = react k body) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) :
    sigs ((runEff g e st).effDeps e) =
      addSigs [] ((Prg.Act.tracked ((body (startRun k h)).exec g.srcEquals st.src.val).2.1).map Sig.src) := by
  have hex : (execEff g e (g.eff e) [] [] (runStart e st)).2.1 = (execEff g e
      ((body (startRun k h)).toEff finish) [] [] (runStart e st)).2.1 := by
    rw [hge]
    simp only [react, execEff, getU]
    have : (runStart e st).src.val cell = .mem h := hm
    rw [this]
  obtain ⟨acc', ws', st', h1, h2, _, _⟩ := execEff_toEff g e finish (body (startRun k h)) [] []
    (runStart e st)
  rw [h1, execEff_finish] at hex
  have hacc : (execEff g e (g.eff e) [] [] (runStart e st)).2.1 = acc' := hex
  have hsig : sigs acc' = addSigs [] ((Prg.Act.tracked ((body (startRun k h)).exec g.srcEquals st.src.val).2.1).map Sig.src) := by
    rw [h2]; rfl
  rw [← hsig]
  unfold runEff
  generalize hr : execEff g e (g.eff e) [] [] (runStart e st) = r at hacc
  rw [← hacc]
  dsimp only
  by_cases hx : r.1.exc = true
  · simp [hx, commitAbrupt, commitVers, hv]
  · simp only [hx, Bool.false_eq_true, ite_false]
    have hc : (commitEff g e r.2.1 r.1).effDeps e = r.2.1 := by simp [commitEff, commitVers, hv]
    have hs : (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)).effDeps e = r.2.1 := by
      unfold selfInvalIf
      split
      · rw [selfInval_effDeps g]; exact hc
      · exact hc
    unfold recheck
    split
    · simp only [scheduleEffect]; rw [hs]
    · rw [hs]

end SvelteReactivity.StateExt
