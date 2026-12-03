/-
  Annex D.1, reactivity values: the operations on state proxies, class instances, module state
  and snapshots performed on the machine of `Theorems.lean`, and the theorems of the machine
  for the extended system.

  An operation of `ValuesProxy.lean` performed by code outside any reaction (an event handler,
  the initialization of a component or of a module between flushes, sec-reactivity-agent-state)
  is, for the machine, the sequence of Get, Set and CreateSource operations on sources that it
  returns (`runActs`): a state proxy, a class instance with state fields and the state of a
  module are sources and nothing else (sec-state-proxy-records, sec-state-fields-runtime-client,
  sec-state-modules-runtime). So every state that the extended system reaches is a reachable
  state of the machine (`xreach_base`), and the theorems of the machine hold for it.
-/
import SvelteReactivity.ValuesProxy

namespace SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-- The sources of the graph use the [[Equals]] of the model: StrictEquals on JavaScript values
  (sec-createsource, sec-createpropertysource). -/
def ValEq (O : PrimOracle P) (g : Graph (Val P)) : Prop := g.srcEq = some (fun _ => valEq O)

/-- An operation on sources performed on the machine, from outside any reaction: Get (sec-get),
  Set (sec-set), and CreateSource(v) (sec-createsource) of a source numbered by the
  reactive layer, which the machine performs as a Set to `~missing~` followed by a Set to `v`,
  so that the source has the value `v` whatever value the machine had for it. -/
def runAct (g : Graph (Val P)) (st : St (Val P)) : Act P → St (Val P)
  | .get i => { st with ds := (get g st.src (.src i) st.ds).1 }
  | .set i v => set g st i v
  | .create i v => set g (set g st i .missing) i v

/-- A list of operations on sources, in order (sec-get, sec-set, sec-createsource). -/
def runActs (g : Graph (Val P)) (st : St (Val P)) (l : List (Act P)) : St (Val P) :=
  l.foldl (runAct g) st

theorem runActs_reachable (g : Graph (Val P)) : ∀ (l : List (Act P)) {st : St (Val P)},
    Reachable g st → Reachable g (runActs g st l)
  | [], _, h => h
  | a :: l, st, h => by
    show Reachable g (runActs g (runAct g st a) l)
    apply runActs_reachable g l
    cases a with
    | get i => exact .get (.src i) h
    | set i v => exact .set i v h
    | create i v => exact .set i v (.set i .missing h)

theorem set_src_val (O : PrimOracle P) (g : Graph (Val P)) (hg : ValEq O g) (st : St (Val P))
    (i : Nat) (v : Val P) : (set g st i v).src.val = σset O st.src.val i v := by
  unfold ValEq at hg
  unfold set σset
  have he : g.srcEquals i v (st.src.val i) = valEq O v (st.src.val i) := by
    simp [Graph.srcEquals, hg]
  rw [he]
  by_cases h : valEq O v (st.src.val i) = true
  · simp [h]
  · simp only [h]; rfl

/-- CreateSource(v) as two Sets gives the source the value `v`. -/
theorem σset_create (O : PrimOracle P) (σ : Nat → Val P) (i : Nat) (v : Val P) :
    σset O (σset O σ i .missing) i v = fset σ i v := by
  have h1 : σset O σ i .missing = fset σ i .missing := by
    funext j
    unfold σset
    by_cases hm : σ i = .missing
    · have : valEq O Val.missing (σ i) = true := by simp [hm, valEq]
      simp only [this, ite_true]
      by_cases hj : j = i
      · subst hj; simp [fset, hm]
      · simp [fset, hj]
    · have : valEq O Val.missing (σ i) = false := by
        cases h : σ i <;> simp_all [valEq]
      simp [this]
  rw [h1]
  funext j
  unfold σset
  by_cases hv : v = .missing
  · subst hv
    have : valEq O Val.missing (fset σ i Val.missing i) = true := by simp [valEq]
    simp only [this, ite_true]
  · have : valEq O v (fset σ i Val.missing i) = false := by
      cases v <;> simp_all [valEq]
    simp only [this]
    by_cases hj : j = i
    · subst hj; simp [fset]
    · simp [fset, hj]

theorem runAct_src_val (O : PrimOracle P) (g : Graph (Val P)) (hg : ValEq O g) (st : St (Val P))
    (a : Act P) : (runAct g st a).src.val = stepσ O st.src.val a := by
  cases a with
  | get i => rfl
  | set i v => exact set_src_val O g hg st i v
  | create i v =>
    show (set g (set g st i .missing) i v).src.val = fset st.src.val i v
    rw [set_src_val O g hg, set_src_val O g hg, σset_create]

/-- **The values of the sources agree.** After the machine performs the operations on sources
  of the reactive layer, each source has the value that the reactive layer computed for it:
  `applyσ` of the operations, which is `Ctx.val` (sec-internalset). -/
theorem runActs_src_val (O : PrimOracle P) (g : Graph (Val P)) (hg : ValEq O g) :
    ∀ (l : List (Act P)) (st : St (Val P)), (runActs g st l).src.val = applyσ O st.src.val l
  | [], _ => rfl
  | a :: l, st => by
    show (runActs g (runAct g st a) l).src.val = applyσ O (stepσ O st.src.val a) l
    rw [runActs_src_val O g hg l, runAct_src_val O g hg]

/-- A state of the extended system: the machine, the memory of objects, and the number of the
  next source that the reactive layer creates (sec-state-proxy-records, sec-createsource). -/
structure XSt (P : Type) where
  base : St (Val P)
  heap : List (Obj P)
  nsrc : Nat

/-- The environment and the context in which an operation starts: the oracle and the values of
  the sources of the machine ([[Value]], sec-reactivity-sources), and no operation on sources
  yet. -/
def XSt.env (O : PrimOracle P) (x : XSt P) : Env P := ⟨O, x.base.src.val⟩
/-- The context of an operation at the top level: the memory, the next source, and no operation
  on sources yet (sec-reactivity-agent-state). -/
def XSt.ctx (x : XSt P) : Ctx P := ⟨x.heap, x.nsrc, []⟩

/-- An operation of the reactive layer performed from outside any reaction (at the top level, in
  an event handler, or in the initialization of a component or a module between flushes,
  sec-reactivity-agent-state). -/
inductive TopOp (P : Type) where
  /-- An object or array literal, or another object: a new object of the memory. -/
  | alloc (o : Obj P)
  /-- `$state(v)` or `$state.raw(v)` of a variable, or a module variable
    (sec-state-modules-runtime): a source, holding CreateStateProxy(v) unless `raw`. -/
  | state (raw : Bool) (v : JV P)
  /-- Get and Set of a source (a state variable, sec-state-declarations). -/
  | getVar (i : Nat)
  | setVar (i : Nat) (raw : Bool) (v : JV P)
  /-- The internal methods of a state proxy (sec-state-proxy-internal-methods). -/
  | get (p : Nat) (k : Key)
  | set (p : Nat) (k : Key) (v : JV P)
  | delete (p : Nat) (k : Key)
  | has (p : Nat) (k : Key)
  | keys (p : Nat)
  | push (p : Nat) (v : JV P)
  | pop (p : Nat)
  /-- `new C(...)` of a class with state fields, and its accessors (sec-state-fields). -/
  | newInst (fields : List (String × Bool × JV P))
  | fget (a : Nat) (f : String)
  | fset (a : Nat) (f : String) (v : JV P)
  /-- `$state.snapshot(v)` (sec-state-snapshot). -/
  | snapshot (v : JV P)

/-- The context after an operation (an operation that throws, such as an assignment of an invalid
  array length, leaves the context it had before the exception) (sec-state-proxy-internal-methods). -/
def TopOp.run (E : Env P) : TopOp P → Ctx P → Ctx P
  | .alloc o, c => (c.alloc o).2
  | .state raw v, c => (let (pv, c) := if raw then (v, c) else proxify E v c; c.newSrc (.js pv)).2
  | .getVar i, c => (c.read E i).2
  | .setVar i raw v, c => (let (pv, c) := if raw then (v, c) else proxify E v c; c.write E i (.js pv))
  | .get p k, c => (Values.pget E p k c).2
  | .set p k v, c => (Values.pset E p k v c).getD c
  | .delete p k, c => Values.pdelete E p k c
  | .has p k, c => (Values.phas E false p k c).2
  | .keys p, c => (Values.pkeys E false p c).2
  | .push p v, c => (Values.ppush E p v c).getD c
  | .pop p, c => (Values.ppop E p c).getD c
  | .newInst fs, c => (Values.newInst E fs c).2
  | .fget a f, c => (Values.fget E a f c).2
  | .fset a f v, c => Values.fieldSet E a f v c
  | .snapshot v, c => (Values.snapshot E false false v c).2

/-- Performs a function on contexts at the top level (sec-reactivity-agent-state): the machine
  performs the operations on sources that it returns. -/
def XSt.perform (g : Graph (Val P)) (O : PrimOracle P) (f : Env P → Ctx P → Ctx P) (x : XSt P) : XSt P :=
  let c := f (x.env O) x.ctx
  ⟨runActs g x.base c.acts, c.heap, c.nsrc⟩

/-- One operation of the machine performed outside any reaction (the constructors of
  `Reachable`: sec-set, sec-get, sec-flushbatch, sec-destroyeffect, sec-createeffect,
  sec-pauseeffect, sec-resumeeffect, sec-suspendownedeffects). -/
inductive BStep (g : Graph (Val P)) : St (Val P) → St (Val P) → Prop
  | set {st} (i : Nat) (v : Val P) : BStep g st (set g st i v)
  | get {st} (s : Sig) : BStep g st { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st'} (n : Nat) : flush g n st = .ok st' → BStep g st st'
  | flushDepth {st st'} (n : Nat) : flush g n st = .depthExceeded st' → BStep g st st'
  | flushError {st st'} (n : Nat) : flush g n st = .error st' → BStep g st st'
  | destroy {st} (e : Nat) : BStep g st (destroyTop g e st)
  | createTop {st} (e : Nat) : BStep g st (createTop g e st)
  | pause {st} (e : Nat) : BStep g st (pause g e st)
  | resume {st} (e : Nat) : BStep g st (resume g e st)
  | suspend {st} (e : Nat) : BStep g st (suspend g e st)
  | resumeOwned {st} (e : Nat) : BStep g st (resumeOwned g e st)

theorem BStep.reachable {g : Graph (Val P)} {st st' : St (Val P)} (h : BStep g st st')
    (hr : Reachable g st) : Reachable g st' := by
  cases h with
  | set i v => exact .set i v hr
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

/-- The states of the extended system: from an initial state of the machine and any memory, the
  operations of the machine (`BStep`: Set, Get, flushes, destruction, creation, pausing,
  resuming, suspension of effects) and the operations of the reactive layer (`TopOp`), in any
  order (sec-reactivity-agent-state). The functions of the effects and deriveds of the graph are
  the abstract programs of the machine: they read and write sources by number, so they may stand
  for reads of the sources of properties of state proxies and of fields of instances, but they do
  not run the proxy operations themselves (no CreatePropertySource, StateProxyHas or
  OwnPropertyKeys inside a reaction). The next source number `nsrc` is not tied to the graph:
  nothing makes the sources that the reactive layer creates fresh for the machine, so a
  CreateSource (two Sets, `runAct`) of a source that some effect already depends on would
  schedule it; `xperform_exact` shows that a CreateSource of a source that no effect depends on
  schedules nothing. -/
inductive XReach (g : Graph (Val P)) (O : PrimOracle P) : XSt P → Prop
  | init (vals : Nat → Val P) (heap : List (Obj P)) (nsrc : Nat) :
      XReach g O ⟨init g vals, heap, nsrc⟩
  | base {x : XSt P} {st' : St (Val P)} : XReach g O x → BStep g x.base st' →
      XReach g O ⟨st', x.heap, x.nsrc⟩
  | op {x : XSt P} (o : TopOp P) : XReach g O x → XReach g O (x.perform g O (fun E => o.run E))

/-- **Theorem X (the extended system is the machine).** Every state that the extended system
  reaches is, for the machine, a reachable state (`Reachable`). This holds for every operation
  on contexts, not only those of `TopOp`: the machine sees only the Get, Set and CreateSource
  operations that the reactive layer performs (sec-state-proxy-records), and `Reachable` is
  closed under Get and Set, with CreateSource performed as two Sets; so the theorem is short, and
  what it transfers is the hypothesis `Reachable` of the base theorems. -/
theorem xreach_base {g : Graph (Val P)} {O : PrimOracle P} {x : XSt P} (h : XReach g O x) :
    Reachable g x.base := by
  induction h with
  | init vals heap nsrc => exact .init vals
  | base _ hs ih => exact hs.reachable ih
  | op o _ ih => exact runActs_reachable g _ ih

/-- **Theorem X' (values).** After an operation of the reactive layer, the value of every source
  in the machine is the value that the operation computed (`Ctx.val`), for every operation on
  contexts (sec-internalset, sec-stateproxyset, sec-stateproxydelete). -/
theorem perform_val {g : Graph (Val P)} (O : PrimOracle P) (hg : ValEq O g)
    (f : Env P → Ctx P → Ctx P) (x : XSt P) :
    (x.perform g O f).base.src.val = (f (x.env O) x.ctx).val (x.env O) := by
  simp only [XSt.perform, Ctx.val, XSt.env]
  exact runActs_src_val O g hg _ _

/-! ### The theorems of the machine for the extended system -/

section theorems
variable {g : Graph (Val P)} {O : PrimOracle P}

/-- **Theorem H' for the extended system (no lost updates).** If a flush of a state of the
  extended system completes, every effect that is live, not held, not failed, and not suspended
  without dependencies, is clean and saw the current values of every signal its abstract
  program read, sources and deriveds (reactivity.inv.no-lost-updates), whatever top-level proxy,
  field and snapshot operations came before. The values of the sources that those operations
  wrote are those that the operations computed (Theorem X'). The effects are the abstract
  programs of the graph: proxy operations inside a reaction (lazy CreatePropertySource,
  StateProxyHas, OwnPropertyKeys) are not modelled. It is Theorem H' (`no_lost_updates`)
  through Theorem X. -/
theorem xno_lost_updates (hgr : g.Acyclic) (hrm : g.Std) {x : XSt (P)} (hx : XReach g O x)
    {st' : St (Val P)} (n : Nat) (hf : flush g n x.base = .ok st') (e : Nat) (he : e < g.nEff)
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
      ∀ d ∈ st'.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st'.src)) :=
  no_lost_updates hgr hrm (xreach_base hx) n hf e he hl hh hs hfl

/-- **Theorem A for the extended system (consistency).** A clean derived has the value of its
  function on the meanings of the signals it reads (reactivity.derived.glitch-free), through
  Theorem X. -/
theorem xconsistency (hgr : g.Acyclic) (hrm : g.Std) {x : XSt P} (hx : XReach g O x) (k : Nat)
    (hc : x.base.ds.status k = .clean) :
    x.base.ds.val k = some ((g.fn k).eval (trueVal g x.base.src)) :=
  consistency hgr hrm (xreach_base hx) k hc

/-- **Theorem G for the extended system (no lost effects).** A live effect that is not clean is
  scheduled or held (batch.flushsync.applies), through Theorem X. -/
theorem xdirty_scheduled (hgr : g.Acyclic) (hrm : g.Std) {x : XSt P} (hx : XReach g O x) (e : Nat)
    (hl : x.base.live e = true) (hc : x.base.effStatus e ≠ .clean) :
    e ∈ x.base.sched ∨ e ∈ x.base.held :=
  dirty_scheduled hgr hrm (xreach_base hx) e hl hc

/-- **Theorem I for the extended system (lifecycle).** The lifecycle of every effect follows the
  automaton of sec-destroyeffect and sec-runeffect, through Theorem X. -/
theorem xlifecycle {x : XSt P} (hx : XReach g O x) :
    Aut.init.run g x.base.ev = some (aut x.base) ∧
      ∀ e t, x.base.td e = some t → ∃ deps, g.teardown e deps = some t :=
  lifecycle (xreach_base hx)

end theorems

end SvelteReactivity.Values
