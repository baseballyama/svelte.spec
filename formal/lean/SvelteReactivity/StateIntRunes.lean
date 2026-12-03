/-
  Annex D.1, state extension, internal methods (sec-annex-d-lean-state-int): deriveds that read
  proxies, the conversion of `length`, `$inspect.trace`, CheckMutation in the callback of
  `$inspect`, and small models of rest props, of props that change identity, of state shared by
  modules and of the values of `$props.id()`. The model of `$inspect` itself (EvaluateInspect and
  its eager effect) is in `StateIntEager.lean`.

  * **Deriveds that read proxies.** A derived of the machine whose function runs a body of this
    model on the memory of the memory cell (`rder`) has, in every reachable state, the value that
    the body computes on the current memory and the current values of the sources
    (`derived_reads_proxy`, Theorem A of the machine through `pull`), provided that the body
    performs no Set. The memory that the body leaves is not written back (see the simplifications
    of sec-annex-d-lean-state-int).
  * **`length`.** When the conversion of the value assigned to `length` (ToPrimitive, ToUint32,
    ToNumber) throws, StateProxySet does nothing else: its run is the run of the conversion
    (`length_error`), and a primitive that is not an array length throws a RangeError and changes
    nothing (`length_range_nothing`).
  * **`$inspect.trace`** is transparent: a traced body returns the same result, reads with Get the
    same sources, writes the same sources and leaves the same values as the body, when the label
    respects Untracking (it may read state), writes nothing and completes (`trace_transparent`,
    `react_trace_deps`).
  * **CheckMutation in the callback of `$inspect`**: assigning state that the run did not create
    throws, also inside `untrack` (`inspect_unsafe`).
  * **Rest props** (CreateRestProps) over an abstract props object: the theorems `rest_*` evaluate
    the traps of the definition and are not counted as formalization.
  * **Props that change identity** and **state across modules**: `identity_change_reruns` and
    `module_shared` are corollaries of Theorem W (`top_write_schedules`, `proxy_write_reruns`)
    for a source that holds an object and for a list of effects; neither a props object, a
    component nor a module is modelled, and they are not counted as formalization of those
    clauses.
  * **`$props.id()`**: with the format of the reference implementation (`[idPrefix-]s<n>` on the
    server, `c<n>` on the client, implementation-defined, Annex E) and the decimal representation
    of integers as an oracle of ECMAScript, two server values are equal exactly when their
    effective prefixes and numbers are, and a client value is never a server value (`sid_inj`,
    `cid_ne_sid`), without the hypothesis that a string determines its prefix. The numbering of the
    instances of a render, `idPrefix` and `invalid_id_prefix` are in `StateIntEager.lean`.

  Clause references: sec-derived-runtime-client, sec-get, sec-stateproxyset, state.array.length-coercion,
  sec-evaluateinspect, sec-inspect-trace-runtime, sec-createrestprops, sec-props-rest, sec-state-modules-runtime,
  sec-props-id-server, sec-checkmutation, reactivity.equality.object-identity, sec-updatereaction.
-/
import SvelteReactivity.StateIntQuiet
import SvelteReactivity.StateExtWrite

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### Deriveds that read proxies -/

/-- A program of this model as the function of a derived of the machine (sec-derived-runtime-client): a Get and a
  look are reads (a derived of the base machine has no untracked read, so a look is tracked too),
  and the result is given to `fin`. A Set has no counterpart (the function of a derived of the base
  machine never writes); `derived_reads_proxy` assumes that the body performs none. -/
def toProg {α : Type} (fin : α → SV P) : Prg (SV P) α → Prog (SV P)
  | .ret a => .pure (fin a)
  | .get s k => .read (.src s) (fun v => toProg fin (k v))
  | .peek s k => .read (.src s) (fun v => toProg fin (k v))
  | .set _ _ _ => .pure .missing

/-- The function of a derived whose body is an operation of this model (sec-updatereaction): it
  reads the memory cell, runs the body with ActiveReaction a derived and a new run, and gives its
  result to `fin`. The memory that the body leaves (new proxies, property sources, owned sources) is
  discarded, not written back to the memory cell: a derived that reads a key with no source depends
  on the source `nsrc` of the memory, which the memory never allocates and which coincides with the
  next source that anything else creates. A simplification (sec-annex-d-lean-state-int). -/
def rder {α : Type} (fin : Res P α → SV P) (body : M P α) : Prog (SV P) :=
  .read (.src cell) (fun v => match v with
    | .mem h => toProg fin (body (startRun .derived h))
    | _ => .pure .missing)

theorem toProg_eval {α : Type} (fin : α → SV P) (eq : Nat → SV P → SV P → Bool) :
    ∀ (p : Prg (SV P) α) (ρ : Sig → SV P), p.NoSet →
      (toProg fin p).eval ρ = fin (p.exec eq (fun s => ρ (.src s))).1
  | .ret a, _, _ => rfl
  | .get s k, ρ, h => by simp only [toProg, Prog.eval, Prg.exec]; exact toProg_eval fin eq (k _) ρ (h _)
  | .peek s k, ρ, h => by simp only [toProg, Prog.eval, Prg.exec]; exact toProg_eval fin eq (k _) ρ (h _)
  | .set _ _ _, _, h => h.elim

theorem toProg_below {α : Type} (fin : α → SV P) (n : Nat) : ∀ (p : Prg (SV P) α), (toProg fin p).Below n
  | .ret _ => trivial
  | .get s k => by
    simp only [toProg, Prog.Below]; exact ⟨fun j hj => (by cases hj), fun v => toProg_below fin n (k v)⟩
  | .peek s k => by
    simp only [toProg, Prog.Below]; exact ⟨fun j hj => (by cases hj), fun v => toProg_below fin n (k v)⟩
  | .set _ _ _ => by simp only [toProg, Prog.Below]

/-- A derived that reads proxies reads only sources, so it never breaks the acyclicity of the graph
  (sec-derived-runtime-client). -/
theorem rder_below {α : Type} (fin : Res P α → SV P) (body : M P α) (n : Nat) : (rder fin body).Below n := by
  simp only [rder, Prog.Below]
  refine ⟨fun j hj => (by cases hj), fun v => ?_⟩
  cases v with
  | mem h => exact toProg_below fin n _
  | _ => simp only [Prog.Below]

/-- **Theorem DR (deriveds that read proxies are consistent).** In every reachable state of the
  machine, Get of a derived whose function runs a body of this model on the memory of the memory
  cell returns what the body computes, run as a derived on the current memory and the current values
  of the sources: the value of StateProxyGet, StateProxyHas, `Object.keys`, `$state.snapshot` and
  any composition of them, never a value read before a later write (reactivity.derived.glitch-free,
  reactivity.derived.pull, state.proxy.get-tracking). The body performs no Set on that run (the
  bodies that only read: `NoSet`). -/
theorem derived_reads_proxy {α : Type} {g : Graph (SV P)} (hg : g.Acyclic) (hrm : g.Std)
    {st : St (SV P)} (hr : Reachable g st) (x : Nat) (fin : Res P α → SV P) (body : M P α)
    (hx : g.fn x = rder fin body) (h : H P) (hm : st.src.val cell = .mem h)
    (hns : (body (startRun .derived h)).NoSet) (eq : Nat → SV P → SV P → Bool) :
    (get g st.src (.der x) st.ds).2 = fin ((body (startRun .derived h)).exec eq st.src.val).1 := by
  rw [pull hg hrm hr]
  show trueDer g st.src x = _
  rw [trueDer_eq g hg, hx]
  simp only [rder, Prog.eval]
  have : trueVal g st.src (.src cell) = .mem h := hm
  rw [this]
  exact toProg_eval fin eq _ _ hns

/-- **A derived that assigns state it did not create (state.unsafe-mutation.proxy).** In every
  reachable state, a derived whose body assigns, first, a property of a proxy that exists in the
  memory has as its value `fin` of the exception `state_unsafe_mutation`, and its run performs
  nothing else. `fin` is arbitrary: the error deriveds of the machine (a derived whose function
  throws) are not connected to it. -/
theorem derived_unsafe_value (E : Env P) {g : Graph (SV P)} (hg : g.Acyclic) (hrm : g.Std)
    {st : St (SV P)} (hr : Reachable g st) (x : Nat) (fin : Res P Unit → SV P) (i : Nat) (k : PKey)
    (v : XJ P) (f : Unit → M P Unit) (hx : g.fn x = rder fin (M.bind (proxySet E i k v) f))
    (h : H P) (hm : st.src.val cell = .mem h) (r : PR P) (hpr : prxAt h i = some r) :
    (get g st.src (.der x) st.ds).2 = fin (.err (.rt "state_unsafe_mutation") (startRun .derived h)) := by
  have hb : M.bind (proxySet E i k v) f (startRun .derived h) =
      .ret (.err (.rt "state_unsafe_mutation") (startRun .derived h)) := by
    simp only [M.bind, unsafe_set E (startRun .derived h) i r k v hpr
      (startRun_guarded h .derived (Or.inl rfl)) (by simp [startRun]), Prg.bind]
  rw [derived_reads_proxy hg hrm hr x fin _ hx h hm (by rw [hb]; trivial) (fun _ _ _ => true), hb]
  rfl

/-! ### The conversion of `length` -/

/-- **A failed conversion of `length` does nothing else (state.array.length-coercion).** Outside
  reactions and in effects that may write, when the conversion of the value assigned to `length` of
  an array proxy throws (the RangeError of step 5.c of sec-stateproxyset, or an exception of
  ToPrimitive), the run of StateProxySet is exactly the run of the conversion: the same exception,
  the same operations on sources (those of the user's `valueOf` or `toString`, if any), and the same
  values. No index is removed and no source of the proxy is written. -/
theorem length_error (E : Env P) (h : H P) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (ha : r.isArray = true) (hrx : h.rx = none ∨ h.rx = some .effect) (v : XJ P)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (e : Err) (h' : H P)
    (hfail : ((toLen E v h).exec eq σ).1 = .err e h') :
    (pset E i PKey.length v h).exec eq σ = (.err e h', ((toLen E v h).exec eq σ).2) := by
  simp only [pset, hr, M.bind_eq, M.bind, checkMutation_ok h r.version hrx, Prg.bind, M.getH, ha,
    and_self, ↓reduceIte]
  rw [Prg.exec_bind]
  revert hfail
  generalize (toLen E v h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  intro hfail
  simp only at hfail
  subst hfail
  simp [Prg.exec]

/-- **A primitive that is not an array length (state.array.length-coercion).** Assigning to `length`
  of an array proxy a primitive whose ToNumber is not its ToUint32 (`1.5`, `-1`, `NaN`, a String that
  is not a length) throws a RangeError and does nothing else: no Get, no Set, the memory unchanged. -/
theorem length_range_nothing (E : Env P) (h : H P) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (ha : r.isArray = true) (hrx : h.rx = none ∨ h.rx = some .effect) (p : P)
    (hp : E.O.numIs p (E.O.toU32 p) = false) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) :
    (pset E i PKey.length (.prim p) h).exec eq σ = (.err .rangeError h, [], σ) := by
  have ht : toLen E (.prim p) h = .ret (.err .rangeError h) := by simp [toLen, hp, M.throw]
  rw [length_error E h i r hr ha hrx (.prim p) eq σ .rangeError h (by rw [ht]; rfl), ht]
  rfl

/-! ### `$inspect.trace` -/

/-- A function traced by `$inspect.trace(label)` in development mode (sec-inspect-trace-runtime): the body
  runs, then the label is evaluated untracked once, when the body completes normally
  (inspect.trace.label); its output is the label's business (the model lets it write the log of
  the memory). -/
def traced {α : Type} (body : M P α) (label : M P Unit) : M P α :=
  M.bind body (fun a => M.bind (untrack label) (fun _ => M.pure a))

/-- What a run returns, without its memory (sec-reactivity-error-operations). -/
def Res.val {α : Type} : Res P α → Except Err α
  | .ok a _ => .ok a
  | .err e _ => .error e

/-- **`$inspect.trace` is transparent (inspect.trace.transparent).** For a label that respects
  Untracking (`Quiet`: it may read state, through Get, proxies and getters, since it is evaluated
  untracked, inspect.trace.label), that writes nothing (`NoSet`) and that completes, the traced
  function returns the same value or throws the same exception as the body, reads with Get the
  same sources in the same order, writes the same sources and leaves the same values, on every
  run. The reads of the label are never dependencies (`Quiet.untrack_noGet`). -/
theorem trace_transparent {α : Type} (body : M P α) (label : M P Unit) (hq : Quiet label)
    (hs : NoSet (untrack label)) (eq : Nat → SV P → SV P → Bool)
    (hok : ∀ h σ, ∃ u h', ((untrack label h).exec eq σ).1 = .ok u h') (σ : Nat → SV P) (h : H P) :
    Res.val ((traced body label h).exec eq σ).1 = Res.val ((body h).exec eq σ).1 ∧
    Prg.Act.tracked ((traced body label h).exec eq σ).2.1 = Prg.Act.tracked ((body h).exec eq σ).2.1 ∧
    Prg.Act.written ((traced body label h).exec eq σ).2.1 = Prg.Act.written ((body h).exec eq σ).2.1 ∧
    ((traced body label h).exec eq σ).2.2 = ((body h).exec eq σ).2.2 := by
  have tr_app : ∀ (l1 l2 : List (Prg.Act (SV P))), Prg.Act.tracked (l1 ++ l2) =
      Prg.Act.tracked l1 ++ Prg.Act.tracked l2 := by
    intro l1 l2; induction l1 with
    | nil => rfl
    | cons a l ih => cases a <;> simp [Prg.Act.tracked, ih]
  have wr_app : ∀ (l1 l2 : List (Prg.Act (SV P))), Prg.Act.written (l1 ++ l2) =
      Prg.Act.written l1 ++ Prg.Act.written l2 := by
    intro l1 l2; induction l1 with
    | nil => rfl
    | cons a l ih => cases a <;> simp [Prg.Act.written, ih]
  unfold traced M.bind
  rw [Prg.exec_bind]
  generalize (body h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec]
  | ok a h1 =>
    dsimp only
    rw [Prg.exec_bind]
    have hng := Prg.NoGet.tracked eq σ1 _ (Quiet.untrack_noGet hq h1)
    have hns := Prg.NoSet.exec eq σ1 _ (hs h1)
    have hk := hok h1 σ1
    revert hng hns hk
    generalize (untrack label h1).exec eq σ1 = q2
    obtain ⟨res2, acts2, σ2⟩ := q2
    intro hng hns hk
    simp only at hng hns hk
    obtain ⟨rfl, hw⟩ := hns
    obtain ⟨u, h2, rfl⟩ := hk
    simp only [Prg.exec, M.pure, List.append_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Res.val]
    · rw [tr_app, hng]; simp
    · rw [wr_app, hw]; simp
    · simp

/-- **A traced reaction has the same dependencies (inspect.trace.transparent, Theorem D).** On the
  machine, a run of an effect whose function is a reaction with a traced body records the same
  dependencies as a run of the reaction with the untraced body would, from the same state. -/
theorem react_trace_deps (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (body : M P Unit) (label : M P Unit) (hq : Quiet label) (hs : NoSet (untrack label))
    (hok : ∀ h σ, ∃ u h', ((untrack label h).exec g.srcEquals σ).1 = .ok u h') (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h)
    (g' : Graph (SV P)) (hv' : g'.variant = .spec) (hsame : g'.srcEquals = g.srcEquals)
    (hge : g.eff e = react k (traced body label)) (hge' : g'.eff e = react k body) :
    sigs ((runEff g e st).effDeps e) = sigs ((runEff g' e st).effDeps e) := by
  rw [react_run_deps g hv e k _ hge st h hm, react_run_deps g' hv' e k _ hge' st h hm, hsame,
    (trace_transparent body label hq hs g.srcEquals hok st.src.val (startRun k h)).2.1]

/-! ### `$inspect` -/

/-- **The callback of `$inspect(...).with` cannot assign state (inspect.unsafe-mutation).** The
  inspected expressions and the callback run in the eager effect of sec-evaluateinspect: assigning
  a property of a proxy that the run did not create, or a state variable that it did not create,
  throws `state_unsafe_mutation` and does nothing else, and so does assigning a state variable
  inside `untrack`. -/
theorem inspect_unsafe (E : Env P) (h : H P) (hrx : h.rx = some .eager) :
    (∀ i r k v, prxAt h i = some r → r.version ∉ h.owned →
      proxySet E i k v h = .ret (.err (.rt "state_unsafe_mutation") h)) ∧
    (∀ s raw v, s ∉ h.owned → setVar E s raw v h = .ret (.err (.rt "state_unsafe_mutation") h) ∧
      untrack (setVar E s raw v) h = .ret (.err (.rt "state_unsafe_mutation") h)) := by
  have hg : Guarded h := ⟨.eager, hrx, Or.inr (Or.inr rfl), Or.inr rfl⟩
  exact ⟨fun i r k v hr ho => unsafe_set E h i r k v hr hg ho,
    fun s raw v ho => ⟨unsafe_var E h s raw v hg ho, untrack_eager_unsafe E h s raw v hrx ho⟩⟩

/-! ### Rest props -/

/-- A props object as the traps of CreateRestProps use it (sec-createrestprops): Get, HasProperty and
  [[OwnPropertyKeys]] of `P`, as operations of the runtime (the getters that the parent passes read
  its state). -/
structure PropsObj (P : Type) where
  get : PKey → M P (XJ P)
  has : PKey → M P Bool
  keys : M P (List PKey)

/-- The `get` trap of CreateRestProps(P, excluded), with `hidden` the excluded and reserved keys
  (step 2.a of sec-createrestprops). -/
def restGet (Q : PropsObj P) (hidden : List PKey) (k : PKey) : M P (XJ P) :=
  if k ∈ hidden then M.pure .undef else Q.get k

/-- The `has` trap (step 2.b of sec-createrestprops). -/
def restHas (Q : PropsObj P) (hidden : List PKey) (k : PKey) : M P Bool :=
  if k ∈ hidden then M.pure false else Q.has k

/-- The `ownKeys` trap (step 2.d of sec-createrestprops). -/
def restKeys (Q : PropsObj P) (hidden : List PKey) : M P (List PKey) :=
  M.bind Q.keys (fun ks => M.pure (ks.filter (fun k => !decide (k ∈ hidden))))

/-- The `set` trap (step 2.e of sec-createrestprops): `props_rest_readonly` in development mode,
  `false` otherwise. -/
def restSet (dev : Bool) : M P Bool :=
  if dev then M.throw (.rt "props_rest_readonly") else M.pure false

/-- **Reading a hidden key of the rest object (props.rest.contents, props.rest.reactive).**
  Restates `restGet` and `restHas` (not counted as formalization). Reading a
  key that the pattern destructures, or a reserved key, through the rest object returns `undefined`
  and reads nothing: a reaction that does it depends on nothing through that read, so the parent
  changing that prop never re-runs it. -/
theorem rest_hidden (Q : PropsObj P) (hidden : List PKey) (k : PKey) (hk : k ∈ hidden) (h : H P) :
    restGet Q hidden k h = .ret (.ok .undef h) ∧ restHas Q hidden k h = .ret (.ok false h) := by
  simp [restGet, restHas, hk, M.pure]

/-- **Reading a visible key of the rest object (props.rest.reactive).** Reading any other key through
  the rest object is reading it from the props object: same result, same reads with Get (so the
  same dependencies, Theorem D), same writes, from every memory and for all values of the sources. -/
theorem rest_visible (Q : PropsObj P) (hidden : List PKey) (k : PKey) (hk : k ∉ hidden) :
    restGet Q hidden k = Q.get k ∧ restHas Q hidden k = Q.has k := by
  simp [restGet, restHas, hk]

/-- **The keys of the rest object (props.rest.contents).** Restates `restKeys`, which is a filter (not
  counted as formalization). On every run, the keys of the rest object
  are the keys of the props object that are not hidden, in the order of the props object: every key
  returned is a key of the props object and is not hidden, and every key of the props object that is
  not hidden is returned. -/
theorem rest_keys (Q : PropsObj P) (hidden : List PKey) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) :
    match ((Q.keys h).exec eq σ).1, ((restKeys Q hidden h).exec eq σ).1 with
    | .ok ks _, .ok rs _ => rs.Sublist ks ∧ (∀ k, k ∈ rs ↔ k ∈ ks ∧ k ∉ hidden)
    | .err e _, .err e' _ => e = e'
    | _, _ => False := by
  unfold restKeys M.bind
  rw [Prg.exec_bind]
  generalize (Q.keys h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec]
  | ok ks h1 =>
    simp only [M.pure, Prg.exec]
    refine ⟨List.filter_sublist, fun k => ?_⟩
    simp [List.mem_filter]

/-- **Assigning a property of the rest object (props.rest.readonly).** In development mode the
  assignment throws `props_rest_readonly`; in production mode the [[Set]] returns false; in both, the
  props object and the state are not read or written. -/
theorem rest_set (dev : Bool) (h : H P) :
    restSet dev h = (if dev then .ret (.err (.rt "props_rest_readonly") h) else .ret (.ok false h)) := by
  cases dev <;> rfl

/-! ### Props whose value changes identity -/

/-- Distinct objects are never StrictEquals, whatever their contents
  (reactivity.equality.object-identity). -/
theorem xjEq_objects (O : POracle P) (a b : XJ P) (ha : ∀ p, a ≠ .prim p) (hu : a ≠ .undef)
    (hne : a ≠ b) : xjEq O a b = false := by
  cases a with
  | undef => exact absurd rfl hu
  | prim p => exact absurd rfl (ha p)
  | ext x => cases b <;> simp_all [xjEq]
  | prx x => cases b <;> simp_all [xjEq]
  | ho x => cases b <;> simp_all [xjEq]

/-- **A prop whose value changes identity re-runs its readers (props.read.reactive,
  reactivity.equality.object-identity).** A corollary of Theorem W (`top_write_schedules`) for
  `setVar`, with `xjEq_objects`; no props object or component is modelled, so it is not counted as
  formalization of props that change identity. In every state of the extended system, when a source
  holds an object (a value the machine has written, for example the object that a parent passes as a
  prop, `$state.raw`) and a program at the top level assigns it another object (a new object
  literal, even with the same contents), every live effect that depends on the source is
  scheduled. -/
theorem identity_change_reruns (E : Env P) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std)
    {st : St (SV P)} (hx : SReach g st) {h : H P} (hm : st.src.val cell = .mem h) (s e : Nat)
    (o o' : XJ P) (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hs : st.src.val s = .js o)
    (ho : ∀ p, o' ≠ .prim p) (hu : o' ≠ .undef) (hne : o' ≠ o) (hlt : s < h.nsrc)
    (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) :
    e ∈ (topRun g (top (setVar E s true o')) st).sched := by
  refine top_write_schedules hgr hrm hx hm _ s e he hl hh hd ?_
  have hcm := checkMutation_ok (endRun h) s (Or.inl rfl)
  have hchg : g.srcEquals s (.js o') (st.src.val s) = false := by
    rw [hEq, hs]; exact xjEq_objects E.O o' o ho hu hne
  have hni : ¬ (st.src.val s = .unset ∧ M.resolve (endRun h) s (st.src.val s) = .js o') := by
    rintro ⟨h1, _⟩; rw [hs] at h1; cases h1
  simp only [setVar, M.bind_eq, M.bind, hcm, Prg.bind, ↓reduceIte, M.pureStd_app, M.setS, Prg.Changes]
  have hlt' : s < (endRun h).nsrc := hlt
  simp only [hlt', hni, not_false_eq_true, and_self, ↓reduceIte, Prg.Changes]
  exact Or.inl ⟨trivial, hchg⟩

/-! ### State across modules -/

/-- **State shared by instances (state.module.shared, state.module.import-reactive).** A corollary of
  `proxy_write_reruns` for each effect of a list; modules and instances are not modelled, so it is not
  counted as formalization of state across modules. A proxy
  declared at the top level of a module is one proxy of the memory, read by the effects of every
  instance that imports it. In every state of the extended system, assigning at the top level a new
  primitive value to one of its keys with a source schedules every live effect, of any instance,
  that depends on that key. -/
theorem module_shared (E : Env P) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)}
    (hx : SReach g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (k : PKey)
    (p : P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hlt : s < h.nsrc)
    (hne : g.srcEquals s (.js (.prim p)) (st.src.val s) = false)
    (hun : st.src.val s = .unset → M.initOf h.inits s ≠ .js (.prim p)) (insts : List Nat)
    (hins : ∀ e ∈ insts, e < g.nEff ∧ st.live e = true ∧ e ∉ st.held ∧ ∃ d ∈ st.effDeps e, d.sig = .src s) :
    ∀ e ∈ insts, e ∈ (topRun g (top (pset E i k (.prim p))) st).sched := by
  intro e he
  obtain ⟨h1, h2, h3, h4⟩ := hins e he
  exact proxy_write_reruns E hgr hrm hx hm i r k p s e hr hs hk hlt hne hun h1 h2 h3 h4

/-! ### `$props.id()` -/

/-- The decimal representation of an integer (Number::toString of ECMA-262 for integral Numbers): an
  oracle with the two properties used, never an axiom: it is injective, and it has no letter `s`
  (its characters are digits) (sec-props-id-server). -/
structure Decimal where
  rep : Nat → List Char
  inj : ∀ m n, rep m = rep n → m = n
  noS : ∀ n, 's' ∉ rep n
  noC : ∀ n, 'c' ∉ rep n

/-- The prefix of the server values: `idPrefix + "-"` if `idPrefix` is given and not empty, nothing
  otherwise (implementation-defined format of the reference implementation, Annex E; sec-props-id-server). -/
def effPrefix : Option (List Char) → List Char
  | some p => if p = [] then [] else p ++ ['-']
  | none => []

/-- The value of `$props.id()` for the `n`-th instance of a server render with `idPrefix` `p`:
  `[idPrefix-]s<n>` (sec-props-id-server). -/
def sid (D : Decimal) (p : Option (List Char)) (n : Nat) : List Char := effPrefix p ++ ['s'] ++ D.rep n

/-- The value for the `n`-th instance created on the client: `c<n>` (sec-props-id-client). -/
def cid (D : Decimal) (n : Nat) : List Char := ['c'] ++ D.rep n

/-- Splitting at the last occurrence of a character (sec-props-id-server). -/
theorem split_last (c : Char) : ∀ (a a' b b' : List Char), c ∉ b → c ∉ b' →
    a ++ [c] ++ b = a' ++ [c] ++ b' → a = a' ∧ b = b' := by
  intro a a' b b' hb hb' he
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append] at hr
  have key : ∀ (x y u v : List Char), c ∉ x → c ∉ y → x ++ c :: u = y ++ c :: v → x = y ∧ u = v := by
    intro x
    induction x with
    | nil =>
      intro y u v _ hy hxy
      cases y with
      | nil => simp at hxy; exact ⟨rfl, hxy⟩
      | cons d y =>
        simp at hxy
        exact absurd (hxy.1 ▸ List.mem_cons_self) hy
    | cons d x ih =>
      intro y u v hx hy hxy
      cases y with
      | nil =>
        simp at hxy
        exact absurd (hxy.1 ▸ List.mem_cons_self) hx
      | cons d' y =>
        simp only [List.cons_append, List.cons.injEq] at hxy
        obtain ⟨h1, h2⟩ := ih y u v (fun hm => hx (List.mem_cons_of_mem _ hm))
          (fun hm => hy (List.mem_cons_of_mem _ hm)) hxy.2
        exact ⟨by rw [hxy.1, h1], h2⟩
  obtain ⟨h1, h2⟩ := key b.reverse b'.reverse a.reverse a'.reverse (by simpa using hb) (by simpa using hb') hr
  exact ⟨by simpa using h2, by simpa using h1⟩

/-- **The values of `$props.id()` on the server (props.id.server-unique, props.id.unique).** For every
  `idPrefix` (with or without the letter `s`, digits or `-`), two server values are equal exactly
  when they have the same effective prefix and the same number: within one render they are
  distinct, and two renders give the same values exactly when their effective prefixes agree
  (renders without `idPrefix` and with an empty one agree). No hypothesis relates strings to
  prefixes. -/
theorem sid_inj (D : Decimal) (p q : Option (List Char)) (m n : Nat) :
    sid D p m = sid D q n ↔ effPrefix p = effPrefix q ∧ m = n := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := split_last 's' _ _ _ _ (D.noS m) (D.noS n) he
    exact ⟨h1, D.inj m n h2⟩
  · rintro ⟨h1, rfl⟩
    simp [sid, h1]

/-- **A client value is never a server value (props.id.client-distinct).** For every `idPrefix` and
  every numbers, the value of an instance created on the client differs from every value of every
  server render, and two client values are equal only for the same number. -/
theorem cid_ne_sid (D : Decimal) (p : Option (List Char)) (m n : Nat) :
    cid D m ≠ sid D p n ∧ (cid D m = cid D n ↔ m = n) := by
  refine ⟨fun he => ?_, ⟨fun he => D.inj m n (by simpa [cid] using he), fun h => by rw [h]⟩⟩
  have hs : 's' ∈ cid D m := by rw [he]; simp [sid]
  simp only [cid, List.singleton_append, List.mem_cons] at hs
  rcases hs with hs | hs
  · cases hs
  · exact D.noS m hs

end SvelteReactivity.StateExt
