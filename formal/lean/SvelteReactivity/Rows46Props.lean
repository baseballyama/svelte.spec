/-
  Annex D.1, chapters 04 and 06 on the machine (sec-annex-d-lean-rows-04-06): the props object of a
  component instance, rest props, props that change identity and the ownership check, with the
  parent's state on the machine.

  `StateIntRunes.lean` stated the traps of CreateRestProps over an abstract props object
  (`PropsObj`), and the ownership check over a description of the mutation (`OwnCtx`), so its
  theorems restated their definitions. Here the props object is the one that a parent builds from
  the attributes of a component element (sec-props-object): an attribute whose expression reads a
  state variable of the parent is a getter that reads it (`value={x}`), `bind:` adds a setter, and a
  constant is a data property. The child is a reaction of the machine that reads the props object,
  directly or through the rest object, and the parent's event handlers are programs at the top level.

  Main results:
  * `child_prop_dep`, `child_rest_dep`: a run of the child's reaction that reads a prop (or a key of
    the rest object that the pattern does not destructure) whose attribute reads the parent's state
    variable `s` depends on `s` (props.read.reactive, props.rest.reactive);
  * `child_rest_hidden_deps`: reading a destructured or reserved key through the rest object adds no
    dependency: the reaction has the dependencies of the same reaction given `undefined`
    (props.rest.contents);
  * `parent_write_reruns_child`: in every reachable state, a write by the parent at the top level that
    changes `s` schedules every live child effect that depends on it, and `identity_change_child`
    gives it for an object replaced by another object, even with the same contents, while
    `identity_same_unchanged` shows that assigning the same object changes nothing
    (reactivity.equality.object-identity);
  * `child_mutation_warns`, `child_mutation_bound`, `child_mutation_rest`: the ownership check
    computed from the component: the prop is found by its prop name (also for a renamed prop), a prop
    passed with `bind:` or not passed never warns, a rest property never warns
    (state.dev.ownership-mutation, state.dev.ownership-mutation-bound, state.dev.ownership-rest).
    What is computed is the lookup of the prop (`propOfLocal`, `boundOrUnset`); the decision itself
    is the one of `ownWarns` (`StateIntDev.lean`), unfolded.

  Simplifications: the mutation is a one-level path `root.key = v`, so the condition of
  state.dev.ownership-mutation that every object along the member path is a state proxy is only the
  condition on the root; the memory and the values of the sources are arbitrary (these theorems are
  about one execution, not about the states of `TReach`); `ownership_invalid_binding` is not derived.

  Clause references: sec-props, sec-props-runtime, sec-createrestprops, sec-state-dev-ownership,
  sec-get, sec-set, sec-state-variables, props.read.reactive, props.read.current, props.rest.contents,
  props.rest.reactive, props.mutate.proxy, state.dev.ownership-mutation,
  state.dev.ownership-mutation-bound, state.dev.ownership-rest, reactivity.equality.object-identity.
-/
import SvelteReactivity.Rows46Modules

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### The props object of a component element -/

/-- What a parent passes for a prop (sec-props-runtime): an attribute whose expression reads the
  parent's state variable `s` (`value={x}`, a getter that evaluates the expression), the same with
  `bind:` (`bind:value={x}`, a getter and a setter), or a constant (`value="a"`). -/
inductive PropArg (P : Type) where
  | expr (s : Nat)
  | bound (s : Nat)
  | lit (v : XJ P)

/-- The attributes of a component element, in order (sec-props-runtime). -/
abbrev Attrs (P : Type) := List (PKey × PropArg P)

/-- The attribute for a key (sec-props-runtime). -/
def attrFind : Attrs P → PKey → Option (PropArg P)
  | [], _ => none
  | (k', a) :: l, k => if k' = k then some a else attrFind l k

/-- Reading the property of an attribute (sec-props-runtime): the getter evaluates the expression,
  which reads the parent's state variable with Get (sec-state-variables). -/
def argGet : PropArg P → M P (XJ P)
  | .expr s => getVar s
  | .bound s => getVar s
  | .lit v => M.pure v

/-- The props object of a child instance (sec-props-runtime): Get, HasProperty and the own keys of
  the object that the parent builds from the attributes. -/
def propsOf (A : Attrs P) : PropsObj P where
  get k := match attrFind A k with
    | some a => argGet a
    | none => M.pure .undef
  has k := M.pure (attrFind A k).isSome
  keys := M.pure (A.map (·.1))

/-- Reading a prop whose attribute reads `s` starts with a Get of `s` when it is tracked (sec-get). -/
theorem prop_starts (A : Attrs P) (k : PKey) (s : Nat)
    (ha : attrFind A k = some (.expr s) ∨ attrFind A k = some (.bound s)) :
    ∀ h', Tracks s h' → StartsGet s ((propsOf A).get k h') := by
  intro h' ht
  rcases ha with ha | ha <;>
  · simp only [propsOf, ha, argGet]
    exact getVar_starts s h' ht

/-- Reading a key of the rest object that is not hidden reads the prop (sec-createrestprops step
  2.a). -/
theorem rest_starts (A : Attrs P) (hidden : List PKey) (k : PKey) (hk : k ∉ hidden) (s : Nat)
    (ha : attrFind A k = some (.expr s) ∨ attrFind A k = some (.bound s)) :
    ∀ h', Tracks s h' → StartsGet s (restGet (propsOf A) hidden k h') := by
  intro h' ht
  have : restGet (propsOf A) hidden k = (propsOf A).get k := (rest_visible _ hidden k hk).1
  rw [this]
  exact prop_starts A k s ha h' ht

/-! ### Dependencies of the child -/

/-- **A child that reads a prop depends on the parent's state (props.read.reactive).** On the
  machine, a run of a reaction of the child whose body, after operations that keep the run and
  complete, reads the prop `k` whose attribute reads the parent's state variable `s` (with or without
  `bind:`), records `s` as a dependency, when `s` existed when the run started (the parent created
  its state before the child). -/
theorem child_prop_dep {α : Type} (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (A : Attrs P) (key : PKey) (s : Nat)
    (ha : attrFind A key = some (.expr s) ∨ attrFind A key = some (.bound s))
    (pre : M P α) (hk : Keeps pre) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind ((propsOf A).get key) rest)))
    (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) (hs : s < h.nsrc)
    (hok : ∃ a h1, ((pre (startRun k h)).exec g.srcEquals st.src.val).1 = .ok a h1) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) :=
  react_reads_dep g hv e k pre hk _ rest s (prop_starts A key s ha) hge st h hm hs hok

/-- **A child that reads a key of the rest object depends on the parent's state
  (props.rest.reactive).** The same through the rest object of the `$props()` pattern, for a key
  that the pattern does not destructure and that is not reserved. -/
theorem child_rest_dep {α : Type} (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (A : Attrs P) (hidden : List PKey) (key : PKey) (hkey : key ∉ hidden) (s : Nat)
    (ha : attrFind A key = some (.expr s) ∨ attrFind A key = some (.bound s))
    (pre : M P α) (hk : Keeps pre) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind (restGet (propsOf A) hidden key) rest)))
    (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) (hs : s < h.nsrc)
    (hok : ∃ a h1, ((pre (startRun k h)).exec g.srcEquals st.src.val).1 = .ok a h1) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) :=
  react_reads_dep g hv e k pre hk _ rest s (rest_starts A hidden key hkey s ha) hge st h hm hs hok

/-- **A hidden key of the rest object adds no dependency (props.rest.contents).** On the machine, a
  run of a reaction of the child whose body reads, through the rest object, a key that the pattern
  destructures (or a reserved key), then continues with `rest`, records exactly the dependencies of
  the reaction that continues with `rest` on `undefined`: the parent's state behind that prop is
  not a dependency of the read. -/
theorem child_rest_hidden_deps (g : Graph (SV P)) (hv : g.variant = .spec) (e e' : Nat) (k : RK)
    (A : Attrs P) (hidden : List PKey) (key : PKey) (hkey : key ∈ hidden) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind (restGet (propsOf A) hidden key) rest))
    (hge' : g.eff e' = react k (rest .undef)) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) :
    sigs ((runEff g e st).effDeps e) = sigs ((runEff g e' st).effDeps e') := by
  rw [react_run_deps g hv e k _ hge st h hm, react_run_deps g hv e' k _ hge' st h hm]
  have : M.bind (restGet (propsOf A) hidden key) rest = rest .undef := by
    funext h1
    simp [restGet, hkey, M.bind, M.pure, Prg.bind]
  rw [this]

/-! ### The parent writes -/

/-- **A write of the parent re-runs the child (props.read.reactive, props.rest.reactive,
  props.mutate.proxy).** In every state that programs reach with teardowns, when the parent's state
  variable `s` existed from the start (`s < n0`), holds a value, and a child effect that is live and
  not held depends on it (as `child_prop_dep` and `child_rest_dep` give after a run), an assignment
  of the parent at the top level (an event handler) with a primitive that [[Equals]] finds different
  schedules the child effect, so the next flush re-runs it. -/
theorem parent_write_reruns_child {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hr : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (s : Nat) (hs : s < n0) (p : P)
    (hne : g.srcEquals s (.js (.prim p)) (st.src.val s) = false)
    (hun : st.src.val s = .unset → M.initOf h.inits s ≠ .js (.prim p)) (raw : Bool)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : Sig.src s ∈ sigs (st.effDeps e)) :
    e ∈ (topRun g (top (setVar E s raw (.prim p))) st).sched := by
  obtain ⟨⟨h0, hm0, _, _, hn⟩, _⟩ := treach_inv hg hr
  rw [hm] at hm0; cases hm0
  have hd' : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    unfold sigs at hd
    obtain ⟨d, hdm, hds⟩ := List.mem_map.mp hd
    exact ⟨d, hdm, hds⟩
  exact top_write_schedules hgr hrm (treach_sreach hr) hm _ s e he hl hh hd'
    (setVar_changes E g.srcEquals st.src.val (endRun h) s p rfl (show s < h.nsrc by omega) hne hun raw)

/-- **A prop whose value changes identity re-runs the child (props.read.reactive,
  reactivity.equality.object-identity).** In every state that programs reach with teardowns, when
  the parent's `$state.raw` variable `s` (`s < n0`) holds an object `o` and the child's effect
  depends on it, assigning another object `o'` (a new object, even with the same contents) at the top
  level schedules the child effect. -/
theorem identity_change_child {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hr : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (s : Nat) (hs : s < n0) (o o' : XJ P)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hso : st.src.val s = .js o)
    (ho : ∀ p, o' ≠ .prim p) (hu : o' ≠ .undef) (hne : o' ≠ o)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : Sig.src s ∈ sigs (st.effDeps e)) :
    e ∈ (topRun g (top (setVar E s true o')) st).sched := by
  obtain ⟨⟨h0, hm0, _, _, hn⟩, _⟩ := treach_inv hg hr
  rw [hm] at hm0; cases hm0
  have hd' : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    unfold sigs at hd
    obtain ⟨d, hdm, hds⟩ := List.mem_map.mp hd
    exact ⟨d, hdm, hds⟩
  exact identity_change_reruns E hgr hrm (treach_sreach hr) hm s e o o' hEq hso ho hu hne (by omega) he hl hh hd'

/-- **Assigning the same object changes nothing (reactivity.equality.object-identity, sec-set
  step 1).** When the parent's `$state.raw` variable holds an object and the parent assigns the same
  object, the run performs no Set that changes a source: [[Equals]] (StrictEquals) finds the value
  equal, so the values of the sources are unchanged and no reaction is marked. -/
theorem identity_same_unchanged (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)
    (h : H P) (s : Nat) (o : XJ P) (hrx : h.rx = none) (hEq : ∀ v w, eq s v w = svEq E.O v w)
    (hso : σ s = .js o) (ho : ∀ p, o ≠ .prim p) :
    ((setVar E s true o h).exec eq σ).2.2 = σ ∧ ∀ x, ¬ (setVar E s true o h).Changes eq x σ := by
  have hcm := checkMutation_ok h s (Or.inl hrx)
  have hself : eq s (.js o) (σ s) = true := by
    rw [hEq, hso]
    cases o with
    | prim p => exact absurd rfl (ho p)
    | undef => rfl
    | ext a => simp [svEq, xjEq]
    | prx a => simp [svEq, xjEq]
    | ho a => simp [svEq, xjEq]
  simp only [setVar, M.bind_eq, M.bind, hcm, Prg.bind, ↓reduceIte, M.pureStd_app, M.setS]
  constructor
  · simp only [Prg.exec]
    split <;> simp [Prg.exec, hself]
  · intro x
    simp only [Prg.Changes]
    split <;> simp [Prg.Changes, hself]

/-! ### The ownership check, computed from the component -/

/-- A child instance as the ownership check sees it (sec-state-dev-ownership): the attributes its
  parent passes, the properties of its `$props()` pattern (prop name, local name), the local name of
  its rest property, whether it has a parent component (not `mount` or `hydrate`), development mode
  and the client. -/
structure Child (P : Type) where
  attrs : Attrs P
  pattern : List (PKey × PKey)
  restLocal : Option PKey
  hasParent : Bool
  dev : Bool
  client : Bool

/-- The prop name of a local binding of the pattern (sec-props: `{ object: renamed }` binds
  `renamed` to the prop `object`). -/
def propOfLocal : List (PKey × PKey) → PKey → Option PKey
  | [], _ => none
  | (k, l') :: ps, l => if l' = l then some k else propOfLocal ps l

/-- A prop is bound or unset when the parent passes it with `bind:` or does not pass it
  (sec-state-dev-ownership). -/
def boundOrUnset (A : Attrs P) (k : PKey) : Bool :=
  match attrFind A k with
  | some (.bound _) => true
  | none => true
  | _ => false

/-- The mutation `root.key = v` in the child (sec-state-dev-ownership), where `root` is the local
  binding `l` of the pattern (`viaRest = none`) or the property `k1` of the rest object
  (`viaRest = some k1`): the value of the root is read from the props object; if it is a state proxy,
  the assignment is StateProxySet followed by the check, whose context is computed from the child;
  otherwise it is an assignment to an object that is not a state proxy (not modelled: no Set, no
  warning). -/
def childMutate (E : Env P) (C : Child P) (l : PKey) (viaRest : Option PKey) (key : PKey) (v : XJ P)
    (ignored : Bool) : M P Unit :=
  let k := match viaRest with
    | some k1 => k1
    | none => (propOfLocal C.pattern l).getD l
  M.bind ((propsOf C.attrs).get k) (fun root =>
    match root with
    | .prx i => ownMutation E ⟨C.dev, C.client, viaRest.isSome, k, l, boundOrUnset C.attrs, C.hasParent,
        [root], ignored⟩ i key v
    | _ => M.pure ())

/-- A read of a state variable returns its current value and writes nothing (sec-state-variables,
  props.read.current). -/
theorem getVar_exec (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) :
    ((getVar s h).exec eq σ).1 = .ok (decode (M.resolve h s (σ s))) h ∧
      ((getVar s h).exec eq σ).2.2 = σ := by
  unfold getVar M.getS
  simp only [M.bind_eq, M.bind]
  split <;> simp [Prg.exec, Prg.bind, M.pure]

/-- The run of the mutation when the root reads the parent's state variable `s` holding the proxy
  `i` (sec-state-dev-ownership). -/
theorem childMutate_exec (E : Env P) (C : Child P) (l : PKey) (viaRest : Option PKey) (key : PKey)
    (v : XJ P) (ign : Bool) (k : PKey)
    (hk : k = match viaRest with | some k1 => k1 | none => (propOfLocal C.pattern l).getD l)
    (s : Nat) (ha : attrFind C.attrs k = some (.expr s) ∨ attrFind C.attrs k = some (.bound s))
    (i : Nat) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (hs : σ s = .js (.prx i)) (h : H P) :
    ((childMutate E C l viaRest key v ign h).exec eq σ).1 =
      ((ownMutation E ⟨C.dev, C.client, viaRest.isSome, k, l, boundOrUnset C.attrs, C.hasParent,
        [.prx i], ign⟩ i key v h).exec eq σ).1 := by
  unfold childMutate
  simp only [← hk]
  unfold M.bind
  rw [Prg.exec_bind]
  have hget : (propsOf C.attrs).get k = getVar s := by
    rcases ha with ha | ha <;> simp [propsOf, ha, argGet]
  rw [hget]
  obtain ⟨h1, h2⟩ := getVar_exec eq σ h s
  rw [h1, h2]
  simp [M.resolve, hs, decode]

/-- **A mutation of a prop that the parent passed without `bind:` warns
  (state.dev.ownership-mutation).** In development mode on the client, in a child with a parent
  component, when the root of the mutation is the local binding `l` of the pattern for the prop `k`
  (renamed or not: the prop is found by its prop name), the parent passes `k` as an expression of its
  state variable `s` without `bind:`, and `s` holds a state proxy, every run of the mutation whose
  StateProxySet completes adds exactly one warning `ownership_invalid_mutation`, unless a
  `svelte-ignore` comment names it. -/
theorem child_mutation_warns (E : Env P) (C : Child P) (l k : PKey) (hl : propOfLocal C.pattern l = some k)
    (key : PKey) (v : XJ P) (ign : Bool) (s : Nat) (ha : attrFind C.attrs k = some (.expr s))
    (hdev : C.dev = true) (hcl : C.client = true) (hpar : C.hasParent = true)
    (i : Nat) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (hs : σ s = .js (.prx i)) (h h' : H P)
    (u : Unit) (hok : ((proxySet E i key v h).exec eq σ).1 = .ok u h') :
    ∃ h'', ((childMutate E C l none key v ign h).exec eq σ).1 = .ok () h'' ∧
      h''.warns = h'.warns ++ (if ign then [] else ["ownership_invalid_mutation"]) := by
  rw [childMutate_exec E C l none key v ign k (by simp [hl]) s (Or.inl ha) i eq σ hs h]
  obtain ⟨h'', h1, h2⟩ := own_mutation_warns E _ i key v eq σ h h' u hok
  refine ⟨h'', h1, ?_⟩
  rw [h2]
  have hb : boundOrUnset C.attrs k = false := by simp [boundOrUnset, ha]
  cases ign <;> simp [ownWarns, hdev, hcl, hpar, hb, allProxies]

/-- **A prop passed with `bind:` never warns (state.dev.ownership-mutation-bound).** The same mutation,
  when the parent passes `k` with `bind:`, adds no warning. -/
theorem child_mutation_bound (E : Env P) (C : Child P) (l k : PKey) (hl : propOfLocal C.pattern l = some k)
    (key : PKey) (v : XJ P) (ign : Bool) (s : Nat) (ha : attrFind C.attrs k = some (.bound s))
    (i : Nat) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (hs : σ s = .js (.prx i)) (h h' : H P)
    (u : Unit) (hok : ((proxySet E i key v h).exec eq σ).1 = .ok u h') :
    ∃ h'', ((childMutate E C l none key v ign h).exec eq σ).1 = .ok () h'' ∧ h''.warns = h'.warns := by
  rw [childMutate_exec E C l none key v ign k (by simp [hl]) s (Or.inr ha) i eq σ hs h]
  obtain ⟨h'', h1, h2⟩ := own_mutation_warns E _ i key v eq σ h h' u hok
  refine ⟨h'', h1, ?_⟩
  rw [h2]
  have hb : boundOrUnset C.attrs k = true := by simp [boundOrUnset, ha]
  simp [ownWarns, hb]

/-- **A rest property never warns (state.dev.ownership-rest).** A mutation whose root is the property
  `k1` of the rest object adds no warning, whatever the parent passes. -/
theorem child_mutation_rest (E : Env P) (C : Child P) (l k1 : PKey) (key : PKey) (v : XJ P) (ign : Bool)
    (s : Nat) (ha : attrFind C.attrs k1 = some (.expr s) ∨ attrFind C.attrs k1 = some (.bound s))
    (i : Nat) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (hs : σ s = .js (.prx i)) (h h' : H P)
    (u : Unit) (hok : ((proxySet E i key v h).exec eq σ).1 = .ok u h') :
    ∃ h'', ((childMutate E C l (some k1) key v ign h).exec eq σ).1 = .ok () h'' ∧ h''.warns = h'.warns := by
  rw [childMutate_exec E C l (some k1) key v ign k1 rfl s ha i eq σ hs h]
  obtain ⟨h'', h1, h2⟩ := own_mutation_warns E _ i key v eq σ h h' u hok
  refine ⟨h'', h1, ?_⟩
  rw [h2]
  simp [ownWarns]

end SvelteReactivity.StateExt.Rows46
