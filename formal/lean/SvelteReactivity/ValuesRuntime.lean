/-
  Annex D.1, reactivity values: small models of runtime facts of chapters 04 to 07 that the
  machine of `Theorems.lean` leaves out: `$effect.tracking()` (sec-effect-tracking), abort
  signals of reactions (sec-reactivity-abort-signal), exceptions of teardowns
  (sec-runteardown, reactivity.error.teardown), `$props.id()` (sec-props-id-client,
  sec-props-id-server), `$host()` (sec-host-rune-runtime), `$inspect` (sec-evaluateinspect),
  `$state.eager` (sec-evaluateeager) and the scheduling functions on the server
  (sec-reactivity-server).

  None of these models is connected to the machine of `Theorems.lean`. Several are
  transcriptions whose theorem restates the definition, so that the definition is checked
  against the requirement only by reading it and by the conformance tests: `tracking_spec`
  (`$effect.tracking()`), `host_spec` (`$host()`), `inspect_calls` (`$inspect`, whose reads are a
  parameter), `eager_value` (`$state.eager` without pending work only) and `server_spec`. The
  abort signals, the exceptions of teardowns and `$props.id()` have theorems that are not
  restatements: the order of events across runs, the teardowns called before an unhandled
  exception, and when identifiers are distinct or collide.
-/
import SvelteReactivity.ValuesProxy

namespace SvelteReactivity.Values

set_option linter.unusedSectionVars false

/-! ### `$effect.tracking()` (sec-effect-tracking) -/

/-- Where code runs, as far as the active reaction is concerned (sec-updatereaction,
  sec-runteardown, sec-effect-root): the function of a user effect (`$effect`), of a pre effect,
  a template expression (a render effect), the function of a derived, the function of a root
  effect (`$effect.root`, whose ActiveReaction is null, step 3 of sec-updatereaction), a teardown
  (step 4 of sec-runteardown sets ActiveReaction to null), the top level of an instance script,
  an event handler or another callback outside any reaction, or an async effect function after
  its first `await` (its synchronous execution is over). -/
inductive Site where
  | userEffect
  | preEffect
  | template
  | derived
  | rootEffect
  | teardown
  | script
  | handler
  | afterAwait
  deriving DecidableEq, Repr

/-- Whether ActiveReaction is not null at that site (sec-updatereaction). -/
def Site.active : Site → Bool
  | .userEffect | .preEffect | .template | .derived => true
  | .rootEffect | .teardown | .script | .handler | .afterAwait => false

/-- `$effect.tracking()` (sec-effect-tracking-runtime-client): ActiveReaction is not null and the
  call is not inside `untrack`; on the server, false everywhere. -/
def tracking (server : Bool) (site : Site) (untracked : Bool) : Bool :=
  !server && site.active && !untracked

/-- **`$effect.tracking()`** (effect.tracking; a transcription of `Site.active`, which is the table
  of the requirement): true in the functions of `$effect` and
  `$effect.pre`, in template expressions and in deriveds, outside `untrack`; false at the top
  level of an instance script, in event handlers and other callbacks, inside `untrack`, in
  teardowns, in the function of `$effect.root`, after the first `await` of an async effect, and
  on the server. -/
theorem tracking_spec (server : Bool) (site : Site) (untracked : Bool) :
    tracking server site untracked = true ↔
      server = false ∧ untracked = false ∧
        (site = .userEffect ∨ site = .preEffect ∨ site = .template ∨ site = .derived) := by
  cases server <;> cases untracked <;> cases site <;> simp [tracking, Site.active]

/-! ### Abort signals of reactions (sec-reactivity-abort-signal) -/

/-- The abort controllers of one reaction (sec-reactivity-abort-runs): whether a run is in
  progress, the controller of the current run, if `getAbortSignal()` created one (a number), the
  controller of the previous run, if it is not aborted yet, and the controllers aborted so far, in
  order, with the number of the next controller. -/
structure AbortSt where
  running : Bool
  cur : Option Nat
  prev : Option Nat
  aborted : List Nat
  next : Nat
  deriving DecidableEq, Repr

/-- An event of the life of the reaction: a run starts (step 5 of sec-updatereaction aborts the
  controller of the previous run), `getAbortSignal()` is called during it, the run ends (its
  controller becomes that of the previous run), the effect is destroyed as a child of a
  destroyed or re-run effect (DestroyEffectChildren aborts its controller before its teardown),
  or the effect is destroyed by the re-evaluation of the derived that owns it (step 5 of
  sec-executederived, which does not abort it). -/
inductive AbortEv where
  | start
  | signal
  | finish
  | destroy
  | destroyOwned
  deriving DecidableEq, Repr

/-- The result of `getAbortSignal()` (a controller), if the event is a call of it
  (sec-reactivity-abort-runs, step 5 of sec-updatereaction, sec-destroyeffect). -/
def AbortSt.step (s : AbortSt) : AbortEv → Option Nat × AbortSt
  | .start =>
    (none, { s with running := true, cur := none, prev := none,
                    aborted := s.aborted ++ (match s.prev with | some c => [c] | none => []) })
  | .signal =>
    match s.cur with
    | some c => (some c, s)
    | none => (some s.next, { s with cur := some s.next, next := s.next + 1 })
  | .finish => (none, { s with running := false, prev := s.cur, cur := none })
  | .destroy =>
    (none, { s with running := false, cur := none, prev := none,
                    aborted := s.aborted ++ (match s.prev with | some c => [c] | none => []) ++
                      (match s.cur with | some c => [c] | none => []) })
  | .destroyOwned => (none, { s with running := false, cur := none, prev := none })

/-- Runs the events, collecting the results of the calls of `getAbortSignal()`
  (sec-reactivity-abort-runs). -/
def AbortSt.run : AbortSt → List AbortEv → List (Option Nat) × AbortSt
  | s, [] => ([], s)
  | s, e :: es => let (r, s1) := s.step e; let (rs, s2) := s1.run es; (r :: rs, s2)

/-- A reaction that has not run yet and has no controller (sec-reactivity-abort-runs). -/
def AbortSt.init : AbortSt := ⟨false, none, none, [], 0⟩

/-- **Same run, same signal** (reactivity.abort.same-run): two calls of `getAbortSignal()` in the
  same run return the same controller, which is not aborted by the call. -/
theorem abort_same_run (s : AbortSt) :
    let (c1, s1) := s.step .signal
    let (c2, s2) := s1.step .signal
    c1 = c2 ∧ c1.isSome ∧ s2 = s1 ∧ s1.aborted = s.aborted := by
  cases h : s.cur <;> simp [AbortSt.step, h]

/-- **A re-run aborts the signal of the previous run before it starts** (reactivity.abort.rerun):
  the controller that `getAbortSignal()` returned in a run is not aborted when the run ends, and
  is aborted when the next run starts, before its function runs. -/
theorem abort_rerun (s : AbortSt) :
    let (c, s1) := s.step .signal
    let s2 := (s1.step .finish).2
    let s3 := (s2.step .start).2
    ∃ k, c = some k ∧ s2.aborted = s.aborted ∧ s3.aborted = s.aborted ++ [k] := by
  cases h : s.cur <;> simp [AbortSt.step, h]

/-- **Destruction aborts the signal** (reactivity.abort.destroy): an effect destroyed by
  DestroyEffectChildren, during a run or after it, has the controller of that run aborted. -/
theorem abort_destroy (s : AbortSt) (fin : Bool) :
    let (c, s1) := s.step .signal
    let s2 := if fin then (s1.step .finish).2 else s1
    let s3 := (s2.step .destroy).2
    ∃ k, c = some k ∧ k ∈ s3.aborted := by
  cases h : s.cur <;> cases fin <;> cases hp : s.prev <;> simp [AbortSt.step, h, hp]

/-- **The re-evaluation of the owning derived does not abort** (reactivity.abort.derived-owned):
  the destruction of an owned effect by step 5 of sec-executederived aborts no controller. -/
theorem abort_owned (s : AbortSt) : (s.step .destroyOwned).2.aborted = s.aborted := by
  simp [AbortSt.step]

/-! ### Exceptions of teardowns (sec-runteardown, reactivity.error.teardown) -/

/-- The teardowns that a destruction calls, in order (children before parents,
  sec-destroyeffect): for each, whether it throws. `handled` tells whether an error boundary
  above the effects handles the exceptions (step 7 of sec-runteardown). The result is the list
  of the teardowns called, and whether an exception propagates out of the destruction. -/
def runTeardowns (handled : Bool) : List (Nat × Bool) → List Nat × Bool
  | [] => ([], false)
  | (e, throws) :: rest =>
    if throws && !handled then ([e], true)
    else let (called, exc) := runTeardowns handled rest; (e :: called, exc)

/-- **Handled exceptions of teardowns** (reactivity.error.teardown): when an error boundary
  handles them, every teardown of the destruction is called, in order, and no exception
  propagates. -/
theorem teardowns_handled (l : List (Nat × Bool)) : runTeardowns true l = (l.map (·.1), false) := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨e, t⟩ := x; simp [runTeardowns, ih]

/-- **Unhandled exceptions of teardowns** (reactivity.error.teardown-no-boundary): when no error
  boundary handles it, the first teardown that throws is the last called: the teardowns after it
  are not called, and the exception propagates out of the destruction. -/
theorem teardowns_unhandled (pre post : List (Nat × Bool)) (e : Nat)
    (hpre : ∀ x ∈ pre, x.2 = false) :
    runTeardowns false (pre ++ (e, true) :: post) = (pre.map (·.1) ++ [e], true) := by
  induction pre with
  | nil => simp [runTeardowns]
  | cons x pre ih =>
    obtain ⟨e', t'⟩ := x
    have ht : t' = false := hpre (e', t') (by simp)
    subst ht
    simp [runTeardowns, ih (fun y hy => hpre y (by simp [hy]))]

/-! ### `$props.id()` (sec-props-id-client, sec-props-id-server) -/

/-- An identifier of `$props.id()`: the `n`-th identifier produced on the client (`client n`), or
  the `n`-th identifier of a server render whose `idPrefix` option is `pfx` (`server pfx n`;
  `none` when the option is absent or empty). The string format is implementation-defined
  (sec-props-id-server); the model assumes what the reference implementation's format gives: the
  string of an identifier determines it (`c` and the number on the client; the prefix and `-`, if
  any, then `s` and the number on the server, where the number is the part after the last `s`).
  In particular, two server renders with the same `idPrefix` produce the same identifiers, since
  the counter is per render (`${id_prefix}s${uid++}` in `internal/server/renderer.js`). -/
inductive PropsId where
  | client (n : Nat)
  | server (pfx : Option String) (n : Nat)
  deriving DecidableEq, Repr

/-- The instances of one client runtime, in creation order (sec-props-id-client): each is created
  on the client, or hydrated from the instance of server render `r` that received the `n`-th
  identifier of that render (read from the server output, sec-hydration-markers). -/
inductive Origin where
  | client
  | hydrated (render n : Nat)
  deriving DecidableEq, Repr

/-- The identifiers that the client runtime gives the instances, in order (props.id.hydration,
  props.id.client-distinct): a counter for the instances created on the client, and the server's
  identifier for a hydrated instance; `pfx r` is the `idPrefix` of server render `r`. -/
def clientIds (pfx : Nat → Option String) : Nat → List Origin → List PropsId
  | _, [] => []
  | k, .client :: l => .client k :: clientIds pfx (k + 1) l
  | k, .hydrated r n :: l => .server (pfx r) n :: clientIds pfx k l

/-- The identifiers of one server render with the `idPrefix` `p` and `m` instances using
  `$props.id()` (sec-props-id-server). -/
def serverIds (p : Option String) (m : Nat) : List PropsId := (List.range m).map (.server p)

/-- **Server uniqueness** (props.id.server-unique): the identifiers of one server render are
  distinct. -/
theorem server_unique (p : Option String) (m : Nat) : (serverIds p m).Nodup := by
  unfold serverIds List.Nodup
  rw [List.pairwise_map]
  exact (List.nodup_range).imp (fun hne heq => hne (by injection heq))

/-- **Hydration** (props.id.hydration): a hydrated instance gets the identifier that the server
  render produced for it. -/
theorem hydrated_id (pfx : Nat → Option String) (k r n : Nat) (l : List Origin) :
    (clientIds pfx k (.hydrated r n :: l)).head? = some (.server (pfx r) n) := rfl

theorem clientIds_client_ge (pfx : Nat → Option String) (k : Nat) :
    ∀ (l : List Origin) (j : Nat), .client j ∈ clientIds pfx k l → k ≤ j
  | [], _, h => by simp [clientIds] at h
  | .client :: l, j, h => by
    simp only [clientIds, List.mem_cons] at h
    rcases h with h | h
    · cases h; exact Nat.le_refl _
    · exact Nat.le_of_succ_le (clientIds_client_ge pfx (k + 1) l j h)
  | .hydrated _ _ :: l, j, h => by
    simp only [clientIds, List.mem_cons] at h
    rcases h with h | h
    · cases h
    · exact clientIds_client_ge pfx k l j h

/-- The server identifiers that hydrated instances carry: the `idPrefix` of their render and
  their number (props.id.hydration). -/
def hydKeys (pfx : Nat → Option String) : List Origin → List (Option String × Nat)
  | [] => []
  | .client :: l => hydKeys pfx l
  | .hydrated r n :: l => (pfx r, n) :: hydKeys pfx l

theorem server_mem_clientIds (pfx : Nat → Option String) (p : Option String) (n : Nat) :
    ∀ (k : Nat) (l : List Origin), PropsId.server p n ∈ clientIds pfx k l → (p, n) ∈ hydKeys pfx l
  | _, [], h => by simp [clientIds] at h
  | k, .client :: l, h => by
    simp only [clientIds, List.mem_cons, reduceCtorEq, false_or] at h
    exact server_mem_clientIds pfx p n (k + 1) l h
  | k, .hydrated a b :: l, h => by
    simp only [clientIds, List.mem_cons, PropsId.server.injEq] at h
    simp only [hydKeys, List.mem_cons, Prod.mk.injEq]
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (server_mem_clientIds pfx p n k l h)

/-- **Distinct identifiers in a client runtime** (props.id.unique, props.id.client-distinct): the
  identifiers that a client runtime gives its instances are distinct exactly when no two
  hydrated instances carry the same server identifier (the same `idPrefix` and number). The
  identifiers produced on the client are always distinct from each other and from every server
  identifier. -/
theorem clientIds_nodup_iff (pfx : Nat → Option String) (k : Nat) (l : List Origin) :
    (clientIds pfx k l).Nodup ↔ (hydKeys pfx l).Nodup := by
  induction l generalizing k with
  | nil => simp [clientIds, hydKeys]
  | cons o l ih =>
    cases o with
    | client =>
      simp only [clientIds, hydKeys, List.nodup_cons]
      constructor
      · exact fun h => (ih (k + 1)).1 h.2
      · exact fun h => ⟨fun hm => by have := clientIds_client_ge pfx (k + 1) l k hm; omega, (ih (k + 1)).2 h⟩
    | hydrated r n =>
      simp only [clientIds, hydKeys, List.nodup_cons]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hm => h1 ?_, (ih k).1 h2⟩
        clear h1 h2 ih
        induction l generalizing k with
        | nil => simp [hydKeys] at hm
        | cons o l ih' =>
          cases o with
          | client =>
            simp only [hydKeys] at hm
            simp only [clientIds, List.mem_cons, reduceCtorEq, false_or]
            exact ih' (k + 1) hm
          | hydrated a b =>
            simp only [hydKeys, List.mem_cons, Prod.mk.injEq] at hm
            simp only [clientIds, List.mem_cons, PropsId.server.injEq]
            rcases hm with ⟨h1, h2⟩ | hm
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr (ih' k hm)
      · rintro ⟨h1, h2⟩
        exact ⟨fun hm => h1 (server_mem_clientIds pfx _ _ k l hm), (ih k).2 h2⟩

/-- The render and number of each hydrated instance, in order (props.id.hydration). -/
def hydPairs : List Origin → List (Nat × Nat)
  | [] => []
  | .client :: l => hydPairs l
  | .hydrated r n :: l => (r, n) :: hydPairs l

theorem hydKeys_eq (pfx : Nat → Option String) :
    ∀ l : List Origin, hydKeys pfx l = (hydPairs l).map (fun x => (pfx x.1, x.2))
  | [] => rfl
  | .client :: l => hydKeys_eq pfx l
  | .hydrated r n :: l => by simp [hydKeys, hydPairs, hydKeys_eq pfx l]

/-- **Distinct prefixes** (props.id.unique, props.id.client-distinct, api.render.id-prefix): when
  each identifier of a server render is hydrated at most once and the renders whose output the
  runtime hydrates have pairwise distinct `idPrefix` options, the identifiers of the client
  runtime are distinct. -/
theorem client_distinct (pfx : Nat → Option String) (k : Nat) (l : List Origin)
    (hp : ∀ x ∈ hydPairs l, ∀ y ∈ hydPairs l, pfx x.1 = pfx y.1 → x.1 = y.1)
    (hn : (hydPairs l).Nodup) :
    (clientIds pfx k l).Nodup := by
  rw [clientIds_nodup_iff, hydKeys_eq]
  unfold List.Nodup at hn ⊢
  rw [List.pairwise_map]
  refine hn.imp_of_mem (fun {x y} hx hy hne heq => hne ?_)
  simp only [Prod.mk.injEq] at heq
  exact Prod.ext (hp x hx y hy heq.1) heq.2

/-- **One server render** (props.id.unique, props.id.client-distinct): when the hydrated instances
  come from one server render and each of its identifiers is hydrated once, the identifiers of
  the client runtime are distinct, whatever the `idPrefix`. -/
theorem client_distinct_one_render (pfx : Nat → Option String) (k r : Nat) (l : List Origin)
    (hl : ∀ x ∈ hydPairs l, x.1 = r) (hn : (hydPairs l).Nodup) :
    (clientIds pfx k l).Nodup :=
  client_distinct pfx k l (fun x hx y hy _ => (hl x hx).trans (hl y hy).symm) hn

/-- **Two server renders with the same `idPrefix` collide** (props.id.unique): when a client
  runtime hydrates the output of two server renders that have the same `idPrefix` option (in
  particular, none), the first identifiers of the two renders are the same, so two distinct
  instances of the runtime get the same identifier. The reference implementation behaves in
  this way (both get `s1`); props.id.unique then holds only if the renders use distinct `idPrefix`
  options (sec-annex-d-lean-values-ext, defects). -/
theorem two_renders_collide (pfx : Nat → Option String) (k r r' n : Nat) (hp : pfx r = pfx r') :
    ¬ (clientIds pfx k [.hydrated r n, .hydrated r' n]).Nodup := by
  simp [clientIds, hp]

/-! ### `$host()` (sec-host-rune-runtime) -/

/-- How a component instance was created (sec-host-rune-runtime): by the custom element wrapper
  (with the element `h`),
  with `mount`, `hydrate` or as a child component, or during server rendering. -/
inductive Creation (H : Type) where
  | customElement (h : H)
  | regular
  | server

/-- `$host()`: the host element when the custom element wrapper created the instance, `none`
  (undefined) otherwise (host.value, host.not-custom-element) (sec-host-rune-runtime). -/
def host {H : Type} : Creation H → Option H
  | .customElement h => some h
  | _ => none

/-- `$host()` (host.value, host.not-custom-element; a transcription: the theorem restates the
  definition). -/
theorem host_spec {H : Type} (c : Creation H) :
    (∀ h, c = .customElement h → host c = some h) ∧
    ((c = .regular ∨ c = .server) → host c = none) := by
  cases c <;> simp [host]

/-! ### `$inspect` (sec-evaluateinspect) -/

/-- The calls of the callback of `$inspect(...).with(cb)` in development mode
  (inspect.with.init, inspect.with.update, inspect.unchanged): `init` when it is evaluated, then
  `update` after each write that changes a source that the last evaluation of the inspected
  values read (with a snapshot, so every source reached from an inspected state proxy,
  inspect.deep). The write is given by the source it writes and whether [[Equals]] found it
  unchanged. `reads` gives the reads of an evaluation in a given state (numbered by writes). -/
def inspectCalls (reads : Nat → List Nat) (writes : List (Nat × Bool)) : List (Option Nat) :=
  none :: (List.range writes.length).filterMap (fun k =>
    match writes[k]? with
    | some w => if !w.2 && decide (w.1 ∈ reads k) then some (some (k + 1)) else none
    | none => none)

/-- **`$inspect` calls** (inspect.with.init, inspect.with.update, inspect.unchanged; a
  transcription: `inspectCalls` is the filter of this condition, and which sources an evaluation
  reads, including the deep reads of inspect.deep, is the parameter `reads`): the first call is
  `init`; there is one `update` call per write that changes a source read by the last
  evaluation, and none for a write that does not change its source. -/
theorem inspect_calls (reads : Nat → List Nat) (writes : List (Nat × Bool)) (k : Nat)
    (hk : k < writes.length) :
    (inspectCalls reads writes).head? = some none ∧
    (some (k + 1) ∈ inspectCalls reads writes ↔
      writes[k].2 = false ∧ writes[k].1 ∈ reads k) := by
  refine ⟨rfl, ?_⟩
  simp only [inspectCalls, List.mem_cons, reduceCtorEq, false_or, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [List.getElem?_eq_getElem hj] at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Nat.add_right_cancel_iff] at h
      subst h
      simp at hc; exact hc
    · cases h
  · rintro ⟨h1, h2⟩
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem hk]
    simp [h1, h2]

/-! ### `$state.eager` (sec-evaluateeager) and the server (sec-reactivity-server) -/

/-- EvaluateEager(fn) with no pending batch: outside a reaction, `fn()`; inside one, a Get of the
  eager version source of the reaction, then `fn()` with the current values. The result is a
  value and the reads (sources, in order) that the reaction depends on (sec-evaluateeager). -/
def evalEager {V : Type} (inReaction : Bool) (version : Nat) (fn : (Nat → V) → V × List Nat)
    (σ : Nat → V) : V × List Nat :=
  if inReaction then let (v, rs) := fn σ; (v, version :: rs) else fn σ

/-- **`$state.eager` without pending work** (state.eager.outside-reaction, state.eager.no-pending;
  a transcription; state.eager.pending, the case of a batch waiting for async work, is not
  modelled):
  it evaluates to the value of its expression, inside or outside a reaction, and in a reaction it
  depends on what the expression reads (and on its eager version source). -/
theorem eager_value {V : Type} (inR : Bool) (version : Nat) (fn : (Nat → V) → V × List Nat)
    (σ : Nat → V) :
    (evalEager inR version fn σ).1 = (fn σ).1 ∧ ∀ i ∈ (fn σ).2, i ∈ (evalEager inR version fn σ).2 := by
  unfold evalEager
  cases inR
  · simp
  · simp only [ite_true, List.mem_cons, true_and]
    exact fun i hi => Or.inr hi

/-- The scheduling functions of the server build (sec-reactivity-server): `flushSync()` does
  nothing and returns undefined, `untrack(fn)` calls `fn`, `tick()` and `settled()` return
  promises that resolve to undefined (`none` stands for undefined), and a write schedules
  nothing (the list of scheduled effects stays empty). -/
structure ServerRt (V : Type) where
  flushSync : Unit → Option V := fun _ => none
  untrack : (Unit → V) → V := fun f => f ()
  tick : Unit → Option V := fun _ => none
  schedule : List Nat → Nat → List Nat := fun sched _ => sched

/-- The scheduling functions of the server (sec-reactivity-server; a transcription: the theorem
  restates the default fields of `ServerRt`, and nothing connects them to the server runtime). -/
theorem server_spec {V : Type} (f : Unit → V) (sched : List Nat) (i : Nat) :
    let rt : ServerRt V := {}
    rt.flushSync () = none ∧ rt.untrack f = f () ∧ rt.tick () = none ∧ rt.schedule sched i = sched := by
  simp

end SvelteReactivity.Values
