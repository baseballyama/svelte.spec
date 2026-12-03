/-
  Annex D.6 (SvelteRender), components: small models of the remaining runtime constructs of
  components and template tags, each a transcription of its abstract operation with the laws that
  the requirements state.

  * `$bindable` props (sec-bindable-rune-client): bound props read and write the parent's binding,
    unbound props are local until the parent passes a different value.
  * Raw snippets (sec-createrawsnippet, sec-renderrawsnippet): one call of `render` per render, one
    getter per argument, `setup` after the insertion, the teardown when destroyed, adoption in
    hydration.
  * Debug tags (sec-renderdebugtag): one log at the mount and one per flush in which an argument
    changed (by the equality of its signal, not by the content of the snapshot).
  * Declaration tags (sec-evaluatedeclarationtag): source order and the temporal dead zone.
  * Boundaries (sec-boundaryhandleerrornow, sec-boundaryfail, the reset function): `transformError`,
    `onerror`, the `failed` snippet, reset, and a failed boundary in hydration.
  * The order of head content (sec-svelte-head-order): `svelte:head` is hoisted, and the title is
    that of the title element instantiated last.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.ComponentsApi

namespace SvelteRender.Comp

set_option linter.unusedSectionVars false

/-! ## `$bindable` -/

/-- A prop of a child instance (sec-bindable-rune-client, sec-propvalue): whether the parent binds
    it (`bind:`, and the child declared it with `$bindable`), the value of the parent's binding or
    expression, and the value assigned by the child while unbound, which lasts until the parent
    passes a different value (props.reassign.local, props.reassign.parent-wins). -/
structure BProp (V : Type) where
  bound : Bool
  parent : V
  own : Option V

section bindable
variable {V : Type} (undef : V → Bool) (fallback : Option V)

/-- Instantiation of a prop (bindable.bind-undefined): a bound prop with a fallback expression
    whose binding is undefined throws `props_invalid_value`. `bindable` is whether the child
    declared the prop with `$bindable` (bindable.not-bindable: otherwise a `bind:` does not bind). -/
def BProp.create (bindable bind : Bool) (v : V) : Except String (BProp V) :=
  if bindable && bind && undef v && fallback.isSome then .error "props_invalid_value"
  else .ok ⟨bindable && bind, v, none⟩

/-- Reading the prop in the child (bindable.bound.read, bindable.unbound.local,
    bindable.fallback.unbound). -/
def BProp.read (b : BProp V) : V :=
  if b.bound then b.parent
  else match b.own with
    | some v => v
    | none => if undef b.parent then fallback.getD b.parent else b.parent

/-- An assignment of the child (bindable.bound.write, bindable.unbound.local): a bound prop writes
    the parent's binding; an unbound one is local. -/
def BProp.write (b : BProp V) (v : V) : BProp V :=
  if b.bound then { b with parent := v } else { b with own := some v }

/-- The parent passes the value `w` (a change of its binding or expression): a local value of an
    unbound prop is dropped when `w` is a different value (`same` is the comparison of the props
    object, props.reassign.parent-wins). -/
def BProp.pass (same : V → V → Bool) (b : BProp V) (w : V) : BProp V :=
  if b.bound then { b with parent := w }
  else if same b.parent w then { b with parent := w } else ⟨false, w, none⟩

/-- bindable.bound.write: after an assignment in the child, the parent's binding and the child's
    reads both have the new value. -/
theorem bound_write (b : BProp V) (v : V) (h : b.bound = true) :
    (b.write v).parent = v ∧ (b.write v).read undef fallback = v := by
  simp [BProp.write, BProp.read, h]

/-- bindable.bound.read: a bound prop follows the parent's binding. -/
theorem bound_pass (same : V → V → Bool) (b : BProp V) (w : V) (h : b.bound = true) :
    (b.pass same w).read undef fallback = w := by
  simp [BProp.pass, BProp.read, h]

/-- bindable.unbound.local: an assignment in the child of an unbound prop does not reach the
    parent, and the child reads it. -/
theorem unbound_write (b : BProp V) (v : V) (h : b.bound = false) :
    (b.write v).parent = b.parent ∧ (b.write v).read undef fallback = v := by
  simp [BProp.write, BProp.read, h]

/-- props.reassign.parent-wins: when the parent passes a different value, the child reads it. -/
theorem unbound_parent_wins (same : V → V → Bool) (b : BProp V) (w : V) (h : b.bound = false)
    (hd : same b.parent w = false) (hu : undef w = false) :
    (b.pass same w).read undef fallback = w := by
  simp [BProp.pass, BProp.read, h, hd, hu]

/-- bindable.fallback.unbound: an unbound prop whose value is undefined reads the fallback. -/
theorem unbound_fallback (b : BProp V) (h : b.bound = false) (ho : b.own = none)
    (hu : undef b.parent = true) (d : V) (hf : fallback = some d) :
    b.read undef fallback = d := by
  simp [BProp.read, h, ho, hu, hf]

/-- bindable.bind-undefined: binding undefined to a bindable prop with a fallback throws
    `props_invalid_value`; without a fallback it is allowed. -/
theorem bind_undefined (v : V) (hu : undef v = true) :
    BProp.create undef fallback true true v = .error "props_invalid_value" ↔ fallback.isSome = true := by
  unfold BProp.create
  cases h : fallback.isSome <;> simp [hu]

/-- bindable.not-bindable: `bind:` on a prop that is not declared with `$bindable` gives an
    unbound prop: the child's assignments stay local. -/
theorem not_bindable_local (v w : V) :
    ∀ b, BProp.create undef fallback false true v = .ok b → (b.write w).parent = v := by
  intro b h
  simp [BProp.create] at h
  subst h; simp [BProp.write]

end bindable

/-! ## Raw snippets -/

/-- The observable steps of a raw snippet (sec-renderrawsnippet). -/
inductive RawEv where
  | called (getters : Nat)
  | render
  | inserted
  | adopted
  | setup
  | teardown
deriving DecidableEq, Repr

/-- RenderRawSnippet (sec-renderrawsnippet) for a render tag with `n` arguments: the function is
    called with one getter per argument (step 2), `render` is called and its element inserted
    (step 4), or the server's element is adopted when hydrating (step 3), then `setup` is called
    when it is neither undefined nor null (step 5). -/
def rawRender (n : Nat) (hydrating hasSetup : Bool) : List RawEv :=
  [.called n] ++ (if hydrating then [.adopted] else [.render, .inserted]) ++
    (if hasSetup then [.setup] else [])

/-- A run of a raw snippet (sec-renderrawsnippet, snippet.raw.teardown): its render, then its
    destruction, which calls the teardown that `setup` returned, if any. Updates of the arguments
    are not inputs of the model: that they call nothing of the snippet (snippet.raw.not-reactive) is
    a modelling assumption, and the effects that `setup` creates are not modelled. -/
def rawRun (n : Nat) (hydrating hasSetup hasTeardown : Bool) : List RawEv :=
  rawRender n hydrating hasSetup ++ (if hasSetup && hasTeardown then [.teardown] else [])

/-- snippet.raw.getters, snippet.raw.setup, snippet.raw.teardown, snippet.raw.hydrate: `render` is
    called once (and not when hydrating), the function receives one getter per argument, `setup` is
    called after the insertion or adoption and only when given, and the teardown is called once,
    last, exactly when `setup` returned one. A transcription of RenderRawSnippet: the laws follow
    from the definition. -/
theorem raw_run (n : Nat) (hydrating hasSetup hasTeardown : Bool) :
    (rawRun n hydrating hasSetup hasTeardown).count .render = (if hydrating then 0 else 1) ∧
      (rawRun n hydrating hasSetup hasTeardown).head? = some (.called n) ∧
      (hasSetup = true → ∃ pre post, rawRun n hydrating hasSetup hasTeardown =
        pre ++ [.setup] ++ post ∧ (RawEv.inserted ∈ pre ∨ RawEv.adopted ∈ pre)) ∧
      (hasSetup = false → RawEv.setup ∉ rawRun n hydrating hasSetup hasTeardown) ∧
      (rawRun n hydrating hasSetup hasTeardown).count .teardown =
        (if hasSetup && hasTeardown then 1 else 0) ∧
      (hasSetup && hasTeardown = true →
        (rawRun n hydrating hasSetup hasTeardown).getLast? = some .teardown) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hydrating <;> cases hasSetup <;> cases hasTeardown <;>
      simp [rawRun, rawRender]
  · simp [rawRun, rawRender]
  · intro hs; subst hs
    refine ⟨[.called n] ++ (if hydrating then [.adopted] else [.render, .inserted]),
      (if hasTeardown then [.teardown] else []), ?_, ?_⟩
    · simp [rawRun, rawRender]
    · cases hydrating <;> simp
  · intro hs; subst hs
    cases hydrating <;> simp [rawRun, rawRender]
  · cases hydrating <;> cases hasSetup <;> cases hasTeardown <;>
      simp [rawRun, rawRender]
  · intro h
    cases hydrating <;> cases hasSetup <;> cases hasTeardown <;>
      simp_all [rawRun, rawRender]

/-! ## Debug tags -/

/-- A flush after the mount, as far as a debug tag is concerned (sec-renderdebugtag, debug.rerun):
    whether a signal that its render effect read (an argument, or a property of a state proxy that
    the snapshot read) changed since the effect last ran, by the equality of that signal
    (sec-set: a new object is a change even when its content is equal), and the
    snapshot of the arguments at that flush. -/
structure DFlush (S : Type) where
  changed : Bool
  snap : S

/-- The logs of a debug tag (sec-renderdebugtag) over the flushes after the mount: the snapshot at
    the mount (debug.log), then the snapshot of each flush in which its render effect is dirty,
    that is, in which a value it read changed (debug.rerun). -/
def debugLogs {S : Type} (mount : S) (fs : List (DFlush S)) : List S :=
  mount :: (fs.filter (·.changed)).map (·.snap)

/-- debug.log: the first log is the snapshot at the mount. -/
theorem debug_first {S : Type} (s : S) (fs : List (DFlush S)) :
    (debugLogs s fs).head? = some s := rfl

/-- debug.rerun: a flush logs once when an argument changed in it, and nothing when only other
    state changed. -/
theorem debug_rerun {S : Type} (s : S) (fs : List (DFlush S)) (f : DFlush S) :
    debugLogs s (fs ++ [f]) = debugLogs s fs ++ (if f.changed then [f.snap] else []) := by
  cases h : f.changed <;> simp [debugLogs, List.filter_append, h]

/-- debug.rerun: the number of logs is one plus the number of flushes in which an argument
    changed. -/
theorem debug_count {S : Type} (s : S) (fs : List (DFlush S)) :
    (debugLogs s fs).length = 1 + fs.countP (·.changed) := by
  simp [debugLogs, List.countP_eq_length_filter, Nat.add_comm]

/-- Logs are not deduplicated by content: reassigning an argument a new object whose snapshot is
    equal to the previous one (`a = {x: 1}` after `{x: 1}`) is a change of the signal and logs
    the same snapshot again. -/
theorem debug_equal_relog {S : Type} (s : S) :
    debugLogs s [⟨true, s⟩] = [s, s] := rfl

/-! ## Declaration tags -/

/-- A declarator of a declaration tag that is not a rune call (sec-evaluatedeclarationtag): its
    name, the names its initializer reads, and the value of the initializer from their values. -/
structure Decl (V : Type) where
  name : String
  reads : List String
  init : (String → Option V) → V

/-- EvaluateDeclarationTag for the declaration tags of a fragment, in source order
    (decl.const-order), with the bindings `outer` of the enclosing scope: a read of a name declared
    by a later tag of the fragment throws a ReferenceError (decl.tdz); the result is the bindings of
    the fragment, each initializer evaluated once (decl.evaluate-once). -/
def evalDecls {V : Type} (outer : String → Option V) :
    List (String × V) → List (Decl V) → Except String (List (String × V))
  | env, [] => .ok env
  | env, d :: ds =>
    if d.reads.any (fun x => (env.lookup x).isNone && (d :: ds).any (·.name == x)) then
      .error "ReferenceError"
    else
      let look := fun x => match env.lookup x with
        | some v => some v
        | none => outer x
      evalDecls outer (env ++ [(d.name, d.init look)]) ds

/-- decl.tdz: an initializer that reads the name of a later declaration of the same fragment
    (and not of an earlier one) throws a ReferenceError, even when an outer binding of that name
    exists. -/
theorem decl_tdz {V : Type} (outer : String → Option V) (env : List (String × V)) (d : Decl V)
    (ds : List (Decl V)) (x : String) (hx : x ∈ d.reads) (hlater : x ∈ (d :: ds).map (·.name))
    (hnot : env.lookup x = none) : evalDecls outer env (d :: ds) = .error "ReferenceError" := by
  have : d.reads.any (fun x => (env.lookup x).isNone && (d :: ds).any (·.name == x)) = true := by
    rw [List.any_eq_true]
    refine ⟨x, hx, ?_⟩
    simp only [hnot, Option.isNone_none, Bool.true_and, List.any_eq_true, beq_iff_eq]
    simp only [List.mem_map] at hlater
    obtain ⟨d', hd', he⟩ := hlater
    exact ⟨d', hd', he⟩
  rw [evalDecls]; simp only [this, ↓reduceIte]

/-- decl.const-order, decl.before-use: the bindings of the fragment are those of its declarations
    in source order (all of them exist before the nodes of the fragment are instantiated). -/
theorem decl_order {V : Type} (outer : String → Option V) :
    ∀ (ds : List (Decl V)) (env res : List (String × V)), evalDecls outer env ds = .ok res →
      res.map Prod.fst = env.map Prod.fst ++ ds.map (·.name)
  | [], env, res, h => by simp [evalDecls] at h; subst h; simp
  | d :: ds, env, res, h => by
    simp only [evalDecls] at h
    split at h
    · cases h
    · have := decl_order outer ds _ res h
      rw [this]; simp

/-! ## Boundaries -/

/-- The outcome of calling `transformError` (sec-boundaryhandleerrornow step 3.b to 3.d): a value,
    an exception, or a thenable that is fulfilled or rejected. -/
inductive TF (V : Type) where
  | value (v : V)
  | throws (x : V)
  | fulfilled (v : V)
  | rejected (x : V)

/-- What `onerror` does when called (sec-boundaryfail step 4): there is none, it returns, it
    throws, or it calls the reset function it received synchronously. -/
inductive OnErr (V : Type) where
  | absent
  | returns
  | throws (x : V)
  | resetSync

/-- The observable steps of a boundary (sec-boundaryhandleerrornow, sec-boundaryfail, the reset
    function of sec-boundaryfail, sec-svelte-boundary-hydration). -/
inductive BEv (V : Type) where
  | contentDestroyed
  | onerror (v : V) (reset : Nat)
  | failed (v : V) (reset : Nat)
  | failedHydrated (v : V) (reset : Nat)
  | propagated (x : V)
  | contentCreated
  | warnNoop
deriving Repr

/-- The state of a boundary record that the reset functions observe (sec-boundaryfail,
    svelte-boundary.reset-noop, svelte-boundary.reset-destroyed): destroyed, the number of its next
    reset function, and the reset functions that have been called. -/
structure BRec where
  destroyed : Bool
  nextReset : Nat
  called : List Nat

section boundary
variable {V : Type} (resetError : V)

/-- BoundaryFail (sec-boundaryfail) with the value `v`, the `failed` property read when the
    boundary took the error, and the behavior of `onerror`. A reset function called synchronously
    by `onerror` throws `svelte_boundary_reset_onerror` (`resetError`), which propagates. -/
def bFail (b : BRec) (failed : Bool) (oe : OnErr V) (v : V) : BRec × List (BEv V) :=
  let n := b.nextReset
  let b1 : BRec := { b with nextReset := n + 1 }
  match oe with
  | .absent => (b1, if failed then [.failed v n] else [])
  | .returns => (b1, .onerror v n :: if failed then [.failed v n] else [])
  | .throws x => (b1, [.onerror v n, .propagated x])
  | .resetSync => ({ b1 with called := n :: b1.called }, [.onerror v n, .propagated resetError])

/-- BoundaryHandleError and the boundary task (sec-boundaryhandleerror, sec-boundaryhandleerrornow)
    for an error `e` that reaches a boundary that is `able` to handle errors or not: the content is
    destroyed, the `failed` property is read, then `transformError` and BoundaryFail. -/
def bHandle (b : BRec) (able failed : Bool) (tf : TF V) (oe : OnErr V) (e : V) :
    BRec × List (BEv V) :=
  if !able then (b, [.propagated e])
  else match tf with
    | .value v | .fulfilled v =>
      let r := bFail resetError b failed oe v
      (r.1, .contentDestroyed :: r.2)
    | .throws x | .rejected x => (b, [.contentDestroyed, .propagated x])

/-- A call of the reset function number `n` (the reset function of sec-boundaryfail), after the
    `onerror` call that received it has completed. -/
def bReset (b : BRec) (n : Nat) : BRec × List (BEv V) :=
  if b.destroyed then (b, [])
  else if n ∈ b.called then (b, [.warnNoop])
  else ({ b with called := n :: b.called }, [.contentCreated])

/-- svelte-boundary.remove-content, svelte-boundary.onerror, svelte-boundary.failed,
    svelte-boundary.transform-error: the content is destroyed, then `onerror` is called with the
    transformed value and a new reset function, then the `failed` snippet is rendered with the same
    two values. -/
theorem handle_order (b : BRec) (e v : V) :
    (bHandle resetError b true true (.value v) .returns e).2 =
      [.contentDestroyed, .onerror v b.nextReset, .failed v b.nextReset] := by
  simp [bHandle, bFail]

/-- svelte-boundary.no-handler, svelte-boundary.able: a boundary that is not able to handle
    errors leaves its content and the error propagates. -/
theorem handle_not_able (b : BRec) (failed : Bool) (tf : TF V) (oe : OnErr V) (e : V) :
    bHandle resetError b false failed tf oe e = (b, [.propagated e]) := by
  simp [bHandle]

/-- svelte-boundary.transform-error-throws, svelte-boundary.transform-error-rejects: when
    `transformError` throws or its thenable is rejected, the exception propagates and neither
    `onerror` nor the `failed` snippet is called. -/
theorem handle_transform_throws (b : BRec) (failed : Bool) (oe : OnErr V) (e x : V) :
    (bHandle resetError b true failed (.throws x) oe e).2 = [.contentDestroyed, .propagated x] ∧
      (bHandle resetError b true failed (.rejected x) oe e).2 = [.contentDestroyed, .propagated x] := by
  simp [bHandle]

/-- svelte-boundary.onerror-throws: when `onerror` throws, its exception propagates and the
    `failed` snippet is not rendered. -/
theorem handle_onerror_throws (b : BRec) (failed : Bool) (e v x : V) :
    (bHandle resetError b true failed (.value v) (.throws x) e).2 =
      [.contentDestroyed, .onerror v b.nextReset, .propagated x] := by
  simp [bHandle, bFail]

/-- svelte-boundary.failed-falsy, svelte-boundary.onerror-only: with a falsy `failed` property,
    nothing is rendered and `onerror` is still called. -/
theorem handle_failed_falsy (b : BRec) (e v : V) :
    (bHandle resetError b true false (.value v) .returns e).2 =
      [.contentDestroyed, .onerror v b.nextReset] := by
  simp [bHandle, bFail]

/-- svelte-boundary.reset-onerror: a reset function called synchronously by `onerror` throws
    `svelte_boundary_reset_onerror`, which propagates; the content is not created again and the
    `failed` snippet is not rendered; the reset function counts as called. -/
theorem handle_reset_sync (b : BRec) (failed : Bool) (e v : V) :
    (bHandle resetError b true failed (.value v) .resetSync e).2 =
      [.contentDestroyed, .onerror v b.nextReset, .propagated resetError] ∧
      b.nextReset ∈ (bHandle resetError b true failed (.value v) .resetSync e).1.called := by
  simp [bHandle, bFail]

/-- svelte-boundary.reset: a reset function creates the content again. -/
theorem reset_creates (b : BRec) (n : Nat) (hd : b.destroyed = false) (hn : n ∉ b.called) :
    (bReset (V := V) b n).2 = [.contentCreated] := by
  simp [bReset, hd, hn]

/-- svelte-boundary.reset-noop: a second call of the same reset function only warns
    `svelte_boundary_reset_noop`. -/
theorem reset_twice (b : BRec) (n : Nat) (hd : b.destroyed = false) :
    (bReset (V := V) (bReset (V := V) b n).1 n).2 = [.warnNoop] := by
  unfold bReset
  by_cases hn : n ∈ b.called <;> simp [hd, hn]

/-- svelte-boundary.reset-destroyed: a reset function of a destroyed boundary does nothing and
    does not warn. -/
theorem reset_destroyed (b : BRec) (n : Nat) (hd : b.destroyed = true) :
    (bReset (V := V) b n).2 = [] := by
  simp [bReset, hd]

/-- svelte-boundary.reset-after-onerror-throws: after an `onerror` call that threw, the reset
    function that it received creates the content again when called later (if the boundary was
    not destroyed). The reference implementation throws `svelte_boundary_reset_onerror` instead
    (Annex F). -/
theorem reset_after_onerror_throws (b : BRec) (failed : Bool) (e v x : V)
    (hd : b.destroyed = false) (hn : b.nextReset ∉ b.called) :
    (bReset (V := V) (bHandle resetError b true failed (.value v) (.throws x) e).1 b.nextReset).2 =
      [.contentCreated] := by
  simp [bHandle, bFail, bReset, hd, hn]

/-- Hydration of a boundary whose `failed` snippet the server rendered
    (svelte-boundary.hydrate.failed, svelte-boundary.hydrate.failed-onerror): the `failed` snippet
    is hydrated with the value and a reset function, the content is not evaluated, and then (in a
    microtask) `onerror` is called once with the same value and reset function. -/
def bHydrateFailed (b : BRec) (hasOnerror : Bool) (v : V) : BRec × List (BEv V) :=
  let n := b.nextReset
  ({ b with nextReset := n + 1 }, .failedHydrated v n :: if hasOnerror then [.onerror v n] else [])

theorem hydrate_failed (b : BRec) (v : V) :
    (bHydrateFailed b true v).2 = [.failedHydrated v b.nextReset, .onerror v b.nextReset] := rfl

end boundary

/-! ## Head content and the title -/

/-- An element of the content of `svelte:head` (sec-svelte-head-order, sec-instantiatehead): a
    title element with its title text (sec-svelte-head-title), or another element (identified by a
    label). -/
inductive HItem where
  | title (s : String)
  | other (s : String)
deriving DecidableEq, Repr

/-- A template as far as head content is concerned (sec-svelte-head-order): a component element
    (whose component has the template `body`, component.instance.in-place), a `svelte:head` element
    with its content, or another node with children. -/
inductive HNode where
  | comp (body : List HNode)
  | head (items : List HItem)
  | node (children : List HNode)
deriving Repr

/-- The content of the `svelte:head` elements at the top level of a template (the only place they
    may be, `svelte_meta_invalid_placement`), which are hoisted (sec-svelte-head-order). -/
def ownHeads : List HNode → List HItem
  | [] => []
  | .head is :: ns => is ++ ownHeads ns
  | _ :: ns => ownHeads ns

mutual
/-- The head content in the order of instantiation (sec-svelte-head-order): the `svelte:head` of a
    component is hoisted before the other nodes of its template (svelte-head.hoisted), wherever it
    is in the source. -/
def hoist : HNode → List HItem
  | .comp body => ownHeads body ++ rest body
  | .head _ => []
  | .node cs => rest cs

/-- The head content of the components of a fragment, in document order (sec-instantiatefragment,
    sec-svelte-head-order). -/
def rest : List HNode → List HItem
  | [] => []
  | n :: ns => hoist n ++ rest ns
end

/-- The title after a mount and its flush (svelte-head.title.client-several): that of the title
    element instantiated last. -/
def lastTitle : List HItem → Option String
  | [] => none
  | .title s :: is => match lastTitle is with
    | some t => some t
    | none => some s
  | .other _ :: is => lastTitle is

/-- svelte-head.hoisted, svelte-head.client.order: the head content of a component comes before
    the head content of every component of its template, even when its `svelte:head` follows them
    in the source. -/
theorem hoisted (body : List HNode) : ∃ l, hoist (.comp body) = ownHeads body ++ l ∧
    ∀ n ∈ body, ∀ i ∈ hoist n, i ∈ l := by
  refine ⟨rest body, by simp [hoist], ?_⟩
  intro n hn i hi
  induction body with
  | nil => cases hn
  | cons m ms ih =>
    simp only [rest, List.mem_append]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Or.inl hi
    · exact Or.inr (ih hn)

/-- The title after a mount is the last title text in the order of instantiation. -/
theorem lastTitle_append (xs ys : List HItem) :
    lastTitle (xs ++ ys) = match lastTitle ys with
      | some t => some t
      | none => lastTitle xs := by
  induction xs with
  | nil => simp only [List.nil_append]; cases lastTitle ys <;> rfl
  | cons x xs ih =>
    cases x with
    | title s => simp only [List.cons_append, lastTitle, ih]; cases lastTitle ys <;> rfl
    | other s => simp only [List.cons_append, lastTitle, ih]


/-- `rest` is the head content of the nodes of the fragment, each in document order. -/
theorem rest_eq : ∀ ns : List HNode, rest ns = (ns.map hoist).flatten
  | [] => rfl
  | n :: ns => by simp [rest, rest_eq ns]

/-- svelte-head.hoisted, svelte-head.client.order: the head content of a component is its own
    `svelte:head` content, then that of the nodes of its template in document order, wherever its
    `svelte:head` is in the source. -/
theorem hoist_comp (body : List HNode) :
    hoist (.comp body) = ownHeads body ++ (body.map hoist).flatten := by
  simp [hoist, rest_eq]

/-- The `svelte:head` elements of a template whose content is instantiated with it, one entry per
    element, in the order in which InstantiateHead runs for them (sec-instantiatehead,
    sec-svelte-head-order: those of a component before the other nodes of its template). -/
def ownHeadsL : List HNode → List (List HItem)
  | [] => []
  | .head is :: ns => is :: ownHeadsL ns
  | _ :: ns => ownHeadsL ns

mutual
/-- The InstantiateHead calls of the instantiation of a node (sec-instantiatehead,
    sec-instantiatecomponent step 4.b, sec-svelte-head-order): for a component, its hoisted
    `svelte:head` elements first, then the nodes of its template in document order. -/
def instHeads : HNode → List (List HItem)
  | .comp body => ownHeadsL body ++ instHeadsL body
  | .head _ => []
  | .node cs => instHeadsL cs

/-- `instHeads` of the nodes of a fragment, in document order (sec-instantiatefragment). -/
def instHeadsL : List HNode → List (List HItem)
  | [] => []
  | n :: ns => instHeads n ++ instHeadsL ns
end

/-- The content of `document.head` after a sequence of InstantiateHead calls (sec-instantiatehead
    step 2): the content of each is appended after every node already there, starting from the
    nodes `init` that it contained before (svelte-head.client.insert). -/
def headAfter (init : List HItem) (seq : List (List HItem)) : List HItem :=
  seq.foldl (· ++ ·) init

theorem headAfter_eq : ∀ (init : List HItem) (seq : List (List HItem)),
    headAfter init seq = init ++ seq.flatten
  | init, [] => by simp [headAfter]
  | init, x :: xs => by
    simp only [headAfter, List.foldl_cons] at *
    rw [show List.foldl (· ++ ·) (init ++ x) xs = headAfter (init ++ x) xs from rfl,
      headAfter_eq (init ++ x) xs]
    simp

theorem ownHeadsL_flatten : ∀ ns : List HNode, (ownHeadsL ns).flatten = ownHeads ns
  | [] => rfl
  | .head is :: ns => by simp [ownHeadsL, ownHeads, ownHeadsL_flatten ns]
  | .comp _ :: ns => by simp [ownHeadsL, ownHeads, ownHeadsL_flatten ns]
  | .node _ :: ns => by simp [ownHeadsL, ownHeads, ownHeadsL_flatten ns]

mutual
theorem instHeads_flatten : ∀ n : HNode, (instHeads n).flatten = hoist n
  | .comp body => by
    simp only [instHeads, hoist, List.flatten_append, ownHeadsL_flatten, instHeadsL_flatten body]
  | .head _ => rfl
  | .node cs => by simp only [instHeads, hoist, instHeadsL_flatten cs]

theorem instHeadsL_flatten : ∀ ns : List HNode, (instHeadsL ns).flatten = rest ns
  | [] => rfl
  | n :: ns => by
    simp only [instHeadsL, rest, List.flatten_append, instHeads_flatten n, instHeadsL_flatten ns]
end

/-- svelte-head.client.insert, svelte-head.client.order, svelte-head.hoisted: after the
    instantiation of a component, `document.head` holds the nodes it had, then the component's own
    `svelte:head` content, then the head content of the nodes of its template in document order,
    each after the content of the `svelte:head` elements instantiated before it. -/
theorem head_after_mount (init : List HItem) (body : List HNode) :
    headAfter init (instHeads (.comp body)) = init ++ ownHeads body ++ (body.map hoist).flatten := by
  rw [headAfter_eq, instHeads_flatten, hoist_comp, List.append_assoc]

end SvelteRender.Comp
