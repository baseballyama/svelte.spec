/-
  Annex D.6 (SvelteRender), render integration: the current component context outside the
  initialization, component wrappers, and dynamic component elements with their props,
  `bind:this` and the outros of destroyed branches.

  Part 1 (`CS`): CurrentComponentContext (sec-currentcomponentcontext) as agent state, set by
  `mount` (sec-mount step 2) and InstantiateComponent (sec-instantiatecomponent steps 1-3 and 6),
  and by UpdateReaction for the reactions of a component (sec-updatereaction), and null otherwise;
  GetContextMap (sec-getcontextmap) with its error `lifecycle_outside_component`. The script of the
  one instance can call `getContext`, `hasContext`, `getAllContexts` and `setContext` during the
  initialization, in a top-level `$effect`, and in an event handler; the component may be wrapped
  by a function that calls `setContext` and then the component (component.function.wrapper), and
  `mount` may have the `context` option. Not modelled: nested instances (the components tree of
  `SvelteRender/ComponentsTree.lean` has them, during the initialization only), async mode
  (`set_context_after_init`), deriveds, and calls made after an `await`.

  Part 2 (`DS`): UpdateBranchSlot (sec-updatebranchslot) for a dynamic component element
  (sec-instantiatecomponentelement), with the branches that are outroing (PauseEffect and
  ResumeEffect, sec-pauseeffect, sec-resumeeffect, and the removal when the outros have finished),
  the props object that every instance of the element receives, and BindThis (sec-bindthis) of
  `bind:this` on the element: its `user` effect, run in the flush, and its teardown, which assigns
  null when the bound value still refers to the destroyed instance.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
import SvelteRender.ComponentsMaps

namespace SvelteRender.Integ

open SvelteRender.Comp

/-! ## Part 1: the current component context -/

/-- A call of a context function (sec-context-functions): `getContext(k)` (sec-getcontext),
    `hasContext(k)` (sec-hascontext), `getAllContexts()` (sec-getallcontexts) and
    `setContext(k, v)` (sec-setcontext). -/
inductive CCall (K V : Type) where
  | get (k : K)
  | has (k : K)
  | all
  | set (k : K) (v : V)

/-- What a context function returns: the value under the key or undefined (`val`,
    sec-getcontext step 2), a Boolean (`bool`, sec-hascontext), the keys of the Map in order
    (`keys`, sec-getallcontexts, context.all), the second argument of `setContext` (`ret`,
    sec-setcontext step 4, context.set.returns). -/
inductive CRes (K V : Type) where
  | val (v : Option V)
  | bool (b : Bool)
  | keys (ks : List K)
  | ret (v : V)

/-- A statement of an instance script (sec-component-structure-runtime) as far as the current
    component context matters: a call of a context function whose result is logged
    * `now c`: during the initialization (sec-instantiatecomponent step 4.a);
    * `eff c`: in a top-level `$effect` (sec-createusereffect, context.in-reaction);
    * `handler c`: in an event handler, which runs when the test dispatches the event, after the
      mount (context.outside, lifecycle.outside). -/
inductive LStmt (K V : Type) where
  | now (c : CCall K V)
  | eff (c : CCall K V)
  | handler (c : CCall K V)

/-- The agent state (sec-reactivity-agent-state): the [[Contexts]] and [[Parent]] of each component
    context record, by number (sec-component-context-record), CurrentComponentContext (`cur`), the
    deferred user effects with the context that was current when they were created (`effs`), the
    registered event handlers (`handlers`) and the log: for each call of a context function, its
    result (`some r`) or `none` when it threw `lifecycle_outside_component`. -/
structure CS (K V : Type) where
  ctx : List (Option (CMap K V))
  parent : List (Option Nat)
  cur : Option Nat
  effs : List (Nat × CCall K V)
  handlers : List (CCall K V)
  log : List (Option (CRes K V))

variable {K V : Type} [DecidableEq K]

/-- A context function applied to the context map `m` of the current component context: its result
    and the new map (sec-getcontext step 2, sec-hascontext step 2, sec-getallcontexts step 2,
    sec-setcontext step 3). -/
def callOn (c : CCall K V) (m : CMap K V) : CRes K V × CMap K V :=
  match c with
  | .get k => (.val (cget k m), m)
  | .has k => (.bool (cget k m).isSome, m)
  | .all => (.keys (ckeys m), m)
  | .set k v => (.ret v, cset k v m)

/-- The map that step 3 of GetContextMap copies for context `c`: that of the nearest ancestor
    (from [[Parent]] of `c`) whose [[Contexts]] is set, or an empty map (sec-getcontextmap
    step 3.b). `fuel` bounds the walk. -/
def nearest (ctx : List (Option (CMap K V))) (parent : List (Option Nat)) :
    Nat → Option Nat → CMap K V
  | 0, _ => []
  | _, none => []
  | n + 1, some p => match ctx[p]?.join with
    | some m => m
    | none => nearest ctx parent n (parent[p]?.join)

/-- GetContextMap (sec-getcontextmap): `none` when CurrentComponentContext is null (step 2, the
    runtime error `lifecycle_outside_component`); otherwise the map of the current context, created
    from the nearest ancestor's on first use (step 3). -/
def getMap (s : CS K V) : Option (CMap K V × CS K V) :=
  match s.cur with
  | none => none
  | some c => match s.ctx[c]?.join with
    | some m => some (m, s)
    | none =>
      let m := nearest s.ctx s.parent s.ctx.length (s.parent[c]?.join)
      some (m, { s with ctx := s.ctx.set c (some m) })

/-- A logged call of a context function (sec-getcontext, sec-hascontext, sec-getallcontexts,
    sec-setcontext): GetContextMap, then `callOn` on the map of the current context; the error
    leaves every map unchanged. -/
def doCall (c : CCall K V) (s : CS K V) : CS K V :=
  match getMap s with
  | none => { s with log := s.log ++ [none] }
  | some (m, s') => match s'.cur with
    | some i => { s' with ctx := s'.ctx.set i (some (callOn c m).2), log := s'.log ++ [some (callOn c m).1] }
    | none => s'

/-- `setContext(k, v)` whose result is not logged, as a wrapper function calls it (sec-setcontext;
    an error leaves the state unchanged). -/
def doSet (k : K) (v : V) (s : CS K V) : CS K V :=
  match getMap s with
  | none => s
  | some (m, s') => match s'.cur with
    | some c => { s' with ctx := s'.ctx.set c (some (cset k v m)) }
    | none => s'

/-- One statement of the script of the instance whose context is current
    (sec-instantiatecomponent step 4.a, sec-createusereffect step 3). -/
def runL (s : CS K V) : LStmt K V → CS K V
  | .now c => doCall c s
  | .eff c => match s.cur with
    | some i => { s with effs := s.effs ++ [(i, c)] }
    | none => s
  | .handler c => { s with handlers := s.handlers ++ [c] }

/-- InstantiateComponent (sec-instantiatecomponent): a new context whose [[Parent]] is the current
    one (steps 1-2), current while the script runs (step 3, 4.a), then the previous one again
    (step 6). -/
def instantiate (s : CS K V) (script : List (LStmt K V)) : CS K V :=
  let c := s.ctx.length
  let s1 := { s with ctx := s.ctx ++ [none], parent := s.parent ++ [s.cur], cur := some c }
  let s2 := script.foldl runL s1
  { s2 with cur := s.cur }

/-- `mount` of a component (sec-mount step 2.b-2.e, sec-component-mount), called when the
    component context `s.cur` is current (null in an event handler or at the top level): a root
    context with the `context` option as its [[Contexts]] (`opt`) is current while the wrapper's
    `setContext` calls run (`wrap`, the code of a function that wraps the component,
    component.function.wrapper) and the component is instantiated; then the previous context is
    current again. -/
def mountW (s : CS K V) (opt : Option (CMap K V)) (wrap : List (K × V))
    (script : List (LStmt K V)) : CS K V :=
  let r := s.ctx.length
  let s1 := { s with ctx := s.ctx ++ [opt], parent := s.parent ++ [s.cur], cur := some r }
  let s2 := wrap.foldl (fun st (k, v) => doSet k v st) s1
  let s3 := instantiate s2 script
  { s3 with cur := s.cur }

/-- One deferred effect `(c, k)` runs (sec-updatereaction): the component context `c` of the
    effect is current while it calls `k`, then the previous one again. -/
def effStep (st : CS K V) (ic : Nat × CCall K V) : CS K V :=
  { doCall ic.2 { st with cur := some ic.1 } with cur := st.cur }

/-- The flush after the mount (sec-flush, sec-updatereaction): each deferred effect runs with the
    component context that was current when it was created, then the previous one again. -/
def flushEffs (s : CS K V) : CS K V :=
  { s.effs.foldl effStep s with effs := [] }

/-- The dispatch of the event of each registered handler, after `mount` has returned: the handler
    runs while the current component context is the one of the dispatch, null for a user event
    (sec-currentcomponentcontext). -/
def dispatchAll (s : CS K V) : CS K V := s.handlers.foldl (fun st c => doCall c st) s

/-- The state at the top level, or in an event handler: no component context. (sec-currentcomponentcontext) -/
def CS.empty : CS K V := ⟨[], [], none, [], [], []⟩

omit [DecidableEq K] in
theorem getMap_cur (s : CS K V) (m : CMap K V) (s' : CS K V) (h : getMap s = some (m, s')) :
    s'.cur = s.cur := by
  unfold getMap at h
  cases hc : s.cur with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hm : s.ctx[c]?.join with
    | some m' => simp only [hm, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact hc
    | none => simp only [hm, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl

/-- **`mount` leaves the previous component context current** (sec-currentcomponentcontext,
    sec-mount step 2.e). -/
theorem mountW_cur (s : CS K V) (opt : Option (CMap K V)) (wrap : List (K × V))
    (script : List (LStmt K V)) : (mountW s opt wrap script).cur = s.cur := rfl

/-- The calls of a script during its initialization, in order. (sec-instantiatecomponent) -/
def nows : List (LStmt K V) → List (CCall K V)
  | [] => []
  | .now c :: ss => c :: nows ss
  | _ :: ss => nows ss

/-- The calls of the top-level `$effect`s of a script, in order. (sec-createusereffect) -/
def leffs : List (LStmt K V) → List (CCall K V)
  | [] => []
  | .eff c :: ss => c :: leffs ss
  | _ :: ss => leffs ss

/-- The calls of the event handlers of a script, in order. (sec-component-structure-runtime) -/
def lhandlers : List (LStmt K V) → List (CCall K V)
  | [] => []
  | .handler c :: ss => c :: lhandlers ss
  | _ :: ss => lhandlers ss

/-- Context functions called one after the other on the map of one component context: their
    results and the final map (sec-context-functions). -/
def runCalls : List (CCall K V) → CMap K V → List (CRes K V) × CMap K V
  | [], m => ([], m)
  | c :: cs, m =>
    let r := runCalls cs (callOn c m).2
    ((callOn c m).1 :: r.1, r.2)

/-- The wrapper's `setContext` calls on the root context (sec-setcontext). -/
theorem wrap_phase (wrap : List (K × V)) : ∀ (x : Option (CMap K V)) (s : CS K V),
    s.ctx = [x] → s.parent = [none] → s.cur = some 0 →
    ∃ x', (wrap.foldl (fun st (kv : K × V) => doSet kv.1 kv.2 st) s) =
      { s with ctx := [x'] } ∧ x'.getD [] = applySets wrap (x.getD []) := by
  induction wrap with
  | nil => intro x s hc _ _; exact ⟨x, by cases s; simp_all, rfl⟩
  | cons kv kvs ih =>
    intro x s hc hp hcur
    obtain ⟨k, v⟩ := kv
    have hstep : doSet k v s = { s with ctx := [some (cset k v (x.getD []))] } := by
      cases x with
      | some m => simp [doSet, getMap, hc, hcur]
      | none => simp [doSet, getMap, hc, hcur, hp, nearest]
    simp only [List.foldl_cons, hstep]
    obtain ⟨x', h1, h2⟩ := ih (some (cset k v (x.getD []))) { s with ctx := [some (cset k v (x.getD []))] }
      rfl hp hcur
    refine ⟨x', ?_, ?_⟩
    · rw [h1]
    · rw [h2]; rfl

/-- The map that GetContextMap gives for the instance context 1 below the root context 0. (sec-getcontextmap) -/
def instMap (y z : Option (CMap K V)) : CMap K V := z.getD (y.getD [])

/-- A call in the instance context 1, whose parent is the root context 0 (sec-getcontextmap step 3:
    the instance's map is created from the root's on first use). -/
theorem doCall_inst (c : CCall K V) (y z : Option (CMap K V)) (s : CS K V) (hc : s.ctx = [y, z])
    (hp : s.parent = [none, some 0]) (hcur : s.cur = some 1) :
    doCall c s = { s with ctx := [y, some (callOn c (instMap y z)).2],
                          log := s.log ++ [some (callOn c (instMap y z)).1] } := by
  cases s with
  | mk ctx par cur effs hs log =>
    simp only at hc hp hcur
    subst hc hp hcur
    cases z with
    | some m => simp [doCall, getMap, instMap]
    | none =>
      cases y with
      | some m => simp [doCall, getMap, nearest, instMap]
      | none => simp [doCall, getMap, nearest, instMap]

/-- The initialization of the instance (context 1, whose parent is the root context 0). -/
theorem script_phase (script : List (LStmt K V)) :
    ∀ (y z : Option (CMap K V)) (s : CS K V), s.ctx = [y, z] → s.parent = [none, some 0] →
    s.cur = some 1 →
    ∃ z', script.foldl runL s = ⟨[y, z'], s.parent, s.cur,
        s.effs ++ (leffs script).map (fun c => (1, c)), s.handlers ++ lhandlers script,
        s.log ++ (runCalls (nows script) (instMap y z)).1.map some⟩ ∧
      instMap y z' = (runCalls (nows script) (instMap y z)).2 := by
  induction script with
  | nil =>
    intro y z s hc _ _
    refine ⟨z, ?_, rfl⟩
    cases s
    simp_all [leffs, lhandlers, nows, runCalls]
  | cons st sts ih =>
    intro y z s hc hp hcur
    cases st with
    | now c =>
      simp only [List.foldl_cons, runL, doCall_inst c y z s hc hp hcur]
      obtain ⟨z', h1, h2⟩ := ih y (some (callOn c (instMap y z)).2)
        { s with ctx := [y, some (callOn c (instMap y z)).2],
                 log := s.log ++ [some (callOn c (instMap y z)).1] } rfl hp hcur
      refine ⟨z', ?_, ?_⟩
      · rw [h1]; simp [leffs, lhandlers, nows, runCalls, instMap]
      · rw [h2]; simp [nows, runCalls, instMap]
    | eff c =>
      have hstep : runL s (.eff c) = { s with effs := s.effs ++ [(1, c)] } := by
        simp [runL, hcur]
      simp only [List.foldl_cons, hstep]
      obtain ⟨z', h1, h2⟩ := ih y z { s with effs := s.effs ++ [(1, c)] } hc hp hcur
      refine ⟨z', ?_, ?_⟩
      · rw [h1]; simp [leffs, lhandlers, nows]
      · rw [h2]; rfl
    | handler c =>
      have hstep : runL s (.handler c) = { s with handlers := s.handlers ++ [c] } := rfl
      simp only [List.foldl_cons, hstep]
      obtain ⟨z', h1, h2⟩ := ih y z { s with handlers := s.handlers ++ [c] } hc hp hcur
      refine ⟨z', ?_, ?_⟩
      · rw [h1]; simp [leffs, lhandlers, nows]
      · rw [h2]; rfl

/-- The effects of the flush, each run in context 1 (sec-updatereaction). -/
theorem flush_phase (cs : List (CCall K V)) : ∀ (y z : Option (CMap K V)) (s : CS K V),
    s.ctx = [y, z] → s.parent = [none, some 0] →
      ((cs.map (fun c => (1, c))).foldl effStep s).log =
        s.log ++ (runCalls cs (instMap y z)).1.map some := by
  induction cs with
  | nil => intro y z s _ _; simp [runCalls]
  | cons c cs ih =>
    intro y z s hc hp
    have h1 : effStep s (1, c) =
        { s with ctx := [y, some (callOn c (instMap y z)).2], log := s.log ++ [some (callOn c (instMap y z)).1] } := by
      simp only [effStep]
      rw [doCall_inst c y z { s with cur := some 1 } hc hp rfl]
    rw [List.map_cons, List.foldl_cons, h1, ih y (some (callOn c (instMap y z)).2)
      { s with ctx := [y, some (callOn c (instMap y z)).2], log := s.log ++ [some (callOn c (instMap y z)).1] }
      rfl hp]
    simp [runCalls, instMap]

/-- The state after `mount` called while no component context is current: the root context 0 with
    the `context` option and the wrapper's entries, the instance context 1, the deferred effects and
    handlers of the script, and the results of its calls during the initialization. -/
theorem mountW_shape (opt : Option (CMap K V)) (wrap : List (K × V)) (script : List (LStmt K V)) :
    ∃ x' z', mountW (CS.empty : CS K V) opt wrap script =
      ⟨[x', z'], [none, some 0], none, (leffs script).map (fun c => (1, c)), lhandlers script,
        (runCalls (nows script) (applySets wrap (opt.getD []))).1.map some⟩ ∧
      instMap x' z' = (runCalls (nows script) (applySets wrap (opt.getD []))).2 := by
  let s1 : CS K V := ⟨[opt], [none], some 0, [], [], []⟩
  obtain ⟨x', hw, hx'⟩ := wrap_phase wrap opt s1 rfl rfl rfl
  let s2 : CS K V := ⟨[x', none], [none, some 0], some 1, [], [], []⟩
  obtain ⟨z', hs, hz'⟩ := script_phase script x' none s2 rfl rfl rfl
  have hi : instMap x' none = applySets wrap (opt.getD []) := by simp [instMap, hx']
  refine ⟨x', z', ?_, by rw [hz', hi]⟩
  simp only [mountW, CS.empty, List.nil_append, List.length_nil, instantiate]
  simp only [s1] at hw
  rw [hw]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append]
  simp only [s2] at hs
  rw [hs, hi]
  simp

/-- **Context functions during the initialization and in effects, with a wrapper and the `context`
    option** (context.get, context.get.missing, context.set.own-component, context.has,
    context.all, context.set.returns, context.in-reaction, context.mount-option,
    component.function.wrapper): for `mount`, called while no component context is current, of a
    component wrapped by a function that calls `setContext` for the entries `wrap` and then the
    component, with the `context` option `opt` (or none), the results of the context functions
    that the instance script calls during its initialization, then of those that its top-level
    `$effect`s call in the flush after the mount, are those of the calls applied in that order to
    one map: the entries of the option with the wrapper's entries set on them. So a call sees the
    `setContext` calls of the instance made before it, also those of the initialization from an
    effect, and the entries of the option and the wrapper; no call throws. -/
theorem mount_flush_log (opt : Option (CMap K V)) (wrap : List (K × V))
    (script : List (LStmt K V)) :
    (flushEffs (mountW (CS.empty : CS K V) opt wrap script)).log =
      ((runCalls (nows script) (applySets wrap (opt.getD []))).1 ++
        (runCalls (leffs script) (runCalls (nows script) (applySets wrap (opt.getD []))).2).1).map
        some := by
  obtain ⟨x', z', hm, hz⟩ := mountW_shape opt wrap script
  rw [hm]
  simp only [flushEffs]
  rw [flush_phase (leffs script) x' z' _ rfl rfl, hz]
  simp

theorem runCalls_append (A B : List (CCall K V)) : ∀ m : CMap K V,
    runCalls (A ++ B) m = ((runCalls A m).1 ++ (runCalls B (runCalls A m).2).1,
      (runCalls B (runCalls A m).2).2) := by
  induction A with
  | nil => intro m; rfl
  | cons c A ih => intro m; simp [runCalls, ih]

theorem runCalls_keep (k : K) : ∀ (B : List (CCall K V)) (m : CMap K V),
    (∀ v', CCall.set k v' ∉ B) → cget k (runCalls B m).2 = cget k m
  | [], _, _ => rfl
  | c :: B, m, h => by
    have h' : ∀ v', CCall.set k v' ∉ B := fun v' hv => h v' (List.mem_cons_of_mem _ hv)
    simp only [runCalls]
    rw [runCalls_keep k B _ h']
    cases c with
    | set k2 v2 =>
      have hk : k2 ≠ k := by rintro rfl; exact h v2 List.mem_cons_self
      simp [callOn, cget_cset, hk]
    | _ => rfl

/-- **A `setContext` call is visible to the later calls of the same instance**
    (context.set.own-component, context.in-reaction): among the context functions that an
    instance calls one after the other, during its initialization and then in its effects
    (`mount_flush_log`), a `getContext(k)` call returns the value of the last `setContext(k, v)` call
    before it. -/
theorem get_after_set (A B : List (CCall K V)) (k : K) (v : V) (m : CMap K V)
    (hB : ∀ v', CCall.set k v' ∉ B) :
    (runCalls (A ++ CCall.set k v :: B ++ [CCall.get k]) m).1.getLast? = some (.val (some v)) := by
  rw [List.append_assoc, runCalls_append]
  simp only [List.cons_append, runCalls]
  rw [runCalls_append]
  simp only [runCalls, callOn, List.getLast?_append, List.getLast?_cons, List.getLast?_nil]
  rw [runCalls_keep k B _ hB]
  simp [cget_cset]

theorem dispatch_null (hs : List (CCall K V)) : ∀ (s : CS K V), s.cur = none →
    (hs.foldl (fun st c => doCall c st) s).log = s.log ++ hs.map (fun _ => none) ∧
    (hs.foldl (fun st c => doCall c st) s).ctx = s.ctx := by
  induction hs with
  | nil => intro s _; simp
  | cons c cs ih =>
    intro s hc
    have h1 : doCall c s = { s with log := s.log ++ [none] } := by simp [doCall, getMap, hc]
    simp only [List.foldl_cons, h1]
    obtain ⟨h2, h3⟩ := ih { s with log := s.log ++ [none] } hc
    exact ⟨by rw [h2]; simp, h3⟩

/-- **Context functions outside a component throw** (context.outside, lifecycle.outside): after a
    `mount` made while no component context is current, and its flush, every call of
    `getContext`, `hasContext`, `getAllContexts` or `setContext` made by an event handler of the
    instance throws `lifecycle_outside_component`, in the order of the handlers, and no context map
    changes (`setContext` sets nothing). Derived from step 2.e of `mount` and step 6 of
    InstantiateComponent (the previous, null, context is current again after the instantiation and
    after each effect) and step 2 of GetContextMap. -/
theorem handlers_throw (opt : Option (CMap K V)) (wrap : List (K × V)) (script : List (LStmt K V)) :
    let s := flushEffs (mountW (CS.empty : CS K V) opt wrap script)
    (dispatchAll s).log = s.log ++ (lhandlers script).map (fun _ => none) ∧ (dispatchAll s).ctx = s.ctx := by
  intro s
  obtain ⟨x', z', hm, _⟩ := mountW_shape opt wrap script
  have hcur : s.cur = none ∧ s.handlers = lhandlers script := by
    have hstep : ∀ (st : CS K V) (e : Nat × CCall K V),
        (effStep st e).cur = st.cur ∧ (effStep st e).handlers = st.handlers := by
      intro st e
      refine ⟨rfl, ?_⟩
      simp only [effStep, doCall]
      split
      · rfl
      · rename_i m s' hg
        unfold getMap at hg
        split at hg
        · simp at hg
        · split at hg
          · simp only [Option.some.injEq, Prod.mk.injEq] at hg
            rw [← hg.2]
          · simp only [Option.some.injEq, Prod.mk.injEq] at hg
            rw [← hg.2]
    have : ∀ (es : List (Nat × CCall K V)) (st : CS K V),
        (es.foldl effStep st).cur = st.cur ∧ (es.foldl effStep st).handlers = st.handlers := by
      intro es
      induction es with
      | nil => intro st; exact ⟨rfl, rfl⟩
      | cons e es ih =>
        intro st
        simp only [List.foldl_cons]
        exact ⟨by rw [(ih _).1, (hstep st e).1], by rw [(ih _).2, (hstep st e).2]⟩
    simp only [s, flushEffs, hm]
    exact ⟨(this _ _).1, (this _ _).2⟩
  simp only [dispatchAll, hcur.2]
  exact dispatch_null _ s hcur.1

/-! ## Part 2: dynamic component elements -/

/-- A branch of the slot of a dynamic component element (sec-updatebranchslot): its key (the
    component), the instance it holds (its number, which identifies its instance exports object,
    sec-component-instance-exports) and whether it is outroing. -/
structure Br where
  key : Nat
  id : Nat
  outroing : Bool
deriving DecidableEq, Repr

/-- What is observable: an instance is created and its script reads the props (`create id key
    v`: the value of the prop `v` that the parent passes); a branch is paused (its outros start) or
    resumed; its DOM is removed; its `onDestroy` callback runs; `bind:this` assigns an instance or
    null (sec-bindthis). -/
inductive DEv where
  | create (id key : Nat) (v : Int)
  | pause (id : Nat)
  | resume (id : Nat)
  | removed (id : Nat)
  | teardown (id : Nat)
  | assign (v : Option Nat)
deriving DecidableEq, Repr

/-- The state of a dynamic component element with `bind:this`: the branches of its slot, the bound
    value (`none` is null or undefined), the next instance number, the value of the prop that the
    parent passes (the same props object for every instance, component.dynamic.switch), the BindThis
    effects created and not run yet, and the log. (sec-updatebranchslot, sec-bindthis) -/
structure DS where
  brs : List Br
  bound : Option Nat
  next : Nat
  props : Int
  pend : List Nat
  log : List DEv
deriving Repr

/-- The state before the mount. (sec-instantiatecomponentelement) -/
def DS.init (v : Int) : DS := ⟨[], none, 0, v, [], []⟩

/-- DestroyEffect of the branch of instance `id` (sec-destroyeffect): its DOM is removed (step 1),
    then the teardowns of its descendants run (the instance's `onDestroy`), then the teardown of the
    BindThis effect (sec-bindthis step 2.b, bind.this.destroy-timing), which assigns null when the
    bound value is still that instance; its pending BindThis effect never runs. The teardown reads the
    current bound value, also after outros (bind.this.destroy, component.bind.this.dynamic): the
    value that an effect wrote since the outros started is not overwritten. Svelte 5.59.2 reads it
    through the teardown view of transition.outro.teardown-view (sec-annex-f-bind-this-outro). -/
def destroyBr (s : DS) (id : Nat) : DS :=
  { s with brs := s.brs.filter (fun b => b.id != id), pend := s.pend.filter (· != id),
           log := s.log ++ [.removed id, .teardown id] ++ (if s.bound = some id then [.assign none] else []),
           bound := if s.bound = some id then none else s.bound }

/-- Mark the branch of instance `id` as outroing or not. (sec-updatebranchslot) -/
def setOut (id : Nat) (o : Bool) (brs : List Br) : List Br :=
  brs.map (fun b => if b.id = id then { b with outroing := o } else b)

/-- Step 4 of UpdateBranchSlot for one branch: PauseEffect; without outros (`outro` false) the
    branch is destroyed at once. (sec-updatebranchslot) -/
def pauseBr (outro : Bool) (s : DS) (b : Br) : DS :=
  if outro then { s with brs := setOut b.id true s.brs, log := s.log ++ [.pause b.id] }
  else destroyBr s b.id

/-- UpdateBranchSlot (sec-updatebranchslot) with the key `key` (`none` for undefined or null,
    component.dynamic.nullish): step 1 selects the branch of the key; step 2 resumes it if it is
    outroing; step 3 creates a branch with a new instance (InstantiateComponent with the same props,
    and the BindThis effect of `bind:this`, sec-instantiatecomponentelement step 4.c); step 4 pauses
    the other branches that are not outroing. `outro`: whether the content of a branch has outros. -/
def update (outro : Bool) (key : Option Nat) (s : DS) : DS :=
  let sel : Option Br := match key with
    | some k => s.brs.find? (fun (b : Br) => b.key == k)
    | none => none
  let r : DS × Option Nat := match sel, key with
    | some b, _ =>
      if b.outroing then
        ({ s with brs := setOut b.id false s.brs, log := s.log ++ [DEv.resume b.id] }, some b.id)
      else (s, some b.id)
    | none, some k =>
      ({ s with brs := s.brs ++ [Br.mk k s.next false], next := s.next + 1, pend := s.pend ++ [s.next],
                log := s.log ++ [DEv.create s.next k s.props] }, some s.next)
    | none, none => (s, none)
  (r.1.brs.filter (fun (b : Br) => some b.id != r.2 && !b.outroing)).foldl (pauseBr outro) r.1

/-- The flush (sec-runusereffects): the BindThis effects that the update created run in order;
    step 2.a.iii assigns the instance unless the bound value is already that instance. -/
def flushD (s : DS) : DS :=
  s.pend.foldl (fun st id => if st.bound = some id then st else
    { st with bound := some id, log := st.log ++ [.assign (some id)] }) { s with pend := [] }

/-- A step of a test (sec-flush): a new key for the element followed by `flushSync()`, a new value of
    the prop, or the end of the outros of the branch of instance `id` (the closure of step 4 of
    UpdateBranchSlot: the branch is removed and destroyed). -/
inductive DStep where
  | key (k : Option Nat)
  | props (v : Int)
  | finish (id : Nat)
deriving Repr

/-- One step of a test (sec-updatebranchslot for a new key followed by the flush, sec-flush; a new
    value of the props, component.dynamic.same; the end of an outro, sec-updatebranchslot step 4). -/
def dstep (outro : Bool) (s : DS) : DStep → DS
  | .key k => flushD (update outro k s)
  | .props v => { s with props := v }
  | .finish id => if s.brs.any (fun b => b.id = id && b.outroing) then destroyBr s id else s

/-- A run: the mount with the key `k0` and its flush, then the steps. (sec-updatebranchslot, sec-flush) -/
def drun (outro : Bool) (v : Int) (k0 : Option Nat) (steps : List DStep) : DS :=
  steps.foldl (dstep outro) (dstep outro (DS.init v) (.key k0))

/-- The invariant without outros: at most one branch, not outroing, and `bind:this` holds its
    instance, or null when there is none; nothing is pending after a flush; instance numbers are
    fresh. (sec-updatebranchslot, sec-bindthis) -/
def NoOutroInv (s : DS) : Prop :=
  s.pend = [] ∧ ((s.brs = [] ∧ s.bound = none) ∨
    ∃ b, s.brs = [b] ∧ b.outroing = false ∧ s.bound = some b.id ∧ b.id < s.next)

theorem flushD_nil (s : DS) (h : s.pend = []) : flushD s = s := by
  cases s; simp_all [flushD]

theorem noOutro_key (k : Option Nat) (s : DS) (h : NoOutroInv s) : NoOutroInv (dstep false s (.key k)) := by
  obtain ⟨hp, h | ⟨b, hb, ho, hbd, hlt⟩⟩ := h
  · obtain ⟨hb, hbd⟩ := h
    cases k with
    | none =>
      have hu : update false none s = s := by simp [update, hb]
      simp only [dstep, hu, flushD_nil s hp]
      exact ⟨hp, .inl ⟨hb, hbd⟩⟩
    | some k =>
      refine ⟨?_, .inr ⟨⟨k, s.next, false⟩, ?_⟩⟩
      · simp [dstep, update, hb, flushD, hp, hbd]
      · simp [dstep, update, hb, flushD, hp, hbd]
  · cases k with
    | none =>
      refine ⟨?_, .inl ⟨?_, ?_⟩⟩ <;>
        simp [dstep, update, hb, pauseBr, destroyBr, ho, hbd, flushD, hp]
    | some k =>
      by_cases hk : b.key = k
      · have hu : update false (some k) s = s := by simp [update, hb, hk, ho]
        simp only [dstep, hu, flushD_nil s hp]
        exact ⟨hp, .inr ⟨b, hb, ho, hbd, hlt⟩⟩
      · have hne : b.id ≠ s.next := Nat.ne_of_lt hlt
        have hne' : s.next ≠ b.id := fun h => hne h.symm
        have hu : update false (some k) s =
            { s with brs := [⟨k, s.next, false⟩], next := s.next + 1, pend := [s.next], bound := none,
                     log := s.log ++ [DEv.create s.next k s.props, DEv.removed b.id, DEv.teardown b.id,
                       DEv.assign none] } := by
          simp [update, hb, hk, ho, pauseBr, destroyBr, hp, hbd, hne, hne']
        refine ⟨?_, .inr ⟨⟨k, s.next, false⟩, ?_⟩⟩
        · simp [dstep, hu, flushD]
        · simp [dstep, hu, flushD]

theorem noOutro_step (s : DS) (h : NoOutroInv s) : ∀ st : DStep, NoOutroInv (dstep false s st)
  | .key k => noOutro_key k s h
  | .props v => by
    obtain ⟨hp, h⟩ := h
    exact ⟨hp, h⟩
  | .finish id => by
    obtain ⟨hp, h | ⟨b, hb, ho, hbd, hlt⟩⟩ := h
    · obtain ⟨hb, hbd⟩ := h
      simp only [dstep, hb]
      exact ⟨hp, .inl ⟨hb, hbd⟩⟩
    · simp only [dstep, hb, List.any_cons, List.any_nil, ho, Bool.and_false, Bool.false_or,
        Bool.false_eq_true, ite_false]
      exact ⟨hp, .inr ⟨b, hb, ho, hbd, hlt⟩⟩

/-- **`bind:this` of a dynamic component without outros** (component.bind.this.dynamic,
    bind.this.component, component.dynamic.switch, component.dynamic.nullish): after the mount and
    after every later step of a run in which no branch has outros, the element has at most one
    branch, and `bind:this` holds the instance exports object of its instance, or null when the key
    selects no component. Derived from UpdateBranchSlot (the new branch is created before the old
    one is destroyed), the teardown of BindThis (which assigns null while the bound value is still
    the old instance) and its effect (which assigns the new instance in the flush). -/
theorem bind_this_no_outro (v : Int) (k0 : Option Nat) (steps : List DStep) :
    NoOutroInv (drun false v k0 steps) := by
  have h0 : NoOutroInv (DS.init v) := ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have h1 := noOutro_key k0 _ h0
  unfold drun
  generalize dstep false (DS.init v) (.key k0) = s at h1
  induction steps generalizing s with
  | nil => exact h1
  | cons st sts ih => exact ih _ (noOutro_step s h1 st)

/-- **The old branch stays while its outros run** (component.dynamic.switch,
    lifecycle.ondestroy.after-removal): when the key of a dynamic component element whose branch
    has outros changes to another component, the new instance is created with the current value of
    the props and the old branch is paused: it stays among the branches (its DOM stays in the
    document), and neither its removal nor its `onDestroy` callback happens in that step. -/
theorem outro_keeps (s : DS) (b : Br) (hb : s.brs = [b]) (ho : b.outroing = false) (hp : s.pend = [])
    (hlt : b.id < s.next) (k : Nat) (hk : b.key ≠ k) :
    let s' := dstep true s (.key (some k))
    { b with outroing := true } ∈ s'.brs ∧ Br.mk k s.next false ∈ s'.brs ∧
      s'.log = s.log ++ [DEv.create s.next k s.props, DEv.pause b.id] ++
        (if s.bound = some s.next then [] else [DEv.assign (some s.next)]) := by
  have hne : b.id ≠ s.next := Nat.ne_of_lt hlt
  have hne' : s.next ≠ b.id := fun h => hne h.symm
  simp only [dstep]
  have hu : update true (some k) s =
      { s with brs := [{ b with outroing := true }, ⟨k, s.next, false⟩], next := s.next + 1,
               pend := [s.next], log := s.log ++ [DEv.create s.next k s.props, DEv.pause b.id] } := by
    simp [update, hb, hk, ho, pauseBr, setOut, hp, hne, hne']
  rw [hu]
  by_cases hbd : s.bound = some s.next <;> simp [flushD, hbd]

/-- **Removal before the teardowns** (lifecycle.ondestroy.after-removal, sec-destroyeffect): when
    the outros of a paused branch finish, its DOM is removed, then its `onDestroy` callback runs,
    then `bind:this` assigns null if it still holds that instance. -/
theorem finish_order (s : DS) (b : Br) (hb : b ∈ s.brs) (ho : b.outroing = true) :
    (dstep true s (.finish b.id)).log =
      s.log ++ [DEv.removed b.id, DEv.teardown b.id] ++
        (if s.bound = some b.id then [DEv.assign none] else []) := by
  have : s.brs.any (fun x => x.id = b.id && x.outroing) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [ho]⟩
  simp [dstep, this, destroyBr]

/-- The branches of a dynamic component element that are not outroing. (sec-updatebranchslot) -/
def cur (s : DS) : List Br := s.brs.filter (fun b => !b.outroing)

/-- The invariant with outros: the instance numbers are fresh and distinct; either one branch is not
    outroing and `bind:this` holds its instance, or every branch is outroing and `bind:this` holds
    null or the instance of one of them. (sec-updatebranchslot, sec-bindthis) -/
def OutroInv (s : DS) : Prop :=
  s.pend = [] ∧ (∀ b ∈ s.brs, b.id < s.next) ∧ (s.brs.map Br.id).Nodup ∧
    ((∃ b, cur s = [b] ∧ s.bound = some b.id) ∨
      (cur s = [] ∧ ∀ i, s.bound = some i → ∃ b ∈ s.brs, b.id = i))

/-- A step does not resume a branch: a new key does not select a branch that is outroing.
    (sec-updatebranchslot step 2; component.bind.this.dynamic-resume is about the other steps) -/
def NoResume (s : DS) : DStep → Prop
  | .key (some k) => ∀ b ∈ s.brs, b.key = k → b.outroing = false
  | _ => True

/-- No step of a run resumes a branch. (sec-updatebranchslot) -/
def NoResumes (outro : Bool) : DS → List DStep → Prop
  | _, [] => True
  | s, st :: sts => NoResume s st ∧ NoResumes outro (dstep outro s st) sts

theorem setOut_ids (id : Nat) (o : Bool) (l : List Br) : (setOut id o l).map Br.id = l.map Br.id := by
  unfold setOut
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp]
  split <;> rfl

theorem setOut_filter (b : Br) (l : List Br)
    (h : l.filter (fun b => !b.outroing) = [b]) :
    (setOut b.id true l).filter (fun b => !b.outroing) = [] := by
  rw [List.filter_eq_nil_iff]
  intro c hc
  unfold setOut at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  by_cases hid : d.id = b.id
  · simp [hid]
  · simp only [hid, ite_false]
    intro ho
    have : d ∈ l.filter (fun b => !b.outroing) := List.mem_filter.2 ⟨hd, ho⟩
    rw [h, List.mem_singleton] at this
    exact hid (by rw [this])

theorem mem_setOut (b : Br) (l : List Br) (h : b ∈ l) : ∃ c ∈ setOut b.id true l, c.id = b.id :=
  ⟨{ b with outroing := true }, List.mem_map.2 ⟨b, h, by simp⟩, rfl⟩

theorem setOut_lt (id n : Nat) (l : List Br) (h : ∀ b ∈ l, b.id < n) : ∀ b ∈ setOut id true l, b.id < n := by
  intro c hc
  unfold setOut at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have := h d hd
  split <;> exact this

theorem outro_key (k : Option Nat) (s : DS) (h : OutroInv s) (hr : NoResume s (.key k)) :
    OutroInv (dstep true s (.key k)) := by
  obtain ⟨hp, hlt, hnd, hc⟩ := h
  cases hsel : (match k with
    | some k => s.brs.find? (fun (b : Br) => b.key == k)
    | none => none : Option Br) with
  | some b =>
    cases k with
    | none => simp at hsel
    | some k =>
      simp only at hsel
      have hbm := List.mem_of_find?_eq_some hsel
      have hbk : b.key = k := by simpa using List.find?_some hsel
      have ho := hr b hbm hbk
      have hbc : b ∈ cur s := List.mem_filter.2 ⟨hbm, by simp [ho]⟩
      have hu : update true (some k) s = s := by
        simp only [update, hsel, ho]
        have : s.brs.filter (fun (c : Br) => some c.id != some b.id && !c.outroing) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hcm hcc
          simp only [Bool.and_eq_true] at hcc
          have hc' : c ∈ cur s := List.mem_filter.2 ⟨hcm, hcc.2⟩
          rcases hc with ⟨b', hb', _⟩ | ⟨hnil, _⟩
          · rw [hb', List.mem_singleton] at hbc hc'
            rw [hbc, hc'] at hcc
            simp at hcc
          · rw [hnil] at hc'; cases hc'
        simp [this]
      simp only [dstep, hu, flushD_nil s hp]
      exact ⟨hp, hlt, hnd, hc⟩
  | none =>
    cases k with
    | none =>
      have hf : s.brs.filter (fun (c : Br) => some c.id != none && !c.outroing) = cur s := by
        unfold cur
        apply List.filter_congr
        intro c _
        simp
      have hu : update true none s = (cur s).foldl (pauseBr true) s := by simp [update, hf]
      simp only [dstep, hu]
      rcases hc with ⟨b, hb, hbd⟩ | ⟨hnil, hbd⟩
      · have hbm : b ∈ s.brs := (List.mem_filter.1 (show b ∈ cur s by rw [hb]; simp)).1
        simp only [hb, List.foldl_cons, List.foldl_nil, pauseBr, ite_true]
        have hfl : ∀ t : DS, t.pend = [] → OutroInv t → OutroInv (flushD t) :=
          fun t h i => by rw [flushD_nil t h]; exact i
        refine hfl _ hp ⟨hp, setOut_lt _ _ _ hlt, by rw [setOut_ids]; exact hnd, .inr ⟨?_, ?_⟩⟩
        · exact setOut_filter b s.brs hb
        · intro i hi
          have : b.id = i := by simpa [hbd] using hi
          subst this
          exact mem_setOut b s.brs hbm
      · simp only [hnil, List.foldl_nil]
        rw [flushD_nil s hp]
        exact ⟨hp, hlt, hnd, .inr ⟨hnil, hbd⟩⟩
    | some k =>
      simp only at hsel
      have hf : (s.brs ++ [Br.mk k s.next false]).filter
          (fun (c : Br) => some c.id != some s.next && !c.outroing) = cur s := by
        unfold cur
        rw [List.filter_append]
        have h1 : s.brs.filter (fun (c : Br) => some c.id != some s.next && !c.outroing) =
            s.brs.filter (fun c => !c.outroing) := by
          apply List.filter_congr
          intro c hcm
          have : c.id ≠ s.next := Nat.ne_of_lt (hlt c hcm)
          simp [this]
        rw [h1]; simp
      have hu : update true (some k) s = (cur s).foldl (pauseBr true)
          { s with brs := s.brs ++ [Br.mk k s.next false], next := s.next + 1, pend := s.pend ++ [s.next],
                   log := s.log ++ [DEv.create s.next k s.props] } := by
        simp only [update, hsel]
        rw [hf]
      have hnd' : ((s.brs ++ [Br.mk k s.next false]).map Br.id).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro x hx y hy
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hx
        simp at hy
        subst hy
        exact Nat.ne_of_lt (hlt c hcm)
      have hlt' : ∀ b ∈ s.brs ++ [Br.mk k s.next false], b.id < s.next + 1 := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact Nat.lt_succ_of_lt (hlt b hb)
        · simp at hb; subst hb; exact Nat.lt_succ_self _
      -- the state after the flush, for the branches after the pauses
      have key : ∀ (brs' : List Br) (lg : List DEv), (∀ b ∈ brs', b.id < s.next + 1) →
          (brs'.map Br.id).Nodup →
          brs'.filter (fun b => !b.outroing) = [Br.mk k s.next false] →
          OutroInv (flushD { s with brs := brs', next := s.next + 1, pend := [s.next], log := lg }) := by
        intro brs' lg h1 h2 h3
        by_cases hbd : s.bound = some s.next
        · simp only [flushD, List.foldl_cons, List.foldl_nil, hbd, ite_true]
          exact ⟨rfl, h1, h2, .inl ⟨_, h3, rfl⟩⟩
        · simp only [flushD, List.foldl_cons, List.foldl_nil, hbd, ite_false]
          exact ⟨rfl, h1, h2, .inl ⟨_, h3, rfl⟩⟩
      simp only [dstep, hu]
      rcases hc with ⟨b, hb, hbd⟩ | ⟨hnil, hbd⟩
      · have hbm : b ∈ s.brs := (List.mem_filter.1 (show b ∈ cur s by rw [hb]; simp)).1
        simp only [hb, List.foldl_cons, List.foldl_nil, pauseBr, ite_true, hp, List.nil_append]
        refine key _ _ (setOut_lt _ _ _ hlt') (by rw [setOut_ids]; exact hnd') ?_
        have h1 : setOut b.id true (s.brs ++ [Br.mk k s.next false]) =
            setOut b.id true s.brs ++ [Br.mk k s.next false] := by
          have : s.next ≠ b.id := fun h => Nat.lt_irrefl _ (h ▸ hlt b hbm)
          simp [setOut, this]
        rw [h1, List.filter_append, setOut_filter b s.brs hb]
        simp
      · simp only [hnil, List.foldl_nil, hp, List.nil_append]
        refine key _ _ hlt' hnd' ?_
        have : s.brs.filter (fun b => !b.outroing) = [] := hnil
        rw [List.filter_append, this]
        simp

theorem outro_finish (id : Nat) (s : DS) (h : OutroInv s) : OutroInv (dstep true s (.finish id)) := by
  simp only [dstep]
  split
  · rename_i ha
    obtain ⟨hp, hlt, hnd, hc⟩ := h
    obtain ⟨d, hd, hdd⟩ := List.any_eq_true.1 ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdd
    obtain ⟨hdi, hdo⟩ := hdd
    refine ⟨by simp [destroyBr, hp], fun b hb => hlt b (List.mem_filter.1 hb).1,
      hnd.sublist (List.Sublist.map _ List.filter_sublist), ?_⟩
    rcases hc with ⟨b, hb, hbd⟩ | ⟨hnil, hbd⟩
    · have hbm := List.mem_filter.1 (show b ∈ cur s by rw [hb]; simp)
      -- the current branch is another one: the numbers are distinct
      have hne : b.id ≠ id := by
        intro he
        have : b = d := by
          have hinj : ∀ (l : List Br), (l.map Br.id).Nodup → ∀ x ∈ l, ∀ y ∈ l, x.id = y.id → x = y := by
            intro l
            induction l with
            | nil => intro _ x hx; cases hx
            | cons a l ih =>
              intro hn x hx y hy hxy
              simp only [List.map_cons, List.nodup_cons] at hn
              rcases List.mem_cons.1 hx with rfl | hx'
              · rcases List.mem_cons.1 hy with rfl | hy'
                · rfl
                · exact absurd (List.mem_map.2 ⟨y, hy', hxy.symm⟩) hn.1
              · rcases List.mem_cons.1 hy with rfl | hy'
                · exact absurd (List.mem_map.2 ⟨x, hx', hxy⟩) hn.1
                · exact ih hn.2 x hx' y hy' hxy
          exact hinj _ hnd b hbm.1 d hd (he.trans hdi.symm)
        rw [this, hdo] at hbm
        simp at hbm
      refine .inl ⟨b, ?_, by simp [destroyBr, hbd, hne]⟩
      show (s.brs.filter (fun b => b.id != id)).filter (fun b => !b.outroing) = [b]
      rw [List.filter_filter]
      have : s.brs.filter (fun a => !a.outroing && a.id != id) =
          (s.brs.filter (fun b => !b.outroing)).filter (fun a => a.id != id) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro c _
        exact Bool.and_comm _ _
      rw [this]
      have hb' : s.brs.filter (fun b => !b.outroing) = [b] := hb
      rw [hb']
      simp [hne]
    · refine .inr ⟨?_, ?_⟩
      · show (s.brs.filter (fun b => b.id != id)).filter (fun b => !b.outroing) = []
        rw [List.filter_eq_nil_iff]
        intro c hcm
        have hnil' : s.brs.filter (fun b => !b.outroing) = [] := hnil
        exact (List.filter_eq_nil_iff.1 hnil') c (List.mem_filter.1 hcm).1
      · intro i hi
        by_cases he : s.bound = some id
        · simp [destroyBr, he] at hi
        · simp only [destroyBr, he, ite_false] at hi
          obtain ⟨c, hcm, hci⟩ := hbd i hi
          refine ⟨c, List.mem_filter.2 ⟨hcm, ?_⟩, hci⟩
          have : c.id ≠ id := by
            intro h; apply he; rw [hi, ← hci, h]
          simp [this]
  · exact h

theorem outro_step (s : DS) (h : OutroInv s) : ∀ st : DStep, NoResume s st → OutroInv (dstep true s st)
  | .key k, hr => outro_key k s h hr
  | .props _, _ => h
  | .finish id, _ => outro_finish id s h

/-- **`bind:this` of a dynamic component with outros** (component.bind.this.dynamic,
    bind.this.destroy, component.dynamic.switch): after the mount and after every later step of a
    run whose components have outros and in which no outroing branch is selected again, `bind:this`
    holds the instance of the branch that is not outroing, also after the outros of older
    instances have finished, in any order and with any number of them running; when the key selects
    no component, it holds null or the instance of a branch that is still outroing. Derived from the
    teardown of BindThis, which assigns null only when the current bound value is its instance. -/
theorem bind_this_outro (v : Int) (k0 : Option Nat) (steps : List DStep)
    (h : NoResumes true (dstep true (DS.init v) (.key k0)) steps) : OutroInv (drun true v k0 steps) := by
  have h0 : OutroInv (DS.init v) :=
    ⟨rfl, (fun _ h => nomatch h), List.nodup_nil, .inr ⟨rfl, fun _ h => nomatch h⟩⟩
  have h1 := outro_key k0 _ h0 (by cases k0 <;> simp [NoResume, DS.init])
  unfold drun
  generalize dstep true (DS.init v) (.key k0) = s at h1 h
  induction steps generalizing s with
  | nil => exact h1
  | cons st sts ih => exact ih _ (outro_step s h1 st h.1) h.2

/-- **The end of the outros of a replaced instance keeps the bound value** (bind.this.destroy,
    component.bind.this.dynamic): when `bind:this` holds another instance, the destruction of the
    branch assigns nothing. -/
theorem finish_keeps_bound (s : DS) (id : Nat) (h : s.bound ≠ some id) :
    (dstep true s (.finish id)).bound = s.bound ∧
      ∀ v, DEv.assign v ∈ (dstep true s (.finish id)).log → DEv.assign v ∈ s.log := by
  simp only [dstep]
  split
  · simp [destroyBr, h]
  · exact ⟨rfl, fun _ h => h⟩

/-- **`bind:this` after a resumed branch** (component.bind.this.dynamic-resume; before that
    requirement, the algorithms and component.bind.this.dynamic disagreed here): mount an
    element whose components have outros with component 0, switch to component 1, switch back to
    component 0 while the outro of its branch runs (step 2 of UpdateBranchSlot resumes that branch
    and creates no instance, so no BindThis effect runs), and let the outro of the branch of
    component 1 finish: its destruction assigns null, since `bind:this` still holds instance 1. The
    element shows instance 0, its current instance, and `bind:this` holds null. The reference
    implementation does the same (sec-annex-d-render-integration). -/
theorem resume_bind_this_null :
    let s := drun true 0 (some 0) [.key (some 1), .key (some 0), .finish 1]
    s.brs = [⟨0, 0, false⟩] ∧ s.bound = none ∧
      s.log = [.create 0 0 0, .assign (some 0), .create 1 1 0, .pause 0, .assign (some 1),
        .resume 0, .pause 1, .removed 1, .teardown 1, .assign none] := by
  decide

end SvelteRender.Integ
