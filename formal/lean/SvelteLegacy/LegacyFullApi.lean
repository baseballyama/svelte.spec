/-
  Annex D (SvelteLegacy, legacy-full): the Svelte 4 component API and `svelte/legacy`
  (sec-legacy-component-api): `createClassComponent` with `$set`, `$on` and `$destroy`
  (sec-createclasscomponent), accessors (sec-legacy-accessors), the `$set` of the object returned
  by `mount` under `compatibility.componentApi: 4` (sec-legacy-component-api-option), the event
  modifier functions (sec-legacy-modifier-functions), `handlers` (sec-legacy-handlers),
  `createBubbler` (sec-legacy-createbubbler), and when the `beforeUpdate` and `afterUpdate`
  callbacks of an immutable component see a prop as changed (sec-legacy-lifecycle-client,
  legacy.lifecycle.immutable-props).
  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-full).
-/
import SvelteLegacy.Events
import SvelteLegacy.State

namespace SvelteLegacy.LegacyFull

open SvelteCore

/-! ## createClassComponent, $set, accessors, $destroy -/

/-- An instance of the Svelte 4 component API (sec-createclasscomponent):

* `props k`: the value held by the source of prop `k` of the props object (step 1);
* `shown k`: the value of prop `k` that the DOM of the component shows: the value of the
  source at the last flush (the template is updated in the flush, sec-flush), `none` once the
  instance is destroyed (its DOM nodes are removed, sec-unmount);
* `mounted`: whether `$destroy` has not been called;
* `listeners`: the listener map of the props object (sec-component-events);
* `extra k`: the value of a property `k` of the object returned by `mount` that is not a
  declared prop (an export of the component, or a property that `$set` replaced,
  legacy.api.v4.mount), `none` while `$set` has not assigned it (its initial value is not
  modelled). -/
structure Inst (V : Type) where
  props : String → Option V
  shown : String → Option V
  mounted : Bool
  listeners : ListenerMap
  extra : String → Option V := fun _ => none

section
variable {V : Type} (declared : List String)

/-- A flush (sec-flush): the template of a mounted instance shows the current values of its
    declared props (sec-legacy-props-declarations). -/
def apiFlush (st : Inst V) : Inst V :=
  if st.mounted then
    { st with shown := fun k => if k ∈ declared then st.props k else none }
  else st

/-- `createClassComponent({ component, target, props })` (sec-createclasscomponent steps 1 to 5):
    the props are held in sources, the component is mounted and, unless `sync` is false, the
    flush of step 4 makes the DOM show them. With `sync: false` the DOM is the one that `mount`
    created synchronously, which already shows the initial props
    (legacy.api.create-class-component-sync concerns the effects, not the template). -/
def createInst (init : List (String × V)) : Inst V :=
  apiFlush declared
    { props := fun k => init.lookup k, shown := fun _ => none, mounted := true, listeners := [] }

/-- `$set(next)` of an instance created by `createClassComponent` (step 5.b): each own enumerable
    property of `next` is assigned to the props object, in order; the change is applied at the
    next flush. -/
def apiSet (st : Inst V) (next : List (String × V)) : Inst V :=
  { st with props := fun k => match next.reverse.lookup k with
      | some v => some v
      | none => st.props k }

/-- The setter of an accessor (sec-legacy-accessors, legacy.accessors.option): it sets the prop and
    then performs Flush. Without accessors (the component has none, or `k` is not a declared
    prop), the assignment to the instance creates an ordinary property and changes nothing
    (step 5.a lists only the properties of the exports object). -/
def apiAssign (accessors : Bool) (st : Inst V) (k : String) (v : V) : Inst V :=
  if accessors && decide (k ∈ declared) then
    apiFlush declared { st with props := fun j => if j = k then some v else st.props j }
  else st

/-- `$destroy()` (step 5.d): `unmount` removes the DOM nodes of the instance (sec-unmount). -/
def apiDestroy (st : Inst V) : Inst V := { st with mounted := false, shown := fun _ => none }

/-- One key of `$set(props)` of the object returned by `mount` when `compatibility.componentApi`
    is 4 (legacy.api.v4.mount). `others` are the keys, other than the declared props, that are
    properties of the returned object as by the `in` operator: its exports, its methods `$set`
    and `$on`, and the properties it inherits (which keys these are is decided by the `in`
    operator of ECMA-262, so they are a parameter). A declared prop is assigned through its
    accessor (the option forces accessors, legacy.api.v4.accessors), which flushes; a key of
    `others` has its value replaced; any other key is ignored. -/
def mountSet1 (others : List String) (st : Inst V) (kv : String × V) : Inst V :=
  if kv.1 ∈ declared then apiAssign declared true st kv.1 kv.2
  else if kv.1 ∈ others then { st with extra := fun j => if j = kv.1 then some kv.2 else st.extra j }
  else st

/-- `$set(props)` of the object returned by `mount` when `compatibility.componentApi` is 4
    (legacy.api.v4.mount): the keys of `props` in `for`-`in` order. -/
def mountSet (others : List String) (st : Inst V) (next : List (String × V)) : Inst V :=
  next.foldl (mountSet1 declared others) st

/-- **$set waits for the flush** (legacy.api.v4.set, legacy.api.create-class-component). After
    `$set`, the DOM still shows the old values; after the next flush, it shows, for each declared
    prop, the last value that `$set` gave it, and otherwise the previous value of the prop.
    The first conjunct holds by definition (`apiSet` does not change `shown`): it records the
    transcription of step 5.b, it is not derived. -/
theorem set_then_flush (st : Inst V) (next : List (String × V)) (hm : st.mounted = true) (k : String)
    (hk : k ∈ declared) :
    (apiSet st next).shown = st.shown ∧
      (apiFlush declared (apiSet st next)).shown k =
        match next.reverse.lookup k with
        | some v => some v
        | none => st.props k := by
  refine ⟨rfl, ?_⟩
  simp only [apiFlush, apiSet, hm, ↓reduceIte, hk]

/-- **Accessors update synchronously** (legacy.accessors.option, legacy.api.v4.accessors). With
    accessors, assigning a declared prop on the instance makes the DOM show the value when the
    assignment returns. -/
theorem accessor_sync (st : Inst V) (k : String) (v : V) (hm : st.mounted = true) (hk : k ∈ declared) :
    (apiAssign declared true st k v).shown k = some v := by
  simp [apiAssign, apiFlush, hm, hk]

/-- **Without accessors** (legacy.accessors.option, legacy.accessors.runes). Assigning a property
    on an instance without accessors changes neither the props nor the DOM. This holds by
    definition of `apiAssign` (a transcription check, not a derived property). -/
theorem no_accessor (st : Inst V) (k : String) (v : V) : apiAssign declared false st k v = st := by
  simp [apiAssign]

/-- `$on(type, fn)` (step 5.c): the listener is appended to the listener map of the props object;
    the function it returns removes it (`remove_add`, legacy.api.v4.on). -/
def apiOn (st : Inst V) (type : String) (id : Nat) : Inst V :=
  { st with listeners := addListener st.listeners type id }

/-- One call of the Svelte 4 API on an instance (sec-createclasscomponent step 5,
    legacy.api.v4.mount): `$set` of createClassComponent, a flush, an assignment
    `instance.k = v` (with or without accessors), `$set` of the object returned by `mount`,
    `$on`, `$destroy`. -/
inductive ApiCall (V : Type) where
  | set (next : List (String × V))
  | flush
  | assign (accessors : Bool) (k : String) (v : V)
  | mountSet (next : List (String × V))
  | on (type : String) (id : Nat)
  | destroy

/-- The effect of an `ApiCall` (sec-createclasscomponent step 5, legacy.api.v4.mount). -/
def applyCall (others : List String) (st : Inst V) : ApiCall V → Inst V
  | .set next => apiSet st next
  | .flush => apiFlush declared st
  | .assign acc k v => apiAssign declared acc st k v
  | .mountSet next => mountSet declared others st next
  | .on type id => apiOn st type id
  | .destroy => apiDestroy st

/-- The invariant of a destroyed instance (sec-unmount, legacy.api.v4.destroy): not mounted, and
    its DOM shows nothing. -/
def Destroyed (s : Inst V) : Prop := s.mounted = false ∧ s.shown = fun _ => none

theorem apiFlush_destroyed (s : Inst V) (h : Destroyed s) : Destroyed (apiFlush declared s) := by
  obtain ⟨h1, h2⟩ := h; exact ⟨by simp [apiFlush, h1], by simp [apiFlush, h1, h2]⟩

theorem apiAssign_destroyed (acc : Bool) (s : Inst V) (k : String) (v : V) (h : Destroyed s) :
    Destroyed (apiAssign declared acc s k v) := by
  unfold apiAssign; split
  · obtain ⟨h1, h2⟩ := h; exact ⟨by simp [apiFlush, h1], by simp [apiFlush, h1, h2]⟩
  · exact h

theorem mountSet_destroyed (others : List String) (next : List (String × V)) :
    ∀ s : Inst V, Destroyed s → Destroyed (mountSet declared others s next) := by
  induction next with
  | nil => intro s h; exact h
  | cons kv t ih =>
    intro s h
    apply ih
    unfold mountSet1; split
    · exact apiAssign_destroyed declared true s _ _ h
    · split
      · exact h
      · exact h

/-- Every call of the API keeps a destroyed instance destroyed. -/
theorem applyCall_destroyed (others : List String) (s : Inst V) (c : ApiCall V) (h : Destroyed s) :
    Destroyed (applyCall declared others s c) := by
  cases c with
  | set next => exact h
  | flush => exact apiFlush_destroyed declared s h
  | assign acc k v => exact apiAssign_destroyed declared acc s k v h
  | mountSet next => exact mountSet_destroyed declared others next s h
  | on type id => exact h
  | destroy => exact ⟨rfl, rfl⟩

/-- **$destroy removes the DOM** (legacy.api.v4.destroy). After `$destroy`, the instance shows
    nothing, and no later sequence of calls of the API (`$set` of either kind, flushes,
    assignments with or without accessors, `$on`, `$destroy` again) makes it show anything. -/
theorem destroy_final (others : List String) (st : Inst V) (calls : List (ApiCall V)) :
    (calls.foldl (applyCall declared others) (apiDestroy st)).shown = fun _ => none := by
  have : ∀ (calls : List (ApiCall V)) (s : Inst V), Destroyed s →
      Destroyed (calls.foldl (applyCall declared others) s) := by
    intro calls
    induction calls with
    | nil => intro s h; exact h
    | cons c t ih => intro s h; exact ih _ (applyCall_destroyed declared others s c h)
  exact (this calls (apiDestroy st) ⟨rfl, rfl⟩).2

/-- **mount's $set ignores other keys** (legacy.api.v4.mount). A key that is neither a declared
    prop nor another property of the returned object (as by `in`) is ignored. This holds by
    definition of `mountSet1` (a transcription check). -/
theorem mountSet_ignores (others : List String) (st : Inst V) (k : String) (v : V)
    (hk : k ∉ declared) (ho : k ∉ others) :
    mountSet declared others st [(k, v)] = st := by
  simp [mountSet, mountSet1, hk, ho]

/-- **mount's $set and declared props** (legacy.api.v4.mount, legacy.api.v4.accessors). For a
    declared prop the DOM shows the value when `$set` returns. -/
theorem mountSet_sync (others : List String) (st : Inst V) (k : String) (v : V)
    (hm : st.mounted = true) (hk : k ∈ declared) :
    (mountSet declared others st [(k, v)]).shown k = some v := by
  simp only [mountSet, List.foldl_cons, List.foldl_nil, mountSet1, hk, ↓reduceIte]
  exact accessor_sync declared st k v hm hk

/-- **mount's $set and exports** (legacy.api.v4.mount). For a key that is a property of the
    returned object but not a declared prop (an export), `$set` replaces its value, and changes
    neither the props nor the DOM. For a list of keys, the last value given to such a key is the
    one it holds. -/
theorem mountSet_export (others : List String) (st : Inst V) (next : List (String × V)) (k : String)
    (hk : k ∉ declared) (ho : k ∈ others) :
    (mountSet declared others st next).extra k =
      match next.reverse.lookup k with
      | some v => some v
      | none => st.extra k := by
  unfold mountSet
  induction next generalizing st with
  | nil => rfl
  | cons kv t ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : (mountSet1 declared others st kv).extra k =
        if kv.1 = k then some kv.2 else st.extra k := by
      unfold mountSet1
      by_cases h1 : kv.1 ∈ declared
      · have : kv.1 ≠ k := fun e => hk (e ▸ h1)
        simp only [h1, ↓reduceIte, this]
        unfold apiAssign; split
        · simp [apiFlush]; split <;> rfl
        · rfl
      · simp only [h1, ↓reduceIte]
        split
        · by_cases e : k = kv.1
          · subst e; simp
          · simp [e, Ne.symm e]
        · rename_i h2
          have : kv.1 ≠ k := fun e => h2 (e ▸ ho)
          simp [this]
    obtain ⟨k', v'⟩ := kv
    simp only [List.reverse_cons, List.lookup_append]
    cases hl : t.reverse.lookup k with
    | some w => simp
    | none =>
      simp only [Option.none_or, hstep, List.lookup]
      by_cases e : k' = k
      · subst e; simp
      · have hb : (k == k') = false := by simp [Ne.symm e]
        simp [e, hb]

theorem mountSet_export_dom (others : List String) (st : Inst V) (k : String) (v : V)
    (hk : k ∉ declared) :
    (mountSet declared others st [(k, v)]).shown = st.shown ∧
      (mountSet declared others st [(k, v)]).props = st.props := by
  simp only [mountSet, List.foldl_cons, List.foldl_nil, mountSet1, hk, ↓reduceIte]
  split <;> exact ⟨rfl, rfl⟩

/-- **$on adds a listener that its remover removes** (legacy.api.v4.on: the `$on` of an instance
    created by `new` or `createClassComponent`; the `$on` of the object returned by `mount`
    returns no remover, legacy.api.v4.mount-on, so only the first conjunct applies to it). -/
theorem on_then_remove (st : Inst V) (type : String) (id : Nat) (h : (type, id) ∉ st.listeners) :
    listenersOf (apiOn st type id).listeners type = listenersOf st.listeners type ++ [id] ∧
      removeListener (apiOn st type id).listeners type id = st.listeners :=
  ⟨listenersOf_add _ _ _, remove_add _ _ _ h⟩

end

/-! ## Event modifier functions -/

/-- The event modifier functions of `svelte/legacy` that take a handler
    (sec-legacy-modifier-functions). -/
inductive LFn where
  | preventDefault
  | stopPropagation
  | stopImmediatePropagation
  | self
  | trusted
  | once
deriving DecidableEq, Repr, Inhabited

/-- The `on:` modifier of the same name (legacy.api.modifiers). -/
def LFn.modifier : LFn → Modifier
  | .preventDefault => .preventDefault
  | .stopPropagation => .stopPropagation
  | .stopImmediatePropagation => .stopImmediatePropagation
  | .self => .self
  | .trusted => .trusted
  | .once => .once

/-- One call of the handler `ws[0](ws[1](... (fn)))` on an event (sec-legacy-modifier-functions,
    legacy.api.modifiers): what it does, in order, and the new state of the `once` wrappers
    (`used`, one flag per wrapper, kept per returned handler, legacy.api.modifiers). -/
def chainCall : List LFn → List Bool → Ev → List Act × List Bool
  | [], used, _ => ([.call], used)
  | w :: ws, used, e =>
    let u := used.headD false
    let rest := used.tail
    match w with
    | .preventDefault => let (a, r) := chainCall ws rest e; (.preventDefault :: a, u :: r)
    | .stopPropagation => let (a, r) := chainCall ws rest e; (.stopPropagation :: a, u :: r)
    | .stopImmediatePropagation =>
      let (a, r) := chainCall ws rest e; (.stopImmediatePropagation :: a, u :: r)
    | .self => if e.atSelf then let (a, r) := chainCall ws rest e; (a, u :: r) else ([], used)
    | .trusted => if e.trusted then let (a, r) := chainCall ws rest e; (a, u :: r) else ([], used)
    | .once => if u then ([], used) else let (a, r) := chainCall ws rest e; (a, true :: r)

/-- Successive calls of the composed handler. -/
def chainRuns (ws : List LFn) : List Bool → List Ev → List (List Act)
  | _, [] => []
  | used, e :: es => let (a, used') := chainCall ws used e; a :: chainRuns ws used' es

/-- The initial state of a composed handler: no `once` wrapper has let a call through. -/
def chainStart (ws : List LFn) : List Bool := ws.map fun _ => false

/-- **One modifier function is the modifier** (legacy.api.modifiers). For each of the six
    functions, the handler it returns behaves, call after call, as the handler of an `on:`
    directive with the modifier of the same name (OnDirectiveHandler, sec-ondirectivehandler). -/
theorem single_modifier (m : LFn) (evs : List Ev) :
    chainRuns [m] (chainStart [m]) evs = handlerRuns [m.modifier] evs := by
  cases m with
  | once =>
    cases evs with
    | nil => rfl
    | cons e es =>
      simp only [chainStart, List.map, chainRuns, chainCall, List.headD, List.tail, Bool.false_eq_true,
        ↓reduceIte, handlerRuns, LFn.modifier, List.mem_singleton, decide_true]
      have : ∀ es : List Ev, chainRuns [LFn.once] [true] es = es.map fun _ => [] := by
        intro es; induction es with
        | nil => rfl
        | cons _ _ ih => simp [chainRuns, chainCall, ih]
      simp [this, innerHandler]
  | _ =>
    induction evs with
    | nil => rfl
    | cons e es ih =>
      simp only [chainStart, List.map] at ih
      simp only [chainStart, List.map, chainRuns, chainCall, List.headD, List.tail]
      first
      | (simp only [ih]; simp [handlerRuns, innerHandler, LFn.modifier])
      | (cases e with
          | mk a t => cases a <;> cases t <;> simp [ih, handlerRuns, innerHandler, LFn.modifier])

/-- The composition of modifier functions that does what an `on:` directive with the modifiers
    `mods` does (OnDirectiveHandler, sec-ondirectivehandler): `once` outermost (step 9), then
    `trusted` (step 8), `self` (step 7), `preventDefault` (step 6), `stopImmediatePropagation`
    (step 5) and `stopPropagation` (step 4), innermost. -/
def canonical (mods : List Modifier) : List LFn :=
  (if decide (Modifier.once ∈ mods) then [LFn.once] else []) ++
  (if decide (Modifier.trusted ∈ mods) then [LFn.trusted] else []) ++
  (if decide (Modifier.self ∈ mods) then [LFn.self] else []) ++
  (if decide (Modifier.preventDefault ∈ mods) then [LFn.preventDefault] else []) ++
  (if decide (Modifier.stopImmediatePropagation ∈ mods) then [LFn.stopImmediatePropagation] else []) ++
  (if decide (Modifier.stopPropagation ∈ mods) then [LFn.stopPropagation] else [])

/-- The composition without `once` called once. -/
theorem canonical_inner (mods : List Modifier) (e : Ev) (used : List Bool) :
    (chainCall ((canonical mods).filter (· ≠ LFn.once)) used e).1 = innerHandler mods e := by
  unfold canonical innerHandler
  obtain ⟨a, t⟩ := e
  by_cases h1 : Modifier.stopPropagation ∈ mods <;>
  by_cases h2 : Modifier.stopImmediatePropagation ∈ mods <;>
  by_cases h3 : Modifier.preventDefault ∈ mods <;>
  by_cases h4 : Modifier.self ∈ mods <;>
  by_cases h5 : Modifier.trusted ∈ mods <;>
  by_cases h6 : Modifier.once ∈ mods <;>
  cases a <;> cases t <;>
  simp [h1, h2, h3, h4, h5, h6, chainCall]

theorem filter_ite_ne (p : Prop) [Decidable p] (x : LFn) (hx : x ≠ LFn.once) :
    (if p then [x] else []).filter (fun y => !decide (y = LFn.once)) = if p then [x] else [] := by
  split <;> simp [hx]

/-- **Directives as modifier functions** (legacy.api.modifiers, sec-ondirectivehandler). For every
    set of the six modifiers and every sequence of events, the composition `canonical mods` of
    modifier functions behaves, call after call, as the handler of an `on:` directive with those
    modifiers. -/
theorem directive_as_chain (mods : List Modifier) (evs : List Ev) :
    chainRuns (canonical mods) (chainStart (canonical mods)) evs = handlerRuns mods evs := by
  have hinner : ∀ (used : List Bool) (e : Ev),
      (chainCall ((canonical mods).filter (· ≠ LFn.once)) used e).1 = innerHandler mods e :=
    fun used e => canonical_inner mods e used
  -- the composition without `once`: the state never matters
  have hno : ∀ (used : List Bool) (es : List Ev), Modifier.once ∉ mods →
      chainRuns (canonical mods) used es = es.map (innerHandler mods) := by
    intro used es h
    have hc : (canonical mods).filter (· ≠ LFn.once) = canonical mods := by
      simp [canonical, h, filter_ite_ne]
    induction es generalizing used with
    | nil => rfl
    | cons e es ih =>
      simp only [chainRuns, List.map]
      rw [← hinner used e, hc, ih]
  by_cases ho : Modifier.once ∈ mods
  · have hc : canonical mods = LFn.once :: (canonical mods).filter (· ≠ LFn.once) := by
      unfold canonical
      by_cases h1 : Modifier.stopPropagation ∈ mods <;>
      by_cases h2 : Modifier.stopImmediatePropagation ∈ mods <;>
      by_cases h3 : Modifier.preventDefault ∈ mods <;>
      by_cases h4 : Modifier.self ∈ mods <;>
      by_cases h5 : Modifier.trusted ∈ mods <;>
      simp [h1, h2, h3, h4, h5, ho]
    have hrest : ∀ (es : List Ev) (r : List Bool),
        chainRuns (canonical mods) (true :: r) es = es.map fun _ => [] := by
      intro es; induction es with
      | nil => intro _; rfl
      | cons e es ih =>
        intro r
        rw [hc]; simp only [chainRuns, chainCall, List.headD, ↓reduceIte, List.map]
        rw [← hc, ih]
    unfold handlerRuns
    simp only [ho, decide_true, ↓reduceIte]
    cases evs with
    | nil => rfl
    | cons e es =>
      have hs : chainStart (canonical mods) = false :: chainStart ((canonical mods).filter (· ≠ LFn.once)) := by
        conv => lhs; rw [hc]
        rfl
      rw [hs]
      conv => lhs; rw [hc]
      simp only [chainRuns, chainCall, List.headD, List.tail, Bool.false_eq_true, ↓reduceIte]
      rw [← hc, hrest, hinner]
  · rw [hno _ _ ho]
    unfold handlerRuns
    simp [ho]

/-! ## handlers -/

/-- A function passed to `handlers` (sec-legacy-handlers): null or undefined (`absent`), whether
    it calls `stopImmediatePropagation()` on the event, and whether it then throws. -/
structure HFn where
  absent : Bool
  stops : Bool
  throws : Bool
deriving Repr, DecidableEq

/-- One call of the function returned by `handlers(...fns)` (sec-legacy-handlers): the positions
    of the functions called, in order, and of those whose exception is rethrown in a microtask,
    in order. A function that calls `stopImmediatePropagation()` is the last one called. -/
def handlersCall : Nat → List HFn → List Nat × List Nat
  | _, [] => ([], [])
  | i, f :: fs =>
    if f.absent then handlersCall (i + 1) fs
    else
      let (c, e) := if f.stops then ([], []) else handlersCall (i + 1) fs
      (i :: c, (if f.throws then [i] else []) ++ e)

/-- **handlers** (legacy.api.handlers). If no function calls `stopImmediatePropagation()`, every
    function that is not null or undefined is called, in order, whatever the others throw, and the
    exception of each function that throws is rethrown separately, in order. -/
theorem handlers_all (fs : List HFn) (h : ∀ f ∈ fs, f.stops = false) (i : Nat) :
    (handlersCall i fs).1 = ((List.range' i fs.length).zip fs |>.filter (fun p => !p.2.absent)).map Prod.fst ∧
    (handlersCall i fs).2 = ((List.range' i fs.length).zip fs |>.filter (fun p => !p.2.absent && p.2.throws)).map Prod.fst := by
  induction fs generalizing i with
  | nil => simp [handlersCall]
  | cons f fs ih =>
    have hf : f.stops = false := h f List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) (i + 1)
    simp only [handlersCall, List.length_cons, List.range'_succ, List.zip_cons_cons,
      List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
    cases ha : f.absent <;> cases ht : f.throws <;> simp [ih1, ih2]

/-- **stopImmediatePropagation ends the calls** (legacy.api.handlers). Whatever comes before it,
    as long as no function called before it stops immediate propagation, a function that is
    called and calls `stopImmediatePropagation()` is the last one called: the calls are those of
    the functions before it, then it, and none of the functions after it. -/
theorem handlers_stop (pre : List HFn) (f : HFn) (post : List HFn)
    (hpre : ∀ g ∈ pre, g.absent = true ∨ g.stops = false)
    (hf : f.absent = false) (hs : f.stops = true) (i : Nat) :
    (handlersCall i (pre ++ f :: post)).1 = (handlersCall i pre).1 ++ [i + pre.length] := by
  induction pre generalizing i with
  | nil => simp [handlersCall, hf, hs]
  | cons g pre ih =>
    have ih' := ih (fun g hg => hpre g (List.mem_cons_of_mem _ hg)) (i + 1)
    have hlen : i + 1 + pre.length = i + (pre.length + 1) := by omega
    simp only [List.cons_append, handlersCall, List.length_cons]
    cases ha : g.absent
    · have hst : g.stops = false := by
        rcases hpre g List.mem_cons_self with h | h
        · rw [ha] at h; exact absurd h (by decide)
        · exact h
      simp only [Bool.false_eq_true, ↓reduceIte, hst]
      rw [ih', hlen]; rfl
    · simp only [↓reduceIte]
      rw [ih', hlen]

/-! ## createBubbler -/

/-- The result of the handler returned by `bubble(type)` of `createBubbler()`
    (sec-legacy-createbubbler) for an event whose `defaultPrevented` is `prevented0` when the
    handler is called: true when the component has no listener for the type; otherwise
    DispatchComponentEvent calls the listeners, of which `prevents n` says whether listener `n`
    calls `preventDefault()`, and the result is false when the event's `defaultPrevented` is then
    true. -/
def bubbleResult (m : ListenerMap) (type : String) (prevented0 cancelable : Bool) (prevents : Nat → Bool) :
    Bool :=
  if listenersOf m type = [] then true
  else !(prevented0 || (cancelable && (listenersOf m type).any prevents))

/-- **createBubbler** (legacy.api.create-bubbler). Without listeners, the result is true whatever
    the event's `defaultPrevented` is; with listeners, it is false exactly when the event's
    `defaultPrevented` is true after them. The first conjunct holds by definition of
    `bubbleResult`; the second combines it with the effect of `preventDefault()`. -/
theorem bubble_spec (m : ListenerMap) (type : String) (p0 c : Bool) (prevents : Nat → Bool) :
    (listenersOf m type = [] → bubbleResult m type p0 c prevents = true) ∧
    (listenersOf m type ≠ [] → (bubbleResult m type p0 c prevents = false ↔
      p0 = true ∨ (c = true ∧ ∃ n ∈ listenersOf m type, prevents n = true))) := by
  refine ⟨fun h => by simp [bubbleResult, h], fun h => ?_⟩
  cases p0 <;> simp [bubbleResult, h]

/-- **createBubbler after a removed listener** (legacy.api.create-bubbler, legacy.api.v4.on). If
    `$on` adds a listener for `type` and its remover then removes it, the handlers of `bubble`
    return what they returned before the listener was added; in particular, for a component that
    never had a listener for `type`, they return true whatever the event's `defaultPrevented`
    is. (The reference implementation keeps an empty list for `type` after the remover and then
    returns `!defaultPrevented`; see sec-annex-d-legacy-full-simplifications.) -/
theorem bubble_on_remove {V : Type} (st : Inst V) (type : String) (id : Nat) (h : (type, id) ∉ st.listeners)
    (p0 c : Bool) (prevents : Nat → Bool) :
    bubbleResult (removeListener (apiOn st type id).listeners type id) type p0 c prevents =
      bubbleResult st.listeners type p0 c prevents := by
  rw [(on_then_remove st type id h).2]

theorem bubble_on_remove_fresh {V : Type} (st : Inst V) (type : String) (id : Nat)
    (h0 : listenersOf st.listeners type = []) (p0 c : Bool) (prevents : Nat → Bool) :
    bubbleResult (removeListener (apiOn st type id).listeners type id) type p0 c prevents = true := by
  have h : (type, id) ∉ st.listeners := by
    intro hm
    have : id ∈ listenersOf st.listeners type := by
      simp only [listenersOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(type, id), ⟨hm, rfl⟩, rfl⟩
    rw [h0] at this; exact absurd this (List.not_mem_nil)
  rw [bubble_on_remove st type id h]
  exact (bubble_spec _ _ _ _ _).1 h0

/-! ## Immutable props and the update callbacks -/

section
variable {V H : Type} (O : JsOracle V H)

/-- Whether the update callbacks of an immutable component see the props as changed
    (sec-legacy-lifecycle-client, legacy.lifecycle.immutable-props, legacy.immutable.props): some
    prop has a value that is not the same (StrictEquals) as at the previous run. -/
def immutableChanged (keys : List String) (prev cur : String → V) : Bool :=
  keys.any fun k => !O.isStrictlyEqual (cur k) (prev k)

/-- **Mutation of an object prop** (legacy.lifecycle.immutable-props). When the parent mutates an
    object passed as a prop (the prop keeps the same object, which is StrictEquals to itself), the
    update callbacks of an immutable child do not see a change; passing a different object (not
    StrictEquals) makes them see one. That the callbacks then run or not is
    `immutable_mutation_no_run` and `immutable_new_object_runs` (LegacyFullProps). -/
theorem immutable_props (keys : List String) (prev : String → V) (k : String) (hk : k ∈ keys)
    (hrefl : ∀ j ∈ keys, O.isStrictlyEqual (prev j) (prev j) = true) (v : V) :
    immutableChanged O keys prev prev = false ∧
    (O.isStrictlyEqual v (prev k) = false →
      immutableChanged O keys prev (fun j => if j = k then v else prev j) = true) := by
  constructor
  · simp only [immutableChanged, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true]
    intro j hj; simpa using hrefl j hj
  · intro hne
    simp only [immutableChanged, List.any_eq_true]
    exact ⟨k, hk, by simp [hne]⟩

/-- In a component that is not immutable, a mutation invalidates the source that holds an
    object (SafeEquals of an object, `mutate_invalidates_iff`). This is only the invalidation; that
    the update callbacks of a child that is not immutable then run is `mutable_props_run`
    (LegacyFullProps). -/
theorem mutable_props (v : V) (hobj : O.typeOf v = .object) (hself : O.isStrictlyEqual v v = true) :
    mutateInvalidates O false v = true := by
  unfold mutateInvalidates assignInvalidates legacyEquals safeEquals
  simp [hself, hobj]
  decide

end

end SvelteLegacy.LegacyFull
