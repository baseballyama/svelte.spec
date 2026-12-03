/-
  Annex D.6 (SvelteRender), bindings and events, integrated: the replay of `load` and `error`
  events at hydration (chapter 12, sec-event-replay).

  One server-rendered element from the parsing of the server output to after its hydration, as a
  machine whose steps are the tasks of the host and the hydration:

  * the host fires an event (`fire`): before hydration, the recording attributes that server
    rendering added run (the host runs inline event handler attributes, event.replay.dispatch) and
    record the event object; after hydration, the event is dispatched to the element's listeners;
  * `hydrate` removes the recording attributes (event.replay.attributes-removed), attaches the
    listeners and queues a microtask with the recorded event, if any;
  * `micro` runs the first queued microtask: the event is dispatched again if the element is still
    connected (event.replay.disconnected);
  * `disconnect` and `connect`: code removes the element or inserts it again.

  The dispatch of an event on the element is `domDispatch` of `SvelteRender/BindEventsDispatch.lean`
  on the one-node path of the element (`load` and `error` do not bubble): its listeners are the
  managed listeners of its `onload` and `onerror` attributes and spread event handlers and the
  native listeners added by its actions (sec-attacheventattribute, sec-applyspreadeventhandler,
  sec-applyaction). Event objects are identified by a number; whether a handler stops propagation
  is the parameter `stops` of the dispatch.

  Theorems (invariants of every reachable state and of every run):

  * `replay_most_recent` (event.replay.dispatch, event.replay.most-recent): after hydration, the
    events dispatched again and those still queued for it are exactly the most recent event of a
    replayed type that the element received before hydration, if any;
  * `replay_disconnected` (event.replay.disconnected), a one-step lemma: a replay runs only while
    the element is connected; a microtask that finds it disconnected dispatches nothing;
  * `no_attrs_after_hydration` (event.replay.attributes-removed, event.replay.server): the
    recording attributes are those of the replayed types until hydration and none after;
  * `replay_calls_listeners` (event.replay.dispatch): the dispatch again of an event of type `t`
    calls, when no handler stops propagation, every listener of `t` of the element once, the
    capture listeners first, each in the order in which it was added: the `onload` or `onerror`
    handler, the spread event handlers and the listeners of the actions.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import SvelteRender.BindEventsDispatch

namespace SvelteRender.BindEventsInt

open SvelteRender.BindEvents

variable {V : Type}

/-- The load/error elements (sec-event-replay): the regular elements named `body`, `embed`,
    `iframe`, `img`, `link`, `object`, `script`, `style` and `track`. -/
def loadErrorTags : List String :=
  ["body", "embed", "iframe", "img", "link", "object", "script", "style", "track"]

/-- The replayed types of an element (sec-event-replay): none unless it is a load/error element
    that may receive load events; `load` and `error` for a spread attribute or a `use:` directive;
    otherwise `load` for an `onload` attribute and `error` for an `onerror` attribute. -/
def replayedTypes (tag : String) (onload onerror spread use_ : Bool) : List String :=
  if !loadErrorTags.contains tag then [] else
  if spread || use_ then ["load", "error"] else
  (if onload then ["load"] else []) ++ (if onerror then ["error"] else [])

/-- The element of a replay: its listeners after hydration (`node`, a node of the dispatch model,
    neither disabled nor global) and its replayed types (sec-event-replay). -/
structure RElem (V : Type) where
  node : DNode V
  replayed : List String

/-- The state of the element (sec-event-replay-hydration): the recording attributes present, the
    event object recorded by them (identity and type), whether it is hydrated, whether it is
    connected, the queued microtasks of the replay, the calls of its handlers (event identity and
    handler), and the microtasks of the replay that ran, each with whether it dispatched its event
    again (the element was connected). -/
structure RSt (V : Type) where
  attrs : List String
  recd : Option (Nat × String)
  hydrated : Bool
  connected : Bool
  micro : List (Nat × String)
  calls : List (Nat × V)
  handled : List ((Nat × String) × Bool)

/-- A step of the host or of the runtime (sec-event-replay-hydration). -/
inductive RStep where
  | fire (id : Nat) (type : String)
  | hydrate
  | micro
  | disconnect
  | connect

/-- The handlers that one dispatch of an event of type `t` on the element calls, in order: the
    dispatch of the DOM on the one-node path of the element, for an event that does not bubble
    (sec-event-delegation; `load` and `error` do not bubble). -/
def elemCalls (R : RElem V) (stops : V → Bool) (t : String) : List V :=
  (domDispatch ⟨[R.node], t, stops⟩ false).log.map (·.h)

/-- The initial state, when the server output has been parsed (event.replay.server): the
    recording attributes of the replayed types, nothing recorded, connected. -/
def rInit (R : RElem V) : RSt V := ⟨R.replayed, none, false, true, [], [], []⟩

/-- One step (sec-event-replay-hydration). -/
def rStep (R : RElem V) (stops : V → Bool) (st : RSt V) : RStep → RSt V
  | .fire id t =>
    if st.hydrated then { st with calls := st.calls ++ (elemCalls R stops t).map (id, ·) }
    else if st.attrs.contains t then { st with recd := some (id, t) } else st
  | .hydrate =>
    if st.hydrated then st else
    { st with attrs := [], hydrated := true, recd := none, micro := st.micro ++ st.recd.toList }
  | .micro => match st.micro with
    | [] => st
    | (id, t) :: q =>
      if st.connected then
        { st with micro := q, handled := st.handled ++ [((id, t), true)],
                  calls := st.calls ++ (elemCalls R stops t).map (id, ·) }
      else { st with micro := q, handled := st.handled ++ [((id, t), false)] }
  | .disconnect => { st with connected := false }
  | .connect => { st with connected := true }

/-- The events dispatched again (event.replay.dispatch). -/
def RSt.replays (st : RSt V) : List (Nat × String) := st.handled.filterMap fun x => if x.2 then some x.1 else none

/-- A run of steps from the parsed server output. -/
def rRun (R : RElem V) (stops : V → Bool) (steps : List RStep) : RSt V :=
  steps.foldl (rStep R stops) (rInit R)

/-- What the recording attributes do with an event fired before hydration: the event object of a
    replayed type replaces the recorded one (event.replay.most-recent). -/
def recStep (R : RElem V) (acc : Option (Nat × String)) : RStep → Option (Nat × String)
  | .fire id t => if R.replayed.contains t then some (id, t) else acc
  | _ => acc

/-- The most recent event of a replayed type fired in a list of steps, if any
    (event.replay.most-recent). -/
def lastRec (R : RElem V) (steps : List RStep) : Option (Nat × String) := steps.foldl (recStep R) none

/-- Whether a list of steps contains no hydration. -/
def NoHydrate : List RStep → Prop
  | [] => True
  | .hydrate :: _ => False
  | _ :: ss => NoHydrate ss

/-- Before hydration: the recording attributes are those of the replayed types, the recorded event
    is the most recent event of a replayed type, nothing is queued or dispatched again, no handler
    has run. -/
theorem before_hydration' (R : RElem V) (stops : V → Bool) :
    ∀ (pre : List RStep) (st : RSt V), NoHydrate pre → st.hydrated = false → st.attrs = R.replayed →
      st.micro = [] → st.handled = [] → st.calls = [] →
      (pre.foldl (rStep R stops) st).hydrated = false ∧ (pre.foldl (rStep R stops) st).attrs = R.replayed ∧
      (pre.foldl (rStep R stops) st).recd = pre.foldl (recStep R) st.recd ∧
      (pre.foldl (rStep R stops) st).micro = [] ∧
      (pre.foldl (rStep R stops) st).handled = [] ∧ (pre.foldl (rStep R stops) st).calls = []
  | [], st, _, h1, h2, h3, h4, h5 => ⟨h1, h2, rfl, h3, h4, h5⟩
  | s :: pre, st, h, h1, h2, h3, h4, h5 => by
    have hp : NoHydrate pre := by cases s <;> simp_all [NoHydrate]
    have key : (rStep R stops st s).hydrated = false ∧ (rStep R stops st s).attrs = R.replayed ∧
        (rStep R stops st s).recd = recStep R st.recd s ∧ (rStep R stops st s).micro = [] ∧
        (rStep R stops st s).handled = [] ∧ (rStep R stops st s).calls = [] := by
      cases s with
      | fire id t =>
        simp only [rStep, h1, Bool.false_eq_true, ite_false, recStep, h2]
        split <;> simp_all
      | hydrate => simp [NoHydrate] at h
      | micro => simp [rStep, h3, h1, h2, h4, h5, recStep]
      | disconnect => simp [rStep, h1, h2, h3, h4, h5, recStep]
      | connect => simp [rStep, h1, h2, h3, h4, h5, recStep]
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
    have := before_hydration' R stops pre _ hp k1 k2 k4 k5 k6
    simp only [List.foldl_cons]
    rw [k3] at this
    exact this

theorem before_hydration (R : RElem V) (stops : V → Bool) (pre : List RStep) (h : NoHydrate pre) :
    (rRun R stops pre).hydrated = false ∧ (rRun R stops pre).attrs = R.replayed ∧
      (rRun R stops pre).recd = lastRec R pre ∧ (rRun R stops pre).micro = [] ∧
      (rRun R stops pre).handled = [] ∧ (rRun R stops pre).calls = [] :=
  before_hydration' R stops pre (rInit R) h rfl rfl rfl rfl rfl

/-- After hydration, every queued microtask of the replay either is still queued or has run
    (whether or not it dispatched its event again), nothing is recorded and no recording attribute is
    present. -/
theorem after_hydration (R : RElem V) (stops : V → Bool) :
    ∀ (post : List RStep) (st : RSt V), st.hydrated = true → st.attrs = [] → st.recd = none →
      (post.foldl (rStep R stops) st).hydrated = true ∧ (post.foldl (rStep R stops) st).attrs = [] ∧
      (post.foldl (rStep R stops) st).recd = none ∧
      ∃ out, (post.foldl (rStep R stops) st).handled = st.handled ++ out ∧
        out.map (·.1) ++ (post.foldl (rStep R stops) st).micro = st.micro
  | [], st, h1, h2, h3 => ⟨h1, h2, h3, [], by simp, by simp⟩
  | s :: post, st, h1, h2, h3 => by
    have key : (rStep R stops st s).hydrated = true ∧ (rStep R stops st s).attrs = [] ∧
        (rStep R stops st s).recd = none ∧ ∃ o, (rStep R stops st s).handled = st.handled ++ o ∧
          o.map (·.1) ++ (rStep R stops st s).micro = st.micro := by
      cases s with
      | fire id t => refine ⟨?_, ?_, ?_, [], ?_, ?_⟩ <;> simp [rStep, h1, h2, h3]
      | hydrate => refine ⟨?_, ?_, ?_, [], ?_, ?_⟩ <;> simp [rStep, h1, h2, h3]
      | micro =>
        simp only [rStep]
        cases hm : st.micro with
        | nil => exact ⟨h1, h2, h3, [], by simp, by simp [hm]⟩
        | cons x q =>
          obtain ⟨id, t⟩ := x
          simp only
          split
          · exact ⟨h1, h2, h3, [((id, t), true)], rfl, rfl⟩
          · exact ⟨h1, h2, h3, [((id, t), false)], rfl, rfl⟩
      | disconnect => exact ⟨h1, h2, h3, [], by simp [rStep], by simp [rStep]⟩
      | connect => exact ⟨h1, h2, h3, [], by simp [rStep], by simp [rStep]⟩
    obtain ⟨k1, k2, k3, o, ko1, ko2⟩ := key
    obtain ⟨r1, r2, r3, out, ro1, ro2⟩ := after_hydration R stops post _ k1 k2 k3
    simp only [List.foldl_cons]
    refine ⟨r1, r2, r3, o ++ out, by rw [ro1, ko1, List.append_assoc], ?_⟩
    rw [← ko2, List.map_append, List.append_assoc, ro2]

/-- **Only the most recent event is dispatched again** (event.replay.dispatch,
    event.replay.most-recent): for every run made of steps `pre` without hydration, the hydration,
    and any steps `post` (events fired after hydration, microtasks, removals and insertions of the
    element), the microtasks of the replay that have run, followed by those still queued, carry
    exactly the most recent event of a replayed type fired before hydration, if there is one, and
    nothing otherwise. So at most one event is dispatched again, and it is that one. -/
theorem replay_most_recent (R : RElem V) (stops : V → Bool) (pre post : List RStep)
    (h : NoHydrate pre) :
    (rRun R stops (pre ++ RStep.hydrate :: post)).handled.map (·.1) ++
        (rRun R stops (pre ++ RStep.hydrate :: post)).micro = (lastRec R pre).toList := by
  obtain ⟨h1, _, h3, h4, h5, _⟩ := before_hydration R stops pre h
  simp only [rRun, List.foldl_append, List.foldl_cons] at *
  obtain ⟨_, _, _, out, ho1, ho2⟩ := after_hydration R stops post
    (rStep R stops (pre.foldl (rStep R stops) (rInit R)) .hydrate)
    (by simp [rStep, h1]) (by simp [rStep, h1]) (by simp [rStep, h1])
  rw [ho1]
  simp only [rStep, h1, Bool.false_eq_true, ite_false, h5, h4, h3, List.nil_append] at ho2 ⊢
  exact ho2

/-- The events dispatched again are among the microtasks that have run. -/
theorem replays_sublist (st : RSt V) : st.replays.Sublist (st.handled.map (·.1)) := by
  unfold RSt.replays
  induction st.handled with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases b
    · simpa using ih.cons a
    · simpa using ih.cons_cons a

/-- **At most the most recent event is dispatched again** (event.replay.most-recent). -/
theorem replays_last (R : RElem V) (stops : V → Bool) (pre post : List RStep) (h : NoHydrate pre) :
    (rRun R stops (pre ++ RStep.hydrate :: post)).replays.Sublist (lastRec R pre).toList := by
  rw [← replay_most_recent R stops pre post h]
  exact (replays_sublist _).trans (List.sublist_append_left _ _)

/-- **A disconnected element is not dispatched again** (event.replay.disconnected): a microtask of
    the replay that runs while the element is not connected dispatches nothing and calls no
    handler; one that runs while it is connected dispatches the event once and calls the handlers
    that a dispatch of it calls. -/
theorem replay_disconnected (R : RElem V) (stops : V → Bool) (st : RSt V) (e : Nat × String)
    (q : List (Nat × String)) (hm : st.micro = e :: q) :
    (st.connected = false → (rStep R stops st .micro).replays = st.replays ∧
      (rStep R stops st .micro).calls = st.calls ∧ (rStep R stops st .micro).micro = q) ∧
    (st.connected = true → (rStep R stops st .micro).replays = st.replays ++ [e] ∧
      (rStep R stops st .micro).calls = st.calls ++ (elemCalls R stops e.2).map (e.1, ·)) := by
  obtain ⟨id, t⟩ := e
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp [rStep, hm, hc, RSt.replays, List.filterMap_append]

/-- **No recording attribute after hydration** (event.replay.attributes-removed,
    event.replay.server): in every run, the recording attributes are those of the replayed types
    until the hydration and none after it. -/
theorem no_attrs_after_hydration (R : RElem V) (stops : V → Bool) (steps : List RStep) :
    ((rRun R stops steps).hydrated = false ∧ (rRun R stops steps).attrs = R.replayed) ∨
      ((rRun R stops steps).hydrated = true ∧ (rRun R stops steps).attrs = []) := by
  have : ∀ (ss : List RStep) (st : RSt V),
      ((st.hydrated = false ∧ st.attrs = R.replayed) ∨ (st.hydrated = true ∧ st.attrs = [])) →
      (((ss.foldl (rStep R stops) st).hydrated = false ∧ (ss.foldl (rStep R stops) st).attrs = R.replayed) ∨
        ((ss.foldl (rStep R stops) st).hydrated = true ∧ (ss.foldl (rStep R stops) st).attrs = [])) := by
    intro ss
    induction ss with
    | nil => exact fun _ h => h
    | cons x ss ih =>
      intro st h
      apply ih
      cases x with
      | fire id t =>
        simp only [rStep]
        split
        · exact h
        · split <;> exact h
      | hydrate =>
        simp only [rStep]
        split
        · exact h
        · right; exact ⟨rfl, rfl⟩
      | micro =>
        simp only [rStep]
        split
        · exact h
        · split <;> exact h
      | disconnect => exact h
      | connect => exact h
  exact this steps _ (Or.inl ⟨rfl, rfl⟩)

/-! ## The dispatch on the element -/

/-- The handlers of the listeners of a node for an event type in a phase, in the order in which
    they were added (native and managed listeners; a delegation listener calls no handler on a
    one-node path). -/
def phaseHandlers (n : DNode V) (t : String) (cap : Bool) : List V :=
  n.listeners.filterMap fun l => match l with
    | .native t' c h => if t' == t && c == cap then some h else none
    | .managed t' c h => if t' == t && c == cap then some h else none
    | .root _ => none

theorem listeners_fold (n : DNode V) (t : String) (stops : V → Bool) (hs : ∀ h, stops h = false)
    (cap : Bool) : ∀ (ls : List (Lis V)) (st : DSt V), st.stop = false → st.stoppedAt = none →
      st.handledAt = none →
      (ls.foldl (invoke ⟨[n], t, stops⟩ 0 cap) st).log.map (·.h) = st.log.map (·.h) ++
        ls.filterMap (fun l => match l with
          | .native t' c h => if t' == t && c == cap then some h else none
          | .managed t' c h => if t' == t && c == cap then some h else none
          | .root _ => none) ∧
      (ls.foldl (invoke ⟨[n], t, stops⟩ 0 cap) st).stop = false ∧
      (ls.foldl (invoke ⟨[n], t, stops⟩ 0 cap) st).stoppedAt = none ∧
      (ls.foldl (invoke ⟨[n], t, stops⟩ 0 cap) st).handledAt = none
  | [], st, h1, h2, h3 => ⟨by simp, h1, h2, h3⟩
  | l :: ls, st, h1, h2, h3 => by
    -- DispatchDelegated with the target as boundary does nothing on a one-node path
    have hd : ddel ⟨[n], t, stops⟩ 0 st = st := by
      cases st
      simp only at h1 h2 h3
      subst h1 h2 h3
      simp [ddel, ddelGo, ddelEntry]
    have step : (invoke ⟨[n], t, stops⟩ 0 cap st l).log.map (·.h) = st.log.map (·.h) ++
          (match l with
            | .native t' c h => if t' == t && c == cap then some h else none
            | .managed t' c h => if t' == t && c == cap then some h else none
            | .root _ => none).toList ∧
        (invoke ⟨[n], t, stops⟩ 0 cap st l).stop = false ∧
        (invoke ⟨[n], t, stops⟩ 0 cap st l).stoppedAt = none ∧
        (invoke ⟨[n], t, stops⟩ 0 cap st l).handledAt = none := by
      cases l with
      | native t' c h =>
        simp only [invoke]
        split
        · simp [callH, h1, h2, h3, hs]
        · simp [h1, h2, h3]
      | managed t' c h =>
        simp only [invoke]
        split
        · rename_i hc
          have hc' : c = cap := by simp at hc; exact hc.2
          subst hc'
          cases c with
          | true => simp [managedCall, managedPre, callH, h1, h2, h3, hs]
          | false =>
            simp only [managedPre, Bool.false_eq_true, ite_false, hd, managedCall, h2]
            simp [callH, h1, h2, h3, hs]
        · simp [h1, h2, h3]
      | root t' =>
        simp only [invoke]
        split
        · simp [hd, h1, h2, h3]
        · simp [h1, h2, h3]
    obtain ⟨s1, s2, s3, s4⟩ := step
    obtain ⟨r1, r2, r3, r4⟩ := listeners_fold n t stops hs cap ls _ s2 s3 s4
    refine ⟨?_, r2, r3, r4⟩
    rw [List.foldl_cons, r1, s1, List.append_assoc]
    congr 1
    cases l with
    | native t' c h => by_cases hc : (t' = t ∧ c = cap) <;> simp [hc]
    | managed t' c h => by_cases hc : (t' = t ∧ c = cap) <;> simp [hc]
    | root t' => simp

/-- **A replay calls every listener of its type once** (event.replay.dispatch): when no handler
    stops propagation, the dispatch of an event of type `t` on the element calls the handlers of
    its capture listeners of `t`, then those of its other listeners of `t`, each once and in the
    order in which they were added: the managed listeners of its `onload` or `onerror` attribute
    and of its spread event handlers, and the native listeners that its actions added. -/
theorem replay_calls_listeners (R : RElem V) (stops : V → Bool) (hs : ∀ h, stops h = false)
    (t : String) :
    elemCalls R stops t = phaseHandlers R.node t true ++ phaseHandlers R.node t false := by
  unfold elemCalls domDispatch bubblePhase capturePhase bubbleNodes
  simp only [List.length_singleton, Bool.false_eq_true, ite_false]
  simp only [List.range_one, List.reverse_singleton, List.foldl_cons, List.foldl_nil]
  have hn : ((⟨[R.node], t, stops⟩ : DEnv V).path)[0]? = some R.node := rfl
  have c1 := listeners_fold R.node t stops hs true R.node.listeners DSt.init rfl rfl rfl
  have hinv1 : invokeNode ⟨[R.node], t, stops⟩ true DSt.init 0 =
      R.node.listeners.foldl (invoke ⟨[R.node], t, stops⟩ 0 true) DSt.init := by
    simp [invokeNode, DSt.init]
  rw [hinv1]
  have hinv2 : ∀ st : DSt V, st.stop = false → invokeNode ⟨[R.node], t, stops⟩ false st 0 =
      R.node.listeners.foldl (invoke ⟨[R.node], t, stops⟩ 0 false) st := by
    intro st hst; simp [invokeNode, hst]
  rw [hinv2 _ c1.2.1]
  have c2 := listeners_fold R.node t stops hs false R.node.listeners _ c1.2.1 c1.2.2.1 c1.2.2.2
  rw [c2.1, c1.1]
  simp [DSt.init, phaseHandlers]

end SvelteRender.BindEventsInt
