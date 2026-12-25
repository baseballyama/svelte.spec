/-
  Annex D.6 (SvelteRender), bindings and events, extended: the bindings that
  `SvelteRender/BindEventsBindings.lean` leaves abstract or out (chapters 11 and 16).

  * Read-only bindings driven by events (`ROBind`, `roRun`): the event tables of
    sec-bind-media-read-only, `bind:focused`, the size bindings of `svelte:window`, `bind:online`
    and the bindings of `svelte:document`; the value assigned at setup and after exactly the listed
    events (`ro_sets`), the element never written (`ro_not_written`), the end of the binding
    (`ro_destroy`), and the refinement of `rstep` (`ro_refines_rstep`). `buffered` assigns only
    changed ranges (`buffered_no_repeat`, `buffered_tracks`); dimension bindings (`dimRun`).
  * Two-way media bindings: `currentTime` (`ct_agree`, `ct_nan_no_write`), `paused` with rejected
    `play()` (`paused_agree`), `muted` (`muted_agree`), `volume` and `playbackRate` at setup
    (`volume_setup_agree`, `rate_setup_agree`).
  * `bind:scrollX` and `bind:scrollY` of `svelte:window` (`scrollStep`): no scroll at setup, nullish
    and unchanged values never scroll, and a change made when the window has been quiet for 500 ms
    scrolls (`scroll_write_quiet`), for every implementation whose busy period is at most 500 ms.
  * `bind:files` and `select multiple` as `TwoWay` bindings with their laws, and the checkbox group
    member whose bound value is falsy or whose `includes` throws (`memberEffectX`,
    `memberEffectX_ok`, `group_throws`).
  * The timing of bindings: assignments at setup (`setupA`, `setupA_keeps`, `setupA_sync`), the
    resynchronisation after a tick (`stepT`, `resync_needed`, `resync_tick`), deferred updates of a
    focused input (`fStep`, `focused_keeps_typed`, `focused_programmatic`).
  * Form reset (`resetRun`, `reset_canceled`, `reset_sync`).
  * `bind:group` in hydration (`hydrateGroup`, `hydrate_group_eq_mount`,
    `hydrate_group_user_input`, `hydrate_group_radio_same`).

  JavaScript is not formalized: values are of a type `V` with the oracle `BOracle` of
  `SvelteRender/BindEventsBindings.lean` and the further operations of `XOracle`; the facts of
  ECMA-262 that the proofs use are hypotheses. See spec/93-annex-d-formal/06-render.md,
  sec-annex-d-render-bindings-events-ext.
-/
import SvelteRender.BindEventsBindings

namespace SvelteRender.BindEventsExt

open SvelteRender.BindEvents

variable {V : Type}

/-! ## Read-only bindings driven by events -/

/-- An event dispatched on the bound element or object: its type and, for `focusout`, whether its
    `relatedTarget` is null (svelte-document.bind.active-element). -/
structure HEv where
  type : String
  relNull : Bool
  deriving DecidableEq, Repr

/-- A read-only binding (sec-bind-runtime-read-only): the events after which it reads the element
    again (the column "events" of sec-bind-targets-table and the tables of the binding clauses),
    the value it assigns for a value of the element property (`conv`: for example a time range
    array for a TimeRanges object, bind.media.time-ranges), whether it assigns when it is set
    up (bind.readonly.initial; the resize observer bindings do not, bind.dimensions.resize-observer),
    and whether its destruction removes its event listeners: the bindings set up with BindProperty
    (sec-bindproperty step 2, bind.property.readonly) add listeners that nothing removes, the others
    remove theirs (svelte-window.bind.teardown, svelte-document.bind.teardown). -/
structure ROBind (P V : Type) where
  listens : HEv → Bool
  conv : P → V
  initial : Bool
  removes : Bool

/-- A step of a program with a read-only binding: the host changes the element property to `p`
    and dispatches the event `ev` (or none), code assigns the bound value, or the binding is
    destroyed with its component (svelte-window.bind.teardown, svelte-document.bind.teardown,
    bind.dimensions.unobserve); the element may still receive events afterwards (a detached media
    element that goes on loading). -/
inductive ROStep (P V : Type) where
  | host (p : P) (ev : Option HEv)
  | assign (v : V)
  | destroy

/-- The state of a read-only binding: the bound value, the element property, the values the
    binding assigned in order (its [[Set]] calls), and whether it is still set up. -/
structure ROSt (P V : Type) where
  bound : V
  prop : P
  sets : List V
  alive : Bool

/-- The setup (sec-bind-runtime-read-only, bind.readonly.initial). -/
def roSetup {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) : ROSt P V :=
  if B.initial then ⟨B.conv p0, p0, [B.conv p0], true⟩ else ⟨v0, p0, [], true⟩

/-- One step (bind.runtime.update, bind.readonly.not-written): after a listened event the binding
    assigns the converted property; an assignment changes only the bound value. -/
def roStep {P : Type} (B : ROBind P V) (st : ROSt P V) : ROStep P V → ROSt P V
  | .host p (some e) =>
    if st.alive && B.listens e then ⟨B.conv p, p, st.sets ++ [B.conv p], true⟩ else { st with prop := p }
  | .host p none => { st with prop := p }
  | .assign v => { st with bound := v }
  | .destroy => if B.removes then { st with alive := false } else st

/-- A run from the setup. -/
def roRun {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) (steps : List (ROStep P V)) : ROSt P V :=
  steps.foldl (roStep B) (roSetup B p0 v0)

/-- The values that the steps make the binding assign while it is alive: one per listened event. -/
def roFired {P : Type} (B : ROBind P V) : Bool → List (ROStep P V) → List V
  | _, [] => []
  | alive, .host p (some e) :: ss =>
    (if alive && B.listens e then [B.conv p] else []) ++ roFired B alive ss
  | alive, .host _ none :: ss => roFired B alive ss
  | alive, .assign _ :: ss => roFired B alive ss
  | alive, .destroy :: ss => roFired B (alive && !B.removes) ss

theorem roStep_fold {P : Type} (B : ROBind P V) :
    ∀ (ss : List (ROStep P V)) (st : ROSt P V),
      (ss.foldl (roStep B) st).sets = st.sets ++ roFired B st.alive ss
  | [], st => by simp [roFired]
  | s :: ss, st => by
    cases s with
    | host p ev =>
      cases ev with
      | none => simp only [List.foldl_cons, roStep, roFired]; exact roStep_fold B ss _
      | some e =>
        simp only [List.foldl_cons, roStep, roFired]
        split
        · rename_i h
          rw [roStep_fold B ss _]
          simp only [Bool.and_eq_true] at h
          simp [h.1]
        · rename_i h
          rw [roStep_fold B ss _]
          simp only [Bool.and_eq_true, not_and] at h
          cases ha : st.alive <;> cases hl : B.listens e <;> simp_all
    | assign v => simp only [List.foldl_cons, roStep, roFired]; exact roStep_fold B ss _
    | destroy =>
      simp only [List.foldl_cons, roStep, roFired]
      rw [roStep_fold B ss _]
      cases B.removes <;> simp

/-- **The event table** (bind.readonly.initial, bind.media.readonly-initial, bind.media.event-table,
    bind.property.readonly, bind.focused, svelte-window.bind.inner-width,
    svelte-document.bind.active-element): the values a read-only binding assigns are the converted
    property at setup (for the bindings that assign then) and after each listened event, and only
    then, until it is destroyed. -/
theorem ro_sets {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) (steps : List (ROStep P V)) :
    (roRun B p0 v0 steps).sets = (if B.initial then [B.conv p0] else []) ++ roFired B true steps := by
  unfold roRun roSetup
  rw [roStep_fold]
  split <;> rfl

/-- The last property that the host gave the element. -/
def lastProp {P : Type} (p0 : P) : List (ROStep P V) → P
  | [] => p0
  | .host p _ :: ss => lastProp p ss
  | _ :: ss => lastProp p0 ss

/-- **Assignments never write the element** (bind.readonly.not-written, svelte-window.bind.readonly,
    svelte-document.bind.readonly): after any run, the element property is the last one the host
    gave it. -/
theorem ro_not_written {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) (steps : List (ROStep P V)) :
    (roRun B p0 v0 steps).prop = lastProp p0 steps := by
  unfold roRun
  have : ∀ (ss : List (ROStep P V)) (st : ROSt P V), (ss.foldl (roStep B) st).prop = lastProp st.prop ss := by
    intro ss
    induction ss with
    | nil => intro st; rfl
    | cons s ss ih =>
      intro st
      cases s with
      | host p ev =>
        simp only [List.foldl_cons, lastProp]
        rw [ih]
        cases ev with
        | none => rfl
        | some e => simp only [roStep]; split <;> rfl
      | assign v => simp only [List.foldl_cons, lastProp]; rw [ih]; rfl
      | destroy => simp only [List.foldl_cons, lastProp]; rw [ih]; simp only [roStep]; split <;> rfl
  rw [this]
  unfold roSetup; split <;> rfl

/-- **The binding ends with its component** (svelte-window.bind.teardown,
    svelte-document.bind.teardown, bind.dimensions.unobserve): after the `destroy` of a binding that
    removes its listeners, no event assigns. -/
theorem ro_destroy {P : Type} (B : ROBind P V) (hr : B.removes = true) (alive : Bool)
    (ss : List (ROStep P V)) : roFired B alive (.destroy :: ss) = [] := by
  have : ∀ ss : List (ROStep P V), roFired B false ss = [] := by
    intro ss
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      cases s with
      | host p ev => cases ev <;> simp [roFired, ih]
      | assign v => simp [roFired, ih]
      | destroy => simp [roFired, ih]
  simp [roFired, hr, this]

/-- **A BindProperty binding outlives its component** (sec-bindproperty step 2,
    bind.property.readonly): its listeners are never removed, so `destroy` changes nothing and an
    event that the detached element receives afterwards still assigns. -/
theorem ro_destroy_kept {P : Type} (B : ROBind P V) (hr : B.removes = false) (alive : Bool)
    (ss : List (ROStep P V)) : roFired B alive (.destroy :: ss) = roFired B alive ss := by
  simp [roFired, hr]

/-- **Tracking** (bind.runtime.update): after a listened event while the binding is alive, the bound
    value is the converted property. -/
theorem ro_tracks {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) (pre : List (ROStep P V)) (p : P)
    (e : HEv) (hl : B.listens e = true) (ha : (roRun B p0 v0 pre).alive = true) :
    (roRun B p0 v0 (pre ++ [.host p (some e)])).bound = B.conv p := by
  unfold roRun at *
  rw [List.foldl_append]
  simp [roStep, ha, hl]

/-- The abstract steps of `rstep` (SvelteRender/BindEventsBindings.lean) that a step of a binding
    whose conversion is the identity is: a listened event, a silent change, an assignment. -/
def toRStep {P : Type} (B : ROBind P P) : ROStep P P → Option (RStep P)
  | .host p (some e) => some (if B.listens e then .event p else .silent p)
  | .host p none => some (.silent p)
  | .assign v => some (.assign v)
  | .destroy => none

/-- **Refinement of the abstract read-only binding**: for a binding without conversion that assigns
    at setup, a run without `destroy` gives the bound value and the element property of `rstep`
    (`readOnly_tracks`) on the corresponding abstract steps, with the event table deciding which
    host changes are events. -/
theorem ro_refines_rstep {P : Type} (B : ROBind P P) (hc : ∀ p, B.conv p = p) (hi : B.initial = true)
    (p0 v0 : P) (steps : List (ROStep P P)) (hd : ∀ s ∈ steps, s ≠ .destroy) :
    ((roRun B p0 v0 steps).bound, (roRun B p0 v0 steps).prop) =
      (steps.filterMap (toRStep B)).foldl rstep (p0, p0) := by
  unfold roRun roSetup
  simp only [hi, ite_true, hc]
  have : ∀ (ss : List (ROStep P P)) (st : ROSt P P), st.alive = true → (∀ s ∈ ss, s ≠ .destroy) →
      ((ss.foldl (roStep B) st).bound, (ss.foldl (roStep B) st).prop) =
        (ss.filterMap (toRStep B)).foldl rstep (st.bound, st.prop) := by
    intro ss
    induction ss with
    | nil => intro st _ _; rfl
    | cons s ss ih =>
      intro st ha hd
      have hd' : ∀ s ∈ ss, s ≠ .destroy := fun s h => hd s (List.mem_cons_of_mem _ h)
      cases s with
      | host p ev =>
        cases ev with
        | none =>
          simp only [List.foldl_cons, List.filterMap_cons, toRStep]
          exact ih _ (by simp [roStep, ha]) hd'
        | some e =>
          simp only [List.foldl_cons, List.filterMap_cons, toRStep]
          cases hl : B.listens e
          · simp only [roStep, ha, hl, Bool.and_false, Bool.false_eq_true, ite_false]
            exact ih _ rfl hd'
          · simp only [roStep, ha, hl, Bool.and_self, ite_true, hc]
            exact ih _ rfl hd'
      | assign v =>
        simp only [List.foldl_cons, List.filterMap_cons, toRStep]
        exact ih _ ha hd'
      | destroy => exact absurd rfl (hd _ (List.mem_cons_self ..))
  exact this steps _ rfl hd

/-- An event of a type, with a non-null `relatedTarget`. -/
def ev (t : String) : HEv := ⟨t, false⟩

/-- The event table of the read-only bindings (sec-bind-media-read-only, bind.natural-size,
    bind.focused, svelte-window.bind.inner-width, svelte-window.bind.device-pixel-ratio,
    svelte-window.bind.online, svelte-document.bind.active-element,
    svelte-document.bind.fullscreen-element, svelte-document.bind.pointer-lock-element,
    svelte-document.bind.visibility-state): the events after which the binding of each name reads
    again; `activeElement` reads after `focusin` and after a `focusout` whose `relatedTarget` is
    null. -/
def roEvents (name : String) (e : HEv) : Bool :=
  match name with
  | "duration" => e.type == "durationchange"
  | "buffered" => [ "loadedmetadata", "progress", "timeupdate", "seeking"].contains e.type
  | "seekable" => e.type == "loadedmetadata"
  | "played" => e.type == "timeupdate"
  | "seeking" => e.type == "seeking" || e.type == "seeked"
  | "ended" => e.type == "timeupdate" || e.type == "ended"
  | "readyState" => ["loadedmetadata", "loadeddata", "canplay", "canplaythrough", "playing",
      "waiting", "emptied"].contains e.type
  | "videoWidth" | "videoHeight" => e.type == "resize"
  | "naturalWidth" | "naturalHeight" => e.type == "load"
  | "focused" => e.type == "focus" || e.type == "blur"
  | "innerWidth" | "innerHeight" | "outerWidth" | "outerHeight" | "devicePixelRatio" => e.type == "resize"
  | "online" => e.type == "online" || e.type == "offline"
  | "activeElement" => e.type == "focusin" || (e.type == "focusout" && e.relNull)
  | "fullscreenElement" => e.type == "fullscreenchange"
  | "pointerLockElement" => e.type == "pointerlockchange"
  | "visibilityState" => e.type == "visibilitychange"
  | _ => false

/-- The read-only bindings set up with BindProperty (bind.property.readonly), whose listeners are
    never removed (sec-bindproperty step 2). -/
def bindPropertyNames : List String :=
  ["naturalWidth", "naturalHeight", "videoWidth", "videoHeight", "duration"]

/-- The read-only binding of a name of the event table, with the identity as conversion; it removes
    its listeners unless it is set up with BindProperty. -/
def roByName {P : Type} (name : String) : ROBind P P :=
  ⟨roEvents name, id, true, !(bindPropertyNames.contains name)⟩

/-! ### buffered -/

/-- `bind:buffered` (sec-bind-media-read-only): after a listened event, the time range array is
    assigned only if it differs from the last assigned array. The state is the bound value, the
    last assigned ranges, and the assigned values in order. -/
def bufStep {R : Type} [DecidableEq R] (st : R × R × List R) : (R × Bool) → R × R × List R
  | (r, true) => if r = st.2.1 then st else (r, r, st.2.2 ++ [r])
  | (_, false) => st

/-- No two consecutive assignments of `buffered` assign the same ranges. -/
def NoRepeat {R : Type} : List R → Prop
  | a :: b :: l => a ≠ b ∧ NoRepeat (b :: l)
  | _ => True

/-- **`buffered` assigns only changed ranges** (bind.media.time-ranges, media-buffered-unchanged):
    from the setup, which assigns the initial ranges, two consecutive assigned arrays always
    differ. -/
theorem buffered_no_repeat {R : Type} [DecidableEq R] (r0 : R) (evs : List (R × Bool)) :
    NoRepeat (evs.foldl bufStep (r0, r0, [r0])).2.2 ∧
      ((evs.foldl bufStep (r0, r0, [r0])).2.2.getLast? = some (evs.foldl bufStep (r0, r0, [r0])).2.1) := by
  have : ∀ (evs : List (R × Bool)) (st : R × R × List R), NoRepeat st.2.2 → st.2.2.getLast? = some st.2.1 →
      NoRepeat (evs.foldl bufStep st).2.2 ∧
        (evs.foldl bufStep st).2.2.getLast? = some (evs.foldl bufStep st).2.1 := by
    intro evs
    induction evs with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons e evs ih =>
      intro st h1 h2
      obtain ⟨r, b⟩ := e
      cases b with
      | false => exact ih st h1 h2
      | true =>
        simp only [List.foldl_cons, bufStep]
        split
        · exact ih st h1 h2
        · rename_i hne
          apply ih
          · obtain ⟨b0, last, l⟩ := st
            simp only at h1 h2 hne ⊢
            -- appending a value different from the last one keeps NoRepeat
            have key : ∀ (l : List R) (x : R), NoRepeat l → l.getLast? = some last → x ≠ last →
                NoRepeat (l ++ [x]) := by
              intro l
              induction l with
              | nil => intro x _ _ _; trivial
              | cons a l ih2 =>
                intro x hn hl hx
                cases l with
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hl
                  subst hl
                  exact ⟨fun h => hx h.symm, trivial⟩
                | cons b l =>
                  exact ⟨hn.1, ih2 x hn.2 (by simpa using hl) hx⟩
            exact key l r h1 h2 hne
          · simp
  exact this evs _ trivial rfl

/-- **`buffered` tracks the ranges** (bind.media.event-table, bind.media.time-ranges): after a
    listened event, the last assigned ranges are the element's. -/
theorem buffered_tracks {R : Type} [DecidableEq R] (st : R × R × List R) (r : R) :
    (bufStep st (r, true)).2.1 = r := by
  simp only [bufStep]; split <;> simp_all

/-! ### Dimension bindings -/

/-- A step of a dimension binding (sec-bind-dimensions): the element's size changes without a
    report (`resize`), a resize observer with the box option `box` reports the element with an
    entry value (`report`), or the binding is destroyed. -/
inductive DimStep (P : Type) where
  | resize (p : P)
  | report (box : String) (entry : P)
  | destroy

/-- The values a dimension binding assigns (bind.dimensions.element-size,
    bind.dimensions.resize-observer, bind.dimensions.unobserve): an element-size binding
    (`fromEntry = false`) assigns the element's property after insertion and at every report of the
    `border-box` observer, reading the element, not the entry; a resize observer binding assigns
    the entry's property at every report of its box, and nothing before; nothing after the
    destruction. -/
def dimRun {P : Type} (fromEntry : Bool) (box : String) (p0 : P) : List (DimStep P) → P → Bool → List P
  | [], _, _ => []
  | .resize p :: ss, _, alive => dimRun fromEntry box p0 ss p alive
  | .report b e :: ss, cur, alive =>
    (if alive && b == box then [if fromEntry then e else cur] else []) ++ dimRun fromEntry box p0 ss cur alive
  | .destroy :: ss, cur, _ => dimRun fromEntry box p0 ss cur false

/-- The assignments of a dimension binding from its setup. -/
def dimSets {P : Type} (fromEntry : Bool) (box : String) (p0 : P) (ss : List (DimStep P)) : List P :=
  (if fromEntry then [] else [p0]) ++ dimRun fromEntry box p0 ss p0 true

/-- **Resize observer bindings assign nothing before the first report**
    (bind.dimensions.resize-observer): without a report of their box, they assign nothing. -/
theorem rect_none_before_report {P : Type} (box : String) (p0 : P) (ss : List (DimStep P))
    (h : ∀ s ∈ ss, ∀ e, s ≠ .report box e) : dimSets true box p0 ss = [] := by
  unfold dimSets
  simp only [ite_true, List.nil_append]
  have : ∀ (ss : List (DimStep P)) cur alive, (∀ s ∈ ss, ∀ e, s ≠ .report box e) →
      dimRun true box p0 ss cur alive = [] := by
    intro ss
    induction ss with
    | nil => intro _ _ _; rfl
    | cons s ss ih =>
      intro cur alive h
      have h' := fun s hs => h s (List.mem_cons_of_mem _ hs)
      cases s with
      | resize p => exact ih _ _ h'
      | report b e =>
        simp only [dimRun]
        have hb : (b == box) = false := by
          cases hb : b == box
          · rfl
          · simp only [beq_iff_eq] at hb; subst hb
            exact absurd rfl (h _ (List.mem_cons_self ..) e)
        simp [hb, ih _ _ h']
      | destroy => exact ih _ _ h'
  exact this ss p0 true h

/-- **Element-size bindings read the element** (bind.dimensions.element-size): every value they
    assign is a size the element had, never an entry's value. -/
theorem size_reads_element {P : Type} (box : String) (p0 : P) (ss : List (DimStep P)) :
    ∀ x ∈ dimSets false box p0 ss, x = p0 ∨ ∃ s ∈ ss, s = .resize x := by
  unfold dimSets
  simp only [Bool.false_eq_true, ite_false, List.singleton_append, List.mem_cons]
  have : ∀ (ss : List (DimStep P)) cur alive,
      ∀ x ∈ dimRun false box p0 ss cur alive, x = cur ∨ ∃ s ∈ ss, s = .resize x := by
    intro ss
    induction ss with
    | nil => intro _ _ x hx; simp [dimRun] at hx
    | cons s ss ih =>
      intro cur alive x hx
      cases s with
      | resize p =>
        rcases ih p alive x hx with h | ⟨s, hs, rfl⟩
        · exact Or.inr ⟨_, List.mem_cons_self .., by rw [h]⟩
        · exact Or.inr ⟨_, List.mem_cons_of_mem _ hs, rfl⟩
      | report b e =>
        simp only [dimRun, Bool.false_eq_true, ite_false, List.mem_append] at hx
        rcases hx with hx | hx
        · split at hx
          · simp at hx; exact Or.inl hx
          · simp at hx
        · rcases ih cur alive x hx with h | ⟨s, hs, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨_, List.mem_cons_of_mem _ hs, rfl⟩
      | destroy =>
        rcases ih cur false x hx with h | ⟨s, hs, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨_, List.mem_cons_of_mem _ hs, rfl⟩
  intro x hx
  rcases hx with h | h
  · exact Or.inl h
  · exact this ss p0 true x h


/-! ## Two-way media bindings -/

/-- The numbers of the media bindings: ToNumber of a bound value (`none` for NaN), a Number value,
    and IsStrictlyEqual of two Numbers that are not NaN (`eqN`, the comparison "differs" of
    sec-bind-media-two-way, which the reference implementation makes with `!==`; it identifies 0
    and -0). ECMAScript is not formalized: the laws used (ToNumber of a Number is itself; `eqN` is
    an equivalence on Numbers that are not NaN) are hypotheses. -/
structure NOracle (V N : Type) where
  toNum : V → Option N
  ofNum : N → V
  eqN : N → N → Bool

/-- Whether a number is IsStrictlyEqual to the last value read or written, if any. -/
def lastEq {N : Type} (O : NOracle V N) (n : N) : Option N → Bool
  | some l => O.eqN n l
  | none => false

/-- The state of `bind:currentTime` (bind.media.current-time): the bound value, the currentTime
    property, the last value read or written by the binding, and the values the binding wrote to
    the property. -/
structure CtSt (V N : Type) where
  bound : V
  time : N
  last : Option N
  writes : List N

/-- The binding effect of `bind:currentTime` (bind.media.current-time): it writes ToNumber of the
    bound value when it is not NaN and differs from the last value read or written. -/
def ctEffect {N : Type} (O : NOracle V N) (st : CtSt V N) : CtSt V N :=
  match O.toNum st.bound with
  | some n => if lastEq O n st.last then st else { st with time := n, last := some n, writes := st.writes ++ [n] }
  | none => st

/-- A step of `bind:currentTime`: an assignment followed by the binding effect, or a `timeupdate`
    event or an animation frame that reads the property `t` (assigning it when it differs from the
    last value), followed by the binding effect of the next flush. -/
inductive CtStep (V N : Type) where
  | assign (v : V)
  | time (t : N)

/-- One step of `bind:currentTime` (bind.media.current-time). -/
def ctStep {N : Type} (O : NOracle V N) (st : CtSt V N) : CtStep V N → CtSt V N
  | .assign v => ctEffect O { st with bound := v }
  | .time t =>
    let st1 := { st with time := t }
    ctEffect O (if lastEq O t st.last then st1 else { st1 with bound := O.ofNum t, last := some t })

/-- The invariant of `bind:currentTime`: the last value is IsStrictlyEqual to the property, and
    ToNumber of the bound value is NaN or IsStrictlyEqual to the last value. -/
def CtInv {N : Type} (O : NOracle V N) (st : CtSt V N) : Prop :=
  (∀ l, st.last = some l → O.eqN l st.time = true) ∧
    (∀ n, O.toNum st.bound = some n → lastEq O n st.last = true)

theorem ctStep_inv {N : Type} (O : NOracle V N) (hN : ∀ n, O.toNum (O.ofNum n) = some n)
    (hR : ∀ n, O.eqN n n = true) (hS : ∀ a b, O.eqN a b = O.eqN b a)
    (st : CtSt V N) (s : CtStep V N) (h : CtInv O st) : CtInv O (ctStep O st s) := by
  obtain ⟨h1, h2⟩ := h
  cases s with
  | assign v =>
    simp only [ctStep, ctEffect]
    cases hv : O.toNum v with
    | none => exact ⟨h1, fun n hn => by simp at hn; rw [hv] at hn; cases hn⟩
    | some n =>
      simp only
      split
      · rename_i he
        exact ⟨h1, fun m hm => by simp only at hm; rw [hv] at hm; cases hm; exact he⟩
      · refine ⟨fun l hl => ?_, fun m hm => ?_⟩
        · simp only at hl; cases hl; exact hR n
        · simp only at hm; rw [hv] at hm; cases hm; simp [lastEq, hR]
  | time t =>
    simp only [ctStep]
    split
    · rename_i ht
      have h1' : ∀ l, st.last = some l → O.eqN l t = true := by
        intro l hl; rw [hl] at ht; simp only [lastEq] at ht; rw [hS]; exact ht
      simp only [ctEffect]
      cases hb : O.toNum st.bound with
      | none => exact ⟨h1', fun n hn => by rw [hb] at hn; cases hn⟩
      | some n =>
        simp only [h2 n hb, ite_true]
        exact ⟨h1', h2⟩
    · simp only [ctEffect, hN, lastEq, hR, ite_true]
      exact ⟨fun l hl => by cases hl; exact hR t, fun n hn => by
        rw [hN] at hn; cases hn; simp [lastEq, hR]⟩

/-- **currentTime: no echo, and assignments are shown** (bind.media.current-time): from every
    state that satisfies the invariant (which every step keeps, `ctStep_inv`), a `timeupdate` or
    an animation frame writes nothing to the property, and after an assignment of a value whose
    ToNumber is not NaN, the property is IsStrictlyEqual to that number (a number that does not
    differ from the last value, such as -0 after 0, is not written). -/
theorem ct_agree {N : Type} (O : NOracle V N) (hN : ∀ n, O.toNum (O.ofNum n) = some n)
    (hR : ∀ n, O.eqN n n = true) (hS : ∀ a b, O.eqN a b = O.eqN b a)
    (hT : ∀ a b c, O.eqN a b = true → O.eqN b c = true → O.eqN a c = true)
    (st : CtSt V N) (h : CtInv O st) :
    (∀ t, (ctStep O st (.time t)).writes = st.writes) ∧
      (∀ v n, O.toNum v = some n → O.eqN (ctStep O st (.assign v)).time n = true) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t => ?_, fun v n hv => ?_⟩
  · simp only [ctStep]
    split
    · simp only [ctEffect]
      cases hb : O.toNum st.bound with
      | none => rfl
      | some n => simp [h2 n hb]
    · simp [ctEffect, hN, lastEq, hR]
  · simp only [ctStep, ctEffect, hv]
    split
    · rename_i he
      cases hl : st.last with
      | none => rw [hl] at he; simp [lastEq] at he
      | some l =>
        rw [hl] at he
        simp only [lastEq] at he
        rw [hS]; exact hT n l st.time he (h1 l hl)
    · exact hR n

/-- **currentTime: NaN is not written** (bind.media.current-time, media-not-a-number): an assignment
    of a value whose ToNumber is NaN does not write the property. -/
theorem ct_nan_no_write {N : Type} (O : NOracle V N) (st : CtSt V N) (v : V)
    (hv : O.toNum v = none) : (ctStep O st (.assign v)).writes = st.writes ∧
      (ctStep O st (.assign v)).time = st.time := by
  simp [ctStep, ctEffect, hv]

/-- The state of `bind:paused` (bind.media.paused): the bound value, the paused property and the
    last value known to the binding (read from the element, or written by its effect). -/
structure PausedSt (V : Type) where
  bound : V
  paused : Bool
  last : Bool

/-- A step of `bind:paused`: an assignment, after which the effect calls `pause()` or `play()` when
    ToBoolean of the bound value differs from the property (`play()` either succeeds or its promise
    rejects, which assigns `true`); or a `play`, `pause` or `canplay` event with the property `p`,
    which assigns it when it differs from the last known value. -/
inductive PausedStep (V : Type) where
  | assign (v : V) (rejects : Bool)
  | event (p : Bool)

def pausedEffect (O : BOracle V) (st : PausedSt V) (rejects : Bool) : PausedSt V :=
  let want := O.toBool st.bound
  if want == st.paused then { st with last := want } else
  if want then { st with paused := true, last := true }
  else if rejects then { st with bound := O.bool true, paused := true, last := true }
  else { st with paused := false, last := false }

def pausedStep (O : BOracle V) (st : PausedSt V) : PausedStep V → PausedSt V
  | .assign v rej => pausedEffect O { st with bound := v } rej
  | .event p => if p == st.last then { st with paused := p } else { st with paused := p, bound := O.bool p, last := p }

/-- The setup of `bind:paused`: a nullish bound value is assigned the property; then the effect. -/
def pausedSetup (O : BOracle V) (v : V) (p : Bool) (rejects : Bool) : PausedSt V :=
  pausedEffect O (if O.nullish v then ⟨O.bool p, p, p⟩ else ⟨v, p, p⟩) rejects

/-- The invariant of `bind:paused`: the bound value, the property and the last known value agree. -/
def PausedInv (O : BOracle V) (st : PausedSt V) : Prop := O.toBool st.bound = st.paused ∧ st.last = st.paused

/-- **paused: the element and the bound value agree** (bind.media.paused, media-paused,
    media-paused-play-rejected): after the setup and after every step, whatever the assignments,
    events and rejections of `play()`, ToBoolean of the bound value is the paused property. -/
theorem paused_agree (O : BOracle V) (L : BLaws O) (v : V) (p rej : Bool)
    (steps : List (PausedStep V)) :
    PausedInv O (steps.foldl (pausedStep O) (pausedSetup O v p rej)) := by
  have he : ∀ st r, PausedInv O (pausedEffect O st r) := by
    intro st r
    simp only [pausedEffect]
    split
    · rename_i h; simp only [beq_iff_eq] at h; exact ⟨h, h⟩
    · split
      · rename_i h1 h2; exact ⟨h2, rfl⟩
      · split
        · exact ⟨L.toBool_bool true, rfl⟩
        · rename_i h1 h2 h3; simp only [Bool.not_eq_true] at h2; exact ⟨h2, rfl⟩
  have : ∀ (ss : List (PausedStep V)) st, PausedInv O st → PausedInv O (ss.foldl (pausedStep O) st) := by
    intro ss
    induction ss with
    | nil => intro st h; exact h
    | cons s ss ih =>
      intro st h
      apply ih
      cases s with
      | assign v r => exact he _ r
      | event q =>
        simp only [pausedStep]
        split
        · rename_i hq; simp only [beq_iff_eq] at hq
          exact ⟨by rw [h.1, ← h.2, hq], hq.symm⟩
        · exact ⟨L.toBool_bool q, rfl⟩
  exact this steps _ (he _ rej)


/-- The setup of `bind:volume` (bind.media.volume): a nullish bound value is assigned the volume
    property; then the binding effect sets the property to ToNumber of the bound value when it is
    not NaN. The result is the bound value and the property. -/
def volumeSetup {N : Type} (O : BOracle V) (NO : NOracle V N) (v : V) (vol : N) : V × N :=
  let b := if O.nullish v then NO.ofNum vol else v
  (b, (NO.toNum b).getD vol)

/-- **volume at setup** (bind.media.volume): a nullish bound value takes the property, and a bound
    value whose ToNumber is not NaN is written to it; either way they agree. -/
theorem volume_setup_agree {N : Type} (O : BOracle V) (NO : NOracle V N)
    (hN : ∀ n, NO.toNum (NO.ofNum n) = some n) (v : V) (vol : N)
    (hv : O.nullish v = true ∨ NO.toNum v ≠ none) :
    NO.toNum (volumeSetup O NO v vol).1 = some (volumeSetup O NO v vol).2 := by
  simp only [volumeSetup]
  split
  · simp [hN]
  · rename_i hn
    rcases hv with hv | hv
    · exact absurd hv hn
    · obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp hv
      simp [hn']

/-- The setup of `bind:playbackRate` (bind.media.playback-rate): the first effect writes ToNumber
    of the bound value when it is not NaN; the second one then assigns the property. -/
def rateSetup {N : Type} (NO : NOracle V N) (v : V) (rate : N) : V × N :=
  let r := (NO.toNum v).getD rate
  (NO.ofNum r, r)

/-- **playbackRate at setup** (bind.media.playback-rate): whatever the bound value, after the setup
    ToNumber of the bound value is the rate of the element (a NaN bound value is replaced by the
    element's rate by the second effect), and a bound value that is a number is that rate. -/
theorem rate_setup_agree {N : Type} (NO : NOracle V N) (hN : ∀ n, NO.toNum (NO.ofNum n) = some n)
    (v : V) (rate : N) :
    NO.toNum (rateSetup NO v rate).1 = some (rateSetup NO v rate).2 ∧
      ∀ n, NO.toNum v = some n → (rateSetup NO v rate).2 = n := by
  refine ⟨by simp [rateSetup, hN], fun n hn => ?_⟩
  simp [rateSetup, hn]

/-! ### bind:muted -/

/-- The state of `bind:muted` (bind.media.muted): the bound value and the muted property. -/
structure MutedSt (V : Type) where
  bound : V
  muted : Bool

/-- A step of `bind:muted`: an assignment of the bound value, after which the binding effect runs
    if the value changed (it is not IsStrictlyEqual to the old one, state.equality.strict) and sets
    the muted property to ToBoolean of it if they differ; or a change of the muted property to `m`
    by the host or the user, whose `volumechange` event assigns it. -/
inductive MutedStep (V : Type) where
  | assign (v : V)
  | volumechange (m : Bool)

/-- The binding effect of `bind:muted` (bind.media.muted). -/
def mutedEffect (O : BOracle V) (st : MutedSt V) : MutedSt V :=
  if O.toBool st.bound == st.muted then st else { st with muted := O.toBool st.bound }

/-- The setup of `bind:muted` (bind.media.muted): an undefined or null bound value is assigned the
    muted property; then the binding effect runs. -/
def mutedSetup (O : BOracle V) (v : V) (m : Bool) : MutedSt V :=
  mutedEffect O (if O.nullish v then ⟨O.bool m, m⟩ else ⟨v, m⟩)

/-- One step of `bind:muted`. -/
def mutedStep (O : BOracle V) (st : MutedSt V) : MutedStep V → MutedSt V
  | .assign v => if O.strictEq st.bound v then { st with bound := v } else mutedEffect O { st with bound := v }
  | .volumechange m => mutedEffect O ⟨O.bool m, m⟩

/-- **muted: the element and the bound value agree** (bind.media.muted): after the setup and after
    any assignments and changes of the property, ToBoolean of the bound value is the muted
    property; a nullish bound value at setup takes the property and does not change it. -/
theorem muted_agree (O : BOracle V) (L : BLaws O)
    (hE : ∀ a b, O.strictEq a b = true → O.toBool a = O.toBool b) (v : V) (m : Bool)
    (steps : List (MutedStep V)) :
    O.toBool (steps.foldl (mutedStep O) (mutedSetup O v m)).bound =
      (steps.foldl (mutedStep O) (mutedSetup O v m)).muted ∧
    (O.nullish v = true → (mutedSetup O v m).muted = m) := by
  have he : ∀ st, O.toBool (mutedEffect O st).bound = (mutedEffect O st).muted := by
    intro st
    simp only [mutedEffect]
    split
    · rename_i h; simpa using h
    · rfl
  have hall : ∀ (ss : List (MutedStep V)) st, O.toBool st.bound = st.muted →
      O.toBool (ss.foldl (mutedStep O) st).bound = (ss.foldl (mutedStep O) st).muted := by
    intro ss
    induction ss with
    | nil => intro st h; exact h
    | cons x ss ih =>
      intro st h
      apply ih
      cases x with
      | assign w =>
        simp only [mutedStep]
        split
        · rename_i hw; simp only; rw [← hE _ _ hw, h]
        · exact he _
      | volumechange q => exact he _
  refine ⟨hall steps _ (he _), fun hn => ?_⟩
  simp [mutedSetup, hn, mutedEffect, L.toBool_bool]

/-! ## bind:scrollX and bind:scrollY of svelte:window -/

/-- The state of a scroll binding of `svelte:window` (svelte-window.bind.scroll-initial,
    svelte-window.bind.scroll-event, svelte-window.bind.scroll-write): the bound value (`none` for
    `undefined` and `null`), the scroll position on the axis, the time until which the
    implementation considers the window to be scrolling, the time of the last activity (the initial
    read, a `scroll` event or a scroll by the binding), and the positions the binding scrolled to. -/
structure ScrollSt (N : Type) where
  bound : Option N
  pos : N
  busyUntil : Nat
  lastAct : Nat
  scrolls : List N

/-- A step at a time: a `scroll` event with the new position, or an assignment of the bound
    value. -/
inductive ScrollStep (N : Type) where
  | scroll (p : N) (t : Nat)
  | assign (v : Option N) (t : Nat)

/-- The setup at time `t0`: the bound value is overwritten with the position, without scrolling
    (svelte-window.bind.scroll-initial). An implementation considers the window scrolling for
    `busy` milliseconds after each activity (the reference implementation for 100 ms). -/
def scrollSetup {N : Type} (busy : Nat) (pos : N) (t0 : Nat) : ScrollSt N :=
  ⟨some pos, pos, t0 + busy, t0, []⟩

/-- One step of a scroll binding (svelte-window.bind.scroll-event, svelte-window.bind.scroll-write):
    a `scroll` event assigns the position; an assignment that changes the bound value (equality of
    positions, state.equality.strict) to a number scrolls unless the implementation considers the
    window to be scrolling; an assignment that does not change it does nothing. -/
def scrollStep {N : Type} [DecidableEq N] (busy : Nat) (st : ScrollSt N) : ScrollStep N → ScrollSt N
  | .scroll p t => { st with bound := some p, pos := p, busyUntil := t + busy, lastAct := t }
  | .assign v t =>
    if v = st.bound then st else
    match v with
    | none => { st with bound := none }
    | some n =>
      if st.busyUntil ≤ t then
        { st with bound := some n, pos := n, busyUntil := t + busy, lastAct := t, scrolls := st.scrolls ++ [n] }
      else { st with bound := some n }

/-- **Scrolling after a quiet period** (svelte-window.bind.scroll-write, scroll-initial): from the
    setup and through any steps, an implementation whose busy period is at most 500 ms never
    scrolls at setup, never scrolls for an undefined or null value, does nothing for an assignment
    that does not change the bound value, and scrolls for an assignment that changes it to a number
    at least 500 ms after the last activity (the initial read, the last `scroll` event and the last
    scroll by the binding). -/
theorem scroll_write_quiet {N : Type} [DecidableEq N] (busy : Nat) (hb : busy ≤ 500) (pos : N) (t0 : Nat)
    (steps : List (ScrollStep N)) :
    let st := steps.foldl (scrollStep busy) (scrollSetup busy pos t0)
    (scrollSetup busy pos t0 : ScrollSt N).scrolls = [] ∧
    (∀ t, (scrollStep busy st (.assign none t)).scrolls = st.scrolls) ∧
    (∀ t, scrollStep busy st (.assign st.bound t) = st) ∧
    (∀ n t, some n ≠ st.bound → st.lastAct + 500 ≤ t →
      (scrollStep busy st (.assign (some n) t)).scrolls = st.scrolls ++ [n]) := by
  intro st
  have inv : ∀ (ss : List (ScrollStep N)) (s : ScrollSt N), s.busyUntil = s.lastAct + busy →
      (ss.foldl (scrollStep busy) s).busyUntil = (ss.foldl (scrollStep busy) s).lastAct + busy := by
    intro ss
    induction ss with
    | nil => intro s h; exact h
    | cons x ss ih =>
      intro s h
      apply ih
      cases x with
      | scroll p t => rfl
      | assign v t =>
        simp only [scrollStep]
        split
        · exact h
        · cases v with
          | none => exact h
          | some n => simp only; split <;> simp_all
  have hst : st.busyUntil = st.lastAct + busy := inv steps _ rfl
  refine ⟨rfl, fun t => ?_, fun t => by simp [scrollStep], fun n t hn ht => ?_⟩
  · simp only [scrollStep]; split <;> rfl
  · have hle : st.busyUntil ≤ t := by omega
    simp [scrollStep, hn, hle]

/-! ## bind:files and select multiple -/

/-- The operations of FileList objects and Arrays that the bindings use (sec-bindfiles,
    sec-selectoptions): whether a value is a FileList (the files setter ignores other values), the
    value of a FileList, and whether a value is an Array. -/
structure FOracle (V F : Type) where
  fileList? : V → Option F
  ofFiles : F → V
  isArr : V → Bool

/-- `bind:files` (sec-bindfiles, bind.files): the element is its files property; a `change` event
    assigns it; the binding effect sets it to the bound value, which the setter ignores when it is
    not a FileList. -/
def filesB {F : Type} (FO : FOracle V F) : TwoWay V F :=
  ⟨FO.ofFiles, fun v e => (FO.fileList? v).getD e⟩

/-- **bind:files** (bind.files): when a FileList value is that FileList, the binding effect does
    not echo and is idempotent, and a value that is not a FileList leaves the element unchanged. -/
theorem files_laws {F : Type} (FO : FOracle V F) (hF : ∀ f, FO.fileList? (FO.ofFiles f) = some f) :
    (filesB FO).NoEcho ∧ (filesB FO).Idem ∧
      ∀ v e, FO.fileList? v = none → (filesB FO).effect v e = e := by
  refine ⟨fun e => by simp [filesB, hF], fun v e => ?_, fun v e h => by simp [filesB, h]⟩
  simp only [filesB]
  cases FO.fileList? v <;> rfl

/-- `bind:value` of a `select` with the `multiple` attribute after its setup (sec-selectoptions,
    sec-bindselectvalue): the element is the selected properties of its options, whose option
    values are `ov`; a `change` event assigns a new Array of the option values of the selected
    options in tree order (bind.select.multiple); the binding effect selects exactly the options
    whose option value the bound Array includes, and leaves the selection unchanged for an
    undefined or null value (bind.select.multiple-nullish) and for a value that is not an Array
    (bind.select.multiple-invalid, which also emits `select_multiple_invalid_value`). -/
def selectMultiple {F : Type} (O : BOracle V) (FO : FOracle V F) (ov : List V) : TwoWay V (List Bool) :=
  ⟨fun e => O.arr ((ov.zip e).filterMap (fun p => if p.2 then some p.1 else none)),
   fun v e => if O.nullish v then e else if FO.isArr v then ov.map (fun o => O.includes v o) else e⟩

/-- Whether the binding effect of a multiple `select` emits `select_multiple_invalid_value`
    (bind.select.multiple-invalid). -/
def selectMultipleWarns {F : Type} (O : BOracle V) (FO : FOracle V F) (v : V) : Bool :=
  !O.nullish v && !FO.isArr v

/-- **Multiple selects** (bind.select.multiple, bind.select.multiple-nullish,
    bind.select.multiple-invalid): when the option values are pairwise distinct (SameValueZero) and
    new Arrays are Arrays that are not nullish, the binding effect after a `change` event selects
    exactly the options the user left selected (no echo), is idempotent, and leaves the selection
    unchanged for a nullish value and for a value that is not an Array. -/
theorem selectMultiple_laws {F : Type} (O : BOracle V) (L : BLaws O) (FO : FOracle V F) (ov : List V)
    (hA : ∀ l, FO.isArr (O.arr l) = true) (hAn : ∀ l, O.nullish (O.arr l) = false)
    (hd : ∀ i j (hi : i < ov.length) (hj : j < ov.length),
      O.sameValueZero ov[i] ov[j] = true → i = j)
    (e : List Bool) (he : e.length = ov.length) :
    (selectMultiple O FO ov).effect ((selectMultiple O FO ov).read e) e = e ∧
      (selectMultiple O FO ov).Idem ∧
      ∀ v e, (O.nullish v = true ∨ FO.isArr v = false) → (selectMultiple O FO ov).effect v e = e := by
  refine ⟨?_, fun v e => ?_, fun v e h => ?_⟩
  · have hcg := (checkboxGroup_laws O L ov hd e he).1
    simp only [checkboxGroup] at hcg
    simp only [selectMultiple, hAn, Bool.false_eq_true, ite_false, hA, ite_true]
    exact hcg
  · simp only [selectMultiple]
    split
    · simp_all
    · split <;> simp_all
  · simp only [selectMultiple]
    rcases h with h | h
    · simp [h]
    · split
      · rfl
      · simp [h]

/-! ## includes on a value that is neither an Array nor a String -/

/-- Invoke(value, "includes", « g ») (ECMA-262 Invoke): its completion, a value or a thrown value.
    For a value that is neither an Array nor a String and has no `includes` method, it throws a
    TypeError (ECMA-262 GetMethod and Call); that is a hypothesis about the oracle, not modelled. -/
structure IOracle (V : Type) where
  invoke : V → V → Except V Bool

/-- Steps 5.a and 5.b of BindGroup for one checkbox (sec-bindgroup): a falsy bound value is a new
    empty Array; otherwise the checked property is Invoke(value, "includes", « group value »), whose
    exception aborts the binding effect (the member keeps its checked property). -/
def memberEffectX (O : BOracle V) (IO : IOracle V) (v g : V) (checkedNow : Bool) : Except V Bool :=
  if !O.toBool v then .ok false else
  match IO.invoke v g with
  | .ok b => .ok b
  | .error x => let _ := checkedNow; .error x

/-- **includes agrees with the model of checkbox groups** (bind.group.checkbox): when Invoke
    returns the SameValueZero search for the bound value (an Array, `BLaws.includes_arr`), the
    binding effect of each member of a checkbox group is that of `checkboxGroup`. -/
theorem memberEffectX_ok (O : BOracle V) (IO : IOracle V) (gv : List V) (v : V) (c : List Bool)
    (hI : ∀ g, IO.invoke v g = .ok (O.includes v g)) (hf : O.toBool v = false → ∀ g, O.includes v g = false) :
    gv.mapM (fun g => memberEffectX O IO v g false) = .ok ((checkboxGroup O gv).effect v c) := by
  simp only [checkboxGroup]
  induction gv with
  | nil => rfl
  | cons g gs ih =>
    rw [List.mapM_cons, ih]
    cases ht : O.toBool v
    · simp [memberEffectX, ht, hf ht g]; rfl
    · simp [memberEffectX, ht, hI]; rfl

/-- **A checkbox group bound to a value without `includes` throws** (sec-bindgroup step 5.b.ii):
    for a truthy bound value for which Invoke throws (a value that is neither an Array nor a String
    and has no `includes` method), the binding effect of every member throws that exception and
    changes no member; nothing is assigned. -/
theorem group_throws (O : BOracle V) (IO : IOracle V) (v g x : V) (c : Bool)
    (ht : O.toBool v = true) (hx : IO.invoke v g = .error x) :
    memberEffectX O IO v g c = .error x := by
  simp [memberEffectX, ht, hx]


/-! ## The timing of bindings -/

/-- The setup of a two-way binding with its setup assignment (sec-bindvalue step 4,
    sec-bindchecked step 3, sec-bindcontent, sec-bindselectvalue step 5.c): when `rule` holds for
    the bound value and the element, the binding first assigns the element's value; then the binding
    effect runs. -/
def setupA {S E : Type} (B : TwoWay V E) (A : Accessors S V) (rule : V → E → Bool) (s : S) (e : E) : S × E :=
  let s' := if rule (A.get s) e then A.set (B.read e) s else s
  (s', B.effect (A.get s') e)

/-- The setup assignment of `bind:value` (bind.value.default-value): an undefined or null bound value
    with a non-empty value property. -/
def valueRule (O : BOracle V) (v : V) (e : String) : Bool := O.nullish v && e != ""

/-- The setup assignment of `bind:checked` (bind.checked.nullish): an undefined or null bound value. -/
def checkedRule (O : BOracle V) (v : V) (_ : Bool) : Bool := O.nullish v

/-- **Setup assignments keep the element** (bind.value.default-value, bind.checked.nullish,
    bind.value.textarea): when the rule applies, for an assignment binding (PutGet) whose effect
    does not echo, the bound value becomes the element's value and the element is unchanged (the
    `defaultValue` or `defaultChecked` it showed stays). -/
theorem setupA_keeps {S E : Type} (B : TwoWay V E) (A : Accessors S V) (rule : V → E → Bool)
    (hN : B.NoEcho) (hPG : ∀ v s, A.get (A.set v s) = v) (s : S) (e : E) (hr : rule (A.get s) e = true) :
    A.get (setupA B A rule s e).1 = B.read e ∧ (setupA B A rule s e).2 = e := by
  simp only [setupA, hr, ite_true, hPG]
  exact ⟨trivial, hN e⟩

/-- **The element stays synchronized after a setup assignment** (sec-bind-runtime-two-way): from
    `setupA` (instead of `setup`), after any steps the element is a fixed point of the binding
    effect for the bound value, as `twoWay_sync` states for `setup`. -/
theorem setupA_sync {S E : Type} (B : TwoWay V E) (A : Accessors S V) (hI : B.Idem)
    (rule : V → E → Bool) (s0 : S) (e0 : E) (steps : List (Step S E)) :
    let r := steps.foldl (step B A) (setupA B A rule s0 e0)
    B.effect (A.get r.1) r.2 = r.2 := by
  have h : ∀ (l : List (Step S E)) (x : S × E), B.effect (A.get x.1) x.2 = x.2 →
      B.effect (A.get (l.foldl (step B A) x).1) (l.foldl (step B A) x).2 = (l.foldl (step B A) x).2 := by
    intro l
    induction l with
    | nil => exact fun x h => h
    | cons st l ih =>
      intro x _
      apply ih
      obtain ⟨s, e⟩ := x
      cases st with
      | assign f => exact hI _ _
      | user e' => exact hI _ _
  exact h steps _ (hI _ _)

/-- The state of a binding with a resynchronisation after the next tick (sec-bindvalue steps 2.d
    and 5): the program state, the element, and the value the last `input` event assigned, if its
    resynchronisation is pending. -/
structure TSt (S E : Type) where
  s : S
  e : E
  written : Option V

/-- A step: an assignment by the program, an edit by the user followed by the `input` event, or the
    next tick. The binding effect runs only when the bound value changed (`changed`, the equality of
    signals): a setter that rejects or keeps the value does not run it. -/
inductive TStep (S E : Type) where
  | assign (f : S → S)
  | user (e : E)
  | tick

def stepT {S E : Type} (O : BOracle V) (B : TwoWay V E) (A : Accessors S V) (changed : V → V → Bool)
    (st : TSt (V := V) S E) : TStep S E → TSt (V := V) S E
  | .assign f =>
    let s' := f st.s
    ⟨s', if changed (A.get st.s) (A.get s') then B.effect (A.get s') st.e else st.e, st.written⟩
  | .user e' =>
    let s' := A.set (B.read e') st.s
    ⟨s', if changed (A.get st.s) (A.get s') then B.effect (A.get s') e' else e', some (B.read e')⟩
  | .tick =>
    match st.written with
    | some w => ⟨st.s, if O.strictEq (A.get st.s) w then st.e else B.effect (A.get st.s) st.e, none⟩
    | none => st

/-- **Why the resynchronisation exists** (bind.value.resync, bind.runtime.function): when the setter
    of a function binding rejects the value typed by the user (the bound value does not change),
    the binding effect does not run, so the input shows what the user typed until the next tick, at
    which the resynchronisation shows the getter's value. -/
theorem resync_needed {S : Type} (O : BOracle V) (L : BLaws O) (A : Accessors S V)
    (changed : V → V → Bool) (hc : ∀ v, changed v v = false) (st : TSt (V := V) S String) (e' g : String)
    (hrej : ∀ v, A.set v st.s = st.s) (hg : A.get st.s = O.str g) (hne : g ≠ e') :
    (stepT O (textValue O) A changed st (.user e')).e = e' ∧
      (stepT O (textValue O) A changed (stepT O (textValue O) A changed st (.user e')) .tick).e = g := by
  have h1 : (stepT O (textValue O) A changed st (.user e')).e = e' := by
    simp [stepT, hrej, hc]
  refine ⟨h1, ?_⟩
  simp only [stepT, hrej, hc, Bool.false_eq_true, ite_false, hg, textValue, L.strictEq_str]
  have : (g == e') = false := by simp [hne]
  simp [this, L.nullish_str, L.domString_str]

/-- **After the tick, the input shows the getter's value** (bind.value.resync): for a text input
    and a getter that returns a String, whatever the setter did with the typed value, the input
    shows the getter's value once the tick after the `input` event has passed. -/
theorem resync_tick {S : Type} (O : BOracle V) (L : BLaws O) (A : Accessors S V)
    (changed : V → V → Bool) (st : TSt (V := V) S String) (e' g : String)
    (hg : A.get (A.set (O.str e') st.s) = O.str g) :
    (stepT O (textValue O) A changed (stepT O (textValue O) A changed st (.user e')) .tick).e = g := by
  have hE : ∀ x, (textValue O).effect (O.str g) x = g := by
    intro x
    simp only [textValue, L.strictEq_str, L.nullish_str, L.domString_str, Bool.false_eq_true, ite_false]
    split
    · rename_i h; simp only [beq_iff_eq] at h; exact h.symm
    · rfl
  have hr : (textValue O).read e' = O.str e' := rfl
  simp only [stepT, hr, hg]
  by_cases hge : g = e'
  · subst hge
    simp only [L.strictEq_str, beq_self_eq_true, ite_true]
    split <;> simp [hE]
  · have : O.strictEq (O.str g) (O.str e') = false := by simp [L.strictEq_str, hge]
    simp [this, hE]

/-- The state of a bound text input whose updates may be deferred by asynchronous work
    (bind.value.focused-deferred, bind.value.focused-programmatic): its value property, whether it is
    focused, and the batches in which its `input` listener assigned the bound value and no other code
    has written it after that assignment. -/
structure FSt where
  el : String
  focused : Bool
  started : List Nat

/-- A step: the user types `e` while the input is focused, which assigns the bound value in the
    batch `k`; the batch `k` is committed and the binding effect observes the bound value `v` of its
    view; the input gains or loses focus; other code (an event handler, an effect) writes the bound
    value in the batch `k`, or a batch in which it wrote it merges into `k`. -/
inductive FStep (V : Type) where
  | type (e : String) (k : Nat)
  | commit (k : Nat) (v : V)
  | focus (b : Bool)
  | write (k : Nat)

/-- One step (bind.value.focused-deferred, bind.value.focused-programmatic): a commit does not write a
    focused input when its batch is one of `started`; a write by other code takes the batch out of
    them. -/
def fStep (O : BOracle V) (st : FSt) : FStep V → FSt
  | .type e k => { st with el := e, started := st.started ++ [k] }
  | .commit k v => if st.focused && st.started.contains k then st else { st with el := (textValue O).effect v st.el }
  | .focus b => { st with focused := b }
  | .write k => { st with started := st.started.filter (· != k) }

/-- Steps in which the user types and batches started by typing are committed, in any order. -/
def TypingOnly (started : List Nat) : List (FStep V) → Prop
  | [] => True
  | .type _ k :: ss => TypingOnly (started ++ [k]) ss
  | .commit k _ :: ss => started.contains k = true ∧ TypingOnly started ss
  | .focus _ :: _ => False
  | .write _ :: _ => False

/-- The last value typed. -/
def lastTyped (e0 : String) : List (FStep V) → String
  | [] => e0
  | .type e _ :: ss => lastTyped e ss
  | _ :: ss => lastTyped e0 ss

/-- **A focused input keeps what the user typed** (bind.value.focused-deferred): while the input is
    focused, committing batches that typing started, in any order and with any value in their view,
    never replaces what the user typed last. -/
theorem focused_keeps_typed (O : BOracle V) (st : FSt) (hf : st.focused = true) (ss : List (FStep V))
    (ht : TypingOnly st.started ss) : (ss.foldl (fStep O) st).el = lastTyped st.el ss := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | type e k => exact ih _ hf ht
    | commit k v =>
      obtain ⟨hk, ht'⟩ := ht
      simp only [List.foldl_cons, fStep, hf, hk, Bool.and_self, ite_true, lastTyped]
      exact ih _ hf ht'
    | focus b => exact absurd ht (by simp [TypingOnly])
    | write k => exact absurd ht (by simp [TypingOnly])

/-- **A focused input is written by other code** (bind.value.focused-programmatic): committing a
    batch that the binding did not start writes the input as usual. -/
theorem focused_programmatic (O : BOracle V) (st : FSt) (k : Nat) (v : V)
    (hk : st.started.contains k = false) :
    (fStep O st (.commit k v)).el = (textValue O).effect v st.el := by
  have : k ∉ st.started := by simpa using hk
  simp [fStep, this]

/-- **A write by other code reaches a focused input, also in the batch of its listener**
    (bind.value.focused-programmatic, bind.value.focused-deferred): after typing started the batch
    `k` and before `k` is committed, other code writes the bound value in `k` (or in a batch that
    merges into it); if the user types nothing more in `k`, whatever else is typed and committed in
    other batches, the commit of `k` writes the input. Svelte 5.59.2 keeps the typed text
    (sec-annex-f-focused-merged). -/
theorem focused_merged (O : BOracle V) (st : FSt) (k : Nat) (ss : List (FStep V))
    (hs : ∀ e, FStep.type e k ∉ ss) (v : V) :
    let s' := ss.foldl (fStep O) (fStep O st (.write k))
    (fStep O s' (.commit k v)).el = (textValue O).effect v s'.el := by
  intro s'
  have key : ∀ (ss : List (FStep V)) (t : FSt), (∀ e, FStep.type e k ∉ ss) → k ∉ t.started →
      k ∉ (ss.foldl (fStep O) t).started := by
    intro ss
    induction ss with
    | nil => intro t _ h; exact h
    | cons a ss ih =>
      intro t hs h
      refine ih _ (fun e he => hs e (List.mem_cons_of_mem _ he)) ?_
      cases a with
      | type e k' =>
        have : k ≠ k' := by rintro rfl; exact hs e List.mem_cons_self
        simp [fStep, h, this]
      | commit k' v' => simp only [fStep]; split <;> exact h
      | focus b => exact h
      | write k' => simp [fStep, h]
  have hk : k ∉ s'.started := key ss _ hs (by simp [fStep])
  exact focused_programmatic O s' k v (by simpa using hk)

/-! ## Form reset -/

/-- A reset handler of a binding (sec-bind-form-reset): `bind:value` with the defaultValue of the
    input and whether it is number-like (bind.value.form-reset), `bind:checked` with the
    defaultChecked (bind.checked.form-reset), a radio or checkbox group (bind.group.form-reset), a
    `select` with the value read from the options that have the `selected` attribute
    (bind.select.form-reset), `bind:files` with a new empty FileList (bind.files.form-reset). -/
inductive RHandler (V : Type) where
  | value (dv : String) (numberLike : Bool)
  | checked (dc : Bool)
  | radio
  | checkbox
  | select (sel : V)
  | files (empty : V)

/-- The value a reset handler assigns. -/
def resetValue (O : BOracle V) : RHandler V → V
  | .value dv nl => if nl then O.toBoundNumber dv else O.str dv
  | .checked dc => O.bool dc
  | .radio => O.null
  | .checkbox => O.arr []
  | .select sel => sel
  | .files e => e

/-- The assignments of a form reset (sec-bind-form-reset): nothing when the default action of the
    `reset` event was prevented (bind.form-reset.canceled); otherwise the reset handlers of the
    elements of the form's `elements` collection in that order, and of each element in the order
    its bindings were set up. -/
def resetRun (O : BOracle V) (prevented : Bool) (form : List (List (RHandler V))) : List V :=
  if prevented then [] else form.flatMap (·.map (resetValue O))

/-- **A canceled reset assigns nothing** (bind.form-reset.canceled). -/
theorem reset_canceled (O : BOracle V) (form : List (List (RHandler V))) : resetRun O true form = [] := rfl

/-- The `defaultPrevented` attribute of the `reset` event when its dispatch has finished: the
    listeners are called one after the other, each prevents the default action or not. The runtime's
    own listener (on the document, in the capture phase) reads it only then
    (sec-bind-form-reset). -/
def afterDispatch (listeners : List Bool) : Bool := listeners.foldl (· || ·) false

/-- **Any listener cancels the reset, whichever is called last** (bind.form-reset.canceled): the
    reset handlers run exactly when no listener of the event prevented its default action. Svelte
    5.59.2 reads the flag before the later listeners of a native event are called
    (sec-annex-f-native-reset-cancel). -/
theorem reset_any_listener (O : BOracle V) (listeners : List Bool) (form : List (List (RHandler V))) :
    resetRun O (afterDispatch listeners) form =
      if true ∈ listeners then [] else form.flatMap (·.map (resetValue O)) := by
  have h : ∀ (l : List Bool) (b : Bool), l.foldl (· || ·) b = (b || l.contains true) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a l ih => intro b; rw [List.foldl_cons, ih]; cases a <;> cases b <;> simp
  unfold afterDispatch resetRun
  rw [h]
  by_cases hm : true ∈ listeners <;> simp [hm]

/-- **After a reset, the controls show the reset values** (bind.value.form-reset,
    bind.checked.form-reset, bind.group.form-reset): the binding effects that follow the
    assignments of the reset handlers show the defaultValue of a text input, the defaultChecked of
    a checkbox, and leave every member of a checkbox group unchecked. -/
theorem reset_sync (O : BOracle V) (L : BLaws O) (dv : String) (dc : Bool) (gv : List V) (e : String)
    (c : Bool) (cs : List Bool) :
    (textValue O).effect (resetValue O (.value dv false)) e = dv ∧
      (checked O).effect (resetValue O (.checked dc)) c = dc ∧
      (checkboxGroup O gv).effect (resetValue O .checkbox) cs = gv.map (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [resetValue, Bool.false_eq_true, ite_false, textValue, L.strictEq_str]
    split
    · rename_i h; simp only [beq_iff_eq] at h; exact h.symm
    · simp [L.nullish_str, L.domString_str]
  · simp [resetValue, checked, L.toBool_bool]
  · simp [resetValue, checkboxGroup, L.includes_arr]

/-! ## bind:group in hydration -/

/-- Whether server rendering renders `checked` for a member of a group with the group value `g`
    (bind.server.group, bind.server.group-nullish). -/
def ssrGroupChecked (O : BOracle V) (isCheckbox : Bool) (v g : V) : Bool :=
  if isCheckbox then !O.nullish v && O.includes v g else O.strictEq v g

/-- The checked properties that the binding effect gives the members (sec-bindgroup step 5). -/
def groupEffect (O : BOracle V) (isCheckbox : Bool) (gv : List V) (v : V) : List Bool :=
  if isCheckbox then (checkboxGroup O gv).effect v [] else (radioGroup O gv).effect v (0, []) |>.2

/-- The value a `change` event of a member assigns, derived from the checked properties
    (sec-bindgroup step 3, bind.hydrate.group): for a checkbox group the Array of the checked
    members' group values; for a radio group the group value of the first checked member, or
    `undef` when none is checked. -/
def groupRead (O : BOracle V) (isCheckbox : Bool) (gv : List V) (undef : V) (cs : List Bool) : V :=
  if isCheckbox then (checkboxGroup O gv).read cs
  else (((gv.zip cs).find? (·.2)).map (·.1)).getD undef

/-- The checked properties after the setup of a hydrated group: a member whose checked property
    differs from its defaultChecked keeps it, the others get the binding effect's. -/
def hydratedSetup (O : BOracle V) (isCheckbox : Bool) (gv : List V) (v : V) (toggled : List Bool) :
    List Bool :=
  let dom := ((gv.map (ssrGroupChecked O isCheckbox v)).zip toggled).map (fun p => p.1 != p.2)
  ((dom.zip (groupEffect O isCheckbox gv v)).zip toggled).map (fun p => if p.2 then p.1.1 else p.1.2)

/-- Hydration of a group (sec-bind-hydration, bind.hydrate.group): the members are parsed from the
    server output (their defaultChecked) and the user toggled some of them before hydration
    (`toggled`); the binding effect leaves each member whose checked property differs from its
    defaultChecked unchanged, and at the next microtask, if some member differs, the binding
    assigns the value derived from the DOM. The assignment is a change of the bound state, which
    runs the binding effects again, only if the new value is not IsStrictlyEqual to the old one
    (state.equality.strict): the Array of a checkbox group is a new object, so it always is; the
    group value of a radio button may be the old value, and then the members keep the checked
    properties of the setup. The result is the bound value and the checked properties. -/
def hydrateGroup (O : BOracle V) (isCheckbox : Bool) (gv : List V) (undef v : V) (toggled : List Bool) :
    V × List Bool :=
  let defs := gv.map (ssrGroupChecked O isCheckbox v)
  let dom := (defs.zip toggled).map (fun p => p.1 != p.2)
  if toggled.any id then
    let nv := groupRead O isCheckbox gv undef dom
    if isCheckbox || !O.strictEq nv v then (nv, groupEffect O isCheckbox gv nv)
    else (nv, hydratedSetup O isCheckbox gv v toggled)
  else (v, hydratedSetup O isCheckbox gv v toggled)

/-- A client mount of a group: the binding effect checks the members; nothing is assigned. -/
def mountGroup (O : BOracle V) (isCheckbox : Bool) (gv : List V) (v : V) : V × List Bool :=
  (v, groupEffect O isCheckbox gv v)

/-- **Hydrating a group is a mount** (sec-bind-hydration): when the user did not change a member
    before hydration, hydration gives the bound value and the checked properties of a client
    mount. -/
theorem hydrate_group_eq_mount (O : BOracle V) (isCheckbox : Bool) (gv : List V) (undef v : V) :
    hydrateGroup O isCheckbox gv undef v (gv.map (fun _ => false)) = mountGroup O isCheckbox gv v := by
  have hlen : (groupEffect O isCheckbox gv v).length = gv.length := by
    unfold groupEffect; split <;> simp [checkboxGroup, radioGroup]
  simp only [hydrateGroup, hydratedSetup, mountGroup]
  have hany : (gv.map (fun _ => false)).any id = false := by simp
  simp only [hany, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp

/-- **Hydration keeps the members the user changed** (bind.hydrate.group): for a checkbox group
    whose group values are pairwise distinct, when the user changed some member before hydration,
    every member keeps the checked property it has in the DOM, and the bound value is the Array
    that a `change` event would assign. -/
theorem hydrate_group_user_input (O : BOracle V) (L : BLaws O) (gv : List V) (undef v : V)
    (hd : ∀ i j (hi : i < gv.length) (hj : j < gv.length), O.sameValueZero gv[i] gv[j] = true → i = j)
    (toggled : List Bool) (hl : toggled.length = gv.length) (ht : toggled.any id = true) :
    let dom := ((gv.map (ssrGroupChecked O true v)).zip toggled).map (fun p => p.1 != p.2)
    hydrateGroup O true gv undef v toggled = ((checkboxGroup O gv).read dom, dom) := by
  intro dom
  have hdl : dom.length = gv.length := by simp [dom, hl]
  have := (checkboxGroup_laws O L gv hd dom hdl).1
  simp only [hydrateGroup, ht, ite_true, groupRead, groupEffect, Bool.true_or]
  refine Prod.ext rfl ?_
  simp only
  rw [show (checkboxGroup O gv).effect ((checkboxGroup O gv).read dom) [] =
    (checkboxGroup O gv).effect ((checkboxGroup O gv).read dom) dom from rfl]
  exact this

/-- **A radio group whose derived value is the old one is not synchronized** (bind.hydrate.group,
    state.equality.strict): when the value derived from the DOM after the user's changes is
    IsStrictlyEqual to the server's value, the assignment changes nothing, so the members keep the
    checked properties of the setup, including those the user toggled. -/
theorem hydrate_group_radio_same (O : BOracle V) (gv : List V) (undef v : V) (toggled : List Bool)
    (ht : toggled.any id = true)
    (heq : O.strictEq (groupRead O false gv undef
      (((gv.map (ssrGroupChecked O false v)).zip toggled).map (fun p => p.1 != p.2))) v = true) :
    hydrateGroup O false gv undef v toggled =
      (groupRead O false gv undef (((gv.map (ssrGroupChecked O false v)).zip toggled).map
        (fun p => p.1 != p.2)), hydratedSetup O false gv v toggled) := by
  simp [hydrateGroup, ht, heq]

end SvelteRender.BindEventsExt
