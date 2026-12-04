/-
  Annex D.6 (SvelteRender), read-only bindings: the event tables of `bind:naturalHeight`,
  `bind:paused`, `bind:devicePixelRatio`, `bind:innerWidth`/`bind:innerHeight` and the dimension
  bindings against readings of the external standards, on the machines of the earlier modules
  (chapter 11: sec-bind-runtime-read-only, bind.natural-size, bind.media.paused,
  bind.dimensions.element-size, bind.dimensions.resize-observer; chapter 16:
  svelte-window.bind.device-pixel-ratio, svelte-window.bind.readonly).

  `SvelteRender/Rows1112ReadOnly.lean` puts a read-only binding on the reactivity machine (`RM`,
  `RReach`): the bound value agrees with the property in every quiescent reachable state when the
  event table covers the host (`ro_machine_quiescent`), and a change that fires no listened event
  leaves the machine as it was (`ro_machine_stale`). Dimension bindings have their own machine in
  `SvelteRender/BindEventsExtBindings.lean` (`dimRun`, `dimSets`: the values a dimension binding
  assigns for a sequence of resizes and resize observer reports). Here:

  * `stale_reachable`: on `RM`, an uncovered change from a reachable setup leads to a reachable
    state with no queued event in which the bound value does not agree with the property, so the
    agreement of `ro_machine_quiescent` is not an invariant of the reachable states of that
    binding; `naturalHeight_stale_reachable`, `paused_stale_reachable` and `dpr_stale_reachable`
    instantiate it, and `innerWidth_agrees`, `innerHeight_agrees` instantiate
    `ro_machine_quiescent`;
  * `pausedHTML` (the transitions of `paused` in HTML), `pausedHost_html` (`pausedHost` is one
    resolution of it) and `paused_not_covers_html`: no deterministic choice of HTML's events
    makes the table of `bind:paused` cover it;
  * `roHost` (Resize Observer, with the display type of the element: a non-replaced inline
    element has empty observed boxes) and `roSteps` (the host's steps of `dimRun` for a sequence
    of boxes): `offsetWidth_tracks_block`, `clientWidth_tracks_fixed_gutter`,
    `borderBoxSize_tracks`, `contentBoxSize_tracks` and `devicePixelContentBoxSize_tracks` (the
    last value that `dimSets` assigns is the current one, for every sequence), and
    `clientWidth_scrollbar_stale`, `offsetWidth_inline_stale` and `contentRect_padding_stale`
    (sequences after which it is not).

  The hosts and transitions are readings of the external standards, cited at each definition, not
  formalizations of them; no test runs them (jsdom implements neither media loading, layout, nor
  Resize Observer). Widths only: the heights are the same with the other axis.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-thr-covers.
-/
import SvelteRender.Rows1112ReadOnly

namespace SvelteRender.Rows1112Thr

open SvelteRender.BindEventsExt SvelteRender.BindEventsInt SvelteRender.Rows1112
open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Stale reachable states of the machine -/

section machine

variable {V : Type} [Inhabited V] [DecidableEq V] {P : Type}

/-- [[Equals]] of the bound state relates only identical values (sec-reactivity-equality: the
    StrictEquals of `$state` on values that are not NaN or signed zeros; the identity when the
    graph gives no [[Equals]], `strictSrc_of_none`). -/
def StrictSrc (M : RM P V) : Prop := ∀ a b, M.g.srcEquals M.src a b = true → a = b

theorem strictSrc_of_none (M : RM P V) (h : M.g.srcEq = none) : StrictSrc M := by
  intro a b hab
  unfold Graph.srcEquals at hab
  rw [h] at hab
  exact of_decide_eq_true hab

theorem dispatchN_reach (M : RM P V) :
    ∀ (k : Nat) {s : RSt P V}, RReach M s → RReach M (dispatchN M k s)
  | 0, _, h => h
  | k + 1, _, h => dispatchN_reach M k (.step .dispatch h)

/-- **An uncovered change makes a reachable state stale** (sec-bind-runtime-read-only,
    bind.readonly.initial, bind.media.event-table: the binding assigns after its events, and only
    then): when [[Equals]] of the bound state is strict, and the host changes the property from
    `p0` to `p'` firing no event of the table while the converted values differ, then from the
    setup with `p0` the change and the dispatch of its events reach a state with no queued event
    in which the bound value does not agree with the property. The conclusion of
    `ro_machine_quiescent` is then not an invariant of the reachable states. -/
theorem stale_reachable (M : RM P V) (hs : StrictSrc M) (vals : Nat → V) (p0 p' : P)
    (h0 : vals M.src = M.B.conv p0) (hu : Uncovered M.B p0 p' (M.H.fires p0 p')) :
    ∃ s, RReach M s ∧ s.queue = [] ∧ s.prop = p' ∧ ¬ Agree M s.prop s.st.src := by
  have r0 : RReach M ⟨SvelteReactivity.init M.g vals, p0, []⟩ := .init vals p0 h0
  obtain ⟨h1, h2, h3⟩ := ro_machine_stale M ⟨SvelteReactivity.init M.g vals, p0, []⟩ rfl p' hu.2
  refine ⟨_, dispatchN_reach M _ (.step (.change p') r0), h2, h3, ?_⟩
  rw [h3, h1]
  intro ha
  have hv : (SvelteReactivity.init M.g vals).src.val M.src = M.B.conv p0 := h0
  unfold Agree at ha
  rw [hv] at ha
  rcases ha with h | h
  · exact hu.1 h
  · exact hu.1 (hs _ _ h).symm

end machine

/-! ## `bind:naturalHeight` -/

/-- **`bind:naturalHeight` does not cover HTML** (bind.natural-size): the natural height of an
    image that becomes broken is 0 and HTML fires "error", which the table (« `load` ») does not
    list ([HTML](https://html.spec.whatwg.org/multipage/images.html#update-the-image-data)). -/
theorem naturalHeight_not_covers : ¬ Covers (roByName "naturalHeight" : ROBind Nat Nat) naturalHost :=
  not_covers_of_uncovered (p := 100) (p' := 0) (by simp [Uncovered, naturalHost, roByName, roEvents])

/-- **`bind:naturalHeight` goes stale on the machine** (bind.natural-size, bind.property.readonly):
    for every program on the machine whose binding is `bind:naturalHeight` (the table of
    `roEvents`) and whose host is `naturalHost`, an image of natural height 100 that becomes
    broken reaches a state with no queued event whose bound value is not the natural height. -/
theorem naturalHeight_stale_reachable (M : RM Nat Nat) (hB : M.B = roByName "naturalHeight")
    (hH : M.H = naturalHost) (hs : StrictSrc M) :
    ∃ s, RReach M s ∧ s.queue = [] ∧ s.prop = 0 ∧ ¬ Agree M s.prop s.st.src :=
  stale_reachable M hs (fun _ => M.B.conv 100) 100 0 rfl (by
    rw [hB, hH]; simp [Uncovered, naturalHost, roByName, roEvents])

/-! ## `bind:paused` -/

/-- The read side of `bind:paused` (bind.media.paused): it assigns the `paused` property after
    "play", "pause" and "canplay" events. At setup it assigns only when the bound value is
    nullish, so not in general (`initial := false`); the reachable states of `RReach` start from a
    bound value equal to the property, one of the setups. -/
def pausedRO : ROBind Bool Bool :=
  ⟨fun e => e.type == "play" || e.type == "pause" || e.type == "canplay", id, false, true⟩

/-- HTML, `paused`: `play()` sets it to false and fires "play"; the internal pause steps set it to
    true and fire "timeupdate" and "pause"; the media element load algorithm (a new `src` or
    `load()`) sets it to true when it was false ("If the paused attribute is false: set the paused
    attribute to true; take pending play promises and reject ...") and fires no "pause": it
    queues "abort" when a resource was loading, "emptied", and "timeupdate" when the official
    playback position changed
    ([HTML](https://html.spec.whatwg.org/multipage/media.html#media-element-load-algorithm),
    [internal pause steps](https://html.spec.whatwg.org/multipage/media.html#internal-pause-steps)).
    "canplay" is fired later only if the new resource reaches HAVE_FUTURE_DATA. -/
def pausedHTML (p p' : Bool) (evs : List HEv) : Prop :=
  p ≠ p' ∧ ((p' = false ∧ evs = [⟨"play", false⟩]) ∨
    (p' = true ∧ (evs = [⟨"timeupdate", false⟩, ⟨"pause", false⟩] ∨
      evs = [⟨"emptied", false⟩] ∨ evs = [⟨"abort", false⟩, ⟨"emptied", false⟩] ∨
      evs = [⟨"abort", false⟩, ⟨"emptied", false⟩, ⟨"timeupdate", false⟩])))

/-- The events of the load algorithm for an element that was playing and loading. -/
def reloadEvs : List HEv := [⟨"abort", false⟩, ⟨"emptied", false⟩, ⟨"timeupdate", false⟩]

/-- **`bind:paused`: a reload while playing is not reported** (bind.media.paused,
    bind.media.event-table): the load algorithm sets `paused` to true with "abort", "emptied" and
    "timeupdate", none of which the binding listens to; the bound value stays false until a
    "canplay" of the new resource, and for good when it fails to load. -/
theorem paused_reload_uncovered :
    pausedHTML false true reloadEvs ∧ Uncovered pausedRO false true reloadEvs := by
  refine ⟨⟨by decide, .inr ⟨rfl, .inr (.inr (.inr rfl))⟩⟩, by decide, ?_⟩
  intro e he
  simp only [reloadEvs, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

/-- **No choice of HTML's events covers `bind:paused`** (bind.media.paused): it is not the case
    that every transition of `pausedHTML` fires an event that the binding listens to. -/
theorem paused_not_covers_html :
    ¬ ∀ p p' evs, pausedHTML p p' evs → ∃ e ∈ evs, pausedRO.listens e = true := by
  intro h
  obtain ⟨e, he, hl⟩ := h false true _ paused_reload_uncovered.1
  rw [paused_reload_uncovered.2.2 e he] at hl
  cases hl

/-- A host that resolves `pausedHTML` (`pausedHost_html`): it plays with "play" and pauses by a
    reload of a loading element. -/
def pausedHost : HostRO Bool :=
  ⟨fun p p' => if p = p' then [] else if p' then reloadEvs else [⟨"play", false⟩]⟩

/-- `pausedHost` fires, for every change, events that HTML fires for it. -/
theorem pausedHost_html (p p' : Bool) (h : p ≠ p') : pausedHTML p p' (pausedHost.fires p p') := by
  cases p <;> cases p' <;> simp_all [pausedHost, pausedHTML, reloadEvs]

theorem paused_not_covers : ¬ Covers pausedRO pausedHost :=
  not_covers_of_uncovered (p := false) (p' := true) (by
    simpa [pausedHost] using paused_reload_uncovered.2)

/-- **`bind:paused` goes stale on the machine** (bind.media.paused, sec-bind-runtime-read-only):
    for every program on the machine whose binding is the read side of `bind:paused` and whose
    host reloads a playing element as HTML does (`reloadEvs`), from a playing element whose bound
    value is false a reachable state with no queued event has the element paused and the bound
    value false. `paused_shows_after_flush` (`pausedMB`, `SvelteRender/Rows1112AllBind.lean`)
    assumes a host whose every change of `paused` queues a listened event (its `host` step), which
    this transition is not. -/
theorem paused_stale_reachable (M : RM Bool Bool) (hB : M.B = pausedRO)
    (hH : M.H.fires false true = reloadEvs) (hs : StrictSrc M) :
    ∃ s, RReach M s ∧ s.queue = [] ∧ s.prop = true ∧ ¬ Agree M s.prop s.st.src :=
  stale_reachable M hs (fun _ => M.B.conv false) false true rfl (by
    rw [hH, hB]; exact paused_reload_uncovered.2)

/-! ## The window: `innerWidth`, `innerHeight` and `devicePixelRatio` -/

/-- The state of the window that the bindings of `svelte:window` read: the viewport width and
    height in CSS pixels (`innerWidth`, `innerHeight`) and the device pixel ratio. -/
structure Win where
  w : Nat
  h : Nat
  dpr : Nat
  deriving DecidableEq

/-- CSSOM View, the resize steps: "If doc's viewport has had its width or height changed (e.g. as
    a result of the user resizing the browser window, or changing the page zoom scale factor, or
    an iframe element's dimensions are changed) since the last time these steps were run, fire an
    event named resize"; no event is named for a change of `devicePixelRatio` alone (a window
    moved to a screen of another pixel density), which pages observe with `matchMedia` on a
    resolution query ([CSSOM View](https://drafts.csswg.org/cssom-view/#resizing-viewports),
    [devicePixelRatio](https://drafts.csswg.org/cssom-view/#dom-window-devicepixelratio)). -/
def windowHost : HostRO Win :=
  ⟨fun p p' => if p.w = p'.w ∧ p.h = p'.h then [] else [⟨"resize", false⟩]⟩

/-- A binding of `svelte:window` of the event table (svelte-window.bind.readonly) with its
    property. -/
def winB (name : String) (f : Win → Nat) : ROBind Win Nat :=
  ⟨roEvents name, f, true, true⟩

/-- **`bind:innerWidth` covers the resize steps** (svelte-window.bind.readonly): every change of
    the viewport width fires "resize". -/
theorem innerWidth_covers : Covers (winB "innerWidth" Win.w) windowHost := by
  intro p p' hne
  refine ⟨⟨"resize", false⟩, ?_, by simp [winB, roEvents]⟩
  have : ¬ (p.w = p'.w ∧ p.h = p'.h) := fun h => hne h.1
  simp [windowHost, this]

/-- **`bind:innerHeight` covers the resize steps** (svelte-window.bind.readonly). -/
theorem innerHeight_covers : Covers (winB "innerHeight" Win.h) windowHost := by
  intro p p' hne
  refine ⟨⟨"resize", false⟩, ?_, by simp [winB, roEvents]⟩
  have : ¬ (p.w = p'.w ∧ p.h = p'.h) := fun h => hne h.2
  simp [windowHost, this]

/-- **`bind:innerWidth` agrees with the viewport on the machine** (svelte-window.bind.readonly,
    sec-bind-runtime-read-only): for every program on the machine that does not write the bound
    value, in every reachable state with no queued "resize", the bound value agrees with the
    viewport width. -/
theorem innerWidth_agrees (M : RM Win Nat) (hB : M.B = winB "innerWidth" Win.w)
    (hH : M.H = windowHost) (hw : M.WF) {s : RSt Win Nat} (h : RReach M s)
    (hq : ∀ e ∈ s.queue, M.B.listens e = false) : Agree M s.prop s.st.src :=
  ro_machine_quiescent M hw (by rw [hB, hH]; exact innerWidth_covers) h hq

/-- **`bind:innerHeight` agrees with the viewport on the machine** (svelte-window.bind.readonly). -/
theorem innerHeight_agrees (M : RM Win Nat) (hB : M.B = winB "innerHeight" Win.h)
    (hH : M.H = windowHost) (hw : M.WF) {s : RSt Win Nat} (h : RReach M s)
    (hq : ∀ e ∈ s.queue, M.B.listens e = false) : Agree M s.prop s.st.src :=
  ro_machine_quiescent M hw (by rw [hB, hH]; exact innerHeight_covers) h hq

/-- **`bind:devicePixelRatio` does not cover the resize steps**
    (svelte-window.bind.device-pixel-ratio): a change of the device pixel ratio with the same
    viewport size fires nothing, so the bound value keeps the previous ratio. -/
theorem dpr_uncovered (w h : Nat) :
    Uncovered (winB "devicePixelRatio" Win.dpr) ⟨w, h, 1⟩ ⟨w, h, 2⟩ (windowHost.fires ⟨w, h, 1⟩ ⟨w, h, 2⟩) := by
  simp [Uncovered, winB, windowHost]

theorem dpr_not_covers : ¬ Covers (winB "devicePixelRatio" Win.dpr) windowHost :=
  not_covers_of_uncovered (dpr_uncovered 800 600)

/-- **`bind:devicePixelRatio` goes stale on the machine** (svelte-window.bind.device-pixel-ratio):
    for every program on the machine with this binding and the resize steps as host, a window of
    any size moved from a screen of ratio 1 to one of ratio 2 reaches a state with no queued event
    whose bound value is not the ratio. -/
theorem dpr_stale_reachable (M : RM Win Nat) (hB : M.B = winB "devicePixelRatio" Win.dpr)
    (hH : M.H = windowHost) (hs : StrictSrc M) (w h : Nat) :
    ∃ s, RReach M s ∧ s.queue = [] ∧ s.prop = ⟨w, h, 2⟩ ∧ ¬ Agree M s.prop s.st.src :=
  stale_reachable M hs (fun _ => M.B.conv ⟨w, h, 1⟩) ⟨w, h, 1⟩ ⟨w, h, 2⟩ rfl (by
    rw [hB, hH]; exact dpr_uncovered w h)

/-! ## Dimension bindings -/

/-- The horizontal box of an element (CSS box model, in device-independent pixels): the content
    width, the left and right padding and border, the width of a vertical scrollbar, which is
    placed between the padding edge and the border edge and takes its width from the content box
    ([CSS Overflow](https://drafts.csswg.org/css-overflow-3/#scrollbar-gutter-property)), whether
    the element is a non-replaced inline element (`display: inline`), and the device pixel ratio. -/
structure Box where
  cw : Nat
  pl : Nat
  pr : Nat
  bl : Nat
  br : Nat
  sb : Nat
  inl : Bool
  dpr : Nat
  deriving DecidableEq

/-- The border-box width: content, padding, scrollbar and border. -/
def Box.border (b : Box) : Nat := b.cw + b.pl + b.pr + b.sb + b.bl + b.br

/-- `offsetWidth`: the width of the bounding box of the border boxes of the fragments of the
    element's principal box, for inline elements too
    ([CSSOM View](https://drafts.csswg.org/cssom-view/#dom-htmlelement-offsetwidth)). -/
def Box.offset (b : Box) : Nat := b.border

/-- `clientWidth`: zero for an inline box; otherwise "the width of the padding edge excluding the
    width of any rendered scrollbar between the padding edge and the border edge"
    ([CSSOM View](https://drafts.csswg.org/cssom-view/#dom-element-clientwidth)). -/
def Box.client (b : Box) : Nat := if b.inl then 0 else b.cw + b.pl + b.pr

/-- The sizes that Resize Observer observes: its box sizes are those of the element's box, and a
    non-replaced inline element has empty ones ([Resize Observer](https://drafts.csswg.org/resize-observer/#calculate-box-size),
    "Observation will not be triggered by ... non-replaced inline elements";
    [intro](https://drafts.csswg.org/resize-observer/#intro)). The `device-pixel-content-box` size is
    the content box in device pixels. -/
def Box.obsBorder (b : Box) : Nat := if b.inl then 0 else b.border
def Box.obsContent (b : Box) : Nat := if b.inl then 0 else b.cw
def Box.obsDevice (b : Box) : Nat := if b.inl then 0 else b.cw * b.dpr

/-- `contentRect` of a `ResizeObserverEntry`: its `x` is the left padding and its `width` the
    content width; empty for an inline element
    ([Resize Observer](https://drafts.csswg.org/resize-observer/#dom-resizeobserverentry-contentrect)). -/
def Box.contentRect (b : Box) : Nat × Nat := if b.inl then (0, 0) else (b.pl, b.cw)

/-- Resize Observer: an observation of an element is reported when the size of the observed box
    (`border-box`, `content-box` or `device-pixel-content-box`) differs from the last reported one
    ([Resize Observer](https://drafts.csswg.org/resize-observer/#gather-active-observations-h),
    [ResizeObservation](https://drafts.csswg.org/resize-observer/#resizeobservation)). The host
    reports the notifications of each box option as events named after it. -/
def roHost : HostRO Box :=
  ⟨fun p p' => (if p.obsBorder = p'.obsBorder then [] else [⟨"border-box", false⟩]) ++
    (if p.obsContent = p'.obsContent then [] else [⟨"content-box", false⟩]) ++
    (if p.obsDevice = p'.obsDevice then [] else [⟨"device-pixel-content-box", false⟩])⟩

/-- A dimension binding: the box option of its observer, what it assigns and whether it assigns
    at setup (bind.dimensions.element-size: `clientWidth` and `offsetWidth` with a `border-box`
    observer, reading the property, also after insertion; bind.dimensions.resize-observer:
    `contentRect` and `contentBoxSize` with a `content-box` observer, `borderBoxSize` with a
    `border-box` observer, `devicePixelContentBoxSize` with a `device-pixel-content-box`
    observer, reading the entry, nothing before the first report). -/
def dimB {V : Type} (box : String) (f : Box → V) (initial : Bool) : ROBind Box V :=
  ⟨fun e => e.type == box, f, initial, true⟩

/-! ### The event tables -/

/-- **`bind:clientWidth` is not reported when a scrollbar appears**
    (bind.dimensions.element-size): a vertical scrollbar of 15 pixels that appears takes its width
    from the content box; the border box keeps its size, so the `border-box` observer reports
    nothing, while `clientWidth` drops by 15. -/
theorem clientWidth_scrollbar_uncovered :
    Uncovered (dimB "border-box" Box.client true) ⟨100, 10, 10, 1, 1, 0, false, 1⟩
      ⟨85, 10, 10, 1, 1, 15, false, 1⟩
      (roHost.fires ⟨100, 10, 10, 1, 1, 0, false, 1⟩ ⟨85, 10, 10, 1, 1, 15, false, 1⟩) := by
  refine ⟨by decide, ?_⟩
  intro e he
  simp [roHost, Box.obsBorder, Box.obsContent, Box.obsDevice, Box.border] at he
  rcases he with rfl | rfl <;> rfl

theorem clientWidth_not_covers : ¬ Covers (dimB "border-box" Box.client true) roHost :=
  not_covers_of_uncovered clientWidth_scrollbar_uncovered

/-- **`bind:offsetWidth` is not reported for an inline element** (bind.dimensions.element-size):
    the text of a `display: inline` element grows from 8 to 192 pixels; `offsetWidth` follows,
    and Resize Observer observes nothing of an inline element. -/
theorem offsetWidth_inline_uncovered :
    Uncovered (dimB "border-box" Box.offset true) ⟨8, 0, 0, 0, 0, 0, true, 1⟩
      ⟨192, 0, 0, 0, 0, 0, true, 1⟩
      (roHost.fires ⟨8, 0, 0, 0, 0, 0, true, 1⟩ ⟨192, 0, 0, 0, 0, 0, true, 1⟩) := by
  refine ⟨by decide, ?_⟩
  intro e he
  simp [roHost, Box.obsBorder, Box.obsContent, Box.obsDevice] at he

theorem offsetWidth_not_covers : ¬ Covers (dimB "border-box" Box.offset true) roHost :=
  not_covers_of_uncovered offsetWidth_inline_uncovered

/-- **`bind:contentRect` is not reported when only the padding changes**
    (bind.dimensions.resize-observer): `contentRect.x` is the left padding, and a change of the
    padding alone leaves the content box, so the `content-box` observer reports nothing. -/
theorem contentRect_padding_uncovered :
    Uncovered (dimB "content-box" Box.contentRect false) ⟨100, 10, 10, 0, 0, 0, false, 1⟩
      ⟨100, 20, 10, 0, 0, 0, false, 1⟩
      (roHost.fires ⟨100, 10, 10, 0, 0, 0, false, 1⟩ ⟨100, 20, 10, 0, 0, 0, false, 1⟩) := by
  refine ⟨by decide, ?_⟩
  intro e he
  simp [roHost, Box.obsBorder, Box.obsContent, Box.obsDevice, Box.border] at he
  subst he
  rfl

theorem contentRect_not_covers : ¬ Covers (dimB "content-box" Box.contentRect false) roHost :=
  not_covers_of_uncovered contentRect_padding_uncovered

/-! ### On the machine of dimension bindings

`dimSets fromEntry box p0 ss` (`SvelteRender/BindEventsExtBindings.lean`) is what a dimension
binding assigns for the steps `ss`: a resize without a report, or a report of an observer with a
box option and an entry. Here the steps are those of the host: each new box is a resize, followed
by the reports of Resize Observer for it (`roSteps`). -/

/-- The reports of Resize Observer for the change of `b` to `b'`, whose entries are of `b'`. -/
def roReports (b b' : Box) : List (DimStep Box) :=
  (roHost.fires b b').map (fun e => .report e.type b')

/-- The steps of the host for a sequence of boxes, from the box `b` (sec-bind-dimensions: one
    change of the element's size per rendering opportunity). -/
def roSteps : Box → List Box → List (DimStep Box)
  | _, [] => []
  | b, b' :: bs => (.resize b' :: roReports b b') ++ roSteps b' bs

/-- The box after the sequence. -/
def lastBox : Box → List Box → Box
  | b, [] => b
  | _, b' :: bs => lastBox b' bs

theorem dimRun_reports (fe : Bool) (box : String) (p0 b' : Box) (rest : List (DimStep Box)) :
    ∀ evs : List HEv,
      dimRun fe box p0 (evs.map (fun e => DimStep.report e.type b') ++ rest) b' true =
        (evs.filter (fun e => e.type == box)).map (fun _ => b') ++ dimRun fe box p0 rest b' true
  | [] => rfl
  | e :: evs => by
    simp only [List.map_cons, List.cons_append, dimRun, Bool.true_and]
    rw [dimRun_reports fe box p0 b' rest evs]
    by_cases h : (e.type == box) = true
    · simp [h]
    · simp [h]

theorem getLast?_const (b' : Box) : ∀ xs : List HEv, (b' :: xs.map (fun _ => b')).getLast? = some b'
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons]
    rw [List.getLast?_cons_cons]
    exact getLast?_const b' xs

theorem getLast?_map_getD {α : Type} (f : Box → α) (R T : List Box) (x : α) :
    (((R ++ T).getLast?).map f).getD x = ((T.getLast?).map f).getD (((R.getLast?).map f).getD x) := by
  cases hT : T.getLast? with
  | none =>
    have : T = [] := List.getLast?_eq_none_iff.mp hT
    subst this
    simp
  | some t =>
    rw [List.getLast?_append, hT]
    simp

/-- **The last value assigned is that of the current box** (sec-bind-dimensions): when every
    change of `f` between boxes of `S` is reported by the observer of `box`, after any sequence of
    boxes of `S` from `c`, the last value of `f` that `dimRun` assigns, or `f c` when it assigns
    none, is `f` of the current box. -/
theorem dim_tracks {α : Type} (fe : Bool) (box : String) (f : Box → α) (S : Box → Prop)
    (hc : ∀ b b', S b → S b' → f b ≠ f b' → ∃ e ∈ roHost.fires b b', e.type = box) (p0 : Box) :
    ∀ (bs : List Box) (c : Box), S c → (∀ b ∈ bs, S b) →
      (((dimRun fe box p0 (roSteps c bs) c true).getLast?).map f).getD (f c) = f (lastBox c bs)
  | [], c, _, _ => rfl
  | b' :: bs, c, hS, hb => by
    have ih := dim_tracks fe box f S hc p0 bs b' (hb b' (List.mem_cons_self ..))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    simp only [roSteps, List.cons_append, dimRun, roReports]
    rw [dimRun_reports, getLast?_map_getD, lastBox, ← ih]
    congr 1
    by_cases hf : f c = f b'
    · rw [hf]
      generalize (List.filter (fun e => e.type == box) (roHost.fires c b')) = L
      cases L with
      | nil => rfl
      | cons x xs => simp only [List.map_cons, getLast?_const]; rfl
    · obtain ⟨e, he, ht⟩ := hc c b' hS (hb b' (List.mem_cons_self ..)) hf
      have hne : List.filter (fun e => e.type == box) (roHost.fires c b') ≠ [] := by
        intro h0
        have : e ∈ List.filter (fun e => e.type == box) (roHost.fires c b') :=
          List.mem_filter.mpr ⟨he, by simp [ht]⟩
        rw [h0] at this
        cases this
      generalize (List.filter (fun e => e.type == box) (roHost.fires c b')) = L at hne
      cases L with
      | nil => exact absurd rfl hne
      | cons x xs => simp only [List.map_cons, getLast?_const]; rfl

/-- An element-size binding (bind.dimensions.element-size): it assigns the property at setup, so
    the last value it assigned is the property of the current box. -/
theorem elementSize_tracks {α : Type} (f : Box → α) (S : Box → Prop)
    (hc : ∀ b b', S b → S b' → f b ≠ f b' → ∃ e ∈ roHost.fires b b', e.type = "border-box")
    (p0 : Box) (bs : List Box) (h0 : S p0) (hb : ∀ b ∈ bs, S b) :
    ((dimSets false "border-box" p0 (roSteps p0 bs)).getLast?).map f = some (f (lastBox p0 bs)) := by
  have h := dim_tracks false "border-box" f S hc p0 bs p0 h0 hb
  unfold dimSets
  simp only [Bool.false_eq_true, ite_false, List.singleton_append]
  rw [← h]
  cases hT : (dimRun false "border-box" p0 (roSteps p0 bs) p0 true).getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp hT
    rw [this]; rfl
  | some t =>
    have : (p0 :: dimRun false "border-box" p0 (roSteps p0 bs) p0 true) =
        [p0] ++ dimRun false "border-box" p0 (roSteps p0 bs) p0 true := rfl
    rw [this, List.getLast?_append, hT]
    rfl

/-- A resize observer binding (bind.dimensions.resize-observer): the last entry value it assigned,
    or the value at setup when it assigned none, is that of the current box. -/
theorem entry_tracks {α : Type} (box : String) (f : Box → α)
    (hc : ∀ b b', f b ≠ f b' → ∃ e ∈ roHost.fires b b', e.type = box) (p0 : Box) (bs : List Box) :
    (((dimSets true box p0 (roSteps p0 bs)).getLast?).map f).getD (f p0) = f (lastBox p0 bs) := by
  have h := dim_tracks true box f (fun _ => True) (fun b b' _ _ => hc b b') p0 bs p0 trivial
    (fun _ _ => trivial)
  unfold dimSets
  simpa using h

/-- **`bind:offsetWidth` tracks the element when it is not inline** (bind.dimensions.element-size,
    CSSOM View): after every sequence of boxes of an element that is not a non-replaced inline
    element, the last value assigned is the current `offsetWidth`. -/
theorem offsetWidth_tracks_block (p0 : Box) (bs : List Box) (h0 : p0.inl = false)
    (hb : ∀ b ∈ bs, b.inl = false) :
    ((dimSets false "border-box" p0 (roSteps p0 bs)).getLast?).map Box.offset =
      some (lastBox p0 bs).offset :=
  elementSize_tracks Box.offset (fun b => b.inl = false) (fun b b' hS hS' hne =>
    ⟨⟨"border-box", false⟩, by
      have : b.obsBorder ≠ b'.obsBorder := by
        simp only [Box.obsBorder, hS, hS']; exact hne
      simp [roHost, this], rfl⟩) p0 bs h0 hb

/-- **`bind:clientWidth` tracks the element while its scrollbar and borders keep their widths**
    (bind.dimensions.element-size): after every sequence of boxes of an element that is not inline
    and whose scrollbar and borders have a fixed total width `k`, the last value assigned is the
    current `clientWidth`. With a scrollbar that appears or disappears, it is not
    (`clientWidth_scrollbar_stale`). -/
theorem clientWidth_tracks_fixed_gutter (k : Nat) (p0 : Box) (bs : List Box)
    (h0 : p0.inl = false ∧ p0.sb + p0.bl + p0.br = k)
    (hb : ∀ b ∈ bs, b.inl = false ∧ b.sb + b.bl + b.br = k) :
    ((dimSets false "border-box" p0 (roSteps p0 bs)).getLast?).map Box.client =
      some (lastBox p0 bs).client :=
  elementSize_tracks Box.client (fun b => b.inl = false ∧ b.sb + b.bl + b.br = k)
    (fun b b' hS hS' hne =>
    ⟨⟨"border-box", false⟩, by
      have : b.obsBorder ≠ b'.obsBorder := by
        simp only [Box.client, hS.1, hS'.1, Bool.false_eq_true, ↓reduceIte] at hne
        simp only [Box.obsBorder, Box.border, hS.1, hS'.1, Bool.false_eq_true, ↓reduceIte]
        have := hS.2; have := hS'.2
        omega
      simp [roHost, this], rfl⟩) p0 bs h0 hb

/-- **`bind:borderBoxSize` tracks the observed border box** (bind.dimensions.resize-observer). -/
theorem borderBoxSize_tracks (p0 : Box) (bs : List Box) :
    (((dimSets true "border-box" p0 (roSteps p0 bs)).getLast?).map Box.obsBorder).getD p0.obsBorder =
      (lastBox p0 bs).obsBorder :=
  entry_tracks "border-box" Box.obsBorder (fun b b' hne => ⟨⟨"border-box", false⟩, by
    simp [roHost, hne], rfl⟩) p0 bs

/-- **`bind:contentBoxSize` tracks the observed content box** (bind.dimensions.resize-observer). -/
theorem contentBoxSize_tracks (p0 : Box) (bs : List Box) :
    (((dimSets true "content-box" p0 (roSteps p0 bs)).getLast?).map Box.obsContent).getD p0.obsContent =
      (lastBox p0 bs).obsContent :=
  entry_tracks "content-box" Box.obsContent (fun b b' hne => ⟨⟨"content-box", false⟩, by
    simp [roHost, hne], rfl⟩) p0 bs

/-- **`bind:devicePixelContentBoxSize` tracks the content box in device pixels**
    (bind.dimensions.resize-observer), also when only the device pixel ratio changes. -/
theorem devicePixelContentBoxSize_tracks (p0 : Box) (bs : List Box) :
    (((dimSets true "device-pixel-content-box" p0 (roSteps p0 bs)).getLast?).map Box.obsDevice).getD
      p0.obsDevice = (lastBox p0 bs).obsDevice :=
  entry_tracks "device-pixel-content-box" Box.obsDevice (fun b b' hne =>
    ⟨⟨"device-pixel-content-box", false⟩, by simp [roHost, hne], rfl⟩) p0 bs

/-- **`bind:clientWidth` goes stale when a scrollbar appears** (bind.dimensions.element-size): on
    the machine of dimension bindings, after the scrollbar of `clientWidth_scrollbar_uncovered`
    appears, the last value assigned is 120 and the current `clientWidth` is 105. -/
theorem clientWidth_scrollbar_stale :
    ((dimSets false "border-box" ⟨100, 10, 10, 1, 1, 0, false, 1⟩
        (roSteps ⟨100, 10, 10, 1, 1, 0, false, 1⟩ [⟨85, 10, 10, 1, 1, 15, false, 1⟩])).getLast?).map
        Box.client = some 120 ∧
      (lastBox ⟨100, 10, 10, 1, 1, 0, false, 1⟩ [⟨85, 10, 10, 1, 1, 15, false, 1⟩]).client = 105 := by
  decide

/-- **`bind:offsetWidth` goes stale on an inline element** (bind.dimensions.element-size): after
    the text of an inline element grows, the last value assigned is 8 and the current
    `offsetWidth` is 192. -/
theorem offsetWidth_inline_stale :
    ((dimSets false "border-box" ⟨8, 0, 0, 0, 0, 0, true, 1⟩
        (roSteps ⟨8, 0, 0, 0, 0, 0, true, 1⟩ [⟨192, 0, 0, 0, 0, 0, true, 1⟩])).getLast?).map
        Box.offset = some 8 ∧
      (lastBox ⟨8, 0, 0, 0, 0, 0, true, 1⟩ [⟨192, 0, 0, 0, 0, 0, true, 1⟩]).offset = 192 := by
  decide

/-- **`bind:contentRect` goes stale when only the padding changes**
    (bind.dimensions.resize-observer): the content box grows (a report), then the left padding
    changes (none); the last entry value assigned has `x` 10, the current one 20. -/
theorem contentRect_padding_stale :
    ((dimSets true "content-box" ⟨100, 10, 10, 0, 0, 0, false, 1⟩
        (roSteps ⟨100, 10, 10, 0, 0, 0, false, 1⟩
          [⟨120, 10, 10, 0, 0, 0, false, 1⟩, ⟨120, 20, 10, 0, 0, 0, false, 1⟩])).getLast?).map
        Box.contentRect = some (10, 120) ∧
      (lastBox ⟨100, 10, 10, 0, 0, 0, false, 1⟩
          [⟨120, 10, 10, 0, 0, 0, false, 1⟩, ⟨120, 20, 10, 0, 0, 0, false, 1⟩]).contentRect = (20, 120) := by
  decide

end SvelteRender.Rows1112Thr
