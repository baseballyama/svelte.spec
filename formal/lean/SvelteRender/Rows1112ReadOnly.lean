/-
  Annex D.6 (SvelteRender), read-only bindings on the reactivity machine (chapter 11:
  sec-bind-runtime-read-only, sec-bind-media-read-only, sec-bindproperty, sec-bind-focused; chapter
  16: sec-svelte-window, sec-svelte-document).

  `BindEventsIntMedia.lean` modelled read-only bindings with queued events as a separate step system
  (`QSt`). Here the bound value is a source of the machine of Annex D.1: the listener of the binding
  performs [[Set]] of the converted property (a Set of the machine, sec-set), the program runs on the
  machine (its assignments of other state, its flushes and its effects), and the effects that read
  the bound value read it from the machine. The host is a parameter (`HostRO`): the events it queues
  for a change of the property. The program does not assign the bound value (an assignment would
  not change the element, bind.readonly.not-written, and the agreement would end until the next
  event).

  Theorems:

  * `ro_machine_inv`: in every reachable state, the bound value is the converted property (up to the
    [[Equals]] of the bound state), or an event that the binding listens to is queued;
  * `ro_machine_quiescent` (bind.readonly.initial, bind.media.event-table, bind.property.readonly):
    with no such event queued, the bound value is the converted property;
  * `ro_machine_readers` (bind.runtime.update, sec-reactivity-invariant-no-lost-updates): after a
    completed flush with no such event queued, every effect that read the bound value read the
    converted property (up to [[Equals]]);
  * `ro_machine_stale`: a change of the property that fires no listened event leaves the machine,
    and so the bound value, as it was after all its events are dispatched;
  * the HTML transitions that fire no event of the table (`Uncovered`): reloading a media element
    (`duration_reload_uncovered`, `seeking_reload_uncovered`, `videoSize_reload_uncovered`),
    toggling `loop` at the end (`ended_loop_uncovered`), removing the focused element
    (`activeElement_removal_uncovered`), a broken image (`naturalWidth_not_covers`) and the ready
    state of a paused element (`readyState_not_covers`);
  * `Covers` against host models that fire, for any change, the event the external standard names
    for it (`windowSize_covers`, `online_covers`, `fullscreen_covers`, `pointerLock_covers`,
    `visibility_covers`): table checks against assumed hosts.

  The steps include the other operations of the machine (`MOp`: effects created, destroyed, paused,
  resumed, suspended, and a Get). The host models are readings of the external standards, not
  formalizations of them.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-readonly.
-/
import SvelteReactivity
import SvelteRender.BindEventsIntMedia
import SvelteRender.BindEventsIntFocus
import SvelteRender.Rows1112Frame

namespace SvelteRender.Rows1112

open SvelteRender.BindEventsExt SvelteRender.BindEventsInt
open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Inhabited V] [DecidableEq V] {P : Type}

/-- A read-only binding on the machine (sec-bind-runtime-read-only): the graph, the source of the
    bound value, the binding (`ROBind`: its event table and conversion) and the host (`HostRO`). -/
structure RM (P V : Type) where
  g : Graph V
  src : Nat
  B : ROBind P V
  H : HostRO P

/-- The state: the machine, the property, and the events queued by the host. -/
structure RSt (P V : Type) where
  st : St V
  prop : P
  queue : List HEv

/-- A step: an assignment of another source by the program (sec-set), a change of the property by
    the host (which queues the events of `HostRO.fires`), the dispatch of the first queued event
    (whose listener, if the binding listens to it, performs [[Set]] of the converted property read
    at that time, bind.runtime.update), a flush (sec-flush), or another operation of the machine
    (`MOp`: the creation, destruction, pausing, resumption and suspension of effects, and a Get,
    sec-createeffect, sec-destroyeffect, sec-pauseeffect, sec-resumeeffect,
    sec-suspendownedeffects, sec-resumeownedeffects, sec-get). -/
inductive RStep (P V : Type) where
  | prog (i : Nat) (v : V)
  | change (p : P)
  | dispatch
  | flush (n : Nat)
  | op (o : MOp)

/-- The machine after a flush, whatever its outcome (sec-flush). -/
def flushR (g : Graph V) (n : Nat) (st : St V) : St V :=
  match flush g n st with
  | .ok st' => st'
  | .depthExceeded st' => st'
  | .error st' => st'

/-- One step (sec-bind-runtime-read-only). -/
def rStepM (M : RM P V) (s : RSt P V) : RStep P V → RSt P V
  | .prog i v => if i = M.src then s else { s with st := SvelteReactivity.set M.g s.st i v }
  | .change p => { s with prop := p, queue := s.queue ++ M.H.fires s.prop p }
  | .dispatch => match s.queue with
    | [] => s
    | e :: q =>
      if M.B.listens e then { s with st := SvelteReactivity.set M.g s.st M.src (M.B.conv s.prop), queue := q }
      else { s with queue := q }
  | .flush n => { s with st := flushR M.g n s.st }
  | .op o => { s with st := mOp M.g s.st o }

/-- The reachable states: the setup assigns the converted property (bind.readonly.initial: the
    initial value of the bound state is it), then any steps. -/
inductive RReach (M : RM P V) : RSt P V → Prop
  | init (vals : Nat → V) (p0 : P) (h : vals M.src = M.B.conv p0) :
      RReach M ⟨SvelteReactivity.init M.g vals, p0, []⟩
  | step {s : RSt P V} (x : RStep P V) : RReach M s → RReach M (rStepM M s x)

/-- The hypotheses on the program: no effect writes the bound value, and no effect has a
    teardown. -/
structure RM.WF (M : RM P V) : Prop where
  noWrite : ∀ e, NoWriteAt M.src (M.g.eff e)
  td : ∀ e deps, M.g.teardown e deps = none

/-- The bound value agrees with the converted property: it is that value, or [[Equals]] of the
    bound state finds them equal (then Set of the converted property changes nothing, sec-set). -/
def Agree (M : RM P V) (p : P) (σ : Src V) : Prop :=
  σ.val M.src = M.B.conv p ∨ M.g.srcEquals M.src (M.B.conv p) (σ.val M.src) = true

/-- The invariant: no teardown, and the bound value agrees with the property or an event that the
    binding listens to is queued. -/
def RInvM (M : RM P V) (s : RSt P V) : Prop :=
  DOk (fun σ _ => Agree M s.prop σ ∨ ∃ e ∈ s.queue, M.B.listens e = true) 0 s.st

theorem flushR_dok (M : RM P V) (hw : M.WF) (Q : Prop) (n : Nat) (p : P) {st : St V}
    (h : DOk (fun σ _ => Agree M p σ ∨ Q) 0 st) :
    DOk (fun σ _ => Agree M p σ ∨ Q) 0 (flushR M.g n st) := by
  have hR : ∀ e st, DOk (fun σ (_ : List (Dep V)) => Agree M p σ ∨ Q) 0 st →
      Agree M p (runEff M.g e st).src ∨ Q := by
    intro e st h
    have hv := (runEff_src_other M.g e M.src (hw.noWrite e) st).1
    unfold Agree; rw [hv]; exact h.p
  have hP0 : ∀ σ (deps : List (Dep V)), (Agree M p σ ∨ Q) → (Agree M p σ ∨ Q) := fun _ _ h => h
  unfold flushR
  cases hf : flush M.g n st with
  | ok st' => exact dok_flushOk M.g hw.td hP0 hR n st st' h hf
  | depthExceeded st' => exact dok_flushDepth M.g hw.td hP0 hR n st st' h hf
  | error st' => exact dok_flushError M.g hw.td hP0 hR n st st' h hf

theorem set_td' (g : Graph V) (st : St V) (i : Nat) (v : V) :
    (SvelteReactivity.set g st i v).td = st.td := by
  unfold SvelteReactivity.set; split
  · rfl
  · simp [mark]

/-- **The invariant of a read-only binding on the machine** (bind.readonly.initial,
    bind.media.event-table): when the event table covers the host, in every reachable state the
    bound value agrees with the converted property, or an event that the binding listens to is
    queued. -/
theorem ro_machine_inv (M : RM P V) (hw : M.WF) (hc : Covers M.B M.H) {s : RSt P V}
    (h : RReach M s) : RInvM M s := by
  induction h with
  | init vals p0 h0 =>
    exact ⟨.inl (.inl h0), fun _ => rfl⟩
  | step x _ ih =>
    rename_i s _
    cases x with
    | prog i v =>
      simp only [rStepM]
      split
      · exact ih
      · rename_i hi
        refine ⟨?_, fun e => by rw [set_td']; exact ih.td e⟩
        have hv := (set_src_other M.g s.st i M.src v (Ne.symm hi)).1
        show Agree M s.prop (SvelteReactivity.set M.g s.st i v).src ∨ _
        unfold Agree; rw [hv]; exact ih.p
    | change p =>
      simp only [rStepM]
      refine ⟨?_, ih.td⟩
      show Agree M p s.st.src ∨ ∃ e ∈ s.queue ++ M.H.fires s.prop p, M.B.listens e = true
      by_cases hv : M.B.conv s.prop = M.B.conv p
      · rcases ih.p with h | ⟨e, he, hl⟩
        · left; unfold Agree at h ⊢; rw [← hv]; exact h
        · right; exact ⟨e, List.mem_append_left _ he, hl⟩
      · obtain ⟨e, he, hl⟩ := hc _ _ hv
        right; exact ⟨e, List.mem_append_right _ he, hl⟩
    | dispatch =>
      simp only [rStepM]
      split
      · exact ih
      · rename_i e q hq
        split
        · refine ⟨.inl ?_, fun y => by rw [set_td']; exact ih.td y⟩
          show Agree M s.prop (SvelteReactivity.set M.g s.st M.src (M.B.conv s.prop)).src
          unfold Agree
          by_cases hc' : M.g.srcEquals M.src (M.B.conv s.prop) (s.st.src.val M.src) = true
          · rw [set_eq_self M.g s.st M.src _ hc']; exact .inr hc'
          · left; unfold SvelteReactivity.set; simp [hc', mark]
        · rename_i hl
          refine ⟨?_, ih.td⟩
          rcases ih.p with h | ⟨e', he', hl'⟩
          · exact .inl h
          · rw [hq] at he'
            rcases List.mem_cons.mp he' with h' | h'
            · subst h'; simp [hl'] at hl
            · exact .inr ⟨e', h', hl'⟩
    | flush n =>
      simp only [rStepM]
      exact flushR_dok M hw _ n s.prop ih
    | op o =>
      simp only [rStepM]
      refine dok_mOp M.g hw.td (fun _ _ h => h) (fun e st h => ?_) s.st ih o
      have hv := (runEff_src_other M.g e M.src (hw.noWrite e) st).1
      show Agree M s.prop (runEff M.g e st).src ∨ _
      unfold Agree; rw [hv]; exact h.p

/-- **Quiescence on the machine** (bind.readonly.initial, bind.media.event-table,
    bind.property.readonly, bind.focused): when the event table covers the host, in every reachable
    state in which no event that the binding listens to is queued, the bound value agrees with the
    converted property. -/
theorem ro_machine_quiescent (M : RM P V) (hw : M.WF) (hc : Covers M.B M.H) {s : RSt P V}
    (h : RReach M s) (hq : ∀ e ∈ s.queue, M.B.listens e = false) : Agree M s.prop s.st.src := by
  rcases (ro_machine_inv M hw hc h).p with h | ⟨e, he, hl⟩
  · exact h
  · rw [hq e he] at hl; cases hl

theorem rreach_reachable (M : RM P V) {s : RSt P V} (h : RReach M s) : Reachable M.g s.st := by
  induction h with
  | init vals p0 _ => exact .init vals
  | step x _ ih =>
    rename_i s _
    cases x with
    | prog i v => simp only [rStepM]; split
                  · exact ih
                  · exact .set _ _ ih
    | change p => exact ih
    | dispatch =>
      simp only [rStepM]; split
      · exact ih
      · split
        · exact .set _ _ ih
        · exact ih
    | flush n =>
      simp only [rStepM, flushR]
      cases hf : flush M.g n s.st with
      | ok st' => exact .flushOk n ih hf
      | depthExceeded st' => exact .flushDepth n ih hf
      | error st' => exact .flushError n ih hf
    | op o => exact mOp_reach ih o

/-- **Readers see the property after a flush** (bind.runtime.update: readers of the bound value are
    updated as for any other assignment; sec-reactivity-invariant-no-lost-updates): from a reachable
    state, after a completed flush, with no event that the binding listens to queued, every effect
    that exists, is not inert, was not dropped and did not throw, and that read the bound value,
    recorded a value that agrees with the converted property. -/
theorem ro_machine_readers (M : RM P V) (hw : M.WF) (hc : Covers M.B M.H) (hg : M.g.Acyclic)
    (hrm : M.g.Std) {s : RSt P V} (h : RReach M s) (hq : ∀ e ∈ s.queue, M.B.listens e = false)
    (n : Nat) {st' : St V} (hf : flush M.g n s.st = .ok st') (e : Nat) (he : e < M.g.nEff)
    (hl : st'.live e = true) (hh : e ∉ st'.held) (hs : st'.susp e = false) (hfl : e ∉ st'.failed)
    (d : Dep V) (hd : d ∈ st'.effDeps e) (hds : d.sig = .src M.src) :
    d.val = M.B.conv s.prop ∨ M.g.srcEquals M.src (M.B.conv s.prop) d.val = true := by
  have hr := rreach_reachable M h
  have hinv := ro_machine_inv M hw hc h
  have h' := flushR_dok M hw _ n s.prop hinv
  simp only [flushR, hf] at h'
  obtain ⟨_, _, hdeps, _, _⟩ := SvelteReactivity.no_lost_updates hg hrm hr n hf e he hl hh (.inl hs) hfl
  have hv := (hdeps d hd).2.1
  rw [hds] at hv
  simp only [trueVal] at hv
  rw [hv]
  rcases h'.p with h1 | ⟨e', he', hl'⟩
  · exact h1
  · rw [hq e' he'] at hl'; cases hl'

/-! ## Transitions that no listened event reports: the bound value goes stale -/

/-- The first `k` dispatches (bind.runtime.update). -/
def dispatchN (M : RM P V) : Nat → RSt P V → RSt P V
  | 0, s => s
  | k + 1, s => dispatchN M k (rStepM M s .dispatch)

theorem dispatchN_unlistened (M : RM P V) :
    ∀ (evs : List HEv) (s : RSt P V), s.queue = evs → (∀ e ∈ evs, M.B.listens e = false) →
      (dispatchN M evs.length s).st = s.st ∧ (dispatchN M evs.length s).queue = [] ∧
      (dispatchN M evs.length s).prop = s.prop
  | [], s, hq, _ => ⟨rfl, hq, rfl⟩
  | e :: evs, s, hq, hl => by
    simp only [List.length_cons, dispatchN]
    have h1 : rStepM M s .dispatch = { s with queue := evs } := by
      simp only [rStepM, hq, hl e (List.mem_cons_self ..)]; rfl
    rw [h1]
    exact dispatchN_unlistened M evs _ rfl (fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- **A change that fires no listened event leaves the bound value stale**
    (bind.readonly.initial, bind.media.event-table: the binding assigns after its events, and only
    then): from any state with no queued event, when the host changes the property from `p` to
    `p'` firing only events that the binding does not listen to, after all of them are dispatched
    no event is queued, the property is `p'`, and the machine, with the bound value, is exactly
    as before the change. With `ro_machine_quiescent` before the change, the bound value is then
    the converted old property, not the new one. -/
theorem ro_machine_stale (M : RM P V) (s : RSt P V) (hq : s.queue = []) (p' : P)
    (hu : ∀ e ∈ M.H.fires s.prop p', M.B.listens e = false) :
    (dispatchN M (M.H.fires s.prop p').length (rStepM M s (.change p'))).st = s.st ∧
    (dispatchN M (M.H.fires s.prop p').length (rStepM M s (.change p'))).queue = [] ∧
    (dispatchN M (M.H.fires s.prop p').length (rStepM M s (.change p'))).prop = p' := by
  have := dispatchN_unlistened M (M.H.fires s.prop p') (rStepM M s (.change p'))
    (by simp [rStepM, hq]) hu
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- The table does not report the change of `p` to `p'` that fires `evs`: the converted values
    differ and the binding listens to none of the events. -/
def Uncovered (B : ROBind P V) (p p' : P) (evs : List HEv) : Prop :=
  B.conv p ≠ B.conv p' ∧ ∀ e ∈ evs, B.listens e = false

/-- A host that fires `evs` for the change of `p` to `p'` does not satisfy `Covers` when that
    change is `Uncovered`. -/
theorem not_covers_of_uncovered {B : ROBind P V} {H : HostRO P} {p p' : P}
    (hu : Uncovered B p p' (H.fires p p')) : ¬ Covers B H := by
  intro hc
  obtain ⟨e, he, hl⟩ := hc p p' hu.1
  rw [hu.2 e he] at hl; cases hl

/-! ### HTML transitions that the event table does not report

Each relation below lists transitions of the external standard with the events they fire (a
transition may happen in several ways). They are readings of HTML, cited at each definition, not
formalizations of it; no test runs them (jsdom implements neither media loading nor the focus fixup
of removed elements as browsers do). -/

/-- HTML, media elements: `duration` changes with "durationchange", except in the media element
    load algorithm, which sets it to NaN and "will not fire a durationchange event for this
    particular change of the duration" (it queues "emptied", and "abort" while loading)
    ([HTML](https://html.spec.whatwg.org/multipage/media.html#media-element-load-algorithm)). -/
def durationHTML (nan : Nat) (p p' : Nat) (evs : List HEv) : Prop :=
  p ≠ p' ∧ (evs = [⟨"durationchange", false⟩] ∨
    (p' = nan ∧ (evs = [⟨"emptied", false⟩] ∨ evs = [⟨"abort", false⟩, ⟨"emptied", false⟩])))

/-- **`bind:duration`: a reload is not reported** (bind.media.event-table): reloading a media
    element whose duration was known sets it to NaN with "emptied", which the table
    (« `durationchange` ») does not list. -/
theorem duration_reload_uncovered (nan d : Nat) (hd : d ≠ nan) :
    durationHTML nan d nan [⟨"emptied", false⟩] ∧
      Uncovered (roByName "duration" : ROBind Nat Nat) d nan [⟨"emptied", false⟩] :=
  ⟨⟨hd, .inr ⟨rfl, .inl rfl⟩⟩, by simp [Uncovered, roByName, roEvents, hd]⟩

/-- HTML, `seeking`: a seek sets it to true and fires "seeking"; the end of the seek sets it to
    false and fires "timeupdate" and "seeked"; the media element load algorithm sets it to false
    ("If seeking is true, set it to false") and fires "emptied" (and "timeupdate" only if the
    official playback position changed, "abort" while loading)
    ([HTML](https://html.spec.whatwg.org/multipage/media.html#media-element-load-algorithm),
    [seeking](https://html.spec.whatwg.org/multipage/media.html#dom-media-seek)). -/
def seekingHTML (p p' : Bool) (evs : List HEv) : Prop :=
  p ≠ p' ∧ ((p' = true ∧ evs = [⟨"seeking", false⟩]) ∨
    (p' = false ∧ (evs = [⟨"timeupdate", false⟩, ⟨"seeked", false⟩] ∨ evs = [⟨"emptied", false⟩] ∨
      evs = [⟨"emptied", false⟩, ⟨"timeupdate", false⟩])))

/-- **`bind:seeking`: a reload during a seek is not reported** (bind.media.event-table): the load
    algorithm sets `seeking` to false with "emptied", which the table (« `seeking`, `seeked` »)
    does not list. -/
theorem seeking_reload_uncovered :
    seekingHTML true false [⟨"emptied", false⟩] ∧
      Uncovered (roByName "seeking" : ROBind Bool Bool) true false [⟨"emptied", false⟩] :=
  ⟨⟨by decide, .inr ⟨rfl, .inr (.inl rfl)⟩⟩, by simp [Uncovered, roByName, roEvents]⟩

/-- HTML, `videoWidth` and `videoHeight`: they return 0 while `readyState` is HAVE_NOTHING, and
    "resize" is fired for a change of the natural size only "if the element's readyState attribute
    is not HAVE_NOTHING"; the load algorithm sets `readyState` to HAVE_NOTHING and fires "emptied"
    ([HTML](https://html.spec.whatwg.org/multipage/media.html#dom-video-videowidth)). -/
def videoSizeHTML (p p' : Nat) (evs : List HEv) : Prop :=
  p ≠ p' ∧ (evs = [⟨"resize", false⟩] ∨ (p' = 0 ∧ evs = [⟨"emptied", false⟩]))

/-- **`bind:videoWidth` and `bind:videoHeight`: a reload is not reported**
    (bind.media.event-table): they drop to 0 with "emptied", which the table (« `resize` ») does
    not list. -/
theorem videoSize_reload_uncovered (name : String) (hn : name = "videoWidth" ∨ name = "videoHeight")
    (w : Nat) (hw : w ≠ 0) :
    videoSizeHTML w 0 [⟨"emptied", false⟩] ∧
      Uncovered (roByName name : ROBind Nat Nat) w 0 [⟨"emptied", false⟩] := by
  refine ⟨⟨hw, .inr ⟨rfl, rfl⟩⟩, by simp [roByName, hw], ?_⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  rcases hn with rfl | rfl <;> simp [roByName, roEvents]

/-- HTML, `ended`: it is true when the element "has ended playback", which requires that "the
    media element does not have a loop attribute specified"; adding or removing the `loop`
    attribute fires no event, so at the end of the resource it flips `ended` without one
    ([HTML](https://html.spec.whatwg.org/multipage/media.html#ended-playback)). Reaching the end
    fires "timeupdate" and "ended"; leaving it by a seek fires "timeupdate". -/
def endedHTML (p p' : Bool) (evs : List HEv) : Prop :=
  p ≠ p' ∧ ((p' = true ∧ evs = [⟨"timeupdate", false⟩, ⟨"ended", false⟩]) ∨
    (p' = false ∧ evs = [⟨"timeupdate", false⟩]) ∨ evs = [])

/-- **`bind:ended`: toggling `loop` at the end is not reported** (bind.media.event-table). -/
theorem ended_loop_uncovered (p : Bool) :
    endedHTML p (!p) [] ∧ Uncovered (roByName "ended" : ROBind Bool Bool) p (!p) [] := by
  cases p <;> simp [endedHTML, Uncovered, roByName]

/-- HTML, the focused area of a document: the focus update steps fire "focusout" (with the new
    element as `relatedTarget`) and "focusin" when focus moves between elements, and "focusout"
    with a null `relatedTarget` when it moves to the viewport; when the focused element is removed
    from the document, the "focus fixup" designates the viewport, a synchronous fixup that "will
    not fire blur or change events" (nor "focusout")
    ([HTML](https://html.spec.whatwg.org/multipage/webappapis.html#update-the-rendering),
    [focus update steps](https://html.spec.whatwg.org/multipage/interaction.html#focus-update-steps)).
    The property is the active element (`none`: the body). -/
def activeHTML (p p' : Option Nat) (evs : List HEv) : Prop :=
  p ≠ p' ∧ ((∃ k, p' = some k ∧ evs = (if p.isSome then [⟨"focusout", false⟩] else []) ++ [⟨"focusin", false⟩]) ∨
    (p' = none ∧ (evs = [⟨"focusout", true⟩] ∨ evs = [])))

/-- **`bind:activeElement`: removing the focused element is not reported**
    (svelte-document.bind.active-element): the bound value keeps the removed element. -/
theorem activeElement_removal_uncovered (k : Nat) :
    activeHTML (some k) none [] ∧
      Uncovered (roByName "activeElement" : ROBind (Option Nat) (Option Nat)) (some k) none [] := by
  simp [activeHTML, Uncovered, roByName]

/-! ### Table checks against host models

The hosts below fire, for every change of the property, the event that the external standard
names for it. `Covers` for them checks the event table against these models, which are
assumptions about the external standards (each the event it names for any change), not models of
every transition of them. -/

/-- A host that fires the events `evs` for every change of the property. -/
def anyChange {P : Type} [DecidableEq P] (evs : List HEv) : HostRO P :=
  ⟨fun p p' => if p = p' then [] else evs⟩

/-- CSSOM View: "resize" is fired at the window when the size of the viewport changes, which is
    what `innerWidth` and `innerHeight` return
    ([CSSOM View](https://drafts.csswg.org/cssom-view/#resizing-viewports)). -/
def windowSizeHost {P : Type} [DecidableEq P] : HostRO P := anyChange [⟨"resize", false⟩]

/-- HTML, `navigator.onLine`: "online" or "offline" is fired at the window when it changes
    ([HTML](https://html.spec.whatwg.org/multipage/system-state.html#navigator.online)). -/
def onlineHost : HostRO Bool :=
  ⟨fun p p' => if p = p' then [] else if p' then [⟨"online", false⟩] else [⟨"offline", false⟩]⟩

/-- Fullscreen API: "fullscreenchange" is fired when the fullscreen element changes
    ([Fullscreen](https://fullscreen.spec.whatwg.org/#run-the-fullscreen-steps)). -/
def fullscreenHost {P : Type} [DecidableEq P] : HostRO P := anyChange [⟨"fullscreenchange", false⟩]

/-- Pointer Lock: "pointerlockchange" is fired when the pointer lock element changes
    ([Pointer Lock](https://w3c.github.io/pointerlock/#pointerlockchange-and-pointerlockerror-events)). -/
def pointerLockHost {P : Type} [DecidableEq P] : HostRO P := anyChange [⟨"pointerlockchange", false⟩]

/-- Page Visibility: "visibilitychange" is fired at the document when the visibility state changes
    ([HTML](https://html.spec.whatwg.org/multipage/interaction.html#update-the-visibility-state)). -/
def visibilityHost {P : Type} [DecidableEq P] : HostRO P := anyChange [⟨"visibilitychange", false⟩]

/-- HTML, images: when the image data of an `img` changes, "load" is fired if the new image is
    available and "error" if it is broken, whose natural width is 0
    ([HTML](https://html.spec.whatwg.org/multipage/images.html#update-the-image-data)). The property
    is the natural width. -/
def naturalHost : HostRO Nat :=
  ⟨fun p p' => if p = p' then [] else if p' = 0 then [⟨"error", false⟩] else [⟨"load", false⟩]⟩

/-- HTML, the ready state of a media element that is paused (not potentially playing): the events
    of the table of "ready states"
    ([HTML](https://html.spec.whatwg.org/multipage/media.html#ready-states)): HAVE_NOTHING (0) to
    HAVE_METADATA (1) fires "loadedmetadata"; HAVE_METADATA to HAVE_CURRENT_DATA (2) or more fires
    "loadeddata" the first time only (`first`); rising to HAVE_FUTURE_DATA (3) fires "canplay", to
    HAVE_ENOUGH_DATA (4) "canplay" (from 2 or less) and "canplaythrough"; dropping to HAVE_NOTHING
    (the load algorithm) fires "emptied"; dropping from 3 or more to 2 or less fires nothing for a
    paused element ("timeupdate" and "waiting" only for a potentially playing one). -/
def readyHost (first : Bool) : HostRO Nat :=
  ⟨fun p p' =>
    if p = p' then []
    else if p' = 0 then [⟨"emptied", false⟩]
    else if p = 0 ∧ p' = 1 then [⟨"loadedmetadata", false⟩]
    else if p' < p then []
    else (if p = 1 ∧ first then [⟨"loadeddata", false⟩] else []) ++
      (if p' = 3 ∧ p ≤ 2 then [⟨"canplay", false⟩] else []) ++
      (if p' = 4 then (if p ≤ 2 then [⟨"canplay", false⟩] else []) ++ [⟨"canplaythrough", false⟩] else [])⟩

/-- `bind:innerWidth` and `bind:innerHeight` against the CSSOM View host (svelte-window.bind.readonly). -/
theorem windowSize_covers {P : Type} [DecidableEq P] (name : String)
    (hn : name = "innerWidth" ∨ name = "innerHeight") :
    Covers (roByName name : ROBind P P) windowSizeHost := by
  intro p p' hne
  refine ⟨⟨"resize", false⟩, ?_, by rcases hn with rfl | rfl <;> simp [roByName, roEvents]⟩
  simp only [windowSizeHost, anyChange, roByName, id] at hne ⊢
  simp [hne]

/-- `bind:online` against the HTML host (svelte-window.bind.readonly). -/
theorem online_covers : Covers (roByName "online" : ROBind Bool Bool) onlineHost := by
  intro p p' hne
  cases p <;> cases p' <;> simp_all [onlineHost, roByName, roEvents]

/-- `bind:fullscreenElement` against the Fullscreen host (svelte-document.bind). -/
theorem fullscreen_covers {P : Type} [DecidableEq P] :
    Covers (roByName "fullscreenElement" : ROBind P P) fullscreenHost := by
  intro p p' hne
  refine ⟨⟨"fullscreenchange", false⟩, ?_, by simp [roByName, roEvents]⟩
  simp only [fullscreenHost, anyChange, roByName, id] at hne ⊢
  simp [hne]

/-- `bind:pointerLockElement` against the Pointer Lock host (svelte-document.bind). -/
theorem pointerLock_covers {P : Type} [DecidableEq P] :
    Covers (roByName "pointerLockElement" : ROBind P P) pointerLockHost := by
  intro p p' hne
  refine ⟨⟨"pointerlockchange", false⟩, ?_, by simp [roByName, roEvents]⟩
  simp only [pointerLockHost, anyChange, roByName, id] at hne ⊢
  simp [hne]

/-- `bind:visibilityState` against the Page Visibility host (svelte-document.bind). -/
theorem visibility_covers {P : Type} [DecidableEq P] :
    Covers (roByName "visibilityState" : ROBind P P) visibilityHost := by
  intro p p' hne
  refine ⟨⟨"visibilitychange", false⟩, ?_, by simp [roByName, roEvents]⟩
  simp only [visibilityHost, anyChange, roByName, id] at hne ⊢
  simp [hne]

/-- **`bind:naturalWidth` does not cover HTML** (bind.natural-size): an image that becomes broken
    (natural width 0) fires "error", which the table (« `load` ») does not list, so the bound value
    keeps the previous width. -/
theorem naturalWidth_not_covers : ¬ Covers (roByName "naturalWidth" : ROBind Nat Nat) naturalHost :=
  not_covers_of_uncovered (p := 100) (p' := 0) (by simp [Uncovered, naturalHost, roByName, roEvents])

/-- **`bind:readyState` does not cover HTML** (bind.media.event-table): the ready state of a paused
    media element that drops from HAVE_FUTURE_DATA to HAVE_CURRENT_DATA, or rises from
    HAVE_METADATA to HAVE_CURRENT_DATA a second time, changes without any event. -/
theorem readyState_not_covers :
    ¬ Covers (roByName "readyState" : ROBind Nat Nat) (readyHost true) ∧
      ¬ Covers (roByName "readyState" : ROBind Nat Nat) (readyHost false) :=
  ⟨not_covers_of_uncovered (p := 3) (p' := 2) (by simp [Uncovered, readyHost, roByName]),
    not_covers_of_uncovered (p := 1) (p' := 2) (by simp [Uncovered, readyHost, roByName])⟩

/-- **`bind:focused` on the machine** (bind.focused): the read-only binding of `focused` on the
    focus host of `SvelteRender/BindEventsIntFocus.lean` satisfies `Covers`, so
    `ro_machine_quiescent` applies to it. -/
theorem focused_machine_quiescent {g : Graph Bool} (src : Nat)
    (hw : (⟨g, src, focusedB, focusHost⟩ : RM Bool Bool).WF) {s : RSt Bool Bool}
    (h : RReach ⟨g, src, focusedB, focusHost⟩ s)
    (hq : ∀ e ∈ s.queue, focusedB.listens e = false) :
    s.st.src.val src = s.prop ∨ g.srcEquals src s.prop (s.st.src.val src) = true :=
  ro_machine_quiescent ⟨g, src, focusedB, focusHost⟩ hw focus_covers h hq

end SvelteRender.Rows1112
