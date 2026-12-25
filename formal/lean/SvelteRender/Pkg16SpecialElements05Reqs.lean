/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: the requirements of the bindings of
  `svelte:window` and `svelte:document`, for every program (`App`) and every state that a page
  reaches (`Reach`).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements05Flush

namespace SvelteRender.Pkg16SpecialElements05

open SvelteReactivity
open SvelteRender.BindEventsExt (HEv roEvents)

set_option linter.unusedSectionVars false

/-- A fold with a fact that each step establishes and the other steps keep. -/
theorem foldl_facts_mem {α β : Type} {f : β → α → β} {I : β → Prop} {F : β → α → Prop} :
    ∀ (l : List α) (b : β), I b → (∀ b a, a ∈ l → I b → I (f b a) ∧ F (f b a) a ∧ ∀ a', F b a' → F (f b a) a') →
    I (l.foldl f b) ∧ ∀ a, (a ∈ l ∨ F b a) → F (l.foldl f b) a
  | [], _, hb, _ => ⟨hb, fun _ h => h.resolve_left (by simp)⟩
  | x :: l, b, hb, hs => by
    obtain ⟨h1, h2, h3⟩ := hs b x (by simp) hb
    obtain ⟨h4, h5⟩ := foldl_facts_mem l (f b x) h1 (fun b a ha => hs b a (List.mem_cons_of_mem _ ha))
    refine ⟨h4, fun a ha => h5 a ?_⟩
    rcases ha with ha | ha
    · rcases List.mem_cons.mp ha with ha | ha
      · subst ha; exact .inr h2
      · exact .inl ha
    · exact .inr (h3 a ha)

section
variable {A : App} (hw : A.WF)
include hw

/-! ## A dispatched event -/

/-- The listeners of a dispatched event: each binding that listens for it and whose listener is
    there assigns the property to its variable; no property, no other variable and no listener
    changes. -/
theorem fire_facts (t : Target) (e : HEv) (st : St W) :
    (∀ c, c ≠ .hist → (∀ k, c ≠ .scr k ∧ c ≠ .tim k) → cel (fire A t e st) c = cel st c) ∧
    (∀ i, (∀ k, k < A.nB → cel st (.lis k) = flag true → (A.b k).p.listens t e = true → (A.b k).x ≠ i) →
      vr (fire A t e st) i = vr st i) ∧
    (∀ k, k < A.nB → cel st (.lis k) = flag true → (A.b k).p.listens t e = true →
      vr (fire A t e st) (A.b k).x = cel st (.prop (A.b k).p) ∧
      ((A.b k).p.isScroll = true → cel (fire A t e st) (.scr k) = flag true)) ∧
    Hf st (fire A t e st) ∧ hst (fire A t e st) = hst (fired (A := A) t e st) := by
  have h0 : (∀ c, c ≠ .hist → cel (fired (A := A) t e st) c = cel st c) ∧
      (∀ i, vr (fired (A := A) t e st) i = vr st i) ∧ Hf st (fired (A := A) t e st) := by
    unfold fired; split
    · exact ⟨fun c hc => by rw [put_cel hw, ite_eq_right hc], fun i => put_vr hw _ _ _ i, put_hf _ _ _⟩
    · exact ⟨fun _ _ => rfl, fun _ => rfl, Hf.refl _⟩
  have key := foldl_facts_mem
    (f := fun s k => if cel s (.lis k) = flag true ∧ (A.b k).p.listens t e = true then handler A k s else s)
    (I := fun s => (∀ c, c ≠ .hist → (∀ k, c ≠ .scr k ∧ c ≠ .tim k) → cel s c = cel st c) ∧
      (∀ i, (∀ k, k < A.nB → cel st (.lis k) = flag true → (A.b k).p.listens t e = true → (A.b k).x ≠ i) →
        vr s i = vr st i) ∧ Hf st s ∧ hst s = hst (fired (A := A) t e st))
    (F := fun s k => k < A.nB → cel st (.lis k) = flag true → (A.b k).p.listens t e = true →
      vr s (A.b k).x = cel st (.prop (A.b k).p) ∧ ((A.b k).p.isScroll = true → cel s (.scr k) = flag true))
    (List.range A.nB) (fired (A := A) t e st) ⟨fun c h _ => h0.1 c h, fun i _ => h0.2.1 i, h0.2.2, rfl⟩
    (fun s j hj ⟨i1, i2, i3, i4⟩ => by
      have hj := List.mem_range.mp hj
      have hlis : cel s (.lis j) = cel st (.lis j) := i1 _ (by simp) (by simp)
      split
      · rename_i hl
        refine ⟨⟨fun c h1 h2 => ?_, fun i hi => ?_, i3.trans (handler_hf j s), ?_⟩, fun _ _ _ => ⟨?_, fun hs => ?_⟩,
          fun k hF hk h1 h2 => ⟨?_, fun hs => ?_⟩⟩
        · rw [handler_cel hw, ite_eq_right (fun h => (h2 j).1 h.2), ite_eq_right (fun h => (h2 j).2 h.2)]
          exact i1 c h1 h2
        · rw [handler_vr hw, ite_eq_right (fun h => hi j hj (by rw [← hlis]; exact hl.1) hl.2 h.symm)]
          exact i2 i hi
        · rw [← i4]; unfold hst; rw [handler_cel hw]; simp
        · rw [handler_vr hw, ite_eq_left rfl]; exact i1 _ (by simp) (by simp)
        · rw [handler_cel hw, ite_eq_left ⟨hs, rfl⟩]
        · rw [handler_vr hw]
          by_cases hx : (A.b k).x = (A.b j).x
          · have := hw.inj k j hk hj hx; subst this
            rw [ite_eq_left rfl]; exact i1 _ (by simp) (by simp)
          · rw [ite_eq_right hx]; exact (hF hk h1 h2).1
        · rw [handler_cel hw]
          split
          · rfl
          · rw [ite_eq_right (by simp)]; exact (hF hk h1 h2).2 hs
      · rename_i hl
        exact ⟨⟨i1, i2, i3, i4⟩, fun _ h1 h2 => absurd ⟨by rw [hlis]; exact h1, h2⟩ hl, fun _ h => h⟩)
  exact ⟨key.1.1, key.1.2.1, fun k hk => key.2 k (.inl (List.mem_range.mpr hk)) hk, key.1.2.2.1, key.1.2.2.2⟩

/-- After an event that the binding listens for, while its component instance exists, the variable
    is the property, and the property is unchanged. -/
theorem event_tracks {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (ha : Alive A k st)
    (t : Target) (e : HEv) (hl : (A.b k).p.listens t e = true) :
    vr (fire A t e st) (A.b k).x = cel (fire A t e st) (.prop (A.b k).p) ∧
      cel (fire A t e st) (.prop (A.b k).p) = cel st (.prop (A.b k).p) := by
  obtain ⟨f1, _, f3, _⟩ := fire_facts hw t e st
  have hp := f1 (.prop (A.b k).p) (by simp) (by simp)
  exact ⟨((f3 k hk (((good_reach hw h).lis k hk).1.mpr ha) hl).1).trans hp.symm, hp⟩

/-- An event that the binding does not listen for does not change its variable. -/
theorem event_ignored (st : St W) (k : Nat) (hk : k < A.nB)
    (t : Target) (e : HEv) (hl : (A.b k).p.listens t e = false) :
    vr (fire A t e st) (A.b k).x = vr st (A.b k).x := by
  obtain ⟨_, f2, _⟩ := fire_facts hw t e st
  exact f2 _ (fun j hj _ h2 hx => by have := hw.inj j k hj hk hx; subst this; rw [hl] at h2; cases h2)

/-! ## Flushes -/

/-- The teardowns stored in a reachable state write what the program may write. -/
theorem td_reach {Q : Nat → W → Prop} (hQ : A.Only Q) {st : St W} (h : Reach A st) : Td A Q st := by
  induction h with
  | init vals _ => intro e p h; cases h
  | step s hr ih =>
    rename_i st
    have host : ∀ b, Hf st b → Td A Q b := fun b h => by unfold Td; rw [td_of_life h.life]; exact ih
    cases s with
    | assign i v => exact host _ (set_hf _ _ _)
    | change p v => simp only [step]; split
                    · exact ih
                    · exact host _ (put_hf _ _ _)
    | move x y => exact host _ ((put_hf _ _ _).trans ((put_hf _ _ _).trans (put_hf _ _ _)))
    | fire t e => exact host _ (fire_facts hw t e st).2.2.2.1
    | advance t => exact host _ (advance_facts hw t st).1
    | flush n => exact (flushed_go hw hQ n st ih).2
    | destroy e => exact (destroyTop_go hw hQ e st ih).2
    | create e => exact (createTop_go hw e st ih).2
    | pause e => exact (pause_go e st ih).2
    | resume e => exact (resume_go e st ih).2
    | get s => exact ih

/-- A flush is a sequence of moves in which the program writes what it may write. -/
theorem flush_steps {Q : Nat → W → Prop} (hQ : A.Only Q) {st : St W} (h : Reach A st) (n : Nat) :
    Steps A Q st (flushed A n st) := (flushed_go hw hQ n st (td_reach hw hQ h)).1

/-- **The bound value agrees with the property at the end of a flush**, if it did at its start or
    the component instance had not been instantiated, and the program does not assign the variable
    in the flush. -/
theorem flush_tracks {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = false)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (n : Nat)
    (hc : ¬ Alive A k st ∨ vr st (A.b k).x = cel st (.prop (A.b k).p)) (hb : Alive A k (flushed A n st)) :
    vr (flushed A n st) (A.b k).x = cel (flushed A n st) (.prop (A.b k).p) ∧
      cel (flushed A n st) (.prop (A.b k).p) = cel st (.prop (A.b k).p) := by
  obtain ⟨h1, h2⟩ := ro_flush hw k hk hs (flush_steps hw ho h n) hc
  exact ⟨(h2.resolve_left (fun h => h hb)).trans h1.symm, h1⟩

/-- The function that instantiates the element (step 4.a of sec-createwindowbinding): whatever the
    program does before and after, the variable is the property when the function ends. -/
theorem instance_assigns (st : St W) (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = false) :
    let b := (execEff A.graph (A.b k).inst (A.graph.eff (A.b k).inst) [] [] st).1
    vr b (A.b k).x = cel b (.prop (A.b k).p) ∧ cel b (.prop (A.b k).p) = cel st (.prop (A.b k).p) ∧ b.exc = st.exc := by
  have hr := (hw.inst k hk).1
  have he : A.graph.eff (A.b k).inst = setupAll A (A.own (A.b k).inst) := by simp only [App.graph, hr]
  dsimp only
  rw [he]
  obtain ⟨h1, _, h3⟩ := exec_plain A.graph (eqOk hw) (A.b k).inst _ (setupAll_plain A (A.own (A.b k).inst)) [] [] st
  have h2 : cel (execEff A.graph (A.b k).inst (setupAll A (A.own (A.b k).inst)) [] [] st).1 (.prop (A.b k).p) =
      cel st (.prop (A.b k).p) := by
    unfold cel; rw [h1, rv_setup_ne]
    rintro ⟨j, _, h | ⟨_, h | h⟩ | ⟨_, h⟩⟩
    · have := ix_inj.mp h; cases this
    · have := ix_inj.mp h; cases this
    · have := ix_inj.mp h; cases this
    · exact ix_ne_var _ _ h
  refine ⟨?_, h2, h3⟩
  rw [h2]; unfold vr; rw [h1]
  exact rv_setup_var A k hs _ _ ((mem_own A).mpr ⟨hk, rfl⟩) (fun j hj h => hw.inj j k ((mem_own A).mp hj).1 hk h)

/-- **A read-only binding**: the variable is the property when the element is instantiated (in the
    function that instantiates it; and at the end of the flush, when the program does not assign it
    in that flush), and again after every event that the binding listens for, dispatched while the component
    instance exists; the binding never changes the property. No hypothesis says that the host
    reports its changes. -/
theorem tracks {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = false) :
    (let b := (execEff A.graph (A.b k).inst (A.graph.eff (A.b k).inst) [] [] st).1;
      vr b (A.b k).x = cel st (.prop (A.b k).p)) ∧
    (A.Only (fun i _ => i ≠ var (A.b k).x) → ∀ n, ¬ Alive A k st → Alive A k (flushed A n st) →
      vr (flushed A n st) (A.b k).x = cel st (.prop (A.b k).p) ∧
      cel (flushed A n st) (.prop (A.b k).p) = cel st (.prop (A.b k).p)) ∧
    ∀ t e, (A.b k).p.listens t e = true → Alive A k st →
      vr (fire A t e st) (A.b k).x = cel st (.prop (A.b k).p) ∧
      cel (fire A t e st) (.prop (A.b k).p) = cel st (.prop (A.b k).p) := by
  refine ⟨?_, fun ho n h1 h2 => ?_, fun t e hl ha => ?_⟩
  · obtain ⟨a, b, _⟩ := instance_assigns hw st k hk hs
    exact a.trans b
  · obtain ⟨a, b⟩ := flush_tracks hw h k hk hs ho n (.inl h1) h2
    exact ⟨a.trans b, b⟩
  · obtain ⟨a, b⟩ := event_tracks hw h k hk ha t e hl
    exact ⟨a.trans b, b⟩

/-- What `bind:p` of `svelte:window` with the event `resize` requires of a reachable state. -/
def ResizeTracks (A : App) (st : St W) (k : Nat) (p : HProp) : Prop :=
  (let b := (execEff A.graph (A.b k).inst (A.graph.eff (A.b k).inst) [] [] st).1;
      vr b (A.b k).x = cel st (.prop p)) ∧
  (A.Only (fun i _ => i ≠ var (A.b k).x) → ∀ n, ¬ Alive A k st → Alive A k (flushed A n st) →
    vr (flushed A n st) (A.b k).x = cel st (.prop p) ∧ cel (flushed A n st) (.prop p) = cel st (.prop p)) ∧
  ∀ r, Alive A k st → vr (fire A .window ⟨"resize", r⟩ st) (A.b k).x = cel st (.prop p) ∧
    cel (fire A .window ⟨"resize", r⟩ st) (.prop p) = cel st (.prop p)

/-- **svelte-window.bind.outer-width**: `bind:outerWidth` sets the variable to `window.outerWidth`
    when the element is instantiated, and again after every `resize` event on `window`. -/
theorem outer_width {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hp : (A.b k).p = .outerWidth) :
    ResizeTracks A st k .outerWidth := by
  have t := tracks hw h k hk (by rw [hp]; rfl)
  rw [hp] at t
  exact ⟨t.1, t.2.1, fun r => t.2.2 _ _ (by simp [HProp.listens, HProp.target, HProp.isScroll, HProp.name, roEvents])⟩

/-- **svelte-window.bind.outer-height**: `bind:outerHeight` behaves so with `window.outerHeight`. -/
theorem outer_height {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hp : (A.b k).p = .outerHeight) :
    ResizeTracks A st k .outerHeight := by
  have t := tracks hw h k hk (by rw [hp]; rfl)
  rw [hp] at t
  exact ⟨t.1, t.2.1, fun r => t.2.2 _ _ (by simp [HProp.listens, HProp.target, HProp.isScroll, HProp.name, roEvents])⟩

/-- **svelte-window.bind.device-pixel-ratio**: `bind:devicePixelRatio` behaves so with
    `window.devicePixelRatio`; a change that fires no `resize` event leaves the bound value as it is
    until one does (the NOTE of the requirement), and nothing here assumes the contrary. -/
theorem device_pixel_ratio {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB)
    (hp : (A.b k).p = .devicePixelRatio) : ResizeTracks A st k .devicePixelRatio := by
  have t := tracks hw h k hk (by rw [hp]; rfl)
  rw [hp] at t
  exact ⟨t.1, t.2.1, fun r => t.2.2 _ _ (by simp [HProp.listens, HProp.target, HProp.isScroll, HProp.name, roEvents])⟩

/-- **svelte-document.bind.active-element**: `bind:activeElement` sets the variable to
    `document.activeElement` when the element is instantiated, after a `focusin` event and after a
    `focusout` event whose `relatedTarget` is null; a `focusout` event whose `relatedTarget` is not
    null is ignored. -/
theorem active_element {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hp : (A.b k).p = .activeElement) :
    (let b := (execEff A.graph (A.b k).inst (A.graph.eff (A.b k).inst) [] [] st).1;
      vr b (A.b k).x = cel st (.prop .activeElement)) ∧
    (A.Only (fun i _ => i ≠ var (A.b k).x) → ∀ n, ¬ Alive A k st → Alive A k (flushed A n st) →
      vr (flushed A n st) (A.b k).x = cel st (.prop .activeElement) ∧
      cel (flushed A n st) (.prop .activeElement) = cel st (.prop .activeElement)) ∧
    (Alive A k st → ∀ e, (e.type = "focusin" ∨ e.type = "focusout" ∧ e.relNull = true) →
      vr (fire A .document e st) (A.b k).x = cel st (.prop .activeElement) ∧
      cel (fire A .document e st) (.prop .activeElement) = cel st (.prop .activeElement)) ∧
    ∀ e, e.type = "focusout" → e.relNull = false → vr (fire A .document e st) (A.b k).x = vr st (A.b k).x := by
  have t := tracks hw h k hk (by rw [hp]; rfl)
  rw [hp] at t
  refine ⟨t.1, t.2.1, fun ha e he => t.2.2 _ _ ?_ ha, fun e h1 h2 => event_ignored hw st k hk _ _ ?_⟩
  · rcases he with he | ⟨he, hr⟩
    · simp [HProp.listens, HProp.target, HProp.isScroll, HProp.name, roEvents, he]
    · simp [HProp.listens, HProp.target, HProp.isScroll, HProp.name, roEvents, he, hr]
  · rw [hp]; simp [HProp.listens, HProp.target, HProp.isScroll, HProp.name, roEvents, h1, h2]

/-! ## Read-only -/

/-- **Only the host changes a property that is not a scroll position**: no assignment, event, flush,
    creation, destruction or other step does, whatever the program. -/
theorem prop_step {st : St W} (h : Reach A st) (p : HProp) (hp : p.isScroll = false) (s : Step)
    (hs : ∀ v, s ≠ .change p v) : cel (step A st s) (.prop p) = cel st (.prop p) := by
  have go : ∀ b, Go A IsVar st b → cel b (.prop p) = cel st (.prop p) := fun b g =>
    (g (good_reach hw h).td).1.keep (I := fun s => cel s (.prop p) = cel st (.prop p))
      (fun _ _ m ih => (prop_mv hw m p hp).trans ih) rfl
  cases s with
  | assign i v => exact setv_cel hw i _ st _
  | change q v =>
    simp only [step]; split
    · rfl
    · rw [put_cel hw, ite_eq_right (fun h => by cases h; exact hs v rfl)]
  | move x y =>
    rw [move_cel hw]
    rw [ite_eq_right (by simp), ite_eq_right (fun h => by cases h; cases hp), ite_eq_right (fun h => by cases h; cases hp)]
  | fire t e => exact (fire_facts hw t e st).1 _ (by simp) (by simp)
  | advance t => exact (advance_facts hw t st).2.1 _ (by simp) (by simp)
  | flush n => exact go _ (flushed_go hw hw.user n st)
  | destroy e => exact go _ (destroyTop_go hw hw.user e st)
  | create e => exact go _ (createTop_go hw e st)
  | pause e => exact go _ (pause_go e st)
  | resume e => exact go _ (resume_go e st)
  | get s => rfl

omit hw in
theorem reach_run {st : St W} (h : Reach A st) : ∀ l, Reach A (run A l st)
  | [] => h
  | s :: l => reach_run (.step s h) l

/-- The same over any number of steps in which the host does not change the property. -/
theorem prop_run (p : HProp) (hp : p.isScroll = false) : ∀ (l : List Step) (st : St W), Reach A st →
    (∀ v, .change p v ∉ l) → cel (run A l st) (.prop p) = cel st (.prop p)
  | [], _, _, _ => rfl
  | s :: l, st, h, hl => (prop_run p hp l _ (.step s h) (fun v hv => hl v (List.mem_cons_of_mem _ hv))).trans
      (prop_step hw h p hp s (fun v hv => hl v (by rw [hv]; simp)))

/-- An assignment to the variable of a read-only binding: the variable has the value, no property
    of the host changes, then or in the steps that follow (while the host does not change it), the
    window is not scrolled by the assignment, no exception is thrown, and no effect of a binding fails in a later step. -/
theorem assign_ro {st : St W} (h : Reach A st) (k : Nat) (v : Val) :
    let st' := step A st (.assign (A.b k).x v)
    vr st' (A.b k).x = .val v ∧ (∀ p, cel st' (.prop p) = cel st (.prop p)) ∧ hst st' = hst st ∧ st'.exc = st.exc ∧
    (∀ l p, p.isScroll = false → (∀ v, .change p v ∉ l) → cel (run A l st') (.prop p) = cel st (.prop p)) ∧
    ∀ l e, A.role e ≠ .prog → e ∉ (run A l st').failed := by
  have hr : Reach A (step A st (.assign (A.b k).x v)) := .step _ h
  refine ⟨by simp only [step]; rw [setv_vr hw, ite_eq_left rfl], fun p => setv_cel hw _ _ _ _,
    by unfold hst; simp only [step]; rw [setv_cel hw], set_exc _ _ _ _, fun l p hp hl => ?_, fun l e he => ?_⟩
  · rw [prop_run hw p hp l _ hr hl]; exact setv_cel hw _ _ _ _
  · exact (good_reach hw (reach_run hr l)).fail e he

/-- **svelte-window.bind.readonly**: assigning to the variable bound by a read-only binding of
    `svelte:window` changes no property of `window` or `navigator` and does not throw. -/
theorem window_readonly {st : St W} (h : Reach A st) (k : Nat)
    (_ : (A.b k).p.target = .window) (_ : (A.b k).p.isScroll = false) (v : Val) :
    let st' := step A st (.assign (A.b k).x v)
    vr st' (A.b k).x = .val v ∧ (∀ p, p.target = .window → cel st' (.prop p) = cel st (.prop p)) ∧ hst st' = hst st ∧
    st'.exc = st.exc ∧
    (∀ l p, p.target = .window → p.isScroll = false → (∀ v, .change p v ∉ l) →
      cel (run A l st') (.prop p) = cel st (.prop p)) ∧
    ∀ l e, A.role e ≠ .prog → e ∉ (run A l st').failed :=
  let ⟨a, b, c, d, e, f⟩ := assign_ro hw h k v
  ⟨a, fun p _ => b p, c, d, fun l p _ => e l p, f⟩

/-- **svelte-document.bind.readonly**: assigning to the variable bound by a binding of
    `svelte:document` changes no property of `document` and does not throw. -/
theorem document_readonly {st : St W} (h : Reach A st) (k : Nat) (_ : (A.b k).p.target = .document) (v : Val) :
    let st' := step A st (.assign (A.b k).x v)
    vr st' (A.b k).x = .val v ∧ (∀ p, p.target = .document → cel st' (.prop p) = cel st (.prop p)) ∧
    st'.exc = st.exc ∧
    (∀ l p, p.target = .document → (∀ v, .change p v ∉ l) → cel (run A l st') (.prop p) = cel st (.prop p)) ∧
    ∀ l e, A.role e ≠ .prog → e ∉ (run A l st').failed :=
  let ⟨a, b, _, d, e, f⟩ := assign_ro hw h k v
  ⟨a, fun p _ => b p, d, fun l p hp => e l p (by cases p <;> simp [HProp.target] at hp <;> rfl), f⟩

/-! ## What a completed flush leaves -/

/-- An effect of a binding or of a text node that is live after a completed flush has run, is
    clean, and the values it read are current (Theorem H' of Annex D.1). -/
theorem role_current {st st' : St W} (h : Reach A st) (n : Nat) (hf : flush A.graph n st = .ok st') (e : Nat)
    (he : A.role e ≠ .prog) (hl : st'.live e = true) (hh : e ∉ st'.held) :
    st'.effStatus e = .clean ∧ st'.effRan e = true ∧ ∀ d ∈ st'.effDeps e, ∀ i, d.sig = .src (var i) → d.val = vr st' i := by
  have hr' : Reach A (flushed A n st) := .step (.flush n) h
  have hfl : flushed A n st = st' := by unfold flushed; rw [hf]
  rw [hfl] at hr'
  have hg := good_reach hw hr'
  have hlt : e < A.graph.nEff := by
    apply Classical.byContradiction; intro hn
    have := (reachable_inv A.graph hw.acyclic hw.std (reach_machine hw hr')).2.2.2.2 e (by omega)
    simp [St.live, this] at hl
  obtain ⟨a, b, c, _⟩ := no_lost_updates (g := A.graph) hw.acyclic hw.std (reach_machine hw h) n hf e hlt hl hh (.inl (hg.susp e)) (hg.fail e he)
  refine ⟨a, b, fun d hd i hi => ?_⟩
  rw [(c d hd).2.1, hi]; rfl

/-- **A text node that shows a variable shows its current value after a completed flush.** -/
theorem text_current {st st' : St W} (h : Reach A st) (n : Nat) (hf : flush A.graph n st = .ok st') (e j i : Nat)
    (he : A.role e = .txt j i) (hl : st'.live e = true) (hh : e ∉ st'.held) :
    cel st' (.txt j) = .val (.str (vr st' i).v.text) := by
  obtain ⟨_, b, c⟩ := role_current hw h n hf e (by rw [he]; simp) hl hh
  have hr' : Reach A (flushed A n st) := .step (.flush n) h
  have hfl : flushed A n st = st' := by unfold flushed; rw [hf]
  rw [hfl] at hr'
  obtain ⟨d, h1, h2, h3⟩ := ((good_reach hw hr').shown e).2 j i he b
  rw [h3, c d (by rw [h1]; simp) i h2]

/-! ## The scroll bindings -/

/-- The position of the window on the axis of a scroll binding. -/
theorem prop_axis (st : St W) (k : Nat) (hs : (A.b k).p.isScroll = true) :
    (cel st (.prop (A.b k).p)).v = axis (A.b k).p (posOf st) := by
  unfold axis posOf
  cases hp : (A.b k).p <;> simp [hp, HProp.isScroll] at hs ⊢

omit hw in
/-- When the binding `k` is the only scroll binding of the page and does not call `scrollTo`, a
    flush does not move the window. -/
theorem sole_still (k : Nat) (h1 : ∀ j, j < A.nB → (A.b j).p.isScroll = true → j = k) (p : Val × Val) :
    ∀ l : List Act, (∀ x ∈ l, Of A x) → calls k l = [] → posAt A p l = p
  | [], _, _ => rfl
  | x :: l, h, hc => by
    have hx := h x (by simp)
    have hc' : calls k [x] ++ calls k l = [] := by rw [← calls_append]; exact hc
    obtain ⟨hc1, hc2⟩ := List.append_eq_nil_iff.mp hc'
    have : nextPos A p x = p := by
      obtain ⟨j, hj, hs, ⟨t, v, rfl⟩ | ⟨t, y, z, rfl⟩⟩ := hx
      · rfl
      · have := h1 j hj hs; subst this; simp [calls, isCall] at hc1
    unfold posAt; rw [List.foldl_cons, this]
    exact sole_still k h1 p l (fun x hx => h x (List.mem_cons_of_mem _ hx)) hc2

/-- **svelte-window.bind.scroll-initial**: in a flush in which the effects of a scroll binding first
    run (before it they do not exist or have not run), the binding calls `scrollTo` never, and at
    its end the variable is the position that its initial read took from the window, on its axis,
    whatever the variable was; if the page has no other scroll binding, it is the position of the window, which
    has not moved. The program does not assign the variable in this flush. -/
theorem scroll_initial {st st' : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = true)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (n : Nat) (hf : flush A.graph n st = .ok st')
    (hr : st.dead (A.b k).r = true ∨ st.effRan (A.b k).r = false)
    (hu : st.dead (A.b k).u = true ∨ st.effRan (A.b k).u = false)
    (hl : st'.live (A.b k).u = true) (hh : (A.b k).u ∉ st'.held) :
    ∃ new, hst st' = hst st ++ new ∧ calls k new = [] ∧
      (∃ pre t post, new = pre ++ .read k t (vr st' (A.b k).x).v :: post ∧
        (vr st' (A.b k).x).v = axis (A.b k).p (posAt A (posOf st) pre)) ∧
      ((∀ j, j < A.nB → (A.b j).p.isScroll = true → j = k) →
        (vr st' (A.b k).x).v = axis (A.b k).p (posOf st') ∧ posOf st' = posOf st) := by
  have hfl : flushed A n st = st' := by unfold flushed; rw [hf]
  have s := flush_steps hw ho h n
  rw [hfl] at s
  obtain ⟨new, hadd, hc, hread⟩ := init_flush hw k hk hs s (good_reach hw h) hr hu
  have hd : st'.dead (A.b k).u = false := by simp [St.live] at hl; exact hl.1
  obtain ⟨_, hran, _⟩ := role_current hw h n hf _ (by rw [(hw.u k hk hs).1]; simp) hl hh
  obtain ⟨pre, t, post, h1, h2⟩ := hread hd hran
  refine ⟨new, hadd.1, hc, ⟨pre, t, post, h1, h2⟩, fun h3 => ?_⟩
  have e1 : posOf st' = posOf st := by rw [hadd.2.1]; exact sole_still k h3 _ new hadd.2.2 hc
  refine ⟨?_, e1⟩
  rw [h2, e1]; congr 1
  refine sole_still k h3 _ pre (fun x hx => hadd.2.2 x (by rw [h1]; simp [hx])) ?_
  rw [h1, calls_append] at hc
  exact (List.append_eq_nil_iff.mp hc).1

/-- **svelte-window.bind.scroll-event**: after a `scroll` event on `window`, while the component instance exists, the
    variable of a scroll binding is the current position on its axis; the listeners do not scroll the window; and the change of
    the variable does not scroll it either in the flush that follows, if the effects of the binding are not created again in it. -/
theorem scroll_event {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = true)
    (ha : Alive A k st) (r : Bool) :
    let st' := fire A .window ⟨"scroll", r⟩ st
    (vr st' (A.b k).x).v = axis (A.b k).p (posOf st') ∧ posOf st' = posOf st ∧
    hst st' = hst st ++ [.ev (clock st)] ∧
    ∀ n, cnt (A.b k).r (flushed A n st') = cnt (A.b k).r st' →
      ∃ new, hst (flushed A n st') = hst st' ++ new ∧ calls k new = [] := by
  have hl : (A.b k).p.listens .window ⟨"scroll", r⟩ = true := by
    cases hp : (A.b k).p <;> simp [hp, HProp.isScroll] at hs <;> simp [HProp.listens, HProp.target, HProp.isScroll]
  obtain ⟨f1, _, f3, _, f5⟩ := fire_facts hw .window ⟨"scroll", r⟩ st
  have hpos : posOf (fire A .window ⟨"scroll", r⟩ st) = posOf st := by
    unfold posOf; rw [f1 _ (by simp) (by simp), f1 _ (by simp) (by simp)]
  obtain ⟨v1, v2⟩ := f3 k hk (((good_reach hw h).lis k hk).1.mpr ha) hl
  refine ⟨?_, hpos, ?_, fun n hn => ?_⟩
  · rw [v1, hpos]; exact prop_axis hw st k hs
  · rw [f5]; unfold fired; rw [ite_eq_left ⟨rfl, rfl⟩]
    unfold hst; rw [put_cel hw, ite_eq_left rfl]; rfl
  · have hr' : Reach A (step A st (.fire .window ⟨"scroll", r⟩)) := .step _ h
    obtain ⟨new, h1, h2⟩ := calm_flush hw k hk hs (flush_steps hw hw.user hr' n) hn (v2 hs)
    exact ⟨new, h1.1, h2⟩

/-- The effect of step 7 of a scroll binding has read the current value: so it is after a
    completed flush (`settled_flush`). -/
structure Settled (A : App) (k : Nat) (st : St W) : Prop where
  live : st.live (A.b k).r = true
  ran : st.effRan (A.b k).r = true
  held : (A.b k).r ∉ st.held
  read : st.dead (A.b k).u = true ∨ st.effRan (A.b k).u = true
  seen : (st.effDeps (A.b k).r).map (fun d => d.val) = [vr st (A.b k).x]

/-- After a completed flush, a scroll binding whose effects are there is settled. -/
theorem settled_flush {st st' : St W} (h : Reach A st) (n : Nat) (hf : flush A.graph n st = .ok st') (k : Nat)
    (hk : k < A.nB) (hs : (A.b k).p.isScroll = true) (hr : st'.live (A.b k).r = true) (hu : st'.live (A.b k).u = true)
    (hh : (A.b k).r ∉ st'.held ∧ (A.b k).u ∉ st'.held) : Settled A k st' := by
  have hrole := (hw.r k hk hs).1
  obtain ⟨_, b, c⟩ := role_current hw h n hf _ (by rw [hrole]; simp) hr hh.1
  obtain ⟨_, b', _⟩ := role_current hw h n hf _ (by rw [(hw.u k hk hs).1]; simp) hu hh.2
  have hr' : Reach A (flushed A n st) := .step (.flush n) h
  have hfl : flushed A n st = st' := by unfold flushed; rw [hf]
  rw [hfl] at hr'
  obtain ⟨d, h1, h2⟩ := ((good_reach hw hr').shown _).1 k hrole b
  exact ⟨hr, b, hh.1, .inr b', by rw [h1, List.map_cons, c d (by rw [h1]; simp) _ h2]; rfl⟩

/-- A binding that had no activity (a `scroll` event on `window`, its initial read, a scroll that it performed) in the last
    500 milliseconds does not consider the window to be scrolling, if `busy` is at most 500. -/
theorem idle_not_scrolling {st : St W} (h : Reach A st) (hb : A.busy ≤ 500) (k : Nat) (hk : k < A.nB)
    (hi : ∀ x ∈ hst st, ∀ t, actTime k x = some t → t + 500 ≤ clock st) : cel st (.scr k) ≠ flag true := by
  intro hs
  obtain ⟨x, hx, t, h1, h2, h3, h4⟩ := (good_reach hw h).tim k hk hs
  have := hi x hx t h1
  omega

/-- **A changed value scrolls the window** (svelte-window.bind.scroll-write), however it was
    changed: take a flush that starts at least 500 milliseconds after the last activity of the
    binding, in which its effects are not created again. If the value of the variable at its end is
    neither undefined nor null and differs from the one that the effect of step 7 read before, the
    binding calls `scrollTo` exactly once, with a value that the variable had in the flush (`P`), on its axis, and with the
    position of the window at that moment on the other axis. -/
theorem scroll_flush {st st' : St W} (h : Reach A st) (hb : A.busy ≤ 500) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (P : W → Prop) (hP : P (vr st (A.b k).x))
    (ho : A.Only (fun i v => i = var (A.b k).x → P v)) (n : Nat) (hf : flush A.graph n st = .ok st')
    (hr : st.dead (A.b k).r = false) (hr' : st.effRan (A.b k).r = true)
    (hu : st.dead (A.b k).u = true ∨ st.effRan (A.b k).u = true)
    (hi : ∀ x ∈ hst st, ∀ t, actTime k x = some t → t + 500 ≤ clock st)
    (kr : cnt (A.b k).r st' = cnt (A.b k).r st) (ku : cnt (A.b k).u st' = cnt (A.b k).u st)
    (hl : st'.live (A.b k).r = true) (hh : (A.b k).r ∉ st'.held)
    (hd : (st.effDeps (A.b k).r).map (fun d => d.val) ≠ [vr st' (A.b k).x])
    (hn : (vr st' (A.b k).x).v.nullish = false) :
    ∃ pre t post v, P v ∧ v.v.nullish = false ∧
      hst st' = hst st ++ (pre ++ .call k t
        (scrollArgs (A.b k).p v.v (posAt A (posOf st) pre).1 (posAt A (posOf st) pre).2).1
        (scrollArgs (A.b k).p v.v (posAt A (posOf st) pre).1 (posAt A (posOf st) pre).2).2 :: post) ∧
      calls k pre = [] ∧ calls k post = [] ∧
      ((∀ j, j < A.nB → (A.b j).p.isScroll = true → j = k) → posAt A (posOf st) pre = posOf st) := by
  have hfl : flushed A n st = st' := by unfold flushed; rw [hf]
  have s := flush_steps hw ho h n
  rw [hfl] at s
  have hdr : st'.dead (A.b k).r = false := by simp [St.live] at hl; exact hl.1
  have hrole := (hw.r k hk hs).1
  obtain ⟨_, hran, hcur⟩ := role_current hw h n hf _ (by rw [hrole]; simp) hl hh
  have hrch : Reach A (flushed A n st) := .step (.flush n) h
  rw [hfl] at hrch
  obtain ⟨d, h1, h2⟩ := ((good_reach hw hrch).shown _).1 k hrole hran
  have hseen : (st'.effDeps (A.b k).r).map (fun d => d.val) = [vr st' (A.b k).x] := by
    rw [h1, List.map_cons, hcur d (by rw [h1]; simp) _ h2]; rfl
  obtain ⟨new, hadd, _, hcase⟩ := write_flush hw P k hk hs s (good_reach hw h) hP (fun v hv => hv rfl) hr hr' hu kr ku hdr
    (idle_not_scrolling hw h hb k hk hi)
  rcases hcase with ⟨_, he | ⟨v, hv, _, he⟩⟩ | ⟨pre, t, post, v, e1, e2, e3, e4, e5⟩
  · exact absurd (he ▸ hseen) hd
  · rw [hseen] at he
    have : vr st' (A.b k).x = v := by simpa using he
    rw [← this, hn] at hv; cases hv
  · refine ⟨pre, t, post, v, e3, e2, by rw [hadd.1, e1], e4, e5, fun h3 => ?_⟩
    exact sole_still k h3 _ pre (fun x hx => hadd.2.2 x (by rw [e1]; simp [hx])) e4

/-- **svelte-window.bind.scroll-write**: in a settled page, at least 500 milliseconds after the last
    `scroll` event on `window`, the initial read of the binding and the last scroll that it performed, the program assigns
    to the variable a value `v` that is different from the current one and neither undefined nor null, and the page is
    flushed (the program assigns nothing else to the variable meanwhile, and the binding is not created again). Then the
    variable has that value and the binding calls `scrollTo` exactly once: `scrollTo(v, scrollY)` for `scrollX` and `scrollTo(scrollX, v)`
    for `scrollY`, with the current position on the other axis. -/
theorem scroll_write {st st' : St W} (h : Reach A st) (hb : A.busy ≤ 500) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (hset : Settled A k st)
    (hi : ∀ x ∈ hst st, ∀ t, actTime k x = some t → t + 500 ≤ clock st)
    (v : Val) (hv : vr st (A.b k).x ≠ .val v) (hn : v.nullish = false)
    (ho : A.Only (fun i w => i = var (A.b k).x → w = .val v)) (n : Nat)
    (hf : flush A.graph n (step A st (.assign (A.b k).x v)) = .ok st')
    (kr : cnt (A.b k).r st' = cnt (A.b k).r st) (ku : cnt (A.b k).u st' = cnt (A.b k).u st)
    (hl : st'.live (A.b k).r = true) :
    vr st' (A.b k).x = .val v ∧ ∃ pre t post, hst st' = hst st ++ (pre ++ .call k t
        (scrollArgs (A.b k).p v (posAt A (posOf st) pre).1 (posAt A (posOf st) pre).2).1
        (scrollArgs (A.b k).p v (posAt A (posOf st) pre).1 (posAt A (posOf st) pre).2).2 :: post) ∧
      calls k pre = [] ∧ calls k post = [] ∧
      ((∀ j, j < A.nB → (A.b j).p.isScroll = true → j = k) → posAt A (posOf st) pre = posOf st) := by
  have f := set_hf (A := A) st (var (A.b k).x) (.val v)
  have hcell : ∀ c, cel (step A st (.assign (A.b k).x v)) c = cel st c := fun c => setv_cel hw _ _ _ _
  have hhst : hst (step A st (.assign (A.b k).x v)) = hst st := by unfold hst; rw [hcell]
  have hclk : clock (step A st (.assign (A.b k).x v)) = clock st := by unfold clock; rw [hcell]
  have hposs : posOf (step A st (.assign (A.b k).x v)) = posOf st := by unfold posOf; rw [hcell, hcell]
  have hcnt : ∀ x, cnt x (step A st (.assign (A.b k).x v)) = cnt x st := fun x => cnt_of_cr (cr_of_life f.life)
  have hdead := St.life_dead f.life
  have hr' : Reach A (step A st (.assign (A.b k).x v)) := .step _ h
  -- the assignment schedules the effect of step 7
  obtain ⟨i1, i2, i3, i4, i5⟩ := reachable_inv A.graph hw.acyclic hw.std (reach_machine hw h)
  have hrole := (hw.r k hk hs).1
  obtain ⟨d, h1, h2⟩ := ((good_reach hw h).shown _).1 k hrole hset.ran
  have hsch := set_schedules_effects A.graph i1 i2 i3 i4 (var (A.b k).x) (.val v) (fun he => hv (hw.eq _ _ _ he).symm)
    (A.b k).r (hw.r k hk hs).2.2.2 hset.live ⟨d, by rw [h1]; simp, .inl h2⟩ hset.held
  have hheld := flush_clears_held n _ _ (fun hn => by have := hsch.2; rw [show (SvelteReactivity.set A.graph st (var (A.b k).x) (.val v)).sched = [] from hn] at this; cases this) hf
  have hfl : flushed A n (step A st (.assign (A.b k).x v)) = st' := by unfold flushed; rw [hf]
  have s := flush_steps hw ho hr' n
  rw [hfl] at s
  have hdr : st.dead (A.b k).r = false := by have := hset.live; simp [St.live] at this; exact this.1
  obtain ⟨_, _, hx, _⟩ := write_flush hw (· = .val v) k hk hs s (good_reach hw hr')
    (by simp only [step]; rw [setv_vr hw, ite_eq_left rfl]) (fun v hv => hv rfl)
    (by rw [show (step A st (.assign (A.b k).x v)).dead = st.dead from hdead]; exact hdr)
    (by rw [show (step A st (.assign (A.b k).x v)).effRan = st.effRan from f.ran]; exact hset.ran)
    (by rw [show (step A st (.assign (A.b k).x v)).dead = st.dead from hdead,
          show (step A st (.assign (A.b k).x v)).effRan = st.effRan from f.ran]; exact hset.read)
    (by rw [hcnt]; exact kr) (by rw [hcnt]; exact ku) (by simp [St.live] at hl; exact hl.1)
    (idle_not_scrolling hw hr' hb k hk (by rw [hhst, hclk]; exact hi))
  obtain ⟨pre, t, post, w, e1, _, e3, e4, e5, e6⟩ := scroll_flush hw hr' hb k hk hs (· = .val v)
    (by simp only [step]; rw [setv_vr hw, ite_eq_left rfl]) ho n hf
    (by rw [show (step A st (.assign (A.b k).x v)).dead = st.dead from hdead]; exact hdr)
    (by rw [show (step A st (.assign (A.b k).x v)).effRan = st.effRan from f.ran]; exact hset.ran)
    (by rw [show (step A st (.assign (A.b k).x v)).dead = st.dead from hdead,
          show (step A st (.assign (A.b k).x v)).effRan = st.effRan from f.ran]; exact hset.read)
    (by rw [hhst, hclk]; exact hi) (by rw [hcnt]; exact kr) (by rw [hcnt]; exact ku) hl (by rw [hheld]; simp)
    (by rw [show (step A st (.assign (A.b k).x v)).effDeps = st.effDeps from f.deps, hset.seen, hx]
        intro hc; exact hv (by simpa using hc))
    (by rw [hx]; exact hn)
  subst e1
  rw [hhst, hposs] at e3
  rw [hposs] at e6
  exact ⟨hx, pre, t, post, e3, e4, e5, e6⟩

/-- **svelte-window.bind.scroll-write**, a change to undefined or null: the flush that follows does not
    make the binding scroll, at any time. -/
theorem scroll_write_null {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (hu : st.dead (A.b k).u = true ∨ st.effRan (A.b k).u = true)
    (v : Val) (hn : v.nullish = true) (ho : A.Only (fun i w => i = var (A.b k).x → w.v.nullish = true)) (n : Nat)
    (ku : cnt (A.b k).u (flushed A n (step A st (.assign (A.b k).x v))) = cnt (A.b k).u st) :
    ∃ new, hst (flushed A n (step A st (.assign (A.b k).x v))) = hst st ++ new ∧ calls k new = [] := by
  have f := set_hf (A := A) st (var (A.b k).x) (.val v)
  have hr' : Reach A (step A st (.assign (A.b k).x v)) := .step _ h
  have hcnt : cnt (A.b k).u (step A st (.assign (A.b k).x v)) = cnt (A.b k).u st := cnt_of_cr (cr_of_life f.life)
  obtain ⟨new, h1, h2⟩ := null_flush hw k hk hs (flush_steps hw ho hr' n) (good_reach hw hr')
    (by simp only [step]; rw [setv_vr hw, ite_eq_left rfl]; exact hn) (fun w hw => hw rfl)
    (by rw [show (step A st (.assign (A.b k).x v)).dead = st.dead from St.life_dead f.life,
          show (step A st (.assign (A.b k).x v)).effRan = st.effRan from f.ran]; exact hu)
    (by rw [hcnt]; exact ku)
  refine ⟨new, ?_, h2⟩
  rw [h1.1]; unfold hst; simp only [step]; rw [setv_cel hw]

/-- Every call of `scrollTo` in the history of a page (svelte-window.bind.scroll-write): the position
    follows from the history, and each call was made by a binding with a value that is neither undefined nor null, on
    its axis, and the position of the window at that time on the other. -/
theorem calls_right {st : St W} (h : Reach A st) :
    ∃ p0, posAt A p0 (hst st) = posOf st ∧ ∀ pre k t x y post, hst st = pre ++ .call k t x y :: post →
      k < A.nB ∧ ∃ v : Val, v.nullish = false ∧
        (x, y) = scrollArgs (A.b k).p v (posAt A p0 pre).1 (posAt A p0 pre).2 := by
  obtain ⟨p0, h1, h2⟩ := (good_reach hw h).rep
  exact ⟨p0, h1, fun pre k t x y post he => h2 pre _ post he⟩

/-! ## Teardown -/

/-- The effects whose destruction destroys `x`: `x` itself and its ancestors up to the next root
    effect (sec-destroyeffect). -/
inductive Above (A : App) (e : Nat) : Nat → Prop
  | self : Above A e e
  | child {p c : Nat} : Above A e p → c ∈ children A.graph p → A.graph.kind c ≠ .root → Above A e c

theorem destroyed_gone {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (e : Nat)
    (ha : Above A e (A.b k).inst) : Gone A k (step A st (.destroy e)) := by
  have hr : Reachable A.graph (step A st (.destroy e)) := reach_machine hw (.step (.destroy e) h)
  have hd : ∀ x, Above A e x → (step A st (.destroy e)).dead x = true := by
    intro x hx
    induction hx with
    | self =>
      simp only [step, destroyTop]
      split
      · assumption
      · exact destroy_dead_self A.graph e st
    | child _ hc hk ih => exact destroyed_children hr _ _ hc hk ih
  refine ⟨hd _ ha, fun hs => ?_⟩
  obtain ⟨u1, u2, u3, u4⟩ := hw.u k hk hs
  exact hd _ (.child ha ((mem_children _).mpr ⟨u4, u3, u2⟩) (by simp only [App.graph, u1]; simp))

/-- One step after the destruction. -/
theorem gone_step {a0 st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (s : Step) (hs : ∀ v, s ≠ .assign (A.b k).x v)
    (hg : Again A k a0 st ∨ (Gone A k st ∧ vr st (A.b k).x = vr a0 (A.b k).x ∧
      cnt (A.b k).inst st = cnt (A.b k).inst a0 ∧ ((A.b k).p.isScroll = true → cnt (A.b k).u st = cnt (A.b k).u a0))) :
    Again A k a0 (step A st s) ∨ (Gone A k (step A st s) ∧ vr (step A st s) (A.b k).x = vr a0 (A.b k).x ∧
      cnt (A.b k).inst (step A st s) = cnt (A.b k).inst a0 ∧
      ((A.b k).p.isScroll = true → cnt (A.b k).u (step A st s) = cnt (A.b k).u a0)) := by
  have go : ∀ b, Go A (fun i _ => i ≠ var (A.b k).x) st b → Again A k a0 b ∨ (Gone A k b ∧
      vr b (A.b k).x = vr a0 (A.b k).x ∧ cnt (A.b k).inst b = cnt (A.b k).inst a0 ∧
      ((A.b k).p.isScroll = true → cnt (A.b k).u b = cnt (A.b k).u a0)) := fun b g =>
    gone_flush hw k hk (g (td_reach hw ho h)).1 hg
  have host : ∀ b, Hf st b → (Gone A k st → vr b (A.b k).x = vr st (A.b k).x) → Again A k a0 b ∨ (Gone A k b ∧
      vr b (A.b k).x = vr a0 (A.b k).x ∧ cnt (A.b k).inst b = cnt (A.b k).inst a0 ∧
      ((A.b k).p.isScroll = true → cnt (A.b k).u b = cnt (A.b k).u a0)) := by
    intro b f hv
    have hc : ∀ x, cnt x b = cnt x st := fun x => cnt_of_cr (cr_of_life f.life)
    have hd := St.life_dead f.life
    unfold Again Gone at *
    rw [hc, hc, hd]
    rcases hg with hg | ⟨h1, h2, h3⟩
    · exact .inl hg
    · exact .inr ⟨h1, (hv h1).trans h2, h3⟩
  cases s with
  | assign i v =>
    exact host _ (set_hf _ _ _) (fun _ => by
      simp only [step]; rw [setv_vr hw, ite_eq_right (fun he => hs v (by rw [he]))])
  | change p v =>
    simp only [step]; split
    · exact hg
    · exact host _ (put_hf _ _ _) (fun _ => put_vr hw _ _ _ _)
  | move x y =>
    exact host _ ((put_hf _ _ _).trans ((put_hf _ _ _).trans (put_hf _ _ _)))
      (fun _ => by simp only [step]; rw [put_vr hw, put_vr hw, put_vr hw])
  | fire t e =>
    obtain ⟨_, f2, _, f4, _⟩ := fire_facts hw t e st
    refine host _ f4 (fun hg => f2 _ (fun j hj hl _ hx => ?_))
    have := hw.inj j k hj hk hx; subst this
    have := ((good_reach hw h).lis j hj).1.mp hl
    rw [Alive, hg.1] at this; cases this.1
  | advance t => exact host _ (advance_facts hw t st).1 (fun _ => (advance_facts hw t st).2.2.2.1 _)
  | flush n => exact go _ (flushed_go hw ho n st)
  | destroy e => exact go _ (destroyTop_go hw ho e st)
  | create e => exact go _ (createTop_go hw e st)
  | pause e => exact go _ (pause_go e st)
  | resume e => exact go _ (resume_go e st)
  | get s => exact hg

/-- **After the destruction nothing assigns the variable** (svelte-window.bind.teardown,
    svelte-document.bind.teardown): destroy an effect that contains the component instance (or the
    instance), then do any steps, such as events on `window` and `document`, changes of the properties, time and
    flushes. As long as the instance is not created again, the variable keeps the value that it
    had, unless the program assigns it. -/
theorem teardown {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (e : Nat) (ha : Above A e (A.b k).inst)
    (l : List Step) (hl : ∀ v, .assign (A.b k).x v ∉ l) :
    let st' := step A st (.destroy e)
    ¬ Again A k st' (run A l st') → vr (run A l st') (A.b k).x = vr st' (A.b k).x ∧ ¬ Alive A k (run A l st') := by
  intro st' hna
  have hr : Reach A st' := .step _ h
  have key : ∀ (l : List Step) (b : St W), Reach A b → (∀ v, .assign (A.b k).x v ∉ l) →
      (Again A k st' b ∨ (Gone A k b ∧ vr b (A.b k).x = vr st' (A.b k).x ∧
        cnt (A.b k).inst b = cnt (A.b k).inst st' ∧ ((A.b k).p.isScroll = true → cnt (A.b k).u b = cnt (A.b k).u st'))) →
      Again A k st' (run A l b) ∨ (Gone A k (run A l b) ∧ vr (run A l b) (A.b k).x = vr st' (A.b k).x) := by
    intro l
    induction l with
    | nil => exact fun b _ _ h => h.imp id (fun h => ⟨h.1, h.2.1⟩)
    | cons s l ih =>
      intro b hb hl h
      exact ih _ (.step s hb) (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        (gone_step hw hb k hk ho s (fun v hv => hl v (by rw [hv]; simp)) h)
  rcases key l st' hr hl (.inr ⟨destroyed_gone hw h k hk e ha, rfl, rfl, fun _ => rfl⟩) with h1 | ⟨h1, h2⟩
  · exact absurd h1 hna
  · exact ⟨h2, fun h => by rw [Alive, h1.1] at h; cases h.1⟩

/-- **svelte-window.bind.teardown**: after the destruction, an event on `window`, whatever the host changed before it,
    does not change the variable of a binding of `svelte:window`; nor does anything else but the
    program, while the instance is not created again. -/
theorem window_teardown {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (_ : (A.b k).p.target = .window)
    (e : Nat) (ha : Above A e (A.b k).inst) :
    let st' := step A st (.destroy e)
    (∀ ev, vr (fire A .window ev st') (A.b k).x = vr st' (A.b k).x) ∧
    (A.Only (fun i _ => i ≠ var (A.b k).x) → ∀ l, (∀ v, .assign (A.b k).x v ∉ l) → ¬ Again A k st' (run A l st') →
      vr (run A l st') (A.b k).x = vr st' (A.b k).x) := by
  refine ⟨fun ev => ?_, fun ho l hl hna => (teardown hw h k hk ho e ha l hl hna).1⟩
  have hr : Reach A (step A st (.destroy e)) := .step _ h
  refine (fire_facts hw .window ev _).2.1 _ (fun j hj hl _ hx => ?_)
  have := hw.inj j k hj hk hx; subst this
  have h1 := ((good_reach hw hr).lis j hj).1.mp hl
  rw [Alive, (destroyed_gone hw h j hk e ha).1] at h1; cases h1.1

/-- **svelte-document.bind.teardown**: the same for the events on `document` and the bindings of
    `svelte:document`. -/
theorem document_teardown {st : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (_ : (A.b k).p.target = .document)
    (e : Nat) (ha : Above A e (A.b k).inst) :
    let st' := step A st (.destroy e)
    (∀ ev, vr (fire A .document ev st') (A.b k).x = vr st' (A.b k).x) ∧
    (A.Only (fun i _ => i ≠ var (A.b k).x) → ∀ l, (∀ v, .assign (A.b k).x v ∉ l) → ¬ Again A k st' (run A l st') →
      vr (run A l st') (A.b k).x = vr st' (A.b k).x) := by
  refine ⟨fun ev => ?_, fun ho l hl hna => (teardown hw h k hk ho e ha l hl hna).1⟩
  have hr : Reach A (step A st (.destroy e)) := .step _ h
  refine (fire_facts hw .document ev _).2.1 _ (fun j hj hl _ hx => ?_)
  have := hw.inj j k hj hk hx; subst this
  have h1 := ((good_reach hw hr).lis j hj).1.mp hl
  rw [Alive, (destroyed_gone hw h j hk e ha).1] at h1; cases h1.1

/-! ## Hydration -/

omit hw in
theorem startVals_start (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) :
    Start (startVals props time vars texts) := by
  refine ⟨by simp [startVals, ix, Cell.code], fun k => ?_, fun k => ?_⟩
  · have h1 : (2 * (14 + 5 * k) + 1) / 2 = 14 + 5 * k := by omega
    have h2 : (2 * (14 + 5 * k) + 1) % 2 = 1 := by omega
    simp only [startVals, ix, Cell.code, h1, h2]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h1 : (2 * (16 + 5 * k) + 1) / 2 = 16 + 5 * k := by omega
    have h2 : (2 * (16 + 5 * k) + 1) % 2 = 1 := by omega
    simp only [startVals, ix, Cell.code, h1, h2]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit hw in
theorem startVals_prop (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) (p : HProp) :
    startVals props time vars texts (ix (.prop p)) = .val (props p) := by
  cases p <;> rfl

omit hw in
/-- A page is hydrated from the state from which it would be mounted, but for the data of the text
    nodes: the server rendered nothing for the element, so nothing of it is claimed
    (sec-svelte-window-hydration). -/
theorem hydrate_start (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) :
    Reach A (init A.graph (hydrateVals props time vars texts)) ∧
    Reach A (init A.graph (mountVals props time vars)) ∧
    ∀ i, (∀ j, i ≠ ix (.txt j)) → hydrateVals props time vars texts i = mountVals props time vars i := by
  refine ⟨.init _ (startVals_start ..), .init _ (startVals_start ..), fun i hi => ?_⟩
  unfold hydrateVals mountVals startVals
  repeat (first | rfl | split)
  all_goals try rfl
  rename_i h1 h2 h3 h4 h5
  exact absurd (show i = ix (.txt ((i / 2 - 14) / 5)) by simp only [ix, Cell.code]; omega) (hi _)

/-- The flush after an event, or the first one: the text nodes that show the variable of a
    read-only binding show the property. -/
theorem content_tracks {st st' : St W} (h : Reach A st) (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = false)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (n : Nat) (hf : flush A.graph n st = .ok st')
    (hc : ¬ Alive A k st ∨ vr st (A.b k).x = cel st (.prop (A.b k).p)) (ha : Alive A k st')
    (e j : Nat) (he : A.role e = .txt j (A.b k).x) (hl : st'.live e = true) (hh : e ∉ st'.held) :
    vr st' (A.b k).x = cel st (.prop (A.b k).p) ∧
      cel st' (.txt j) = .val (.str (cel st (.prop (A.b k).p)).v.text) := by
  have hfl : flushed A n st = st' := by unfold flushed; rw [hf]
  obtain ⟨h1, h2⟩ := flush_tracks hw h k hk hs ho n hc (by rw [hfl]; exact ha)
  rw [hfl] at h1 h2
  exact ⟨h1.trans h2, by rw [text_current hw h n hf e j _ he hl hh, h1, h2]⟩

/-- **All content is current after a completed flush**: an effect of any kind (a text node, an
    attribute, a block of the template, an effect of the script) that is live and has not failed has
    run, is clean, and what its last run read are the current values: of the sources, and of the deriveds computed from
    them; and it read all that its function reads with these values before it writes. -/
theorem content_current {st st' : St W} (h : Reach A st) (n : Nat) (hf : flush A.graph n st = .ok st') (e : Nat)
    (hl : st'.live e = true) (hh : e ∉ st'.held) (hfl : e ∉ st'.failed) :
    st'.effStatus e = .clean ∧ st'.effRan e = true ∧
    (∀ d ∈ st'.effDeps e, d.val = trueVal A.graph st'.src d.sig) ∧
    ∀ s ∈ (A.graph.eff e).pre (trueVal A.graph st'.src), lookup (st'.effDeps e) s = some (trueVal A.graph st'.src s) := by
  have hr' : Reach A (flushed A n st) := .step (.flush n) h
  rw [show flushed A n st = st' by unfold flushed; rw [hf]] at hr'
  have hlt : e < A.graph.nEff := by
    apply Classical.byContradiction; intro hn
    have := (reachable_inv A.graph hw.acyclic hw.std (reach_machine hw hr')).2.2.2.2 e (by omega)
    simp [St.live, this] at hl
  obtain ⟨a, b, c, d, _⟩ := no_lost_updates (g := A.graph) hw.acyclic hw.std (reach_machine hw h) n hf e hlt hl hh
    (.inl ((good_reach hw hr').susp e)) hfl
  exact ⟨a, b, fun x hx => (c x hx).2.1, fun s hs => (d s hs).1⟩

/-- **svelte-window.hydrate**, content of any kind: after the first completed flush of a hydrated page, whatever the server
    rendered and whatever the variables were on the server, the variable of a read-only binding is the property of
    `window`, and every live effect that read it (an attribute, the condition of a block; directly or through deriveds) has last
    run with that value. The same for a scroll binding of a page without another one. -/
theorem hydrate_content (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) (k : Nat) (hk : k < A.nB)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (n : Nat) (st' : St W)
    (hf : flush A.graph n (init A.graph (hydrateVals props time vars texts)) = .ok st')
    (hb : (A.b k).p.isScroll = false ∧ Alive A k st' ∨
      (A.b k).p.isScroll = true ∧ st'.live (A.b k).u = true ∧ (A.b k).u ∉ st'.held ∧
        ∀ i, i < A.nB → (A.b i).p.isScroll = true → i = k) :
    (vr st' (A.b k).x).v = props (A.b k).p ∧
    ∀ e, st'.live e = true → e ∉ st'.held → e ∉ st'.failed →
      (∀ d ∈ st'.effDeps e, d.val = trueVal A.graph st'.src d.sig ∧
        (d.sig = .src (var (A.b k).x) → d.val.v = props (A.b k).p)) ∧
      ∀ s ∈ (A.graph.eff e).pre (trueVal A.graph st'.src), lookup (st'.effDeps e) s = some (trueVal A.graph st'.src s) := by
  have hr := (hydrate_start (A := A) props time vars texts).1
  have hprop : cel (init A.graph (hydrateVals props time vars texts)) (.prop (A.b k).p) = .val (props (A.b k).p) :=
    startVals_prop ..
  have hv : (vr st' (A.b k).x).v = props (A.b k).p := by
    rcases hb with ⟨hs, ha⟩ | ⟨hs, hl, hh, h1⟩
    · have hfl : flushed A n (init A.graph (hydrateVals props time vars texts)) = st' := by unfold flushed; rw [hf]
      obtain ⟨a, b⟩ := flush_tracks hw hr k hk hs ho n (.inl (fun h => by cases h.2)) (by rw [hfl]; exact ha)
      rw [hfl] at a b
      rw [a, b, hprop]; rfl
    · obtain ⟨_, _, _, _, h4⟩ := scroll_initial hw hr k hk hs ho n hf (.inr rfl) (.inr rfl) hl hh
      obtain ⟨a, b⟩ := h4 h1
      rw [a, b, ← prop_axis hw _ k hs, hprop]; rfl
  refine ⟨hv, fun e hl hh hfl => ?_⟩
  obtain ⟨_, _, c, d⟩ := content_current hw hr n hf e hl hh hfl
  refine ⟨fun x hx => ⟨c x hx, fun he => ?_⟩, d⟩
  rw [c x hx, he, ← hv]; rfl

/-- **svelte-window.hydrate**: hydrate a page from any properties `props` of the window, any initial
    values of the variables and any texts rendered by the server.

    1. After the first flush, every text node that shows the variable of a read-only binding shows the
       property of `window`, whatever text the server rendered; so it shows what it shows after a
       client-side mount.
    2. The same for a scroll binding and the position that it read, which overwrote the initial
       value; and the binding did not scroll the window.
    3. After any steps, the bindings behave as those of a mounted page: the state is one of the states
       (`Reach`) of which every theorem of this file speaks. In particular, after every completed flush the content
       shows the current value of the variable; and after an event that a binding listens for, the variable is the value that the
       property has then, and the content shows it after the flush. -/
theorem hydrate (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) (k : Nat) (hk : k < A.nB)
    (ho : A.Only (fun i _ => i ≠ var (A.b k).x)) (e j : Nat) (he : A.role e = .txt j (A.b k).x) :
    (∀ n st', flush A.graph n (init A.graph (hydrateVals props time vars texts)) = .ok st' → st'.live e = true →
      (A.b k).p.isScroll = false → Alive A k st' →
      vr st' (A.b k).x = .val (props (A.b k).p) ∧ cel st' (.txt j) = .val (.str (props (A.b k).p).text) ∧
      ∀ m st'', flush A.graph m (init A.graph (mountVals props time vars)) = .ok st'' → st''.live e = true →
        Alive A k st'' → cel st' (.txt j) = cel st'' (.txt j)) ∧
    (∀ n st', flush A.graph n (init A.graph (hydrateVals props time vars texts)) = .ok st' → st'.live e = true →
      (A.b k).p.isScroll = true → st'.live (A.b k).u = true →
      calls k (hst st') = [] ∧ cel st' (.txt j) = .val (.str (vr st' (A.b k).x).v.text) ∧
      ((∀ i, i < A.nB → (A.b i).p.isScroll = true → i = k) →
        (vr st' (A.b k).x).v = props (A.b k).p ∧ cel st' (.txt j) = .val (.str (props (A.b k).p).text))) ∧
    ∀ l, let st := run A l (init A.graph (hydrateVals props time vars texts))
      Reach A st ∧
      (∀ n st', flush A.graph n st = .ok st' → st'.live e = true → e ∉ st'.held →
        cel st' (.txt j) = .val (.str (vr st' (A.b k).x).v.text)) ∧
      ∀ t ev, (A.b k).p.listens t ev = true → Alive A k st →
        vr (fire A t ev st) (A.b k).x = cel st (.prop (A.b k).p) ∧
        ((A.b k).p.isScroll = false → ∀ n st', flush A.graph n (fire A t ev st) = .ok st' → Alive A k st' →
          st'.live e = true → e ∉ st'.held → cel st' (.txt j) = .val (.str (cel st (.prop (A.b k).p)).v.text)) := by
  -- a first flush that runs something leaves no effect out
  have held : ∀ (vals : Nat → W), Start vals → ∀ n st' x, flush A.graph n (init A.graph vals) = .ok st' → st'.live x = true →
      A.role x ≠ .prog → A.role x ≠ .elem → st'.held = [] := by
    intro vals _ n st' x hf hl _ _
    by_cases hsch : (init A.graph vals).sched = []
    · -- nothing exists
      rw [(flush_dropped n (init A.graph vals) st').2.2 hsch] at hf; cases hf
      rfl
    · exact flush_clears_held n _ _ hsch hf
  have first : ∀ (tx : Nat → String) n st', flush A.graph n (init A.graph (startVals props time vars tx)) = .ok st' →
      st'.live e = true → (A.b k).p.isScroll = false → Alive A k st' →
      vr st' (A.b k).x = .val (props (A.b k).p) ∧ cel st' (.txt j) = .val (.str (props (A.b k).p).text) := by
    intro tx n st' hf hl hs ha
    have hst := startVals_start props time vars tx
    have := content_tracks hw (.init _ hst) k hk hs ho n hf (.inl (fun h => by cases h.2)) ha e j he hl
      (by rw [held _ hst n st' e hf hl (by rw [he]; simp) (by rw [he]; simp)]; simp)
    rw [show cel (init A.graph (startVals props time vars tx)) (.prop (A.b k).p) = .val (props (A.b k).p) from
      startVals_prop ..] at this
    exact this
  refine ⟨fun n st' hf hl hs ha => ?_, fun n st' hf hl hs hu => ?_, fun l => ?_⟩
  · obtain ⟨h1, h2⟩ := first texts n st' hf hl hs ha
    exact ⟨h1, h2, fun m st'' hf' hl' ha' => h2.trans (first _ m st'' hf' hl' hs ha').2.symm⟩
  · have hsv := startVals_start props time vars texts
    have hh := held _ hsv n st' e hf hl (by rw [he]; simp) (by rw [he]; simp)
    have htx := text_current hw (.init _ hsv) n hf e j _ he hl (by rw [hh]; simp)
    obtain ⟨new, h1, h2, _, h4⟩ := scroll_initial hw (.init _ hsv) k hk hs ho n hf (.inr rfl) (.inr rfl) hu (by rw [hh]; simp)
    have hh0 : hst (init A.graph (startVals props time vars texts)) = [] := by
      show (startVals props time vars texts (ix .hist)).h = []
      rw [hsv.hist]; rfl
    refine ⟨by rw [h1]; rw [hh0]; exact h2, htx, fun h3 => ?_⟩
    obtain ⟨h5, h6⟩ := h4 h3
    have : (vr st' (A.b k).x).v = props (A.b k).p := by
      rw [h5, h6, ← prop_axis hw _ k hs]
      rw [show cel (init A.graph (startVals props time vars texts)) (.prop (A.b k).p) = .val (props (A.b k).p) from
        startVals_prop ..]; rfl
    exact ⟨this, by rw [htx, this]⟩
  · have hr := reach_run (A := A) (hydrate_start props time vars texts).1 l
    refine ⟨hr, fun n st' hf hl hh => text_current hw hr n hf e j _ he hl hh, fun t ev hl ha => ?_⟩
    obtain ⟨h1, h2⟩ := event_tracks hw hr k hk ha t ev hl
    refine ⟨h1.trans h2, fun hs n st' hf ha' hle hh => ?_⟩
    have := (content_tracks hw (.step (.fire t ev) hr) k hk hs ho n hf (.inr h1) ha' e j he hle hh).2
    rw [this]; simp only [step]; rw [h2]

end

end SvelteRender.Pkg16SpecialElements05
