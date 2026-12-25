/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the requirements on the options and the
  result object of `render`, for the model of `Pkg18SsrHydration01.lean`.

  Every theorem is about a render result as a program has it: the result of `render H a o w` and
  any sequence of reads and awaits of it (`Reach`), for every root component `a`, options `o` and
  number `w` of earlier instances.
-/
import SvelteSSR.Pkg18SsrHydration01Perform

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V K : Type} [DecidableEq K] (H : Host V K)

/-! ## The states of a render result -/

/-- The object that awaiting gives in async mode for the result of the asynchronous render. -/
def asyncObj (r : Api.RenderResult) : AObj V :=
  { head := r.head, body := r.body, html := .error (.svelte "html_deprecated"), hashes := r.hashes }

/-- The object that awaiting gives when the runtime is not in async mode. -/
def syncObj (r : Api.RenderResult) : AObj V :=
  { head := r.head, body := r.body, html := .ok r.body, hashes := [] }

/-- `s` is what a program has after `render(a, o)` returned and it read and awaited the result any
    number of times. -/
def Reach (a : App) (o : Opts V) (w : Nat) (s : Session V) : Prop :=
  ∃ s0 ops, render H a o w = .ok s0 ∧ (steps H ops s0).2 = s

/-- What a render result keeps: results of RenderComponent for its component and options. -/
structure Inv (a : App) (o : Opts V) (s : Session V) : Prop where
  app : s.app = a
  opts : s.opts = o
  sync : ∀ r, s.obj.sync = some r → ∃ w, perform H a o w .sync = .ok r
  promise : ∀ x, s.obj.promise = some x → ∃ w, x = (perform H a o w .async).map asyncObj

theorem render_ok (a : App) (o : Opts V) (w : Nat) (s : Session V) (h : render H a o w = .ok s) :
    s = { app := a, opts := o, runs := w } ∧ ¬(o.hash H.S = true ∧ o.nonceB H.S = true) := by
  unfold render at h
  split at h
  · cases h
  · rename_i hn; cases h; exact ⟨rfl, hn⟩

theorem getSync_inv {a : App} {o : Opts V} {s : Session V} (hi : Inv H a o s) :
    Inv H a o (getSync H s).2 ∧ (∃ w, (getSync H s).1 = perform H a o w .sync) := by
  unfold getSync
  cases hs : s.obj.sync with
  | some r =>
    obtain ⟨w, hw⟩ := hi.sync r hs
    exact ⟨hi, w, hw.symm⟩
  | none =>
    refine ⟨⟨hi.app, hi.opts, ?_, hi.promise⟩, s.runs, by rw [hi.app, hi.opts]⟩
    intro r hr
    simp only [hi.app, hi.opts] at hr
    refine ⟨s.runs, ?_⟩
    cases hp : perform H a o s.runs .sync with
    | error e => rw [hp] at hr; cases hr
    | ok r' => rw [hp] at hr; cases hr; rfl

theorem await_inv {a : App} {o : Opts V} {s : Session V} (hi : Inv H a o s) :
    Inv H a o (awaitObj H s).2 ∧ ∃ w, (awaitObj H s).1 =
      if H.asyncMode = true then (perform H a o w .async).map asyncObj
      else (perform H a o w .sync).map syncObj := by
  unfold awaitObj thenCall
  cases hm : H.asyncMode with
  | false =>
    obtain ⟨h1, w, h2⟩ := getSync_inv H hi
    simp only [ite_true, Bool.false_eq_true, ite_false]
    refine ⟨h1, w, ?_⟩
    rw [h2]
    cases perform H a o w .sync with
    | ok r => rfl
    | error e => cases H.thenThrows <;> rfl
  | true =>
    simp only [Bool.true_eq_false, ite_false, ite_true]
    have id : ∀ x : Except (Api.Exc V) (AObj V),
        (match x with | .ok o => .ok o | .error e => .error e) = x := by intro x; cases x <;> rfl
    cases hp : s.obj.promise with
    | some x =>
      obtain ⟨w, hw⟩ := hi.promise x hp
      exact ⟨hi, w, (id _).trans hw⟩
    | none =>
      refine ⟨⟨hi.app, hi.opts, hi.sync, ?_⟩, s.runs, (id _).trans (by rw [hi.app, hi.opts]; rfl)⟩
      intro x hx
      simp only [Option.some.injEq] at hx
      exact ⟨s.runs, hx.symm.trans (by rw [hi.app, hi.opts]; rfl)⟩

theorem step_inv {a : App} {o : Opts V} {s : Session V} (op : Op) (hi : Inv H a o s) :
    Inv H a o (step H op s).2 := by
  cases op with
  | read k => exact (getSync_inv H hi).1
  | await => exact (await_inv H hi).1

theorem steps_inv {a : App} {o : Opts V} : ∀ (ops : List Op) (s : Session V), Inv H a o s →
    Inv H a o (steps H ops s).2
  | [], _, hi => hi
  | op :: ops, _, hi => steps_inv ops _ (step_inv H op hi)

theorem Reach.inv {a : App} {o : Opts V} {w : Nat} {s : Session V} (h : Reach H a o w s) :
    Inv H a o s := by
  obtain ⟨s0, ops, h0, rfl⟩ := h
  obtain ⟨rfl, -⟩ := render_ok H a o w s0 h0
  exact steps_inv H ops _ ⟨rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-! ## The server output, the props -/

/-- `b`, `h` and `t` are the nodes of the body and of the head and the hydratable table of a rendering
    of the root in the mode `m`, whose instance received the props object with the properties
    `ps` (sec-rendercomponent steps 4 and 5, sec-renderinstance, sec-ssr-output). `bl` are the
    constants that had no value when the template was rendered, none in an awaited render. -/
def Output (a : App) (ps : List (String × V)) (m : Api.Mode) (b h : List (DNode Unit))
    (t : Hydratable.Table V K) : Prop :=
  ∃ sc sc' bl, Receives H (H.ctx m) a ps sc ∧ runScript H m a.script sc [] = .ok (sc', t, bl) ∧
    ssrTree a.prog (H.body m bl) H.M H.fuel sc' a.body = .ok (b, h)

theorem runApp_output (a : App) (hn : (a.props.map (·.name)).Nodup) (ps : List (String × V)) (w : Nat)
    (m : Api.Mode) (b h : List (DNode Unit)) (t : Hydratable.Table V K)
    (hr : runApp H a ps w m = .ok (b, h, t)) : Output H a ps m b h t := by
  unfold runApp at hr
  split at hr
  · cases hr
  cases h1 : rootScope H (H.ctx m) a ps w with
  | error e => rw [h1] at hr; cases hr
  | ok sc =>
    rw [h1] at hr
    cases h2 : runScript H m a.script sc [] with
    | error e => simp only [bind, Except.bind, h2] at hr; cases hr
    | ok r =>
      obtain ⟨sc', t', bl⟩ := r
      cases h3 : ssrTree (L := Unit) a.prog (H.body m bl) H.M H.fuel sc' a.body with
      | error e => simp only [bind, Except.bind, h2, h3] at hr; cases hr
      | ok r =>
        obtain ⟨b', h'⟩ := r
        simp only [bind, Except.bind, h2, h3] at hr
        cases hr
        exact ⟨sc, sc', bl, rootScope_receives H _ a ps w hn sc h1, h2, h3⟩

/-- The mode in which awaiting renders the component. -/
def awaitMode : Api.Mode := if H.asyncMode = true then .async else .sync

/-- The hydratable table of an awaited rendering, and the calls of `hydratable` in the script. -/
theorem Output.table {a : App} {ps : List (String × V)} {b h : List (DNode Unit)}
    {t : Hydratable.Table V K} (ho : Output H a ps (awaitMode H) b h t) :
    t ≠ [] ↔ CallsHydratable a := by
  obtain ⟨sc, sc', bl, -, hs, -⟩ := ho
  unfold awaitMode at hs
  cases hm : H.asyncMode with
  | true =>
    simp only [hm, ite_true] at hs
    rw [(runScript_table H a.script sc [] sc' t bl hs).2]
    simp [CallsHydratable]
  | false =>
    simp only [hm, Bool.false_eq_true, ite_false] at hs
    obtain ⟨h1, h2⟩ := runScript_sync H _ _ _ _ _ _ hs
    exact iff_of_false (by simp [h1]) (h2 hm)

/-- The HTML that a property of a render result gives, for the nodes of the body and of the head
    (sec-render-result, sec-ssr-output). -/
def Key.htmlOf : Key → List (DNode Unit) → List (DNode Unit) → String
  | .head, _, h => String.ofList (serList h)
  | _, b, _ => String.ofList (serList b)

theorem perform_sync_output (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V) (w : Nat)
    (r : Api.RenderResult) (h : perform H a o w .sync = .ok r) :
    ∃ b hd, Output H a o.propsOf .sync b hd [] ∧ r = resultOf H o b hd none := by
  rw [perform_eq] at h
  split at h
  · cases h
  · cases hr : runApp H a o.propsOf w .sync with
    | error e => rw [hr] at h; cases e <;> cases h
    | ok x =>
      obtain ⟨b, hd, t⟩ := x
      rw [hr] at h
      cases h
      have ho := runApp_output H a hn _ w _ b hd t hr
      have ht : t = [] := by
        obtain ⟨sc, sc', bl, -, hs, -⟩ := ho
        exact (runScript_sync H _ _ _ _ _ _ hs).1
      subst ht
      exact ⟨b, hd, ho, rfl⟩

theorem perform_async_output (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V) (w : Nat)
    (r : Api.RenderResult) (h : perform H a o w .async = .ok r) :
    ∃ b hd t sc, Output H a o.propsOf .async b hd t ∧ (o.hydr H).serialize t = .ok sc ∧
      r = resultOf H o b hd sc := by
  rw [perform_eq] at h
  split at h
  · cases h
  · cases hr : runApp H a o.propsOf w .async with
    | error e => rw [hr] at h; cases e <;> cases h
    | ok x =>
      obtain ⟨b, hd, t⟩ := x
      rw [hr] at h
      simp only at h
      cases hs : (o.hydr H).serialize t with
      | error c => rw [hs] at h; cases h
      | ok sc =>
        rw [hs] at h
        cases h
        exact ⟨b, hd, t, sc, runApp_output H a hn _ w _ b hd t hr, hs, rfl⟩

/-- The HTML of the script of a hydratable table (sec-serializehydratables), empty when the table is. -/
def scriptHtml (o : Opts V) (t : Hydratable.Table V K) : String :=
  if t = [] then ""
  else String.ofList (serList [Hydratable.scriptElem (L := Unit) H.Z (o.nonce H.S) (o.hash H.S) t])

/-- The hashes of a render with a hydratable table (sec-hydratable-csp). -/
def scriptHashes (o : Opts V) (t : Hydratable.Table V K) : List String :=
  if t = [] ∨ o.hash H.S = false then []
  else [cspHash H.digest (String.ofList (Hydratable.scriptText H.Z t))]

/-- **The object of an awaited render** (api.render.thenable, sec-render-result): whenever awaiting a
    render result gives an object, its `body` is the HTML of the body of a rendering of the root, its
    `head` the script of the hydratable table followed by the HTML of the head of the same
    rendering, and `hashes.script` the list of the hash of that script, if there is one. -/
theorem await_output (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V) (w : Nat)
    (s : Session V) (hs : Reach H a o w s) (x : AObj V) (hx : (awaitObj H s).1 = .ok x) :
    ∃ b hd t, Output H a o.propsOf (awaitMode H) b hd t ∧ x.body = String.ofList (serList b) ∧
      x.head = scriptHtml H o t ++ String.ofList (serList hd) ∧ x.hashes = scriptHashes H o t := by
  obtain ⟨-, w', hw⟩ := await_inv H hs.inv
  rw [hw] at hx
  unfold awaitMode
  cases hm : H.asyncMode with
  | true =>
    simp only [hm, ite_true] at hx ⊢
    cases hp : perform H a o w' .async with
    | error e => rw [hp] at hx; cases hx
    | ok r =>
      rw [hp] at hx
      cases hx
      obtain ⟨b, hd, t, sc, ho, hsz, rfl⟩ := perform_async_output H a hn o w' r hp
      refine ⟨b, hd, t, ho, rfl, ?_⟩
      rcases serialize_ok H o t sc hsz with ⟨rfl, rfl⟩ | ⟨ht, rfl⟩
      · simp [asyncObj, resultOf, scriptHtml, scriptHashes]
      · cases hh : o.hash H.S <;>
        simp [asyncObj, resultOf, scriptHtml, scriptHashes, ht, hh]
  | false =>
    simp only [hm, Bool.false_eq_true, ite_false] at hx ⊢
    cases hp : perform H a o w' .sync with
    | error e => rw [hp] at hx; cases hx
    | ok r =>
      rw [hp] at hx
      cases hx
      obtain ⟨b, hd, ho, rfl⟩ := perform_sync_output H a hn o w' r hp
      exact ⟨b, hd, [], ho, rfl, by simp [syncObj, resultOf, scriptHtml], by simp [syncObj, scriptHashes]⟩

/-- **The Strings of a render result** (api.render.result, sec-render-result): whenever reading
    `head`, `body` or `html` gives a value, it is the HTML of the head or of the body of a rendering
    of the root (sec-ssr-output). -/
theorem read_output (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V) (w : Nat)
    (s : Session V) (hs : Reach H a o w s) (k : Key) (v : String)
    (hv : (readProp H k s).1 = .ok v) :
    ∃ b hd, Output H a o.propsOf .sync b hd [] ∧
      v = k.htmlOf b hd := by
  obtain ⟨-, w', hw⟩ := getSync_inv H hs.inv
  simp only [readProp, hw] at hv
  cases hp : perform H a o w' .sync with
  | error e => rw [hp] at hv; cases hv
  | ok r =>
    rw [hp] at hv
    obtain ⟨b, hd, ho, rfl⟩ := perform_sync_output H a hn o w' r hp
    refine ⟨b, hd, ho, ?_⟩
    cases k <;> · cases hv; simp [Key.get, Key.htmlOf, resultOf]

/-- **The root receives the `props` option** (api.render.props): every String that a render result
    gives when it is read, and every object that awaiting it gives, is the output of a rendering whose
    root instance received the props object `ps` of the options: its declared props, its rest element
    and, for `let props = $props()`, all the properties (`Receives`). -/
theorem render_props (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V)
    (ps : List (String × V)) (hp : o.props = some ps) (w : Nat) (s : Session V)
    (hs : Reach H a o w s) :
    (∀ k v, (readProp H k s).1 = .ok v → ∃ b hd, Output H a ps .sync b hd [] ∧
      v = k.htmlOf b hd) ∧
    (∀ x, (awaitObj H s).1 = .ok x → ∃ b hd t, Output H a ps (awaitMode H) b hd t ∧
      x.body = String.ofList (serList b) ∧
      x.head = scriptHtml H o t ++ String.ofList (serList hd)) := by
  have he : o.propsOf = ps := by simp [Opts.propsOf, hp]
  refine ⟨fun k v hv => he ▸ read_output H a hn o w s hs k v hv, fun x hx => ?_⟩
  obtain ⟨b, hd, t, h1, h2, h3, -⟩ := await_output H a hn o w s hs x hx
  exact ⟨b, hd, t, he ▸ h1, h2, h3⟩

/-- **A render of a root that receives the props gives its output** (api.render.props,
    api.render.result): the converse of `read_output`. When the `idPrefix` is valid and the fallback
    expressions, the script and the template can be evaluated for the props object of the options,
    reading a new render result gives Strings, and they are the HTML of that output. -/
theorem read_complete (a : App) (o : Opts V) (w : Nat) (s : Session V) (hs : render H a o w = .ok s)
    (hp : badPrefix H o = false) (hf : a.asyncFallback H = false) (sc sc' : Scope V)
    (t : Hydratable.Table V K) (bl : List String) (b hd : List (DNode Unit))
    (h1 : rootScope H (H.ctx .sync) a o.propsOf w = .ok sc)
    (h2 : runScript H .sync a.script sc [] = .ok (sc', t, bl))
    (h3 : ssrTree a.prog (H.body .sync bl) H.M H.fuel sc' a.body = .ok (b, hd)) (k : Key) :
    (readProp H k s).1 = .ok (k.htmlOf b hd) := by
  obtain ⟨rfl, -⟩ := render_ok H a o w s hs
  have hr : runApp H a o.propsOf w .sync = .ok (b, hd, t) := by
    simp [runApp, hf, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  simp only [readProp, getSync, perform_eq, hp, hr, Bool.false_eq_true, ite_false]
  cases k <;> simp [Except.map, Key.get, Key.htmlOf, resultOf]

/-- **An awaited render of a root that receives the props gives its output** (api.render.props,
    api.render.thenable): the converse of `await_output`. When, besides, the values of the
    hydratable table can be serialized, awaiting a new render result gives an object with that
    output. -/
theorem await_complete (a : App) (o : Opts V) (w : Nat) (s : Session V) (hs : render H a o w = .ok s)
    (hp : badPrefix H o = false) (hf : awaitMode H = .sync → a.asyncFallback H = false)
    (sc sc' : Scope V) (t : Hydratable.Table V K) (bl : List String) (b hd : List (DNode Unit))
    (h1 : rootScope H (H.ctx (awaitMode H)) a o.propsOf w = .ok sc)
    (h2 : runScript H (awaitMode H) a.script sc [] = .ok (sc', t, bl))
    (h3 : ssrTree a.prog (H.body (awaitMode H) bl) H.M H.fuel sc' a.body = .ok (b, hd))
    (hz : ∃ r, (o.hydr H).serialize t = .ok r) :
    ∃ x, (awaitObj H s).1 = .ok x ∧ x.body = String.ofList (serList b) ∧
      x.head = scriptHtml H o t ++ String.ofList (serList hd) ∧ x.hashes = scriptHashes H o t := by
  obtain ⟨rfl, -⟩ := render_ok H a o w s hs
  have hr : runApp H a o.propsOf w (awaitMode H) = .ok (b, hd, t) := by
    have : ¬(awaitMode H = .sync ∧ a.asyncFallback H = true) := by
      rintro ⟨h, h'⟩; rw [hf h] at h'; cases h'
    simp [runApp, this, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  unfold awaitMode at hr h2
  unfold awaitObj thenCall
  cases hm : H.asyncMode with
  | false =>
    simp only [hm, Bool.false_eq_true, ite_false] at hr h2
    have ht := (runScript_sync H _ _ _ _ _ _ h2).1
    subst ht
    refine ⟨syncObj (resultOf H o b hd none), ?_, rfl, ?_, ?_⟩
    · simp only [ite_true, getSync, perform_eq, hp, hr, Bool.false_eq_true, ite_false]; rfl
    · simp [syncObj, resultOf, scriptHtml]
    · simp [syncObj, scriptHashes]
  | true =>
    simp only [hm, ite_true] at hr h2
    obtain ⟨r, hz⟩ := hz
    refine ⟨asyncObj (resultOf H o b hd r), ?_, rfl, ?_⟩
    · simp only [Bool.true_eq_false, ite_false, perform_eq, hp, hr, hz, Bool.false_eq_true]; rfl
    · rcases serialize_ok H o t r hz with ⟨rfl, rfl⟩ | ⟨ht, rfl⟩
      · simp [asyncObj, resultOf, scriptHtml, scriptHashes]
      · cases hh : o.hash H.S <;> simp [asyncObj, resultOf, scriptHtml, scriptHashes, ht, hh]

/-! ## Options that a render treats alike -/

/-- Two options that RenderComponent cannot tell apart. -/
structure Alike (o o' : Opts V) : Prop where
  props : o.propsOf = o'.propsOf
  bad : badPrefix H o = badPrefix H o'
  hash : o.hash H.S = o'.hash H.S
  nonce : o.nonce H.S = o'.nonce H.S

theorem Alike.perform {o o' : Opts V} (h : Alike H o o') (a : App) (w : Nat) (m : Api.Mode) :
    perform H a o w m = perform H a o' w m := by
  have h1 : o.hydr H = o'.hydr H := by simp only [Opts.hydr, h.hash, h.nonce]
  have h2 : resultOf H o = resultOf H o' := by
    funext b hd sc; simp only [resultOf, h.hash]
  rw [perform_eq, perform_eq, h.bad, h.props, h1, h2]

/-- Two sessions that differ only in options that are alike. -/
structure Same (s s' : Session V) : Prop where
  app : s.app = s'.app
  obj : s.obj = s'.obj
  runs : s.runs = s'.runs
  opts : Alike H s.opts s'.opts

theorem Same.getSync {s s' : Session V} (h : Same H s s') :
    (getSync H s).1 = (getSync H s').1 ∧ Same H (getSync H s).2 (getSync H s').2 := by
  unfold SvelteSSR.Pkg18SsrHydration01.getSync
  rw [h.obj]
  cases s'.obj.sync with
  | some r => exact ⟨rfl, h⟩
  | none =>
    refine ⟨by simp only [h.app, h.runs, h.opts.perform], ⟨h.app, ?_, ?_, h.opts⟩⟩
    · simp only [h.app, h.runs, h.opts.perform]
    · simp only [h.runs, nextRuns_eq, h.opts.bad]

theorem Same.await {s s' : Session V} (h : Same H s s') :
    (awaitObj H s).1 = (awaitObj H s').1 ∧ Same H (awaitObj H s).2 (awaitObj H s').2 := by
  unfold awaitObj thenCall
  cases H.asyncMode with
  | false =>
    obtain ⟨h1, h2⟩ := h.getSync
    exact ⟨by simp only [h1, ite_true], h2⟩
  | true =>
    simp only [Bool.true_eq_false, ite_false]
    rw [h.obj]
    cases s'.obj.promise with
    | some r => exact ⟨rfl, h⟩
    | none =>
      refine ⟨by simp only [h.app, h.runs, h.opts.perform], ⟨h.app, ?_, ?_, h.opts⟩⟩
      · simp only [h.app, h.runs, h.opts.perform]
      · simp only [h.runs, nextRuns_eq, h.opts.bad]

theorem Same.steps : ∀ (ops : List Op) {s s' : Session V}, Same H s s' →
    (steps H ops s).1 = (steps H ops s').1
  | [], _, _, _ => rfl
  | .read k :: ops, s, s', h => by
    obtain ⟨h1, h2⟩ := h.getSync
    simp only [SvelteSSR.Pkg18SsrHydration01.steps, step, readProp, h1]
    rw [Same.steps ops h2]
  | .await :: ops, s, s', h => by
    obtain ⟨h1, h2⟩ := h.await
    simp only [SvelteSSR.Pkg18SsrHydration01.steps, step, h1]
    rw [Same.steps ops h2]

/-- `render` with one or the other options: both throw the same or both return, and then a program
    observes the same from the two results, whatever it does with them. -/
def Indistinguishable (a : App) (o o' : Opts V) (w : Nat) : Prop :=
  (∀ e, render H a o w = .error e ↔ render H a o' w = .error e) ∧
  ∀ s s', render H a o w = .ok s → render H a o' w = .ok s' →
    ∀ ops, (steps H ops s).1 = (steps H ops s').1

theorem Alike.render {o o' : Opts V} (h : Alike H o o')
    (hc : (o.hash H.S = true ∧ o.nonceB H.S = true) ↔ (o'.hash H.S = true ∧ o'.nonceB H.S = true))
    (a : App) (w : Nat) : Indistinguishable H a o o' w := by
  refine ⟨fun e => ?_, fun s s' h1 h2 ops => ?_⟩
  · unfold SvelteSSR.Pkg18SsrHydration01.render
    simp only [hc]
    split
    · exact Iff.rfl
    · simp
  · obtain ⟨rfl, -⟩ := render_ok H a o w s h1
    obtain ⟨rfl, -⟩ := render_ok H a o' w s' h2
    exact Same.steps H ops ⟨rfl, rfl, rfl, h⟩

/-- **Without the `props` option, the root receives an empty props object** (api.render.props-default):
    a render without `props` cannot be told apart from one with `props: {}`, and the instance of
    every output received an object without properties: every declared prop with a fallback
    expression has the value of that expression, every other one is undefined, and the rest
    element (or the whole object) has no property. -/
theorem render_props_default (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V)
    (hp : o.props = none) (w : Nat) :
    Indistinguishable H a o { o with props := some [] } w ∧
    (∀ s, Reach H a o w s →
      (∀ k v, (readProp H k s).1 = .ok v → ∃ b hd, Output H a [] .sync b hd [] ∧
        v = k.htmlOf b hd) ∧
      (∀ x, (awaitObj H s).1 = .ok x → ∃ b hd t, Output H a [] (awaitMode H) b hd t ∧
        x.body = String.ofList (serList b) ∧
        x.head = scriptHtml H o t ++ String.ofList (serList hd))) ∧
    ∀ m sc, Receives H (H.ctx m) a [] sc →
      (∀ d ∈ a.props, a.rest ≠ some d.name → ∃ b, sc.lookup d.name = some (.val b) ∧
        match d.dflt with
        | none => b = (H.ctx m).undefined
        | some e => ∃ sc0 pre post, a.props = pre ++ d :: post ∧ sc0 <:+ sc ∧
            sc0.map (·.1) = (pre.map (·.name)).reverse ++ ["runs"] ∧ (H.ctx m).eval sc0 e = .ok b) ∧
      (∀ n, a.rest = some n → sc.lookup n = some (.val (H.mkObj []))) := by
  have he : o.propsOf = [] := by simp [Opts.propsOf, hp]
  have hal : Alike H o { o with props := some [] } := ⟨by simp [Opts.propsOf, hp], rfl, rfl, rfl⟩
  refine ⟨hal.render H Iff.rfl a w, ?_, ?_⟩
  · intro s hs
    refine ⟨fun k v hv => he ▸ read_output H a hn o w s hs k v hv, fun x hx => ?_⟩
    obtain ⟨b, hd, t, h1, h2, h3, -⟩ := await_output H a hn o w s hs x hx
    exact ⟨b, hd, t, he ▸ h1, h2, h3⟩
  · intro m sc hr
    refine ⟨fun d hd h => ?_, fun n h => hr.rest n h⟩
    obtain ⟨b, h1, -, h2⟩ := hr.declared d hd h
    exact ⟨b, h1, h2 (fun _ h => by simp at h)⟩

/-! ## The checks -/

/-- **`invalid_csp`** (api.render.csp-invalid): the call of `render` itself throws, exactly when the
    `csp` option has a truthy `hash` and a truthy `nonce`; the error is `invalid_csp`. Otherwise
    the call returns, and has created no instance of the component. -/
theorem render_csp_invalid (a : App) (o : Opts V) (w : Nat) :
    (render H a o w = .error (.svelte "invalid_csp") ↔
      ∃ c h n, o.csp = some c ∧ c.hash = some h ∧ H.S.truthy h = true ∧ c.nonce = some n ∧
        H.S.truthy n = true) ∧
    ((∀ s, render H a o w ≠ .ok s) → render H a o w = .error (.svelte "invalid_csp")) ∧
    ∀ s, render H a o w = .ok s → s.runs = w ∧ s.obj.sync = none ∧ s.obj.promise = none := by
  refine ⟨?_, ?_, ?_⟩
  · unfold render Opts.hash Opts.nonceB
    constructor
    · intro h
      split at h
      · rename_i hc
        cases hcs : o.csp with
        | none => simp [hcs, toBool] at hc
        | some c =>
          cases hh : c.hash with
          | none => simp [hcs, hh, toBool] at hc
          | some v =>
            cases hn : c.nonce with
            | none => simp [hcs, hn, toBool] at hc
            | some n =>
              simp only [hcs, hh, hn, toBool, Option.bind_some] at hc
              exact ⟨c, v, n, rfl, hh, hc.1, hn, hc.2⟩
      · cases h
    · rintro ⟨c, h, n, hc, hh, h1, hn, h2⟩
      simp [hc, hh, hn, toBool, h1, h2]
  · intro h
    unfold render at h ⊢
    split
    · rfl
    · rename_i hc; simp [hc] at h
  · intro s h
    obtain ⟨rfl, -⟩ := render_ok H a o w s h
    exact ⟨rfl, rfl, rfl⟩

/-- Whether an outcome is the exception `e`. -/
def Out.isError (e : Api.Exc V) : Out V → Prop
  | .str r => r = .error e
  | .obj r => r = .error e

theorem badPrefix_iff (o : Opts V) :
    badPrefix H o = true ↔ ∃ v p x y, o.idPrefix = some v ∧ H.S.string? v = some p ∧
      p = x ++ "--" ++ y := by
  unfold badPrefix Opts.api
  constructor
  · intro h
    cases hi : o.idPrefix with
    | none => simp [hi] at h
    | some v =>
      cases hv : H.S.string? v with
      | none => simp [hi, hv] at h
      | some p =>
        simp only [hi, hv, Option.bind_some, Option.map_some, Option.getD_some] at h
        obtain ⟨x, y, e⟩ := (hasDashDash_iff p).mp h
        exact ⟨v, p, x, y, rfl, hv, e⟩
  · rintro ⟨v, p, x, y, hi, hv, e⟩
    simp only [hi, hv, Option.bind_some, Option.map_some, Option.getD_some]
    exact (hasDashDash_iff p).mpr ⟨x, y, e⟩

/-- **`invalid_id_prefix`** (api.render.id-prefix-invalid): when `idPrefix` is a String that contains
    `--` and the `csp` option is valid, the call of `render` returns, every read of `head`, `body` or
    `html` throws `invalid_id_prefix` and every await is rejected with it, however often and in
    whatever order, and the component is never instantiated. When it is not such a String, the
    option makes no render fail: the result cannot be told apart from one without `idPrefix`
    (its effect on `$props.id()`, which the model does not have, is api.render.id-prefix). -/
theorem render_id_prefix_invalid (a : App) (o : Opts V) (w : Nat) :
    ((∃ v p x y, o.idPrefix = some v ∧ H.S.string? v = some p ∧ p = x ++ "--" ++ y) →
      ∀ s, render H a o w = .ok s → ∀ ops, (steps H ops s).2.runs = w ∧
        ∀ q ∈ (steps H ops s).1, q.2.isError (.svelte "invalid_id_prefix")) ∧
    ((¬∃ v p x y, o.idPrefix = some v ∧ H.S.string? v = some p ∧ p = x ++ "--" ++ y) →
      Indistinguishable H a o { o with idPrefix := none } w) := by
  constructor
  · intro hb s hs
    have hb := (badPrefix_iff H o).mpr hb
    have hp : ∀ w m, perform H a o w m = .error (.svelte "invalid_id_prefix") := by
      intro w m; rw [perform_eq]; simp [hb]
    obtain ⟨rfl, -⟩ := render_ok H a o w s hs
    have key : ∀ (ops : List Op) (s : Session V), s.app = a → s.opts = o → s.obj.sync = none →
        s.runs = w → (∀ x, s.obj.promise = some x → x = .error (.svelte "invalid_id_prefix")) →
        (steps H ops s).2.runs = w ∧
        ∀ q ∈ (steps H ops s).1, q.2.isError (.svelte "invalid_id_prefix") := by
      intro ops
      induction ops with
      | nil => intro s _ _ _ h _; exact ⟨h, fun q hq => by simp [steps] at hq⟩
      | cons op ops ih =>
        intro s h1 h2 h3 h4 h5
        have hg : getSync H s = (.error (.svelte "invalid_id_prefix"), s) := by
          obtain ⟨sa, so, ⟨sy, pr⟩, sr⟩ := s
          simp only at h1 h2 h3
          subst h1 h2 h3
          simp [getSync, hp, nextRuns_eq, hb, Except.toOption]
        cases op with
        | read k =>
          have hs' : (step H (.read k) s) = (.str (.error (.svelte "invalid_id_prefix")), s) := by
            simp [step, readProp, hg, Except.map]
          simp only [steps, hs']
          obtain ⟨i1, i2⟩ := ih s h1 h2 h3 h4 h5
          exact ⟨i1, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact rfl
            · exact i2 q hq⟩
        | await =>
          have hs' : ∃ s', (step H .await s) = (.obj (.error (.svelte "invalid_id_prefix")), s') ∧
              s'.app = a ∧ s'.opts = o ∧ s'.obj.sync = none ∧ s'.runs = w ∧
              (∀ x, s'.obj.promise = some x → x = .error (.svelte "invalid_id_prefix")) := by
            unfold step awaitObj thenCall
            cases H.asyncMode with
            | false => exact ⟨s, by cases H.thenThrows <;> simp [hg], h1, h2, h3, h4, h5⟩
            | true =>
              cases hpr : s.obj.promise with
              | some x =>
                have := h5 x hpr
                subst this
                exact ⟨s, by simp, h1, h2, h3, h4, h5⟩
              | none =>
                refine ⟨⟨a, o, ⟨s.obj.sync, some (.error (.svelte "invalid_id_prefix"))⟩, nextRuns H o s.runs⟩,
                  by simp [h1, h2, hp, Except.map], rfl, rfl, h3, ?_, ?_⟩
                · simp [nextRuns_eq, hb, h4]
                · intro x hx; simp at hx; exact hx.symm
          obtain ⟨s', e, g1, g2, g3, g4, g5⟩ := hs'
          simp only [steps, e]
          obtain ⟨i1, i2⟩ := ih s' g1 g2 g3 g4 g5
          exact ⟨i1, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact rfl
            · exact i2 q hq⟩
    exact fun ops => key ops _ rfl rfl rfl rfl (fun _ h => by simp at h)
  · intro hb
    have hb : badPrefix H o = false := by
      cases h : badPrefix H o with
      | false => rfl
      | true => exact absurd ((badPrefix_iff H o).mp h) hb
    have hal : Alike H o { o with idPrefix := none } := ⟨rfl, hb, rfl, rfl⟩
    exact hal.render H Iff.rfl a w

end SvelteSSR.Pkg18SsrHydration01
