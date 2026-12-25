/-
  Annex D.7 (SvelteSSR): the imperative API: `render`, `hydrate`, `mount` and `unmount`
  (sec-annex-d-ssr-full-api).

  The functions of chapter 18 are algorithms around the rendering of a component
  (sec-rendercomponent, sec-hydrate, sec-component-mount). This file models them over an abstract
  component: what its rendering produces is a parameter (`RunOut`, `HRoot`), so every theorem holds
  for every component, and the core language of SvelteRender is one instance
  (`hydrate_is_api`, which shows that the `hydrate` of `SvelteSSR/Hydrate.lean` is the algorithm of
  sec-hydrate for it).

  * `renderComponent` (sec-rendercomponent): the checks of `idPrefix`, synchronous and
    asynchronous rendering (`await_invalid`), the serialization of hydratable values, the
    `onDestroy` callbacks and the abort of the render, and the composition of `head` and `body`
    (ssr.output.order); `renderApi` (sec-render) with the check of `csp`, and the render result
    (sec-render-result).
  * `hydrateApi` (sec-hydrate): the root marker, HydrateRoot, Svelte runtime errors, `recover`,
    `intro` and the mount of the recovery.
  * `mountApi` and `unmountApi` (sec-component-mount, sec-imperative-api-mount): a failing mount
    removes what it added, so the target and the global listeners are as they were; several root
    instances in one target are independent.
  * `recoverDoc` (sec-hydrate steps 8-9): the recovery empties the target, removes the global
    listeners of the failed attempt and mounts the component.
-/
import SvelteSSR.FullUpdate

namespace SvelteSSR.Api

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

/-! ## `render` -/

/-- The mode of RenderComponent (sec-rendercomponent): reading the result, or awaiting it. -/
inductive Mode where
  | sync
  | async
deriving Repr, BEq, DecidableEq, Inhabited

/-- An exception of the server API (sec-ssr-hydration-conventions): a user exception (the value
    thrown by user code) or a Svelte runtime error with its code. -/
inductive Exc (E : Type) where
  | user (e : E)
  | svelte (code : String)
deriving Repr, BEq, DecidableEq

/-- What RenderInstance produces for the root instance (sec-renderinstance,
    sec-annex-d-ssr-full-api): the HTML strings appended to [[Head]] and [[Body]], the last title
    ([[Title]]), the injected styles ([[Styles]]), and the hydratable table of the render
    (sec-hydratable-server), of a type `T` that SerializeHydratables reads. -/
structure RunOut (T : Type) where
  head : List String
  body : List String
  title : String
  styles : List String
  hydratables : T

/-- The rendering of the root instance by a component, as a parameter
    (sec-annex-d-ssr-full-api): for a mode, the completion of step 5 (the output, or the exception
    that no boundary handles), in async mode once every asynchronous piece of work has settled
    (step 6); whether step 5 started asynchronous work outside a boundary with a `pending`
    snippet (sec-async-server), which is independent of how step 5 completes; and the outcomes of
    the `onDestroy` callbacks registered during the render, in the order in which RenderComponent
    calls them (lifecycle.ondestroy.server), each `none` when it returns and `some e` when it
    throws `e`. -/
structure Component (E T : Type) where
  run : Mode → Except (Exc E) (RunOut T)
  started : Mode → Bool
  callbacks : Mode → List (Option E)

/-- The options of `render` (sec-render-options) that RenderComponent reads. -/
structure RenderOpts where
  idPrefix : Option String := none
  cspHash : Bool := false
  cspNonce : Bool := false
deriving Repr, Inhabited

/-- What happens during a render, in order (sec-rendercomponent steps 9 and 10): an `onDestroy` callback
    is called (its index), the render's abort signal is aborted. -/
inductive Event where
  | callback (i : Nat)
  | abort
deriving Repr, BEq, DecidableEq

/-- The result of RenderComponent (sec-rendercomponent step 14): `head`, `body` and the CSP
    hashes. -/
structure RenderResult where
  head : String
  body : String
  hashes : List String
deriving Repr, BEq, Inhabited

/-- Whether a String contains `--` (render.id-prefix-invalid). -/
def hasDashDash (s : String) : Bool := decide ((s.splitOn "--").length > 1)

/-- SerializeHydratables (sec-serializehydratables), as a parameter of the model: for a hydratable
    table, `none` when it is empty (step 1), the HTML of the `script` element and its text
    (step 5), or the code of the runtime error that it throws (step 4); `hash` is the CSP hash of
    a script text (api.hydratable.csp.hash). `Hydratable.hydrOf` (FullHydratable.lean) is the
    instance of the model of hydratable values. -/
structure Hydr (T : Type) where
  serialize : T → Except String (Option (String × String))
  hash : String → String

/-- The first exception of the `onDestroy` callbacks (sec-rendercomponent step 9.b). -/
def firstThrow {E : Type} : List (Option E) → Option E
  | [] => none
  | none :: cs => firstThrow cs
  | some e :: _ => some e

/-- The events of steps 9 and 10 (sec-rendercomponent): every callback in order, then the abort. -/
def destroyEvents {E : Type} (cbs : List (Option E)) : List Event :=
  (List.range cbs.length).map Event.callback ++ [.abort]

/-- The completion of steps 5 to 7 of RenderComponent (sec-rendercomponent): the completion of
    RenderInstance (step 5); in sync mode, `await_invalid` when step 5 started asynchronous work
    outside a boundary with a `pending` snippet, whether or not it threw (step 6,
    async.ssr.sync-invalid); in async mode after a normal completion, SerializeHydratables, whose
    exception replaces the completion (step 7). The normal outcome carries the script of step 7. -/
def completion {E T : Type} (H : Hydr T) (c : Component E T) (m : Mode) :
    Except (Exc E) (RunOut T × Option (String × String)) :=
  if m = .sync ∧ c.started m = true then .error (.svelte "await_invalid")
  else match c.run m with
    | .error e => .error e
    | .ok r =>
      if m = .async then
        match H.serialize r.hydratables with
        | .ok sc => .ok (r, sc)
        | .error code => .error (.svelte code)
      else .ok (r, none)

/-- Steps 12-14 of RenderComponent (sec-rendercomponent, ssr.output.order): the `head` is the
    hydratable script, the head content, the title and the styles, in this order; the `body` is
    the template's HTML; `hashes` lists the hash of the script's text when `csp.hash` is truthy. -/
def resultOf {T : Type} (H : Hydr T) (o : RenderOpts) (r : RunOut T) (sc : Option (String × String)) :
    RenderResult :=
  { head := (sc.map (·.1)).getD "" ++ String.join r.head ++ r.title ++ String.join r.styles,
    body := String.join r.body,
    hashes := match sc with
      | some (_, text) => if o.cspHash = true then [H.hash text] else []
      | none => [] }

/-- Steps 8 and 11 of RenderComponent (sec-rendercomponent): after a normal completion, the first
    exception of a callback, if any, is the outcome; after an abrupt one, the outcome is its
    exception (step 10 ignores those of the callbacks). -/
def finish {E T : Type} (H : Hydr T) (o : RenderOpts) (cbs : List (Option E)) :
    Except (Exc E) (RunOut T × Option (String × String)) → Except (Exc E) RenderResult
  | .ok (r, sc) =>
    match firstThrow cbs with
    | some e => .error (.user e)
    | none => .ok (resultOf H o r sc)
  | .error e => .error e

/-- RenderComponent(component, options, mode) (sec-rendercomponent): the result or the exception,
    with the events of steps 9 and 10. The failed render calls the callbacks before the abort,
    one of the orders that step 10.a allows. -/
def renderComponent {E T : Type} (H : Hydr T) (c : Component E T) (o : RenderOpts) (m : Mode) :
    Except (Exc E) RenderResult × List Event :=
  -- step 1 (api.render.id-prefix-invalid)
  if (o.idPrefix.map hasDashDash).getD false = true then (.error (.svelte "invalid_id_prefix"), [])
  else (finish H o (c.callbacks m) (completion H c m), destroyEvents (c.callbacks m))

/-- A render result (sec-render-result): reading `head`, `body` or `html` performs
    RenderComponent once in sync mode; awaiting it performs it in async mode. -/
structure ResultObj (E : Type) where
  sync : Except (Exc E) RenderResult
  awaited : Except (Exc E) RenderResult

/-- `render(component, options)` (sec-render): throws `invalid_csp` itself when `csp` has a truthy
    `hash` and a truthy `nonce` (step 2), otherwise returns a render result (step 3). -/
def renderApi {E T : Type} (H : Hydr T) (c : Component E T) (o : RenderOpts) :
    Except (Exc E) (ResultObj E) :=
  if o.cspHash = true ∧ o.cspNonce = true then .error (.svelte "invalid_csp")
  else .ok { sync := (renderComponent H c o .sync).1, awaited := (renderComponent H c o .async).1 }

/-- The `html` property of a render result read synchronously (api.render.html-alias). -/
def ResultObj.html {E : Type} (r : ResultObj E) : Except (Exc E) String := r.sync.map (·.body)

section render
variable {E T : Type} (H : Hydr T) (c : Component E T) (o : RenderOpts)

/-- **`invalid_csp`** (api.render.csp-invalid): the call to `render` itself throws when `csp` has a
    truthy `hash` and a truthy `nonce`. -/
theorem render_csp_invalid (hh : o.cspHash = true) (hn : o.cspNonce = true) :
    renderApi H c o = .error (.svelte "invalid_csp") := by
  simp [renderApi, hh, hn]

/-- **`invalid_id_prefix`** (api.render.id-prefix-invalid): an `idPrefix` that contains `--` makes
    the render fail with `invalid_id_prefix`, read or awaited, and no callback runs. -/
theorem render_id_prefix_invalid (p : String) (hp : o.idPrefix = some p) (hd : hasDashDash p = true)
    (m : Mode) : renderComponent H c o m = (.error (.svelte "invalid_id_prefix"), []) := by
  simp [renderComponent, hp, hd]

/-- **`await_invalid`** (async.ssr.sync-invalid, sec-rendercomponent step 6): reading the result of
    a component whose render starts asynchronous work outside a boundary with a `pending` snippet
    fails with `await_invalid`, also when the render then throws, and every callback still runs
    before the abort. -/
theorem render_sync_await_invalid (hp : (o.idPrefix.map hasDashDash).getD false = false)
    (ha : c.started .sync = true) :
    renderComponent H c o .sync = (.error (.svelte "await_invalid"), destroyEvents (c.callbacks .sync)) := by
  simp [renderComponent, hp, completion, ha, finish]

/-- **Awaiting a synchronous component** (api.render.sync-mode-await): when a component starts no
    asynchronous work, serializes no hydratable value and renders and destroys the same way in
    both modes, awaiting its render result gives the `head` and `body` of reading it. -/
theorem render_sync_mode_await (r : RunOut T) (hs : c.run .sync = .ok r) (ha : c.run .async = .ok r)
    (hn : c.started .sync = false) (hy : H.serialize r.hydratables = .ok none)
    (hc : c.callbacks .sync = c.callbacks .async) :
    ((renderComponent H c o .async).1.map fun x => (x.head, x.body)) =
      ((renderComponent H c o .sync).1.map fun x => (x.head, x.body)) := by
  unfold renderComponent
  by_cases hp : (o.idPrefix.map hasDashDash).getD false = true
  · simp [hp]
  · simp only [hp, Bool.false_eq_true, ite_false, completion, hs, ha, hn, hy, hc]
    simp only [reduceCtorEq, and_false, ite_false, ite_true]
    unfold finish
    cases firstThrow (c.callbacks .async) with
    | some e => rfl
    | none => simp [resultOf, Except.map]

/-- **Exceptions propagate** (api.render.throw, ssr.render.ondestroy-throw-failed): when the
    rendering throws, and no `await_invalid` replaces the exception (step 6), the render fails
    with that exception, not with one of a callback, and every callback registered before the
    failure still runs, before the abort. -/
theorem render_throw (m : Mode) (e : Exc E) (hp : (o.idPrefix.map hasDashDash).getD false = false)
    (hs : ¬(m = .sync ∧ c.started m = true)) (hr : c.run m = .error e) :
    renderComponent H c o m = (.error e, destroyEvents (c.callbacks m)) := by
  simp only [renderComponent, hp, Bool.false_eq_true, ite_false, completion, hs, hr, finish]

/-- **A failed serialization of hydratable values fails the render** (sec-rendercomponent step 7,
    api.hydratable.server.rejected, api.hydratable.server.unserializable-promise): when the awaited
    render produced its content and SerializeHydratables throws, the awaited render fails with
    that error, and every callback still runs before the abort. -/
theorem render_serialize_failed (r : RunOut T) (code : String)
    (hp : (o.idPrefix.map hasDashDash).getD false = false) (hr : c.run .async = .ok r)
    (hs : H.serialize r.hydratables = .error code) :
    renderComponent H c o .async = (.error (.svelte code), destroyEvents (c.callbacks .async)) := by
  simp [renderComponent, hp, completion, hr, hs, finish]

/-- **A throwing `onDestroy` callback** (ssr.render.ondestroy-throw): when the content was produced
    (steps 5 to 7 complete normally) and a callback throws, the render fails with the first
    exception of a callback, and every callback still runs. -/
theorem render_ondestroy_throw (m : Mode) (p : RunOut T × Option (String × String)) (e : E)
    (hp : (o.idPrefix.map hasDashDash).getD false = false) (hc : completion H c m = .ok p)
    (hf : firstThrow (c.callbacks m) = some e) :
    renderComponent H c o m = (.error (.user e), destroyEvents (c.callbacks m)) := by
  simp [renderComponent, hp, hc, finish, hf]

/-- **Callbacks before the abort** (ssr.render.ondestroy-before-abort): in every render that gets
    past the check of `idPrefix`, the callbacks run in order and the abort signal is aborted after
    the last of them. -/
theorem render_events (m : Mode) (hp : (o.idPrefix.map hasDashDash).getD false = false) :
    (renderComponent H c o m).2 = destroyEvents (c.callbacks m) := by
  simp [renderComponent, hp]

theorem destroyEvents_abort_last (cbs : List (Option E)) :
    ∃ pre, destroyEvents cbs = pre ++ [.abort] ∧ Event.abort ∉ pre := by
  refine ⟨(List.range cbs.length).map Event.callback, rfl, ?_⟩
  simp

theorem renderComponent_ok (m : Mode) (res : RenderResult) (evs : List Event)
    (h : renderComponent H c o m = (.ok res, evs)) :
    ∃ p, completion H c m = .ok p ∧ firstThrow (c.callbacks m) = none ∧ res = resultOf H o p.1 p.2 := by
  unfold renderComponent at h
  split at h
  · cases h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h, -⟩ := h
    cases hc : completion H c m with
    | error e => rw [hc] at h; simp [finish] at h
    | ok p =>
      rw [hc] at h
      obtain ⟨r, sc⟩ := p
      simp only [finish] at h
      split at h
      · cases h
      · rename_i hf
        cases h
        exact ⟨(r, sc), rfl, hf, rfl⟩

theorem completion_sync (p : RunOut T × Option (String × String)) (h : completion H c .sync = .ok p) :
    p.2 = none := by
  unfold completion at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp at h
      cases h
      rfl

/-- **The parts of `head`, in order** (ssr.output.order, sec-ssr-output): a successful render has
    the hydratable script (in async mode, when the table is not empty), the head content, the
    title and the styles, in this order, and the `body` of the template. -/
theorem render_output (m : Mode) (res : RenderResult) (evs : List Event)
    (h : renderComponent H c o m = (.ok res, evs)) :
    ∃ r sc, completion H c m = .ok (r, sc) ∧
      res.head = (sc.map (·.1)).getD "" ++ String.join r.head ++ r.title ++ String.join r.styles ∧
      res.body = String.join r.body := by
  obtain ⟨⟨r, sc⟩, hc, -, rfl⟩ := renderComponent_ok H c o m res evs h
  exact ⟨r, sc, hc, rfl, rfl⟩

/-- **An empty head** (ssr.output.head-empty): without head content, title, styles and hydratable
    script, the `head` of a successful render is empty. -/
theorem render_head_empty (m : Mode) (res : RenderResult) (evs : List Event)
    (h : renderComponent H c o m = (.ok res, evs))
    (hn : ∀ r sc, completion H c m = .ok (r, sc) →
      r.head = [] ∧ r.title = "" ∧ r.styles = [] ∧ sc = none) :
    res.head = "" := by
  obtain ⟨r, sc, hc, hh, -⟩ := render_output H c o m res evs h
  obtain ⟨h1, h2, h3, h4⟩ := hn r sc hc
  rw [hh, h1, h2, h3, h4]
  rfl

/-- **Hashes** (api.render.hashes, api.hydratable.csp.none): without a truthy `csp.hash`, or when
    no hydratable script is added (a synchronous read, or an empty table), `hashes.script` is
    empty. -/
theorem render_hashes_empty (m : Mode) (res : RenderResult) (evs : List Event)
    (h : renderComponent H c o m = (.ok res, evs))
    (hn : o.cspHash = false ∨ m = .sync ∨ ∀ r, c.run m = .ok r → H.serialize r.hydratables = .ok none) :
    res.hashes = [] := by
  obtain ⟨⟨r, sc⟩, hc, -, rfl⟩ := renderComponent_ok H c o m res evs h
  simp only [resultOf]
  rcases hn with hn | hn | hn
  · cases sc with
    | none => rfl
    | some p => simp [hn]
  · subst hn
    have := completion_sync H c (r, sc) hc
    simp only at this
    subst this
    rfl
  · have hsc : sc = none := by
      unfold completion at hc
      split at hc
      · cases hc
      · split at hc
        · cases hc
        · rename_i r' hr
          split at hc
          · rw [hn r' hr] at hc
            simp at hc
            exact hc.2.symm
          · simp at hc; exact hc.2.symm
    subst hsc
    rfl

/-- **Hashes of the script** (api.hydratable.csp.hash): with a truthy `csp.hash`, an awaited render
    that adds a hydratable script lists the hash of its text. -/
theorem render_hashes_script (r : RunOut T) (html text : String) (res : RenderResult) (evs : List Event)
    (h : renderComponent H c o .async = (.ok res, evs))
    (hc : completion H c .async = .ok (r, some (html, text))) (hh : o.cspHash = true) :
    res.hashes = [H.hash text] := by
  obtain ⟨p, hc', -, rfl⟩ := renderComponent_ok H c o .async res evs h
  rw [hc] at hc'
  cases hc'
  simp [resultOf, hh]

end render

/-! ## `hydrate` -/

/-- What HydrateRoot does (sec-hydrateroot), as a parameter: it returns the instance exports, or
    fails with a hydration mismatch (after emitting `hydration_mismatch`,
    hydrate.mismatch.warning), a user exception, or a Svelte runtime error. -/
inductive HRoot (X E : Type) where
  | ok (x : X)
  | mismatch
  | user (e : E)
  | svelte (code : String)

/-- An error thrown by `hydrate` (sec-hydrate): a user exception, a Svelte runtime error
    (including `hydration_failed`). -/
abbrev HErr (E : Type) := Exc E

/-- The outcome of `hydrate` (sec-hydrate): the returned exports with the warnings emitted and,
    when the component was mounted after a failed hydration, the `intro` option of that mount; or
    the exception thrown, with the warnings. -/
inductive HOut (X E : Type) where
  | returned (x : X) (warnings : List String) (remountIntro : Option Bool)
  | threw (e : HErr E) (warnings : List String)

/-- Steps 7-9 of `hydrate` (sec-hydrate): without recovery, `hydration_failed`; with it, the
    target is emptied and the component mounted with the `intro` option of `hydrate`. -/
def recoverWith {X E : Type} (recover : Option Bool) (intro : Bool) (mnt : Bool → Except (Exc E) X)
    (ws : List String) : HOut X E :=
  if recover = some false then .threw (.svelte "hydration_failed") ws
  else match mnt intro with
    | .ok x => .returned x ws (some intro)
    | .error e => .threw e ws

/-- `hydrate(component, options)` (sec-hydrate) with the options `recover` and `intro` as given by
    the caller (`none` when absent), whether the target has a root start marker (step 2), what
    HydrateRoot does (step 4), and what `mount` does with an `intro` option (step 9). Step 1:
    `intro` defaults to false. -/
def hydrateApi {X E : Type} (recover intro : Option Bool) (start : Bool) (root : HRoot X E)
    (mnt : Bool → Except (Exc E) X) : HOut X E :=
  if !start then recoverWith recover (intro.getD false) mnt []
  else match root with
    | .ok x => .returned x [] none
    | .mismatch => recoverWith recover (intro.getD false) mnt ["hydration_mismatch"]
    | .user _ => recoverWith recover (intro.getD false) mnt []
    | .svelte code => .threw (.svelte code) []

section hydrateApi
variable {X E : Type} (recover intro : Option Bool) (mnt : Bool → Except (Exc E) X)

/-- **Svelte runtime errors** (api.hydrate.svelte-error): a Svelte runtime error thrown during
    hydration is thrown by `hydrate`, whatever `recover` is, and the component is not mounted
    again. -/
theorem hydrate_svelte_error (code : String) :
    hydrateApi recover intro true (.svelte code : HRoot X E) mnt = .threw (.svelte code) [] := rfl

/-- **No server output, with recovery** (api.hydrate.no-output): without a root start marker,
    `hydrate` with `recover` not false mounts the component, without a warning. -/
theorem hydrate_no_output (root : HRoot X E) (hr : recover ≠ some false) (x : X)
    (hm : mnt (intro.getD false) = .ok x) :
    hydrateApi recover intro false root mnt = .returned x [] (some (intro.getD false)) := by
  simp [hydrateApi, recoverWith, hr, hm]

/-- **No server output, without recovery** (api.hydrate.no-output-no-recover). -/
theorem hydrate_no_output_no_recover (root : HRoot X E) :
    hydrateApi (some false) intro false root mnt = .threw (.svelte "hydration_failed") [] := by
  simp [hydrateApi, recoverWith]

/-- **A mismatch, with recovery** (api.hydrate.mismatch-recover, hydrate.mismatch.warning): the
    component is mounted again after `hydration_mismatch` is emitted. -/
theorem hydrate_mismatch_recover (hr : recover ≠ some false) (x : X)
    (hm : mnt (intro.getD false) = .ok x) :
    hydrateApi recover intro true (.mismatch : HRoot X E) mnt =
      .returned x ["hydration_mismatch"] (some (intro.getD false)) := by
  simp [hydrateApi, recoverWith, hr, hm]

/-- **A mismatch, without recovery** (api.hydrate.mismatch-no-recover, hydrate.mismatch.warning). -/
theorem hydrate_mismatch_no_recover :
    hydrateApi (some false) intro true (.mismatch : HRoot X E) mnt =
      .threw (.svelte "hydration_failed") ["hydration_mismatch"] := by
  simp [hydrateApi, recoverWith]

/-- **A user exception, with recovery** (api.hydrate.user-exception): the component is mounted
    again; if mounting throws, `hydrate` throws that exception. -/
theorem hydrate_user_exception (e : E) (hr : recover ≠ some false) :
    hydrateApi recover intro true (.user e : HRoot X E) mnt =
      match mnt (intro.getD false) with
      | .ok x => .returned x [] (some (intro.getD false))
      | .error e' => .threw e' [] := by
  simp only [hydrateApi, recoverWith, Bool.not_true, Bool.false_eq_true, ite_false, hr]

/-- **A user exception, without recovery** (api.hydrate.user-exception-no-recover). -/
theorem hydrate_user_exception_no_recover (e : E) :
    hydrateApi (some false) intro true (.user e : HRoot X E) mnt =
      .threw (.svelte "hydration_failed") [] := by
  simp [hydrateApi, recoverWith]

/-- **The intro of the recovery** (api.hydrate.recover-intro): whenever `hydrate` mounts the
    component, it passes the `intro` option of `hydrate`, false by default. -/
theorem hydrate_recover_intro (start : Bool) (root : HRoot X E) (x : X) (ws : List String)
    (i : Bool) (h : hydrateApi recover intro start root mnt = .returned x ws (some i)) :
    i = intro.getD false := by
  have hw : ∀ ws', recoverWith recover (intro.getD false) mnt ws' = .returned x ws (some i) →
      i = intro.getD false := by
    intro ws' h
    unfold recoverWith at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h
  unfold hydrateApi at h
  split at h
  · exact hw _ h
  · split at h
    · cases h
    · exact hw _ h
    · exact hw _ h
    · cases h

/-- **A successful hydration** (api.hydrate.returns): when HydrateRoot succeeds, `hydrate` returns
    its exports, without a warning and without mounting. -/
theorem hydrate_returns (x : X) :
    hydrateApi recover intro true (.ok x : HRoot X E) mnt = .returned x [] none := rfl

end hydrateApi

/-! ## The `hydrate` of the core language is the algorithm -/

/-- HydrateRoot for the core language of SvelteRender (sec-hydrateroot,
    sec-annex-d-ssr-full-api): the steps of `SvelteSSR.hydrate` after the root marker was found,
    as an `HRoot` (a construct outside the model counts as a Svelte runtime error with the code
    `model`, which the specification does not have). -/
def coreRoot {V : Type} (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat) (sc : Scope V)
    (ns : List RNode) (after head : List (DNode (Lis V))) : HRoot (List (Inst V)) V :=
  match mount P S.srv g fuel [] sc ns with
  | .error (.model _) => .svelte "model"
  | .error (.js v) => .user v
  | .ok is =>
    match claimList M is after with
    | .ok (_, .comment c :: _, _) =>
      if c = M.close then
        match claimHeads M (Inst.headsL is) head with
        | .ok _ => .ok is
        | .error _ => .mismatch
      else .mismatch
    | _ => .mismatch

/-- The mount of the recovery for the core language (sec-hydrate step 9): `SvelteRender.mount` in
    the client's context. -/
def coreMount {V : Type} (P : Prog) (S : SCtx V) (g fuel : Nat) (sc : Scope V) (ns : List RNode)
    (_intro : Bool) : Except (Exc V) (List (Inst V)) :=
  match mount P S.toRCtx g fuel [] sc ns with
  | .ok is => .ok is
  | .error (.js v) => .error (.user v)
  | .error (.model _) => .error (.svelte "model")

/-- The outcome of `SvelteSSR.hydrate` as an outcome of the API (sec-annex-d-ssr-full-api). -/
def toApi {V : Type} : Outcome V → Option Bool → HOut (List (Inst V)) V
  | .hydrated is _ _ _, _ => .returned is [] none
  | .recovered is _ _ ws, i => .returned is ws i
  | .failed (.user v) ws, _ => .threw (.user v) ws
  | .failed (.model _) ws, _ => .threw (.svelte "model") ws
  | .failed .hydrationFailed ws, _ => .threw (.svelte "hydration_failed") ws

/-- **The `hydrate` of the core language is the algorithm of sec-hydrate**
    (sec-annex-d-ssr-full-api): for every program, scope, target, head and `intro` option,
    `SvelteSSR.hydrate` with `recover` gives the outcome of `hydrateApi` with the root marker of
    the target, the HydrateRoot of the core language and its mount, where an instance of the core
    language is its own exports. The core language has no transitions, so `SvelteSSR.hydrate` does
    not take `intro`: `toApi` records the `intro` of the recovery as the default of step 1, and
    `hydrate_recover_intro` is what makes it the one of `hydrateApi`. With `hydrate_ssr` and
    `hydrate_ssr_all`, this is the correctness of `hydrate` as an API. -/
theorem hydrate_is_api {V : Type} (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat)
    (sc : Scope V) (ns : List RNode) (target head : List (DNode (Lis V))) (recover : Bool)
    (intro : Option Bool) :
    toApi (hydrate P S M g fuel sc ns target head recover) (some (intro.getD false)) =
      hydrateApi (some recover) intro (findStart M target).isSome
        (match findStart M target with
         | some (_, after) => coreRoot P S M g fuel sc ns after head
         | none => .mismatch)
        (coreMount P S g fuel sc ns) := by
  have hrec : ∀ ws, toApi (recoverOrFail P S g fuel sc ns recover ws) (some (intro.getD false)) =
      recoverWith (some recover) (intro.getD false) (coreMount P S g fuel sc ns) ws := by
    intro ws
    unfold recoverOrFail recoverWith coreMount
    cases recover
    · simp [toApi]
    · simp only [ite_true, Option.some.injEq, Bool.true_eq_false, ite_false]
      cases mount P S.toRCtx g fuel [] sc ns with
      | ok is => rfl
      | error e => cases e <;> rfl
  unfold hydrate
  cases hf : findStart M target with
  | none =>
    simp only [hydrateApi, Option.isSome_none, Bool.not_false, ite_true]
    exact hrec []
  | some ba =>
    obtain ⟨before, after⟩ := ba
    simp only [hydrateApi, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false,
      coreRoot]
    cases hm : mount P S.srv g fuel [] sc ns with
    | error e =>
      cases e with
      | js v => simp only; exact hrec []
      | model m => rfl
    | ok is =>
      simp only
      cases hcl : claimList M is after with
      | error e => simp only; exact hrec _
      | ok r =>
        obtain ⟨kids, rest, log⟩ := r
        cases rest with
        | nil => simp only; exact hrec _
        | cons n rest =>
          cases n with
          | comment c =>
            by_cases hc : c = M.close
            · simp only [hc, ite_true]
              cases hh : claimHeads M (Inst.headsL is) head with
              | ok _ => rfl
              | error _ => simp only; exact hrec _
            · simp only [hc, ite_false]; exact hrec _
          | text _ => simp only; exact hrec _
          | element _ _ _ _ _ => simp only; exact hrec _
          | raw _ => simp only; exact hrec _

/-! ## `mount` and `unmount` -/

/-- A node of a mount target, with the root instance that owns it (`none` for a node that no
    instance created) (sec-annex-d-ssr-full-api). -/
abbrev ONode (N : Type) := Option Nat × N

/-- The state of the document for the imperative API (sec-annex-d-ssr-full-api): the children of
    the target with their owners, and the listeners on the window, the document and `body`
    (svelte-window, svelte-document, svelte-body), with their owners. -/
structure Doc (N L : Type) where
  target : List (ONode N)
  globals : List (Nat × L)

/-- What instantiating a root instance does (sec-instantiatecomponent), as a parameter: it
    creates its nodes and adds its global listeners; or it throws after creating some nodes and
    adding some global listeners. -/
inductive MountRun (N L E : Type) where
  | ok (nodes : List N) (globals : List L)
  | threw (e : E) (nodes : List N) (globals : List L)

/-- The nodes of the root instance `i` inserted before the node at index `anchor` (at the end
    without one), and its global listeners added (sec-component-mount, sec-annex-d-ssr-full-api). -/
def addInst {N L : Type} (d : Doc N L) (i : Nat) (anchor : Option Nat) (nodes : List N)
    (gl : List L) : Doc N L :=
  let k := anchor.getD d.target.length
  { target := d.target.take k ++ nodes.map (fun n => (some i, n)) ++ d.target.drop k,
    globals := d.globals ++ gl.map (fun l => (i, l)) }

/-- `unmount` of the root instance `i` (sec-unmount, api.mount.multiple, api.unmount.hydrated):
    its nodes and its global listeners are removed. -/
def unmountApi {N L : Type} (d : Doc N L) (i : Nat) : Doc N L :=
  { target := d.target.filter (fun n => n.1 != some i), globals := d.globals.filter (fun l => l.1 != i) }

/-- `mount` of the root instance `i` (sec-component-mount, sec-imperative-api-mount): on success,
    the document with its nodes and listeners; when the instantiation throws, the exception and
    the document after the cleanup, which removes the nodes and the global listeners that the
    instance added before the exception (api.mount.throw, api.mount.throw-cleanup). -/
def mountApi {N L E : Type} (d : Doc N L) (i : Nat) (anchor : Option Nat) (run : MountRun N L E) :
    Except (E × Doc N L) (Doc N L) :=
  match run with
  | .ok nodes gl => .ok (addInst d i anchor nodes gl)
  | .threw e nodes gl => .error (e, unmountApi (addInst d i anchor nodes gl) i)

/-- Removing the root instance `i` from a document to which it was added gives back the document,
    when no node and no listener of the document belonged to `i` (sec-annex-d-ssr-full-api). -/
theorem unmount_addInst {N L : Type} (d : Doc N L) (i : Nat) (anchor : Option Nat) (nodes : List N)
    (gl : List L) (hfresh : ∀ n ∈ d.target, n.1 ≠ some i) (hg : ∀ l ∈ d.globals, l.1 ≠ i) :
    unmountApi (addInst d i anchor nodes gl) i = d := by
  have ht : ∀ l : List (ONode N), (∀ n ∈ l, n.1 ≠ some i) → l.filter (fun n => n.1 != some i) = l := by
    intro l hl
    exact List.filter_eq_self.mpr (fun n hn => by simpa using hl n hn)
  have h1 := ht (d.target.take (anchor.getD d.target.length))
    (fun n hn => hfresh n (List.mem_of_mem_take hn))
  have h2 := ht (d.target.drop (anchor.getD d.target.length))
    (fun n hn => hfresh n (List.mem_of_mem_drop hn))
  have h3 : d.globals.filter (fun l => l.1 != i) = d.globals :=
    List.filter_eq_self.mpr (fun l hl => by simpa using hg l hl)
  cases d with
  | mk t gs =>
    simp only [addInst, unmountApi, List.filter_append, h1, h2, h3, Doc.mk.injEq]
    simp only at h1 h2 h3
    refine ⟨?_, ?_⟩
    · have : (nodes.map (fun n => ((some i : Option Nat), n))).filter (fun n => n.1 != some i) = [] := by
        simp
      simp [this]
    · have : (gl.map (fun l => (i, l))).filter (fun l => l.1 != i) = [] := by simp
      simp [this]

/-- **A failing mount** (api.mount.throw, api.mount.throw-cleanup): when the instantiation of a new
    root instance throws after creating nodes and adding global listeners, `mount` throws that
    exception, and the target and the global listeners are those before the call. -/
theorem mount_throw {N L E : Type} (d : Doc N L) (i : Nat) (anchor : Option Nat) (e : E)
    (nodes : List N) (gl : List L) (hfresh : ∀ n ∈ d.target, n.1 ≠ some i)
    (hg : ∀ l ∈ d.globals, l.1 ≠ i) :
    mountApi d i anchor (.threw e nodes gl) = .error (e, d) := by
  simp only [mountApi, unmount_addInst d i anchor nodes gl hfresh hg]

/-- Steps 8 and 9 of `hydrate` on the document (sec-hydrate, sec-annex-d-ssr-full-api): `d` is the
    document after the failed attempt of the root instance `i`; every child of the target is
    removed (step 8), so are the global listeners that the failed attempt added
    (api.hydrate.recover-cleanup), and the component is mounted as `i` (step 9). -/
def recoverDoc {N L E : Type} (d : Doc N L) (i : Nat) (run : MountRun N L E) :
    Except (E × Doc N L) (Doc N L) :=
  mountApi { target := [], globals := d.globals.filter (fun l => l.1 != i) } i none run

/-- **The recovery replaces the target** (api.hydrate.mismatch-recover, api.hydrate.user-exception,
    api.hydrate.no-output): after a recovery, the children of the target are exactly the nodes of
    the mounted instance: the server output and the nodes around it are gone. -/
theorem recover_target {N L E : Type} (d d' : Doc N L) (i : Nat) (nodes : List N) (gl : List L)
    (h : recoverDoc d i (.ok nodes gl : MountRun N L E) = .ok d') :
    d'.target = nodes.map (fun n => (some i, n)) := by
  simp only [recoverDoc, mountApi, Except.ok.injEq] at h
  subst h
  simp [addInst]

/-- **The recovery removes the listeners of the failed attempt** (api.hydrate.recover-cleanup): after
    a recovery, the global listeners of the instance are exactly those that its mount added, so
    each handler runs once per event, and the listeners of other instances stay. -/
theorem recover_cleanup {N L E : Type} (d d' : Doc N L) (i : Nat) (nodes : List N) (gl : List L)
    (h : recoverDoc d i (.ok nodes gl : MountRun N L E) = .ok d') :
    d'.globals.filter (fun l => l.1 = i) = gl.map (fun l => (i, l)) ∧
      d'.globals.filter (fun l => l.1 != i) = d.globals.filter (fun l => l.1 != i) := by
  simp only [recoverDoc, mountApi, Except.ok.injEq] at h
  subst h
  simp only [addInst, List.filter_append, List.filter_filter]
  refine ⟨?_, ?_⟩
  · have e1 : d.globals.filter (fun l => decide (l.1 = i) && l.1 != i) = [] := by
      simp [List.filter_eq_nil_iff]
    have e2 : (gl.map (fun l => (i, l))).filter (fun l => decide (l.1 = i)) = gl.map (fun l => (i, l)) := by
      simp [List.filter_eq_self]
    simp [e1, e2]
  · have e2 : (gl.map (fun l => (i, l))).filter (fun l => l.1 != i) = [] := by simp
    simp [e2]

/-- **Independent root instances** (api.mount.multiple): unmounting the root instance `i` leaves
    the nodes and the global listeners of every other root instance `j` as they were, in order,
    and removes every node and listener of `i`. -/
theorem unmount_independent {N L : Type} (d : Doc N L) (i j : Nat) (hij : j ≠ i) :
    (unmountApi d i).target.filter (fun n => n.1 = some j) = d.target.filter (fun n => n.1 = some j) ∧
      (unmountApi d i).globals.filter (fun l => l.1 = j) = d.globals.filter (fun l => l.1 = j) ∧
      (∀ n ∈ (unmountApi d i).target, n.1 ≠ some i) ∧ (∀ l ∈ (unmountApi d i).globals, l.1 ≠ i) := by
  simp only [unmountApi, List.filter_filter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1
    funext n
    by_cases h : n.1 = some j
    · simp [h, hij]
    · simp [h]
  · congr 1
    funext l
    by_cases h : l.1 = j
    · simp [h, hij]
    · simp [h]
  · intro n hn; simpa using (List.mem_filter.mp hn).2
  · intro l hl; simpa using (List.mem_filter.mp hl).2

/-- **Mount then unmount** (sec-component-mount, sec-unmount, api.mount.multiple): mounting a root
    instance with an identity that no node and listener of the document has, then unmounting it,
    gives back the document. -/
theorem mount_unmount {N L E : Type} (d : Doc N L) (i : Nat) (anchor : Option Nat) (nodes : List N)
    (gl : List L) (hfresh : ∀ n ∈ d.target, n.1 ≠ some i) (hg : ∀ l ∈ d.globals, l.1 ≠ i)
    (d' : Doc N L) (h : mountApi d i anchor (.ok nodes gl : MountRun N L E) = .ok d') :
    unmountApi d' i = d := by
  simp only [mountApi, Except.ok.injEq] at h
  subst h
  exact unmount_addInst d i anchor nodes gl hfresh hg

/-- **Unmounting a hydrated instance** (api.unmount.hydrated, api.hydrate.surrounding): a hydrated
    root instance owns the nodes it adopted; unmounting it removes them and keeps the nodes before
    and after them. -/
theorem unmount_hydrated {N L : Type} (before after : List (ONode N)) (adopted : List N)
    (gs : List (Nat × L)) (i : Nat) (hb : ∀ n ∈ before, n.1 ≠ some i)
    (ha : ∀ n ∈ after, n.1 ≠ some i) :
    (unmountApi { target := before ++ adopted.map (fun n => (some i, n)) ++ after, globals := gs } i).target =
      before ++ after := by
  have hb' : before.filter (fun n => n.1 != some i) = before :=
    List.filter_eq_self.mpr (fun n hn => by simpa using hb n hn)
  have ha' : after.filter (fun n => n.1 != some i) = after :=
    List.filter_eq_self.mpr (fun n hn => by simpa using ha n hn)
  simp [unmountApi, List.filter_append, hb', ha']

end SvelteSSR.Api
