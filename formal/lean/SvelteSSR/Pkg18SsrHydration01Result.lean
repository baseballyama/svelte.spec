/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the requirements on the render result
  (sec-render-result) and on the script of hydratable values under the `csp` option
  (sec-hydratable-csp), for the model of `Pkg18SsrHydration01.lean`.
-/
import SvelteSSR.Pkg18SsrHydration01Proofs

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V K : Type} [DecidableEq K] (H : Host V K)

/-! ## Reading -/

theorem getSync_some {s : Session V} {r : Api.RenderResult} (h : s.obj.sync = some r) :
    getSync H s = (.ok r, s) := by unfold getSync; rw [h]

theorem step_kept (r : Api.RenderResult) (op : Op) (s : Session V) (hs : s.obj.sync = some r) :
    (step H op s).2.obj.sync = some r := by
  have hg : getSync H s = (.ok r, s) := by simp [getSync, hs]
  cases op with
  | read k => simp [step, readProp, hg, hs]
  | await =>
    simp only [step, awaitObj, thenCall]
    split
    · simp [hg, hs]
    · split <;> exact hs

/-- Once a render result keeps a result, every read gives its Strings. -/
theorem steps_kept (r : Api.RenderResult) : ∀ (ops : List Op) (s : Session V), s.obj.sync = some r →
    ∀ k v, (Op.read k, Out.str v) ∈ (steps H ops s).1 → v = .ok (k.get r)
  | [], _, _, _, _, h => by simp [steps] at h
  | op :: ops, s, hs, k, v, h => by
    simp only [steps, List.mem_cons] at h
    rcases h with h | h
    · cases op with
      | await => simp at h
      | read k' =>
        have hg : getSync H s = (.ok r, s) := by simp [getSync, hs]
        simp only [step, readProp, hg, Prod.mk.injEq, Op.read.injEq, Out.str.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    · exact steps_kept r ops _ (step_kept H r op s hs) k v h

/-- **Reading several times** (api.render.result, api.render.html-alias): in any sequence of reads
    and awaits of a render result, all the Strings that reads of `head`, `body` and `html` give are
    those of one result `r` of RenderComponent: every `head` is `r.head`, and every `body` and every
    `html` is `r.body`. This holds although two renders of the component can differ (`runs`). -/
theorem reads_one_result (a : App) (o : Opts V) (w : Nat) (s : Session V) (hs : Reach H a o w s) :
    ∀ ops, (∀ k v, (Op.read k, Out.str (.ok v)) ∉ (steps H ops s).1) ∨
      ∃ w' r, perform H a o w' .sync = .ok r ∧
        ∀ k v, (Op.read k, Out.str (.ok v)) ∈ (steps H ops s).1 → v = k.get r := by
  have hi := hs.inv
  clear hs
  intro ops
  induction ops generalizing s with
  | nil => exact .inl (fun k v h => by simp [steps] at h)
  | cons op ops ih =>
    have hi' := step_inv H op hi
    cases hk : (step H op s).2.obj.sync with
    | some r =>
      obtain ⟨w', hw⟩ := hi'.sync r hk
      refine .inr ⟨w', r, hw, fun k v h => ?_⟩
      simp only [steps, List.mem_cons] at h
      rcases h with h | h
      · cases op with
        | await => simp at h
        | read k' =>
          simp only [step, readProp, Prod.mk.injEq, Op.read.injEq, Out.str.injEq] at h hk
          obtain ⟨rfl, h⟩ := h
          unfold getSync at h hk
          cases hs : s.obj.sync with
          | some r' =>
            simp only [hs] at h hk
            simp only [Option.some.injEq] at hk
            subst hk
            simp only [Except.map, Except.ok.injEq] at h
            exact h
          | none =>
            simp only [hs] at h hk
            cases hp : perform H s.app s.opts s.runs .sync with
            | error e => rw [hp] at hk; cases hk
            | ok r' =>
              rw [hp] at h hk
              simp only [Except.toOption, Option.some.injEq] at hk
              subst hk
              simp only [Except.map, Except.ok.injEq] at h
              exact h
      · have := steps_kept H r ops _ hk k _ h
        simp only [Except.ok.injEq] at this
        exact this
    | none =>
      have hno : ∀ k v, (Op.read k, Out.str (.ok v)) ≠ (op, (step H op s).1) := by
        intro k v h
        cases op with
        | await => simp at h
        | read k' =>
          simp only [step, readProp, Prod.mk.injEq, Op.read.injEq, Out.str.injEq] at h hk
          obtain ⟨rfl, h⟩ := h
          unfold getSync at h hk
          cases hs : s.obj.sync with
          | some r' => simp [hs] at hk
          | none =>
            simp only [hs] at h hk
            cases hp : perform H s.app s.opts s.runs .sync with
            | error e => rw [hp] at h; simp [Except.map] at h
            | ok r' => rw [hp] at hk; simp [Except.toOption] at hk
      rcases ih _ hi' with h | ⟨w', r, h1, h2⟩
      · left
        intro k v hm
        simp only [steps, List.mem_cons] at hm
        rcases hm with hm | hm
        · exact hno k v hm
        · exact h k v hm
      · right
        refine ⟨w', r, h1, fun k v hm => ?_⟩
        simp only [steps, List.mem_cons] at hm
        rcases hm with hm | hm
        · exact absurd hm (hno k v)
        · exact h2 k v hm

/-- **A render result gives Strings and renders once** (api.render.result, sec-render-result): when
    RenderComponent gives a result `r` for a component, its options and the state of its module,
    every read of the new render result, in any sequence of reads, gives a String of `r`, and all
    of them together create one instance of the component. -/
theorem reads_ok (a : App) (o : Opts V) (w : Nat) (r : Api.RenderResult)
    (hr : perform H a o w .sync = .ok r) (s : Session V) (hs : render H a o w = .ok s)
    (ks : List Key) (hne : ks ≠ []) :
    (steps H (ks.map Op.read) s).1 = ks.map (fun k => (Op.read k, Out.str (.ok (k.get r)))) ∧
      (steps H (ks.map Op.read) s).2.runs = w + 1 := by
  obtain ⟨rfl, -⟩ := render_ok H a o w s hs
  have hb : badPrefix H o = false := by
    cases h : badPrefix H o with
    | false => rfl
    | true => rw [perform_eq] at hr; simp [h] at hr
  have kept : ∀ (ks : List Key) (s : Session V), s.obj.sync = some r →
      steps H (ks.map Op.read) s = (ks.map (fun k => (Op.read k, Out.str (.ok (k.get r)))), s) := by
    intro ks
    induction ks with
    | nil => intro s _; rfl
    | cons k ks ih =>
      intro s h
      have hg : getSync H s = (.ok r, s) := by simp [getSync, h]
      simp [steps, step, readProp, hg, ih s h, Except.map]
  cases ks with
  | nil => exact absurd rfl hne
  | cons k ks =>
    have hg : getSync H { app := a, opts := o, runs := w } =
        (.ok r, ⟨a, o, ⟨some r, none⟩, w + 1⟩) := by
      simp [getSync, hr, Except.toOption, nextRuns_eq, hb]
    simp only [List.map_cons, steps, step, readProp, hg, Except.map]
    rw [kept ks _ rfl]
    exact ⟨rfl, rfl⟩

/-! ## The property `html` -/

/-- **`html` is `body`** (api.render.html-alias): in every state of a render result, reading `html`
    gives what reading `body` gives, also when the one is read after the other; and when the
    runtime is not in async mode, the object that awaiting gives has a property `html` equal to
    its `body`. -/
theorem html_alias (a : App) (o : Opts V) (w : Nat) (s : Session V) (hs : Reach H a o w s) :
    (readProp H .html s).1 = (readProp H .body s).1 ∧
    (∀ b, (readProp H .body s).1 = .ok b →
      (readProp H .html (readProp H .body s).2).1 = .ok b ∧
      (readProp H .body (readProp H .html s).2).1 = .ok b) ∧
    (H.asyncMode = false → ∀ x, (awaitObj H s).1 = .ok x → x.html = .ok x.body) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b hb
    simp only [readProp] at hb ⊢
    have hk : ∀ r, (getSync H s).1 = .ok r → (getSync H (getSync H s).2).1 = .ok r := by
      intro r hr
      unfold getSync at hr
      cases h : s.obj.sync with
      | some r' => rw [h] at hr; simp only [Except.ok.injEq] at hr; subst hr; simp [getSync, h]
      | none =>
        rw [h] at hr
        simp only at hr
        have : (getSync H s).2.obj.sync = some r := by simp [getSync, h, hr, Except.toOption]
        rw [getSync_some H this]
    cases hr : (getSync H s).1 with
    | error e => rw [hr] at hb; cases hb
    | ok r =>
      rw [hr] at hb
      rw [hk r hr]
      exact ⟨hb, hb⟩
  · intro hm x hx
    obtain ⟨-, w', hw⟩ := await_inv H hs.inv
    rw [hw, hm] at hx
    simp only [Bool.false_eq_true, ite_false] at hx
    cases hp : perform H a o w' .sync with
    | error e => rw [hp] at hx; cases hx
    | ok r => rw [hp] at hx; cases hx; rfl

/-- **`html_deprecated`** (api.render.html-deprecated): when the runtime is in async mode, reading the
    property `html` of the object that awaiting a render result gives throws `html_deprecated`,
    whatever was read or awaited before. -/
theorem html_deprecated (hm : H.asyncMode = true) (a : App) (o : Opts V) (w : Nat) (s : Session V)
    (hs : Reach H a o w s) (x : AObj V) (hx : (awaitObj H s).1 = .ok x) :
    x.html = .error (.svelte "html_deprecated") := by
  obtain ⟨-, w', hw⟩ := await_inv H hs.inv
  rw [hw, hm] at hx
  simp only [ite_true] at hx
  cases hp : perform H a o w' .async with
  | error e => rw [hp] at hx; cases hx
  | ok r => rw [hp] at hx; cases hx; rfl

/-! ## The method `then` -/

/-- **A render result is a thenable** (api.render.thenable): when RenderComponent gives a result `r`
    in the mode of the await, `then` of a new render result calls its first function, once, with an
    object with the `head` and the `body` of `r`, whose `hashes.script` is the list of `r` in async
    mode and empty otherwise (sec-render-result). When it throws `e`, the second function is called
    with `e`; outside async mode, `then` may throw `e` itself instead. `await` gives that object or
    throws `e` (`awaitObj`); by `await_output` and `await_complete`, `r` is the server output of the
    root. -/
theorem then_settles {α : Type} (f : AObj V → α) (g : Api.Exc V → α) (a : App) (o : Opts V)
    (w : Nat) (s : Session V) (hs : render H a o w = .ok s) :
    (∀ r, perform H a o w (awaitMode H) = .ok r → ∃ x : AObj V, x.head = r.head ∧ x.body = r.body ∧
      x.hashes = (if H.asyncMode = true then r.hashes else []) ∧
      (thenCall H f g s).1 = .ok (f x) ∧ (awaitObj H s).1 = .ok x) ∧
    (∀ e, perform H a o w (awaitMode H) = .error e →
      ((thenCall H f g s).1 = .ok (g e) ∨
        (H.asyncMode = false ∧ H.thenThrows = true ∧ (thenCall H f g s).1 = .error e)) ∧
      (awaitObj H s).1 = .error e) := by
  obtain ⟨rfl, -⟩ := render_ok H a o w s hs
  unfold awaitMode awaitObj thenCall
  cases hm : H.asyncMode with
  | true =>
    simp only [ite_true, Bool.true_eq_false, ite_false]
    exact ⟨fun r hr => ⟨asyncObj r, rfl, rfl, rfl, by rw [hr]; exact ⟨rfl, rfl⟩⟩,
      fun e he => by rw [he]; exact ⟨.inl rfl, rfl⟩⟩
  | false =>
    simp only [ite_true, Bool.false_eq_true, ite_false, getSync]
    refine ⟨fun r hr => ⟨syncObj r, rfl, rfl, rfl, by rw [hr]; exact ⟨rfl, rfl⟩⟩, fun e he => ?_⟩
    rw [he]
    cases H.thenThrows with
    | false => exact ⟨.inl rfl, rfl⟩
    | true => exact ⟨.inr ⟨trivial, rfl, rfl⟩, rfl⟩

/-- `then` and `await` agree in every state (api.render.thenable): `then` calls the first function with
    the object that `await` gives, or, with the exception that `await` throws, calls the second or
    throws. -/
theorem then_await {α : Type} (f : AObj V → α) (g : Api.Exc V → α) (s : Session V) :
    (thenCall H f g s).2 = (awaitObj H s).2 ∧
    (∀ x, (awaitObj H s).1 = .ok x → (thenCall H f g s).1 = .ok (f x)) ∧
    ∀ e, (awaitObj H s).1 = .error e →
      (thenCall H f g s).1 = .ok (g e) ∨ (H.asyncMode = false ∧ (thenCall H f g s).1 = .error e) := by
  unfold awaitObj thenCall
  cases H.asyncMode with
  | false =>
    simp only [ite_true]
    refine ⟨trivial, ?_, ?_⟩
    · cases (getSync H s).1 with
      | ok r => intro x hx; cases hx; rfl
      | error e => cases H.thenThrows <;> · intro x hx; cases hx
    · cases (getSync H s).1 with
      | ok r => intro e hx; cases hx
      | error e =>
        cases H.thenThrows with
        | true => intro e' hx; cases hx; exact .inr ⟨trivial, rfl⟩
        | false => intro e' hx; cases hx; exact .inl rfl
  | true =>
    simp only [Bool.true_eq_false, ite_false]
    cases s.obj.promise with
    | some y =>
      cases y with
      | ok x => exact ⟨rfl, fun x h => (by cases h; rfl), fun e h => (by cases h)⟩
      | error e => exact ⟨rfl, fun x h => (by cases h), fun e h => (by cases h; exact .inl rfl)⟩
    | none =>
      cases hp : perform H s.app s.opts s.runs .async with
      | ok r => exact ⟨rfl, fun x h => (by cases h; rfl), fun e h => (by cases h)⟩
      | error e => exact ⟨rfl, fun x h => (by cases h), fun e h => (by cases h; exact .inl rfl)⟩

/-! ## Awaiting a component without asynchronous work -/

/-- Whether a synchronous render of the root starts asynchronous work (sec-rendercomponent step 6,
    sec-async-script-steps): it leaves the script at an `await` expression, reaches one in the
    template, or one is in the fallback of a prop. -/
def StartsAsync (a : App) (ps : List (String × V)) (w : Nat) : Prop :=
  Suspends H a ps w ∨ runApp H a ps w .sync = .error (.model "await_invalid") ∨
    a.asyncFallback H = true

/-- A component without an `await` expression in its script does not leave it. -/
theorem not_suspends (a : App) (ps : List (String × V)) (w : Nat)
    (h : ∀ n e, Stm.const n e ∈ a.script → H.A.isAsync e = false) : ¬Suspends H a ps w := by
  rintro ⟨sc, sc', t, bl, -, h2, h3⟩
  have key : ∀ (ss : List Stm) (sc : Scope V) (t t' : Hydratable.Table V K) sc' bl,
      (∀ n e, Stm.const n e ∈ ss → H.A.isAsync e = false) →
      runScript H .sync ss sc t = .ok (sc', t', bl) → bl = [] := by
    intro ss
    induction ss with
    | nil => intro sc t t' sc' bl _ h; cases h; rfl
    | cons st ss ih =>
      intro sc t t' sc' bl hs h
      have hs' := fun n e hm => hs n e (List.mem_cons_of_mem _ hm)
      cases st with
      | const n e =>
        simp only [runScript, hs n e List.mem_cons_self, Bool.false_eq_true, and_false, ite_false] at h
        cases he : (H.ctx .sync).eval sc e with
        | error _ => rw [he] at h; cases h
        | ok v => rw [he] at h; exact ih _ _ _ _ _ hs' h
      | hydratable n k e =>
        simp only [runScript, Hydratable.hydratableSrv] at h
        split at h <;> cases h
  exact h3 (key _ _ _ _ _ _ h h2)

/-- RenderComponent in both modes (api.render.sync-mode-await): for a component that does not leave its
    script at an `await` expression, when the synchronous render gives a result, or throws an
    exception of user code, the asynchronous one gives the same. -/
theorem perform_sync_async (a : App) (o : Opts V) (w : Nat) (hns : ¬Suspends H a o.propsOf w) :
    (∀ r, perform H a o w .sync = .ok r → perform H a o w .async = .ok r) ∧
    (∀ e, perform H a o w .sync = .error (.user e) → perform H a o w .async = .error (.user e)) := by
  rw [perform_eq, perform_eq]
  cases hb : badPrefix H o with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rcases runApp_ext H a o.propsOf w hns with h | ⟨m, h⟩
    · rw [h]
      cases hr : runApp H a o.propsOf w .async with
      | error e => cases e <;> simp
      | ok x =>
        obtain ⟨b, hd, t⟩ := x
        have ht : t = [] := by
          rw [hr] at h
          unfold runApp at h
          split at h
          · cases h
          cases h1 : rootScope H (H.ctx .sync) a o.propsOf w with
          | error e => rw [h1] at h; cases h
          | ok sc =>
            rw [h1] at h
            cases h2 : runScript H .sync a.script sc [] with
            | error e => simp only [bind, Except.bind, h2] at h; cases h
            | ok r =>
              obtain ⟨sc', t', bl⟩ := r
              cases h3 : ssrTree (L := Unit) a.prog (H.body .sync bl) H.M H.fuel sc' a.body with
              | error e => simp only [bind, Except.bind, h2, h3] at h; cases h
              | ok r =>
                simp only [bind, Except.bind, h2, h3] at h
                cases h
                exact (runScript_sync H _ _ _ _ _ _ h2).1
        subst ht
        have hs : (o.hydr H).serialize [] = .ok none := rfl
        simp [hs]
    · rw [h]; simp

/-- **Awaiting and reading give the same** (api.render.sync-mode-await): for every component, props,
    options and state of its module for which a render starts no asynchronous work (`StartsAsync`),
    when reading `head` and `body` of a render result gives Strings, awaiting a render result of the
    same call gives an object with the same `head` and `body`, in async mode and otherwise; when
    reading throws an exception of user code, awaiting is rejected with it. -/
theorem sync_mode_await (a : App) (o : Opts V) (w : Nat) (s : Session V)
    (hs : render H a o w = .ok s) (hns : ¬StartsAsync H a o.propsOf w) :
    (∀ h b, (readProp H .head s).1 = .ok h → (readProp H .body s).1 = .ok b →
      ∃ x, (awaitObj H s).1 = .ok x ∧ x.head = h ∧ x.body = b) ∧
    (∀ e, (readProp H .body s).1 = .error (.user e) → (awaitObj H s).1 = .error (.user e)) := by
  have hr : ∀ k, (readProp H k s).1 = (perform H a o w .sync).map k.get := by
    obtain ⟨rfl, -⟩ := render_ok H a o w s hs
    intro k; simp [readProp, getSync]
  obtain ⟨t1, t2⟩ := then_settles H (α := Unit) (fun _ => ()) (fun _ => ()) a o w s hs
  obtain ⟨p1, p2⟩ := perform_sync_async H a o w (fun h => hns (.inl h))
  have hmode : ∀ x, perform H a o w .sync = x → perform H a o w .async = x →
      perform H a o w (awaitMode H) = x := by
    intro x h1 h2; unfold awaitMode; split
    · exact h2
    · exact h1
  constructor
  · intro h b h1 h2
    rw [hr] at h1 h2
    cases hp : perform H a o w .sync with
    | error e => rw [hp] at h1; cases h1
    | ok r =>
      rw [hp] at h1 h2
      cases h1; cases h2
      obtain ⟨x, x1, x2, -, -, x3⟩ := t1 r (hmode _ hp (p1 r hp))
      exact ⟨x, x3, x1, x2⟩
  · intro e h1
    rw [hr] at h1
    cases hp : perform H a o w .sync with
    | ok r => rw [hp] at h1; cases h1
    | error e' =>
      rw [hp] at h1
      cases h1
      exact (t2 _ (hmode _ hp (p2 e hp))).2

/-- **On one render result** (api.render.sync-mode-await): when the output does not depend on how many
    instances were created before, awaiting a render result gives the `head` and `body` that
    reading it gives, whatever was read or awaited before. (When it does, a render result that
    is both read and awaited can render twice, which is implementation-defined, sec-render-result.) -/
theorem sync_mode_await_any (a : App) (o : Opts V)
    (hw : ∀ w w', perform H a o w .sync = perform H a o w' .sync) (hns : ∀ w, ¬StartsAsync H a o.propsOf w) (w : Nat) (s : Session V)
    (hs : Reach H a o w s) (h b : String) (h1 : (readProp H .head s).1 = .ok h)
    (h2 : (readProp H .body s).1 = .ok b) :
    ∃ x, (awaitObj H s).1 = .ok x ∧ x.head = h ∧ x.body = b := by
  obtain ⟨-, w1, e1⟩ := getSync_inv H hs.inv
  obtain ⟨-, w2, e2⟩ := await_inv H hs.inv
  simp only [readProp, e1] at h1 h2
  cases hp : perform H a o w1 .sync with
  | error e => rw [hp] at h1; cases h1
  | ok r =>
    rw [hp] at h1 h2
    cases h1; cases h2
    have hp2 : perform H a o w2 .sync = .ok r := by rw [hw w2 w1, hp]
    rw [e2, (perform_sync_async H a o w2 (fun h => hns w2 (.inl h))).1 r hp2, hp2]
    cases H.asyncMode
    · exact ⟨syncObj r, rfl, rfl, rfl⟩
    · exact ⟨asyncObj r, rfl, rfl, rfl⟩

theorem runScript_mode (ha : H.ctx .sync = H.ctx .async) (hna : ∀ e, H.A.isAsync e = false) : ∀ (ss : List Stm) (sc : Scope V)
    (t : Hydratable.Table V K), (¬∃ n k e, Stm.hydratable n k e ∈ ss) →
    runScript H .sync ss sc t = runScript H .async ss sc t
  | [], _, _, _ => rfl
  | .const n e :: ss, sc, t, h => by
    simp only [runScript, ha, hna, Bool.false_eq_true, and_false, ite_false]
    congr 1
    funext v
    exact runScript_mode ha hna ss _ t (fun ⟨n, k, e, hm⟩ => h ⟨n, k, e, List.mem_cons_of_mem _ hm⟩)
  | .hydratable n k e :: ss, _, _, h => absurd ⟨n, k, e, List.mem_cons_self⟩ h

/-- **Without asynchronous expressions, the two modes agree on every outcome**
    (api.render.sync-mode-await): when no expression is an `await` expression and the script does not
    call `hydratable`, a render result that is awaited fulfills with the `head` and `body` of a
    synchronous read, or is rejected with the exception that the read throws, whatever it is. -/
theorem sync_mode_await_no_async (ha : ∀ e, H.A.isAsync e = false) (a : App)
    (hc : ¬CallsHydratable a) (o : Opts V) (w : Nat) (s : Session V) (hs : render H a o w = .ok s) :
    (awaitObj H s).1.map (fun x => (x.head, x.body)) =
      match (readProp H .head s).1, (readProp H .body s).1 with
      | .ok h, .ok b => .ok (h, b)
      | .error e, _ => .error e
      | _, .error e => .error e := by
  have hctx : H.ctx .sync = H.ctx .async := by
    simp only [Host.ctx, probe, SvelteSSR.SCtx.awaited, ha, Bool.false_eq_true, ite_false]
  have hrun : runApp H a o.propsOf w .sync = runApp H a o.propsOf w .async := by
    have hfb : a.asyncFallback H = false := by
      simp only [App.asyncFallback, List.any_eq_false]
      intro d _; cases d.dflt <;> simp [ha]
    simp only [runApp, hfb, Bool.false_eq_true, and_false, ite_false, hctx]
    congr 1
    funext sc
    rw [runScript_mode H hctx ha a.script sc [] hc]
    congr 1
    funext r
    obtain ⟨sc', t, bl⟩ := r
    simp only [Host.body, hctx]
  have hp : perform H a o w .async = perform H a o w .sync := by
    cases h : perform H a o w .sync with
    | ok r => exact (perform_sync_async H a o w (not_suspends H a _ w (fun _ e _ => ha e))).1 r h
    | error e =>
      rw [perform_eq] at h ⊢
      split at h
      · rename_i hb; simp only [hb, ite_true]; exact h
      · rename_i hb
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [← hrun]
        cases hr : runApp H a o.propsOf w .sync with
        | error x => rw [hr] at h; cases x <;> exact h
        | ok x => rw [hr] at h; cases h
  obtain ⟨rfl, -⟩ := render_ok H a o w s hs
  have hr : ∀ k, (readProp H k { app := a, opts := o, runs := w }).1 =
      (perform H a o w .sync).map k.get := by
    intro k; simp [readProp, getSync]
  obtain ⟨t1, t2⟩ := then_settles H (α := Unit) (fun _ => ()) (fun _ => ()) a o w _ hs
  have hmode : perform H a o w (awaitMode H) = perform H a o w .sync := by
    unfold awaitMode; split
    · exact hp
    · rfl
  rw [hr, hr]
  cases h : perform H a o w .sync with
  | ok r =>
    obtain ⟨x, x1, x2, -, -, x3⟩ := t1 r (hmode.trans h)
    rw [x3]; simp [Except.map, x1, x2, Key.get]
  | error e =>
    rw [(t2 e (hmode.trans h)).2]; rfl

/-! ## The script of hydratable values and the `csp` option -/

/-- The `script` element of SerializeHydratables with these attributes and this text. -/
def script (attrs : List (Str × Str)) (text : Str) : DNode Unit :=
  .element .html "script".toList attrs [] [.text text]

theorem scriptElem_wf (Z : Hydratable.Ser V K) (hZ : Z.Lawful) (nonce : Str) (hash : Bool)
    (t : Hydratable.Table V K) (hn : ∀ c ∈ nonce, c ≠ '\x00') :
    wfNode .html (Hydratable.scriptElem (L := Unit) Z nonce hash t) = true := by
  have henc := hZ.enc_ok (t.map (fun e => (e.1, e.2.ser)))
  have hesc : ∀ c ∈ Hydratable.escLt (Z.enc (t.map (fun e => (e.1, e.2.ser)))),
      c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
    intro c hc
    refine ⟨fun e => Hydratable.escLt_no_lt _ (e ▸ hc), ?_⟩
    rcases Hydratable.escLt_mem _ c hc with h | h
    · exact henc c h
    · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hraw : rawOK (Hydratable.escLt (Z.enc (t.map (fun e => (e.1, e.2.ser))))) = true := by
    have hne : Hydratable.escLt (Z.enc (t.map (fun e => (e.1, e.2.ser)))) ≠ [] := by
      have := hZ.enc_ne (t.map (fun e => (e.1, e.2.ser)))
      revert this
      cases Z.enc (t.map (fun e => (e.1, e.2.ser))) with
      | nil => simp
      | cons c cs => intro _; by_cases h : c = '<' <;> simp [Hydratable.escLt, h]
    unfold rawOK
    rw [Bool.and_eq_true]
    constructor
    · simpa [List.isEmpty_iff] using hne
    · rw [List.all_eq_true]
      intro c hc
      have := hesc c hc
      simp [rawCharOK, this.1, this.2.1, this.2.2]
  have hnn : noNul nonce = true := by
    simp only [noNul]
    cases hc : nonce.contains '\x00'
    · rfl
    · have : '\x00' ∈ nonce := by simpa using hc
      exact absurd rfl (hn _ this)
  have hel : elemOK Ctx.html .html ['s', 'c', 'r', 'i', 'p', 't'] = true := by decide
  have hv : voidIn .html ['s', 'c', 'r', 'i', 'p', 't'] = false := by decide
  have hr : rawIn .html ['s', 'c', 'r', 'i', 'p', 't'] = true := by decide
  have ha : attrNameOK ['n', 'o', 'n', 'c', 'e'] = true := by decide
  simp only [Hydratable.scriptElem]
  split
  · simp [wfNode, hel, hv, hr, rawKids, Hydratable.scriptText, hraw, attrsOKIn, attrsOK, ha, hnn, nsAttrOK]
  · simp [wfNode, hel, hv, hr, rawKids, Hydratable.scriptText, hraw, attrsOKIn, attrsOK]

/-- The script of an awaited render (sec-serializehydratables, sec-hydratable-csp): when the component
    calls `hydratable`, the first node of the parsed `head` is the `script` element, whatever
    follows it; its attributes are given by the nonce and the hash of the options, and
    `hashes.script` by the hash. -/
theorem await_script (hZ : H.Z.Lawful) (a : App) (hn : (a.props.map (·.name)).Nodup)
    (hc : CallsHydratable a) (o : Opts V) (hnul : ∀ c ∈ o.nonce H.S, c ≠ '\x00') (w : Nat)
    (s : Session V) (hs : Reach H a o w s) (x : AObj V) (hx : (awaitObj H s).1 = .ok x) :
    ∃ text more, (parseHtml x.head.toList : List (DNode Unit)) =
        script (if o.nonce H.S ≠ [] ∧ o.hash H.S = false then [("nonce".toList, o.nonce H.S)] else [])
          text :: more ∧
      x.hashes = if o.hash H.S = true then [cspHash H.digest (String.ofList text)] else [] := by
  obtain ⟨b, hd, t, ho, -, h1, h2⟩ := await_output H a hn o w s hs x hx
  have ht : t ≠ [] := (ho.table H).mpr hc
  have he : serList [Hydratable.scriptElem (L := Unit) H.Z (o.nonce H.S) (o.hash H.S) t] =
      serNode (Hydratable.scriptElem (L := Unit) H.Z (o.nonce H.S) (o.hash H.S) t) := by
    simp [serList]
  obtain ⟨more, hm⟩ := parse_first
    (Hydratable.scriptElem (L := Unit) H.Z (o.nonce H.S) (o.hash H.S) t)
    (scriptElem_wf H.Z hZ _ _ t hnul) rfl (serList hd)
  refine ⟨Hydratable.scriptText H.Z t, more, ?_, ?_⟩
  · rw [h1]
    simp only [scriptHtml, ht, ite_false, he, String.toList_append, String.toList_ofList]
    exact hm
  · rw [h2]
    unfold scriptHashes
    cases o.hash H.S <;> simp [ht]

theorem Reach.valid {a : App} {o : Opts V} {w : Nat} {s : Session V} (h : Reach H a o w s) :
    ¬(o.hash H.S = true ∧ o.nonceB H.S = true) := by
  obtain ⟨s0, ops, h0, -⟩ := h
  exact (render_ok H a o w s0 h0).2

theorem nonce_nil (o : Opts V) (h : o.nonceB H.S = false) : o.nonce H.S = [] := by
  unfold Opts.nonceB toBool at h
  unfold Opts.nonce
  cases hv : o.csp.bind (·.nonce) with
  | none => rfl
  | some v => simp only [hv] at h; simp [h]

/-- **A nonce** (api.hydratable.csp.nonce): when the `nonce` of the `csp` option is a String `n` that
    is not empty, and the component calls `hydratable`, the first node of the parsed `head` of
    every awaited render is the `script` element, whose only attribute is `nonce` with the value
    `n`, and `hashes.script` is empty. `n` has no U+0000, which no HTML can give back. -/
theorem csp_nonce (hL : StrLaws H.S) (hZ : H.Z.Lawful) (a : App) (hn : (a.props.map (·.name)).Nodup)
    (hc : CallsHydratable a) (o : Opts V) (c : Csp V) (v : V) (n : String) (ho : o.csp = some c)
    (hv : c.nonce = some v) (hs : H.S.string? v = some n) (hne : n ≠ "")
    (hnul : ∀ c ∈ n.toList, c ≠ '\x00') (w : Nat) (s : Session V) (hr : Reach H a o w s)
    (x : AObj V) (hx : (awaitObj H s).1 = .ok x) :
    ∃ text more, (parseHtml x.head.toList : List (DNode Unit)) =
      script [("nonce".toList, n.toList)] text :: more ∧ x.hashes = [] := by
  have ht : H.S.truthy v = true := by rw [hL.truthy_string v n hs]; simpa using hne
  have h1 : o.nonce H.S = n.toList := by
    simp [Opts.nonce, ho, hv, ht, hL.text_string v n hs]
  have h2 : o.nonceB H.S = true := by simp [Opts.nonceB, ho, hv, toBool, ht]
  have h3 : o.hash H.S = false := by
    cases h : o.hash H.S with
    | false => rfl
    | true => exact absurd ⟨h, h2⟩ (hr.valid H)
  have h4 : n.toList ≠ [] := by
    intro h; apply hne; apply String.toList_injective; simpa using h
  obtain ⟨text, more, e1, e2⟩ := await_script H hZ a hn hc o (by rw [h1]; exact hnul) w s hr x hx
  refine ⟨text, more, ?_, ?_⟩
  · rw [e1, h1, h3]; simp [h4]
  · rw [e2, h3]; simp

/-- **An empty nonce** (api.hydratable.csp.nonce-empty): when the `nonce` of the `csp` option is the
    empty String, the call of `render` returns whatever `hash` is, a program cannot tell its
    result apart from that of a call without the `nonce`, and the `script` element of an awaited
    render has no attribute. -/
theorem csp_nonce_empty (hL : StrLaws H.S) (hZ : H.Z.Lawful) (a : App)
    (hn : (a.props.map (·.name)).Nodup) (o : Opts V) (c : Csp V) (v : V) (ho : o.csp = some c)
    (hv : c.nonce = some v) (hs : H.S.string? v = some "") (w : Nat) :
    (∃ s, render H a o w = .ok s) ∧
    Indistinguishable H a o { o with csp := some { c with nonce := none } } w ∧
    ∀ s, Reach H a o w s → CallsHydratable a → ∀ x, (awaitObj H s).1 = .ok x →
      ∃ text more, (parseHtml x.head.toList : List (DNode Unit)) = script [] text :: more := by
  have ht : H.S.truthy v = false := by rw [hL.truthy_string v "" hs]; rfl
  have h2 : o.nonceB H.S = false := by simp [Opts.nonceB, ho, hv, toBool, ht]
  have h1 := nonce_nil H o h2
  have hal : Alike H o { o with csp := some { c with nonce := none } } :=
    ⟨rfl, rfl, by simp [Opts.hash, ho], by rw [h1]; rfl⟩
  refine ⟨⟨_, by unfold render; simp [h2]; rfl⟩, hal.render H ?_ a w, ?_⟩
  · exact ⟨fun h => absurd h.2 (by rw [h2]; simp), fun h => absurd h.2 (by simp [Opts.nonceB, toBool])⟩
  · intro s hr hc x hx
    obtain ⟨text, more, e1, -⟩ := await_script H hZ a hn hc o (by rw [h1]; simp) w s hr x hx
    exact ⟨text, more, by rw [e1, h1]; simp⟩

/-- **A hash** (api.hydratable.csp.hash): when the `csp` option has a truthy `hash` and the component
    calls `hydratable`, the first node of the parsed `head` of every awaited render is the
    `script` element, without a `nonce` or any other attribute, and `hashes.script` is the list of
    the String `sha256-` followed by the base64 encoding (`base64`, RFC 4648) of the digest
    (`H.digest`, SHA-256) of the UTF-8 encoding of the text of that element. -/
theorem csp_hash (hZ : H.Z.Lawful) (a : App) (hn : (a.props.map (·.name)).Nodup)
    (hc : CallsHydratable a) (o : Opts V) (c : Csp V) (v : V) (ho : o.csp = some c)
    (hv : c.hash = some v) (hh : H.S.truthy v = true) (w : Nat) (s : Session V)
    (hr : Reach H a o w s) (x : AObj V) (hx : (awaitObj H s).1 = .ok x) :
    ∃ text more, (parseHtml x.head.toList : List (DNode Unit)) = script [] text :: more ∧
      x.hashes = ["sha256-" ++ base64 (H.digest (String.ofList text).toUTF8.toList)] := by
  have h1 : o.hash H.S = true := by simp [Opts.hash, ho, hv, toBool, hh]
  have h2 : o.nonceB H.S = false := by
    cases h : o.nonceB H.S with
    | false => rfl
    | true => exact absurd ⟨h1, h⟩ (hr.valid H)
  have h3 := nonce_nil H o h2
  obtain ⟨text, more, e1, e2⟩ := await_script H hZ a hn hc o (by rw [h3]; simp) w s hr x hx
  refine ⟨text, more, ?_, ?_⟩
  · rw [e1, h3]; simp
  · rw [e2, h1]; rfl

/-- **No `csp` option** (api.hydratable.csp.none): the `hashes.script` of every awaited render is empty,
    and the `script` element, which is the first node of the parsed `head` when the component
    calls `hydratable`, has no attribute. -/
theorem csp_none (hZ : H.Z.Lawful) (a : App) (hn : (a.props.map (·.name)).Nodup) (o : Opts V)
    (ho : o.csp = none) (w : Nat) (s : Session V) (hr : Reach H a o w s) (x : AObj V)
    (hx : (awaitObj H s).1 = .ok x) :
    x.hashes = [] ∧ (CallsHydratable a → ∃ text more,
      (parseHtml x.head.toList : List (DNode Unit)) = script [] text :: more) := by
  have h1 : o.hash H.S = false := by simp [Opts.hash, ho, toBool]
  have h3 : o.nonce H.S = [] := by simp [Opts.nonce, ho]
  constructor
  · obtain ⟨b, hd, t, -, -, -, h2⟩ := await_output H a hn o w s hr x hx
    rw [h2]; simp [scriptHashes, h1]
  · intro hc
    obtain ⟨text, more, e1, -⟩ := await_script H hZ a hn hc o (by rw [h3]; simp) w s hr x hx
    exact ⟨text, more, by rw [e1, h3]; simp⟩

end SvelteSSR.Pkg18SsrHydration01
