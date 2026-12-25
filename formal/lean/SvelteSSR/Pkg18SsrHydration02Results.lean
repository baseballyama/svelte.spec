/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the theorems about RenderComponent
  (sec-rendercomponent) and the render result (sec-render-result): exceptions (api.render.throw),
  `onDestroy` callbacks (ssr.render.ondestroy-*), and the `context` option (api.render.context,
  api.render.context-copy).
-/
import SvelteSSR.Pkg18SsrHydration02Rerender

namespace SvelteSSR.Pkg18SsrHydration02

open SvelteRender.Comp (CMap cget cset ckeys applySets applySets_append)

set_option linter.unusedSimpArgs false

/-- A property of every template and component holds of the content of a render. -/
theorem content_run {P : TProp} (h : TClosed P) (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    P [] (St.init o w) (content C o c w).2.trace (errOf (content C o c w).1) (content C o c w).2 := by
  obtain ⟨Δ, h1, h2⟩ := closed_rComp h.closed C c [] none false o.props [] (St.init o w)
  have h1 : _ = Δ := h1
  unfold content
  split <;> rename_i he <;> rw [he] at h1 h2 <;> simp only at h1 ⊢ <;> rw [h1] <;> exact h2

theorem completion_snd (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    (completion C o c w).2 = (content C o c w).2 := by
  unfold completion; split <;> simp_all

/-! ## Exceptions -/

/-- An exception is in flight at the end of some events exactly when one was thrown, and after it
    none was handled by a boundary and no other one was thrown. -/
theorem flight_iff (v : Val) (Δ : List Ev) : flight none Δ = some v ↔
    ∃ pre post, Δ = pre ++ .raise v :: post ∧ .caught ∉ post ∧ ∀ u, .raise u ∉ post := by
  refine snoc_induction (P := fun Δ => flight none Δ = some v ↔
    ∃ pre post, Δ = pre ++ .raise v :: post ∧ .caught ∉ post ∧ ∀ u, .raise u ∉ post) ?_ ?_ Δ
  · simp [flight]
  · intro l e ih
    rw [flight_append]
    have other : (∀ u, e ≠ .raise u) → e ≠ .caught → ((flight none l = some v) ↔
        ∃ pre post, l ++ [e] = pre ++ .raise v :: post ∧ .caught ∉ post ∧ ∀ u, .raise u ∉ post) := by
      intro h1 h2
      rw [ih]
      constructor
      · rintro ⟨pre, post, rfl, h3, h4⟩
        refine ⟨pre, post ++ [e], by simp, ?_, fun u => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h3, fun h => h2 h.symm⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h4 u, fun h => h1 u h.symm⟩
      · rintro ⟨pre, post, h, h3, h4⟩
        rcases List.append_eq_append_iff.mp h with ⟨x, e1, e2⟩ | ⟨x, e1, e2⟩
        · cases x with
          | nil => simp only [List.nil_append, List.cons.injEq] at e2; exact absurd e2.1 (h1 v)
          | cons y x => simp at e2
        · cases x with
          | nil => simp only [List.nil_append, List.cons.injEq] at e2; exact absurd e2.1.symm (h1 v)
          | cons y x =>
            simp only [List.cons_append, List.cons.injEq] at e2
            obtain ⟨rfl, e2⟩ := e2
            refine ⟨pre, x, e1, fun h => h3 ?_, fun u h => h4 u ?_⟩ <;> rw [e2] <;>
              exact List.mem_append_left _ h
    cases e
    case raise u =>
      simp only [flight, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨l, [], rfl, by simp, by simp⟩
      · rintro ⟨pre, post, h, h3, h4⟩
        rcases List.append_eq_append_iff.mp h with ⟨x, e1, e2⟩ | ⟨x, e1, e2⟩
        · cases x with
          | nil => simp only [List.nil_append, List.cons.injEq, Ev.raise.injEq] at e2; exact e2.1
          | cons y x => simp at e2
        · cases x with
          | nil => simp only [List.nil_append, List.cons.injEq, Ev.raise.injEq] at e2; exact e2.1.symm
          | cons y x =>
            simp only [List.cons_append, List.cons.injEq] at e2
            exact absurd (e2.2 ▸ List.mem_append_right _ (List.mem_cons_self ..)) (h4 u)
    case caught =>
      simp only [flight, reduceCtorEq, false_iff]
      rintro ⟨pre, post, h, h3, h4⟩
      rcases List.append_eq_append_iff.mp h with ⟨x, e1, e2⟩ | ⟨x, e1, e2⟩
      · cases x with
        | nil => simp at e2
        | cons y x => simp at e2
      · cases x with
        | nil => simp at e2
        | cons y x =>
          simp only [List.cons_append, List.cons.injEq] at e2
          exact h3 (e2.2 ▸ List.mem_append_right _ (List.mem_cons_self ..))
    all_goals exact other (by simp) (by simp)

/-- An exception `v` that no error boundary handles: it is thrown during the rendering of the content,
    and afterwards no boundary handles an exception and nothing else is thrown (an exception that a
    `transformError` function or a `failed` snippet throws takes the place of the one before). -/
def Unhandled (v : Val) (tr : List Ev) : Prop :=
  ∃ pre post, tr = pre ++ .raise v :: post ∧ .caught ∉ post ∧ ∀ u, .raise u ∉ post

/-- The rendering of the content throws `v` exactly when `v` is an exception that no error boundary
    handles (api.render.throw), unless the bound on the renderings of a template is reached. -/
theorem content_throws (C : Cfg) (o : Opts) (c : Comp) (w : World) (v : Val)
    (hf : (content C o c w).1 ≠ .error .fuel) :
    (content C o c w).1 = .error (.user v) ↔ Unhandled v (content C o c w).2.trace := by
  have h := content_run throw_closed C o c w
  rw [Unhandled, ← flight_iff]
  rcases hc : (content C o c w).1 with (u | _) | out
  · rw [hc] at h
    have h : flight none _ = some u := h
    rw [h]; simp
  · exact absurd hc hf
  · rw [hc] at h
    have h : flight none _ = none := h
    rw [h]; simp

theorem render_content_throws {C : Cfg} {o : Opts} {c : Comp} {w : World} {e : Err}
    (h : (content C o c w).1 = .error e) : (render C o c w).1 = .error e := by
  unfold render completion
  rcases hc : content C o c w with ⟨r, s⟩
  rw [hc] at h
  simp only at h
  subst h
  rfl

/-- **An unhandled exception reaches the caller** (api.render.throw). When the rendering throws `v` and no
    error boundary handles it, reading `head`, `body` or `html` throws `v`, whatever the callbacks do. -/
theorem read_throws (C : Cfg) (o : Opts) (c : Comp) (w : World) (k : Key) (v : Val)
    (hf : (content { C with mode := .sync } o c w).1 ≠ .error .fuel)
    (h : Unhandled v (content { C with mode := .sync } o c w).2.trace) :
    (readKey C o c w k).1 = .error (Err.user v).exc := by
  have := render_content_throws ((content_throws _ o c w v hf).mpr h)
  unfold readKey
  split <;> rename_i he <;> rw [he] at this <;> simp_all

/-- The mode in which awaiting a render result performs RenderComponent (sec-render-result). -/
abbrev Cfg.awaited (C : Cfg) : Cfg := { C with mode := if C.asyncMode then .async else .sync }

/-- **An unhandled exception rejects the promise** (api.render.throw) that awaits the render result. -/
theorem await_rejects (C : Cfg) (o : Opts) (c : Comp) (w : World) (v : Val)
    (hf : (content C.awaited o c w).1 ≠ .error .fuel)
    (h : Unhandled v (content C.awaited o c w).2.trace) :
    (awaitResult C o c w).1 = .rejected (Err.user v).exc := by
  have := render_content_throws ((content_throws _ o c w v hf).mpr h)
  unfold awaitResult
  split <;> rename_i he <;> rw [he] at this <;> simp_all

/-- Conversely, when no exception is unhandled, the rendering produces its content: a handled exception
    does not reach the caller (api.render.throw). -/
theorem content_ok (C : Cfg) (o : Opts) (c : Comp) (w : World)
    (hf : (content C o c w).1 ≠ .error .fuel) (h : ∀ v, ¬Unhandled v (content C o c w).2.trace) :
    ∃ out, (content C o c w).1 = .ok out := by
  rcases hc : (content C o c w).1 with (u | _) | out
  · exact absurd ((content_throws C o c w u hf).mp hc) (h u)
  · exact absurd hc hf
  · exact ⟨out, rfl⟩

/-! ## Callbacks -/

/-- The calls of callbacks among some events: the number of the callback, and whether the signal of the
    render is aborted. -/
def calls (Δ : List Ev) : List (Nat × Bool) := Δ.filterMap fun | .call i b => some (i, b) | _ => none

/-- The exceptions that are thrown among some events, in order. -/
def raises (Δ : List Ev) : List Val := Δ.filterMap fun | .raise v => some v | _ => none

theorem calls_append (a b : List Ev) : calls (a ++ b) = calls a ++ calls b := List.filterMap_append

theorem raises_append (a b : List Ev) : raises (a ++ b) = raises a ++ raises b := List.filterMap_append

theorem calls_nil {Δ : List Ev} (h : ∀ e ∈ Δ, e.ending = false) : calls Δ = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  cases e <;> first | rfl | exact absurd (h _ he) (by simp [Ev.ending])

/-- An expression ends with the exception that is thrown during its evaluation, if any. -/
def PRaise : TProp := fun _ _ Δ e _ =>
  match e with
  | none => raises Δ = []
  | some (.user v) => raises Δ = [v]
  | some .fuel => False

theorem raise_closed : TClosedE PRaise where
  refl _ _ := rfl
  comp p s Δ s1 Δ' e s2 _ h1 h2 := by
    have h1 : raises Δ = [] := h1
    cases e with
    | none => show raises _ = _; rw [raises_append, h1]; exact h2
    | some e => cases e with
      | fuel => exact h2
      | user v => show raises _ = _; rw [raises_append, h1]; exact h2
  plain _ _ e h := by cases e <;> first | rfl | (simp [Ev.plain] at h)
  raise _ _ _ := rfl
  mods _ _ _ := rfl
  write _ _ _ _ := rfl
  ref _ _ _ _ := rfl
  get _ _ _ _ _ _ := rfl
  has _ _ _ _ _ _ := rfl
  keys _ _ _ _ _ := rfl

theorem ev_facts (env : Env) (e : Expr) (s : St) : ∃ Δ, (ev env e s).2.trace = s.trace ++ Δ ∧
    PReg env.path s Δ (errOf (ev env e s).1) (ev env e s).2 ∧
    PRaise env.path s Δ (errOf (ev env e s).1) (ev env e s).2 := by
  obtain ⟨Δ, h1, h2⟩ := closed_ev reg_closed.closed.toClosedE env e s
  obtain ⟨Δ', h1', h3⟩ := closed_ev raise_closed.closedE env e s
  obtain rfl := List.append_cancel_left (h1'.symm.trans h1)
  exact ⟨_, h1, h2, h3⟩

/-- **Every callback is called once, in order**, whether or not others throw, with the signal in its
    state at the start, and the exception that is kept is the first one that a callback throws. -/
theorem runCbs_spec : ∀ (cbs : List Cb) (first : Option Val) (s : St),
    ∃ Δ, (runCbs cbs first s).2.trace = s.trace ++ Δ ∧
      calls Δ = cbs.map (fun c => (c.id, s.aborted)) ∧
      (runCbs cbs first s).1 = (first <|> (raises Δ).head?) ∧
      (runCbs cbs first s).2.aborted = s.aborted ∧ .abort ∉ Δ
  | [], first, s => ⟨[], by simp [runCbs], rfl, by simp [runCbs, raises], rfl, by simp⟩
  | cb :: cbs, first, s => by
    obtain ⟨Δ, h1, h2, h3⟩ := ev_facts { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted))
    have hab : .abort ∉ Δ := fun h => by have := h2.2.2.2.2 _ h; simp [Ev.ending] at this
    have hcl := calls_nil h2.2.2.2.2
    unfold runCbs
    rcases he : ev { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted)) with ⟨r, s1⟩
    rw [he] at h1 h2 h3
    have ha : s1.aborted = s.aborted := h2.2.2.2.1
    have h1 : s1.trace = (s.trace ++ [.call cb.id s.aborted]) ++ Δ := h1
    split
    · rename_i v s' heq
      cases heq
      have h3 : raises Δ = [v] := h3
      obtain ⟨Δ', k1, k2, k3, k4, k5⟩ := runCbs_spec cbs (first <|> some v) (s1.emit (.threw cb.id v))
      refine ⟨[.call cb.id s.aborted] ++ Δ ++ [.threw cb.id v] ++ Δ', ?_, ?_, ?_, ?_, ?_⟩
      · rw [k1, show (s1.emit (.threw cb.id v)).trace = s1.trace ++ [.threw cb.id v] from rfl, h1]; simp [St.emit]
      · rw [calls_append, calls_append, calls_append, hcl, k2]
        simp [calls, St.emit, ha]
      · rw [k3, raises_append, raises_append, raises_append, h3]
        cases first <;> simp [raises]
      · rw [k4]; exact ha
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨⟨by simp, hab⟩, by simp⟩, k5⟩
    · rename_i r' s' hne heq
      cases heq
      have h3 : raises Δ = [] := by
        rcases r with (v | _) | _
        · exact (hne v rfl).elim
        · exact h3.elim
        · exact h3
      obtain ⟨Δ', k1, k2, k3, k4, k5⟩ := runCbs_spec cbs first s1
      refine ⟨[.call cb.id s.aborted] ++ Δ ++ Δ', ?_, ?_, ?_, ?_, ?_⟩
      · rw [k1, h1]; simp [St.emit]
      · rw [calls_append, calls_append, hcl, k2]
        simp [calls, ha]
      · rw [k3, raises_append, raises_append, h3]
        simp [raises]
      · rw [k4]; exact ha
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨by simp, hab⟩, k5⟩

/-- The callbacks that the content of a render registered are the ones that the render has to call: each
    one once. -/
theorem content_cbs (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    ((content C o c w).2.cbs.map Cb.id).Perm (regs (content C o c w).2.trace) ∧
      (regs (content C o c w).2.trace).Nodup ∧ (content C o c w).2.aborted = false ∧
      calls (content C o c w).2.trace = [] ∧ .abort ∉ (content C o c w).2.trace := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := content_run reg_closed C o c w
  have hown : (content C o c w).2.own = [] := by
    rw [content_snd]
    cases c with
    | mk params script body css => rw [rComp_eq]; unfold withInst; rfl
  rw [hown] at h1
  refine ⟨by simpa [St.init] using h1, ?_, by simpa [St.init] using h4, calls_nil h5, fun h => ?_⟩
  · rw [h3]; exact List.nodup_range'
  · have := h5 _ h; simp [Ev.ending] at this

theorem render_ok_eq {C : Cfg} {o : Opts} {c : Comp} {w : World} {r : Res}
    (h : (completion C o c w).1 = .ok r) : render C o c w =
      (match (runCbs (content C o c w).2.cbs none (content C o c w).2.outside).1 with
        | some v => .error (.user v)
        | none => .ok r, (runCbs (content C o c w).2.cbs none (content C o c w).2.outside).2.abort) := by
  have h2 := completion_snd C o c w
  unfold render
  rcases hc : completion C o c w with ⟨r', s⟩
  rw [hc] at h h2
  simp only at h h2
  subst h; subst h2
  rfl

theorem render_error_eq {C : Cfg} {o : Opts} {c : Comp} {w : World} {e : Err}
    (h : (completion C o c w).1 = .error e) : render C o c w =
      (.error e, (runCbs (content C o c w).2.cbs none (if C.abortFirst then (content C o c w).2.outside.abort
        else (content C o c w).2.outside)).2.abort) := by
  have h2 := completion_snd C o c w
  unfold render
  rcases hc : completion C o c w with ⟨r', s⟩
  rw [hc] at h h2
  simp only at h h2
  subst h; subst h2
  rfl

theorem abort_aborted {s : St} (h : s.aborted = true) : s.abort = s := by simp [St.abort, h]

theorem abort_fresh {s : St} (h : s.aborted = false) :
    s.abort.trace = s.trace ++ [.abort] ∧ s.abort.aborted = true := by simp [St.abort, h, St.emit]

/-- **The callbacks of a render that succeeds in producing its content** (ssr.render.ondestroy-before-abort,
    ssr.render.ondestroy-throw). When steps 5 to 7 of RenderComponent complete, every callback that was
    registered is called exactly once, whatever the others throw, each while the signal is not aborted;
    the signal is aborted after all of them, and the render fails with the first exception that a callback
    throws, or returns the result when none throws. -/
theorem render_callbacks (C : Cfg) (o : Opts) (c : Comp) (w : World) (r : Res)
    (h : (completion C o c w).1 = .ok r) :
    ∃ Δ, (render C o c w).2.trace = (content C o c w).2.trace ++ Δ ++ [.abort] ∧
      ((calls Δ).map Prod.fst).Perm (regs (content C o c w).2.trace) ∧ ((calls Δ).map Prod.fst).Nodup ∧
      (∀ x ∈ calls Δ, x.2 = false) ∧ .abort ∉ (content C o c w).2.trace ++ Δ ∧
      (render C o c w).2.aborted = true ∧
      (render C o c w).1 = match (raises Δ).head? with
        | some v => .error (.user v)
        | none => .ok r := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := content_cbs C o c w
  obtain ⟨Δ, h1, h2, h3, h4, h5⟩ := runCbs_spec (content C o c w).2.cbs none (content C o c w).2.outside
  have c3' : (content C o c w).2.outside.aborted = false := c3
  rw [render_ok_eq h]
  rw [c3'] at h2 h4
  have hf : (calls Δ).map Prod.fst = (content C o c w).2.cbs.map Cb.id := by rw [h2]; simp
  refine ⟨Δ, ?_, by rw [hf]; exact c1, by rw [hf]; exact c1.nodup_iff.mpr c2, ?_, ?_, ?_, ?_⟩
  · rw [(abort_fresh h4).1, h1]; rfl
  · intro x hx; rw [h2] at hx; simp at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
  · simp only [List.mem_append, not_or]; exact ⟨c5, h5⟩
  · exact (abort_fresh h4).2
  · simp only [h3, Option.none_or]
    rfl

/-- **The callbacks of a render that fails** (ssr.render.ondestroy-throw-failed). When steps 5 to 7 of
    RenderComponent throw, every callback that was registered before is called exactly once, whatever the
    others throw, and the render fails with its own exception. -/
theorem render_failed_callbacks (C : Cfg) (o : Opts) (c : Comp) (w : World) (e : Err)
    (h : (completion C o c w).1 = .error e) :
    ∃ Δ, (render C o c w).2.trace = (content C o c w).2.trace ++ Δ ∧
      ((calls Δ).map Prod.fst).Perm (regs (content C o c w).2.trace) ∧ ((calls Δ).map Prod.fst).Nodup ∧
      (render C o c w).2.aborted = true ∧ (render C o c w).1 = .error e := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := content_cbs C o c w
  have c3' : (content C o c w).2.outside.aborted = false := c3
  have c6 : (content C o c w).2.outside.trace = (content C o c w).2.trace := rfl
  rw [render_error_eq h]
  cases hab : C.abortFirst
  · obtain ⟨Δ, h1, h2, h3, h4, h5⟩ := runCbs_spec (content C o c w).2.cbs none (content C o c w).2.outside
    have hf : (calls Δ).map Prod.fst = (content C o c w).2.cbs.map Cb.id := by rw [h2]; simp
    rw [c3'] at h4
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨Δ ++ [.abort], ?_, ?_, ?_, ?_, trivial⟩
    · rw [(abort_fresh h4).1, h1, c6, List.append_assoc]
    · rw [calls_append, List.map_append, hf]; simpa [calls] using c1
    · rw [calls_append, List.map_append, hf]; simpa [calls] using c1.nodup_iff.mpr c2
    · exact (abort_fresh h4).2
  · obtain ⟨Δ, h1, h2, h3, h4, h5⟩ := runCbs_spec (content C o c w).2.cbs none (content C o c w).2.outside.abort
    have hf : (calls Δ).map Prod.fst = (content C o c w).2.cbs.map Cb.id := by rw [h2]; simp
    have e1 : (content C o c w).2.outside.abort.aborted = true := by simp [St.abort, c3', St.emit]
    have e2 : (content C o c w).2.outside.abort.trace = (content C o c w).2.trace ++ [.abort] := by
      simp [St.abort, c3', St.emit, c6]
    rw [e1] at h4
    simp only [ite_true]
    refine ⟨.abort :: Δ, ?_, ?_, ?_, ?_, trivial⟩
    · rw [abort_aborted h4, h1, e2]; simp
    · show (List.map Prod.fst (calls ([.abort] ++ Δ))).Perm _
      rw [calls_append, List.map_append, hf]; simpa [calls] using c1
    · show (List.map Prod.fst (calls ([.abort] ++ Δ))).Nodup
      rw [calls_append, List.map_append, hf]; simpa [calls] using c1.nodup_iff.mpr c2
    · rw [abort_aborted h4]; exact h4

/-- The render result of a render whose callbacks throw (ssr.render.ondestroy-throw): reading a property
    throws the first exception of a callback, and awaiting the result rejects with it. -/
theorem result_callback_throws (C : Cfg) (o : Opts) (c : Comp) (w : World) (v : Val) :
    ((render { C with mode := .sync } o c w).1 = .error (.user v) →
      ∀ k, (readKey C o c w k).1 = .error (Err.user v).exc) ∧
    ((render C.awaited o c w).1 = .error (.user v) →
      (awaitResult C o c w).1 = .rejected (Err.user v).exc) := by
  constructor
  · intro h k
    unfold readKey
    split <;> rename_i he <;> rw [he] at h <;> simp_all
  · intro h
    unfold awaitResult
    split <;> rename_i he <;> rw [he] at h <;> simp_all

/-- **Every callback runs** (ssr.render.ondestroy-throw): whatever the callbacks before it do, the body of a
    callback is evaluated, in the scope where it was registered, from a state in which the signal is as at
    the start; what it does is in the events, and the callbacks after it run after it. -/
theorem runCbs_runs (cb : Cb) (post : List Cb) : ∀ (pre : List Cb) (first : Option Val) (s : St),
    ∃ (s1 : St) (r : Except Err Val) (s2 : St) (Δ Δ' : List Ev), s1.trace = s.trace ++ Δ ∧ s1.aborted = s.aborted ∧
      ev { vars := cb.vars } cb.body (s1.emit (.call cb.id s.aborted)) = (r, s2) ∧
      (runCbs (pre ++ cb :: post) first s).2.trace = s2.trace ++ Δ'
  | [], first, s => by
    rcases he : ev { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted)) with ⟨r, s2⟩
    simp only [List.nil_append, runCbs, he]
    split
    · rename_i v s' heq
      cases heq
      obtain ⟨Δ', h, -⟩ := runCbs_spec post (first <|> some v) (s2.emit (.threw cb.id v))
      exact ⟨s, _, _, [], .threw cb.id v :: Δ', by simp, rfl, he, by rw [h]; simp [St.emit]⟩
    · rename_i r' s' hne heq
      cases heq
      obtain ⟨Δ', h, -⟩ := runCbs_spec post first s2
      exact ⟨s, _, _, [], Δ', by simp, rfl, he, h⟩
  | c :: pre, first, s => by
    have step : ∃ first' s', runCbs (c :: pre ++ cb :: post) first s = runCbs (pre ++ cb :: post) first' s' ∧
        s'.aborted = s.aborted ∧ ∃ Δ, s'.trace = s.trace ++ Δ := by
      obtain ⟨Δ, h1, h2, -⟩ := ev_facts { vars := c.vars } c.body (s.emit (.call c.id s.aborted))
      rcases he : ev { vars := c.vars } c.body (s.emit (.call c.id s.aborted)) with ⟨r, s2⟩
      rw [he] at h1 h2
      have ha : s2.aborted = s.aborted := h2.2.2.2.1
      have h1 : s2.trace = (s.trace ++ [.call c.id s.aborted]) ++ Δ := h1
      simp only [List.cons_append, runCbs, he]
      split
      · rename_i v s' heq
        cases heq
        exact ⟨_, _, rfl, ha, [.call c.id s.aborted] ++ Δ ++ [.threw c.id v], by
          show s2.trace ++ _ = _; rw [h1]; simp [St.emit]⟩
      · rename_i r' s' hne heq
        cases heq
        exact ⟨_, _, rfl, ha, _, by rw [h1, List.append_assoc]⟩
    obtain ⟨first', s', h1, h2, Δ0, h3⟩ := step
    obtain ⟨s1, r, s2, Δ, Δ', a1, a2, a3, a4⟩ := runCbs_runs cb post pre first' s'
    rw [h2] at a3
    exact ⟨s1, r, s2, Δ0 ++ Δ, Δ', by rw [a1, h3, List.append_assoc], a2.trans h2, a3, by rw [h1]; exact a4⟩

/-- **Every callback of a render runs** (ssr.render.ondestroy-throw, ssr.render.ondestroy-throw-failed,
    ssr.render.ondestroy-before-abort): for each callback that is registered at the end of the content,
    `render` evaluates its body from a state `s1` after the content; the signal is not aborted in it when
    the content was produced, so that is what `signal.aborted` gives. -/
theorem render_runs_callbacks (C : Cfg) (o : Opts) (c : Comp) (w : World) (cb : Cb)
    (h : cb ∈ (content C o c w).2.cbs) :
    ∃ (s1 : St) (r : Except Err Val) (s2 : St) (Δ Δ' : List Ev) (b : Bool), s1.trace = (content C o c w).2.trace ++ Δ ∧ s1.aborted = b ∧
      ev { vars := cb.vars } cb.body (s1.emit (.call cb.id b)) = (r, s2) ∧
      (render C o c w).2.trace = s2.trace ++ Δ' ∧ ((∃ x, (completion C o c w).1 = .ok x) → b = false) := by
  obtain ⟨pre, post, hp⟩ := List.append_of_mem h
  have hab : ∀ s : St, ∃ Δ, s.abort.trace = s.trace ++ Δ := fun s => by
    unfold St.abort; split
    · exact ⟨[], by simp⟩
    · exact ⟨[.abort], rfl⟩
  have c3 : (content C o c w).2.outside.aborted = false := (content_cbs C o c w).2.2.1
  rcases hc : (completion C o c w).1 with e | x
  · rw [render_error_eq hc, hp]
    have hs : ∃ s0 : St, (if C.abortFirst then (content C o c w).2.outside.abort else (content C o c w).2.outside) = s0 ∧
        ∃ Δ, s0.trace = (content C o c w).2.trace ++ Δ := by
      refine ⟨_, rfl, ?_⟩
      split
      · exact hab _
      · exact ⟨[], by simp [St.outside]⟩
    obtain ⟨s0, h0, Δ0, h0'⟩ := hs
    rw [h0]
    obtain ⟨s1, r, s2, Δ, Δ', a1, a2, a3, a4⟩ := runCbs_runs cb post pre none s0
    obtain ⟨Δ2, a5⟩ := hab (runCbs (pre ++ cb :: post) none s0).2
    exact ⟨s1, r, s2, Δ0 ++ Δ, Δ' ++ Δ2, s0.aborted, by rw [a1, h0', List.append_assoc], a2, a3,
      by rw [a5, a4, List.append_assoc], by simp⟩
  · rw [render_ok_eq hc, hp]
    obtain ⟨s1, r, s2, Δ, Δ', a1, a2, a3, a4⟩ := runCbs_runs cb post pre none (content C o c w).2.outside
    obtain ⟨Δ2, a5⟩ := hab (runCbs (pre ++ cb :: post) none (content C o c w).2.outside).2
    exact ⟨s1, r, s2, Δ, Δ' ++ Δ2, _, a1, a2, a3, by rw [a5, a4, List.append_assoc], fun _ => c3⟩

/-! ## The `context` option -/

/-- **What the context functions return** (api.render.context): inside a component, `getContext`,
    `hasContext` and `getAllContexts` do not throw, and return what their events say, which are those of
    `context_visible`: the value of the entry (undefined without one), whether there is one, and the
    keys. -/
theorem ctx_results (env : Env) (k : String) (s : St) (h : s.cur ≠ []) :
    (∃ r s', ev env (.ctx k) s = (.ok (r.getD .undef), s') ∧ s'.trace = s.trace ++ [.getCtx env.path k r]) ∧
    (∃ b s', ev env (.hasCtx k) s = (.ok (.bool b), s') ∧ s'.trace = s.trace ++ [.hasCtx env.path k b]) ∧
    (∃ ks s', ev env .ctxKeys s = (.ok (.list ks), s') ∧ s'.trace = s.trace ++ [.ctxKeys env.path ks]) := by
  have hr : ∃ r s', ctxRef s = (.ok r, s') ∧ s'.trace = s.trace := by
    unfold ctxRef
    split
    · rename_i hc; exact absurd hc h
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
  obtain ⟨r, s1, h1, h2⟩ := hr
  have he : ∀ e, (s1.emit e).trace = s.trace ++ [e] := fun e => by simp only [St.emit, h2]
  refine ⟨⟨cget k (s1.map r), s1.emit _, ?_, he _⟩, ⟨(cget k (s1.map r)).isSome, s1.emit _, ?_, he _⟩,
    ⟨ckeys (s1.map r), s1.emit _, ?_, he _⟩⟩
  · simp only [ev, getCtx, bind_eq, pure_eq, bind_apply, h1, readMap, emit, pure_apply]; rfl
  · simp only [ev, hasCtx, bind_eq, pure_eq, bind_apply, h1, readMap, emit, pure_apply]; rfl
  · simp only [ev, ctxKeys, bind_eq, pure_eq, bind_apply, h1, readMap, emit, pure_apply]; rfl

/-- The entries that the root context has: those of the `context` option, if it is given. -/
def optEntries (o : Opts) (w : World) : CMap String Val := if o.context then w.context else []

/-- The contexts at the end of the content of a render. -/
theorem content_ctx (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    ReadsOK (optEntries o w) (content C o c w).2.trace ∧
      (content C o c w).2.maps[0]? = some w.context := by
  rw [content_snd]
  cases c with
  | mk params script body css =>
    rw [rComp_eq]
    have hc := (ctx_closed (optEntries o w) w.context).closed
    obtain ⟨Δ, h1, h2⟩ := closed_instBody hc C [] false o.props [] params script body
      (fun env => closed_rFrag hc C body env _ _) (St.init o w).nInst
      (((St.init o w).enter css).emit (.inst [(St.init o w).nInst] css none))
    have hinv : CtxInv (optEntries o w) w.context [0] (((St.init o w).enter css).emit (.inst [0] css none)) := by
      have hv : viewOf [w.context] [if o.context then some 0 else none] = optEntries o w := by
        unfold optEntries; cases o.context <;> rfl
      refine ⟨⟨?_, by simp, hv, ?_⟩, rfl, ?_, by simp [St.emit, St.enter, St.init], ?_⟩
      · show viewOf [w.context] [_] = _
        rw [hv]; rfl
      · cases ho : o.context
        · exact .inr (by simp [St.init, St.enter, St.emit, ho])
        · exact .inl (by simp [St.init, St.enter, St.emit, ho])
      · intro pre e post h
        have h : [Ev.inst [0] css none] = pre ++ e :: post := h
        cases pre with
        | nil => simp at h; obtain ⟨rfl, -⟩ := h; trivial
        | cons x pre => simp at h
      · intro q k v h
        have h : Ev.setCtx q k v ∈ [Ev.inst [0] css none] := h
        simp at h
    obtain ⟨h3, -, -⟩ := h2 (by simp) hinv
    exact ⟨h3.reads, h3.zero⟩

/-- **The entries of the `context` option are visible in the root instance and its descendants**
    (api.render.context). Every `getContext`, `hasContext` and `getAllContexts` call of any instance `p`
    of any render reads the entries of the option, with the `setContext` calls of `p` and its ancestors so
    far applied to them. -/
theorem context_visible (C : Cfg) (o : Opts) (c : Comp) (w : World) (pre post : List Ev) (p : IPath) :
    (∀ k r, (content C o c w).2.trace = pre ++ .getCtx p k r :: post →
      r = cget k (applySets (setsFor p pre) (optEntries o w))) ∧
    (∀ k b, (content C o c w).2.trace = pre ++ .hasCtx p k b :: post →
      b = (cget k (applySets (setsFor p pre) (optEntries o w))).isSome) ∧
    (∀ ks, (content C o c w).2.trace = pre ++ .ctxKeys p ks :: post →
      ks = ckeys (applySets (setsFor p pre) (optEntries o w))) := by
  have h := (content_ctx C o c w).1
  exact ⟨fun k r e => h _ _ _ e, fun k b e => h _ _ _ e, fun ks e => h _ _ _ e⟩

/-- An entry of the option that `p` and its ancestors do not replace is what `getContext` returns
    (api.render.context). -/
theorem context_entry (C : Cfg) (o : Opts) (c : Comp) (w : World) (ho : o.context = true)
    (pre post : List Ev) (p : IPath) (k : String) (r : Option Val)
    (e : (content C o c w).2.trace = pre ++ .getCtx p k r :: post)
    (hk : ∀ q v, q <:+ p → .setCtx q k v ∉ pre) : r = cget k w.context := by
  rw [(context_visible C o c w pre post p).1 k r e]
  have hn : ∀ v, (k, v) ∉ setsFor p pre := by
    intro v' hx
    unfold setsFor at hx
    simp only [List.mem_filterMap] at hx
    obtain ⟨y, hy, hx⟩ := hx
    cases y <;> simp only [reduceCtorEq] at hx
    rename_i q k' v
    split at hx
    · rename_i hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact hk q v (List.isSuffixOf_iff_suffix.mp hq) hy
    · simp at hx
  rw [SvelteRender.Comp.cget_applySets_unset _ _ _ hn, optEntries, ho]
  rfl

/-- An entry that an instance adds is what its descendants read, as long as no instance between them
    replaces it (api.render.context-copy): in particular an entry that the root instance adds. -/
theorem context_added (C : Cfg) (o : Opts) (c : Comp) (w : World) (pre mid post : List Ev) (p q : IPath)
    (k : String) (v : Val) (r : Option Val) (hq : q <:+ p)
    (e : (content C o c w).2.trace = pre ++ .setCtx q k v :: (mid ++ .getCtx p k r :: post))
    (hk : ∀ q' u, q' <:+ p → .setCtx q' k u ∉ mid) : r = some v := by
  have h := (context_visible C o c w (pre ++ .setCtx q k v :: mid) post p).1 k r (by rw [e]; simp)
  rw [h, show pre ++ Ev.setCtx q k v :: mid = pre ++ [.setCtx q k v] ++ mid by simp, setsFor_append,
    setsFor_append, applySets_append, applySets_append]
  have hn : ∀ v, (k, v) ∉ setsFor p mid := by
    intro v' hx
    unfold setsFor at hx
    simp only [List.mem_filterMap] at hx
    obtain ⟨y, hy, hx⟩ := hx
    cases y <;> simp only [reduceCtorEq] at hx
    rename_i q k' v
    split at hx
    · rename_i hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact hk q v (List.isSuffixOf_iff_suffix.mp hq) hy
    · simp at hx
  rw [SvelteRender.Comp.cget_applySets_unset _ _ _ hn]
  have : setsFor p [.setCtx q k v] = [(k, v)] := by simp [setsFor, hq]
  rw [this]
  rw [show applySets [(k, v)] _ = cset k v (applySets (setsFor p pre) (optEntries o w)) from rfl]
  rw [SvelteRender.Comp.cget_cset]; simp

/-- The `Map` of the option is not changed by an expression. -/
def PMap (m : CMap String Val) : TProp := fun _ s _ _ s' => s.maps[0]? = some m → s'.maps[0]? = some m

theorem map_closed (m : CMap String Val) : TClosedE (PMap m) where
  refl _ _ h := h
  comp _ _ _ _ _ _ _ _ h1 h2 h := h2 (h1 h)
  plain _ _ _ _ h := h
  raise _ _ _ h := h
  mods _ _ _ h := h
  write _ _ _ _ h := h
  ref p s cs _ h := by
    show (s.maps ++ _)[0]? = _
    rw [List.getElem?_append_left (by cases hm : s.maps <;> simp_all)]
    exact h
  get _ _ _ _ _ _ h := h
  has _ _ _ _ _ _ h := h
  keys _ _ _ _ _ h := h

theorem runCbs_map (m : CMap String Val) : ∀ (cbs : List Cb) (first : Option Val) (s : St),
    s.maps[0]? = some m → (runCbs cbs first s).2.maps[0]? = some m
  | [], _, _, h => h
  | cb :: cbs, first, s, h => by
    obtain ⟨Δ, -, h2⟩ := closed_ev (map_closed m).closedE { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted))
    have h3 := h2 h
    unfold runCbs
    split <;> rename_i he <;> rw [he] at h3
    · exact runCbs_map m cbs _ _ h3
    · exact runCbs_map m cbs _ _ h3

theorem abort_maps (s : St) : s.abort.maps = s.maps := by unfold St.abort; split <;> rfl

/-- **The given `Map` is not modified** (api.render.context-copy): after a render, whether or not it
    throws, and whatever `setContext` calls the root instance and the others make, the `Map` that was given
    as the `context` option has the entries that it had before. -/
theorem context_option_unchanged (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    (render C o c w).2.world.context = w.context := by
  have h := (content_ctx C o c w).2
  have key : (render C o c w).2.maps[0]? = some w.context := by
    rcases hc : (completion C o c w).1 with e | r
    · rw [render_error_eq hc]
      simp only [abort_maps]
      refine runCbs_map _ _ _ _ ?_
      split
      · rw [abort_maps]; exact h
      · exact h
    · rw [render_ok_eq hc]
      simp only [abort_maps]
      exact runCbs_map _ _ _ _ h
  simp [St.world, key]

end SvelteSSR.Pkg18SsrHydration02
