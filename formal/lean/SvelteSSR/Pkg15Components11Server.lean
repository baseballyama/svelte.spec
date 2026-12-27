/-
  Annex D.7 (SvelteSSR), package 15-components-11: server rendering. `mount`, `hydrate` and `unmount` throw
  wherever they are called (component.mount.server); `onMount` does nothing (lifecycle.onmount.server); the
  component name expression of a dynamic component element is evaluated once, and a nullish value renders
  nothing (component.dynamic.server).
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg15Components11

namespace SvelteSSR.Pkg15Components11

/-! ## Callbacks -/

/-- A callback changes the component contexts and the log only. -/
theorem callback_frame (c : Code) : ∀ s : St, (callback c s).2.out = s.out ∧ (callback c s).2.own = s.own ∧
    (callback c s).2.cbs = s.cbs ∧ (callback c s).2.vars = s.vars ∧ (callback c s).2.counts = s.counts ∧
    (callback c s).2.ret = s.ret := by
  induction c with
  | seq a b iha ihb =>
    intro s
    have ha := iha s
    simp only [callback]
    rcases h : callback a s with ⟨_ | e, t⟩
    · rw [h] at ha
      have hb := ihb t
      simp only [Res.andThen]
      simp_all
    · rw [h] at ha
      simpa [Res.andThen] using ha
  | wrap a b iha ihb =>
    intro s
    have ha := iha s
    simp only [callback]
    rcases h : callback a s with ⟨_ | e, t⟩
    · rw [h] at ha
      have hb := ihb t
      simp only [Res.andThen]
      simp_all
    · rw [h] at ha
      simpa [Res.andThen] using ha
  | api l f tried c e opt _ => intro s; cases tried <;> simp [callback, Res.attempt, St.emit]
  | _ => intro s; simp [callback, look, lookAll, St.emit]

/-- The callbacks of a render change the component contexts and the log only. -/
theorem calls_frame (n : Nd) : ∀ s : St, (calls n s).2.out = s.out ∧ (calls n s).2.own = s.own ∧
    (calls n s).2.cbs = s.cbs ∧ (calls n s).2.vars = s.vars ∧ (calls n s).2.counts = s.counts ∧
    (calls n s).2.ret = s.ret := by
  induction n with
  | seq a b iha ihb => intro s; have := iha s; have := ihb (calls a s).2; simp_all [calls]
  | job j ts _ => intro s; have := callback_frame j.fn (s.emit (.called j.h j.l)); simpa [calls, St.emit] using this
  | _ => intro s; simp [calls]

/-- `rendered` in one record: the output, the callbacks and the exported value are those of `closeT`. -/
theorem rendered_frame (l : Nat) (s : St) (r : Res) : (rendered l s r).2.out = (closeT l s r.2).out ∧
    (rendered l s r).2.own = s.own ∧ (rendered l s r).2.cbs = s.cbs := by
  have h := calls_frame (.seq r.2.cbs r.2.own) (closeT l s r.2)
  simp only [rendered]
  cases r.1.or (calls (.seq r.2.cbs r.2.own) (closeT l s r.2)).1 <;> exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A `try` statement changes the log only. -/
theorem attempt_frame (r : Res) (l : Nat) (t : Bool) : (r.attempt l t).2.out = r.2.out ∧
    (r.attempt l t).2.own = r.2.own ∧ (r.attempt l t).2.cbs = r.2.cbs := by
  rcases r with ⟨_ | e, s⟩ <;> cases t <;> simp [Res.attempt, St.emit]

/-! ## `mount`, `hydrate` and `unmount` -/

/-- **`mount`, `hydrate` and `unmount` throw during server rendering** (component.mount.server): a call in a
    script, a wrapper function or a template function, with any component, props and options and in any state,
    throws `lifecycle_function_unavailable` and changes nothing; in a `try` statement the error is caught. -/
theorem server_api (l : Nat) (f : Fn) (c : Code) (e : Ex) (opt : Option (List (SvelteRender.Pkg15Components06.Lit ×
    SvelteRender.Pkg15Components06.Lit))) (p : Ex) (s : St) :
    run true (.api l f false c e opt) p s = (some "lifecycle_function_unavailable", s) ∧
    run true (.api l f true c e opt) p s = (none, s.emit (.err l "lifecycle_function_unavailable")) ∧
    callback (.api l f false c e opt) s = (some "lifecycle_function_unavailable", s) ∧
    callback (.api l f true c e opt) s = (none, s.emit (.err l "lifecycle_function_unavailable")) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Whether an execution reaches a call of `mount`, `hydrate` or `unmount` outside of a `try` statement, not
    counting the values of dynamic component elements and the callbacks. -/
def Code.must : Code → Bool
  | .seq a b | .comp a b _ | .wrap a b => a.must || b.must
  | .api _ _ tried _ _ _ => !tried
  | .render _ tried c _ _ => !tried && c.must
  | .el k | .elem _ k _ => k.must
  | _ => false

theorem callback_error (c : Code) : ∀ (s : St) (e : String), (callback c s).1 = some e → e = unavailable := by
  induction c with
  | seq a b iha ihb =>
    intro s e
    have ha := iha s
    simp only [callback]
    rcases h : callback a s with ⟨_ | e', t⟩
    · exact ihb t e
    · rw [h] at ha
      simpa [Res.andThen] using ha e
  | wrap a b iha ihb =>
    intro s e
    have ha := iha s
    simp only [callback]
    rcases h : callback a s with ⟨_ | e', t⟩
    · exact ihb t e
    · rw [h] at ha
      simpa [Res.andThen] using ha e
  | api l f tried c e opt _ =>
    intro s e'
    cases tried <;> simp [callback, Res.attempt]
    exact fun h => h.symm
  | _ => intro s e; simp [callback]

theorem calls_error (n : Nd) : ∀ (s : St) (e : String), (calls n s).1 = some e → e = unavailable := by
  induction n with
  | seq a b iha ihb =>
    intro s e
    have ha := iha s e
    have hb := ihb (calls a s).2 e
    simp only [calls]
    cases h : (calls a s).1 <;> simp_all
  | job j ts _ => intro s e; exact callback_error j.fn _ e
  | _ => intro s e; simp [calls]

theorem andThen_error {r : Res} {f : St → Res} {q : String → Prop} (h : ∀ e, r.1 = some e → q e)
    (hf : ∀ s e, (f s).1 = some e → q e) : ∀ e, (r.andThen f).1 = some e → q e := by
  rcases r with ⟨_ | e', s⟩
  · exact hf s
  · exact h

theorem attempt_error {r : Res} {l : Nat} {t : Bool} {q : String → Prop} (h : ∀ e, r.1 = some e → q e) :
    ∀ e, (r.attempt l t).1 = some e → q e := by
  rcases r with ⟨_ | e', s⟩
  · simp [Res.attempt]
  · cases t
    · simpa [Res.attempt] using h
    · simp [Res.attempt]

/-- **This is the only exception of the programs** (component.mount.server): no other construct of a server
    rendering throws. -/
theorem server_error (c : Code) : ∀ (p : Ex) (s : St) (e : String), (run true c p s).1 = some e → e = unavailable := by
  induction c with
  | seq a b iha ihb => intro p s; exact andThen_error (iha p s) (fun t => ihb p t)
  | api l f tried c e opt _ =>
    intro p s
    exact attempt_error (r := (some unavailable, s)) (q := (· = unavailable)) fun e h => (Option.some.inj h).symm
  | render l tried c e opt ih =>
    intro p s
    refine attempt_error (r := rendered l s _) fun e' => ?_
    simp only [rendered]
    generalize hr : run true c _ _ = r
    have h1 := ih (.lit ((e.subst p).eval s.vars)) (openT s none opt)
    rw [hr] at h1
    have h2 := calls_error (.seq r.2.cbs r.2.own) (closeT l s r.2)
    cases hh : r.1.or (calls (.seq r.2.cbs r.2.own) (closeT l s r.2)).1 with
    | none => simp
    | some e'' =>
      intro h
      simp only [Option.some.injEq] at h
      subst h
      cases h3 : r.1 with
      | some x => rw [h3] at hh; simp at hh; exact hh ▸ h1 x h3
      | none => rw [h3] at hh; simp only [Option.none_or] at hh; exact h2 _ hh
  | reg h l fn _ => intro p s e; simp only [run]; split <;> simp
  | el k ih => intro p s; exact ih p _
  | elem ref c e ih => intro p s; exact ih _ _
  | dyn l i cs e ih =>
    intro p s e'
    simp only [run]
    split
    · simp
    · exact ih _ _ _ e'
  | comp a b exp iha ihb => intro p s; exact andThen_error (iha p _) (fun t => ihb p t)
  | wrap a b iha ihb => intro p s; exact andThen_error (iha p s) (fun t => ihb p t)
  | _ => intro p s e; simp [run]

theorem andThen_must {r : Res} {f : St → Res} (h : r.1 ≠ none ∨ ∀ s, (f s).1 ≠ none) : (r.andThen f).1 ≠ none := by
  rcases r with ⟨_ | e, s⟩
  · exact h.resolve_left (by simp) s
  · simp [Res.andThen]

/-- **A render that reaches such a call fails with the error** (component.mount.server): from the script of
    any component at any depth of static component elements, from a wrapper function, and from a nested render,
    whatever comes before it, unless a `try` statement catches it. -/
theorem server_api_fails (c : Code) (h : c.must = true) :
    ∀ (p : Ex) (s : St), (run true c p s).1 = some unavailable := by
  suffices H : ∀ (p : Ex) (s : St), (run true c p s).1 ≠ none by
    intro p s
    cases hr : (run true c p s).1 with
    | none => exact absurd hr (H p s)
    | some e => rw [server_error c p s e hr]
  induction c with
  | seq a b iha ihb =>
    intro p s
    simp only [Code.must, Bool.or_eq_true] at h
    exact andThen_must (h.imp (fun h => iha h p s) (fun h t => ihb h p t))
  | comp a b exp iha ihb =>
    intro p s
    simp only [Code.must, Bool.or_eq_true] at h
    exact andThen_must (h.imp (fun h => iha h p _) (fun h t => ihb h p t))
  | wrap a b iha ihb =>
    intro p s
    simp only [Code.must, Bool.or_eq_true] at h
    exact andThen_must (h.imp (fun h => iha h p s) (fun h t => ihb h p t))
  | api l f tried c e opt _ => intro p s; cases tried <;> simp_all [Code.must, run, Res.attempt]
  | render l tried c e opt ih =>
    intro p s
    simp only [Code.must, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h1 := ih h.2 (.lit ((e.subst p).eval s.vars)) (openT s none opt)
    simp only [run, h.1, ite_true]
    generalize run true c _ _ = r at h1 ⊢
    simp only [rendered]
    cases h3 : r.1 with
    | none => exact absurd h3 h1
    | some x => simp [Res.attempt]
  | el k ih => intro p s; exact ih h p _
  | elem ref c e ih => intro p s; exact ih h _ _
  | _ => simp [Code.must] at h

/-! ### Calls in callbacks and in the values of dynamic component elements -/

/-- Whether a callback reaches a call of `mount`, `hydrate` or `unmount` outside of a `try` statement. -/
def Code.throws : Code → Bool
  | .seq a b | .wrap a b => a.throws || b.throws
  | .api _ _ tried _ _ _ => !tried
  | _ => false

/-- Whether the rendering of the code reaches such a call, also in an `onDestroy` callback that it registers and in
    a dynamic component element, whose values must then all reach one. -/
def Code.Reaches : Code → Prop
  | .seq a b | .comp a b _ | .wrap a b => a.Reaches ∨ b.Reaches
  | .api _ _ tried _ _ _ => tried = false
  | .render _ tried c _ _ => tried = false ∧ c.Reaches
  | .el k | .elem _ k _ => k.Reaches
  | .dyn _ _ cs _ => ∀ n, (cs n).Reaches
  | .reg h _ fn => h = .onDestroy ∧ fn.throws = true
  | _ => False

/-- A callback that throws is registered. -/
def Nd.Bad : Nd → Prop
  | .seq a b => a.Bad ∨ b.Bad
  | .job j _ => j.fn.throws = true
  | _ => False

/-- A callback that throws will be called at the end of the render. -/
def St.Bad (s : St) : Prop := s.own.Bad ∨ s.cbs.Bad

theorem throws_close (p : Ex) (c : Code) : (c.close p).throws = c.throws := by
  induction c with
  | seq a b iha ihb => simp only [Code.close, Code.throws, iha, ihb]
  | wrap a b iha ihb => simp only [Code.close, Code.throws, iha, ihb]
  | _ => rfl

theorem callback_throws (c : Code) (h : c.throws = true) : ∀ s : St, (callback c s).1 ≠ none := by
  induction c with
  | seq a b iha ihb =>
    intro s
    simp only [Code.throws, Bool.or_eq_true] at h
    exact andThen_must (h.imp (fun h => iha h s) (fun h t => ihb h t))
  | wrap a b iha ihb =>
    intro s
    simp only [Code.throws, Bool.or_eq_true] at h
    exact andThen_must (h.imp (fun h => iha h s) (fun h t => ihb h t))
  | api l f tried c e opt _ => intro s; cases tried <;> simp_all [Code.throws, callback, Res.attempt]
  | _ => simp [Code.throws] at h

theorem calls_bad (n : Nd) (h : n.Bad) : ∀ s : St, (calls n s).1 ≠ none := by
  induction n with
  | seq a b iha ihb =>
    intro s
    simp only [calls]
    rcases h with h | h
    · cases h1 : (calls a s).1 with
      | none => exact absurd h1 (iha h s)
      | some e => simp
    · cases h1 : (calls a s).1 with
      | none => simpa using ihb h _
      | some e => simp
  | job j ts _ => intro s; exact callback_throws j.fn h _
  | _ => exact h.elim

theorem rendered_none {l : Nat} {s : St} {r : Res} (h : r.1 ≠ none ∨ r.2.Bad) : (rendered l s r).1 ≠ none := by
  simp only [rendered]
  cases h1 : r.1 with
  | some e => simp
  | none =>
    have := calls_bad (.seq r.2.cbs r.2.own) ((h.resolve_left (by simp [h1])).symm) (closeT l s r.2)
    simp only [Option.none_or]
    split
    · simp
    · exact absurd (by assumption) this

theorem bad_attempt {r : Res} (h : r.2.Bad) (l : Nat) (t : Bool) : (r.attempt l t).2.Bad := by
  simp only [St.Bad, (attempt_frame r l t).2.1, (attempt_frame r l t).2.2]; exact h

/-- A registered callback stays registered. -/
theorem bad_run (c : Code) : ∀ (p : Ex) (s : St), s.Bad → (run true c p s).2.Bad := by
  have hthen : ∀ {r : Res} {f : St → Res}, r.2.Bad → (∀ t, t.Bad → (f t).2.Bad) → (r.andThen f).2.Bad := by
    intro r f h hf
    rcases r with ⟨_ | e, t⟩
    · exact hf t h
    · exact h
  induction c with
  | seq a b iha ihb => intro p s h; exact hthen (iha p s h) (ihb p)
  | wrap a b iha ihb => intro p s h; exact hthen (iha p s h) (ihb p)
  | comp a b exp iha ihb =>
    intro p s h
    rcases h with h | h
    · exact .inl h
    · exact .inr (hthen (r := run true a p (openI s)) (iha p _ (.inr h)) (ihb p)).symm
  | api l f tried c e opt _ => intro p s h; exact bad_attempt (r := (some unavailable, s)) h l tried
  | render l tried c e opt _ =>
    intro p s h
    refine bad_attempt (r := rendered l s _) ?_ l tried
    have h1 := rendered_frame l s (run true c (.lit ((e.subst p).eval s.vars)) (openT s none opt))
    simp only [St.Bad, h1.2.1, h1.2.2]
    exact h
  | reg k l fn _ => intro p s h; cases k <;> first | exact h | exact h.imp .inl id
  | el k ih => intro p s h; exact ih p { s with out := .nil } h
  | elem ref c e ih => intro p s h; exact ih (e.subst p) { s with out := .nil, ret := none } h
  | dyn l i cs e ih =>
    intro p s h
    simp only [run]
    split
    · exact h
    · exact ih (s.counts i) (e.subst p) { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j }
        (.pick l)) with out := .nil } h
  | _ => intro p s h; exact h

theorem reaches_run (c : Code) (h : c.Reaches) : ∀ (p : Ex) (s : St), (run true c p s).1 ≠ none ∨ (run true c p s).2.Bad := by
  have hthen : ∀ {r : Res} (b : Code) (p : Ex), (r.1 ≠ none ∨ r.2.Bad) ∨ (∀ t, (run true b p t).1 ≠ none ∨ (run true b p t).2.Bad) →
      (r.andThen (run true b p)).1 ≠ none ∨ (r.andThen (run true b p)).2.Bad := by
    intro r b p h
    rcases r with ⟨_ | e, t⟩
    · rcases h with h | h
      · exact .inr (bad_run b p t (h.resolve_left (by simp)))
      · exact h t
    · exact .inl (by simp [Res.andThen])
  induction c with
  | seq a b iha ihb => intro p s; exact hthen b p (h.imp (fun h => iha h p s) (fun h t => ihb h p t))
  | wrap a b iha ihb => intro p s; exact hthen b p (h.imp (fun h => iha h p s) (fun h t => ihb h p t))
  | comp a b exp iha ihb =>
    intro p s
    exact (hthen b p (h.imp (fun h => iha h p (openI s)) (fun h t => ihb h p t))).imp id fun h => .inr h.symm
  | api l f tried c e opt _ => intro p s; simp only [Code.Reaches] at h; subst h; exact .inl (by simp [run, Res.attempt])
  | render l tried c e opt ih =>
    intro p s
    obtain ⟨h1, h2⟩ := h
    subst h1
    have h3 := rendered_none (l := l) (s := s) (ih h2 (.lit ((e.subst p).eval s.vars)) (openT s none opt))
    refine .inl ?_
    simp only [run, ite_true]
    generalize rendered l s _ = r at h3 ⊢
    rcases r with ⟨_ | e, t⟩
    · exact absurd rfl h3
    · simp [Res.attempt]
  | reg k l fn _ =>
    intro p s
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact .inr (.inl (.inr ((throws_close p fn).trans h2)))
  | el k ih => intro p s; exact ih h p { s with out := .nil }
  | elem ref c e ih => intro p s; exact ih h (e.subst p) { s with out := .nil, ret := none }
  | dyn l i cs e ih =>
    intro p s
    have hn : (cs (s.counts i)).nullish = false := by
      have := h (s.counts i)
      cases hc : cs (s.counts i) <;> simp_all [Code.nullish, Code.Reaches]
    simp only [run, hn]
    exact ih (s.counts i) (h _) (e.subst p) { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j }
        (.pick l)) with out := .nil }
  | _ => exact h.elim

/-- **`render` fails with the error whenever its execution reaches such a call** (component.mount.server): in a
    script, a wrapper function, a nested render, the component of a static or dynamic component element at any
    depth, or an `onDestroy` callback of any of these instances, unless a `try` statement catches it. -/
theorem render_fails (l : Nat) (c : Code) (h : c.Reaches) (e : Ex) (opt : Option (List (SvelteRender.Pkg15Components06.Lit ×
    SvelteRender.Pkg15Components06.Lit))) (s : St) :
    (renderOf l c e opt s).1 = some "lifecycle_function_unavailable" := by
  have h1 := (reaches_run (.render l false c e opt) ⟨rfl, h⟩ (.lit 0) s.alone)
  have h2 : (run true (.render l false c e opt) (.lit 0) s.alone).1 ≠ none := by
    refine h1.resolve_right ?_
    have h3 := rendered_frame l s.alone (run true c (.lit ((e.subst (.lit 0)).eval s.alone.vars)) (openT s.alone none opt))
    have h4 := attempt_frame (rendered l s.alone (run true c (.lit ((e.subst (.lit 0)).eval s.alone.vars)) (openT s.alone none opt))) l false
    simp only [run, ite_true, St.Bad, h4.2.1, h4.2.2, h3.2.1, h3.2.2]
    rintro (h | h) <;> exact h
  cases h5 : (run true (.render l false c e opt) (.lit 0) s.alone).1 with
  | none => exact absurd h5 h2
  | some x => exact h5.trans (congrArg some (server_error _ _ _ x h5))

/-- No call of `mount` or `hydrate` has returned a root. -/
def NoRet (log : List Ev) : Prop := ∀ l v, Ev.ret l v ∉ log

theorem noRet_snoc {log : List Ev} (h : NoRet log) (e : Ev) (he : ∀ l v, e ≠ .ret l v) : NoRet (log ++ [e]) := by
  intro l v hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h l v hm
  · exact he l v (List.mem_singleton.mp hm).symm

theorem noRet_andThen {r : Res} {f : St → Res} (h : NoRet r.2.log) (hf : ∀ s, NoRet s.log → NoRet (f s).2.log) :
    NoRet (r.andThen f).2.log := by
  rcases r with ⟨_ | e, s⟩
  · exact hf s h
  · exact h

theorem noRet_attempt {r : Res} (h : NoRet r.2.log) (l : Nat) (t : Bool) : NoRet (r.attempt l t).2.log := by
  rcases r with ⟨_ | e, s⟩ <;> cases t <;> first | exact h | exact noRet_snoc h _ (by simp)

theorem noRet_callback (c : Code) : ∀ s : St, NoRet s.log → NoRet (callback c s).2.log := by
  induction c with
  | seq a b iha ihb => intro s h; exact noRet_andThen (iha s h) ihb
  | wrap a b iha ihb => intro s h; exact noRet_andThen (iha s h) ihb
  | api l f tried c e opt _ => intro s h; exact noRet_attempt (r := (some unavailable, s)) h l tried
  | say l e => intro s h; exact noRet_snoc h _ (by simp)
  | get l k => intro s h; exact noRet_snoc h _ (by simp)
  | all l => intro s h; exact noRet_snoc h _ (by simp)
  | _ => intro s h; exact h

theorem noRet_calls (n : Nd) : ∀ s : St, NoRet s.log → NoRet (calls n s).2.log := by
  induction n with
  | seq a b iha ihb => intro s h; exact ihb _ (iha s h)
  | job j ts _ => intro s h; exact noRet_callback _ _ (noRet_snoc h _ (by simp))
  | _ => intro s h; exact h

theorem noRet_run (c : Code) : ∀ (p : Ex) (s : St), NoRet s.log → NoRet (run true c p s).2.log := by
  induction c with
  | seq a b iha ihb => intro p s h; exact noRet_andThen (iha p s h) (ihb p)
  | wrap a b iha ihb => intro p s h; exact noRet_andThen (iha p s h) (ihb p)
  | comp a b exp iha ihb => intro p s h; exact noRet_andThen (iha p (openI s) h) (ihb p)
  | api l f tried c e opt _ => intro p s h; exact noRet_attempt (r := (some unavailable, s)) h l tried
  | say l e => intro p s h; exact noRet_snoc h _ (by simp)
  | get l k => intro p s h; exact noRet_snoc h _ (by simp)
  | all l => intro p s h; exact noRet_snoc h _ (by simp)
  | render l tried c e opt ih =>
    intro p s h
    refine noRet_attempt (r := rendered l s _) ?_ l tried
    have h1 := ih (.lit ((e.subst p).eval s.vars)) (openT s none opt) h
    generalize run true c _ _ = r at h1 ⊢
    have h2 := noRet_calls (.seq r.2.cbs r.2.own) (closeT l s r.2) h1
    simp only [rendered]
    cases r.1.or (calls (.seq r.2.cbs r.2.own) (closeT l s r.2)).1
    · exact noRet_snoc h2 _ (by simp)
    · exact h2
  | reg k l fn _ => intro p s h; cases k <;> exact h
  | el k ih => intro p s h; exact ih p { s with out := .nil } h
  | elem ref c e ih => intro p s h; exact ih (e.subst p) { s with out := .nil, ret := none } h
  | dyn l i cs e ih =>
    intro p s h
    have h1 : NoRet (s.log ++ [.pick l]) := noRet_snoc h _ (by simp)
    simp only [run]
    split
    · exact h1
    · exact ih (s.counts i) (e.subst p) { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j }
        (.pick l)) with out := .nil } h1
  | _ => intro p s h; exact h

/-- **No call of `mount` or `hydrate` returns during server rendering** (component.mount.server): the log of a
    render, with its nested renders and callbacks, has no root that such a call has returned. -/
theorem server_api_never_returns (l : Nat) (c : Code) (e : Ex) (opt : Option (List (SvelteRender.Pkg15Components06.Lit ×
    SvelteRender.Pkg15Components06.Lit))) (s : St) : ∀ l' v, Ev.ret l' v ∉ (renderOf l c e opt s).2 :=
  noRet_run (.render l false c e opt) (.lit 0) s.alone (by simp [NoRet, St.alone])

/-! ## `onMount` -/

/-- Every callback in the nodes satisfies `q`. -/
def Nd.All (q : Job → Prop) : Nd → Prop
  | .seq a b => a.All q ∧ b.All q
  | .el k | .comp _ _ k | .slot _ k | .tree _ _ _ k => k.All q
  | .job j ts => q j ∧ ts.All q
  | _ => True

/-- What is true of the state of a server rendering: only `onDestroy` callbacks are registered, and only those
    have been called. -/
structure Quiet (s : St) : Prop where
  own : s.own.All (·.h = .onDestroy)
  cbs : s.cbs.All (·.h = .onDestroy)
  log : ∀ h l, Ev.called h l ∈ s.log → h = .onDestroy

theorem quiet_emit {s : St} (h : Quiet s) (e : Ev) (he : ∀ k l, e = .called k l → k = .onDestroy) :
    Quiet (s.emit e) := by
  refine ⟨h.own, h.cbs, fun k l hm => ?_⟩
  simp only [St.emit, List.mem_append, List.mem_singleton] at hm
  exact hm.elim (h.log k l) (fun hm => he k l hm.symm)

theorem quiet_andThen {r : Res} {f : St → Res} (h : Quiet r.2) (hf : ∀ s, Quiet s → Quiet (f s).2) :
    Quiet (r.andThen f).2 := by
  rcases r with ⟨_ | e, s⟩
  · exact hf s h
  · exact h

theorem quiet_attempt {r : Res} (h : Quiet r.2) (l : Nat) (t : Bool) : Quiet (r.attempt l t).2 := by
  rcases r with ⟨_ | e, s⟩ <;> cases t <;> first | exact h | exact quiet_emit h _ (by simp)

theorem quiet_look {s : St} (h : Quiet s) (l : Nat) (k : SvelteRender.Pkg15Components06.Lit) : Quiet (look s l k) := by
  have h1 : Quiet { s with x := ((s.x.has k.val).1.get k.val).1 } := ⟨h.own, h.cbs, h.log⟩
  exact quiet_emit h1 (.got l k (s.x.has k.val).2 ((s.x.has k.val).1.get k.val).2) (by rintro k l ⟨⟩)

theorem quiet_lookAll {s : St} (h : Quiet s) (l : Nat) : Quiet (lookAll s l) := by
  have h1 : Quiet { s with x := s.x.all.1 } := ⟨h.own, h.cbs, h.log⟩
  exact quiet_emit h1 (.all l s.x.all.2) (by rintro k l ⟨⟩)

theorem quiet_callback (c : Code) : ∀ s : St, Quiet s → Quiet (callback c s).2 := by
  induction c with
  | seq a b iha ihb => intro s h; exact quiet_andThen (iha s h) ihb
  | wrap a b iha ihb => intro s h; exact quiet_andThen (iha s h) ihb
  | api l f tried c e opt _ => intro s h; exact quiet_attempt (r := (some unavailable, s)) h l tried
  | say l e => intro s h; exact quiet_emit h _ (by simp)
  | get l k => intro s h; exact quiet_look h l k
  | all l => intro s h; exact quiet_lookAll h l
  | _ => intro s h; exact h

theorem quiet_calls (n : Nd) (hn : n.All (·.h = .onDestroy)) : ∀ s : St, Quiet s → Quiet (calls n s).2 := by
  induction n with
  | seq a b iha ihb => intro s h; exact ihb hn.2 _ (iha hn.1 s h)
  | job j ts _ =>
    intro s h
    exact quiet_callback _ _ (quiet_emit h _ (by rintro k l ⟨⟩; exact hn.1))
  | _ => intro s h; exact h

theorem quiet_run (c : Code) : ∀ (p : Ex) (s : St), Quiet s → Quiet (run true c p s).2 := by
  induction c with
  | seq a b iha ihb => intro p s h; exact quiet_andThen (iha p s h) (ihb p)
  | say l e => intro p s h; exact quiet_emit h _ (by simp)
  | get l k => intro p s h; exact quiet_look h l k
  | all l => intro p s h; exact quiet_lookAll h l
  | set k v => intro p s h; exact ⟨h.own, h.cbs, h.log⟩
  | api l f tried c e opt _ => intro p s h; exact quiet_attempt (r := (some unavailable, s)) h l tried
  | render l tried c e opt ih =>
    intro p s h
    refine quiet_attempt (r := rendered l s _) ?_ l tried
    have h1 := ih (.lit ((e.subst p).eval s.vars)) (openT s none opt) ⟨trivial, trivial, h.log⟩
    generalize run true c _ _ = r at h1 ⊢
    have h2 := quiet_calls (.seq r.2.cbs r.2.own) ⟨h1.cbs, h1.own⟩ (closeT l s r.2) ⟨h.own, h.cbs, h1.log⟩
    simp only [rendered]
    cases r.1.or (calls (.seq r.2.cbs r.2.own) (closeT l s r.2)).1
    · exact quiet_emit h2 _ (by simp)
    · exact h2
  | reg k l fn _ =>
    intro p s h
    cases k
    · exact h
    · exact ⟨⟨h.own, rfl, trivial⟩, h.cbs, h.log⟩
    · exact h
  | el k ih => intro p s h; have := ih p { s with out := .nil } ⟨h.own, h.cbs, h.log⟩; exact ⟨this.own, this.cbs, this.log⟩
  | elem ref c e ih =>
    intro p s h
    have := ih (e.subst p) { s with out := .nil, ret := none } ⟨h.own, h.cbs, h.log⟩
    exact ⟨this.own, this.cbs, this.log⟩
  | dyn l i cs e ih =>
    intro p s h
    have h0 : Quiet (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j } (.pick l)) :=
      quiet_emit (s := { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j })
        ⟨h.own, h.cbs, h.log⟩ (.pick l) (by rintro k l ⟨⟩)
    simp only [run]
    split
    · exact ⟨h0.own, h0.cbs, h0.log⟩
    · have := ih (s.counts i) (e.subst p) { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j }
        (.pick l)) with out := .nil } ⟨h0.own, h0.cbs, h0.log⟩
      exact ⟨this.own, this.cbs, this.log⟩
  | comp a b exp iha ihb =>
    intro p s h
    have h1 := quiet_andThen (iha p (openI s) ⟨trivial, h.cbs, h.log⟩) (ihb p)
    exact ⟨h.own, ⟨h1.cbs, h1.own⟩, h1.log⟩
  | wrap a b iha ihb => intro p s h; exact quiet_andThen (iha p s h) (ihb p)
  | _ => intro p s h; exact ⟨h.own, h.cbs, h.log⟩

/-- **No `onMount` callback is called during server rendering** (lifecycle.onmount.server): for every program,
    props, option and state (any component context, state variables and callbacks around the call), every
    callback that a render calls, until its last `onDestroy` callback has returned, is an `onDestroy`
    callback. This includes instances of static and dynamic component elements, wrapped components and nested
    renders. -/
theorem onMount_never_called (l : Nat) (c : Code) (e : Ex) (opt : Option (List (SvelteRender.Pkg15Components06.Lit ×
    SvelteRender.Pkg15Components06.Lit))) (s : St) :
    ∀ h l', Ev.called h l' ∈ (renderOf l c e opt s).2 → h = .onDestroy :=
  (quiet_run (.render l false c e opt) (.lit 0) s.alone ⟨trivial, trivial, by simp [St.alone]⟩).log

/-- The program without its calls of `onMount`. -/
def Code.strip : Code → Code
  | .seq a b => .seq a.strip b.strip
  | .reg h l fn => if h = .onMount then .skip else .reg h l fn
  | .render l t c e opt => .render l t c.strip e opt
  | .el k => .el k.strip
  | .elem ref c e => .elem ref c.strip e
  | .dyn l i cs e => .dyn l i (fun n => (cs n).strip) e
  | .comp a b exp => .comp a.strip b.strip exp
  | .wrap w c => .wrap w.strip c.strip
  | c => c

theorem strip_nullish (c : Code) : c.strip.nullish = c.nullish := by
  cases c with
  | reg h l fn => cases h <;> simp [Code.strip, Code.nullish]
  | _ => rfl

/-- **`onMount` does nothing during server rendering** (lifecycle.onmount.server): a program and the program
    without its `onMount` calls do the same, in every state: the output, the callbacks that are registered, the
    log and the exception. -/
theorem onMount_does_nothing (c : Code) : ∀ (p : Ex) (s : St), run true c.strip p s = run true c p s := by
  induction c with
  | seq a b iha ihb => intro p s; simp only [Code.strip, run, iha]; congr 1; funext t; exact ihb p t
  | reg h l fn _ => intro p s; cases h <;> simp [Code.strip, run]
  | render l t c e opt ih => intro p s; simp only [Code.strip, run, ih]
  | el k ih => intro p s; simp only [Code.strip, run, ih]
  | elem ref c e ih => intro p s; simp only [Code.strip, run, ih]
  | dyn l i cs e ih => intro p s; simp only [Code.strip, run, ih, strip_nullish]
  | comp a b exp iha ihb =>
    intro p s
    have : run true b.strip p = run true b p := funext (ihb p)
    simp only [Code.strip, run, iha, this]
  | wrap a b iha ihb =>
    intro p s
    have : run true b.strip p = run true b p := funext (ihb p)
    simp only [Code.strip, run, iha, this]
  | _ => intro p s; rfl

/-- The same for `render` (lifecycle.onmount.server). -/
theorem render_strip (l : Nat) (c : Code) (e : Ex) (opt : Option (List (SvelteRender.Pkg15Components06.Lit ×
    SvelteRender.Pkg15Components06.Lit))) (s : St) : renderOf l c.strip e opt s = renderOf l c e opt s := by
  simp only [renderOf]
  exact congrArg (fun r : Res => (r.1, r.2.log)) (onMount_does_nothing (.render l false c e opt) _ _)

/-! ## Dynamic component elements -/

/-- The number of renderings of dynamic component elements with the label `l`, in the output and in the trees that
    its code has rendered. -/
def Nd.slots (l : Nat) : Nd → Nat
  | .seq a b => a.slots l + b.slots l
  | .el k | .comp _ _ k | .tree _ _ _ k => k.slots l
  | .slot l' k => (if l' = l then 1 else 0) + k.slots l
  | .job _ ts => ts.slots l
  | _ => 0

/-- Whether the entry is an evaluation of the component name expression with the label `l`. -/
def Ev.isPick (l : Nat) : Ev → Bool
  | .pick l' => l' == l
  | _ => false

/-- The number of evaluations of the component name expression with the label `l`. -/
def evals (l : Nat) (log : List Ev) : Nat := log.countP (Ev.isPick l)

/-- `t` comes after `s`, and as many evaluations are new in the log as dynamic component elements in the output. -/
structure Once (l : Nat) (s t : St) : Prop where
  own : s.own.slots l = 0 → t.own.slots l = 0
  eq : evals l t.log + s.out.slots l = evals l s.log + t.out.slots l

theorem Once.refl (l : Nat) (s : St) : Once l s s := ⟨id, rfl⟩

theorem Once.trans {l : Nat} {s t u : St} (h : Once l s t) (h' : Once l t u) : Once l s u :=
  ⟨h'.own ∘ h.own, by have := h.eq; have := h'.eq; omega⟩

theorem evals_append (l : Nat) (a b : List Ev) : evals l (a ++ b) = evals l a + evals l b := List.countP_append

theorem evals_one (l : Nat) (e : Ev) : evals l [e] = if e.isPick l then 1 else 0 := by
  simp [evals, List.countP_cons]

theorem once_emit (l : Nat) (s : St) (e : Ev) (he : e.isPick l = false) : Once l s (s.emit e) :=
  ⟨id, by simp [St.emit, evals_append, evals_one, he]⟩

theorem once_look (l : Nat) (s : St) (l' : Nat) (k : SvelteRender.Pkg15Components06.Lit) : Once l s (look s l' k) :=
  ⟨id, by simp [look, St.emit, evals_append, evals_one, Ev.isPick]⟩

theorem once_lookAll (l : Nat) (s : St) (l' : Nat) : Once l s (lookAll s l') :=
  ⟨id, by simp [lookAll, St.emit, evals_append, evals_one, Ev.isPick]⟩

theorem once_andThen {l : Nat} {s : St} {r : Res} {f : St → Res} (h : Once l s r.2) (hf : ∀ t, Once l t (f t).2) :
    Once l s (r.andThen f).2 := by
  rcases r with ⟨_ | e, t⟩
  · exact h.trans (hf t)
  · exact h

theorem once_attempt {l : Nat} {s : St} {r : Res} (h : Once l s r.2) (l' : Nat) (t : Bool) :
    Once l s (r.attempt l' t).2 := by
  rcases r with ⟨_ | e, u⟩ <;> cases t <;> first | exact h | exact h.trans (once_emit l _ _ rfl)

theorem evals_callback (l : Nat) (c : Code) : ∀ s : St, evals l (callback c s).2.log = evals l s.log := by
  induction c with
  | seq a b iha ihb =>
    intro s
    have ha := iha s
    simp only [callback]
    rcases h : callback a s with ⟨_ | e, t⟩
    · rw [h] at ha; exact (ihb t).trans ha
    · rw [h] at ha; exact ha
  | wrap a b iha ihb =>
    intro s
    have ha := iha s
    simp only [callback]
    rcases h : callback a s with ⟨_ | e, t⟩
    · rw [h] at ha; exact (ihb t).trans ha
    · rw [h] at ha; exact ha
  | api l' f tried c e opt _ =>
    intro s
    cases tried <;> simp [callback, Res.attempt, St.emit, evals_append, evals_one, Ev.isPick]
  | _ => intro s; simp [callback, look, lookAll, St.emit, evals_append, evals_one, Ev.isPick]

theorem evals_calls (l : Nat) (n : Nd) : ∀ s : St, evals l (calls n s).2.log = evals l s.log := by
  induction n with
  | seq a b iha ihb => intro s; exact (ihb _).trans (iha s)
  | job j ts _ =>
    intro s
    refine (evals_callback l _ _).trans ?_
    simp [St.emit, evals_append, evals_one, Ev.isPick]
  | _ => intro s; rfl

/-- **The component name expression is evaluated once for each rendering of its element**
    (component.dynamic.server): for every program, in every state, the number of evaluations of the
    expression of an element in the log grows as the number of renderings of the element in the output,
    also when the rendering throws, and in nested renders. It holds on the client too. -/
theorem name_evaluated_once (srv : Bool) (l : Nat) (c : Code) : ∀ (p : Ex) (s : St),
    Once l s (run srv c p s).2 := by
  induction c with
  | seq a b iha ihb => intro p s; exact once_andThen (iha p s) (ihb p)
  | say l' e => intro p s; exact once_emit l s _ rfl
  | get l' k => intro p s; exact once_look l s l' k
  | all l' => intro p s; exact once_lookAll l s l'
  | set k v => intro p s; exact ⟨id, rfl⟩
  | api l' f tried c e opt ih =>
    intro p s
    cases srv
    · have H : Once l s (mounted l' s (run false c (.lit ((e.subst p).eval s.vars)) (openT s s.x.cur opt))).2 := by
        have h1 := ih (.lit ((e.subst p).eval s.vars)) (openT s s.x.cur opt)
        generalize run false c _ _ = r at h1 ⊢
        have h2 := h1.own rfl
        have h3 := h1.eq
        refine ⟨id, ?_⟩
        simp [mounted, closeT, St.emit, evals_append, evals_one, Ev.isPick, Nd.slots, openT] at h3 ⊢
        omega
      cases f
      · exact H
      · exact H
      · exact Once.refl l s
    · exact once_attempt (r := (some unavailable, s)) (Once.refl l s) l' tried
  | render l' tried c e opt ih =>
    intro p s
    cases srv
    · exact Once.refl l s
    · refine once_attempt (r := rendered l' s _) ?_ l' tried
      have h1 := ih (.lit ((e.subst p).eval s.vars)) (openT s none opt)
      generalize run true c _ _ = r at h1 ⊢
      have h2 := h1.own rfl
      have h3 := h1.eq
      have h4 := rendered_frame l' s r
      refine ⟨fun h => by rw [h4.2.1]; exact h, ?_⟩
      have h5 : evals l (rendered l' s r).2.log = evals l r.2.log := by
        have := evals_calls l (.seq r.2.cbs r.2.own) (closeT l' s r.2)
        simp only [rendered]
        cases r.1.or (calls (.seq r.2.cbs r.2.own) (closeT l' s r.2)).1
        · simpa [St.emit, evals_append, evals_one, Ev.isPick, closeT] using this
        · exact this
      rw [h5, h4.1]
      simp [closeT, Nd.slots, openT] at h3 ⊢
      omega
  | reg h l' fn _ =>
    intro p s
    simp only [run]
    split
    · exact Once.refl l s
    · exact ⟨fun h => by simp [Nd.slots, h], rfl⟩
  | text n => intro p s; exact ⟨id, by simp [run, St.push, Nd.slots]⟩
  | live e => intro p s; exact ⟨id, by simp [run, St.push, Nd.slots]⟩
  | el k ih =>
    intro p s
    have h := ih p { s with out := .nil }
    refine ⟨h.own, ?_⟩
    have := h.eq
    simp [run, Nd.slots] at this ⊢
    omega
  | elem ref c e ih =>
    intro p s
    have h := ih (e.subst p) { s with out := .nil, ret := none }
    refine ⟨h.own, ?_⟩
    have := h.eq
    simp [run, Nd.slots] at this ⊢
    omega
  | dyn l' i cs e ih =>
    intro p s
    simp only [run]
    split
    · refine ⟨id, ?_⟩
      simp [St.push, St.emit, Nd.slots, evals_append, evals_one, Ev.isPick]
      split <;> omega
    · have h := ih (s.counts i) (e.subst p) { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j }
        (.pick l')) with out := .nil }
      refine ⟨h.own, ?_⟩
      have := h.eq
      simp [St.emit, Nd.slots, evals_append, evals_one, Ev.isPick] at this ⊢
      omega
  | comp a b exp iha ihb =>
    intro p s
    have h := once_andThen (iha p (openI s)) (ihb p)
    refine ⟨id, ?_⟩
    have h1 := h.own rfl
    have h2 := h.eq
    simp [run, closeI, Nd.slots, openI] at h1 h2 ⊢
    omega
  | wrap a b iha ihb => intro p s; exact once_andThen (iha p s) (ihb p)
  | _ => intro p s; exact Once.refl l s

/-- **One rendering of a dynamic component element on the server** (component.dynamic.server), in any state `s`:
    the expression is evaluated, which logs `l` and advances the counter that its next value depends on by one
    (state `t`), and nothing is evaluated or logged before that. If the value is undefined or null, that is all
    that happens, and the HTML is the HTML so far. Otherwise the component is called once, with this value and
    in the state `t`, and its HTML follows the HTML so far. -/
theorem dynamic_server (l i : Nat) (cs : Nat → Code) (e p : Ex) (s : St) :
    let t : St := { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j, log := s.log ++ [.pick l] }
    let r := run true (.dyn l i cs e) p s
    ((cs (s.counts i)).nullish = true → r = (none, { t with out := .seq s.out (.slot l .nil) }) ∧
      r.2.out.html s.vars = s.out.html s.vars) ∧
    ((cs (s.counts i)).nullish = false →
      let q := run true (cs (s.counts i)) (e.subst p) { t with out := .nil }
      r.1 = q.1 ∧ r.2.log = q.2.log ∧ r.2.counts = q.2.counts ∧ r.2.cbs = q.2.cbs ∧
        ∀ vs, r.2.out.html vs = s.out.html vs ++ q.2.out.html vs) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [run, h, St.push, St.emit, Nd.html]
  · simp [run, h, St.emit, Nd.html]

end SvelteSSR.Pkg15Components11
