/-
  Annex D.9 (SvelteAsync), work package 92-annex-c-diagnostics-06: the theorems about async mode
  (diag.experimental_async_required.fork, diag.experimental_async_required.hydratable;
  sec-diagnostics-async-required).

  `Ok` describes the traces in which every gated call that is made before the runtime is in async mode is
  followed at once by its error, and this error occurs nowhere else. `run_seg` proves, by induction on the
  code, that a run of any program adds such a trace. The statements of the requirements follow from it:
  `fork_requires_async`, `hydratable_requires_async`, `required_only_then`, `asyncMode_iff`.
-/
import SvelteAsync.Pkg92AnnexCDiagnostics06

namespace SvelteAsync.Pkg92AnnexCDiagnostics06

open SvelteAsync.Full.Pkg08Async05 (World)
open SvelteSSR.Hydratable (Table)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V] {R : Type}

/-- Whether async mode gates the function in this runtime (sec-diagnostics-async-required): `fork` in the
  client runtime, `hydratable` in both. -/
def Gated (side : Side) : Api → Prop
  | .fork => side = .client
  | .hydratable _ => True

/-- The traces that a runtime allows that is in async mode (`true`) or not when they start. -/
inductive Ok (side : Side) : Bool → List (Ev V) → Prop where
  | nil {a} : Ok side a []
  | refused {c api r t} : Gated side api → Ok side false t →
      Ok side false (.call c api r :: .raised c .asyncRequired :: t)
  | allowed {a c api r t} : (Gated side api → a = true) → Ok side a t → Ok side a (.call c api r :: t)
  | load {a b t} : Ok side (a || b) t → Ok side a (.load b :: t)
  | other {a e t} : (∀ b, e ≠ .load b) → (∀ c api r, e ≠ .call c api r) → (∀ c, e ≠ .raised c .asyncRequired) →
      Ok side a t → Ok side a (e :: t)

/-- Whether a trace loads code that was compiled with `experimental.async`. -/
def loads (t : List (Ev V)) : Bool := t.any (fun e => decide (e = .load true))

theorem loads_append (s t : List (Ev V)) : loads (s ++ t) = (loads s || loads t) := List.any_append

theorem loads_cons (e : Ev V) (t : List (Ev V)) : loads (e :: t) = (decide (e = .load true) || loads t) := List.any_cons

theorem loads_iff (t : List (Ev V)) : loads t = true ↔ .load true ∈ t := by simp [loads]

theorem Ok.append {side : Side} {a : Bool} {s t : List (Ev V)} (hs : Ok side a s) :
    Ok side (a || loads s) t → Ok side a (s ++ t) := by
  induction hs with
  | nil => intro h; simpa [loads] using h
  | refused hg _ ih => intro h; exact .refused hg (ih (by simpa [loads_cons] using h))
  | allowed hg _ ih => intro h; exact .allowed hg (ih (by simpa [loads_cons] using h))
  | @load a b t _ ih =>
    intro h
    refine .load (ih ?_)
    cases b <;> simpa [loads_cons, Bool.or_assoc] using h
  | @other a e t h1 h2 h3 _ ih =>
    intro h
    exact .other h1 h2 h3 (ih (by simpa [loads_cons, h1 true] using h))

/-- A gated call that is made before the runtime is in async mode is followed by its error. -/
theorem Ok.call_raised {side : Side} {a : Bool} {T : List (Ev V)} (h : Ok side a T) :
    ∀ {pre post c api r}, T = pre ++ .call c api r :: post → Gated side api → (a || loads pre) = false →
      ∃ post', post = .raised c .asyncRequired :: post' := by
  induction h with
  | nil => intro pre post c api r e; simp at e
  | @refused c0 api0 r0 t hg _ ih =>
    intro pre post c api r e g l
    match pre with
    | [] => simp only [List.nil_append, List.cons.injEq, Ev.call.injEq] at e; exact ⟨t, by rw [← e.2, e.1.1]⟩
    | [x] => simp at e
    | x :: y :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih e.2.2 g (by simp [loads_cons] at l ⊢; exact l.2.2)
  | @allowed a c0 api0 r0 t hg _ ih =>
    intro pre post c api r e g l
    match pre with
    | [] =>
      simp only [List.nil_append, List.cons.injEq, Ev.call.injEq] at e
      rw [hg (e.1.2.1 ▸ g)] at l; simp at l
    | x :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih e.2 g (by simp [loads_cons] at l ⊢; exact ⟨l.1, l.2.2⟩)
  | @load a b t _ ih =>
    intro pre post c api r e g l
    match pre with
    | [] => simp at e
    | x :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      refine ih e.2 g ?_
      rw [← e.1] at l
      cases b <;> simp_all [loads_cons]
  | @other a e0 t h1 h2 h3 _ ih =>
    intro pre post c api r e g l
    match pre with
    | [] => simp only [List.nil_append, List.cons.injEq] at e; exact absurd e.1 (h2 _ _ _)
    | x :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih e.2 g (by simp [loads_cons] at l ⊢; exact ⟨l.1, l.2.2⟩)

/-- The error follows a gated call that is made before the runtime is in async mode. -/
theorem Ok.raised_call {side : Side} {a : Bool} {T : List (Ev V)} (h : Ok side a T) :
    ∀ {pre post c}, T = pre ++ .raised c .asyncRequired :: post →
      ∃ pre' api r, pre = pre' ++ [.call c api r] ∧ Gated side api ∧ (a || loads pre') = false := by
  induction h with
  | nil => intro pre post c e; simp at e
  | @refused c0 api0 r0 t hg _ ih =>
    intro pre post c e
    match pre with
    | [] => simp at e
    | [x] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Ev.raised.injEq, and_true] at e
      exact ⟨[], api0, r0, by rw [← e.1, e.2.1]; rfl, hg, rfl⟩
    | x :: y :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨p, api, r, h1, h2, h3⟩ := ih e.2.2
      refine ⟨x :: y :: p, api, r, by rw [h1]; rfl, h2, ?_⟩
      rw [← e.1, ← e.2.1]; simpa [loads_cons] using h3
  | @allowed a c0 api0 r0 t hg _ ih =>
    intro pre post c e
    match pre with
    | [] => simp at e
    | x :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨p, api, r, h1, h2, h3⟩ := ih e.2
      exact ⟨x :: p, api, r, by rw [h1]; rfl, h2, by rw [← e.1]; simpa [loads_cons] using h3⟩
  | @load a b t _ ih =>
    intro pre post c e
    match pre with
    | [] => simp at e
    | x :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨p, api, r, h1, h2, h3⟩ := ih e.2
      refine ⟨x :: p, api, r, by rw [h1]; rfl, h2, ?_⟩
      rw [← e.1]
      simp only [Bool.or_eq_false_iff] at h3
      simp [loads_cons, h3]
  | @other a e0 t h1 h2 h3 _ ih =>
    intro pre post c e
    match pre with
    | [] => simp only [List.nil_append, List.cons.injEq] at e; exact absurd e.1 (h3 _)
    | x :: pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨p, api, r, h4, h5, h6⟩ := ih e.2
      exact ⟨x :: p, api, r, by rw [h4]; rfl, h5, by rw [← e.1]; simpa [loads_cons, h1 true] using h6⟩

/-- What a run adds to an instance: a trace that `Ok` allows, after which the runtime is in async mode if it
  was before or if the trace loads async code; the calls in it have new numbers, and no call that raised the
  error has called its function. -/
structure Seg (side : Side) (s s' : St V R) : Prop where
  ex : ∃ t, s'.trace = s.trace ++ t ∧ Ok side s.asyncMode t ∧ s'.asyncMode = (s.asyncMode || loads t) ∧
    (∀ c, (.enter c ∈ t ∨ .raised c .asyncRequired ∈ t) → s.next ≤ c ∧ c < s'.next) ∧
    ∀ c, .raised c .asyncRequired ∈ t → .enter c ∉ t
  le : s.next ≤ s'.next

theorem Seg.trans {side : Side} {s1 s2 s3 : St V R} (h : Seg side s1 s2) (h' : Seg side s2 s3) : Seg side s1 s3 := by
  obtain ⟨⟨t, a1, a2, a3, a4, a5⟩, l⟩ := h
  obtain ⟨⟨u, b1, b2, b3, b4, b5⟩, l'⟩ := h'
  refine ⟨⟨t ++ u, by rw [b1, a1, List.append_assoc], a2.append (a3 ▸ b2), by rw [b3, a3, loads_append, Bool.or_assoc], ?_, ?_⟩, Nat.le_trans l l'⟩
  · intro c hc
    simp only [List.mem_append] at hc
    have : (.enter c ∈ t ∨ .raised c .asyncRequired ∈ t) ∨ (.enter c ∈ u ∨ .raised c .asyncRequired ∈ u) := by
      rcases hc with (h | h) | (h | h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    rcases this with h | h
    · have := a4 c h; omega
    · have := b4 c h; omega
  · intro c hc he
    simp only [List.mem_append] at hc he
    rcases hc with hc | hc <;> rcases he with he | he
    · exact a5 c hc he
    · have := a4 c (.inr hc); have := b4 c (.inl he); omega
    · have := b4 c (.inr hc); have := a4 c (.inl he); omega
    · exact b5 c hc he

/-- A step that records nothing. -/
theorem Seg.quiet {side : Side} {s s' : St V R} (h1 : s'.trace = s.trace) (h2 : s'.asyncMode = s.asyncMode)
    (h3 : s'.next = s.next) : Seg side s s' :=
  ⟨⟨[], by simp [h1], .nil, by simp [h2, loads], by simp, by simp⟩, by omega⟩

/-- A step that records one event that is not a load, a call, the entry of a function or the error. -/
theorem Seg.event {side : Side} {s s' : St V R} (e : Ev V) (h1 : s'.trace = s.trace ++ [e])
    (h2 : s'.asyncMode = s.asyncMode) (h3 : s'.next = s.next) (h4 : ∀ b, e ≠ .load b) (h5 : ∀ c api r, e ≠ .call c api r)
    (h6 : ∀ c, e ≠ .raised c .asyncRequired) (h7 : ∀ c, e ≠ .enter c) : Seg side s s' := by
  refine ⟨⟨[e], h1, .other h4 h5 h6 .nil, by simp [h2, loads, h4], ?_, ?_⟩, by omega⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rcases hc with hc | hc
    · exact absurd hc.symm (h7 c)
    · exact absurd hc.symm (h6 c)
  · intro c hc
    exact absurd (List.mem_singleton.1 hc).symm (h6 c)

theorem Seg.load {side : Side} (s : St V R) (b : Bool) : Seg side s (s.load b) :=
  ⟨⟨[.load b], rfl, .load .nil, by cases b <;> simp [St.load, St.emit, loads], by simp, by simp⟩, Nat.le_refl _⟩

/-- A call that throws: with the error of async mode only when the runtime is not in async mode. -/
theorem Seg.refuse {side : Side} (s : St V R) (api : Api) (env : Env) (e : Err V)
    (h : if e = .asyncRequired then Gated side api ∧ s.asyncMode = false else Gated side api → s.asyncMode = true) :
    Seg side s (s.refuse api env e) := by
  refine ⟨⟨[.call s.next api env.rendering, .raised s.next e], rfl, ?_, by simp [St.refuse, St.emit, loads], ?_, by simp⟩, Nat.le_succ _⟩
  · split at h
    · rename_i he; rw [he, h.2]; exact .refused h.1 .nil
    · rename_i he
      exact .allowed h (.other (by simp) (by simp) (fun c hc => he (by injection hc)) .nil)
  · intro c hc
    simp at hc
    show _ ∧ c < s.next + 1
    omega

theorem Seg.answer {side : Side} (s : St V R) (api : Api) (env : Env) (h : s.asyncMode = true) :
    Seg side s (s.answer api env) :=
  ⟨⟨[.call s.next api env.rendering, .returned s.next], rfl, .allowed (fun _ => h) (.other (by simp) (by simp) (by simp) .nil),
    by simp [St.answer, St.emit, loads], by simp, by simp⟩, Nat.le_succ _⟩

/-- A call that calls its function: the runtime is in async mode, unless async mode does not gate the
  call. -/
theorem Seg.start {side : Side} (s : St V R) (api : Api) (env : Env) (ws : List String)
    (h : Gated side api → s.asyncMode = true) : Seg side s (s.start api env ws) := by
  refine ⟨⟨_, rfl, .allowed h ?_, ?_, ?_, ?_⟩, Nat.le_succ _⟩
  · induction ws with
    | nil => exact .other (by simp) (by simp) (by simp) .nil
    | cons w ws ih => exact .other (by simp) (by simp) (by simp) ih
  · simp [St.start, St.emit, loads]
  · intro c hc
    simp at hc
    show _ ∧ c < s.next + 1
    omega
  · intro c hc
    simp at hc

theorem forkGate_refuse {C : Cfg V R} {env : Env} {s : St V R} {e : Err V} (h : forkGate C env s = some e) :
    if e = .asyncRequired then Gated C.side .fork ∧ s.asyncMode = false else Gated C.side .fork → s.asyncMode = true := by
  unfold forkGate at h
  split at h
  · rename_i hs; cases h; simp [Gated, hs]
  · split at h
    · rename_i hs ha
      cases h
      refine ⟨?_, ha⟩
      cases hc : C.side <;> simp_all [Gated]
    · rename_i ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      simpa using fun _ => ha

theorem forkGate_none {C : Cfg V R} {env : Env} {s : St V R} (h : forkGate C env s = none) : s.asyncMode = true := by
  unfold forkGate at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i ha; simpa using ha

theorem hydStart_on {C : Cfg V R} {env : Env} {s : St V R} {key : String} (h : s.asyncMode = true) :
    hydStart C env s key ≠ .raise .asyncRequired := by
  simp only [hydStart, h, Bool.true_eq_false, ite_false]
  repeat' split
  all_goals simp
  all_goals contradiction

theorem hydStart_off {C : Cfg V R} {env : Env} {s : St V R} {key : String} (h : s.asyncMode = false) :
    hydStart C env s key = .raise .asyncRequired := by simp [hydStart, h]

/-- In async mode, `hydStart` decides on the client as the model `hydratableCli` of `hydratable` does, whatever
  the result `x` of the function is (sec-hydratable-client). -/
theorem hydStart_client {C : Cfg V R} (hC : C.side = .client) (env : Env) {s : St V R} (hs : s.asyncMode = true)
    (key : String) (x : Except (Err V) V) :
    match SvelteSSR.Hydratable.hydratableCli C.Z C.dev env.hydrating env.tr key x with
    | .ok v false _ => hydStart C env s key = .value v
    | .ok v true ws => hydStart C env s key = .call ws ∧ x = .ok v
    | .threw e => (∃ ws, hydStart C env s key = .call ws) ∧ x = .error e
    | .missingRequired => hydStart C env s key = .raise .missingRequired := by
  unfold hydStart SvelteSSR.Hydratable.hydratableCli
  simp only [hs, hC, Bool.true_eq_false, ite_false]
  cases env.hydrating <;> cases env.tr.lookup key <;> cases C.dev <;> cases x <;> simp

theorem forkEnd_seg {side : Side} (C : Cfg V R) (env : Env) (c : Nat) (old : List (Nat × V)) (r : St V R × Except (Err V) V) :
    Seg side r.1 (forkEnd C env c old r).1 := by
  unfold forkEnd
  simp only
  split <;> exact .event _ rfl rfl rfl (by simp) (by simp) (by simp) (by simp)

theorem hydEnd_seg {side : Side} (C : Cfg V R) (c : Nat) (key : String) (old : Option (Table V String))
    (r : St V R × Except (Err V) V) : Seg side r.1 (hydEnd C c key old r).1 := by
  have out : ∀ (s : St V R) (x : Except (Err V) V), Seg side s (match x with
      | .ok v => (s.emit [.returned c], .ok v)
      | .error e => (s.emit [.passed c e], .error e) : St V R × Except (Err V) V).1 := by
    intro s x
    split <;> exact .event _ rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  unfold hydEnd
  simp only
  split
  · exact out _ _
  · split
    · refine Seg.trans ?_ (out _ (.ok _)); exact .quiet rfl rfl rfl
    · exact out _ (.error _)
    · exact out _ (.error _)
    · exact out _ (.error _)

/-- **Every run is a segment**: a run of any code, in any surroundings and from any state of the
  instance, adds a trace that `Ok` allows (sec-diagnostics-async-required). -/
theorem run_seg (C : Cfg V R) : ∀ (p : Code V) (env : Env) (s : St V R), Seg C.side s (p.run C env s).1 := by
  intro p
  induction p with
  | done v => intro env s; exact .quiet rfl rfl rfl
  | throw e => intro env s; exact .quiet rfl rfl rfl
  | mark x k ih =>
    intro env s
    simp only [Code.run]
    refine Seg.trans ?_ (ih _ _)
    exact .event (.mark x) rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  | write i v k ih => intro env s; simp only [Code.run]; split <;> (refine Seg.trans ?_ (ih _ _); exact .quiet rfl rfl rfl)
  | read i k ih => intro env s; simp only [Code.run]; split <;> exact ih _ _ _
  | flush k ih =>
    intro env s
    simp only [Code.run]
    split
    · exact ih _ _
    · refine Seg.trans ?_ (ih _ _); exact .quiet rfl rfl rfl
  | load b body k ihb ih => intro env s; exact ((Seg.load s b).trans (ihb _ _)).trans (ih _ _ _)
  | within p body k ihb ih =>
    intro env s
    unfold Code.run
    split
    · exact ih _ _ _
    · exact ih _ _ _
    · exact ih _ _ _
    · simp only
      refine Seg.trans ?_ (ih _ _ _)
      refine Seg.trans (Seg.trans ?_ (ihb _ _)) (.quiet rfl rfl rfl)
      unfold St.at
      split <;> exact .quiet rfl rfl rfl
  | fork fn k ihf ih =>
    intro env s
    simp only [Code.run]
    split
    · rename_i h; exact Seg.trans (.refuse _ _ _ _ (forkGate_refuse h)) (ih _ _ _)
    · rename_i h
      refine Seg.trans (Seg.trans (Seg.trans (Seg.trans (.start s .fork env [] (fun _ => forkGate_none h)) ?_) (ihf _ _))
        (forkEnd_seg ..)) (ih _ _ _)
      exact .quiet rfl rfl rfl
  | hydratable key fn k ihf ih =>
    intro env s
    simp only [Code.run]
    cases ha : s.asyncMode with
    | false =>
      rw [hydStart_off ha]
      exact Seg.trans (.refuse _ _ _ _ (by simp [Gated, ha])) (ih _ _ _)
    | true =>
      split
      · rename_i e h
        refine Seg.trans (.refuse _ _ _ _ ?_) (ih _ _ _)
        have : e ≠ .asyncRequired := fun he => hydStart_on ha (he ▸ h)
        simp [this, ha]
      · exact Seg.trans (.answer _ _ _ ha) (ih _ _ _)
      · exact Seg.trans (Seg.trans (Seg.trans (.start _ _ _ _ (fun _ => ha)) (ihf _ _)) (hydEnd_seg ..)) (ih _ _ _)

/-- **The code of the error** (sec-diagnostics-async-required): `asyncRequired`, of which the theorems speak, is
  the only thing that a call throws whose code is `experimental_async_required`. -/
theorem code_iff (e : Err V) : e.code = some "experimental_async_required" ↔ e = .asyncRequired := by
  cases e <;> simp [Err.code]

/-- `run_seg` for a new instance. -/
theorem traceOf_ok (C : Cfg V R) (w : World V R) (p : Code V) :
    Ok C.side false (traceOf C w p) ∧ ∀ c, .raised c .asyncRequired ∈ traceOf C w p → .enter c ∉ traceOf C w p := by
  obtain ⟨⟨t, h1, h2, _, _, h5⟩, _⟩ := run_seg C p {} { world := w }
  have : traceOf C w p = t := by simpa [traceOf] using h1
  rw [this]; exact ⟨h2, h5⟩

theorem requires (C : Cfg V R) (w : World V R) (p : Code V) {pre post : List (Ev V)} {c : Nat} {api : Api} {r : Bool}
    (hg : Gated C.side api) (ht : traceOf C w p = pre ++ .call c api r :: post) (hn : .load true ∉ pre) :
    (∃ post', post = .raised c .asyncRequired :: post') ∧ .enter c ∉ traceOf C w p := by
  obtain ⟨h1, h2⟩ := traceOf_ok C w p
  have hl : loads pre = false := by
    cases h : loads pre
    · rfl
    · exact absurd ((loads_iff _).1 h) hn
  obtain ⟨post', h⟩ := h1.call_raised ht hg (by simp [hl])
  exact ⟨⟨post', h⟩, h2 c (by rw [ht, h]; simp)⟩

/-- **`fork` needs async mode** (diag.experimental_async_required.fork). Take any program that a new client
  runtime runs, and any call of `fork(fn)` in its trace: at the top level of a module, in an effect, in a
  component, in the function of another call, with changes pending or not. If no code that was compiled with
  `experimental.async` was loaded before the call, the next thing that happens is that the call throws
  `experimental_async_required`, and its function is never called. -/
theorem fork_requires_async (C : Cfg V R) (hC : C.side = .client) (w : World V R) (p : Code V)
    {pre post : List (Ev V)} {c : Nat} {rendering : Bool}
    (ht : traceOf C w p = pre ++ .call c .fork rendering :: post) (hn : .load true ∉ pre) :
    (∃ post', post = .raised c .asyncRequired :: post') ∧ .enter c ∉ traceOf C w p :=
  requires (api := .fork) C w p hC ht hn

/-- **`hydratable` needs async mode** (diag.experimental_async_required.hydratable). The same for a call of
  `hydratable(key, fn)`, in the client runtime and in the server runtime, whether or not a render is in
  progress (`rendering`), and whatever this render is. -/
theorem hydratable_requires_async (C : Cfg V R) (w : World V R) (p : Code V)
    {pre post : List (Ev V)} {c : Nat} {key : String} {rendering : Bool}
    (ht : traceOf C w p = pre ++ .call c (.hydratable key) rendering :: post) (hn : .load true ∉ pre) :
    (∃ post', post = .raised c .asyncRequired :: post') ∧ .enter c ∉ traceOf C w p :=
  requires (api := .hydratable key) C w p trivial ht hn

/-- **The error is raised in no other case** (sec-async-runtime-mode): a call throws
  `experimental_async_required` only if it is a call of `fork` in the client runtime or of `hydratable`,
  made when no async code had been loaded. Once some has been loaded, no later call throws it. -/
theorem required_only_then (C : Cfg V R) (w : World V R) (p : Code V) {pre post : List (Ev V)} {c : Nat}
    (ht : traceOf C w p = pre ++ .raised c .asyncRequired :: post) :
    ∃ pre' api rendering, pre = pre' ++ [.call c api rendering] ∧ (api = .fork → C.side = .client) ∧ .load true ∉ pre' := by
  obtain ⟨pre', api, r, h1, h2, h3⟩ := (traceOf_ok C w p).1.raised_call ht
  refine ⟨pre', api, r, h1, fun h => by subst h; exact h2, fun h => ?_⟩
  rw [(loads_iff _).2 h] at h3; simp at h3

/-- **Async mode** (sec-async-runtime-mode): after a program has run, the runtime is in async mode if and only
  if it was before or the program has loaded code that was compiled with `experimental.async`; nothing
  takes it out of async mode. -/
theorem asyncMode_iff (C : Cfg V R) (p : Code V) (env : Env) (s : St V R) :
    ∃ t, (p.run C env s).1.trace = s.trace ++ t ∧
      ((p.run C env s).1.asyncMode = true ↔ s.asyncMode = true ∨ .load true ∈ t) := by
  obtain ⟨⟨t, h1, _, h3, _⟩, _⟩ := run_seg C p env s
  exact ⟨t, h1, by rw [h3, Bool.or_eq_true, loads_iff]⟩

/-- **What the program sees of the refused `fork`** (diag.experimental_async_required.fork): in a client
  runtime that is not in async mode, the program goes on exactly as after an exception
  `experimental_async_required` at the place of the call, which it may catch. State, pending changes, forks
  and the current render are unchanged, so the pending changes are not flushed (sec-fork: step 1 comes before step 3); and
  the error is this one in an effect too, not `fork_timing` (step 2). -/
theorem fork_throws (C : Cfg V R) (hC : C.side = .client) (fn : Code V) (k : Except (Err V) Nat → Code V)
    (env : Env) (s : St V R) (hs : s.asyncMode = false) :
    ∃ s', (Code.fork fn k).run C env s = (k (.error .asyncRequired)).run C env s' ∧
      s'.world = s.world ∧ s'.fws = s.fws ∧ s'.table = s.table ∧ s'.asyncMode = false ∧ s'.next = s.next + 1 ∧
      s'.trace = s.trace ++ [.call s.next .fork env.rendering, .raised s.next .asyncRequired] := by
  refine ⟨s.refuse .fork env .asyncRequired, ?_, rfl, rfl, rfl, hs, rfl, rfl⟩
  have : forkGate C env s = some .asyncRequired := by simp [forkGate, hC, hs]
  simp only [Code.run, this]

/-- **What the program sees of the refused `hydratable`** (diag.experimental_async_required.hydratable): the
  same, in both runtimes; without a current render too, where the server runtime would throw
  `server_context_required` in async mode. -/
theorem hydratable_throws (C : Cfg V R) (key : String) (fn : Code V) (k : Except (Err V) V → Code V)
    (env : Env) (s : St V R) (hs : s.asyncMode = false) :
    ∃ s', (Code.hydratable key fn k).run C env s = (k (.error .asyncRequired)).run C env s' ∧
      s'.world = s.world ∧ s'.fws = s.fws ∧ s'.table = s.table ∧ s'.asyncMode = false ∧ s'.next = s.next + 1 ∧
      s'.trace = s.trace ++ [.call s.next (.hydratable key) env.rendering, .raised s.next .asyncRequired] :=
  ⟨s.refuse (.hydratable key) env .asyncRequired, by simp only [Code.run, hydStart_off hs], rfl, rfl, rfl, hs, rfl, rfl⟩

end SvelteAsync.Pkg92AnnexCDiagnostics06
