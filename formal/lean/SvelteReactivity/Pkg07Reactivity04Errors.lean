/-
  Annex D.1, package 07-reactivity-04: exceptions of the functions of effects and of teardowns.

  * `up_nearest`, `up_none`: the search of sec-invokeerrorboundary finds the nearest live boundary;
  * `effect_boundary` (req reactivity.error.effect-boundary), `effect_destroyed` and
    `effect_destroyed_continues` (req reactivity.error.effect-destroyed);
  * `effect_no_boundary` (req reactivity.error.effect-no-boundary,
    req reactivity.error.effect-no-boundary-ends-flush) for `flushSync()`, `tick()` and the microtask flush;
  * `teardown_invokes` (req reactivity.error.teardown), `teardown_no_boundary`
    (req reactivity.error.teardown-no-boundary).

  Clause references: sec-handleerror, sec-invokeerrorboundary, sec-runeffect, sec-runteardown,
  sec-flushbatch, sec-flush, sec-tick, sec-microtask-flush.
-/
import SvelteReactivity.Pkg07Reactivity04Tasks

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : BG V X R)

/-! ### The search of an error boundary -/

/-- `b` is the nearest live boundary among `a` and its ancestors (one that is neither destroyed nor being
  destroyed, `liveB`), following [[Parent]]. -/
inductive Nearest (st : BS V X R) : Option Nat → Nat → Prop
  | here {a : Nat} : liveB g st a = true → Nearest st (some a) a
  | up {a b : Nat} : liveB g st a = false → Nearest st (parentOf st.m a) b → Nearest st (some a) b

/-- No effect among `a` and its ancestors is a live boundary. -/
inductive NoLive (st : BS V X R) : Option Nat → Prop
  | root : NoLive st none
  | up {a : Nat} : liveB g st a = false → NoLive st (parentOf st.m a) → NoLive st (some a)

/-- `b` is `a` or one of its ancestors. -/
inductive Anc (st : BS V X R) : Nat → Nat → Prop
  | refl (a : Nat) : Anc st a a
  | up {a p b : Nat} : parentOf st.m a = some p → Anc st p b → Anc st a b

variable {g}

/-- One of the two cases holds for every effect (`a` starts the search). -/
theorem nearest_or_none {st : BS V X R} (ht : TI g st.m) (a : Option Nat) : NoLive g st a ∨ ∃ b, Nearest g st a b := by
  cases a with
  | none => exact .inl .root
  | some a =>
    induction a using Nat.strongRecOn with
    | ind a ih =>
      cases hl : liveB g st a with
      | true => exact .inr ⟨a, .here hl⟩
      | false =>
        cases hp : parentOf st.m a with
        | none => exact .inl (.up hl (by rw [hp]; exact .root))
        | some p =>
          have hlt : p < a := by
            unfold parentOf at hp
            cases hr : st.m.effs a with
            | none => rw [hr] at hp; cases hp
            | some r => rw [hr] at hp; exact (ht.lt a r p hr hp).1
          rcases ih p hlt with h | ⟨b, h⟩
          · exact .inl (.up hl (by rw [hp]; exact h))
          · exact .inr ⟨b, .up hl (by rw [hp]; exact h)⟩

/-- The nearest live boundary is a live boundary among `a` and its ancestors, and no other is nearer. -/
theorem Nearest.spec {st : BS V X R} {b : Nat} {a : Nat} (h : Nearest g st (some a) b) :
    liveB g st b = true ∧ Anc st a b ∧ ∀ c, Anc st a c → liveB g st c = true → Anc st b c := by
  generalize ha : some a = o at h
  induction h generalizing a with
  | here hl => cases ha; exact ⟨hl, .refl _, fun c hc _ => hc⟩
  | @up a' b hl h ih =>
    cases ha
    cases hp : parentOf st.m a' with
    | none => rw [hp] at h; cases h
    | some p =>
      obtain ⟨h1, h2, h3⟩ := ih hp.symm
      refine ⟨h1, .up hp h2, fun c hc hlc => ?_⟩
      cases hc with
      | refl => rw [hl] at hlc; cases hlc
      | up hp' hc' => rw [hp] at hp'; cases hp'; exact h3 c hc' hlc

theorem NoLive.spec {st : BS V X R} {a : Nat} (h : NoLive g st (some a)) : ∀ c, Anc st a c → liveB g st c = false := by
  generalize ha : some a = o at h
  induction h generalizing a with
  | root => cases ha
  | @up a' hl h ih =>
    cases ha
    intro c hc
    cases hc with
    | refl => exact hl
    | up hp' hc' => exact ih hp'.symm c hc'

/-- The converse: if no ancestor is a live boundary, the search finds none. -/
theorem noLive_of {st : BS V X R} (ht : TI g st.m) {a : Nat} (h : ∀ c, Anc st a c → liveB g st c = false) : NoLive g st (some a) := by
  rcases nearest_or_none (g := g) ht (some a) with h' | ⟨b, h'⟩
  · exact h'
  · have := h'.spec; rw [h b this.2.1] at this; cases this.1

/-- Step 2 of sec-invokeerrorboundary goes to the nearest live boundary. -/
theorem up_nearest {st : BS V X R} (x : Err X) {a : Option Nat} {b : Nat} (h : Nearest g st a b) :
    run g (.up x a) st = run g (.up x (some b)) st := by
  induction h with
  | here => rfl
  | up hl _ ih => rw [run_eq, step_up]; simp only [hl, Bool.false_eq_true, ↓reduceIte, interp_perform]; exact ih

/-- Step 3 of sec-invokeerrorboundary: without a live boundary the exception propagates. -/
theorem up_none {st : BS V X R} (x : Err X) {a : Option Nat} (h : NoLive g st a) :
    run g (.up x a) st = some (st.throwing (some x)) := by
  induction h with
  | root => rw [run_eq]; rfl
  | up hl _ ih => rw [run_eq, step_up]; simp only [hl, Bool.false_eq_true, ↓reduceIte, interp_perform]; exact ih

/-- What InvokeErrorBoundary does with the boundary that it has found (steps 2.a.i to 2.b of
  sec-invokeerrorboundary): it throws if the boundary has not completed its first run; otherwise the boundary
  handles the exception, and if that throws, the search goes on from its parent. -/
theorem up_live {st : BS V X R} (x : Err X) {b : Nat} (hl : liveB g st b = true) :
    run g (.up x (some b)) st = if ranB st.m b then (run g (.handle b x) st).bind (fun s => match s.err with
      | none => some s
      | some y => run g (.up y (parentOf s.m b)) (s.throwing none)) else some (st.throwing (some x)) := by
  rw [run_eq, step_up]; simp only [hl, ↓reduceIte]
  split
  · rw [interp_bind, interp_perform]; congr 1; funext s; cases s.err <;> simp
  · rfl

/-- BoundaryHandleError starts with the event `pass b x`. -/
theorem handle_log (hg : g.x.Acyclic) {st s : BS V X R} {b : Nat} {x : Err X} (h : run g (.handle b x) st = some s) (hb : Bs g st) :
    ∃ l, s.log = st.log ++ [.pass b x] ++ l := by
  rw [run_eq, step_handle] at h
  dsimp only at h
  split at h
  · split at h
    · rw [interp_seqE, seqO_some] at h
      simp only [interp_perform] at h
      obtain ⟨_, h2, h3, _⟩ := hb.clear hg b [.pass b x] (st1 := (st.emit (.pass b x)).up (clearKids b)) rfl rfl hb.err
      rcases h with ⟨h, _⟩ | ⟨a, h, _, h1⟩
      · exact (task_ok hg h h2 h3).pg.log
      · cases h1; exact (task_ok hg h h2 h3).pg.log
    · cases h; exact ⟨[], by simp [BS.emit, BS.throwing]⟩
  · cases h; exact ⟨[], by simp [BS.emit, BS.throwing]⟩

/-- A teardown leaves [[Parent]], the kinds and [[Destroyed]] of the effects as they are. -/
theorem teardownE_effs {m : MS V X R} {c : Nat} {r : ER V X} (hr : m.effs c = some r) (a : Nat) :
    (∀ dy : Nat → Bool, (match (teardownE g.mg c m).effs a with | some r => g.kind r.t == BKind.boundary && !r.dead && !dy a | none => false) =
      (match m.effs a with | some r => g.kind r.t == BKind.boundary && !r.dead && !dy a | none => false)) ∧
    parentOf (teardownE g.mg c m) a = parentOf m a ∧ (teardownE g.mg c m).dead a = m.dead a := by
  rcases Pkg07Reactivity03.teardownE_form g.mg c m with ⟨h, _⟩ | ⟨r', h1, _, h2⟩
  · rw [h]; exact ⟨fun _ => rfl, rfl, rfl⟩
  · rw [hr] at h1; cases h1
    unfold parentOf MS.dead; rw [h2.effs]
    by_cases ha : a = c
    · subst ha; simp [oset, hr]
    · simp [oset, ha]

/-! ### Exceptions of the function of an effect -/

/-- [[Destroyed]], [[HasRun]] and the boundaries are read after the run record is popped: this changes
  nothing for the search. -/
theorem popRun_same {st : BS V X R} {f : Fr V X} {fs : List (Fr V X)} (hs : st.m.stk = f :: fs) (hf : (st.m.effs f.e).isSome = true) :
    (∀ a, liveB g (st.up popRun) a = liveB g st a) ∧ (∀ a, parentOf (popRun st.m) a = parentOf st.m a) ∧
      (∀ a, (popRun st.m).dead a = st.m.dead a) ∧ (∀ a, ranB st.m a = true → ranB (popRun st.m) a = true) ∧ (popRun st.m).stk = fs := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hf
  by_cases hd : r.dead = true
  · have hp : popRun st.m = { st.m with stk := fs, exc := false, ev := st.m.ev ++ [MEv.stop f.e false f.rq] } := by
      unfold popRun abruptRun; rw [hs]; simp only [hr, hd, ↓reduceIte]
    refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a h => ?_, ?_⟩
    · unfold liveB BS.up; rw [hp]
    · rw [hp]; rfl
    · rw [hp]; rfl
    · rw [hp]; exact h
    · rw [hp]
  · have hp : popRun st.m =
        { st.m with
          stk := fs
          exc := false
          ev := st.m.ev ++ [MEv.stop f.e false f.rq]
          effs := oset st.m.effs f.e { r with deps := f.acc, ran := true, req := f.rq } } := by
      unfold popRun abruptRun; rw [hs]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a h => ?_, ?_⟩
    · unfold liveB BS.up; rw [hp]; by_cases ha : a = f.e
      · subst ha; simp [oset, hr]
      · simp [oset, ha]
    · unfold parentOf; rw [hp]; by_cases ha : a = f.e
      · subst ha; simp [oset, hr]
      · simp [oset, ha]
    · unfold MS.dead; rw [hp]; by_cases ha : a = f.e
      · subst ha; simp [oset, hr]
      · simp [oset, ha]
    · unfold ranB at h ⊢; rw [hp]; by_cases ha : a = f.e
      · subst ha; simp [oset]
      · simpa [oset, ha] using h
    · rw [hp]

theorem Nearest.congr {st st' : BS V X R} (h1 : ∀ a, liveB g st' a = liveB g st a) (h2 : ∀ a, parentOf st'.m a = parentOf st.m a)
    {a : Option Nat} {b : Nat} (h : Nearest g st a b) : Nearest g st' a b := by
  induction h with
  | here hl => exact .here ((h1 _).trans hl)
  | up hl _ ih => exact .up ((h1 _).trans hl) (by rw [h2]; exact ih)

theorem NoLive.congr {st st' : BS V X R} (h1 : ∀ a, liveB g st' a = liveB g st a) (h2 : ∀ a, parentOf st'.m a = parentOf st.m a)
    {a : Option Nat} (h : NoLive g st a) : NoLive g st' a := by
  induction h with
  | root => exact .root
  | up hl _ ih => exact .up ((h1 _).trans hl) (by rw [h2]; exact ih)

/-- **req reactivity.error.effect-boundary.** The function of an effect `f.e` that is not destroyed throws `x`
  (`st` is the state at the throw). The effect has completed a run, or is a user effect: the exception of the
  first run of another effect goes to the code that creates the effect (step 3 of sec-handleerror). `b` is
  the nearest live error boundary, and has completed its first run. Then `x` is passed to `b`
  (BoundaryHandleError), after the end of the run and before anything else, and goes on to another boundary
  only if `b` fails to handle it. If `b` has not completed its first run, `x` is thrown. -/
theorem effect_boundary {st : BS V X R} {f : Fr V X} {fs : List (Fr V X)} {b : Nat} (hb : Bs g st) (hs : st.m.stk = f :: fs)
    (hd : st.m.dead f.e = false) (hr : ranB st.m f.e = true ∨ isUser g st.m f.e = true) (hn : Nearest g st (some f.e) b) (x : Err X) :
    run g (.exec (.throw x)) st = if ranB (popRun st.m) b then (run g (.handle b x) (st.up popRun)).bind (fun s => match s.err with
      | none => some s
      | some y => run g (.up y (parentOf s.m b)) (s.throwing none)) else some ((st.up popRun).throwing (some x)) := by
  have hf := hb.stk f.e (by rw [hs]; simp)
  obtain ⟨h1, h2, h3, _, _⟩ := popRun_same (g := g) hs hf
  have hn' : Nearest g (st.up popRun) (some f.e) b := hn.congr h1 h2
  have hc : (ranB st.m f.e || isUser g st.m f.e) = true := by simpa using hr
  rw [run_eq, step_throw, hs]; simp only [hc, ↓reduceIte, interp_perform]
  rw [run_eq, step_invoke]
  have hd' : (st.up popRun).m.dead f.e = false := (h3 _).trans hd
  simp only [hd', Bool.false_eq_true, ↓reduceIte, interp_perform]
  rw [up_nearest x hn', up_live x (hn'.spec).1]
  rfl

/-- The same as an observation: when the run of the machine goes on to the end of the operation, the first
  event after the throw is that `b` gets `x`. -/
theorem effect_boundary_event (hg : g.x.Acyclic) {st s : BS V X R} {f : Fr V X} {fs : List (Fr V X)} {b : Nat} (hb : Bs g st)
    (hs : st.m.stk = f :: fs) (hd : st.m.dead f.e = false) (hr : ranB st.m f.e = true ∨ isUser g st.m f.e = true)
    (hn : Nearest g st (some f.e) b) (hrb : ranB st.m b = true) (x : Err X) (h : run g (.exec (.throw x)) st = some s) :
    ∃ l, s.log = st.log ++ [.pass b x] ++ l := by
  have hf := hb.stk f.e (by rw [hs]; simp)
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := popRun_same (g := g) hs hf
  rw [effect_boundary hb hs hd hr hn x] at h
  simp only [h4 b hrb, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  have hp := (popRun_pg hg hb.good hb.vi hb.ti hs hr' st.log).1
  have hb1 : Bs g (st.up popRun) := Bs.of hb hp (fun y hy => by
    have hy : y ∈ (popRun st.m).stk.map Fr.e := hy
    rw [h5] at hy; rw [hs]; exact List.mem_cons_of_mem _ hy) hb.err
  obtain ⟨l, hl⟩ := handle_log hg ha hb1
  split at h
  · cases h; exact ⟨l, hl⟩
  · obtain ⟨l', hl'⟩ := (task_ok hg h (Sm.bs (s := a.throwing none) (task_ok hg ha hb1 trivial) hb1 rfl) trivial).pg.log
    exact ⟨l ++ l', by rw [hl', ← List.append_assoc]; exact congrArg (· ++ l') hl⟩

/-- **req reactivity.error.effect-destroyed.** The function of effect `f.e` throws after `f.e` has been
  destroyed during the run: the exception is discarded. No boundary gets it (no event follows), no exception
  propagates, and the only change is the end of the run. (Code can only destroy an effect whose creation is
  complete, so the effect has completed its first run, or is a user effect.) -/
theorem effect_destroyed {st : BS V X R} {f : Fr V X} {fs : List (Fr V X)} (hs : st.m.stk = f :: fs) (hd : st.m.dead f.e = true)
    (hr : ranB st.m f.e = true ∨ isUser g st.m f.e = true) (x : Err X) (he : st.err = none) :
    ∃ s, run g (.exec (.throw x)) st = some s ∧ s.err = none ∧ s.log = st.log ∧ s.tasks = st.tasks ∧ s.m.sched = st.m.sched ∧
      s.m.effs = st.m.effs ∧ s.m.d = st.m.d ∧ s.m.stk = fs := by
  have hf : ∃ r, st.m.effs f.e = some r ∧ r.dead = true := by
    unfold MS.dead at hd; cases h : st.m.effs f.e with
    | none => rw [h] at hd; cases hd
    | some r => rw [h] at hd; exact ⟨r, rfl, hd⟩
  obtain ⟨r, h1, h2⟩ := hf
  have hp : popRun st.m = { st.m with stk := fs, exc := false, ev := st.m.ev ++ [MEv.stop f.e false f.rq] } := by
    unfold popRun abruptRun; rw [hs]; simp only [h1, h2, ↓reduceIte]
  have hc : (ranB st.m f.e || isUser g st.m f.e) = true := by simpa using hr
  have hd' : (st.up popRun).m.dead f.e = true := by unfold BS.up; rw [hp]; exact hd
  refine ⟨st.up popRun, ?_, he, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [run_eq, step_throw, hs]; simp only [hc, ↓reduceIte, interp_perform]
    rw [run_eq, step_invoke]; simp only [hd', ↓reduceIte, interp_done]
  all_goals (unfold BS.up; rw [hp])

/-- The function of the run that `c` starts or goes on with has come to `c'`. -/
abbrev Fn (c c' : T V X × BS V X R) : Prop := Path g (fun t t' => IsEx t ∧ IsEx t') c c'

/-- RunEffect(e), when the effect survives the destruction of its children and its teardown, calls the function
  of the effect, and ends as the function ends (steps 5 to 8 of sec-runeffect). -/
theorem run_starts {st s : BS V X R} {e : Nat} {p : BP V X} (h : DCall g (.run e, st) (.exec p, s)) :
    run g (.run e) st = run g (.exec p) s := by
  obtain ⟨k, hk⟩ := h
  have hd : k = .done := by
    have hk := hk
    dsimp only at hk
    rw [step_run] at hk
    split at hk
    · rcases pcall_seqE g hk with ⟨k', h1, _⟩ | ⟨a, _, _, h1⟩
      · have := (pcall_perform g h1).1; cases this
      · rcases pcall_seqE g h1 with ⟨k', h2, _⟩ | ⟨a, _, _, h2⟩
        · have := (pcall_perform g h2).1; cases this
        · split at h2
          · exact absurd h2 (pcall_done g)
          · split at h2
            · exact absurd h2 (pcall_done g)
            · exact (pcall_perform g h2).2
    · exact absurd hk (pcall_done g)
  cases hr : run g (.exec p) s with
  | none => rw [run_eq]; exact pcall_none g hk hr
  | some a => rw [run_eq, pcall_run g hk hr, hd]; rfl

/-- **The flush continues** (req reactivity.error.effect-destroyed). In a flush, the visits come to effect `e`,
  whose function runs (from `s0`), destroys `e` and throws (in `s1`). Then the remaining visits `es` follow, as
  after any other run, from the state at the throw without the record of the run. -/
theorem effect_destroyed_continues {st s0 s1 : BS V X R} {e : Nat} {es : List Nat} {fs : List (List Nat)} {p : BP V X}
    {f : Fr V X} {fr : List (Fr V X)} {x : Err X} (hl : st.m.live e = true)
    (hdir : (isDirtyE g.mg e { st.m with frames := es :: fs }).1 = true)
    (h0 : DCall g (.run e, { st with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 }) (.exec p, s0))
    (h1 : Fn (g := g) (.exec p, s0) (.exec (.throw x), s1)) (hs : s1.m.stk = f :: fr) (hd : s1.m.dead f.e = true)
    (hr : ranB s1.m f.e = true ∨ isUser g s1.m f.e = true) (he : s1.err = none) :
    ∃ s, s.err = none ∧ s.log = s1.log ∧ s.m.sched = s1.m.sched ∧ s.m.effs = s1.m.effs ∧ s.m.d = s1.m.d ∧ s.m.stk = fr ∧
      run g (.visits (e :: es) fs) st = run g (.visits es fs) s := by
  obtain ⟨s, h2, h3, h4, _, h5, h6, h7, h8⟩ := effect_destroyed (g := g) hs hd hr x he
  refine ⟨s, h3, h4, h5, h6, h7, h8, ?_⟩
  have h9 : run g (.run e) { st with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 } = some s :=
    (run_starts h0).trans ((fn_run g h1).trans h2)
  rw [run_eq, step_visits]
  have hdir' : (isDirtyE g.mg e (st.up fun m => { m with frames := es :: fs }).m).1 = true := hdir
  simp only [hl, ↓reduceIte, hdir']
  rw [interp_seqE, interp_perform]
  show seqO (run g (.run e) { st with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 }) _ = _
  rw [h9]; simp [seqO, h3]

/-! ### Without a boundary -/

/-- The throw of an effect without a live boundary: the exception propagates. -/
theorem throw_none {st : BS V X R} {f : Fr V X} {fs : List (Fr V X)} (hb : Bs g st) (hs : st.m.stk = f :: fs)
    (hd : st.m.dead f.e = false) (hn : NoLive g st (some f.e)) (x : Err X) :
    run g (.exec (.throw x)) st = some ((st.up popRun).throwing (some x)) := by
  have hf := hb.stk f.e (by rw [hs]; simp)
  obtain ⟨h1, h2, h3, _, _⟩ := popRun_same (g := g) hs hf
  rw [run_eq, step_throw, hs]; dsimp only
  split
  · rw [interp_perform, run_eq, step_invoke]
    have hd' : (st.up popRun).m.dead f.e = false := (h3 _).trans hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte, interp_perform]
    exact up_none x (hn.congr h1 h2)
  · rfl

/-- A flush that ends with an exception has dropped its batch (step 3.b of sec-flushbatch). -/
theorem flush_drops (hg : g.x.Acyclic) {st s : BS V X R} (h : run g .flush st = some s) (he : s.err ≠ none) (hb : Bs g st) :
    s.m.sched = [] ∧ s.m.bopen = false ∧ ∃ l, s.log = l ++ [.dropped] := by
  let K' : T V X → BS V X R → BS V X R → Prop := fun t _ s => t = .flush → s.err ≠ none →
    s.m.sched = [] ∧ s.m.bopen = false ∧ ∃ l, s.log = l ++ [.dropped]
  refine hoare_add g (K' := K') (step_ok hg) (fun t st hj => ?_) h ⟨hb, trivial⟩ rfl he
  by_cases ht : t = .flush
  · subst ht
    rw [step_flush]; dsimp only
    have stop : ∀ s : BS V X R, K' .flush st (dropB st.m.frames s) := fun s _ _ => ⟨rfl, rfl, s.log, rfl⟩
    have loop : ∀ s : BS V X R, Pr.All (fun _ _ => True) (fun t st s => Post g t st s ∧ K' t st s) (K' .flush st) ((perform .round s).bind (fun s =>
          if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) := by
      intro s
      simp only [all_bind, all_perform]
      refine ⟨trivial, fun s1 _ => ?_⟩
      split
      · exact stop s1
      · exact ⟨trivial, fun s2 h2 => h2.2⟩
    split
    · exact fun _ h => absurd hj.1.err h
    split
    · split
      · exact stop _
      · simp only [all_bind, all_perform]
        refine ⟨trivial, fun s1 _ => ?_⟩
        split
        · exact stop s1
        · exact loop s1
    · exact loop _
  · exact all_true (fun s h => absurd h ht) _

/-- From the function of an effect, the way back to the operation that flushes goes through a FlushBatch. -/
theorem path_flush {c c' : T V X × BS V X R} (h : Path g ET c c') (hx : IsEx c'.1) (hc : c.1 = .sync) :
    ∃ s, Path g ET c (.flush, s) ∧ Path g ET (.flush, s) c' ∧ ∀ r, run g .flush s = some r → r.err ≠ none →
      ∃ r', run g c.1 c.2 = some r' ∧ r'.err = r.err ∧ r'.log = r.log ∧ r'.m.sched = r.m.sched ∧ r'.m.effs = r.m.effs ∧ r'.m.d = r.m.d ∧ r'.tasks = r.tasks ∧ r'.m.stk = r.m.stk ∧
        r'.m.bopen = r.m.bopen := by
  -- no function runs below the boundary tasks and the destructions without a call that can catch
  have no : ∀ {a b : T V X × BS V X R}, Path g ET a b → (a.1 = .tasks ∨ (∃ cs, a.1 = .kids cs) ∨ (∃ e, a.1 = .destroy e) ∨ ∃ e, a.1 = .tear e) → ¬ IsEx b.1 := by
    intro a b h
    induction h with
    | refl c => rintro (h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> rw [h] <;> exact fun h => h
    | @step a b c ha hd _ ih =>
      intro h
      refine ih ?_
      obtain ⟨ta, sa⟩ := a; obtain ⟨tb, sb⟩ := b
      obtain ⟨k, hk⟩ := hd
      rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · cases h; rcases ha with ha | ⟨ha, _⟩ <;> cases ha
      · cases h
        dsimp only at hk
        rw [step_kids] at hk
        split at hk
        · exact absurd hk (pcall_done g)
        · split at hk
          · have := (pcall_perform g hk).1; cases this; exact .inr (.inl ⟨_, rfl⟩)
          · rcases pcall_seqE g hk with ⟨k', h1, _⟩ | ⟨a, _, _, h1⟩
            · have := (pcall_perform g h1).1; cases this; exact .inr (.inr (.inl ⟨_, rfl⟩))
            · have := (pcall_perform g h1).1; cases this; exact .inr (.inl ⟨_, rfl⟩)
      · cases h
        dsimp only at hk
        rw [step_destroy] at hk
        split at hk
        · rcases pcall_seqE g hk with ⟨k', h1, _⟩ | ⟨a, _, _, h1⟩
          · have := (pcall_perform g h1).1; cases this; exact .inr (.inl ⟨_, rfl⟩)
          · rcases pcall_seqE g h1 with ⟨k', h2, _⟩ | ⟨a, _, _, h2⟩
            · have := (pcall_perform g h2).1; cases this; exact .inr (.inr (.inr ⟨_, rfl⟩))
            · exact absurd h2 (pcall_done g)
        · exact absurd hk (pcall_done g)
      · cases h; rcases ha with ha | ⟨ha, _⟩ <;> cases ha
  induction h with
  | refl c => rw [hc] at hx; cases hx
  | @step a b c ha hd hp ih =>
    obtain ⟨ta, sa⟩ := a; obtain ⟨tb, sb⟩ := b
    dsimp only at hc; subst hc
    have hd0 := hd
    obtain ⟨k, hk⟩ := hd
    have hk0 := hk
    dsimp only at hk
    rw [step_sync] at hk
    rcases pcall_seqE g hk with ⟨k', h1, _⟩ | ⟨a, _, _, h1⟩
    · have := (pcall_perform g h1).1; cases this; exact absurd hx (no hp (.inl rfl))
    · split at h1
      · exact absurd h1 (pcall_done g)
      · rcases pcall_bind g h1 with ⟨k', h2, e2⟩ | ⟨a1, _, h2⟩
        · obtain ⟨e3, e4⟩ := pcall_perform g h2; cases e3
          refine ⟨_, .step ha hd0 (.refl _), hp, fun r hr he => ?_⟩
          have hes : (endBatch r).err = r.err := by unfold endBatch; split <;> rfl
          have hks : k r = .done (endBatch r) := by
            rw [e2, e4]
            simp only [Pr.bind, Pr.seqE]
            cases hre : r.err with
            | none => exact absurd hre he
            | some y => simp [hes, hre]
          refine ⟨endBatch r, ?_, hes, ?_⟩
          · show run g .sync sa = _
            rw [run_eq, pcall_run g hk0 hr, hks]; rfl
          · unfold endBatch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rcases pcall_seqE g h2 with ⟨k', h3, _⟩ | ⟨a, _, _, h3⟩
          · exact absurd h3 (pcall_done g)
          · obtain ⟨e3, e4⟩ := pcall_perform g h3; cases e3
            obtain ⟨s, p1, p2, p3⟩ := ih hx rfl
            refine ⟨s, .step ha hd0 p1, p2, fun r hr he => ?_⟩
            obtain ⟨r', q1, q2⟩ := p3 r hr he
            refine ⟨r', ?_, q2⟩
            show run g .sync sa = _
            rw [run_eq, pcall_run g hk0 q1, e4]; rfl

/-- The state in which a flush starts: FlushBatch, performed by a microtask, records its start. -/
def How.start (h : How) (st : BS V X R) : BS V X R := match h with | .micro => startBatch st | _ => st

theorem start_bs {st : BS V X R} (hb : Bs g st) (h : How) : Bs g (h.start st) := by
  unfold How.start startBatch
  cases h with
  | micro =>
    dsimp only; split
    · exact ⟨hb.good, hb.vi, hb.ti, hb.stk, hb.err⟩
    · exact hb
  | _ => exact hb

/-- A flush from outside a reaction is an evaluation of `How.task`. -/
theorem runOp_flush {st s : BS V X R} {h : How} (hr : run g h.task (h.start st) = some s) :
    ∃ n, ∀ fuel, n ≤ fuel → runOp g fuel (.flush h) st = some (settleB s, h.obs s.err) := by
  obtain ⟨n, hn⟩ := (run_iff g).1 hr
  refine ⟨n, fun fuel hf => ?_⟩
  have := goB_mono g hf hn
  cases h <;> (simp only [runOp, How.start] at this ⊢; rw [this]; rfl)

theorem runOp_flush' {st s' : BS V X R} {h : How} {fuel : Nat} {o : Obs V X} (hr : runOp g fuel (.flush h) st = some (s', o)) :
    ∃ s, run g h.task (h.start st) = some s ∧ s' = settleB s ∧ o = h.obs s.err := by
  cases h <;>
  · simp only [runOp, Option.map_eq_some_iff] at hr
    obtain ⟨s, h1, h2⟩ := hr
    cases h2; exact ⟨s, run_goB g h1, rfl, rfl⟩

/-- An exception inside a flush that no user code can catch on the way ends the flush: the exception is the
  result of the operation, the batch is dropped, and nothing happens between the throw and the end. -/
theorem flush_throws (hg : g.x.Acyclic) {st0 st1 s : BS V X R} {h : How} {p : BP V X} (hb : Bs g st0)
    (hp : Path g ET (h.task, h.start st0) (.exec p, st1)) (hr : run g (.exec p) st1 = some s) (he : s.err ≠ none) :
    ∃ s', run g h.task (h.start st0) = some s' ∧ s'.err = s.err ∧ (∃ n, s'.log = s.log ++ List.replicate n .dropped) ∧
      (∃ l, s'.log = l ++ [.dropped]) ∧ s'.m.sched = [] ∧ s'.m.bopen = false ∧ s'.m.effs = s.m.effs ∧ s'.m.d = s.m.d ∧ s'.tasks = s.tasks ∧ s'.m.stk = s.m.stk := by
  have hb0 := start_bs hb h
  have main : ∀ {a : BS V X R}, Bs g a → Path g ET (.flush, a) (.exec p, st1) → ∃ s', run g .flush a = some s' ∧ s'.err = s.err ∧
      (∃ n, s'.log = s.log ++ List.replicate n .dropped) ∧
      (∃ l, s'.log = l ++ [.dropped]) ∧ s'.m.sched = [] ∧ s'.m.bopen = false ∧ s'.m.effs = s.m.effs ∧ s'.m.d = s.m.d ∧ s'.tasks = s.tasks ∧ s'.m.stk = s.m.stk := by
    intro a ha hp
    obtain ⟨s', h1, h2⟩ := path_throws g hp hr he
    obtain ⟨h3, h4, h5⟩ := flush_drops hg h1 (by rw [h2.err]; exact he) ha
    exact ⟨s', h1, h2.err, h2.log, h5, h3, h4, h2.effs, h2.d, h2.tasks, h2.stk⟩
  have syn : ∀ {a : BS V X R}, Bs g a → Path g ET (.sync, a) (.exec p, st1) → ∃ s', run g .sync a = some s' ∧ s'.err = s.err ∧
      (∃ n, s'.log = s.log ++ List.replicate n .dropped) ∧
      (∃ l, s'.log = l ++ [.dropped]) ∧ s'.m.sched = [] ∧ s'.m.bopen = false ∧ s'.m.effs = s.m.effs ∧ s'.m.d = s.m.d ∧ s'.tasks = s.tasks ∧ s'.m.stk = s.m.stk := by
    intro a ha hp
    obtain ⟨b, h1, h2, h3⟩ := path_flush hp trivial rfl
    have hbb : Bs g b := (path_pre g (J := fun t st => Bs g st ∧ Pre t st) (K := Post g) (step_ok hg) h1 ⟨ha, trivial⟩).1
    obtain ⟨r, k1, k2, ⟨n, k3⟩, ⟨l, k4⟩, k5, k6, k7, k8, k9, k10⟩ := main hbb h2
    obtain ⟨r', q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := h3 r k1 (by rw [k2]; exact he)
    exact ⟨r', q1, q2.trans k2, ⟨n, q3.trans k3⟩, ⟨l, q3.trans k4⟩, q4.trans k5, q9.trans k6, q5.trans k7, q6.trans k8, q7.trans k9, q8.trans k10⟩
  cases h with
  | micro => exact main hb0 hp
  | sync => exact syn hb0 hp
  | tick => exact syn hb0 hp

/-- **req reactivity.error.effect-no-boundary** and **req reactivity.error.effect-no-boundary-ends-flush**.
  During a flush performed by `h` (`flushSync()`, `tick()` or the microtask flush), the function of effect
  `f.e` throws `x`; the effect is not destroyed and no live boundary is among its ancestors (`st1` is the
  state at the throw, `hp` says that the flush has come to it, not through a call of user code that can catch
  the exception, that is, a nested `flushSync()`, which is itself such a flush). Then

  * the operation ends with `x`: `flushSync()` throws it, the promise of `tick()` is rejected with it, and in
    the microtask it is uncaught (`How.obs`);
  * the events between the throw and the end are only the drops of the batch: no effect runs, no teardown and
    no boundary is called;
  * nothing is left scheduled, and the failing effect keeps the dependencies that its run had read (`f.acc`). -/
theorem effect_no_boundary (hg : g.x.Acyclic) {st0 st1 : BS V X R} {h : How} {f : Fr V X} {fs : List (Fr V X)} {x : Err X} (hb : Bs g st0)
    (hp : Path g ET (h.task, h.start st0) (.exec (.throw x), st1)) (hs : st1.m.stk = f :: fs)
    (hd : st1.m.dead f.e = false) (hn : NoLive g st1 (some f.e)) :
    ∃ s n, (∀ fuel, n ≤ fuel → runOp g fuel (.flush h) st0 = some (s, h.obs (some x))) ∧
      (∃ k, s.log = st1.log ++ List.replicate k .dropped) ∧ (∃ l, s.log = l ++ [.dropped]) ∧ s.m.sched = [] ∧ s.tasks = st1.tasks ∧ s.m.d = st1.m.d ∧
      (∃ r, s.m.effs f.e = some r ∧ r.dead = false ∧ r.ran = true ∧ r.deps = f.acc) ∧ (∀ e, e ≠ f.e → s.m.effs e = st1.m.effs e) := by
  have hb1 : Bs g st1 := (path_pre g (J := fun t st => Bs g st ∧ Pre t st) (K := Post g) (step_ok hg) hp ⟨start_bs hb h, by cases h <;> trivial⟩).1
  have ht := throw_none hb1 hs hd hn x
  obtain ⟨s, h1, h2, h3, h4, h5, _, h7, h8, h9, _⟩ := flush_throws hg hb hp ht (by simp [BS.throwing])
  obtain ⟨n, hn⟩ := runOp_flush (h := h) h1
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb1.stk f.e (by rw [hs]; simp))
  have hrd : r.dead = false := by unfold MS.dead at hd; rw [hr] at hd; exact hd
  obtain ⟨_, _, _, _, p5, _, ⟨r', p1, p2, p3, _⟩, p4⟩ := popRun_pg hg hb1.good hb1.vi hb1.ti hs hr st1.log
  refine ⟨settleB s, n, by rw [h2] at hn; exact hn, h3, h4, h5, h9, h8.trans p5, ⟨r', ?_, p2.trans hrd, p3 hrd⟩, fun e he => ?_⟩
  · show s.m.effs f.e = _; rw [h7]; exact p1
  · show s.m.effs e = _; rw [h7]; exact p4 e he

/-- A later flush with nothing new runs nothing (req reactivity.error.effect-no-boundary-ends-flush): with no
  effect scheduled and no boundary task, `flushSync()`, `tick()` and the microtask flush run no effect and
  call no teardown, and change neither signals nor effects. -/
theorem idle_flush {st : BS V X R} (h1 : st.m.sched = []) (h2 : st.tasks = []) (h3 : st.err = none) (h : How) :
    ∃ s, (∀ fuel, 3 ≤ fuel → runOp g fuel (.flush h) st = some (s, .returned)) ∧ s.m.effs = st.m.effs ∧ s.m.d = st.m.d ∧ s.m.sched = [] ∧
      s.log = (h.start st).log := by
  have syn : goB g 3 .sync st = some st := by
    show (stepB g .sync st).interp (goB g 2) = _
    rw [step_sync, interp_seqE, interp_perform]
    have : goB g 2 .tasks st = some st := by
      show (stepB g .tasks st).interp (goB g 1) = _
      rw [step_tasks, h2]; rfl
    rw [this]; simp [seqO, h3, h1]
  have fl : ∀ a : BS V X R, a.m.sched = [] → goB g 3 .flush a = some (a.up (fun m => { m with bopen := false })) := by
    intro a ha
    show (stepB g .flush a).interp (goB g 2) = _
    rw [step_flush]; simp only [ha, ↓reduceIte, interp_done]
  cases h with
  | micro =>
    refine ⟨settleB ((startBatch st).up (fun m => { m with bopen := false })), fun fuel hf => ?_, ?_, ?_, ?_, rfl⟩
    · have hh : (startBatch st).m = st.m := by unfold startBatch; split <;> rfl
      have he : (startBatch st).err = none := by unfold startBatch; split <;> exact h3
      have := goB_mono g hf (fl (startBatch st) (by rw [hh]; exact h1))
      simp only [runOp, How.task]; rw [this]; simp [How.obs, BS.up, he]
    all_goals (unfold startBatch; split <;> first | rfl | exact h1)
  | sync => exact ⟨settleB st, fun fuel hf => by simp only [runOp, How.task]; rw [goB_mono g hf syn]; simp [How.obs, h3], rfl, rfl, h1, rfl⟩
  | tick => exact ⟨settleB st, fun fuel hf => by simp only [runOp, How.task]; rw [goB_mono g hf syn]; simp [How.obs, h3], rfl, rfl, h1, rfl⟩

/-! ### Exceptions of teardowns -/

/-- **req reactivity.error.teardown** (first sentence). RunTeardown of effect `e`, whose teardown throws `x`:
  the teardown is called, and `x` is passed to InvokeErrorBoundary with the parent of `e`, so to the nearest
  live boundary among the ancestors of `e` (`up_nearest`), not to `e` itself, which can be a boundary. -/
theorem teardown_invokes {st : BS V X R} {e : Nat} {r : ER V X} {x : X} (hr : st.m.effs e = some r) (ht : r.td.isSome = true) (hx : st.tx e = some x) :
    run g (.tear e) st = run g (.invoke (.user x) r.parent) ((st.up (teardownE g.mg e)).emit (.td e)) := by
  rw [run_eq, step_tear, hr]; simp only [ht, ↓reduceIte, hx, interp_perform]

/-- InvokeErrorBoundary from a live effect with a nearest live boundary that has completed its first run. -/
theorem invoke_nearest {st : BS V X R} {a b : Nat} (x : Err X) (hd : st.m.dead a = false) (hn : Nearest g st (some a) b) (hr : ranB st.m b = true) :
    run g (.invoke x (some a)) st = (run g (.handle b x) st).bind (fun s => match s.err with
      | none => some s
      | some y => run g (.up y (parentOf s.m b)) (s.throwing none)) := by
  rw [run_eq, step_invoke]; simp only [hd, Bool.false_eq_true, ↓reduceIte, interp_perform]
  rw [up_nearest x hn, up_live x hn.spec.1]; simp [hr]

/-- InvokeErrorBoundary without a live boundary throws. -/
theorem invoke_none {st : BS V X R} {a : Option Nat} (x : Err X) (hd : ∀ p, a = some p → st.m.dead p = false) (hn : NoLive g st a) :
    run g (.invoke x a) st = some (st.throwing (some x)) := by
  rw [run_eq, step_invoke]
  cases a with
  | none => rw [interp_perform]; exact up_none x hn
  | some p => simp only [hd p rfl, Bool.false_eq_true, ↓reduceIte, interp_perform]; exact up_none x hn

/-- **req reactivity.error.teardown** (second sentence), one step: when the exception of the teardown of a
  child `c` has been handled (the destruction of `c` ends normally), the destruction goes on with the other
  children. `teardowns_run` (`Pkg07Reactivity04Destroy.lean`) states it for all the teardowns of a
  destruction. -/
theorem kids_continue {st s : BS V X R} {c : Nat} {cs : List Nat} (hk : kindOf g st.m c ≠ some .root) (hr : run g (.destroy c) st = some s)
    (he : s.err = none) : run g (.kids (c :: cs)) st = run g (.kids cs) s := by
  rw [run_eq, step_kids]; simp only [hk, ↓reduceIte]
  rw [interp_seqE, interp_perform, hr]; simp [seqO, he]

/-- **req reactivity.error.teardown-no-boundary.** An operation `t` that destroys or re-runs effects (the
  function that `$effect.root` returned or `unmount`: `t = .destroy e`; a flush: `.sync` or `.flush`; a re-run:
  `.run e`) comes to the teardown of effect `c`, which throws `x`, and no live boundary is among the ancestors
  of `c`. Then `t` ends with `x`, and the teardown of `c` is the last thing that it does: no other teardown,
  in particular none of those that the destruction had not run yet, is called. (With a destroyed parent,
  step 1 of sec-invokeerrorboundary discards the exception.) -/
theorem teardown_no_boundary {t : T V X} {st0 st : BS V X R} {c : Nat} {r : ER V X} {x : X} (hp : Path g ET (t, st0) (.tear c, st))
    (hr : st.m.effs c = some r) (ht : r.td.isSome = true) (hx : st.tx c = some x)
    (hd : ∀ p, r.parent = some p → st.m.dead p = false) (hn : NoLive g st r.parent) :
    ∃ s, run g t st0 = some s ∧ s.err = some (.user x) ∧ ∃ n, s.log = st.log ++ [.td c] ++ List.replicate n .dropped := by
  have form := teardownE_effs (g := g) hr
  have h1 : run g (.tear c) st = some (((st.up (teardownE g.mg c)).emit (.td c)).throwing (some (.user x))) := by
    rw [teardown_invokes hr ht hx]
    refine invoke_none _ (fun p hp => ?_) (hn.congr (fun a => ?_) (fun a => ?_))
    · exact ((form p).2.2).trans (hd p hp)
    · exact (form a).1 st.dying
    · exact (form a).2.1
  obtain ⟨s, h2, h3⟩ := path_throws g hp h1 (by simp [BS.throwing])
  exact ⟨s, h2, h3.err, h3.log⟩

end SvelteReactivity.Pkg07Reactivity04
