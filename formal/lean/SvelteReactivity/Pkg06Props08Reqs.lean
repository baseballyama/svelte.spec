/-
  Annex D.1, package 06-props-08: the requirements on the calls of the callback of
  `$inspect(...).with(...)` (sec-inspect-rune-client).

  * `with_init` (inspect.with.init); `op_runs`, `with_update` (inspect.with.update); `callback_evaluation`,
    `callback_paired`, `callback_untracked` (inspect.with.callback-evaluation); `exception_stays`,
    `exception_first`, `exception_recovers` (inspect.exception); `method_quiet`, `method_once`,
    `method_none`, `method_ends` (inspect.array-method).

  The theorems about a change hold for every state of the system, so for a change that an event
  handler, the script, an effect during a flush, or a function called by any of them makes.

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-set, sec-markreactions,
  sec-reactivity-effect-kinds, sec-untrack.
-/
import SvelteReactivity.Pkg06Props08Calls

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-! ### One run -/

/-- What a run of the eager effect that calls the callback goes through (sec-evaluateinspect): the
  inspected values and the memory and values of the sources after them; the copies; the value of the
  callback expression; and the function that it is. -/
structure Path (P : Type) where
  vals : List (XJ P)
  h1 : H P
  σ1 : Nat → SV P
  cs : List (XJ P)
  h2 : H P
  σ2 : Nat → SV P
  fv : XJ P
  h3 : H P
  σ3 : Nat → SV P
  f : Nat

/-- The run from the memory `h` and the values `σ` completes steps 3.a, 3.c and the evaluation of the
  callback expression, as `p` says (sec-evaluateinspect). -/
structure Completes (C : Ctx P) (I : Inspect P) (h : H P) (σ : Nat → SV P) (p : Path P) : Prop where
  form : I.withType = true
  thunk : ((I.thunk h).exec (eqs C.E) σ).1 = .ok p.vals p.h1 ∧ ((I.thunk h).exec (eqs C.E) σ).2.2 = p.σ1
  snap : ((snapC C p.vals p.h1).exec (eqs C.E) p.σ1).1 = .ok p.cs p.h2 ∧ ((snapC C p.vals p.h1).exec (eqs C.E) p.σ1).2.2 = p.σ2
  expr : ((untrack (C.E.fns I.inspector .undef []) p.h2).exec (eqs C.E) p.σ2).1 = .ok p.fv p.h3 ∧
    ((untrack (C.E.fns I.inspector .undef []) p.h2).exec (eqs C.E) p.σ2).2.2 = p.σ3
  fn : I.fnOf p.fv = some p.f

/-- The events of a run that completes: the inspected expressions, the callback expression, and one
  call of its value with the type and the copies (sec-evaluateinspect). -/
theorem Completes.evs {C : Ctx P} {I : Inspect P} {h : H P} {σ : Nat → SV P} {p : Path P} (c : Completes C I h σ p) (i : Nat) (b : Bool) :
    (inspRun C i I b h σ).evs = [.thunk i, .cbExpr i, .call i p.f (typeOf I b :: p.cs) p.h3] := by
  unfold inspRun
  simp only [c.thunk.1, c.thunk.2, c.snap.1, c.snap.2, c.form, ↓reduceIte, c.expr.1, c.expr.2, c.fn]
  split <;> rfl

/-- **`$inspect(...).with(callback)` calls the callback at once, with "init" (inspect.with.init).** In
  every state of the system, when the inspected expressions, their copies and the callback expression
  complete, evaluating the expression adds to the trace exactly one evaluation of the inspected
  expressions, one of the callback expression, and one call of the callback with `"init"` followed by
  the copies of the values. The rest of the program (`k`) runs after that, from the state that the
  call left; if the callback throws, it receives the exception. -/
theorem with_init (C : Ctx P) (fl : W P → Option Err × W P) (I : Inspect P) (k : Except Err (XJ P) → Code P) (w : W P)
    (p : Path P) (c : Completes C I (w.enter .eager) w.σ p) :
    ∃ r w', runCode C fl (.inspect I k) w = runCode C fl (k r) w' ∧
      w'.trace = w.trace ++ [.thunk w.insps.length, .cbExpr w.insps.length,
        .call w.insps.length p.f (.prim I.tInit :: p.cs) p.h3] ∧
      r = (match ((untrack (C.E.fns p.f .undef (.prim I.tInit :: p.cs)) p.h3).exec (eqs C.E) p.σ3).1 with
        | .ok _ _ => .ok .undef | .err e _ => .error e) := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · have h : (evalInspect C I w).2.trace = w.trace ++ (inspRun C w.insps.length I true (w.enter .eager) w.σ).evs := by
      unfold evalInspect; dsimp only
      split <;> (rename_i heq; rw [← congrArg (fun z => z.2.trace) heq]; rfl)
    rw [h, c.evs]; rfl
  · have h : (evalInspect C I w).1 = match (inspRun C w.insps.length I true (w.enter .eager) w.σ).exc with
        | none => .ok .undef | some e => .error e := by
      unfold evalInspect; dsimp only
      split <;> (rename_i heq; have h2 := congrArg Prod.fst heq; change (inspRun C w.insps.length I true (w.enter .eager) w.σ).exc = _ at h2; rw [h2])
    rw [h]
    unfold inspRun
    simp only [c.thunk.1, c.thunk.2, c.snap.1, c.snap.2, c.form, ↓reduceIte, c.expr.1, c.expr.2, c.fn, typeOf]
    generalize ((untrack (C.E.fns p.f .undef (.prim I.tInit :: p.cs)) p.h3).exec (eqs C.E) p.σ3) = d
    obtain ⟨r, _, _⟩ := d
    cases r <;> rfl

/-- **The callback expression is evaluated once in each run, after the inspected expressions and before
  the call of its value (inspect.with.callback-evaluation).** For every run, initial or not: either the
  inspected expressions or their copies throw, and the callback expression is not evaluated; or it is
  evaluated once, from the memory that the copies left, inside Untrack, and it throws or its value is
  not callable, and there is no call; or its value is the function `f`, which is called once, from the
  memory that this evaluation left. -/
theorem callback_evaluation (C : Ctx P) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P) (hw : I.withType = true) :
    ((inspRun C i I b h σ).evs = [.thunk i] ∧
      ((∃ e h1, ((I.thunk h).exec (eqs C.E) σ).1 = .err e h1) ∨ ∃ vals h1 e h2, ((I.thunk h).exec (eqs C.E) σ).1 = .ok vals h1 ∧
        ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).1 = .err e h2)) ∨
    ∃ vals h1 cs h2 σ2, ((I.thunk h).exec (eqs C.E) σ).1 = .ok vals h1 ∧
      ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).1 = .ok cs h2 ∧
      ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.2 = σ2 ∧
      (((inspRun C i I b h σ).evs = [.thunk i, .cbExpr i] ∧ (inspRun C i I b h σ).exc.isSome = true ∧
          ∀ fv h3 f, ((untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E) σ2).1 = .ok fv h3 → I.fnOf fv ≠ some f) ∨
        ∃ fv h3 f, ((untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E) σ2).1 = .ok fv h3 ∧ I.fnOf fv = some f ∧
          (inspRun C i I b h σ).evs = [.thunk i, .cbExpr i, .call i f (typeOf I b :: cs) h3]) := by
  unfold inspRun
  dsimp only
  cases ht : ((I.thunk h).exec (eqs C.E) σ).1 with
  | err e h1 => exact Or.inl ⟨rfl, Or.inl ⟨e, h1, rfl⟩⟩
  | ok vals h1 =>
    dsimp only
    cases hs : ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).1 with
    | err e h2 => exact Or.inl ⟨rfl, Or.inr ⟨vals, h1, e, h2, rfl, hs⟩⟩
    | ok cs h2 =>
      refine Or.inr ⟨vals, h1, cs, h2, _, rfl, hs, rfl, ?_⟩
      simp only [hw, ↓reduceIte]
      cases hc : ((untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E) ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.2).1 with
      | err e h3 => exact Or.inl ⟨rfl, rfl, fun _ _ _ hh => by cases hh⟩
      | ok fv h3 =>
        dsimp only
        cases hf : I.fnOf fv with
        | none => exact Or.inl ⟨rfl, rfl, fun _ _ _ hh => by cases hh; rw [hf]; simp⟩
        | some f =>
          refine Or.inr ⟨fv, h3, f, rfl, hf, ?_⟩
          dsimp only
          split <;> rfl

/-- **Every call has its own evaluation of the callback expression (inspect.with.callback-evaluation).** In
  the trace of every program, whatever its `$inspect` expressions, effects, flushes and Array methods,
  the events of the `$inspect` effects come in whole runs (`Block`): a call of the callback of a `.with`
  form is always immediately preceded by one evaluation of its callback expression, and that by one
  evaluation of its inspected expressions. -/
theorem callback_paired (C : Ctx P) (B : Nat → Code P) (n : Nat) (c : Code P) (w : W P) :
    ∃ l, (runCode C (flushN C B n) c w).2.trace = w.trace ++ l ∧ Blocks (runCode C (flushN C B n) c w).2.form l := by
  obtain ⟨l, h1, h2, _⟩ := (program_pres C B n c w).trace
  exact ⟨l, h1, h2⟩

theorem tracked_untrack {E : Env P} (hQ : EnvQuiet E) (f : Nat) (t : XJ P) (args : List (XJ P)) (h : H P) (σ : Nat → SV P) :
    Prg.Act.tracked ((untrack (E.fns f t args) h).exec (eqs E) σ).2.1 = [] :=
  Prg.NoGet.tracked _ _ _ (Quiet.untrack_noGet (hQ.fns f t args) h)

/-- **The callback expression and the callback are untracked (inspect.with.callback-evaluation).** The
  dependencies of a run are the sources that the inspected expressions and the copy of their values
  read: neither the callback expression nor the callback adds one, whatever they read, when user
  functions respect Untracking (`EnvQuiet`). -/
theorem callback_untracked (C : Ctx P) (hQ : EnvQuiet C.E) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P) :
    (inspRun C i I b h σ).deps = Prg.Act.tracked ((I.thunk h).exec (eqs C.E) σ).2.1 ++
      (match ((I.thunk h).exec (eqs C.E) σ).1 with
        | .ok vals h1 => Prg.Act.tracked ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.1
        | .err _ _ => []) := by
  unfold inspRun
  dsimp only
  split
  · simp [*]
  · split
    · simp [*]
    · split
      · split
        · simp [*, tracked_untrack hQ]
        · split
          · simp [*, tracked_untrack hQ]
          · split <;> simp [*, tracked_untrack hQ]
      · split <;> simp [*, tracked_untrack hQ]

/-! ### A change runs the dirty effects, once each -/

theorem runDirty_append (C : Ctx P) : ∀ (a b : List Nat) (w : W P),
    runDirty C (a ++ b) w = match runDirty C a w with | (some e, w') => (some e, w') | (none, w') => runDirty C b w'
  | [], b, w => rfl
  | i :: a, b, w => by
    simp only [List.cons_append, runDirty]
    split
    · exact runDirty_append C a b w
    · split
      · split
        · rfl
        · exact runDirty_append C a b _
      · exact runDirty_append C a b w

/-- The runs of the `$inspect`, from any state, do not change a signal that exists (the callback and the inspected
  expressions assign no state that they did not create, which would throw, inspect.unsafe-mutation). -/
def Calm (C : Ctx P) (I : Inspect P) : Prop :=
  ∀ i b (w : W P), w.h.nsrc ≤ (inspRun C i I b (w.enter .eager) w.σ).h.nsrc ∧
    ∀ s, s < w.h.nsrc → M.resolve (inspRun C i I b (w.enter .eager) w.σ).h s ((inspRun C i I b (w.enter .eager) w.σ).val s) = M.resolve w.h s (w.σ s)

/-- The `$inspect` effects other than `i` are calm. -/
def CalmOthers (C : Ctx P) (i : Nat) (w : W P) : Prop := ∀ (j : Nat) (y : Insp P), j ≠ i → w.insps[j]? = some y → Calm C y.I

/-- What runs of other `$inspect` effects leave of the state (sec-reactivity-effect-kinds). -/
structure Aside (C : Ctx P) (i : Nat) (w w' : W P) : Prop where
  deferred : w'.deferred = w.deferred
  insp : w'.insps[i]? = w.insps[i]?
  forms : ∀ (j : Nat) (y : Insp P), w'.insps[j]? = some y → ∃ z, w.insps[j]? = some z ∧ z.I = y.I
  ders : w'.ders = w.ders
  trace : ∃ l, w'.trace = w.trace ++ l ∧ ∀ e ∈ l, e.insp ∧ ¬ e.of i
  cur : CalmOthers C i w → w.h.nsrc ≤ w'.h.nsrc ∧ ∀ s, s < w.h.nsrc → w'.cur s = w.cur s

theorem Aside.refl (C : Ctx P) (i : Nat) (w : W P) : Aside C i w w :=
  ⟨rfl, rfl, fun _ y h => ⟨y, h, rfl⟩, rfl, ⟨[], by simp, by simp⟩, fun _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩

theorem Aside.calm {C : Ctx P} {i : Nat} {w w' : W P} (a : Aside C i w w') (h : CalmOthers C i w) : CalmOthers C i w' := by
  intro j y hj hy
  obtain ⟨z, h1, h2⟩ := a.forms j y hy
  rw [← h2]; exact h j z hj h1

theorem Aside.trans {C : Ctx P} {i : Nat} {w1 w2 w3 : W P} (a : Aside C i w1 w2) (b : Aside C i w2 w3) : Aside C i w1 w3 := by
  refine ⟨b.deferred.trans a.deferred, b.insp.trans a.insp, fun j y hy => ?_, b.ders.trans a.ders, ?_, fun h => ?_⟩
  · obtain ⟨z, h1, h2⟩ := b.forms j y hy
    obtain ⟨u, h3, h4⟩ := a.forms j z h1
    exact ⟨u, h3, h4.trans h2⟩
  · obtain ⟨l1, e1, q1⟩ := a.trace
    obtain ⟨l2, e2, q2⟩ := b.trace
    refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact q1 e he
    · exact q2 e he
  · obtain ⟨h1, h2⟩ := a.cur h
    obtain ⟨h3, h4⟩ := b.cur (a.calm h)
    exact ⟨Nat.le_trans h1 h3, fun s hs => (h4 s (Nat.lt_of_lt_of_le hs h1)).trans (h2 s hs)⟩

theorem runInsp_aside (C : Ctx P) (i j : Nat) (hij : j ≠ i) (x : Insp P) (w : W P) (hx : w.insps[j]? = some x) :
    Aside C i w (runInsp C j x w).2 := by
  have hlt := lt_of_some hx
  have hget : ∀ k, (runInsp C j x w).2.insps[k]? = if k = j then some _ else w.insps[k]? := fun k => lset_get _ _ _ _ hlt
  refine ⟨rfl, by rw [hget, ite_eq_right (Ne.symm hij)], fun k y hy => ?_, rfl, ⟨_, rfl, fun e he => ?_⟩, fun h => ?_⟩
  · by_cases hk : k = j
    · subst hk
      refine ⟨x, hx, ?_⟩
      have := (hget k).trans (ite_eq_left rfl)
      rw [this] at hy; cases hy; rfl
    · rw [hget, ite_eq_right hk] at hy; exact ⟨y, hy, rfl⟩
  · have h := (inspRun_block C j x.I x.initial (w.enter .eager) w.σ).of e he
    refine ⟨h.2, fun h2 => hij ?_⟩
    have h1 := h.1
    cases e <;> simp only [Ev.of] at h1 h2 <;> omega
  · exact h j x hij hx j x.initial w

theorem runDirty_aside (C : Ctx P) (i : Nat) : ∀ (is : List Nat) (w : W P), i ∉ is → Aside C i w (runDirty C is w).2
  | [], w, _ => Aside.refl C i w
  | j :: is, w, hi => by
    have hij : j ≠ i := fun h => hi (by rw [h]; exact List.mem_cons_self)
    have his : i ∉ is := fun h => hi (List.mem_cons_of_mem _ h)
    unfold runDirty
    split
    · exact runDirty_aside C i is w his
    · rename_i x hx
      split
      · have h1 := runInsp_aside C i j hij x w hx
        split
        · rename_i heq; rw [heq] at h1; exact h1
        · rename_i heq; rw [heq] at h1; exact h1.trans (runDirty_aside C i is _ his)
      · exact runDirty_aside C i is w his

/-- The `$inspect` number `i`, with the record `x`, is dirty in `w` (sec-isdirty) and stays so while the
  others run: a source that it depends on has changed, or a derived that it depends on has another
  value and the others are calm. -/
def Hit (C : Ctx P) (i : Nat) (x : Insp P) (w : W P) : Prop :=
  x.rcd.stale = true ∨
    (CalmOthers C i w ∧ ∃ d ∈ x.rcd.deps, w.isDer d = true ∧ d < w.h.nsrc ∧ svEq C.E.O (w.cur d) (x.rcd.seen d) = false)

theorem Hit.needs {C : Ctx P} {i : Nat} {x : Insp P} {w w' : W P} (h : Hit C i x w) (a : Aside C i w w') : needs C.E w' x.rcd = true := by
  unfold Pkg06Props08.needs
  rcases h with h | ⟨h, d, h1, h2, h3, h4⟩
  · simp [h]
  · rw [Bool.or_eq_true]; right
    rw [List.any_eq_true]
    refine ⟨d, h1, ?_⟩
    have : w'.isDer d = true := by unfold W.isDer; rw [a.ders]; exact h2
    rw [this, (a.cur h).2 d h3, h4]; rfl

/-- From the state `w` to the state `w'`, the `$inspect` number `i` with the record `x` runs exactly once
  (inspect.with.update): in the state `w1`, which the runs of the `$inspect` effects created before it
  leave, and after it there are only runs of others. The program does nothing, and no user effect runs, before,
  between or after these runs. When the others are calm, every signal has the value that it has in
  `w`. The exception of the run, if any, is `exc`. -/
def OneRun (C : Ctx P) (i : Nat) (x : Insp P) (exc : Option Err) (w w' : W P) : Prop :=
  ∃ (w1 : W P) (l1 l2 : List (Ev P)), w1 = (runDirty C (List.range i) w).2 ∧ w1.insps[i]? = some x ∧ (inspRun C i x.I x.initial (w1.enter .eager) w1.σ).exc = exc ∧
    w1.trace = w.trace ++ l1 ∧ w'.trace = w1.trace ++ (inspRun C i x.I x.initial (w1.enter .eager) w1.σ).evs ++ l2 ∧
    (∀ e ∈ l1 ++ l2, e.insp ∧ ¬ e.of i) ∧
    (CalmOthers C i w → w.h.nsrc ≤ w1.h.nsrc ∧ ∀ s, s < w.h.nsrc → w1.cur s = w.cur s) ∧
    w'.insps[i]? = some ⟨x.I, x.initial && !(inspRun C i x.I x.initial (w1.enter .eager) w1.σ).done,
      ⟨(inspRun C i x.I x.initial (w1.enter .eager) w1.σ).deps, fun s => M.resolve (inspRun C i x.I x.initial (w1.enter .eager) w1.σ).h s
        ((inspRun C i x.I x.initial (w1.enter .eager) w1.σ).val s), false⟩⟩

theorem range_split {i n : Nat} (h : i < n) : List.range n = List.range i ++ i :: List.range' (i + 1) (n - (i + 1)) := by
  have h1 : n = i + (1 + (n - (i + 1))) := by omega
  generalize n - (i + 1) = d at h1 ⊢
  rw [h1, List.range_eq_range', List.range_eq_range', ← List.range'_append_1, Nat.zero_add, Nat.add_comm 1 d, List.range'_succ]

/-- The loop over the eager effects runs a dirty one exactly once (sec-reactivity-effect-kinds). -/
theorem runDirty_once (C : Ctx P) (i : Nat) (x : Insp P) (w : W P) (hx : w.insps[i]? = some x) (hh : Hit C i x w)
    (hok : (runDirty C (List.range w.insps.length) w).1 = none) :
    OneRun C i x none w (runDirty C (List.range w.insps.length) w).2 := by
  have hab := range_split (lt_of_some hx)
  generalize List.range' (i + 1) (w.insps.length - (i + 1)) = b at hab
  have hnd : (List.range i ++ i :: b).Nodup := by rw [← hab]; exact List.nodup_range
  have ha : i ∉ List.range i := by simp
  have hb : i ∉ b := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  rw [hab, runDirty_append] at hok ⊢
  have a1 := runDirty_aside C i (List.range i) w ha
  unfold OneRun
  generalize runDirty C (List.range i) w = q at hok a1 ⊢
  obtain ⟨o, w1⟩ := q
  cases o with
  | some e => cases hok
  | none =>
    dsimp only at hok a1 ⊢
    have hx1 : w1.insps[i]? = some x := a1.insp.trans hx
    have hn := hh.needs a1
    unfold runDirty at hok ⊢
    simp only [hx1, hn, ↓reduceIte] at hok ⊢
    cases hr : runInsp C i x w1 with
    | mk o w2 =>
      rw [hr] at hok
      cases o with
      | some e => cases hok
      | none =>
        dsimp only at hok ⊢
        have b1 := runDirty_aside C i b w2 hb
        obtain ⟨l1, t1, q1⟩ := a1.trace
        obtain ⟨l2, t2, q2⟩ := b1.trace
        have hw2 : w2 = (runInsp C i x w1).2 := by rw [hr]
        have hexc : (inspRun C i x.I x.initial (w1.enter .eager) w1.σ).exc = none := congrArg Prod.fst hr
        refine ⟨w1, l1, l2, rfl, hx1, hexc, t1, ?_, fun e he => ?_, a1.cur, ?_⟩
        · rw [t2, hw2]; rfl
        · rcases List.mem_append.mp he with he | he
          · exact q1 e he
          · exact q2 e he
        · rw [b1.insp, hw2]
          exact (lset_get _ _ _ _ (lt_of_some hx1)).trans (ite_eq_left rfl)

/-- An operation that the program performs changes a signal that the `$inspect` number `i` depends on
  (sec-set, sec-markreactions): the source `s`, or a derived `d` whose value, after the operation, is
  not the one that the last run read. -/
def Affects {α : Type} (C : Ctx P) (m : M P α) (w : W P) (i : Nat) (x : Insp P) : Prop :=
  (∃ s ∈ changes (eqs C.E) w.σ (m w.h), s ∈ x.rcd.deps) ∨
    (changes (eqs C.E) w.σ (m w.h) ≠ [] ∧ CalmOthers C i w ∧ ∃ d ∈ x.rcd.deps, w.isDer d = true ∧ d < (after C.E m w).h.nsrc ∧
      svEq C.E.O ((after C.E m w).cur d) (x.rcd.seen d) = false)

theorem after_calm {α : Type} {C : Ctx P} {m : M P α} {i : Nat} {w : W P} (h : CalmOthers C i w) : CalmOthers C i (after C.E m w) := by
  intro j y hj hy
  simp only [after, List.getElem?_map, Option.map_eq_some_iff] at hy
  obtain ⟨z, h1, h2⟩ := hy
  subst h2; exact h j z hj h1

theorem Affects.hit {α : Type} {C : Ctx P} {m : M P α} {w : W P} {i : Nat} {x : Insp P} (h : Affects C m w i x) :
    changes (eqs C.E) w.σ (m w.h) ≠ [] ∧ Hit C i { x with rcd := x.rcd.mark (changes (eqs C.E) w.σ (m w.h)) } (after C.E m w) := by
  rcases h with ⟨s, h1, h2⟩ | ⟨h1, h2, d, h3, h4, h5, h6⟩
  · refine ⟨fun h => (by rw [h] at h1; cases h1), Or.inl ?_⟩
    simp only [Rec.mark, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨s, h2, h1⟩
  · exact ⟨h1, Or.inr ⟨after_calm h2, d, h3, h4, h5, h6⟩⟩

/-- **A change runs the `$inspect` synchronously, exactly once (inspect.with.update).** In every state of
  the system in which no mutating Array method runs (in an event handler, in the script, in an effect
  during a flush: `w` is any state), an operation of the program that changes a signal on which the
  `$inspect` number `i` depends runs it exactly once before the operation returns: the events that the
  operation adds to the trace are those of this run and of runs of other `$inspect` effects. The
  program does nothing in between and no user effect runs. The operation returns its own result. If a
  callback throws, see `unsafe_in_callback`. -/
theorem op_runs {α : Type} (C : Ctx P) (m : M P α) (w : W P) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x)
    (hd : w.deferred = false) (ha : Affects C m w i x) (hok : (settle C (after C.E m w)).1 = none) :
    (opStep C m w).1 = Res.out ((m w.h).exec (eqs C.E) w.σ).1 ∧
    OneRun C i { x with rcd := x.rcd.mark (changes (eqs C.E) w.σ (m w.h)) } none (after C.E m w) (opStep C m w).2 := by
  obtain ⟨hne, hh⟩ := ha.hit
  have hx' := after_get C.E m w i x hx
  have hd' : (after C.E m w).deferred = false := hd
  have he : settle C (after C.E m w) = runDirty C (List.range (after C.E m w).insps.length) (after C.E m w) := by
    unfold settle; rw [hd']; rfl
  have h1 := runDirty_once C i _ _ hx' hh (by rw [← he]; exact hok)
  rw [← he] at h1
  unfold opStep
  dsimp only
  rw [ite_eq_right hne]
  generalize hz : settle C (after C.E m w) = z at hok h1
  obtain ⟨o, w'⟩ := z
  cases o with
  | some e => cases hok
  | none => exact ⟨rfl, h1⟩

/-- **The callback is called with "update" and the new values (inspect.with.update).** In the situation of
  `op_runs`, when the run completes (`Completes`, from the state `w1` in which it starts, after the
  `$inspect` effects created before it; every signal has its new value there), the operation adds
  exactly one call of the callback of the `$inspect` number `i`: with `"update"` (when an earlier run has called the callback, `initial` is false) followed
  by the copies of the values that the inspected expressions have there. -/
theorem with_update {α : Type} (C : Ctx P) (m : M P α) (w : W P) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x)
    (hd : w.deferred = false) (ha : Affects C m w i x) (hok : (settle C (after C.E m w)).1 = none) (hi : x.initial = false)
    (w1 : W P) (hw1 : w1 = (runDirty C (List.range i) (after C.E m w)).2) (p : Path P) (hc : Completes C x.I (w1.enter .eager) w1.σ p) :
    ∃ (l1 l2 : List (Ev P)),
      (CalmOthers C i w → ∀ s, s < (after C.E m w).h.nsrc → w1.cur s = (after C.E m w).cur s) ∧
      (opStep C m w).2.trace = w.trace ++ l1 ++ [.thunk i, .cbExpr i, .call i p.f (.prim x.I.tUpdate :: p.cs) p.h3] ++ l2 ∧
      ∀ e ∈ l1 ++ l2, e.insp ∧ ¬ e.of i := by
  obtain ⟨_, _, l1, l2, e1, _, _, t1, t2, q, hcur, _⟩ := op_runs C m w i x hx hd ha hok
  rw [← hw1] at e1
  have e1 := e1.symm
  subst e1
  have ht : (after C.E m w).trace = w.trace := rfl
  rw [ht] at t1
  have hcur' : CalmOthers C i w → ∀ s, s < (after C.E m w).h.nsrc → w1.cur s = (after C.E m w).cur s := fun h => (hcur (after_calm h)).2
  refine ⟨l1, l2, hcur', ?_, q⟩
  rw [t2, t1]
  dsimp only
  rw [hc.evs, hi]
  rfl

/-- A run that calls the callback, and any later part of a program, leave `initial` false
  (step 3.e of sec-evaluateinspect): every later call has the type `"update"`. -/
theorem update_from_then_on (C : Ctx P) (B : Nat → Code P) (n : Nat) (c : Code P) (i : Nat) (x : Insp P) (w w' : W P)
    (hx : w.insps[i]? = some x) (hw : w' = (runInsp C i x w).2) (hr : (inspRun C i x.I x.initial (w.enter .eager) w.σ).done = true) :
    ∃ y, (runCode C (flushN C B n) c w').2.insps[i]? = some y ∧ y.I = x.I ∧ y.initial = false := by
  have h1 : ∃ z : Insp P, w'.insps[i]? = some z ∧ z.I = x.I ∧ z.initial = false := by
    rw [hw]
    exact ⟨_, (lset_get _ _ _ _ (lt_of_some hx)).trans (ite_eq_left rfl), rfl, by simp [hr]⟩
  obtain ⟨z, h1, hz, hi⟩ := h1
  obtain ⟨y, h2, h3, h4, _⟩ := (program_pres C B n c w').insps i z h1
  exact ⟨y, h2, h3.trans hz, h4 hi⟩

/-! ### Exceptions of the inspected expressions -/

/-- **An exception of the inspected expressions stays inside (inspect.exception).** When the inspected
  expressions throw, the run is only their evaluation: the callback expression is not evaluated, the
  callback is not called, no exception leaves the run, `initial` keeps its value, and the
  dependencies are the sources that the expressions read before they threw. -/
theorem exception_stays (C : Ctx P) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P) (e : Err) (h1 : H P)
    (ht : ((I.thunk h).exec (eqs C.E) σ).1 = .err e h1) :
    (inspRun C i I b h σ).exc = none ∧ (inspRun C i I b h σ).evs = [.thunk i] ∧ (inspRun C i I b h σ).done = false ∧
      (inspRun C i I b h σ).deps = Prg.Act.tracked ((I.thunk h).exec (eqs C.E) σ).2.1 := by
  unfold inspRun
  simp only [ht, and_self]

/-- **The first evaluation throws (inspect.exception).** `$inspect` then completes, with the value
  undefined and without a call, and the rest of the program runs. -/
theorem exception_first (C : Ctx P) (fl : W P → Option Err × W P) (I : Inspect P) (k : Except Err (XJ P) → Code P) (w : W P)
    (e : Err) (h1 : H P) (ht : ((I.thunk (w.enter .eager)).exec (eqs C.E) w.σ).1 = .err e h1) :
    ∃ w', runCode C fl (.inspect I k) w = runCode C fl (k (.ok .undef)) w' ∧ w'.trace = w.trace ++ [.thunk w.insps.length] := by
  obtain ⟨r1, r2, _⟩ := exception_stays C w.insps.length I true _ w.σ e h1 ht
  have h1 : (evalInspect C I w).1 = .ok .undef ∧ (evalInspect C I w).2.trace = w.trace ++ [.thunk w.insps.length] := by
    unfold evalInspect; dsimp only
    split
    · rename_i heq
      refine ⟨rfl, ?_⟩
      rw [← congrArg (fun z => z.2.trace) heq, ← r2]; rfl
    · rename_i heq
      have h2 := congrArg Prod.fst heq
      change (inspRun C w.insps.length I true (w.enter .eager) w.σ).exc = _ at h2
      rw [r1] at h2; cases h2
  exact ⟨(evalInspect C I w).2, by rw [← h1.1]; rfl, h1.2⟩

/-- **The change completes, and a later evaluation that does not throw calls the callback
  (inspect.exception).** An operation `m` changes a signal that the `$inspect` number `i` depends on, and
  the inspected expressions throw. Then `m` returns its own result, as without the `$inspect`, and adds
  no call of its callback; and in the state that it leaves, an operation `m'` that changes a source `s`
  that the evaluation that threw had read runs the `$inspect` again, exactly once: `op_runs` and
  `Completes.evs` give the call, with the type that the call that was left out would have had. -/
theorem exception_recovers {α β : Type} (C : Ctx P) (m : M P α) (m' : M P β) (w : W P) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x)
    (hd : w.deferred = false) (ha : Affects C m w i x) (hok : (settle C (after C.E m w)).1 = none)
    (w1 : W P) (hw1 : w1 = (runDirty C (List.range i) (after C.E m w)).2) (e : Err) (h2 : H P)
    (ht : ((x.I.thunk (w1.enter .eager)).exec (eqs C.E) w1.σ).1 = .err e h2) :
    (opStep C m w).1 = Res.out ((m w.h).exec (eqs C.E) w.σ).1 ∧
    (∃ l, (opStep C m w).2.trace = w.trace ++ l ∧ ∀ j f args h, Ev.call j f args h ∈ l → j ≠ i) ∧
    ∃ (y : Insp P), (opStep C m w).2.insps[i]? = some y ∧ y.I = x.I ∧ y.initial = x.initial ∧
      y.rcd.deps = Prg.Act.tracked ((x.I.thunk (w1.enter .eager)).exec (eqs C.E) w1.σ).2.1 ∧
      ((∃ s ∈ changes (eqs C.E) (opStep C m w).2.σ (m' (opStep C m w).2.h), s ∈ y.rcd.deps) →
        (settle C (after C.E m' (opStep C m w).2)).1 = none →
        OneRun C i { y with rcd := y.rcd.mark (changes (eqs C.E) (opStep C m w).2.σ (m' (opStep C m w).2.h)) } none
          (after C.E m' (opStep C m w).2) (opStep C m' (opStep C m w).2).2) := by
  obtain ⟨h1, _, l1, l2, e1, _, _, t1, t2, q, _, hrec⟩ := op_runs C m w i x hx hd ha hok
  rw [← hw1] at e1
  have e1 := e1.symm
  subst e1
  obtain ⟨_, r2, r3, r4⟩ := exception_stays C i x.I x.initial _ w1.σ e h2 ht
  dsimp only at t2 hrec
  rw [r2] at t2
  refine ⟨h1, ⟨l1 ++ [.thunk i] ++ l2, ?_, fun j f args h hm hj => ?_⟩, _, hrec, rfl, ?_, r4, fun hs hok' => ?_⟩
  · rw [t2, t1]; simp only [List.append_assoc]; rfl
  · subst hj
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact (q _ (List.mem_append_left _ hm)).2 rfl
    · cases hm
    · exact (q _ (List.mem_append_right _ hm)).2 rfl
  · simp [r3]
  · exact (op_runs C m' _ i _ hrec ((opStep_pres C m w).deferred.trans hd) (Or.inl hs) hok').2

/-! ### Mutating Array methods -/

/-- During the execution of the program `c` from `w`, an operation changes the source `s` (outside the
  effects that a `flushSync()` runs): in the steps of an Array method, in the functions that it calls,
  or in a method called by them (inspect.array-method). -/
inductive Changing (C : Ctx P) (fl : W P → Option Err × W P) (s : Nat) : Code P → W P → Prop
  | here {α : Type} (m : M P α) (k : Except Err α → Code P) (w : W P) : s ∈ changes (eqs C.E) w.σ (m w.h) → Changing C fl s (.op m k) w
  | op {α : Type} (m : M P α) (k : Except Err α → Code P) (w : W P) :
      Changing C fl s (k (opStep C m w).1) (opStep C m w).2 → Changing C fl s (.op m k) w
  | say (vs : List (XJ P)) (k : Code P) (w : W P) :
      Changing C fl s k { w with trace := w.trace ++ [.say vs w.h] } → Changing C fl s (.say vs k) w
  | inspect (I : Inspect P) (k : Except Err (XJ P) → Code P) (w : W P) :
      Changing C fl s (k (evalInspect C I w).1) (evalInspect C I w).2 → Changing C fl s (.inspect I k) w
  | inner (b : Code P) (k : Except Err (XJ P) → Code P) (w : W P) :
      Changing C fl s b { w with deferred := true } → Changing C fl s (.defer b k) w
  | later (b : Code P) (k : Except Err (XJ P) → Code P) (w : W P) (r : Except Err (XJ P)) (w' : W P) :
      (r, w') = endMethod C w.deferred (runCode C fl b { w with deferred := true }).1 (runCode C fl b { w with deferred := true }).2 →
      Changing C fl s (k r) w' → Changing C fl s (.defer b k) w
  | flushed (k : Code P) (w w' : W P) : fl w = (none, w') → Changing C fl s k w' → Changing C fl s (.flush k) w

/-- While a method runs, a change marks the `$inspect` effects, which stay dirty until its end. -/
theorem changing_stale (C : Ctx P) (fl : W P → Option Err × W P) (hf : ∀ w, Pres w (fl w).2) (s i : Nat) {c : Code P} {w : W P}
    (hc : Changing C fl s c w) : ∀ x, w.deferred = true → w.insps[i]? = some x → s ∈ x.rcd.deps →
      ∃ y, (runCode C fl c w).2.insps[i]? = some y ∧ y.I = x.I ∧ y.initial = x.initial ∧ y.rcd.stale = true := by
  induction hc with
  | here m k w h =>
    intro x hd hx hs
    have h1 : opStep C m w = (Res.out ((m w.h).exec (eqs C.E) w.σ).1, after C.E m w) := by
      unfold opStep; dsimp only
      split
      · rfl
      · rw [show settle C (after C.E m w) = (none, after C.E m w) by unfold settle; rw [show (after C.E m w).deferred = true from hd]; rfl]
    obtain ⟨y, h2, h3, _, h4⟩ := (runCode_pres C fl hf (k (opStep C m w).1) (after C.E m w)).insps i _ (after_get C.E m w i x hx)
    obtain ⟨h4, _, _, h5⟩ := h4 hd
    refine ⟨y, ?_, h3, h4, h5 ?_⟩
    · unfold runCode; rw [h1] at h2 ⊢; exact h2
    · simp only [Rec.mark, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨s, hs, h⟩
  | op m k w _ ih =>
    intro x hd hx hs
    have p := opStep_pres C m w
    obtain ⟨y, h1, h2, _, h3⟩ := p.insps i x hx
    obtain ⟨h4, h5, _, _⟩ := h3 hd
    obtain ⟨z, k1, k2, k3, k4⟩ := ih y (p.deferred.trans hd) h1 (by rw [h5]; exact hs)
    exact ⟨z, k1, k2.trans h2, k3.trans h4, k4⟩
  | say vs k w _ ih => exact fun x hd hx hs => ih x hd hx hs
  | inspect I k w _ ih =>
    intro x hd hx hs
    have p := evalInspect_pres C I w
    obtain ⟨y, h1, h2, _, h3⟩ := p.insps i x hx
    obtain ⟨h4, h5, _, _⟩ := h3 hd
    obtain ⟨z, k1, k2, k3, k4⟩ := ih y (p.deferred.trans hd) h1 (by rw [h5]; exact hs)
    exact ⟨z, k1, k2.trans h2, k3.trans h4, k4⟩
  | inner b k w _ ih =>
    intro x hd hx hs
    obtain ⟨y, h1, h2, h3, h4⟩ := ih x rfl hx hs
    have p := (endMethod_pres C w.deferred (runCode C fl b { w with deferred := true }).1 (runCode C fl b { w with deferred := true }).2).trans
      (runCode_pres C fl hf (k (endMethod C w.deferred (runCode C fl b { w with deferred := true }).1 (runCode C fl b { w with deferred := true }).2).1) _)
    obtain ⟨z, k1, k2, _, k3⟩ := p.insps i y h1
    obtain ⟨k4, _, _, k5⟩ := k3 hd
    exact ⟨z, k1, k2.trans h2, k4.trans h3, k5 h4⟩
  | later b k w r w' he _ ih =>
    intro x hd hx hs
    have p := (runCode_pres C fl hf b { w with deferred := true }).method.trans
      (endMethod_pres C w.deferred (runCode C fl b { w with deferred := true }).1 (runCode C fl b { w with deferred := true }).2)
    rw [← he] at p
    obtain ⟨y, h1, h2, _, h3⟩ := p.insps i x hx
    obtain ⟨h4, h5, _, _⟩ := h3 hd
    obtain ⟨z, k1, k2, k3, k4⟩ := ih y (p.deferred.trans hd) h1 (by rw [h5]; exact hs)
    refine ⟨z, ?_, k2.trans h2, k3.trans h4, k4⟩
    unfold runCode; dsimp only; rw [← he]; exact k1
  | flushed k w w' he _ ih =>
    intro x hd hx hs
    have p := hf w
    rw [he] at p
    obtain ⟨y, h1, h2, _, h3⟩ := p.insps i x hx
    obtain ⟨h4, h5, _, _⟩ := h3 hd
    obtain ⟨z, k1, k2, k3, k4⟩ := ih y (p.deferred.trans hd) h1 (by rw [h5]; exact hs)
    refine ⟨z, ?_, k2.trans h2, k3.trans h4, k4⟩
    unfold runCode; rw [he]; exact k1

/-- **Nothing is inspected while a mutating Array method runs (inspect.array-method).** Whatever the steps
  of the method are (`body`: Gets, Sets, calls of functions that change other state, call other
  mutating methods, or call `flushSync()`), they add no event of an `$inspect` that exists when the
  method is called: its inspected expressions are not evaluated, so they never see an intermediate
  array, and its callback is not called. -/
theorem method_quiet (C : Ctx P) (B : Nat → Code P) (n : Nat) (body : Code P) (w : W P) :
    ∃ l, (runCode C (flushN C B n) body { w with deferred := true }).2.trace = w.trace ++ l ∧
      ∀ i, i < w.insps.length → ∀ e ∈ l, ¬ e.of i := by
  obtain ⟨l, h1, _, h2⟩ := (program_pres C B n body { w with deferred := true }).trace
  exact ⟨l, h1, h2 rfl⟩

/-- The end of the outermost method, when no callback throws: the result of the method, returned or
  thrown, and no method is running any more (inspect.array-method). -/
theorem method_ends {α : Type} (C : Ctx P) (r : Except Err α) (q : W P) (hok : (settle C { q with deferred := false }).1 = none) :
    (endMethod C false r q).1 = r ∧ (endMethod C false r q).2 = (settle C { q with deferred := false }).2 ∧
      (endMethod C false r q).2.deferred = false := by
  have p := endMethod_pres C false r q
  refine ⟨?_, ?_, p.deferred⟩ <;>
  · unfold endMethod
    split
    · rename_i heq; first | rfl | rw [heq]
    · rename_i heq; rw [heq] at hok; cases hok

/-- **One call of a mutating Array method, one call of the callback (inspect.array-method).** A call of a
  mutating method, outside another one, in any state of the system: if one of its steps, at any point
  and however nested, changes a source that the `$inspect` number `i` depends on, then after the method
  has returned or thrown (`q` is the state at that time, and the result of the method is unchanged)
  the `$inspect` runs exactly once, and before the rest of the program. `Completes.evs` gives its one
  call of the callback; with `method_quiet`, the method causes no other. Afterwards no method is
  running, so `op_runs` applies to every later change, also when the method threw. -/
theorem method_once (C : Ctx P) (B : Nat → Code P) (n : Nat) (body : Code P) (k : Except Err (XJ P) → Code P) (w : W P)
    (hd : w.deferred = false) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x) (s : Nat) (hs : s ∈ x.rcd.deps)
    (hc : Changing C (flushN C B n) s body { w with deferred := true }) (r : Except Err (XJ P)) (q : W P)
    (hq : runCode C (flushN C B n) body { w with deferred := true } = (r, q)) (hok : (settle C { q with deferred := false }).1 = none) :
    ∃ y w', y.I = x.I ∧ y.initial = x.initial ∧ OneRun C i y none { q with deferred := false } w' ∧ w'.deferred = false ∧
      runCode C (flushN C B n) (.defer body k) w = runCode C (flushN C B n) (k r) w' := by
  obtain ⟨y, h1, h2, h3, h4⟩ := changing_stale C _ (flushN_pres C B n) s i hc x rfl hx hs
  rw [hq] at h1
  obtain ⟨e1, e2, e3⟩ := method_ends C r q hok
  refine ⟨y, (endMethod C false r q).2, h2, h3, ?_, e3, ?_⟩
  · rw [e2]
    exact runDirty_once C i y { q with deferred := false } h1 (Or.inl h4) hok
  · conv => lhs; unfold runCode
    dsimp only
    rw [hq, hd, e1]

/-- **The same for a `$derived` (inspect.array-method).** One of the dependencies of the `$inspect` number `i`
  is a derived `d`, which reads the array or other state that the method changed. If its value after the
  method has returned or thrown is not the one that the last run of the `$inspect` read, the
  `$inspect` runs exactly once, after the method and before the rest of the program. If it has the
  same value, and nothing else changed, the `$inspect` does not run (`method_none`), also when the
  derived had other values while the method ran. -/
theorem method_once_derived (C : Ctx P) (B : Nat → Code P) (n : Nat) (body : Code P) (k : Except Err (XJ P) → Code P) (w : W P)
    (hd : w.deferred = false) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x) (d : Nat) (hdep : d ∈ x.rcd.deps) (r : Except Err (XJ P)) (q : W P)
    (hq : runCode C (flushN C B n) body { w with deferred := true } = (r, q)) (hok : (settle C { q with deferred := false }).1 = none)
    (hcalm : CalmOthers C i { q with deferred := false }) (hder : q.isDer d = true) (hlt : d < q.h.nsrc) (hne : svEq C.E.O (q.cur d) (x.rcd.seen d) = false) :
    ∃ y w', y.I = x.I ∧ y.initial = x.initial ∧ OneRun C i y none { q with deferred := false } w' ∧ w'.deferred = false ∧
      runCode C (flushN C B n) (.defer body k) w = runCode C (flushN C B n) (k r) w' := by
  obtain ⟨y, h1, h2, _, h3⟩ := (program_pres C B n body { w with deferred := true }).insps i x hx
  obtain ⟨h4, h5, h6, _⟩ := h3 rfl
  rw [hq] at h1
  obtain ⟨e1, e2, e3⟩ := method_ends C r q hok
  refine ⟨y, (endMethod C false r q).2, h2, h4, ?_, e3, ?_⟩
  · rw [e2]
    exact runDirty_once C i y { q with deferred := false } h1 (Or.inr ⟨hcalm, d, by rw [h5]; exact hdep, hder, hlt, by rw [h6]; exact hne⟩) hok
  · conv => lhs; unfold runCode
    dsimp only
    rw [hq, hd, e1]

/-- An `$inspect` that is not dirty at the end of the method does not run (inspect.array-method). -/
theorem method_none (C : Ctx P) (i : Nat) : ∀ (is : List Nat) (w : W P) (x : Insp P), w.insps[i]? = some x → CalmOthers C i w →
    needs C.E w x.rcd = false → (∀ d ∈ x.rcd.deps, w.isDer d = true → d < w.h.nsrc) →
    ∃ l, (runDirty C is w).2.trace = w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of i
  | [], w, _, _, _, _, _ => ⟨[], by simp [runDirty], by simp⟩
  | j :: is, w, x, hx, hcalm, hn, hb => by
    unfold runDirty
    by_cases hj : j = i
    · subst hj
      simp only [hx, hn, Bool.false_eq_true, ↓reduceIte]
      exact method_none C j is w x hx hcalm hn hb
    · split
      · exact method_none C i is w x hx hcalm hn hb
      · rename_i y hy
        split
        · have a := runInsp_aside C i j hj y w hy
          obtain ⟨l, t, q⟩ := a.trace
          split
          · rename_i heq; rw [heq] at t; exact ⟨l, t, fun e he => (q e he).2⟩
          · rename_i w' heq
            rw [heq] at a t
            obtain ⟨c1, c2⟩ := a.cur hcalm
            have hn' : needs C.E w' x.rcd = false := by
              unfold needs at hn ⊢
              rw [Bool.or_eq_false_iff] at hn ⊢
              refine ⟨hn.1, ?_⟩
              rw [List.any_eq_false] at hn ⊢
              intro d hd h
              refine hn.2 d hd ?_
              have hi : w'.isDer d = w.isDer d := by unfold W.isDer; rw [a.ders]
              rw [hi] at h
              have hder : w.isDer d = true := by cases hh : w.isDer d <;> simp [hh] at h ⊢
              rw [c2 d (hb d hd hder)] at h; exact h
            obtain ⟨l2, t2, q2⟩ := method_none C i is w' x (a.insp.trans hx) (a.calm hcalm) hn'
              (fun d hd h => Nat.lt_of_lt_of_le (hb d hd (by unfold W.isDer at h ⊢; rw [← a.ders]; exact h)) c1)
            refine ⟨l ++ l2, by rw [t2, t, List.append_assoc], fun e he => ?_⟩
            rcases List.mem_append.mp he with he | he
            · exact (q e he).2
            · exact q2 e he
        · exact method_none C i is w x hx hcalm hn hb

end SvelteReactivity.Pkg06Props08
