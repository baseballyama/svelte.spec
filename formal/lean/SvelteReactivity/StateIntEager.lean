/-
  Annex D.1, internal methods on the machine (sec-annex-d-lean-state-int): `$inspect` as
  EvaluateInspect specifies it, its eager effect run by the Set that marks it, and the numbering of
  the values of `$props.id()` in a server render.

  * **The function of the eager effect** (`inspectFn`, steps 3.a to 3.e of sec-evaluateinspect): the
    inspected expressions run (`thunk`); an abrupt completion ends the run normally, without calling
    the inspector (step 3.b, inspect.exception); otherwise InspectSnapshot copies the values, with
    one map and without the `toJSON` step (`cloneI`, inspect.snapshot.no-tojson), and the inspector
    is called inside Untrack (step 3.d, InvokeInspector).
  * **Its dependencies** (`inspect_deps`): on the machine, exactly the sources that the inspected
    expressions and the deep copy read with Get, whatever the callback reads, given only that user
    functions respect Untracking (`EnvQuiet`).
  * **Its scheduling** (`eagerSet`): a Set of the machine (sec-set) followed, before it returns, by
    a run of each eager effect that the write marked (step 1.b of sec-markreactions,
    sec-reactivity-effect-kinds). A write that changes a source that the effect read runs it
    synchronously, exactly once, with the dependencies of the new values (`inspect_update_sync`,
    inspect.with.update, inspect.deep); a write that changes nothing runs nothing
    (`eager_unchanged`, inspect.unchanged).
  * **`$props.id()` in a server render** (`IdReach`): the instances take the numbers 1, 2, ... in
    order; every value issued is distinct (`idreach_inv`), starts with a non-empty `idPrefix`
    (`id_prefix`), and a render whose `idPrefix` contains `--` throws `invalid_id_prefix` before any
    value is issued (`render_invalid_prefix`).

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-untrack, sec-get, sec-set,
  sec-markreactions, sec-reactivity-effect-kinds, sec-snapshot-clone, sec-updatereaction,
  sec-props-id-server, sec-render-options.
-/
import SvelteReactivity.StateIntRunes

namespace SvelteReactivity.StateExt

open SvelteReactivity
open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### The function of the eager effect of `$inspect` -/

/-- Completion(m) (step 3.a of sec-evaluateinspect): the result of `m`, or its exception as a value;
  the operations and the memory are those of `m`. -/
def tryM {α : Type} (m : M P α) : M P (Except Err α) := fun h =>
  (m h).bind (fun r => match r with
    | .ok a h' => .ret (.ok (.ok a) h')
    | .err e h' => .ret (.ok (.error e) h'))

/-- Clone without its `toJSON` step, as InspectSnapshot uses it (sec-evaluateinspect,
  sec-snapshot-clone): the cases of `clone` with step 1.g removed, so an object with a callable
  `toJSON` is copied like any other object. `fuel` bounds the depth. -/
def cloneI (E : Env P) : Nat → XJ P → CSt P → M P (XJ P × CSt P)
  | 0, _, st => pure (.undef, st)
  | fuel + 1, v, (cl, unc) => fun h =>
    match v with
    | .undef => M.pure (v, (cl, unc)) h
    | .prim p => M.pure (v, (cl, if E.O.isSymbol p then unc + 1 else unc)) h
    | _ =>
      match clLookup cl v with
      | some c => M.pure (c, (cl, unc)) h
      | none =>
        let rc : XJ P → CSt P → M P (XJ P × CSt P) := fun x st => cloneI E fuel x st
        let add : XJ P → List (XJ P × XJ P) := fun c => (v, c) :: cl
        match vKind E h v with
        | some .map => M.bind (allocObj (.mapOf v)) (fun c => M.pure (c, (cl, unc))) h
        | some .set => M.bind (allocObj (.setOf v)) (fun c => M.pure (c, (cl, unc))) h
        | k =>
          if vIsArray E h v then
            (do
              let l ← vGet E v PKey.length
              let n := match l with | .prim q => E.O.toU32 q | _ => 0
              let c ← allocObj (.ord true [] n)
              let (props, st) ← cloneIdx E rc v (List.range n) [] (add c, unc)
              fillObj (hoIdx c) props
              pure (c, st)) h
          else if k = some .plain then
            (do
              let c ← allocObj (.ord false [] 0)
              let ks ← vKeys E v
              let (props, st) ← cloneKeys E rc v ks [] (add c, unc)
              fillObj (hoIdx c) props
              pure (c, st)) h
          else if k = some .date then
            M.bind (allocObj (.dateOf (dateAddr h v))) (fun c => M.pure (c, (cl, unc))) h
          else
            match v with
            | .ext a =>
              if isEventTarget E h v then M.pure (v, (cl, unc)) h
              else if E.T.clone a then M.pure (.ext (E.T.cloneOf a), (cl, unc)) h
              else M.pure (v, (cl, unc + 1)) h
            | _ => M.pure (v, (cl, unc + 1)) h

/-- InspectSnapshot(list) (sec-evaluateinspect): the copies of the values, with one map for all of
  them, so the same object passed twice gives the same copy; no warning. -/
def inspectSnapL (E : Env P) (fuel : Nat) : List (XJ P) → CSt P → M P (List (XJ P))
  | [], _ => M.pure []
  | v :: vs, st => M.bind (cloneI E fuel v st) (fun r =>
      M.bind (inspectSnapL E fuel vs r.2) (fun cs => M.pure (r.1 :: cs)))

/-- InspectSnapshot of the values (sec-evaluateinspect). -/
def inspectSnap (E : Env P) (fuel : Nat) (vals : List (XJ P)) : M P (List (XJ P)) :=
  inspectSnapL E fuel vals ([], 0)

/-- The closure of an `$inspect` expression (sec-evaluateinspect): the inspected expressions
  (`thunk`), the inspector function and whether it is the `.with` form; `fnOf` is the function that a
  value denotes, if it is callable, and `tInit`, `tUpdate` are the Strings `"init"` and `"update"`
  (oracles of ECMAScript). -/
structure Inspect (P : Type) where
  thunk : M P (List (XJ P))
  inspector : Nat
  withType : Bool
  fnOf : XJ P → Option Nat
  tInit : P
  tUpdate : P

/-- InvokeInspector(inspector, withType, initial, values) (sec-evaluateinspect): with `.with`, the
  callback expression is evaluated, then called with the type and the values; otherwise the
  inspector is called with the values. Calling a value that is not callable throws a TypeError. -/
def invokeInspector (E : Env P) (I : Inspect P) (initial : Bool) (vals : List (XJ P)) : M P Unit :=
  if I.withType then
    M.bind (E.fns I.inspector .undef []) (fun cbv =>
      match I.fnOf cbv with
      | some f => M.bind (E.fns f .undef (.prim (if initial then I.tInit else I.tUpdate) :: vals))
          (fun _ => M.pure ())
      | none => M.throw .typeError)
  else M.bind (E.fns I.inspector .undef vals) (fun _ => M.pure ())

/-- The function `fn` of the eager effect of EvaluateInspect (steps 3.a to 3.d of
  sec-evaluateinspect), for a run with `initial` (step 3.e sets it to false after the first run, so
  every run that a Set causes has `initial` false). -/
def inspectFn (E : Env P) (fuel : Nat) (I : Inspect P) (initial : Bool) : M P Unit :=
  M.bind (tryM I.thunk) (fun r => match r with
    | .error _ => M.pure ()
    | .ok vals => M.bind (inspectSnap E fuel vals) (fun c => untrack (invokeInspector E I initial c)))

/-- The inspector, called inside Untrack, records no dependency when user functions respect
  Untracking (sec-untrack, sec-get). -/
theorem invoke_quiet {E : Env P} (hQ : EnvQuiet E) (I : Inspect P) (b : Bool) (vals : List (XJ P)) :
    Quiet (invokeInspector E I b vals) := by
  unfold invokeInspector
  split
  · refine Quiet.bind (hQ.fns _ _ _) (fun cbv => ?_)
    split
    · exact Quiet.bind (hQ.fns _ _ _) (fun _ => Quiet.pure _)
    · exact Quiet.throw _
  · exact Quiet.bind (hQ.fns _ _ _) (fun _ => Quiet.pure _)

theorem tracked_append {S : Type} : ∀ (l1 l2 : List (Prg.Act S)),
    Prg.Act.tracked (l1 ++ l2) = Prg.Act.tracked l1 ++ Prg.Act.tracked l2
  | [], _ => rfl
  | a :: l, l2 => by cases a <;> simp [Prg.Act.tracked, tracked_append l l2]

/-- The reads of a run of `inspectFn` (sec-evaluateinspect): those of the inspected expressions, then,
  if they completed, those of InspectSnapshot on their values, and none of the inspector. -/
def inspectReads (E : Env P) (fuel : Nat) (I : Inspect P) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) : List Nat :=
  Prg.Act.tracked ((I.thunk h).exec eq σ).2.1 ++
    match ((I.thunk h).exec eq σ).1 with
    | .ok vals h1 => Prg.Act.tracked ((inspectSnap E fuel vals h1).exec eq ((I.thunk h).exec eq σ).2.2).2.1
    | .err _ _ => []

theorem inspectFn_tracked (E : Env P) (hQ : EnvQuiet E) (fuel : Nat) (I : Inspect P) (b : Bool)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    Prg.Act.tracked ((inspectFn E fuel I b h).exec eq σ).2.1 = inspectReads E fuel I eq σ h := by
  unfold inspectFn inspectReads M.bind tryM
  rw [Prg.exec_bind, Prg.exec_bind]
  generalize (I.thunk h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err x h1 => simp [Prg.exec, tracked_append, M.pure, Prg.Act.tracked]
  | ok vals h1 =>
    simp only [Prg.exec, List.append_nil]
    rw [Prg.exec_bind]
    generalize (inspectSnap E fuel vals h1).exec eq σ1 = q2
    obtain ⟨res2, acts2, σ2⟩ := q2
    cases res2 with
    | err x h2 => simp [Prg.exec, tracked_append, Prg.Act.tracked]
    | ok c h2 =>
      simp only [tracked_append]
      rw [Prg.NoGet.tracked _ _ _ (Quiet.untrack_noGet (invoke_quiet hQ I b c) h2)]
      simp

/-- **The dependencies of `$inspect` (inspect.deep, Theorem D).** On the machine, a run of the eager
  effect of `$inspect` records as its dependencies exactly the sources that the inspected
  expressions and the deep copy of their values read with Get, at every depth, in the order of
  their first read; the inspector and the callback, which run inside Untrack (step 3.d of
  sec-evaluateinspect), add none, whatever they read, provided that user functions respect
  Untracking. If the inspected expressions throw, the dependencies are those they read before. -/
theorem inspect_deps (E : Env P) (hQ : EnvQuiet E) (g : Graph (SV P)) (hv : g.variant = .spec)
    (e : Nat) (fuel : Nat) (I : Inspect P) (b : Bool) (hge : g.eff e = react .eager (inspectFn E fuel I b))
    (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) :
    sigs ((runEff g e st).effDeps e) =
      addSigs [] ((inspectReads E fuel I g.srcEquals st.src.val (startRun .eager h)).map Sig.src) := by
  rw [react_run_deps g hv e .eager _ hge st h hm, inspectFn_tracked E hQ]

/-- **An exception of the inspected expressions (inspect.exception).** When the inspected
  expressions throw, the run of the function of the eager effect completes normally (step 3.b of
  sec-evaluateinspect): its memory, operations and values are those of the inspected expressions,
  and the inspector is not called. -/
theorem inspect_exception (E : Env P) (fuel : Nat) (I : Inspect P) (b : Bool) (h : H P)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (x : Err) (h1 : H P)
    (hx : ((I.thunk h).exec eq σ).1 = .err x h1) :
    (inspectFn E fuel I b h).exec eq σ = (.ok () h1, ((I.thunk h).exec eq σ).2.1, ((I.thunk h).exec eq σ).2.2) := by
  unfold inspectFn M.bind tryM
  rw [Prg.exec_bind, Prg.exec_bind]
  revert hx
  generalize (I.thunk h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  intro hx
  simp only at hx
  subst hx
  simp [Prg.exec, M.pure]

theorem selfInval_exc' (e : Nat) : ∀ (ws : List Nat) (st : St (SV P)), (selfInval e ws st).exc = st.exc
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).exc = st.exc
    rw [selfInval_exc' e ws]
    unfold siStep scheduleEffect
    split
    · rfl
    · split <;> rfl

/-- On the machine, the exception of the inspected expressions does not propagate: the run of the
  eager effect does not throw and the effect is not left failed (inspect.exception). -/
theorem inspect_exception_run (E : Env P) (g : Graph (SV P)) (e : Nat) (fuel : Nat) (I : Inspect P)
    (b : Bool) (hge : g.eff e = react .eager (inspectFn E fuel I b)) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hexc : st.exc = false) (x : Err) (h1 : H P)
    (hx : ((I.thunk (startRun .eager h)).exec g.srcEquals st.src.val).1 = .err x h1) :
    (runEff g e st).exc = false ∧ e ∉ (runEff g e st).failed := by
  have hres : ((inspectFn E fuel I b (startRun .eager h)).exec g.srcEquals (runStart e st).src.val).1 =
      .ok () h1 := by
    rw [show (runStart e st).src.val = st.src.val from rfl,
      inspect_exception E fuel I b _ g.srcEquals st.src.val x h1 hx]
  have hexec : execEff g e (g.eff e) [] [] (runStart e st) =
      execEff g e ((inspectFn E fuel I b (startRun .eager h)).toEff finish) [] [] (runStart e st) := by
    rw [hge]
    simp only [react, execEff, getU]
    have : (runStart e st).src.val cell = .mem h := hm
    rw [this]
  obtain ⟨acc', ws', st', h1', _, _, h4⟩ := execEff_toEff g e finish
    (inspectFn E fuel I b (startRun .eager h)) [] [] (runStart e st)
  rw [hres] at h1'
  have hx' : (execEff g e (g.eff e) [] [] (runStart e st)).1.exc = false := by
    rw [hexec, h1']
    simp only [finish, execEff, setBy_exc]
    rw [h4]; exact hexc
  unfold runEff
  simp only [hx', Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · unfold recheck
    split
    · simp only [scheduleEffect]
      unfold selfInvalIf
      split
      · rw [selfInval_exc']; exact hx'
      · exact hx'
    · unfold selfInvalIf
      split
      · rw [selfInval_exc']; exact hx'
      · exact hx'
  · simp

/-! ### Eager effects run by the Set that marks them -/

theorem execEff_log (g : Graph (SV P)) (e : Nat) : ∀ (p : Eff (SV P)) (acc : List (Dep (SV P)))
    (ws : List Nat) (st : St (SV P)), (execEff g e p acc ws st).1.log = st.log
  | .done, _, _, _ => rfl
  | .read s k, acc, ws, st => by simp only [execEff]; rw [execEff_log g e (k _)]
  | .write i v next, acc, ws, st => by simp only [execEff]; rw [execEff_log g e next, setBy_log]
  | .readU s k, acc, ws, st => by simp only [execEff]; rw [execEff_log g e (k _)]
  | .throw, _, _, _ => rfl

theorem selfInval_log' (e : Nat) : ∀ (ws : List Nat) (st : St (SV P)), (selfInval e ws st).log = st.log
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).log = st.log
    rw [selfInval_log' e ws]
    unfold siStep scheduleEffect
    split
    · rfl
    · split <;> rfl

/-- A run of an effect (sec-runeffect) appends that effect, once, to the effects run so far. -/
theorem runEff_log' (g : Graph (SV P)) (e : Nat) (st : St (SV P)) : (runEff g e st).log = st.log ++ [e] := by
  unfold runEff
  dsimp only
  split
  · simp [commitAbrupt, execEff_log, runStart]
  · unfold recheck selfInvalIf
    split <;> split <;> simp [scheduleEffect, selfInval_log', commitEff, execEff_log, runStart]

/-- RunEffect of an eager effect that a Set marked (sec-reactivity-effect-kinds): it is not left for
  the flush (a flush skips eager effects, sec-processbatch) but run at once. -/
def eagerRun (g : Graph (SV P)) (e : Nat) (st : St (SV P)) : St (SV P) :=
  runEff g e { st with sched := st.sched.filter (· ≠ e) }

/-- Set(source, value) with the eager effects `eag` (sec-set, step 1.b of sec-markreactions): the
  Set of the machine, then, before it returns, a run of each eager effect that the write marked (it
  was not scheduled before and is now), in order. -/
def eagerSet (g : Graph (SV P)) (eag : List Nat) (st : St (SV P)) (i : Nat) (v : SV P) : St (SV P) :=
  (eag.filter (fun e => decide (e ∈ (set g st i v).sched) && !decide (e ∈ st.sched))).foldl
    (fun s e => eagerRun g e s) (set g st i v)

/-- **A write that changes nothing runs no eager effect (inspect.unchanged).** When [[Equals]] finds
  the new value equal to the current one (step 1 of sec-internalset), the Set with eager effects
  changes nothing: no eager effect runs, so the callback of `$inspect` is not called. -/
theorem eager_unchanged (g : Graph (SV P)) (eag : List Nat) (st : St (SV P)) (i : Nat) (v : SV P)
    (heq : g.srcEquals i v (st.src.val i) = true) : eagerSet g eag st i v = st := by
  have hs : set g st i v = st := by unfold set; simp [heq]
  unfold eagerSet
  rw [hs]
  have hf : ∀ l : List Nat, l.filter (fun e => decide (e ∈ st.sched) && !decide (e ∈ st.sched)) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.filter, ih]
  rw [hf]
  rfl

/-- **A change runs the eager effect of `$inspect` synchronously, once (inspect.with.update,
  inspect.deep, Theorem D).** In every reachable state of the machine, a Set that changes a source
  (other than the memory cell) on which the eager effect of `$inspect` depends, while the effect is
  live and not already scheduled, runs that effect before the Set returns, with no flush: the
  effects run so far gain exactly this effect, once, whatever the callback does (including writes
  to state that it creates); and the effect then depends on exactly what the inspected expressions
  and the deep copy read on the new values. The run has `initial` false, so the callback receives
  `"update"`. -/
theorem inspect_update_sync (E : Env P) (hQ : EnvQuiet E) {g : Graph (SV P)} (hv : g.variant = .spec)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hr : Reachable g st) (s : Nat) (v : SV P)
    (hs : s ≠ cell) (hne : g.srcEquals s v (st.src.val s) = false) (e : Nat) (fuel : Nat)
    (I : Inspect P) (hge : g.eff e = react .eager (inspectFn E fuel I false)) (he : e < g.nEff)
    (hl : st.live e = true) (hh : e ∉ st.held) (hd : ∃ d ∈ st.effDeps e, d.sig = .src s)
    (hns : e ∉ st.sched) (h : H P) (hm : st.src.val cell = .mem h) :
    eagerSet g [e] st s v = eagerRun g e (set g st s v) ∧
    (eagerSet g [e] st s v).log = st.log ++ [e] ∧
    sigs ((eagerSet g [e] st s v).effDeps e) =
      addSigs [] ((inspectReads E fuel I g.srcEquals (fset st.src.val s v) (startRun .eager h)).map Sig.src) := by
  obtain ⟨d, hdm, hds⟩ := hd
  have hsched := (propagation_effects hgr hrm hr s v (by rw [hne]; simp) e he hl hh
    ⟨d, hdm, Or.inl hds⟩).2
  have hval : (set g st s v).src.val = fset st.src.val s v := by
    rw [set_src_val_eq]; simp [hne]
  have h1 : eagerSet g [e] st s v = eagerRun g e (set g st s v) := by
    unfold eagerSet
    simp [hsched, hns]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; unfold eagerRun; rw [runEff_log']; simp [set_log]
  · rw [h1]; unfold eagerRun
    have hm' : ({ set g st s v with sched := (set g st s v).sched.filter (· ≠ e) } : St (SV P)).src.val cell
        = .mem h := by
      show (set g st s v).src.val cell = _
      rw [hval, fset_ne _ _ (Ne.symm hs)]; exact hm
    rw [inspect_deps E hQ g hv e fuel I false hge _ h hm']
    show addSigs [] ((inspectReads E fuel I g.srcEquals (set g st s v).src.val (startRun .eager h)).map Sig.src) = _
    rw [hval]

/-! ### The values of `$props.id()` in one server render -/

/-- Whether a list of characters contains `--` (sec-render-options). -/
def hasDD : List Char → Bool
  | '-' :: '-' :: _ => true
  | _ :: l => hasDD l
  | [] => false

/-- The state of one server render for `$props.id()` (sec-props-id-server): its `idPrefix`, the
  number of the last instance that called `$props.id()`, and the values issued so far. -/
structure IdRender where
  pre : Option (List Char)
  next : Nat
  issued : List (List Char)

/-- The start of a server render (sec-render-options): an `idPrefix` that contains `--` throws
  `invalid_id_prefix` (api.render.id-prefix-invalid). -/
def renderStart (p : Option (List Char)) : Except String IdRender :=
  match p with
  | some q => if hasDD q then .error "invalid_id_prefix" else .ok ⟨p, 0, []⟩
  | none => .ok ⟨p, 0, []⟩

/-- `$props.id()` called by the next instance of the render (sec-props-id-server): it takes the next
  number and its value is `sid` of that number (format of the reference implementation, Annex E). -/
def issueId (D : Decimal) (r : IdRender) : IdRender × List Char :=
  (⟨r.pre, r.next + 1, r.issued ++ [sid D r.pre (r.next + 1)]⟩, sid D r.pre (r.next + 1))

/-- The states of a server render with `idPrefix` `p`: its start, then any number of calls of
  `$props.id()` (sec-props-id-server). -/
inductive IdReach (D : Decimal) (p : Option (List Char)) : IdRender → Prop
  | start (r : IdRender) : renderStart p = .ok r → IdReach D p r
  | issue {r : IdRender} : IdReach D p r → IdReach D p (issueId D r).1

/-- **The values of one render are distinct (props.id.server-unique, api.render.id-prefix).** In every
  state of a server render, the values issued are pairwise distinct, one per call, each the value of
  a number from 1 to the last number with the prefix of the render. -/
theorem idreach_inv {D : Decimal} {p : Option (List Char)} {r : IdRender} (hr : IdReach D p r) :
    r.pre = p ∧ r.issued.length = r.next ∧ r.issued.Nodup ∧
      ∀ x ∈ r.issued, ∃ n, 1 ≤ n ∧ n ≤ r.next ∧ x = sid D p n := by
  induction hr with
  | start r hs =>
    unfold renderStart at hs
    split at hs
    · split at hs
      · cases hs
      · cases hs; simp
    · cases hs; simp
  | issue hr ih =>
    obtain ⟨hp, hlen, hnd, hall⟩ := ih
    rename_i r
    refine ⟨hp, by simp [issueId, hlen], ?_, ?_⟩
    · simp only [issueId]
      rw [List.nodup_append]
      refine ⟨hnd, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy
      obtain ⟨n, h1, h2, rfl⟩ := hall x hx
      subst hy
      intro heq
      rw [hp] at heq
      have := ((sid_inj D p p n (r.next + 1)).mp heq).2
      omega
    · intro x hx
      simp only [issueId, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨n, h1, h2, rfl⟩ := hall x hx
        exact ⟨n, h1, by simp only [issueId]; omega, rfl⟩
      · exact ⟨r.next + 1, by omega, by simp [issueId], by rw [hp]⟩

/-- **Every value starts with `idPrefix` (api.render.id-prefix).** When `idPrefix` is a non-empty
  string, every value issued by the render starts with it. -/
theorem id_prefix {D : Decimal} {q : List Char} (hq : q ≠ []) {r : IdRender} (hr : IdReach D (some q) r) :
    ∀ x ∈ r.issued, q <+: x := by
  intro x hx
  obtain ⟨_, _, _, hall⟩ := idreach_inv hr
  obtain ⟨n, _, _, rfl⟩ := hall x hx
  simp only [sid, effPrefix, hq, ↓reduceIte, List.append_assoc]
  exact List.prefix_append _ _

/-- **An `idPrefix` with `--` (api.render.id-prefix-invalid).** A render whose `idPrefix` contains `--`
  throws `invalid_id_prefix` and has no state, so it issues no value. -/
theorem render_invalid_prefix (D : Decimal) (q : List Char) (hq : hasDD q = true) :
    renderStart (some q) = .error "invalid_id_prefix" ∧ ∀ r, ¬ IdReach D (some q) r := by
  have hs : renderStart (some q) = .error "invalid_id_prefix" := by simp [renderStart, hq]
  refine ⟨hs, fun r hr => ?_⟩
  induction hr with
  | start r h => rw [hs] at h; cases h
  | issue _ ih => exact ih

end SvelteReactivity.StateExt
