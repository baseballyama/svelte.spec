/-
  Annex D.1, top-level `await` in a Svelte module (sec-annex-d-lean-script-labels): req
  source.module.top-level-await says that it "has the semantics of top-level `await` in ECMAScript
  module code".

  `ecmaAwait` is the evaluation of statements as ECMA-262 specifies it: the statements are evaluated once
  and in order, `await` gives the value with which the promise is fulfilled or throws its reason,
  and every `await` takes a number of turns of the microtask queue. `comp` compiles the statements
  to a program of the host of `Pkg07Reactivity01Host.lean` (its microtask queue and its promises):
  the compiler leaves an `await` as it is, so what follows it, wherever it is, is the reaction of a
  promise. A module that imports this one is evaluated when the body has completed (ECMA-262,
  AsyncModuleExecutionFulfilled), and never if it throws (AsyncModuleExecutionRejected).

  Simplifications: the statements are outputs, assignments, `throw`, `await` of a value or of a
  promise, `if`, `for await` over an array of values that are no promises, and `try`/`catch`, in any
  nesting; there is one importer.

  Clause references: sec-svelte-modules-static-semantics, sec-svelte-modules-runtime.
-/
import SvelteReactivity.Pkg07Reactivity01Host

namespace SvelteReactivity.Pkg01SourceText04

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg07Reactivity01

/-- The values of the variables of a module. -/
abbrev Vars (J : Type) := Nat → J

/-- An assignment to the variable `x`. -/
def Vars.put {J : Type} (env : Vars J) (x : Nat) (v : J) : Vars J := fun y => if y = x then v else env y

/-- Statements of the top level of a module (req source.module.top-level-await), over the values `J` and
  `n` promises that are created before: `log e` writes a value; `set x e` is `x = e`; `throw e`;
  `awaitV x e` is `x = await e` for a value that is no promise; `awaitP x p` is `x = await p` for the
  promise `p`; `ite c a b` is `if (c) a else b`; `forAwait x es a` is
  `for await (const v of es) { x = v; a }` for an array `es` of values that are no promises;
  `tryCatch a x b` is `try { a } catch (e) { x = e; b }`. -/
inductive TS (J : Type) (n : Nat) where
  | skip
  | seq (a b : TS J n)
  | log (e : Vars J → J)
  | set (x : Nat) (e : Vars J → J)
  | throw (e : Vars J → J)
  | awaitV (x : Nat) (e : Vars J → J)
  | awaitP (x : Nat) (p : Fin n)
  | ite (c : Vars J → Bool) (a b : TS J n)
  | forAwait (x : Nat) (es : Vars J → List J) (a : TS J n)
  | tryCatch (a : TS J n) (x : Nat) (b : TS J n)

/-! ## The evaluation by ECMA-262 -/

/-- The result of an evaluation: the output, the turns of the microtask queue that it takes, the
  variables, and the exception with which it ends, if any. -/
structure Out (J : Type) where
  log : List J
  turns : Nat
  env : Vars J
  exc : Option J := none

/-- The evaluation of `f` after `r`. -/
def Out.andThen {J : Type} (r : Out J) (f : Vars J → Out J) : Out J :=
  match r.exc with
  | some _ => r
  | none => let q := f r.env; ⟨r.log ++ q.log, r.turns + q.turns, q.env, q.exc⟩

/-- The evaluation of `f` after an exception of `r`. -/
def Out.handle {J : Type} (r : Out J) (f : Vars J → J → Out J) : Out J :=
  match r.exc with
  | some x => let q := f r.env x; ⟨r.log ++ q.log, r.turns + q.turns, q.env, q.exc⟩
  | none => r

/-- `for await` over the values `vs` of an array (ECMA-262, ForIn/OfBodyEvaluation with
  CreateAsyncFromSyncIterator). Each value, and the end of the array, takes two turns: one for the
  promise that wraps the value, and one for the `await` of the promise that `next()` returned. An
  exception of the body closes the iterator, which takes one turn. -/
def ecmaFor {J : Type} (x : Nat) (body : Vars J → Out J) : List J → Vars J → Out J
  | [], env => ⟨[], 2, env, none⟩
  | v :: vs, env =>
    (Out.mk [] 2 (env.put x v) none).andThen fun env =>
      ((body env).handle fun env e => ⟨[], 1, env, some e⟩).andThen (ecmaFor x body vs)

/-- **The evaluation of statements with `await` by ECMA-262**; `ρ` is the outcome of each promise. -/
def ecmaAwait {J : Type} {n : Nat} (ρ : Fin n → Except J J) : TS J n → Vars J → Out J
  | .skip, env => ⟨[], 0, env, none⟩
  | .seq a b, env => (ecmaAwait ρ a env).andThen (ecmaAwait ρ b)
  | .log e, env => ⟨[e env], 0, env, none⟩
  | .set x e, env => ⟨[], 0, env.put x (e env), none⟩
  | .throw e, env => ⟨[], 0, env, some (e env)⟩
  | .awaitV x e, env => ⟨[], 1, env.put x (e env), none⟩
  | .awaitP x p, env => match ρ p with
    | .ok v => ⟨[], 1, env.put x v, none⟩
    | .error e => ⟨[], 1, env, some e⟩
  | .ite c a b, env => if c env then ecmaAwait ρ a env else ecmaAwait ρ b env
  | .forAwait x es a, env => ecmaFor x (ecmaAwait ρ a) (es env) env
  | .tryCatch a x b, env => (ecmaAwait ρ a env).handle fun env e => ecmaAwait ρ b (env.put x e)

/-! ## The evaluation on the host -/

/-- A program of the host with its two continuations: after the variables `env`, and after an
  exception. -/
abbrev Prog (V X J : Type) := (Vars J → HP V X J) → (Vars J → J → HP V X J) → HP V X J

/-- `next` is the reaction of a promise that is resolved with `v`. -/
def turn {V X J : Type} (undef v : J) (next : J → HP V X J) : HP V X J :=
  .resolved v fun p => .then_ p (fun r => match r with
    | .ok v => next v
    | .error x => .throw x) (.ret undef)

/-- `for await` over the values `vs`. -/
def compFor {V X J : Type} (undef : J) (x : Nat) (body : Vars J → Prog V X J) :
    List J → Vars J → Prog V X J
  | [], env => fun k _ => turn undef undef fun _ => turn undef undef fun _ => k env
  | v :: vs, env => fun k h => turn undef v fun _ => turn undef v fun v =>
    body (env.put x v) (fun env => compFor undef x body vs env k h)
      (fun env e => turn undef undef fun _ => h env e)

/-- The statements on the host: `k` is what follows them, and `h` is what handles an exception. What
  follows an `await` is the reaction of the promise. -/
def comp {V X J : Type} {n : Nat} (undef : J) : TS J n → Vars J → Prog V X J
  | .skip, env => fun k _ => k env
  | .seq a b, env => fun k h => comp undef a env (fun env => comp undef b env k h) h
  | .log e, env => fun k _ => .log (e env) (k env)
  | .set x e, env => fun k _ => k (env.put x (e env))
  | .throw e, env => fun _ h => h env (e env)
  | .awaitV x e, env => fun k _ => turn undef (e env) fun v => k (env.put x v)
  | .awaitP x p, env => fun k h => .then_ p (fun r => match r with
      | .ok v => k (env.put x v)
      | .error e => h env e) (.ret undef)
  | .ite c a b, env => if c env then comp undef a env else comp undef b env
  | .forAwait x es a, env => compFor undef x (comp undef a) (es env) env
  | .tryCatch a x b, env => fun k h => comp undef a env k fun env e => comp undef b (env.put x e) k h

/-- **A Svelte module and its importer** (req source.module.top-level-await): the body of the module, then
  the importer, which reads the variables of the module; an exception of the body is reported, and
  the importer is not evaluated. -/
def moduleTask {V X J : Type} {n : Nat} (undef : J) (s : TS J n) (importer : Vars J → HP V X J)
    (env : Vars J) : HP V X J := comp undef s env importer fun _ x => .throw x

variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-- The promises of the module are settled, with the outcomes `ρ`. -/
def Settled {n : Nat} (ρ : Fin n → Except J J) (w : W V X R J) : Prop :=
  ∀ p : Fin n, w.proms[p.val]? = some (.done (ρ p))

/-- The program `P` does what `r` says, from every state with an empty microtask queue in which the
  promises have the outcomes `ρ`, and for all continuations: in every turn before the last, its
  output is a part of that of `r`, which does not depend on what follows; and after `r.turns` turns
  exactly the output of `r` is written, and the continuation of its completion begins. -/
def Runs {n : Nat} (ρ : Fin n → Except J J) (P : Prog V X J) (r : Out J) : Prop :=
  ∀ w : W V X R J, w.q = [] → Settled ρ w →
    (∀ m < r.turns, ∃ l, l <+: r.log ∧
      ∀ k h, (microtasks c m (task c (P k h) w)).log = w.log ++ l.map .out) ∧
    ∃ ps, ∀ k h, microtasks c r.turns (task c (P k h) w) =
      task c (match r.exc with | none => k r.env | some x => h r.env x)
        { w with log := w.log ++ r.log.map .out, proms := w.proms ++ ps }

theorem microtasks_add (a b : Nat) : ∀ w : W V X R J,
    microtasks c (a + b) w = microtasks c b (microtasks c a w) := by
  induction a with
  | zero => intro w; rw [Nat.zero_add]; rfl
  | succ a ih => intro w; rw [Nat.succ_add]; exact ih _

omit [Inhabited V] [DecidableEq V] in
theorem settled_append {n : Nat} {ρ : Fin n → Except J J} {w : W V X R J} (h : Settled ρ w)
    (l : List (Ev R J)) (ps : List (PS V X J)) :
    Settled ρ { w with log := l, proms := w.proms ++ ps } := by
  intro p
  have := h p
  show (w.proms ++ ps)[p.val]? = _
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
  exact this

/-- Nothing is awaited: the program goes on in the same turn. -/
theorem runs_now {n : Nat} {ρ : Fin n → Except J J} (l : List J) (env : Vars J) (x : Option J)
    {P : Prog V X J}
    (h : ∀ (w : W V X R J) k h, task c (P k h) w =
      task c (match x with | none => k env | some x => h env x) { w with log := w.log ++ l.map .out }) :
    Runs c ρ P ⟨l, 0, env, x⟩ := by
  intro w _ _
  refine ⟨fun m hm => absurd hm (Nat.not_lt_zero _), [], fun k h' => ?_⟩
  rw [List.append_nil]
  exact h w k h'

/-- Two programs, one after the other, with the results `r` and `q`: `next` says how the second one
  starts from the completion of the first. -/
theorem runs_bind {n : Nat} {ρ : Fin n → Except J J} {P Q : Prog V X J} {r q : Out J}
    (hP : Runs c ρ P r) (hQ : Runs c ρ Q q) {S : Prog V X J}
    (hS : ∀ k h, ∃ k' h', S k h = P k' h' ∧
      (match r.exc with | none => k' r.env | some x => h' r.env x) = Q k h) :
    Runs c ρ S ⟨r.log ++ q.log, r.turns + q.turns, q.env, q.exc⟩ := by
  intro w hq hw
  obtain ⟨a1, ps, a2⟩ := hP w hq hw
  obtain ⟨b1, ps', b2⟩ := hQ { w with log := w.log ++ r.log.map .out, proms := w.proms ++ ps } hq
    (settled_append hw _ _)
  refine ⟨fun m hm => ?_, ps ++ ps', fun k h => ?_⟩
  · by_cases hlt : m < r.turns
    · obtain ⟨l, hl, a⟩ := a1 m hlt
      refine ⟨l, hl.trans (List.prefix_append _ _), fun k h => ?_⟩
      obtain ⟨k', h', e, _⟩ := hS k h
      rw [e]; exact a k' h'
    · obtain ⟨l, hl, b⟩ := b1 (m - r.turns) (by dsimp only at hm; omega)
      refine ⟨r.log ++ l, (List.prefix_append_right_inj _).mpr hl, fun k h => ?_⟩
      obtain ⟨k', h', e, e'⟩ := hS k h
      rw [e, show m = r.turns + (m - r.turns) by omega, microtasks_add, a2, e', b, List.map_append,
        List.append_assoc]
  · obtain ⟨k', h', e, e'⟩ := hS k h
    dsimp only
    rw [e, microtasks_add, a2, e', b2]
    simp only [List.map_append, List.append_assoc]

/-- A program that ends as the first of two programs does, when the second is not reached. -/
theorem runs_congr {n : Nat} {ρ : Fin n → Except J J} {P S : Prog V X J} {r : Out J}
    (hP : Runs c ρ P r)
    (hS : ∀ k h, ∃ k' h', S k h = P k' h' ∧
      (match r.exc with | none => k' r.env | some x => h' r.env x) =
        (match r.exc with | none => k r.env | some x => h r.env x)) : Runs c ρ S r := by
  intro w hq hw
  obtain ⟨a1, ps, a2⟩ := hP w hq hw
  refine ⟨fun m hm => ?_, ps, fun k h => ?_⟩
  · obtain ⟨l, hl, a⟩ := a1 m hm
    refine ⟨l, hl, fun k h => ?_⟩
    obtain ⟨k', h', e, _⟩ := hS k h
    rw [e]; exact a k' h'
  · obtain ⟨k', h', e, e'⟩ := hS k h
    rw [e, a2, e']

theorem runs_andThen {n : Nat} {ρ : Fin n → Except J J} {P : Prog V X J} {r : Out J}
    {Q : Vars J → Prog V X J} {f : Vars J → Out J} (hP : Runs c ρ P r)
    (hQ : ∀ env, Runs c ρ (Q env) (f env)) :
    Runs c ρ (fun k h => P (fun env => Q env k h) h) (r.andThen f) := by
  unfold Out.andThen
  cases hx : r.exc with
  | some x => exact runs_congr c hP fun k h => ⟨_, _, rfl, by simp only [hx]⟩
  | none => exact runs_bind c hP (hQ r.env) fun k h => ⟨_, _, rfl, by simp only [hx]⟩

theorem runs_handle {n : Nat} {ρ : Fin n → Except J J} {P : Prog V X J} {r : Out J}
    {Q : Vars J → J → Prog V X J} {f : Vars J → J → Out J} (hP : Runs c ρ P r)
    (hQ : ∀ env x, Runs c ρ (Q env x) (f env x)) :
    Runs c ρ (fun k h => P k fun env x => Q env x k h) (r.handle f) := by
  unfold Out.handle
  cases hx : r.exc with
  | none => exact runs_congr c hP fun k h => ⟨_, _, rfl, by simp only [hx]⟩
  | some x => exact runs_bind c hP (hQ r.env x) fun k h => ⟨_, _, rfl, by simp only [hx]⟩

/-- **An `await` suspends the module** (req source.module.top-level-await): at an `await` the task ends.
  The rest is one microtask behind those that were already queued; nothing after the `await` has
  been evaluated. -/
theorem task_turn (v : J) (next : J → HP V X J) (w : W V X R J) :
    task c (turn c.undef v next) w =
      { w with proms := w.proms ++ [.done (.ok v)], q := w.q ++ [.job (next v)] } := by
  simp only [task, turn, exec, thenW, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, report]

/-- A turn of the microtask queue. -/
theorem runs_turn {n : Nat} {ρ : Fin n → Except J J} (v : J) (env : Vars J) (x : Option J)
    {next : (Vars J → HP V X J) → (Vars J → J → HP V X J) → J → HP V X J}
    (hn : ∀ k h, next k h v = match x with | none => k env | some x => h env x) :
    Runs (R := R) c ρ (fun k h => turn c.undef v (next k h)) ⟨[], 1, env, x⟩ := by
  intro w hq _
  refine ⟨fun m hm => ⟨[], List.nil_prefix, fun k h => ?_⟩, [.done (.ok v)], fun k h => ?_⟩
  · cases Nat.lt_one_iff.mp hm
    rw [task_turn]
    exact (List.append_nil _).symm
  · rw [task_turn, hq, hn]
    cases w; cases hq
    simp only [List.nil_append, microtasks, microtask, runMT, List.map_nil, List.append_nil]

theorem runs_for {n : Nat} {ρ : Fin n → Except J J} (x : Nat) {B : Vars J → Prog V X J}
    {b : Vars J → Out J} (hB : ∀ env, Runs c ρ (B env) (b env)) : ∀ (vs : List J) (env : Vars J),
    Runs c ρ (compFor c.undef x B vs env) (ecmaFor x b vs env)
  | [], env =>
    runs_bind c (runs_turn c c.undef env none (next := fun k _ _ => k env) fun _ _ => rfl)
      (runs_turn c c.undef env none (next := fun k _ _ => k env) fun _ _ => rfl) fun k h =>
      ⟨fun env => turn c.undef c.undef fun _ => k env, h, rfl, rfl⟩
  | v :: vs, env => by
    have h2 : Runs c ρ (fun k _ => turn c.undef v fun _ => turn c.undef v fun v => k (env.put x v))
        ⟨[], 2, env.put x v, none⟩ :=
      runs_bind c (runs_turn c v env none (next := fun k _ _ => k env) fun _ _ => rfl)
        (runs_turn c v (env.put x v) none (next := fun k _ v => k (env.put x v)) fun _ _ => rfl)
        fun k h => ⟨fun _ => turn c.undef v fun v => k (env.put x v), h, rfl, rfl⟩
    have h1 : ∀ env, Runs c ρ
        (fun k h => B env k fun env e => turn c.undef c.undef fun _ => h env e)
        ((b env).handle fun env e => ⟨[], 1, env, some e⟩) := fun env =>
      runs_handle c (Q := fun env e => fun _ h => turn c.undef c.undef fun _ => h env e) (hB env)
        fun env e => runs_turn c c.undef env (some e) (next := fun _ h _ => h env e) fun _ _ => rfl
    exact runs_andThen c h2 (Q := fun env k h => B env (fun env => compFor c.undef x B vs env k h)
        fun env e => turn c.undef c.undef fun _ => h env e) fun env =>
      runs_andThen c (Q := compFor c.undef x B vs) (h1 env) (runs_for x hB vs)

/-- **The statements of a module with top-level `await` are evaluated as ECMA-262 says**
  (req source.module.top-level-await), for all statements of the model, with the `await`s at any place in
  them, and all outcomes of the promises. -/
theorem comp_runs {n : Nat} (ρ : Fin n → Except J J) : ∀ (s : TS J n) (env : Vars J),
    Runs (V := V) (X := X) (R := R) c ρ (comp c.undef s env) (ecmaAwait ρ s env)
  | .skip, env => runs_now c [] env none fun w _ _ => by
    simp only [comp, List.map_nil, List.append_nil]
  | .seq a b, env => runs_andThen c (Q := comp c.undef b) (comp_runs ρ a env) (comp_runs ρ b)
  | .log e, env => runs_now c [e env] env none fun _ _ _ => rfl
  | .set x e, env => runs_now c [] _ none fun w _ _ => by
    simp only [comp, List.map_nil, List.append_nil]
  | .throw e, env => runs_now c [] env (some (e env)) fun w _ _ => by
    simp only [comp, List.map_nil, List.append_nil]
  | .awaitV x e, env =>
    runs_turn c (e env) (env.put x (e env)) none (next := fun k _ v => k (env.put x v)) fun _ _ => rfl
  | .awaitP x p, env => by
    intro w hq hw
    have ht : ∀ k h, task c (comp c.undef (.awaitP x p) env k h) w =
        { w with q := w.q ++ [.job (match ρ p with | .ok v => k (env.put x v) | .error e => h env e)] } := by
      intro k h
      simp only [task, comp, exec, thenW, hw p, report]
    have hr : (ecmaAwait ρ (.awaitP x p) env).turns = 1 ∧ (ecmaAwait ρ (.awaitP x p) env).log = [] := by
      simp only [ecmaAwait]; split <;> exact ⟨rfl, rfl⟩
    refine ⟨fun m hm => ⟨[], List.nil_prefix, fun k h => ?_⟩, [], fun k h => ?_⟩
    · rw [hr.1] at hm
      cases Nat.lt_one_iff.mp hm
      rw [ht]
      exact (List.append_nil _).symm
    · rw [hr.1, hr.2, ht, hq]
      cases w; cases hq
      simp only [List.nil_append, microtasks, microtask, runMT, List.map_nil, List.append_nil, ecmaAwait]
      cases ρ p <;> rfl
  | .ite b s t, env => by
    simp only [comp, ecmaAwait]
    split
    · exact comp_runs ρ s env
    · exact comp_runs ρ t env
  | .forAwait x es a, env => runs_for c x (comp_runs ρ a) (es env) env
  | .tryCatch a x b, env => runs_handle c (Q := fun env e => comp c.undef b (env.put x e))
      (comp_runs ρ a env) fun env e => comp_runs ρ b (env.put x e)

/-- **Top-level `await` has the semantics of ECMAScript** (req source.module.top-level-await), for every
  module of the model, every importer, and all outcomes of the promises that the module awaits.
  In each turn of the microtask queue before the last, the output is a beginning of the one that
  the evaluation in order gives, whatever the importer is: the importer has not been evaluated.
  After the number of turns of ECMA-262, the module has written exactly that output; then the
  importer is evaluated with the variables of the module, or, if the body threw, for example at the
  `await` of a rejected promise, the exception is reported and the importer is never evaluated. -/
theorem await_order {n : Nat} (ρ : Fin n → Except J J) (s : TS J n) (env : Vars J) (w : W V X R J)
    (hq : w.q = []) (hw : Settled ρ w) :
    let r := ecmaAwait ρ s env
    (∀ m < r.turns, ∃ l, l <+: r.log ∧ ∀ importer,
      (microtasks c m (task c (moduleTask c.undef s importer env) w)).log = w.log ++ l.map .out) ∧
    ∃ ps, ∀ importer, microtasks c r.turns (task c (moduleTask c.undef s importer env) w) =
      match r.exc with
      | none => task c (importer r.env)
          { w with log := w.log ++ r.log.map .out, proms := w.proms ++ ps }
      | some x => { w with log := w.log ++ r.log.map .out ++ [.uncaught x], proms := w.proms ++ ps } := by
  obtain ⟨h1, ps, h2⟩ := comp_runs (V := V) (X := X) (R := R) c ρ s env w hq hw
  refine ⟨fun m hm => ?_, ps, fun importer => ?_⟩
  · obtain ⟨l, hl, h⟩ := h1 m hm
    exact ⟨l, hl, fun importer => h importer _⟩
  · unfold moduleTask
    rw [h2]
    cases (ecmaAwait ρ s env).exc <;> rfl

/-- **An `await` of a pending promise waits for it** (req source.module.top-level-await): the module writes
  nothing while the promise is pending; when it is fulfilled, the rest is queued with its value,
  and when it is rejected, what handles the exception is queued. -/
theorem await_pending {n : Nat} (x : Nat) (p : Fin n) (env : Vars J) (k : Vars J → HP V X J)
    (h : Vars J → J → HP V X J) (w : W V X R J) (hp : w.proms[p.val]? = some (.pending []))
    (r : Except J J) :
    let w1 := task c (comp c.undef (.awaitP x p) env k h) w
    w1.log = w.log ∧ w1.q = w.q ∧ (settleP p r w1).log = w.log ∧
      (settleP p r w1).q = w.q ++ [.job (match r with
        | .ok v => k (env.put x v)
        | .error e => h env e)] := by
  have hlt : p.val < w.proms.length := (List.getElem?_eq_some_iff.mp hp).1
  have e : task c (comp c.undef (.awaitP x p) env k h) w =
      { w with proms := w.proms.set p (.pending [fun r => match r with
        | .ok v => k (env.put x v)
        | .error e => h env e]) } := by
    simp only [task, comp, exec, thenW, hp, report, List.nil_append]
  dsimp only
  rw [e]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp only [settleP, List.getElem?_set_self hlt, List.map_cons, List.map_nil]

end SvelteReactivity.Pkg01SourceText04
