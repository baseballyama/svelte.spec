/-
  Annex D.1, package 04-state-06: passing state to functions, and state across modules
  (sec-state-passing, sec-state-modules-runtime).

  * `passing_value`, `param_fixed` (req state.passing.value): `f(x)` runs `f` exactly as the call with the current value of
    `x` as a literal does, after one Get of `x`, and the parameter keeps that value whatever is written later.
  * `passing_proxy`, `prop_read` (req state.passing.proxy): the argument is the proxy itself, and a later read of a
    property through the parameter gives the current value of its source, with a Get of that source.
  * `fn_getter`, `member_getter` (req state.passing.accessor): a function, a getter and a pair of accessors
    that read `x` give its current value at every call, with a Get of `x`.
  * `reaction_depends`, `accessor_depends`, `property_depends`: a reaction of any kind that arrives at such a read, through any
    calls, depends on the source, on the machine.
  * `accessor_reruns`, `property_reruns` (req state.passing.accessor, req state.passing.proxy, req state.module.import-reactive): an event
    handler that arrives at an assignment that changes the state variable or the property schedules every live
    effect that depends on it, whichever module the function that assigns belongs to.

  Clause references: sec-state-passing, sec-state-modules-runtime, sec-get, sec-set, sec-stateproxyget,
  sec-stateproxyset, sec-createpropertysource, sec-updatereaction, sec-markreactions, sec-scheduleeffect.
-/
import SvelteReactivity.Pkg04State06Unsafe
import SvelteReactivity.Pkg04State06Foreign
import SvelteReactivity.Rows46GapTop

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Rows46 SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {eq : Nat → SV P → SV P → Bool}

/-! ### What a part of a program does, the program does -/

/-- A property of the operations that a run performs, which every longer run has too. -/
structure Mono (eq : Nat → SV P → SV P → Bool) (K : ∀ {α : Type}, Prg (SV P) α → (Nat → SV P) → Prop) : Prop where
  first : ∀ {α β : Type} {p : Prg (SV P) α} {f : α → Prg (SV P) β} {σ : Nat → SV P}, K p σ → K (p.bind f) σ
  after : ∀ {α β : Type} {p : Prg (SV P) α} {f : α → Prg (SV P) β} {σ : Nat → SV P}, K (f (p.exec eq σ).1) (p.exec eq σ).2.2 →
    K (p.bind f) σ

section mono
variable {K : ∀ {α : Type}, Prg (SV P) α → (Nat → SV P) → Prop} (L : Mono eq K)
include L

theorem Mono.bindFirst {α β : Type} {m : M P α} {f : α → M P β} {h : H P} {σ : Nat → SV P} (hm : K (m h) σ) : K (M.bind m f h) σ :=
  L.first hm

theorem Mono.bindAfter {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {σ σ1 : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))}
    (hm : (m h).exec eq σ = (.ok a h1, A, σ1)) (hf : K (f a h1) σ1) : K (M.bind m f h) σ := by
  refine L.after ?_
  rw [hm]; exact hf

/-- The evaluation of a program does what the part that it arrives at does. -/
theorem Mono.reaches {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h h' : H P} {σ σ' : Nat → SV P}
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ h σ) (hw : K (evalT E J loaded n' w ρ' h') σ') : K (evalT E J loaded n t ρ h) σ := by
  induction hr with
  | here => exact hw
  | @first n t a ρ h σ hf _ ih =>
    cases t <;> simp only [Tm.first, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;> exact L.bindFirst ih
  | @second n t a b ρ h h1 σ σ1 v hf hs ha _ ih =>
    obtain ⟨A, ha⟩ := ha
    cases t <;> simp only [Tm.first, Tm.second, Option.some.injEq, reduceCtorEq] at hf hs <;> subst hf <;> subst hs
    case seq => exact L.bindAfter ha ih
    all_goals exact L.bindAfter ha (L.bindFirst ih)
  | letBody he _ ih => obtain ⟨A, he⟩ := he; exact L.bindAfter he ih
  | stateBody he hs _ ih =>
    obtain ⟨A, he⟩ := he
    exact L.bindAfter he (L.bindAfter rfl (L.bindAfter hs ih))
  | call hf ha _ ih =>
    obtain ⟨A, hf⟩ := hf; obtain ⟨B, ha⟩ := ha
    exact L.bindAfter hf (L.bindAfter ha ih)
  | getter ho hk _ ih =>
    obtain ⟨A, ho⟩ := ho
    refine L.bindAfter ho ?_
    simp only [getP, hk]; exact ih
  | branch hc _ ih =>
    obtain ⟨A, hc⟩ := hc
    refine L.bindAfter hc ?_
    split <;> rename_i hb <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] at ih <;> exact ih

end mono

/-- The run reads `s` with a Get (sec-get). -/
def Gets (eq : Nat → SV P → SV P → Bool) (s : Nat) {α : Type} (p : Prg (SV P) α) (σ : Nat → SV P) : Prop :=
  s ∈ Prg.Act.tracked (p.exec eq σ).2.1

theorem mono_gets (s : Nat) : Mono eq (fun p σ => Gets eq s p σ) where
  first := fun {α β p f σ} hp => by
    unfold Gets at hp ⊢
    rw [Prg.exec_bind, tracked_append]
    exact List.mem_append_left _ hp
  after := fun {α β p f σ} hp => by
    unfold Gets at hp ⊢
    rw [Prg.exec_bind, tracked_append]
    exact List.mem_append_right _ hp

theorem changes_after (s : Nat) {α β : Type} (f : α → Prg (SV P) β) : ∀ (p : Prg (SV P) α) (σ : Nat → SV P),
    (f (p.exec eq σ).1).Changes eq s (p.exec eq σ).2.2 → (p.bind f).Changes eq s σ
  | .ret _, _, h => h
  | .get t k, σ, h => changes_after s f (k (σ t)) σ h
  | .peek t k, σ, h => changes_after s f (k (σ t)) σ h
  | .set t v k, σ, h => .inr (changes_after s f k _ h)

/-- The run performs a Set of `s` that changes its value (`Prg.Changes`, step 1 of sec-internalset). -/
theorem mono_changes (s : Nat) : Mono eq (fun p σ => p.Changes eq s σ) where
  first := fun {_ _ p f σ} hp => hp.bind eq s f σ p
  after := fun {_ _ p f σ} hp => changes_after s f p σ hp

/-! ### Reads of a state variable -/

/-- A Get outside a tracking context is a look (steps 1 and 3 of sec-get). -/
def isTracked (h : H P) (s : Nat) : Bool := !(h.untrack || decide (s ∈ h.owned))

theorem getS_exec (h : H P) (σ : Nat → SV P) (s : Nat) : ((M.getS s h).exec eq σ).1 = .ok (cur h σ s) h ∧
    ((M.getS s h).exec eq σ).2.2 = σ ∧ Prg.Act.tracked ((M.getS s h).exec eq σ).2.1 = (if isTracked h s = true then [s] else []) := by
  unfold M.getS isTracked
  by_cases hu : h.untrack = true <;> by_cases ho : s ∈ h.owned <;> simp [hu, ho, Prg.exec, Prg.Act.tracked, cur]

theorem getVar_run (h : H P) (σ : Nat → SV P) (s : Nat) : ((getVar s h).exec eq σ).1 = .ok (val h σ s) h ∧
    ((getVar s h).exec eq σ).2.2 = σ ∧ Prg.Act.tracked ((getVar s h).exec eq σ).2.1 = (if isTracked h s = true then [s] else []) := by
  obtain ⟨h1, h2, h3⟩ := getS_exec (eq := eq) h σ s
  have hb : ((getVar s h).exec eq σ) = (.ok (val h σ s) h, ((M.getS s h).exec eq σ).2.1 ++ [], σ) := by
    show ((M.bind (M.getS s) (fun v => M.pure (decode v)) h).exec eq σ) = _
    rw [bind_ok (h1 := h) (a := cur h σ s) (A := ((M.getS s h).exec eq σ).2.1) (σ1 := σ) (Prod.ext h1 (Prod.ext rfl h2))]
    rfl
  rw [hb, List.append_nil]
  exact ⟨rfl, rfl, h3⟩

/-- What the evaluation of a reference to `x` is: its value is the current value of `x`, it changes nothing, and it
  is one Get of `x`. -/
structure ReadsVar (eq : Nat → SV P → SV P → Bool) (s : Nat) (h : H P) (σ : Nat → SV P) (p : Prg (SV P) (Res P (LV P))) : Prop where
  value : (p.exec eq σ).1 = .ok (.js (val h σ s)) h
  same : (p.exec eq σ).2.2 = σ
  gets : Prg.Act.tracked (p.exec eq σ).2.1 = if isTracked h s = true then [s] else []

theorem ReadsVar.exec {s : Nat} {h : H P} {σ : Nat → SV P} {p : Prg (SV P) (Res P (LV P))} (hp : ReadsVar eq s h σ p) :
    p.exec eq σ = (.ok (.js (val h σ s)) h, (p.exec eq σ).2.1, σ) := Prod.ext hp.value (Prod.ext rfl hp.same)

theorem readB_reads (s : Nat) (raw : Bool) (h : H P) (σ : Nat → SV P) : ReadsVar eq s h σ (readB (some (.ref s raw)) h) := by
  obtain ⟨h1, h2, h3⟩ := getVar_run (eq := eq) h σ s
  have hb : ((readB (some (.ref s raw)) h : Prg (SV P) (Res P (LV P))).exec eq σ) =
      (.ok (.js (val h σ s)) h, ((getVar s h).exec eq σ).2.1 ++ [], σ) := by
    show ((M.bind (getVar s) (fun v => M.pure (LV.js v)) h).exec eq σ) = _
    rw [bind_ok (h1 := h) (a := val h σ s) (A := ((getVar s h).exec eq σ).2.1) (σ1 := σ) (Prod.ext h1 (Prod.ext rfl h2))]
    rfl
  refine ⟨by rw [hb], by rw [hb], by rw [hb, List.append_nil]; exact h3⟩

/-- A reference to a state variable evaluates to its current value (sec-state-passing). -/
theorem var_reads {n x s : Nat} {raw : Bool} {ρ : Rho P} (hx : find ρ x = some (.ref s raw)) (h : H P) (σ : Nat → SV P) :
    ReadsVar eq s h σ (evalT E J loaded (n + 1) (.var x) ρ h) := by
  show ReadsVar eq s h σ (readB (find ρ x) h)
  rw [hx]; exact readB_reads s raw h σ

/-! ### Passing a value and a proxy -/

/-- The literal of a primitive value; `undefined` for another value. -/
def lit : XJ P → Tm P
  | .prim p => .prim p
  | _ => .undef

/-- **An argument is passed by value** (req state.passing.value). For every function `f` and every state variable `x` whose
  value is a primitive or `undefined`, `f(x)` is the call of `f` with the current value of `x` as a literal: the same
  result or exception, the same writes and the same values of all sources. It reads `x` once, before `f` runs; the
  function has no access to the variable. The current value is that after the evaluation of the expression `f`. -/
theorem passing_value {n x s : Nat} {raw : Bool} {f : Tm P} {ρ : Rho P} (hx : find ρ x = some (.ref s raw)) {h h1 : H P}
    {σ σ1 : Nat → SV P} {w : LV P} {A : List (Prg.Act (SV P))} (hf : (evalT E J loaded (n + 1) f ρ h).exec eq σ = (.ok w h1, A, σ1))
    (hv : val h1 σ1 s = .undef ∨ ∃ p, val h1 σ1 s = .prim p) :
    ∃ B C, (∀ t v, Prg.Act.set t v ∉ B) ∧
      Prg.Act.tracked B = (if isTracked h1 s = true then [s] else []) ∧
      ((evalT E J loaded (n + 2) (.app f (.var x)) ρ h).exec eq σ).2.1 = A ++ (B ++ C) ∧
      ((evalT E J loaded (n + 2) (.app f (lit (val h1 σ1 s))) ρ h).exec eq σ).2.1 = A ++ C ∧
      ((evalT E J loaded (n + 2) (.app f (.var x)) ρ h).exec eq σ).1 = ((evalT E J loaded (n + 2) (.app f (lit (val h1 σ1 s))) ρ h).exec eq σ).1 ∧
      ((evalT E J loaded (n + 2) (.app f (.var x)) ρ h).exec eq σ).2.2 =
        ((evalT E J loaded (n + 2) (.app f (lit (val h1 σ1 s))) ρ h).exec eq σ).2.2 := by
  have h2 := var_reads (E := E) (J := J) (loaded := loaded) (eq := eq) (n := n) hx h1 σ1
  have h3 : (evalT E J loaded (n + 1) (lit (val h1 σ1 s)) ρ h1).exec eq σ1 = (.ok (.js (val h1 σ1 s)) h1, [], σ1) := by
    rcases hv with hv | ⟨p, hv⟩ <;> rw [hv] <;> rfl
  have hB : ∀ t v, Prg.Act.set t v ∉ ((evalT E J loaded (n + 1) (.var x) ρ h1).exec eq σ1).2.1 := by
    intro t v
    show _ ∉ ((readB (find ρ x) h1).exec eq σ1).2.1
    rw [hx]
    show _ ∉ ((M.bind (getVar s) (fun v => M.pure (LV.js v)) h1).exec eq σ1).2.1
    unfold M.bind getVar
    simp only [M.bind_eq, M.pure_eq, M.bind, M.getS]
    split <;> simp [Prg.bind, Prg.exec, M.pure]
  let K : M P (LV P) := match (generalizing := false) w with
    | .clo y b ρ' => evalT E J loaded (n + 1) b ((y, .js (val h1 σ1 s)) :: ρ')
    | _ => M.throw .typeError
  have e1 : (evalT E J loaded (n + 2) (.app f (.var x)) ρ h).exec eq σ = (((K h1).exec eq σ1).1,
      A ++ (((evalT E J loaded (n + 1) (.var x) ρ h1).exec eq σ1).2.1 ++ ((K h1).exec eq σ1).2.1), ((K h1).exec eq σ1).2.2) := by
    refine (bind_ok hf).trans ?_
    rw [bind_ok h2.exec]; cases w <;> rfl
  have e2 : (evalT E J loaded (n + 2) (.app f (lit (val h1 σ1 s))) ρ h).exec eq σ = (((K h1).exec eq σ1).1,
      A ++ ((K h1).exec eq σ1).2.1, ((K h1).exec eq σ1).2.2) := by
    refine (bind_ok hf).trans ?_
    rw [bind_ok h3]; cases w <;> rfl
  exact ⟨_, ((K h1).exec eq σ1).2.1, hB, h2.gets, by rw [e1], by rw [e2], by rw [e1, e2], by rw [e1, e2]⟩

/-- **The callee does not observe later assignments** (req state.passing.value): the parameter `y` is bound to the value, not
  to the variable, so a reference to it, in the function or in a function that it created, evaluates to that value
  at every later time: in every memory and for all values of the sources, whatever has been assigned; it reads no
  source. The same binding is what the callee gets for a proxy (req state.passing.proxy). -/
theorem param_fixed (n y : Nat) (v : XJ P) (ρ : Rho P) (h : H P) :
    evalT E J loaded (n + 1) (.var y) ((y, .js v) :: ρ) h = .ret (.ok (.js v) h) := by
  show readB (find ((y, .js v) :: ρ) y) h = _
  simp only [find, ite_true]; rfl

/-- **The call binds the parameter to the current value of the variable** (req state.passing.value, req state.passing.proxy),
  whatever the value is: a primitive, or the state proxy that the variable holds. The body runs in the scope of the
  function. -/
theorem passing_proxy {n x s y : Nat} {raw : Bool} {b f : Tm P} {ρ ρ1 : Rho P} (hx : find ρ x = some (.ref s raw)) {h h1 : H P}
    {σ σ1 : Nat → SV P} {A : List (Prg.Act (SV P))} (hf : (evalT E J loaded (n + 1) f ρ h).exec eq σ = (.ok (.clo y b ρ1) h1, A, σ1)) :
    ((evalT E J loaded (n + 2) (.app f (.var x)) ρ h).exec eq σ).1 =
        ((evalT E J loaded (n + 1) b ((y, .js (val h1 σ1 s)) :: ρ1) h1).exec eq σ1).1 ∧
      ((evalT E J loaded (n + 2) (.app f (.var x)) ρ h).exec eq σ).2.2 =
        ((evalT E J loaded (n + 1) b ((y, .js (val h1 σ1 s)) :: ρ1) h1).exec eq σ1).2.2 := by
  have h2 := var_reads (E := E) (J := J) (loaded := loaded) (eq := eq) (n := n) hx h1 σ1
  show ((M.bind (evalT E J loaded (n + 1) f ρ) _ h).exec eq σ).1 = _ ∧ ((M.bind (evalT E J loaded (n + 1) f ρ) _ h).exec eq σ).2.2 = _
  rw [bind_ok hf, bind_ok h2.exec]
  exact ⟨rfl, rfl⟩

/-! ### Accessors -/

/-- **A function that reads a state variable returns its current value each time it is called** (req state.passing.accessor):
  `f` evaluates to a function whose body is the reference to `x`; the memory and the values are those at the call. -/
theorem fn_getter {n x s y : Nat} {raw : Bool} {f a : Tm P} {ρ ρ1 : Rho P} (hx : find ρ1 x = some (.ref s raw)) (hxy : y ≠ x)
    {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {v : LV P} {A B : List (Prg.Act (SV P))}
    (hf : (evalT E J loaded (n + 1) f ρ h).exec eq σ = (.ok (.clo y (.var x) ρ1) h1, A, σ1))
    (ha : (evalT E J loaded (n + 1) a ρ h1).exec eq σ1 = (.ok v h2, B, σ2)) :
    ((evalT E J loaded (n + 2) (.app f a) ρ h).exec eq σ).1 = .ok (.js (val h2 σ2 s)) h2 ∧
    ((evalT E J loaded (n + 2) (.app f a) ρ h).exec eq σ).2.2 = σ2 ∧
    (isTracked h2 s = true → Gets eq s (evalT E J loaded (n + 2) (.app f a) ρ h) σ) := by
  have hx' : find ((y, v) :: ρ1) x = some (.ref s raw) := by simp only [find, hxy, ite_false]; exact hx
  have h3 := var_reads (E := E) (J := J) (loaded := loaded) (eq := eq) (n := n) hx' h2 σ2
  have h4 : (evalT E J loaded (n + 2) (.app f a) ρ h).exec eq σ = (.ok (.js (val h2 σ2 s)) h2, A ++ (B ++
      ((evalT E J loaded (n + 1) (.var x) ((y, v) :: ρ1) h2).exec eq σ2).2.1), σ2) := by
    show (M.bind (evalT E J loaded (n + 1) f ρ) _ h).exec eq σ = _
    rw [bind_ok hf, bind_ok ha]
    show (((evalT E J loaded (n + 1) (.var x) ((y, v) :: ρ1) h2).exec eq σ2).1, _, _) = _
    rw [h3.value]
    show (_, _, ((evalT E J loaded (n + 1) (.var x) ((y, v) :: ρ1) h2).exec eq σ2).2.2) = _
    rw [h3.same]
  refine ⟨by rw [h4], by rw [h4], fun ht => ?_⟩
  unfold Gets
  rw [h4, tracked_append, tracked_append, h3.gets, ht]
  simp

/-- What a member of an object with accessors is, when it reads the state variable with the source `s`: a getter whose body
  is the reference to `x`, or a pair of accessors of the variable (a state field of a class is one,
  sec-state-fields). -/
inductive Reader (s : Nat) : LV P → Prop
  | getter {x : Nat} {raw : Bool} {ρ : Rho P} : find ρ x = some (.ref s raw) → Reader s (.acc (.var x) ρ)
  | cell (raw : Bool) : Reader s (.ref s raw)

/-- **An accessor property that reads a state variable returns its current value each time it is read** (req
  state.passing.accessor): a getter of an object, an accessor of a class, a state field. -/
theorem member_getter {n s : Nat} {o : Tm P} {k : PKey} {fs : List (PKey × LV P)} {w : LV P} (hk : find fs k = some w) (hw : Reader s w)
    {ρ : Rho P} {h h1 : H P} {σ σ1 : Nat → SV P} {A : List (Prg.Act (SV P))}
    (ho : (evalT E J loaded (n + 1) o ρ h).exec eq σ = (.ok (.rcd fs) h1, A, σ1)) :
    ((evalT E J loaded (n + 2) (.get o k) ρ h).exec eq σ).1 = .ok (.js (val h1 σ1 s)) h1 ∧
    ((evalT E J loaded (n + 2) (.get o k) ρ h).exec eq σ).2.2 = σ1 ∧
    (isTracked h1 s = true → Gets eq s (evalT E J loaded (n + 2) (.get o k) ρ h) σ) := by
  have h3 : ReadsVar eq s h1 σ1 (getP E (evalT E J loaded (n + 1)) (.rcd fs) k h1) := by
    cases hw with
    | getter hx => simp only [getP, hk]; exact var_reads hx h1 σ1
    | cell raw => simp only [getP, hk]; exact readB_reads s raw h1 σ1
  have h4 : (evalT E J loaded (n + 2) (.get o k) ρ h).exec eq σ =
      (.ok (.js (val h1 σ1 s)) h1, A ++ ((getP E (evalT E J loaded (n + 1)) (.rcd fs) k h1).exec eq σ1).2.1, σ1) := by
    show (M.bind (evalT E J loaded (n + 1) o ρ) _ h).exec eq σ = _
    rw [bind_ok ho, h3.value, h3.same]
  refine ⟨by rw [h4], by rw [h4], fun ht => ?_⟩
  unfold Gets
  rw [h4, tracked_append, h3.gets, ht]
  simp

/-- After the assignment `x = v`, the current value of `x`, which every accessor then returns, is the value that the
  assignment stored, or the value that StrictEquals finds equal to it. -/
theorem val_written {h : H P} {s : Nat} (raw : Bool) (v : XJ P) (σ : Nat → SV P) (hs : s < h.nsrc) (hw : MayWrite s h)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    ∃ pv h', ((setVarX E s raw v h).exec eq σ).1 = .ok pv h' ∧
      val h' ((setVarX E s raw v h).exec eq σ).2.2 s = (if svEq E.O (.js pv) (cur h σ s) = false then pv else val h σ s) := by
  obtain ⟨pv, h', _, h2, h3⟩ := setVarX_exec E eq σ raw v hs hw hEq
  refine ⟨pv, h', by rw [h3], ?_⟩
  rw [h3]
  unfold val
  have hc : cur h' (setTo E.O h σ s (.js pv)) s = cur h (setTo E.O h σ s (.js pv)) s := h2.cur _ hs
  dsimp only
  rw [hc, cur_setTo]
  split <;> rfl

/-! ### Reads of a property of a state proxy -/

/-- The property is one that a state proxy reads through a source (steps 3 and 4 of sec-stateproxyget): it has a source, the
  target has it as a writable data property, or no object has it. The others are accessors and methods of the
  target and what it inherits. -/
def Sourced (E : Env P) (h : H P) (r : PR P) (k : PKey) : Prop :=
  (∃ s, srcOf r.sources k = some s) ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true

theorem srcOf_append {l : List (PKey × Nat)} {k : PKey} {s : Nat} (h : srcOf l k = none) : srcOf (l ++ [(k, s)]) k = some s := by
  induction l with
  | nil => simp [srcOf]
  | cons a l ih =>
    obtain ⟨k', s'⟩ := a
    simp only [List.cons_append, srcOf] at h ⊢
    split at h
    · cases h
    · rename_i hk; simp only [hk, ite_false]; exact ih h

theorem addSrc_at {h : H P} {i s : Nat} {r : PR P} (k : PKey) (hr : prxAt h i = some r) :
    prxAt (addSrcH i k s h) i = some { r with sources := r.sources ++ [(k, s)] } := by
  unfold addSrcH
  rw [hr]
  exact lset_self h.prx i _ r hr

theorem createProp_ret (i : Nat) (k : PKey) (v : SV P) (h : H P) {r : PR P} (hr : prxAt h i = some r) :
    ∃ h', createProp i k v h = .ret (.ok h.nsrc h') ∧ prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] } := by
  obtain ⟨own, hown⟩ : ∃ own, (match prxAt h i with | some r => ownAs h r.born | none => false) = own := ⟨_, rfl⟩
  obtain ⟨h1, e1, e2, _⟩ := SrcAt.newSrc_eq v own h
  refine ⟨addSrcH i k h.nsrc h1, ?_, addSrc_at k (by simp only [prxAt, e2]; exact hr)⟩
  unfold createProp
  simp only [hr] at hown ⊢
  rw [hown]
  simp only [M.bind, e1, Prg.bind, addSource_eq, M.pure]

theorem proxifyO_ret (own : Bool) (v : XJ P) (h : H P) : ∃ pv h', proxifyO E own v h = .ret (.ok pv h') ∧
    ∀ i r, prxAt h i = some r → prxAt h' i = some r := by
  have key : ∀ (l : List (PR P)) (r0 r : PR P) (i : Nat), l[i]? = some r → (l ++ [r0])[i]? = some r := fun l r0 r i hi => by
    rw [List.getElem?_append_left (lt_of_getElem?_some hi)]; exact hi
  unfold proxifyO
  split
  · exact ⟨_, _, rfl, fun _ _ h => h⟩
  · split
    · exact ⟨_, _, rfl, fun i r hr => key _ _ _ _ hr⟩
    · exact ⟨_, _, rfl, fun i r hr => key _ _ _ _ hr⟩
    · exact ⟨_, _, rfl, fun _ _ h => h⟩

/-- Step 4.a of sec-stateproxyget does nothing with sources when the property is absent or a data property. -/
theorem initial_ret {h : H P} {i : Nat} {r : PR P} {k : PKey} (hr : prxAt h i = some r)
    (hk : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true) :
    ∃ v h', initial E r.born r.target k (tHas E h.objs r.target k) h = .ret (.ok v h') ∧ prxAt h' i = some r := by
  unfold initial
  by_cases hh : tHas E h.objs r.target k = true
  · have ht : tracked E h.objs r.target k = true := by
      rcases hk with hk | hk
      · rw [hh] at hk; cases hk
      · exact hk
    have hd : ∃ v e c, tGop E h.objs r.target k = some (.data v true e c) := by
      unfold tracked at ht
      split at ht
      · rename_i v e c hd; exact ⟨v, e, c, hd⟩
      · cases ht
    obtain ⟨v, e, c, hd⟩ := hd
    have hg : tGet E r.target k r.target h = .ret (.ok v h) := by simp only [tGet, hd]; rfl
    obtain ⟨pv, h', h1, h2⟩ := proxifyO_ret (E := E) (ownAs h r.born) v h
    refine ⟨.js pv, h', ?_, h2 i r hr⟩
    simp only [hh, ite_true, M.bind_eq, M.pure_eq, M.bind, hg, Prg.bind, h1, M.pure]
    rfl
  · refine ⟨.missing, h, ?_, hr⟩
    simp only [hh, Bool.false_eq_true, ite_false]; rfl

/-- **A read of a property through the proxy** (req state.passing.proxy, req state.module.import-reactive): in a run that did not
  create the proxy, outside `untrack`, wherever the read is performed, StateProxyGet reads the source of the
  property with a Get and returns its current value, also when it is the first read of the property, which
  creates the source. -/
theorem prop_read (hE : EnvSrc E) {h : H P} (hi : SrcInv h) (hu : h.untrack = false) (hrx : h.rx.isSome = true) {i : Nat} {r : PR P}
    (hr : prxAt h i = some r) (hb : r.born ≠ h.run) {k : PKey} (hk : Sourced E h r k) (σ : Nat → SV P) :
    ∃ s r' h', prxAt h' i = some r' ∧ srcOf r'.sources k = some s ∧ ((pget E i k h).exec eq σ).1 = .ok (val h' σ s) h' ∧
      ((pget E i k h).exec eq σ).2.2 = σ ∧ Gets eq s (pget E i k h) σ := by
  have fin : ∀ {h1 : H P} {r1 : PR P} {s : Nat}, SrcInv h1 → SameRun h h1 → prxAt h1 i = some r1 → r1.born = r.born → srcOf r1.sources k = some s →
      ((M.bind (M.getS s) (fun v => M.pure (decode v)) h1).exec eq σ).1 = .ok (val h1 σ s) h1 ∧
      ((M.bind (M.getS s) (fun v => M.pure (decode v)) h1).exec eq σ).2.2 = σ ∧ Gets eq s (M.bind (M.getS s) (fun v => M.pure (decode v)) h1) σ := by
    intro h1 r1 s i1 s1 hr1 hb1 hs
    have ht : isTracked h1 s = true := by
      have h2 := i1.foreign (by rw [s1.rx]; exact hrx) i r1 hr1 (by rw [hb1, s1.run]; exact hb) (k, s) ?_
      · simp [isTracked, s1.untrack, hu, h2]
      · revert hs
        generalize r1.sources = l
        intro hs
        induction l with
        | nil => cases hs
        | cons a l ih =>
          obtain ⟨k', s'⟩ := a
          unfold srcOf at hs
          split at hs
          · rename_i h3; cases hs; subst h3; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hs)
    obtain ⟨a1, a2, a3⟩ := getVar_run (eq := eq) h1 σ s
    exact ⟨a1, a2, by unfold Gets; rw [show M.bind (M.getS s) (fun v => M.pure (decode v)) h1 = getVar s h1 from rfl, a3, ht]; simp⟩
  cases hs : srcOf r.sources k with
  | some s =>
    have hp : pget E i k h = M.bind (M.getS s) (fun v => M.pure (decode v)) h := by simp only [pget, hr, hs]
    obtain ⟨a1, a2, a3⟩ := fin hi (.refl h) hr rfl hs
    exact ⟨s, r, h, hr, hs, by rw [hp]; exact a1, by rw [hp]; exact a2, by rw [hp]; exact a3⟩
  | none =>
    have hk : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true := by
      rcases hk with ⟨s, h1⟩ | h1
      · rw [hs] at h1; cases h1
      · exact h1
    obtain ⟨v, h1, e1, hr1⟩ := initial_ret (E := E) hr hk
    obtain ⟨h2, e2, hr2⟩ := createProp_ret i k v h1 hr1
    have hc : (!(tHas E h.objs r.target k) || tracked E h.objs r.target k) = true := by rcases hk with h | h <;> simp [h]
    have hp : pget E i k h = M.bind (M.getS h1.nsrc) (fun v => M.pure (decode v)) h2 := by
      simp only [pget, hr, hs, hc, ite_true]
      show M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) _ h = _
      simp only [M.bind, e1, Prg.bind, e2]
    have a1 := (prm_src hE).initial r.born r.target k (tHas E h.objs r.target k) h hi
    rw [e1] at a1
    obtain ⟨b1, _, b3⟩ := a1
    have a2 := SrcAt.createProp i k v h1 b1
    rw [e2] at a2
    obtain ⟨c1, _, c3⟩ := a2
    have hs2 : srcOf (r.sources ++ [(k, h1.nsrc)]) k = some h1.nsrc := srcOf_append hs
    obtain ⟨d1, d2, d3⟩ := fin c1 (b3.trans c3) hr2 rfl hs2
    exact ⟨h1.nsrc, _, h2, hr2, hs2, by rw [hp]; exact d1, by rw [hp]; exact d2, by rw [hp]; exact d3⟩

/-! ### On the machine -/

theorem mem_map_sigs {l : List Nat} {s : Nat} (h : s ∈ l) : Sig.src s ∈ addSigs [] (l.map Sig.src) :=
  mem_addSigs _ _ _ (List.mem_map_of_mem h)

/-- **A reaction depends on what its program reads with a Get at any point** (sec-get, Theorem D): the function of the
  reaction is the program `t`, whose evaluation arrives at `w`, through any calls and getters. -/
theorem reaction_depends (g : Graph (SV P)) (hv : g.variant = .spec) {c : Option Mode} {k : RK} {e n n' s : Nat} {t w : Tm P} {ρ ρ' : Rho P}
    (hge : g.eff e = reaction E J loaded c k n t ρ) {st : St (SV P)} {h h' : H P} (hm : st.src.val cell = .mem h) {σ' : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals n' w ρ' h' σ' n t ρ
      (beginRun (kindIn (runesFlag loaded c) k) (startRun (kindIn (runesFlag loaded c) k) h)) st.src.val)
    (hw : Gets g.srcEquals s (evalT E J loaded n' w ρ' h') σ') : Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  rw [react_run_deps g hv e _ _ hge st h hm]
  apply mem_map_sigs
  exact (mono_gets (eq := g.srcEquals) s).bindFirst ((mono_gets s).reaches hr hw)

/-- State that existed when the run started is tracked everywhere in the run outside `untrack` (`old_source`). -/
theorem tracked_old {k : RK} {h h' : H P} (hs : SameRun (beginRun k h) h') {s : Nat} (hlt : s < h.nsrc) : isTracked h' s = true := by
  have h1 := old_source hs hlt
  have h2 : h'.untrack = false := hs.untrack
  simp [isTracked, h1, h2]

/-- **Reading an accessor in a reaction makes the reaction depend on the state variable** (req state.passing.accessor). `w` is
  the reference to `x`, in the reaction or in a function or a getter that it calls at any depth (`Reaches.call`,
  `Reaches.getter`); `x` existed when the run started. A pair of accessors is `cell_depends`. -/
theorem accessor_depends (hO : EnvOwn E) (g : Graph (SV P)) (hv : g.variant = .spec) {c : Option Mode} {k : RK} {e n n' s x : Nat}
    {raw : Bool} {t : Tm P} {ρ ρ' : Rho P} (hge : g.eff e = reaction E J loaded c k n t ρ) {st : St (SV P)} {h h' : H P}
    (hm : st.src.val cell = .mem h) (hver : Versions h) (hlt : s < h.nsrc) {σ' : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals (n' + 1) (.var x) ρ' h' σ' n t ρ
      (beginRun (kindIn (runesFlag loaded c) k) (startRun (kindIn (runesFlag loaded c) k) h)) st.src.val)
    (hx : find ρ' x = some (.ref s raw)) : Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  obtain ⟨_, _, hs⟩ := reaches_own hO hr (ownInv_begin (h := startRun (kindIn (runesFlag loaded c) k) h) hver _)
  refine reaction_depends g hv hge hm hr ?_
  unfold Gets
  rw [(var_reads hx h' σ').gets, tracked_old (h := startRun (kindIn (runesFlag loaded c) k) h) hs hlt]
  simp

/-- The same for a pair of accessors or a state field `o.k` (req state.passing.accessor). -/
theorem cell_depends (hO : EnvOwn E) (g : Graph (SV P)) (hv : g.variant = .spec) {c : Option Mode} {k : RK} {e n n' s : Nat}
    {t o : Tm P} {key : PKey} {ρ ρ' : Rho P} (hge : g.eff e = reaction E J loaded c k n t ρ) {st : St (SV P)} {h h' h1 : H P}
    (hm : st.src.val cell = .mem h) (hver : Versions h) (hlt : s < h.nsrc) {σ' σ1 : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals (n' + 2) (.get o key) ρ' h' σ' n t ρ
      (beginRun (kindIn (runesFlag loaded c) k) (startRun (kindIn (runesFlag loaded c) k) h)) st.src.val)
    {fs : List (PKey × LV P)} {w : LV P} (ho : Runs E J loaded g.srcEquals (n' + 1) o ρ' h' σ' (.rcd fs) h1 σ1)
    (hk : find fs key = some w) (hw : Reader s w) : Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  obtain ⟨i1, _, hs⟩ := reaches_own hO hr (ownInv_begin (h := startRun (kindIn (runesFlag loaded c) k) h) hver _)
  obtain ⟨_, _, hs1⟩ := runs_own hO i1 ho
  obtain ⟨A, ho⟩ := ho
  refine reaction_depends g hv hge hm hr ((member_getter hk hw ho).2.2 ?_)
  exact tracked_old (h := startRun (kindIn (runesFlag loaded c) k) h) (hs.trans hs1) hlt

/-- The property sources of the proxies are sources that exist: what a well-formed memory has (`WF`). -/
def Sources (h : H P) : Prop := ∀ i r, prxAt h i = some r → ∀ ks ∈ r.sources, ks.2 < h.nsrc

theorem Sources.of_wf {h : H P} (hw : WF E h) : Sources h := fun i r hr ks hks =>
  (hw.srcs _ ((allSrcs_mem (show h.prx[i]? = some r from hr)).2 ks hks)).2

theorem reaches_src (hE : EnvSrc E) {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h h' : H P} {σ σ' : Nat → SV P}
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ h σ) (hi : SrcInv h) : SrcInv h' := by
  have one : ∀ {n : Nat} {t : Tm P} {ρ : Rho P} {h h1 : H P} {σ σ1 : Nat → SV P} {v : LV P}, SrcInv h →
      Runs E J loaded eq n t ρ h σ v h1 σ1 → SrcInv h1 := by
    intro n t ρ h h1 σ σ1 v hi ⟨A, hr⟩
    have := Prg.All.exec eq σ _ (src_evalT (J := J) (loaded := loaded) hE n t ρ h hi)
    rw [hr] at this; exact this.1
  induction hr with
  | here => exact hi
  | first _ _ ih => exact ih hi
  | second _ _ ha _ ih => exact ih (one hi ha)
  | letBody he _ ih => exact ih (one hi he)
  | @stateBody n x s raw e b ρ h h1 h2 σ σ1 σ2 v A he hs _ ih =>
    have := Prg.All.exec eq σ1 _ ((prm_src hE).stateVar raw v h1 (one hi he))
    rw [hs] at this; exact ih this.1
  | call hf ha _ ih => exact ih (one (one hi hf) ha)
  | getter ho _ _ ih => exact ih (one hi ho)
  | branch hc _ ih => exact ih (one hi hc)

/-- **Reading a property of a state proxy makes the reaction depend on the property** (req state.module.import-reactive, req
  state.passing.proxy). The reaction, of any kind and in a component of any mode, arrives at `o.key`, where `o` (an
  imported binding, a parameter, any expression) evaluates to a proxy that existed when the run started, for example
  one that a module created. Then the property has a source, the reaction depends on it, and the value read is its
  current value. The source may be created by this read. -/
theorem property_depends (hE : EnvSrc E) (hO : EnvOwn E) (g : Graph (SV P)) (hv : g.variant = .spec) {c : Option Mode} {k : RK} {e n n' i : Nat}
    {t o : Tm P} {key : PKey} {ov : XJ P} {ρ ρ' : Rho P} (hge : g.eff e = reaction E J loaded c k n t ρ) {st : St (SV P)} {h h' h1 : H P}
    (hm : st.src.val cell = .mem h) (hver : Versions h) (hsrc : Sources h) {r0 : PR P} (hr0 : prxAt h i = some r0) {σ' σ1 : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals (n' + 1) (.get o key) ρ' h' σ' n t ρ
      (beginRun (kindIn (runesFlag loaded c) k) (startRun (kindIn (runesFlag loaded c) k) h)) st.src.val)
    (ho : Runs E J loaded g.srcEquals n' o ρ' h' σ' (.js ov) h1 σ1) (hp : proxyOf E ov = some i)
    {r : PR P} (hr1 : prxAt h1 i = some r) (hk : Sourced E h1 r key) :
    ∃ s r' h2, prxAt h2 i = some r' ∧ srcOf r'.sources key = some s ∧ Sig.src s ∈ sigs ((runEff g e st).effDeps e) ∧
      ((evalT E J loaded (n' + 1) (.get o key) ρ' h').exec g.srcEquals σ').1 = .ok (.js (val h2 σ1 s)) h2 := by
  have hv0 : Versions (startRun (kindIn (runesFlag loaded c) k) h) := hver
  obtain ⟨i1, _, hs⟩ := reaches_own hO hr (ownInv_begin (h := startRun (kindIn (runesFlag loaded c) k) h) hver _)
  obtain ⟨i2, _, hs1⟩ := runs_own hO i1 ho
  have j1 := reaches_src hE hr (srcInv_begin (h := startRun (kindIn (runesFlag loaded c) k) h) hsrc _)
  obtain ⟨A, ho⟩ := ho
  have j2 : SrcInv h1 := by
    have := Prg.All.exec g.srcEquals σ' _ (src_evalT (J := J) (loaded := loaded) hE n' o ρ' h' j1)
    rw [ho] at this; exact this.1
  have hs2 := hs.trans hs1
  obtain ⟨r2, h3, h4⟩ := old_proxy (h := startRun (kindIn (runesFlag loaded c) k) h) (ownInv_begin (h := startRun (kindIn (runesFlag loaded c) k) h) hver _) i2 hs2 hr0
  rw [hr1] at h3; cases h3
  have hu : h1.untrack = false := hs2.untrack
  have hrx : h1.rx.isSome = true := by rw [hs2.rx]; rfl
  obtain ⟨s, r', h2, a1, a2, a3, a4, a5⟩ := prop_read (eq := g.srcEquals) hE j2 hu hrx hr1 h4 hk σ1
  have hg : vGet E ov key = pget E i key := by unfold vGet; rw [hp]
  refine ⟨s, r', h2, a1, a2, reaction_depends g hv hge hm hr ?_, ?_⟩
  · refine (mono_gets (eq := g.srcEquals) s).bindAfter ho ?_
    simp only [getP, hg]
    exact (mono_gets s).bindFirst a5
  · refine (congrArg Prod.fst (bind_ok ho)).trans ?_
    simp only [getP, hg]
    exact congrArg Prod.fst (bind_ok (show (pget E i key h1).exec g.srcEquals σ1 = (.ok (val h2 σ1 s) h2, _, σ1) from
      Prod.ext a3 (Prod.ext rfl a4)))

/-! ### Changes re-run the readers -/

theorem conv_changes (E : Env P) {h : H P} {σ : Nat → SV P} (raw : Bool) (v : XJ P) {s : Nat} (hs : s < h.nsrc)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) {pv : XJ P} {h1 : H P} (hc : conv E raw v h = .ret (.ok pv h1))
    (hne : svEq E.O (.js pv) (cur h σ s) = false) {β : Type} (f : XJ P → M P β) :
    (M.bind (conv E raw v) (fun pv => M.bind (setSrc E.O s (.js pv)) (fun _ => f pv)) h).Changes eq s σ := by
  obtain ⟨pv', h1', h2, h3⟩ := conv_ret E raw v h
  rw [hc] at h2; cases h2
  have h4 : eq s (.js pv) (σ s) = false := by
    rw [hEq]
    cases hx : σ s with
    | unset => exact svEq_unset E.O _
    | _ => simpa [cur, M.resolve, hx] using hne
  have h5 : svEq E.O (.js pv) (M.resolve h1 s (σ s)) = false := by
    have := h3.cur σ hs
    unfold cur at this hne
    rw [this]; exact hne
  simp only [M.bind, hc, Prg.bind, setSrc, Prg.Changes, Nat.lt_of_lt_of_le hs h3.nsrc, h5, and_self, ite_true]
  exact .inl ⟨trivial, h4⟩

/-- The assignment of a state variable with a value that StrictEquals finds different from the current one changes its
  source. -/
theorem setVarX_changes {h : H P} {σ : Nat → SV P} {s : Nat} (raw : Bool) (v : XJ P) (hs : s < h.nsrc) (hw : MayWrite s h)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) {pv : XJ P} {h1 : H P} (hc : conv E raw v h = .ret (.ok pv h1))
    (hne : svEq E.O (.js pv) (cur h σ s) = false) : (setVarX E s raw v h).Changes eq s σ := by
  have hw : checkMutation s h = .ret (.ok () h) := hw
  have := conv_changes E raw v hs hEq hc hne M.pure
  unfold setVarX
  unfold M.bind at this ⊢
  rw [hw]
  exact this

/-- The assignment of a property that has a source, with a value that StrictEquals finds different from the current one,
  changes that source (steps 6.b and 7 of sec-stateproxyset). The `length` of an array is `length_changes`. -/
theorem setVal_changes {h : H P} {σ : Nat → SV P} {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) {r : PR P} (hr : prxAt h i = some r)
    {k : PKey} {s : Nat} (hk : srcOf r.sources k = some s) (hl : ¬ (r.isArray = true ∧ k = PKey.length)) (v : XJ P) (hs : s < h.nsrc)
    (hw : MayWrite r.version h) (hEq : ∀ v w, eq s v w = svEq E.O v w) {pv : XJ P} {h1 : H P}
    (hc : proxify E v h = .ret (.ok pv h1)) (hne : svEq E.O (.js pv) (cur h σ s) = false) : (setVal E ov k v h).Changes eq s σ := by
  have hw : checkMutation r.version h = .ret (.ok () h) := hw
  have h2 : (psetHit E i r k s v h).Changes eq s σ := by
    unfold psetHit
    show Prg.Changes eq s σ (.peek s (fun old => M.bind (proxify E v) _ h))
    exact conv_changes E false v hs hEq hc hne _
  have h3 : (psetX E i k v h).Changes eq s σ := by
    simp only [psetX, hr, hk, hl, ite_false, M.bind, hw, Prg.bind]
    exact h2
  simp only [setVal, hp, proxySetX]
  exact (mono_changes (eq := eq) s).bindFirst h3

/-- An event handler that arrives at an operation that changes a source schedules the live effects that depend on it
  (Theorem W), at any depth of calls. -/
theorem handler_reruns {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hx : SReach g st) {h : H P}
    (hm : st.src.val cell = .mem h) {n n' s e : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h' : H P} {σ' : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals n' w ρ' h' σ' n t ρ (endRun h) st.src.val)
    (hw : (evalT E J loaded n' w ρ' h').Changes g.srcEquals s σ') (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) : e ∈ (topRun g (top (handler E J loaded n t ρ)) st).sched :=
  top_write_schedules hgr hrm hx hm _ s e he hl hh hd ((mono_changes (eq := g.srcEquals) s).bindFirst ((mono_changes s).reaches hr hw))

/-- In code outside every reaction CheckMutation passes. -/
theorem handler_may {h h' : H P} (hs : SameRun (endRun h) h') (s : Nat) : MayWrite s h' :=
  mayWrite_of h' s (.inl hs.rx)

/-- **Assigning the state variable re-runs the reactions that read it through an accessor** (req state.passing.accessor): an
  event handler that arrives at `x = v`, in any function, schedules every live effect that depends on `x`, when the
  value stored differs from the current one. -/
theorem accessor_reruns (hO : EnvOwn E) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hx : SReach g st) {h : H P}
    (hm : st.src.val cell = .mem h) (hver : Versions h) {n n' s x e : Nat} {raw : Bool} {t a : Tm P} {ρ ρ' : Rho P} {h' h1 h2 : H P} {σ' σ1 : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals (n' + 1) (.asg x a) ρ' h' σ' n t ρ (endRun h) st.src.val) (hb : find ρ' x = some (.ref s raw))
    {v pv : XJ P} (ha : Runs E J loaded g.srcEquals n' a ρ' h' σ' (.js v) h1 σ1) (hlt : s < h.nsrc)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hc : conv E raw v h1 = .ret (.ok pv h2))
    (hne : svEq E.O (.js pv) (cur h1 σ1 s) = false) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) : e ∈ (topRun g (top (handler E J loaded n t ρ)) st).sched := by
  have hi : OwnInv (endRun h) := ⟨fun _ hs => absurd hs List.not_mem_nil, hver, fun hrx => by cases hrx⟩
  obtain ⟨i1, _, s1⟩ := reaches_own hO hr hi
  obtain ⟨_, _, s2⟩ := runs_own hO i1 ha
  have s3 := s1.trans s2
  obtain ⟨A, ha⟩ := ha
  refine handler_reruns hgr hrm hx hm hr ?_ he hl hh hd
  refine (mono_changes (eq := g.srcEquals) s).bindAfter ha ((mono_changes (eq := g.srcEquals) s).bindAfter (A := []) (h1 := h1) (σ1 := σ1) (a := v) rfl ?_)
  rw [hb]
  exact (mono_changes (eq := g.srcEquals) s).bindFirst
    (setVarX_changes raw v (Nat.lt_of_lt_of_le hlt s3.nsrc) (handler_may s3 s) hEq hc hne)

/-- **Changing a property re-runs the reactions that depend on it, from whichever module the change is made** (req
  state.module.import-reactive, req state.passing.proxy): an event handler that arrives at `o.key = v`, in the component, in a
  function of the module that declares the proxy or in a callee that received the proxy, schedules every live effect
  that depends on the source of the property, when the value stored differs from the current one. The `length` of an
  array, `delete` and `push` are `length_reruns`, `delete_reruns` and `push_reruns` (`Pkg04State06Changes`). -/
theorem property_reruns (hO : EnvOwn E) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hx : SReach g st) {h : H P}
    (hm : st.src.val cell = .mem h) (hver : Versions h) {n n' s i e : Nat} {t o a : Tm P} {key : PKey} {ρ ρ' : Rho P}
    {h' h1 h2 h3 : H P} {σ' σ1 σ2 : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals (n' + 1) (.set o key a) ρ' h' σ' n t ρ (endRun h) st.src.val) {ov v pv : XJ P}
    (ho : Runs E J loaded g.srcEquals n' o ρ' h' σ' (.js ov) h1 σ1) (hp : proxyOf E ov = some i)
    (ha : Runs E J loaded g.srcEquals n' a ρ' h1 σ1 (.js v) h2 σ2) {r : PR P} (hpr : prxAt h2 i = some r)
    (hk : srcOf r.sources key = some s) (hal : ¬ (r.isArray = true ∧ key = PKey.length)) (hlt : s < h2.nsrc)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hc : proxify E v h2 = .ret (.ok pv h3))
    (hne : svEq E.O (.js pv) (cur h2 σ2 s) = false) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) : e ∈ (topRun g (top (handler E J loaded n t ρ)) st).sched := by
  have hi : OwnInv (endRun h) := ⟨fun _ hs => absurd hs List.not_mem_nil, hver, fun hrx => by cases hrx⟩
  obtain ⟨i1, _, s1⟩ := reaches_own hO hr hi
  obtain ⟨i2, _, s2⟩ := runs_own hO i1 ho
  obtain ⟨_, _, s3⟩ := runs_own hO i2 ha
  obtain ⟨A, ho⟩ := ho; obtain ⟨B, ha⟩ := ha
  refine handler_reruns hgr hrm hx hm hr ?_ he hl hh hd
  refine (mono_changes (eq := g.srcEquals) s).bindAfter ho ((mono_changes (eq := g.srcEquals) s).bindAfter ha
    ((mono_changes (eq := g.srcEquals) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl ?_))
  exact (mono_changes (eq := g.srcEquals) s).bindFirst
    (setVal_changes hp hpr hk hal v hlt (handler_may ((s1.trans s2).trans s3) _) hEq hc hne)

end SvelteReactivity.Pkg04State06
