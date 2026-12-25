/-
  Annex D.1, package 04-state-05: the bindings of the variables, destructuring patterns and the heads
  of `for` statements.

  * req state.decl.var-hoisting: `keeps_slot` (only a declaration of `x` gives `x` a source, in any
    program, through any calls), `read_before`, `read_through_call`, `read_after`, `call_read_before`;
  * req state.decl.destructuring and req state.decl.destructuring-assignment: `Leaves` gives the value
    that ECMAScript assigns to each name of a pattern; `destr_eq` says that the destructuring is the
    sequence of what each name does with that value; `destructuring_assignment` and
    `destructuring_declaration` give the variables afterwards;
  * req state.decl.for-head: `for_head_loop`, `for_head_step`, `for_head_step_name`, `for_head_values`.

  Clause references: sec-initializestatedeclarator, sec-initializestatevariable, state.decl.write.
-/
import SvelteReactivity.Pkg04State05Vars

namespace SvelteReactivity.Pkg04State05

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {E : Env P} {C : Prog P} {n : Nat} {eq : Nat → SV P → SV P → Bool}

/-! ### Which operations bind a variable -/

/-- The expression contains a declaration of `x` (in its own text, not in the functions it calls). -/
def Ex.Declares (x : Nm) : Ex P → Prop
  | .decl y r => y = x ∨ r.Declares x
  | .decl0 y => y = x
  | .delProp e _ => e.Declares x
  | .declPat p r => x ∈ p.names ∨ r.Declares x
  | .prop e _ | .asg _ e | .comp _ _ e | .logic _ _ e | .asgPat _ e | .print e | .derived e | .untrack e | .attempt e =>
    e.Declares x
  | .setProp a _ b | .push a b | .forHead _ _ a b | .seq a b | .bin _ a b => a.Declares x ∨ b.Declares x
  | .ite c a b => c.Declares x ∨ a.Declares x ∨ b.Declares x
  | .host _ | .read _ | .upd .. | .call _ => False

/-- The operation leaves the binding of `x`, on every path, whether it completes or throws. -/
def SlotKept {α : Type} (x : Nm) (m : X P α) : Prop := ∀ e h, (m e h).All (fun r => r.2.at x = e.at x)

theorem all_trivial {S α : Type} {Q : α → Prop} (hQ : ∀ a, Q a) : ∀ p : Prg S α, p.All Q
  | .ret a => hQ a
  | .get _ k => fun v => all_trivial hQ (k v)
  | .peek _ k => fun v => all_trivial hQ (k v)
  | .set _ _ k => all_trivial hQ k

namespace SlotKept
variable {x : Nm} {α β : Type}

theorem pure (a : α) : SlotKept x (X.pure a : X P α) := fun _ _ => rfl
theorem throw (y : Err) : SlotKept x (X.throw y : X P α) := fun _ _ => rfl

theorem lift (m : M P α) : SlotKept x (X.lift m) := fun e h =>
  Prg.All.bind (Q := fun _ => True) (fun _ _ => by rfl) _ (all_trivial (fun _ => trivial) (m h))

theorem bind {m : X P α} {f : α → X P β} (hm : SlotKept x m) (hf : ∀ a, SlotKept x (f a)) :
    SlotKept x (X.bind m f) := fun e h =>
  Prg.All.bind (Q := fun r => r.2.at x = e.at x) (fun r hr => by
    obtain ⟨r, e'⟩ := r
    cases r with
    | ok a h' => exact Prg.All.imp (fun _ hq => hq.trans hr) _ (hf a e' h')
    | err y h' => exact hr) _ (hm e h)

theorem readVar (y : Nm) : SlotKept x (readVar y : X P (XJ P)) := fun e h => by
  unfold Pkg04State05.readVar
  generalize e.at y = o
  cases o with
  | some s => exact lift _ e h
  | none => exact pure _ e h

theorem putVar (raw : Nm → Bool) (y : Nm) (v : XJ P) : SlotKept x (putVar E raw y v) := fun e h => by
  unfold Pkg04State05.putVar
  generalize e.at y = o
  cases o with
  | some s => exact lift _ e h
  | none => exact throw _ e h

theorem at_put {e : Slots} {y : Nm} {s : Nat} (h : y ≠ x) : (e.put y s).at x = e.at x := by
  cases y <;> cases x <;> simp only [Slots.put, Slots.at] <;>
    exact fset_ne _ _ (fun hh => h (by rw [hh]))

theorem initVar (raw : Nm → Bool) {y : Nm} (v : XJ P) (hy : y ≠ x) : SlotKept x (initVar E raw y v) := fun e h =>
  Prg.All.bind (Q := fun _ => True) (fun r _ => by
    cases r with
    | ok s h' => exact at_put hy
    | err z h' => rfl) _ (all_trivial (fun _ => trivial) _)

theorem destr {put : Nm → XJ P → X P Unit} : ∀ (p : Pat P) (v : XJ P), (∀ y ∈ p.names, ∀ w, SlotKept x (put y w)) →
    SlotKept x (destr put p v)
  | .var y, v, hp => hp y (by simp [Pat.names]) v
  | .take f p q, v, hp => bind (lift _) (fun w => bind (destr p w (fun y hy => hp y (by simp [Pat.names, hy])))
      (fun _ => destr q v (fun y hy => hp y (by simp [Pat.names, hy]))))
  | .done, _, _ => pure _

theorem loop {step : XJ P → X P Unit} (hs : ∀ w, SlotKept x (step w)) (nx : Nat → M P (Option (XJ P))) :
    ∀ n i, SlotKept x (loop step nx n i)
  | 0, _ => throw _
  | n + 1, i => bind (lift _) (fun o => by
      cases o with
      | none => exact pure _
      | some w => exact bind (hs w) (fun _ => loop hs nx n (i + 1)))

end SlotKept

/-- An expression that does not declare `x`, and whose calls keep its binding, keeps the binding of
  `x`. -/
theorem evalF_keeps {x : Nm} {callF : Nat → X P (XJ P)} (hc : ∀ f, SlotKept x (callF f)) :
    ∀ e : Ex P, ¬ e.Declares x → SlotKept x (evalF E C callF e)
  | .host m, _ => .lift m
  | .read y, _ => .readVar y
  | .prop e k, h => .bind (evalF_keeps hc e h) (fun _ => .lift _)
  | .setProp e k r, h => .bind (evalF_keeps hc e (fun hh => h (.inl hh))) (fun _ =>
      .bind (evalF_keeps hc r (fun hh => h (.inr hh))) (fun _ => .bind (.lift _) (fun _ => .pure _)))
  | .delProp e k, h => .bind (evalF_keeps hc e h) (fun _ => .bind (.lift _) (fun _ => .pure _))
  | .push e r, h => .bind (evalF_keeps hc e (fun hh => h (.inl hh))) (fun _ =>
      .bind (evalF_keeps hc r (fun hh => h (.inr hh))) (fun _ => .lift _))
  | .asg y r, h => .bind (evalF_keeps hc r h) (fun _ => .putVar _ _ _)
  | .comp y op r, h => .bind (.readVar y) (fun _ => .bind (evalF_keeps hc r h) (fun _ =>
      .bind (.lift _) (fun _ => .putVar _ _ _)))
  | .logic y op r, h => .bind (.readVar y) (fun a => by
      split
      · exact .bind (evalF_keeps hc r h) (fun _ => .putVar _ _ _)
      · exact .putVar _ _ _)
  | .upd y inc pre, _ => .bind (.readVar y) (fun _ => .bind (.lift _) (fun _ => .bind (.putVar _ _ _) (fun _ => .pure _)))
  | .asgPat p r, h => .bind (evalF_keeps hc r h) (fun v =>
      .bind (.destr p v (fun _ _ _ => .bind (.putVar _ _ _) (fun _ => .pure _))) (fun _ => .pure _))
  | .decl y r, h => .bind (evalF_keeps hc r (fun hh => h (.inr hh))) (fun v =>
      .bind (.initVar _ v (fun hh => h (.inl hh))) (fun _ => .pure _))
  | .decl0 y, h => .bind (.initVar _ _ h) (fun _ => .pure _)
  | .declPat p r, h => .bind (evalF_keeps hc r (fun hh => h (.inr hh))) (fun v =>
      .bind (.destr p v (fun y hy w => .initVar _ w (fun hh => h (.inl (hh ▸ hy))))) (fun _ => .pure _))
  | .forHead p it r b, h => .bind (evalF_keeps hc r (fun hh => h (.inl hh))) (fun _ => .bind (.lift _) (fun nx =>
      .bind (.loop (fun w => .bind (.destr p w (fun _ _ _ => .bind (.putVar _ _ _) (fun _ => .pure _))) (fun _ =>
        .bind (evalF_keeps hc b (fun hh => h (.inr hh))) (fun _ => .pure _))) nx _ _) (fun _ => .pure _)))
  | .seq a b, h => .bind (evalF_keeps hc a (fun hh => h (.inl hh))) (fun _ => evalF_keeps hc b (fun hh => h (.inr hh)))
  | .ite c a b, h => .bind (evalF_keeps hc c (fun hh => h (.inl hh))) (fun v => by
      split
      · exact evalF_keeps hc a (fun hh => h (.inr (.inl hh)))
      · exact evalF_keeps hc b (fun hh => h (.inr (.inr hh))))
  | .bin op a b, h => .bind (evalF_keeps hc a (fun hh => h (.inl hh))) (fun _ =>
      .bind (evalF_keeps hc b (fun hh => h (.inr hh))) (fun _ => .lift _))
  | .call f, _ => hc f
  | .print e, h => .bind (evalF_keeps hc e h) (fun _ => .bind (.lift _) (fun _ => .pure _))
  | .derived e, h => fun sl h' => Prg.All.bind (Q := fun r => r.2.at x = sl.at x) (fun _ hr => by exact hr) _
      (evalF_keeps hc e h sl _)
  | .untrack e, h => fun sl h' => Prg.All.bind (Q := fun r => r.2.at x = sl.at x) (fun _ hr => by exact hr) _
      (evalF_keeps hc e h sl _)
  | .attempt e, h => fun sl h' => Prg.All.bind (Q := fun r => r.2.at x = sl.at x) (fun r hr => by
      obtain ⟨r, e'⟩ := r
      cases r <;> exact hr) _ (evalF_keeps hc e h sl _)

/-- No function declares `x`, among those that can: every function for a variable of the script, and
  the functions that are declared in the running function for a variable of the running function. (Two
  variables with one name are two `Nm`.) -/
def Prog.Undeclared (C : Prog P) (x : Nm) : Prop :=
  ∀ f, (C.inner f = true ∨ ∃ m, x = .g m) → ¬ (C.fns f).Declares x

/-- A variable of the running function is not declared by any other function. -/
theorem undeclared_local {C : Prog P} (h : ∀ f, C.inner f = false) (m : Nat) : C.Undeclared (.l m) := fun f hf => by
  rcases hf with hf | ⟨_, hf⟩
  · rw [h f] at hf; cases hf
  · cases hf

/-- A call keeps the variables of its caller, and the variables of the script, that no function
  declares. -/
theorem callN_keeps {x : Nm} (hf : C.Undeclared x) :
    ∀ (n f : Nat), SlotKept x (callN E C n f)
  | 0, _ => .throw _
  | n + 1, f => fun e h => by
    have ih : ∀ k, SlotKept x (callN E C n k) := callN_keeps hf n
    cases hi : C.inner f with
    | true =>
      refine Prg.All.bind (Q := fun r => r.2.at x = e.at x) (fun r hr => ?_) _ ?_
      · show (C.leave f e r.2).at x = _
        simpa [Prog.leave, hi] using hr
      · have := evalF_keeps (E := E) (C := C) ih (C.fns f) (hf f (.inl hi)) (C.enter f e) h
        simpa [Prog.enter, hi] using this
    | false =>
      cases x with
      | l m =>
        exact Prg.All.bind (Q := fun _ => True) (fun r _ => by
          show (C.leave f e r.2).at (.l m) = _
          simp [Prog.leave, hi, Slots.at]) _ (all_trivial (fun _ => trivial) _)
      | g m =>
        refine Prg.All.bind (Q := fun r => r.2.at (.g m) = e.at (.g m)) (fun r hr => ?_) _ ?_
        · show (C.leave f e r.2).at (.g m) = _
          simpa [Prog.leave, hi, Slots.at] using hr
        · have := evalF_keeps (E := E) (C := C) ih (C.fns f) (hf f (.inr ⟨m, rfl⟩)) (C.enter f e) h
          simpa [Prog.enter, hi, Slots.at] using this

/-- **Only its declarator gives a variable a source** (req state.decl.var-hoisting). An expression without
  a declaration of `x`, whatever it does and however it ends, leaves `x` as it was: without a source
  before the declaration, with the same source after it. `hf`: the functions that it calls do not declare
  `x` either (they cannot: a declaration in a function is of a variable of that function). -/
theorem keeps_slot {x : Nm} (hf : C.Undeclared x) (e : Ex P) (h : ¬ e.Declares x) :
    SlotKept x (eval E C n e) := evalF_keeps (callN_keeps hf n) e h

/-- What holds on every path holds of the run. -/
theorem SlotKept.exec {α : Type} {x : Nm} {m : X P α} (hm : SlotKept x m) (e : Slots) (h : H P)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) : ((m e h).exec eq σ).1.2.at x = e.at x :=
  Prg.All.exec eq σ _ (hm e h)

/-- A read of a variable without a source gives `undefined`: it does not throw, and reads no source. -/
theorem read_none {x : Nm} {sl : Slots} (hx : sl.at x = none) (h : H P) (σ : Nat → SV P) :
    Evals E C n eq (.read x) sl h σ .undef sl h [] σ := by
  show (readVar x sl h).exec eq σ = _
  unfold readVar; rw [hx]; rfl

/-- **A read before the declaration** (req state.decl.var-hoisting, second sentence). After any expression
  that does not declare `x` and completes, from bindings in which `x` has no source, a read of `x`
  completes with `undefined` and reads no source. -/
theorem read_before {x : Nm} (hf : C.Undeclared x) {pre : Ex P}
    (hp : ¬ pre.Declares x) {sl sl1 : Slots} (hx : sl.at x = none) {h h1 : H P} {σ σ1 : Nat → SV P} {v : XJ P}
    {A : List (Prg.Act (SV P))} (hr : Evals E C n eq pre sl h σ v sl1 h1 A σ1) :
    Evals E C n eq (.seq pre (.read x)) sl h σ .undef sl1 h1 A σ1 := by
  have hx1 : sl1.at x = none := by
    have := (keeps_slot (E := E) (n := n) hf pre hp).exec sl h eq σ
    rw [hr] at this
    exact this.trans hx
  have hrd := read_none (E := E) (C := C) (n := n) (eq := eq) hx1 h1 σ1
  show (X.bind (evalF E C (callN E C n) pre) (fun _ => evalF E C (callN E C n) (.read x)) sl h).exec eq σ = _
  have hrd' : (evalF E C (callN E C n) (.read x) sl1 h1).exec eq σ1 = _ := hrd
  rw [hr.then, hrd']; simp

/-- **A function that reads a variable that it does not declare** (req state.decl.var-hoisting): a call of
  `() => x`, where `x` is a variable of the script, or of the function in which `() => x` is declared
  (`hv`), gives what `x` has at the time of the call, whenever the function was created: `undefined`
  before the declaration, and Get of its source afterwards. -/
theorem read_through_call {x : Nm} {f : Nat} (hb : C.fns f = .read x) (hv : C.inner f = true ∨ ∃ m, x = .g m)
    (sl : Slots) (h : H P) (σ : Nat → SV P) :
    (sl.at x = none → Evals E C (n + 1) eq (.call f) sl h σ .undef sl h [] σ) ∧
    (∀ s, sl.at x = some s → ∃ A, Evals E C (n + 1) eq (.call f) sl h σ (val h σ s) sl h A σ ∧
      (h.untrack = false → s ∉ h.owned → A = [.get s])) := by
  have hat : (C.enter f sl).at x = sl.at x := by
    rcases hv with hv | ⟨m, rfl⟩
    · simp [Prog.enter, hv]
    · unfold Prog.enter; split <;> rfl
  have hlv : C.leave f sl (C.enter f sl) = sl := by
    unfold Prog.leave Prog.enter; cases C.inner f <;> rfl
  have key : ∀ {v A}, Evals E C n eq (.read x) (C.enter f sl) h σ v (C.enter f sl) h A σ →
      Evals E C (n + 1) eq (.call f) sl h σ v sl h A σ := by
    intro v A hr
    show ((evalF E C (callN E C n) (C.fns f) (C.enter f sl) h).bind _).exec eq σ = _
    rw [hb, Prg.exec_bind]
    have hr' : (evalF E C (callN E C n) (.read x) (C.enter f sl) h).exec eq σ = _ := hr
    rw [hr']
    simp [Prg.exec, hlv]
  constructor
  · intro hx
    exact key (read_none (hat.trans hx) h σ)
  · intro s hx
    obtain ⟨A, h1, h2⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) (hat.trans hx) h σ
    exact ⟨A, key h1, h2⟩

/-- **After the declaration** (req state.decl.var-hoisting, third sentence): any expression that does not
  declare `x` again leaves it with its source `s`, so that reads of `x` are Get(s) (`read_exec`,
  `read_through_call`) and assignments Set(s) (`assign_exec`). -/
theorem read_after {x : Nm} (hf : C.Undeclared x) {post : Ex P}
    (hp : ¬ post.Declares x) {sl sl1 : Slots} {s : Nat} (hx : sl.at x = some s) {h h1 : H P} {σ σ1 : Nat → SV P}
    {v : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq post sl h σ v sl1 h1 A σ1) :
    ∃ A', Evals E C n eq (.seq post (.read x)) sl h σ (val h1 σ1 s) sl1 h1 A' σ1 := by
  have hx1 : sl1.at x = some s := by
    have := (keeps_slot (E := E) (n := n) hf post hp).exec sl h eq σ
    rw [hr] at this
    exact this.trans hx
  obtain ⟨A', hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) hx1 h1 σ1
  have hrd' : (evalF E C (callN E C n) (.read x) sl1 h1).exec eq σ1 = _ := hrd
  refine ⟨A ++ A', ?_⟩
  show (X.bind (evalF E C (callN E C n) post) (fun _ => evalF E C (callN E C n) (.read x)) sl h).exec eq σ = _
  rw [hr.then, hrd']

/-- **For each call of a function** (req state.decl.var-hoisting, last sentence). In a function whose body
  reads its own variable `m` after `pre`, which does not declare it, every call gives `undefined`,
  whatever variables the caller and earlier calls had, and the variables of the caller are kept. `pre` may
  call functions that are declared in the function (`hf`) and read `m` (`read_through_call`). -/
theorem call_read_before {f m : Nat} {pre : Ex P} (hi : C.inner f = false) (hf : C.Undeclared (.l m)) (hb : C.fns f = .seq pre (.read (.l m)))
    (hp : ¬ pre.Declares (.l m)) (sl : Slots) {h h1 : H P} {σ σ1 : Nat → SV P} {sl1 : Slots} {v : XJ P}
    {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq pre { sl with loc := fun _ => none } h σ v sl1 h1 A σ1) :
    Evals E C (n + 1) eq (.call f) sl h σ .undef { sl1 with loc := sl.loc } h1 A σ1 := by
  have h2 := read_before (E := E) (C := C) (n := n) (eq := eq) (x := .l m) hf hp
    (sl := { sl with loc := fun _ => none }) rfl hr
  have h2' : (evalF E C (callN E C n) (.seq pre (.read (.l m))) { sl with loc := fun _ => none } h).exec eq σ = _ := h2
  show ((evalF E C (callN E C n) (C.fns f) (C.enter f sl) h).bind _).exec eq σ = _
  have he : C.enter f sl = { sl with loc := fun _ => none } := by simp [Prog.enter, hi]
  rw [hb, Prg.exec_bind, he, h2']
  simp [Prg.exec, Prog.leave, hi]

/-! ### Destructuring -/

/-- **The values that ECMAScript assigns to the names of a pattern** (BindingInitialization and
  DestructuringAssignmentEvaluation), from left to right, when the reads of the pattern have no
  effect: each `f v` returns at once, for every memory with the objects `os` (a property of an ordinary
  object, an element, a default). -/
inductive Leaves (os : List (HObj P)) : Pat P → XJ P → List (Nm × XJ P) → Prop
  | var (x : Nm) (v : XJ P) : Leaves os (.var x) v [(x, v)]
  | done (v : XJ P) : Leaves os .done v []
  | take {f : XJ P → M P (XJ P)} {p q : Pat P} {v w : XJ P} {l l' : List (Nm × XJ P)} :
    (∀ h : H P, h.objs = os → f v h = .ret (.ok w h)) → Leaves os p w l → Leaves os q v l' →
    Leaves os (.take f p q) v (l ++ l')

theorem Leaves.names {os : List (HObj P)} {p : Pat P} {v : XJ P} {l : List (Nm × XJ P)} (h : Leaves os p v l) :
    l.map (·.1) = p.names := by
  induction h with
  | var => rfl
  | done => rfl
  | take _ _ _ ih1 ih2 => simp [Pat.names, ih1, ih2]

/-- What each name does with its value, in order. -/
def putAll (put : Nm → XJ P → X P Unit) : List (Nm × XJ P) → X P Unit
  | [] => X.pure ()
  | (x, w) :: l => X.bind (put x w) (fun _ => putAll put l)

/-- The operation does not change the objects of the program, on any path. -/
def ObjsKept {α : Type} (m : X P α) : Prop := ∀ e h, (m e h).All (fun r => r.1.mem.objs = h.objs)

theorem bind_congr {S α β : Type} {Q : α → Prop} {f g : α → Prg S β} (hfg : ∀ a, Q a → f a = g a) :
    ∀ p : Prg S α, p.All Q → p.bind f = p.bind g
  | .ret a, h => hfg a h
  | .get s k, h => congrArg (Prg.get s) (funext fun v => bind_congr hfg (k v) (h v))
  | .peek s k, h => congrArg (Prg.peek s) (funext fun v => bind_congr hfg (k v) (h v))
  | .set s w k, h => congrArg (Prg.set s w) (bind_congr hfg k h)

theorem prg_bind_assoc {S α β γ : Type} (f : α → Prg S β) (g : β → Prg S γ) :
    ∀ p : Prg S α, (p.bind f).bind g = p.bind (fun a => (f a).bind g)
  | .ret _ => rfl
  | .get s k => congrArg (Prg.get s) (funext fun v => prg_bind_assoc f g (k v))
  | .peek s k => congrArg (Prg.peek s) (funext fun v => prg_bind_assoc f g (k v))
  | .set s w k => congrArg (Prg.set s w) (prg_bind_assoc f g k)

theorem prg_bind_ret {S α : Type} : ∀ p : Prg S α, p.bind Prg.ret = p
  | .ret _ => rfl
  | .get s k => congrArg (Prg.get s) (funext fun v => prg_bind_ret (k v))
  | .peek s k => congrArg (Prg.peek s) (funext fun v => prg_bind_ret (k v))
  | .set s w k => congrArg (Prg.set s w) (prg_bind_ret k)

theorem x_bind_assoc {α β γ : Type} (m : X P α) (f : α → X P β) (g : β → X P γ) :
    X.bind (X.bind m f) g = X.bind m (fun a => X.bind (f a) g) := by
  funext e h
  unfold X.bind
  rw [prg_bind_assoc]
  congr 1; funext r
  obtain ⟨r, e'⟩ := r
  cases r <;> rfl

theorem x_bind_pure (m : X P Unit) : X.bind m (fun _ => X.pure ()) = m := by
  funext e h
  unfold X.bind
  refine Eq.trans (congrArg (Prg.bind (m e h)) ?_) (prg_bind_ret _)
  funext r; obtain ⟨r, e'⟩ := r; cases r <;> rfl

theorem putAll_append (put : Nm → XJ P → X P Unit) : ∀ l l' : List (Nm × XJ P),
    putAll put (l ++ l') = X.bind (putAll put l) (fun _ => putAll put l')
  | [], l' => rfl
  | (x, w) :: l, l' => by
    simp only [List.cons_append, putAll]
    rw [x_bind_assoc]
    congr 1; funext _
    exact putAll_append put l l'

theorem putAll_kept {put : Nm → XJ P → X P Unit} (hp : ∀ x w, ObjsKept (put x w)) : ∀ l, ObjsKept (putAll put l)
  | [] => fun _ _ => rfl
  | (x, w) :: l => fun e h => by
    refine Prg.All.bind (Q := fun r => r.1.mem.objs = h.objs) (fun r hr => ?_) _ (hp x w e h)
    obtain ⟨r, e'⟩ := r
    cases r with
    | ok a h' => exact Prg.All.imp (fun _ hq => hq.trans hr) _ (putAll_kept hp l e' h')
    | err y h' => exact hr

/-- **Destructuring is the sequence of the stores of its names** (sec-initializestatedeclarator step 4,
  state.decl.destructuring-assignment). For any operation `put` of the names that does not change the
  objects of the program, destructuring `v` by a pattern whose names get the values `l` in
  ECMAScript is, as a program, performing `put` for each name with its value, in order. -/
theorem destr_eq {put : Nm → XJ P → X P Unit} (hp : ∀ x w, ObjsKept (put x w)) {os : List (HObj P)} {p : Pat P}
    {v : XJ P} {l : List (Nm × XJ P)} (hl : Leaves os p v l) :
    ∀ e h, h.objs = os → destr put p v e h = putAll put l e h := by
  induction hl with
  | var x v => intro e h _; simp only [destr, putAll]; rw [x_bind_pure]
  | done v => intro e h _; rfl
  | take hf hl1 hl2 ih1 ih2 =>
    rename_i f p q v w l l'
    intro e h ho
    rw [putAll_append]
    simp only [destr]
    unfold X.bind X.lift
    rw [hf h ho]
    simp only [Prg.bind]
    rw [ih1 e h ho]
    refine bind_congr (Q := fun r => r.1.mem.objs = h.objs) (fun r hr => ?_) _ (putAll_kept hp l e h)
    obtain ⟨r, e'⟩ := r
    cases r with
    | ok a h' => exact ih2 e' h' (Eq.trans hr ho)
    | err y h' => rfl

theorem conv_objs (raw : Bool) (v : XJ P) (h : H P) : (conv E raw v h).All (fun r => r.mem.objs = h.objs) := by
  obtain ⟨pv, h', h1, h2⟩ := conv_ret E raw v h
  rw [h1]; exact h2.objs

theorem putVar_objs (raw : Nm → Bool) (x : Nm) (v : XJ P) : ObjsKept (putVar E raw x v) := fun e h => by
  unfold putVar
  generalize e.at x = o
  cases o with
  | none => rfl
  | some s =>
    refine Prg.All.bind (Q := fun r => r.mem.objs = h.objs) (fun _ hr => by exact hr) _ ?_
    unfold setVarX
    rcases checkMutation_cases s h with hc | hc
    · unfold M.bind; rw [hc]
      show Prg.All _ ((conv E (raw x) v h).bind _)
      refine Prg.All.bind (Q := fun r => r.mem.objs = h.objs) (fun r hr => ?_) _ (conv_objs (raw x) v h)
      cases r with
      | ok pv h1 =>
        simp only [setSrc, Prg.bind]
        intro cur
        dsimp only
        split <;> exact hr
      | err y h1 => exact hr
    · unfold M.bind; rw [hc]; rfl

theorem put_objs (raw : Nm → Bool) (x : Nm) (v : XJ P) :
    ObjsKept (X.bind (putVar E raw x v) (fun _ => X.pure ())) := fun e h =>
  Prg.All.bind (Q := fun r => r.1.mem.objs = h.objs) (fun r hr => by
    obtain ⟨r, e'⟩ := r
    cases r <;> exact hr) _ (putVar_objs raw x v e h)

theorem initVar_objs (raw : Nm → Bool) (x : Nm) (v : XJ P) : ObjsKept (initVar E raw x v) := fun e h => by
  refine Prg.All.bind (Q := fun r => r.mem.objs = h.objs) (fun r hr => by cases r <;> exact hr) _ ?_
  obtain ⟨pv, h', h1, h2⟩ := conv_ret E (raw x) v h
  unfold stateVar
  cases hr : raw x
  · simp only [conv, hr, Bool.false_eq_true, ite_false] at h1
    simp only [Bool.false_eq_true, ite_false, M.bind_eq, M.bind]
    rw [h1]; exact h2.objs
  · exact rfl

/-- A value `pv` that a variable may store for `w` (state.decl.write): `w` itself, or, for a variable
  declared with `$state` and a plain object or array `w`, a state proxy whose target is `w`. -/
def StoredAs (E : Env P) (raw : Bool) (w pv : XJ P) (h : H P) : Prop :=
  if raw = true ∨ isStateProxy E w = true ∨
    (kindOf E h.objs w ≠ some .plain ∧ kindOf E h.objs w ≠ some .array) then pv = w
  else ∃ i r, pv = .prx i ∧ prxAt h i = some r ∧ r.target = w

theorem convertible {raw : Bool} {w : XJ P} {h : H P} (h1 : ¬ (raw = true ∨ isStateProxy E w = true ∨
    (kindOf E h.objs w ≠ some .plain ∧ kindOf E h.objs w ≠ some .array))) :
    raw = false ∧ isStateProxy E w = false ∧ (kindOf E h.objs w = some .plain ∨ kindOf E h.objs w = some .array) := by
  refine ⟨by cases raw <;> simp_all, by cases hh : isStateProxy E w <;> simp_all, ?_⟩
  by_cases hk : kindOf E h.objs w = some .plain
  · exact .inl hk
  · by_cases hk' : kindOf E h.objs w = some .array
    · exact .inr hk'
    · exact absurd (.inr (.inr ⟨hk, hk'⟩)) h1

theorem Conv.stored {raw : Bool} {w pv : XJ P} {h h' : H P} (hc : Conv E raw w h pv h') : StoredAs E raw w pv h' := by
  unfold StoredAs
  rw [hc.objs]
  split
  · rename_i h1; exact (hc.same h1).1
  · rename_i h1
    have h1 := convertible h1
    obtain ⟨h3, r, h4, h5⟩ := hc.proxied h1.1 h1.2.1 h1.2.2
    exact ⟨_, r, h3, by simp [prxAt, h4], h5⟩

/-- The proxies of the memory are kept, and new ones have a target of the list `T`. -/
structure Grown (h h' : H P) (T : List (XJ P)) : Prop where
  objs : h'.objs = h.objs
  prx : ∃ l, h'.prx = h.prx ++ l ∧ ∀ r ∈ l, r.target ∈ T
  rx : h'.rx = h.rx
  nsrc : h.nsrc ≤ h'.nsrc

theorem Grown.refl (h : H P) (T : List (XJ P)) : Grown h h T := ⟨rfl, ⟨[], by simp, by simp⟩, rfl, Nat.le_refl _⟩

theorem Grown.trans {h1 h2 h3 : H P} {T T' : List (XJ P)} (a : Grown h1 h2 T) (b : Grown h2 h3 T') :
    Grown h1 h3 (T ++ T') := by
  obtain ⟨l, h4, h5⟩ := a.prx
  obtain ⟨l', h6, h7⟩ := b.prx
  refine ⟨b.objs.trans a.objs, ⟨l ++ l', by rw [h6, h4]; simp, fun r hr => ?_⟩, b.rx.trans a.rx, Nat.le_trans a.nsrc b.nsrc⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (h5 r hr)
  · exact List.mem_append_right _ (h7 r hr)

theorem Conv.grown {raw : Bool} {w pv : XJ P} {h h' : H P} (hc : Conv E raw w h pv h') : Grown h h' [w] := by
  refine ⟨hc.objs, ?_, hc.rx, hc.nsrc⟩
  by_cases h1 : raw = true ∨ isStateProxy E w = true ∨
      (kindOf E h.objs w ≠ some .plain ∧ kindOf E h.objs w ≠ some .array)
  · rw [(hc.same h1).2]; exact ⟨[], by simp, by simp⟩
  · have h1 := convertible h1
    obtain ⟨_, r, h4, h5⟩ := hc.proxied h1.1 h1.2.1 h1.2.2
    exact ⟨[r], h4, by simp [h5]⟩

theorem StoredAs.grown {raw : Bool} {w pv : XJ P} {h h' : H P} {T : List (XJ P)} (hs : StoredAs E raw w pv h)
    (hg : Grown h h' T) : StoredAs E raw w pv h' := by
  unfold StoredAs at hs ⊢
  rw [hg.objs]
  split at hs
  · rename_i h1; rw [ite_eq_left h1]; exact hs
  · rename_i h1; rw [ite_eq_right h1]
    obtain ⟨i, r, h2, h3, h4⟩ := hs
    obtain ⟨l, h5, _⟩ := hg.prx
    refine ⟨i, r, h2, ?_, h4⟩
    unfold prxAt at h3 ⊢
    rw [h5, List.getElem?_append_left (by
      have := (List.getElem?_eq_some_iff.mp h3).1; exact this)]
    exact h3

/-- What the variable of a source holds after `pv` was stored for `w` (state.equality.strict): `pv`, or
  a value that StrictEquals finds equal to it. -/
def HoldsFor (E : Env P) (raw : Bool) (w : XJ P) (h : H P) (σ : Nat → SV P) (s : Nat) : Prop :=
  ∃ pv, StoredAs E raw w pv h ∧ (cur h σ s = .js pv ∨ svEq E.O (.js pv) (cur h σ s) = true)

/-- The stores of a list of names with different sources. -/
theorem putAll_values (hEq : Strict E eq) {sl : Slots} : ∀ (l : List (Nm × XJ P)) (h : H P) (σ : Nat → SV P),
    (h.rx = none ∨ h.rx = some .effect) → (∀ q ∈ l, ∃ s, sl.at q.1 = some s ∧ s < h.nsrc) →
    (l.map (fun q => sl.at q.1)).Nodup →
    ∃ h' A σ', (putAll (fun x w => X.bind (putVar E C.raw x w) (fun _ => X.pure ())) l sl h).exec eq σ =
        ((.ok () h', sl), A, σ') ∧ Grown h h' (l.map (·.2)) ∧
      (∀ q ∈ l, ∀ s, sl.at q.1 = some s → HoldsFor E (C.raw q.1) q.2 h' σ' s) ∧
      (∀ t, t < h.nsrc → (∀ q ∈ l, sl.at q.1 ≠ some t) → cur h' σ' t = cur h σ t)
  | [], h, σ, _, _, _ => ⟨h, [], σ, rfl, .refl _ _, by simp, fun _ _ _ => rfl⟩
  | (x, w) :: l, h, σ, hrx, hsl, hnd => by
    obtain ⟨s, hx, hs⟩ := hsl (x, w) (.head _)
    obtain ⟨pv, h1, σ1, h2, h3⟩ := putVar_exec (C := C) hEq hx hs (mayWrite_of h s hrx) σ w
    have hg := h3.spec.grown
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h', A, σ', h4, h5, h6, h7⟩ := putAll_values hEq l h1 σ1 (by rw [hg.rx]; exact hrx)
      (fun q hq => by
        obtain ⟨t, ht, ht'⟩ := hsl q (.tail _ hq)
        exact ⟨t, ht, Nat.lt_of_lt_of_le ht' hg.nsrc⟩) hnd.2
    have hs1 : s < h1.nsrc := Nat.lt_of_lt_of_le hs hg.nsrc
    have hns : ∀ q ∈ l, sl.at q.1 ≠ some s := fun q hq hh =>
      hnd.1 (List.mem_map.mpr ⟨q, hq, by simp only [hh, hx]⟩)
    refine ⟨h', _, σ', by
      simp only [putAll]
      rw [x_bind_assoc, X.exec_ok h2]
      show _ = _
      have h4' : (X.bind (X.pure () : X P Unit) (fun _ => putAll (fun x w => X.bind (putVar E C.raw x w)
        (fun _ => X.pure ())) l) sl h1).exec eq σ1 = _ := h4
      rw [h4'], by simpa using hg.trans h5, ?_, fun t ht hnt => ?_⟩
    · intro q hq t ht
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hx] at ht; cases ht
        refine ⟨pv, h3.spec.stored.grown h5, ?_⟩
        rw [h7 s hs1 hns, h3.value hs]
        split
        · exact .inl rfl
        · rename_i hc; exact .inr (by simpa using hc)
      · exact h6 q hq t ht
    · rw [h7 t (Nat.lt_of_lt_of_le ht hg.nsrc) (fun q hq => hnt q (.tail _ hq))]
      exact h3.others (fun hh => hnt (x, w) (.head _) (by rw [hh]; exact hx)) ht

/-- **A destructuring assignment to state variables** (req state.decl.destructuring-assignment). Let the
  right operand evaluate to `w`, let `l` be the values that ECMAScript assigns to the names of the
  pattern (`Leaves`), and let the names have different sources. The assignment completes with the
  value `w`; every variable then holds what `=` stores for its value (state.decl.write): the value for
  a raw variable, a state proxy of a plain object or array for `$state`; no other source changes, and no
  object of the program, the one that is destructured included, is modified. In general, for names
  that share a source, the assignment is the sequence of the assignments of its names
  (`destr_eq`). -/
theorem destructuring_assignment (hEq : Strict E eq) {p : Pat P} {r : Ex P} {sl sl1 : Slots} {h h1 : H P}
    {σ σ1 : Nat → SV P} {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1)
    {l : List (Nm × XJ P)} (hl : Leaves h1.objs p w l) (hrx : h1.rx = none ∨ h1.rx = some .effect)
    (hsl : ∀ x ∈ p.names, ∃ s, sl1.at x = some s ∧ s < h1.nsrc) (hnd : (p.names.map sl1.at).Nodup) :
    ∃ h' A' σ', Evals E C n eq (.asgPat p r) sl h σ w sl1 h' A' σ' ∧ h'.objs = h1.objs ∧
      (∀ q ∈ l, ∀ s, sl1.at q.1 = some s → HoldsFor E (C.raw q.1) q.2 h' σ' s) ∧
      (∀ t, t < h1.nsrc → (∀ x ∈ p.names, sl1.at x ≠ some t) → cur h' σ' t = cur h1 σ1 t) := by
  have hmem : ∀ q ∈ l, q.1 ∈ p.names := fun q hq => by rw [← hl.names]; exact List.mem_map_of_mem hq
  obtain ⟨h', A', σ', h2, h3, h4, h5⟩ := putAll_values (C := C) hEq (sl := sl1) l h1 σ1 hrx
    (fun q hq => hsl q.1 (hmem q hq)) (by
      have : l.map (fun q => sl1.at q.1) = (l.map (·.1)).map sl1.at := by simp [Function.comp_def]
      rw [this, hl.names]; exact hnd)
  refine ⟨h', _, σ', by
    show (X.bind (evalF E C (callN E C n) r) (fun v => X.bind (destr (fun x w => X.bind (putVar E C.raw x w)
      (fun _ => X.pure ())) p v) (fun _ => X.pure v)) sl h).exec eq σ = _
    rw [hr.then, X.exec_ok (by rw [destr_eq (put_objs C.raw) hl sl1 h1 rfl]; exact h2)]
    simp only [X.pure_exec]
    rfl, h3.objs, h4, fun t ht hnt => h5 t ht (fun q hq => hnt q.1 (hmem q hq))⟩

/-- The declarations of a list of names. -/
theorem initAll_values : ∀ (l : List (Nm × XJ P)) (sl : Slots) (h : H P) (σ : Nat → SV P), Fresh h σ →
    (l.map (·.1)).Nodup →
    ∃ h' sl', (putAll (initVar E C.raw) l sl h).exec eq σ = ((.ok () h', sl'), [], σ) ∧
      Grown h h' (l.map (·.2)) ∧ Fresh h' σ ∧
      (∀ q ∈ l, ∃ s pv, sl'.at q.1 = some s ∧ h.nsrc ≤ s ∧ s < h'.nsrc ∧ cur h' σ s = .js pv ∧ StoredAs E (C.raw q.1) q.2 pv h') ∧
      (l.map (fun q => sl'.at q.1)).Nodup ∧
      (∀ y, y ∉ l.map (·.1) → sl'.at y = sl.at y) ∧ (∀ t, t < h.nsrc → cur h' σ t = cur h σ t)
  | [], sl, h, σ, hf, _ => ⟨h, sl, rfl, .refl _ _, hf, by simp, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | (x, w) :: l, sl, h, σ, hf, hnd => by
    obtain ⟨pv, h1, h2, _, hc, hi, hh, hv, hf2⟩ := initVar_exec (C := C) (E := E) (x := x) sl hf w
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h', sl', h3, h4, h5, h6, h7, h8, h9⟩ := initAll_values l (sl.put x h1.nsrc) h2 σ hf2 hnd.2
    have hx : (sl.put x h1.nsrc).at x = some h1.nsrc := by cases x <;> simp [Slots.put, Slots.at]
    have hn2 : h2.nsrc = h1.nsrc + 1 := by rw [hh]
    have hg : Grown h h2 [w] := by
      obtain ⟨a, b, c, d⟩ := hc.grown
      rw [hh]; exact ⟨a, b, c, Nat.le_succ_of_le d⟩
    have hst : StoredAs E (C.raw x) w pv h2 := by
      have := hc.stored
      refine this.grown (T := []) ?_
      rw [hh]; exact ⟨rfl, ⟨[], by simp, by simp⟩, rfl, Nat.le_succ _⟩
    refine ⟨h', sl', by
      simp only [putAll]
      have : (initVar E C.raw x w sl h).exec eq σ = ((.ok () h2, sl.put x h1.nsrc), [], σ) := by rw [hi]; rfl
      rw [X.exec_ok this, h3]; rfl, by simpa using hg.trans h4, h5, ?_, ?_, fun y hy => ?_, fun t ht => ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨h1.nsrc, pv, (h8 x hnd.1).trans hx, hc.nsrc, by have := h4.nsrc; omega, ?_, hst.grown h4⟩
        rw [h9 _ (by omega)]; exact hv
      · obtain ⟨s, pv', a, b, c, d⟩ := h6 q hq
        exact ⟨s, pv', a, by have := hc.nsrc; omega, c, d⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h7⟩
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      obtain ⟨s, _, a, b, _⟩ := h6 q hq
      simp only [a, h8 x hnd.1, hx, Option.some.injEq] at he
      omega
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [h8 y hy.2]
      exact SlotKept.at_put (Ne.symm hy.1)
    · have hn := hc.nsrc
      rw [h9 t (by omega)]
      have : cur h2 σ t = cur h1 σ t := by
        have hne : h1.nsrc ≠ t := by omega
        have := initOf_append t h1.nsrc (by omega) h1.inits [(h1.nsrc, SV.js pv)] (by simp)
        unfold cur M.resolve
        rw [hh]
        cases σ t <;> simp only
        exact this
      rw [this]; exact hc.cur σ ht

/-- **A state declaration with a pattern** (req state.decl.destructuring). Let the initial argument evaluate
  to `w` and let `l` be the values that ECMAScript gives to the names of the pattern. The declaration
  binds every name to a source of its own: the sources are new and all different, and each variable
  holds what `$state` or `$state.raw` stores for its value (a state proxy of a plain object or array for
  `$state`). The object that was destructured is not retained: no object is modified, the only new
  state proxies are those of the values of the names, and the variables keep their values whatever
  the program does to its objects afterwards. -/
theorem destructuring_declaration {p : Pat P} {r : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P}
    {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) (hf : Fresh h1 σ1)
    {l : List (Nm × XJ P)} (hl : Leaves h1.objs p w l) (hnd : p.names.Nodup) :
    ∃ sl' h' A', Evals E C n eq (.declPat p r) sl h σ .undef sl' h' A' σ1 ∧
      (∀ q ∈ l, ∃ s pv, sl'.at q.1 = some s ∧ h1.nsrc ≤ s ∧ s < h'.nsrc ∧ StoredAs E (C.raw q.1) q.2 pv h' ∧
        ∀ os, val { h' with objs := os } σ1 s = pv) ∧
      (p.names.map sl'.at).Nodup ∧ (∀ y, y ∉ p.names → sl'.at y = sl1.at y) ∧
      h'.objs = h1.objs ∧ (∃ new, h'.prx = h1.prx ++ new ∧ ∀ q ∈ new, q.target ∈ l.map (·.2)) ∧
      (∀ t, t < h1.nsrc → cur h' σ1 t = cur h1 σ1 t) := by
  obtain ⟨h', sl', h2, h3, _, h5, h6, h7, h8⟩ := initAll_values (E := E) (C := C) (eq := eq) l sl1 h1 σ1 hf
    (by rw [hl.names]; exact hnd)
  refine ⟨sl', h', _, by
    show (X.bind (evalF E C (callN E C n) r) (fun v => X.bind (destr (initVar E C.raw) p v)
      (fun _ => X.pure XJ.undef)) sl h).exec eq σ = _
    rw [hr.then, X.exec_ok (by rw [destr_eq (initVar_objs C.raw) hl sl1 h1 rfl]; exact h2)]
    simp only [X.pure_exec]
    rfl, fun q hq => ?_, ?_, fun y hy => h7 y (by rw [hl.names]; exact hy), h3.objs, h3.prx, h8⟩
  · obtain ⟨s, pv, a, b, c, d, e⟩ := h5 q hq
    refine ⟨s, pv, a, b, c, e, fun os => ?_⟩
    have : cur { h' with objs := os } σ1 s = cur h' σ1 s := rfl
    unfold val; rw [this, d]; rfl
  · have : l.map (fun q => sl'.at q.1) = (l.map (·.1)).map sl'.at := by simp [Function.comp_def]
    rw [this, hl.names] at h6; exact h6

/-! ### The reads of a pattern -/

/-- Reading a property that an ordinary object has, or that neither it nor its prototypes have, has no
  effect: the hypothesis of `Leaves.take` for object patterns, and for the elements of an array. -/
theorem vGet_plain (i : Nat) (k : PKey) (os : List (HObj P)) (w : XJ P)
    (hw : (∃ a b c, tGop E os (.ho i) k = some (.data w a b c)) ∨
      (tGop E os (.ho i) k = none ∧ tInh E os (.ho i) k = none ∧ w = .undef)) :
    ∀ h : H P, h.objs = os → vGet E (.ho i) k h = .ret (.ok w h) := by
  intro h ho
  subst ho
  simp only [vGet, proxyOf, tGet]
  rcases hw with ⟨a, b, c, h1⟩ | ⟨h1, h2, rfl⟩
  · rw [h1]; rfl
  · rw [h1, h2]; rfl

/-! ### The head of a `for` statement -/

/-- The iteration of a `for` statement whose head assigns the names of `p`, one name or a pattern
  (state.decl.for-head). -/
def headStep (E : Env P) (C : Prog P) (n : Nat) (p : Pat P) (body : Ex P) (w : XJ P) : X P Unit :=
  X.bind (destr (fun x w => X.bind (putVar E C.raw x w) (fun _ => X.pure ())) p w) (fun _ => X.bind (eval E C n body) (fun _ => X.pure ()))

/-- A `for` statement evaluates its right side, starts the iteration on its value, and performs the steps of
  `loop` from the first (state.decl.for-head). `for_head_step` says what a step is. -/
theorem for_head_loop (p : Pat P) (it : Iter P) (r body : Ex P) :
    eval E C n (.forHead p it r body) = X.bind (eval E C n r) (fun o => X.bind (X.lift (it o)) (fun nx =>
      X.bind (loop (headStep E C n p body) nx C.limit 0) (fun _ => X.pure .undef))) := rfl

/-- **Each value is stored as by an assignment** (req state.decl.for-head). One step of a `for`-`in` or
  `for`-`of` statement with the state variables of `p` in its head, for every iteration `nx` (the elements
  of an array, the keys of an object, any iterator, also one that depends on what the body does):
  when the iteration gives the value `w`, the step is the evaluation of the assignment expression
  `p = w` followed by the body, for a pattern the destructuring assignment of
  state.decl.destructuring-assignment. For one name see `for_head_step_name`. -/
theorem for_head_step (p : Pat P) (body : Ex P) (nx : Nat → M P (Option (XJ P))) (k i : Nat) :
    loop (headStep E C n p body) nx (k + 1) i = X.bind (X.lift (nx i)) (fun o => match o with
      | none => X.pure ()
      | some w => X.bind (eval E C n (.seq (.asgPat p (.host (M.pure w))) body))
          (fun _ => loop (headStep E C n p body) nx k (i + 1))) := by
  have h2 : ∀ w, eval E C n (.seq (.asgPat p (.host (M.pure w))) body) =
      X.bind (X.bind (destr (fun x w => X.bind (putVar E C.raw x w) (fun _ => X.pure ())) p w) (fun _ => X.pure w))
        (fun _ => eval E C n body) := fun w => rfl
  simp only [loop]
  congr 1; funext o
  cases o with
  | none => rfl
  | some w =>
    simp only [h2, headStep, x_bind_assoc]
    rfl

/-- As a statement, the assignment pattern that is one name is the assignment of the name with `=`. -/
theorem asgPat_name (x : Nm) (w : XJ P) (body : Ex P) :
    eval E C n (.seq (.asgPat (.var x) (.host (M.pure w))) body) = eval E C n (.seq (.asg x (.host (M.pure w))) body) := by
  show X.bind (X.bind (X.bind (putVar E C.raw x w) (fun _ => X.pure ())) (fun _ => X.pure w)) (fun _ => eval E C n body) =
    X.bind (putVar E C.raw x w) (fun _ => eval E C n body)
  simp only [x_bind_assoc]
  rfl

/-- **Each value is stored as by `x = w`** (req state.decl.for-head): a step of `for (x of ...)` or
  `for (x in ...)` is the evaluation of the assignment expression `x = w` followed by the body. -/
theorem for_head_step_name (x : Nm) (body : Ex P) (nx : Nat → M P (Option (XJ P))) (k i : Nat) :
    loop (headStep E C n (.var x) body) nx (k + 1) i = X.bind (X.lift (nx i)) (fun o => match o with
      | none => X.pure ()
      | some w => X.bind (eval E C n (.seq (.asg x (.host (M.pure w))) body))
          (fun _ => loop (headStep E C n (.var x) body) nx k (i + 1))) := by
  rw [for_head_step]
  simp only [asgPat_name]

/-- The program `p = w0; body; p = w1; body; ...`. -/
def unroll (p : Pat P) (body : Ex P) : List (XJ P) → Ex P
  | [] => .host (M.pure .undef)
  | w :: l => .seq (.seq (.asgPat p (.host (M.pure w))) body) (unroll p body l)

theorem loop_unroll (p : Pat P) (body : Ex P) (ws : List (XJ P)) (nx : Nat → M P (Option (XJ P)))
    (hnx : ∀ i h, nx i h = .ret (.ok ws[i]? h)) : ∀ (k i : Nat), ws.length < i + k → i ≤ ws.length →
      X.bind (loop (headStep E C n p body) nx k i) (fun _ => X.pure XJ.undef) =
        eval E C n (unroll p body (ws.drop i))
  | 0, i, hk, hi => absurd hk (by omega)
  | k + 1, i, hk, hle => by
    rw [for_head_step, x_bind_assoc]
    funext e h
    show ((X.lift (nx i) e h).bind _) = _
    unfold X.lift
    rw [hnx]
    simp only [Prg.bind]
    cases hw : ws[i]? with
    | none =>
      rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hw)]
      rfl
    | some w =>
      obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
      rw [List.drop_eq_getElem_cons hi, hw']
      show X.bind (X.bind _ _) _ e h = X.bind _ _ e h
      rw [x_bind_assoc]
      congr 2; funext _
      exact loop_unroll p body ws nx hnx k (i + 1) (by omega) (by omega)

/-- **The values of a list** (req state.decl.for-head). A `for` statement with the state variables of `p` in
  its head, whose iteration gives the values `ws` (fewer than the bound of the model on the iterations),
  is, as a program, the right side followed by the assignments `p = w` of its values, each followed
  by the body: with `assign_exec` (through `asgPat_name`) and `destructuring_assignment`,
  each value is stored as state.decl.write says. -/
theorem for_head_values (p : Pat P) (body r : Ex P) (it : Iter P) (ws : List (XJ P)) (hlim : ws.length < C.limit)
    {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} {o : XJ P} {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq r sl h σ o sl1 h1 A σ1) {nx : Nat → M P (Option (XJ P))}
    (hit : it o h1 = .ret (.ok nx h1)) (hnx : ∀ i h, nx i h = .ret (.ok ws[i]? h)) :
    (eval E C n (.forHead p it r body) sl h).exec eq σ =
      (eval E C n (.seq r (unroll p body ws)) sl h).exec eq σ := by
  show (X.bind (evalF E C (callN E C n) r) (fun o => X.bind (X.lift (it o)) (fun nx =>
      X.bind (loop (headStep E C n p body) nx C.limit 0) (fun _ => X.pure XJ.undef))) sl h).exec eq σ =
    (X.bind (evalF E C (callN E C n) r) (fun _ => eval E C n (unroll p body ws)) sl h).exec eq σ
  rw [hr.then, hr.then]
  have h2 : X.bind (X.lift (it o)) (fun nx => X.bind (loop (headStep E C n p body) nx C.limit 0)
      (fun _ => X.pure XJ.undef)) sl1 h1 = eval E C n (unroll p body ws) sl1 h1 := by
    have := loop_unroll (E := E) (C := C) (n := n) p body ws nx hnx C.limit 0 (by omega) (Nat.zero_le _)
    rw [List.drop_zero] at this
    rw [← this]
    unfold X.bind X.lift
    rw [hit]
    rfl
  rw [h2]

end SvelteReactivity.Pkg04State05
