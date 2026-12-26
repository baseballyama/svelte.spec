/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": what a listener does when the renderer
  calls it (renderer.event.arguments, renderer.event.on).

  A renderer can call a listener at any time: from the host, or synchronously from code that runs in an
  effect or a derived. `Prg` is the behavior of JavaScript code as far as this matters: it reads and writes
  signals, asks `$effect.tracking()`, creates effects, and calls listeners; between these operations it does
  anything, because the rest of the code is a function of the values that it got. `World` has the agent state
  of sec-reactivity-agent-state that the reactive context consists of, and records the dependencies of the
  running reaction, the created effects and the calls of handlers. `callH` is a call of a listener whose
  handler is `h`; `callL` finds the handler of a listener of an element (`handlerOf`).
-/
import SvelteElements.Pkg22CustomRenderers05

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender
open SvelteElements.Pkg22CustomRenderers03

set_option autoImplicit false

/-- The behavior of code. -/
inductive Prg (V : Type) where
  | ret (v : V)
  | throw (e : Err V)
  | read (s : Nat) (k : V → Prg V)
  | write (s : Nat) (v : V) (k : Prg V)
  | tracking (k : Bool → Prg V)
  | effect (k : Prg V)
  | fire (h : Hd V) (this : V) (args : List V) (k : Except (Err V) V → Prg V)

/-- A call of a handler: the function, its this value and its arguments. -/
structure HCall (V : Type) where
  fn : V
  this : V
  args : List V

/-- The state that code sees: the values of the signals, ActiveReaction (`act`: its number, and whether it is
    a derived) and ActiveEffect (sec-reactivity-agent-state); and what is recorded: the signals that each
    reaction read, the parent of each effect that was created, and the calls of handlers. -/
structure World (V : Type) where
  vals : Nat → V
  act : Option (Nat × Bool)
  eff : Option Nat
  deps : List (Nat × Nat)
  effs : List Nat
  log : List (HCall V)

/-- The state without a reactive context: ActiveReaction and ActiveEffect are null. -/
def World.quiet {V : Type} (w : World V) : World V := { w with act := none, eff := none }

/-- The functions of the program: what a value does when it is called with a this value and arguments (it
    throws a TypeError if it is not callable), and the errors of the runtime. -/
structure Fns (V : Type) where
  body : V → V → List V → Prg V
  unsafeMutation : V
  effectOrphan : V

variable {V : Type} (C : RCtx V) (F : Fns V)

/-- The value of a handler: that of the expression in its scope, evaluated now, or that of the property of the
    merged object. -/
def Hd.value : Hd V → R V V
  | .late e sc => C.eval (vals sc) e
  | .val v => .ok v

/-- The body of a listener (sec-createhandlerfunction step 5, sec-applyspreadeventhandler step 5): the
    handler is evaluated; if it throws, so does the listener; if it is nullish, nothing is called; otherwise it
    is called with the this value and the arguments of the listener. With it, the call that it makes. -/
def enter (h : Hd V) (this : V) (args : List V) : List (HCall V) × Prg V := match h.value C with
  | .error e => ([], .throw e)
  | .ok v => if C.nullish v then ([], .ret C.undefined) else ([⟨v, this, args⟩], F.body v this args)

/-- The execution of code, with `sub` for the calls inside a listener (none: too many nested calls). A signal
    that is read is a dependency of ActiveReaction; a derived must not write a signal (state_unsafe_mutation); an
    effect needs ActiveEffect (effect_orphan). A listener runs its body without a reactive context, which is
    there again afterwards. -/
def runP (sub : Option (Prg V → World V → Option (World V × Except (Err V) V))) :
    Prg V → World V → Option (World V × Except (Err V) V)
  | .ret v, w => some (w, .ok v)
  | .throw e, w => some (w, .error e)
  | .read s k, w =>
    runP sub (k (w.vals s)) (match w.act with
      | some a => { w with deps := w.deps ++ [(a.1, s)] }
      | none => w)
  | .write s v k, w => match w.act with
    | some (_, true) => some (w, .error (.js F.unsafeMutation))
    | _ => runP sub k { w with vals := fun i => if i = s then v else w.vals i }
  | .tracking k, w => runP sub (k w.act.isSome) w
  | .effect k, w => match w.eff with
    | none => some (w, .error (.js F.effectOrphan))
    | some e => runP sub k { w with effs := w.effs ++ [e] }
  | .fire h this args k, w => match sub with
    | none => none
    | some f => match f (enter C F h this args).2 { w.quiet with log := w.log ++ (enter C F h this args).1 } with
      | none => none
      | some (w', r) => runP sub (k r) { w' with act := w.act, eff := w.eff }

/-- The execution of code; none when the number of nested calls of listeners exceeds the first argument. -/
def execP : Nat → Prg V → World V → Option (World V × Except (Err V) V)
  | 0 => runP C F none
  | n + 1 => runP C F (some (execP n))

/-- **A call of a listener** whose handler is `h`, with a this value and arguments, in the state `w`. -/
def callH (n : Nat) (h : Hd V) (this : V) (args : List V) (w : World V) : Option (World V × Except (Err V) V) :=
  execP C F n (.fire h this args fun r => match r with
    | .ok v => .ret v
    | .error e => .throw e) w

/-- **The renderer calls the listener `l`** of an element with the state `st`; nothing without a handler. -/
def callL (n : Nat) (st : ElSt V) (l : Lis) (this : V) (args : List V) (w : World V) :
    Option (World V × Except (Err V) V) :=
  match handlerOf st l with
  | some h => callH C F n h this args w
  | none => some (w, .ok C.undefined)

/-! ## The theorems -/

theorem execP_ret (n : Nat) (v : V) (w : World V) : execP C F n (.ret v) w = some (w, .ok v) := by
  cases n <;> rfl
theorem execP_throw (n : Nat) (e : Err V) (w : World V) : execP C F n (.throw e) w = some (w, .error e) := by
  cases n <;> rfl
theorem execP_fire (n : Nat) (h : Hd V) (this : V) (args : List V) (k : Except (Err V) V → Prg V) (w : World V) :
    execP C F (n + 1) (.fire h this args k) w =
      match execP C F n (enter C F h this args).2 { w.quiet with log := w.log ++ (enter C F h this args).1 } with
      | none => none
      | some (w', r) => execP C F (n + 1) (k r) { w' with act := w.act, eff := w.eff } := by
  rw [execP, runP]

/-- What running without a reactive context keeps. -/
def Quiet (f : Prg V → World V → Option (World V × Except (Err V) V)) : Prop :=
  ∀ p w w' r, f p w = some (w', r) → w.act = none → w.eff = none →
    w'.act = none ∧ w'.eff = none ∧ w'.deps = w.deps ∧ w'.effs = w.effs ∧ ∃ l, w'.log = w.log ++ l

theorem runP_quiet (sub : Option (Prg V → World V → Option (World V × Except (Err V) V)))
    (hs : ∀ f, sub = some f → Quiet f) : Quiet (runP C F sub) := by
  intro p
  induction p with
  | ret v => intro w w' r h ha he; cases h; exact ⟨ha, he, rfl, rfl, [], by simp⟩
  | throw e => intro w w' r h ha he; cases h; exact ⟨ha, he, rfl, rfl, [], by simp⟩
  | read s k ih => intro w w' r h ha he; rw [runP, ha] at h; exact ih _ _ _ _ h ha he
  | write s v k ih =>
    intro w w' r h ha he
    rw [runP, ha] at h
    dsimp only at h
    have := ih _ _ _ h rfl he
    exact this
  | tracking k ih => intro w w' r h ha he; exact ih _ _ _ _ h ha he
  | effect k ih => intro w w' r h ha he; rw [runP, he] at h; cases h; exact ⟨ha, he, rfl, rfl, [], by simp⟩
  | fire h' this args k ih =>
    intro w w' r h ha he
    cases sub with
    | none => cases h
    | some f =>
      rw [runP] at h
      cases h1 : f (enter C F h' this args).2 { w.quiet with log := w.log ++ (enter C F h' this args).1 } with
      | none => rw [h1] at h; cases h
      | some q =>
        obtain ⟨w1, r1⟩ := q
        rw [h1] at h
        obtain ⟨_, _, b3, b4, l1, b5⟩ := hs f rfl _ _ _ _ h1 rfl rfl
        obtain ⟨c1, c2, c3, c4, l2, c5⟩ := ih _ _ _ _ h ha he
        exact ⟨c1, c2, c3.trans b3, c4.trans b4, (enter C F h' this args).1 ++ (l1 ++ l2), by rw [c5, b5]; simp⟩

/-- Code without a reactive context stays without one, and records no dependency and creates no effect. -/
theorem execP_quiet : ∀ n, Quiet (execP C F n)
  | 0 => runP_quiet C F none (by rintro f ⟨⟩)
  | n + 1 => runP_quiet C F _ (by rintro f ⟨⟩; exact execP_quiet n)

/-- `callH` in terms of the body of the listener. -/
theorem callH_eq (n : Nat) (h : Hd V) (this : V) (args : List V) (w : World V) :
    callH C F (n + 1) h this args w =
      (execP C F n (enter C F h this args).2 { w.quiet with log := w.log ++ (enter C F h this args).1 }).map
        fun q => ({ q.1 with act := w.act, eff := w.eff }, q.2) := by
  unfold callH
  rw [execP_fire]
  cases execP C F n (enter C F h this args).2 { w.quiet with log := w.log ++ (enter C F h this args).1 } with
  | none => rfl
  | some q =>
    obtain ⟨w1, r⟩ := q
    cases r <;> simp [execP_ret, execP_throw]

/-- **A handler runs outside any reactive context** (renderer.event.arguments): a call of a listener in any
    state, for example synchronously from an effect or a derived, is the call in the state without a reactive
    context, with the same result, after which ActiveReaction and ActiveEffect are what they were. No signal
    that the handler, or anything that it calls, reads is a dependency of a reaction, and no effect is created
    in the calling one. -/
theorem listener_context {n : Nat} {h : Hd V} {this : V} {args : List V} {w w' : World V} {r : Except (Err V) V}
    (hc : callH C F n h this args w = some (w', r)) :
    (∃ w0, callH C F n h this args w.quiet = some (w0, r) ∧ w' = { w0 with act := w.act, eff := w.eff }) ∧
      w'.act = w.act ∧ w'.eff = w.eff ∧ w'.deps = w.deps ∧ w'.effs = w.effs := by
  cases n with
  | zero => cases hc
  | succ n =>
    rw [callH_eq] at hc ⊢
    cases he : execP C F n (enter C F h this args).2 { w.quiet with log := w.log ++ (enter C F h this args).1 } with
    | none => rw [he] at hc; cases hc
    | some q =>
      rw [he] at hc; cases hc
      obtain ⟨_, _, h3, h4, _⟩ := execP_quiet C F _ _ _ _ _ he rfl rfl
      have he' : execP C F n (enter C F h this args).2
          { w.quiet.quiet with log := w.quiet.log ++ (enter C F h this args).1 } = some q := he
      exact ⟨⟨{ q.1 with act := none, eff := none }, by rw [he']; rfl, rfl⟩, rfl, rfl, h3, h4⟩

/-- **The handler is called with the same this value and arguments** (renderer.event.arguments): when the value
    `v` of the handler is not nullish, the first call that a call of the listener makes is that of `v` with the
    this value and all arguments of the listener, and the listener returns or throws what the body of `v` does;
    when it is nullish, nothing is called and nothing changes (event.handler.nullish). -/
theorem listener_call {n : Nat} {h : Hd V} {this : V} {args : List V} {w w' : World V} {r : Except (Err V) V}
    (hc : callH C F (n + 1) h this args w = some (w', r)) {v : V} (hv : h.value C = .ok v) :
    (C.nullish v = false → (∃ later, w'.log = w.log ++ ⟨v, this, args⟩ :: later) ∧
      ∃ w1, execP C F n (F.body v this args) { w.quiet with log := w.log ++ [⟨v, this, args⟩] } = some (w1, r)) ∧
      (C.nullish v = true → w' = w ∧ r = .ok C.undefined) := by
  rw [callH_eq] at hc
  constructor
  · intro hn
    have hen : enter C F h this args = ([⟨v, this, args⟩], F.body v this args) := by simp [enter, hv, hn]
    rw [hen] at hc
    cases he : execP C F n (F.body v this args) { w.quiet with log := w.log ++ [⟨v, this, args⟩] } with
    | none => rw [he] at hc; cases hc
    | some q =>
      rw [he] at hc; cases hc
      obtain ⟨_, _, _, _, l, h5⟩ := execP_quiet C F _ _ _ _ _ he rfl rfl
      exact ⟨⟨l, by simp [h5]⟩, _, rfl⟩
  · intro hn
    have hen : enter C F h this args = ([], .ret C.undefined) := by simp [enter, hv, hn]
    rw [hen] at hc
    rw [execP_ret] at hc
    cases hc
    simp [World.quiet]

/-- **What a handler observes** (renderer.event.arguments): in the body of a handler `$effect.tracking()` is
    false, a write does not throw state_unsafe_mutation, also when a derived made the renderer call the
    listener, and creating an effect throws effect_orphan. -/
theorem handler_observes (n : Nat) (w : World V) :
    (∀ k, execP C F n (.tracking k) w.quiet = execP C F n (k false) w.quiet) ∧
      (∀ s v k, execP C F n (.write s v k) w.quiet =
        execP C F n k { w.quiet with vals := fun i => if i = s then v else w.vals i }) ∧
      ∀ k, execP C F n (.effect k) w.quiet = some (w.quiet, .error (.js F.effectOrphan)) := by
  cases n <;> exact ⟨fun k => rfl, fun s v k => rfl, fun k => rfl⟩

end SvelteElements.Pkg22CustomRenderers05
