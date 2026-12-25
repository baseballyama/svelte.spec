/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: `hydratable` on the client in programs that
  mount and hydrate components (sec-hydratable-client, sec-mount, sec-hydrate).

  `Hydratable.hydratableCli` takes whether the runtime is hydrating as a parameter. Here it is a
  variable of the runtime (`CSt.hydrating`) that `mount` and `hydrate` set and restore, and the calls
  are made by the instance scripts of the components, and by functions that they create. Every
  frame carries its origin (`COrigin`), which the machine does not read; `hydratingAt` is the
  specification of "during hydration": the innermost of `mount`, `hydrate` and the mount of a
  recovery among the reasons why the code runs is `hydrate`.

  * `flag_agrees`: the variable agrees with the origin of the running code in every reachable state,
    so after `hydrate` returned, threw or recovered it has its former value.
  * `hydratingAt_iff`: what `hydratingAt` says about an origin.
  * `not_hydrating`, `mount_calls`: api.hydratable.client.not-hydrating.
-/
import SvelteSSR.Pkg18SsrHydration03

namespace SvelteSSR.Pkg18SsrHydration03.Client

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.Pkg18SsrHydration03

set_option linter.unusedSectionVars false

/-- The statements of a client program (sec-hydratable-client, sec-mount, sec-hydrate).

    * `call key f caught`: `hydratable(key, f)`, in a `try` statement when `caught`;
    * `child b`: a child component whose instance script and children are `b`;
    * `mount b`: `mount(C, …)` for the component `C` with the code `b`;
    * `hydrate found recover mismatch b`: `hydrate(C, …)`: whether the target has the server output of
      a root (step 2), the option `recover`, and whether the server output differs from `C` at its
      end (which is detected after `b` ran);
    * `attempt b`: `try { b } catch {}`;
    * `define g b`, `invoke g`: create a function in a global variable, and call it;
    * `throw e`: `throw e`. -/
inductive CStm (W V E : Type) where
  | call (key : String) (f : Fn W V E) (caught : Bool)
  | child (b : List (CStm W V E))
  | mount (b : List (CStm W V E))
  | hydrate (found recover mismatch : Bool) (b : List (CStm W V E))
  | attempt (b : List (CStm W V E))
  | define (g : String) (b : List (CStm W V E))
  | invoke (g : String)
  | throw (e : E)

/-- How a piece of code came to run, innermost first: the instance of a `mount`, of a `hydrate`, of
    the mount that follows a failed hydration, a child component, a `try` statement, a function. -/
inductive COrigin where
  | mount
  | hydrate
  | recovery
  | child
  | attempt
  | fn (g : String)
deriving Repr, DecidableEq

/-- "During hydration" (sec-hydratable-client step 1): the code belongs to an instance that `hydrate`
    creates, and not to one that `mount` creates meanwhile. -/
def hydratingAt : List COrigin → Bool
  | [] => false
  | .hydrate :: _ => true
  | .mount :: _ => false
  | .recovery :: _ => false
  | _ :: p => hydratingAt p

/-- What happens at the end of a frame: nothing for a component, a function or the program; a `try`
    statement catches exceptions; `mount` and `hydrate` restore the variable, whose former value
    they keep, and `hydrate` keeps its options and the component. -/
inductive CKind (W V E : Type) where
  | inner
  | attempt
  | mount (prev : Bool)
  | hydrate (prev recover mismatch : Bool) (b : List (CStm W V E))

/-- An activation. -/
structure CFrame (W V E : Type) where
  code : List (CStm W V E)
  kind : CKind W V E
  path : List COrigin

/-- A call of `hydratable` in the log. -/
structure CEvent (W V E : Type) where
  path : List COrigin
  key : String
  f : Fn W V E
  before : Heap W
  out : Except (Err E) V
  after : Heap W
  warnings : List String

/-- The state of a client program: whether the runtime is hydrating, the running frames, the global
    variables, the heap, the entries that the script of the server output made available, the time,
    the log and the runtime warnings. -/
structure CSt (W V S E : Type) where
  hydrating : Bool := false
  stack : List (CFrame W V E) := []
  globals : List (String × List (CStm W V E)) := []
  heap : Heap W
  transferred : List (String × S) := []
  now : Nat := 0
  log : List (CEvent W V E) := []
  warnings : List String := []

/-- The state before a program runs. -/
def cinit {W V S E : Type} (prog : List (CStm W V E)) (w : W) (tr : List (String × S)) : CSt W V S E :=
  { stack := [⟨prog, .inner, []⟩], heap := (w, 0), transferred := tr }

section machine
variable {W V S E : Type} (Z : TSer V S) (dev : Bool)

/-- `hydratable(key, fn)` on the client (sec-hydratable-client): the completion, the heap and the
    runtime warnings. -/
def hydratableC (hydrating : Bool) (tr : List (String × S)) (key : String) (f : Fn W V E) (now : Nat)
    (h : Heap W) : Except (Err E) V × Heap W × List String :=
  let call (ws : List String) : Except (Err E) V × Heap W × List String :=     -- step 2
    match callFn f now h with
    | (.ok v, h') => (.ok v, h', ws)
    | (.error e, h') => (.error (.user (some e)), h', ws)
  if hydrating then
    match tr.lookup key with
    | some s => (.ok (Z.deser s), h, [])                                       -- step 1.a
    | none =>
      if dev then (.error (.svelte "hydratable_missing_but_required"), h, [])  -- step 1.b
      else call ["hydratable_missing_but_expected"]                            -- step 1.c
  else call []

/-- `hydratableC` returns what `Hydratable.hydratableCli` returns for the completion of `fn`. -/
theorem hydratableC_cli (hyd : Bool) (tr : List (String × S)) (key : String) (f : Fn W V E) (now : Nat)
    (h : Heap W) : (hydratableC Z dev hyd tr key f now h).1 =
      match hydratableCli (Z.at 0) dev hyd tr key (f now h.1).1 with
      | .ok v _ _ => .ok v
      | .threw e => .error (.user (some e))
      | .missingRequired => .error (.svelte "hydratable_missing_but_required") := by
  unfold hydratableC hydratableCli callFn
  generalize f now h.1 = q
  obtain ⟨c, w⟩ := q
  cases hyd
  · cases c <;> rfl
  · simp only [ite_true]
    cases tr.lookup key with
    | some s => rfl
    | none => cases dev <;> cases c <;> rfl

/-- An exception leaves the running frames (sec-hydrate steps 5 to 9): `mount` and `hydrate` restore
    the variable; `hydrate` throws a Svelte runtime error again; for another exception it throws
    `hydration_failed` when `recover` is false and mounts the component otherwise. -/
def craise (e : Err E) : List (CFrame W V E) → CSt W V S E → CSt W V S E
  | [], s => { s with stack := [] }
  | fr :: fs, s =>
    match fr.kind with
    | .inner => craise e fs s
    | .attempt => { s with stack := fs }
    | .mount prev => craise e fs { s with hydrating := prev }
    | .hydrate prev recover _ b =>
      match e with
      | .svelte _ => craise e fs { s with hydrating := prev }
      | .user _ =>
        if recover then
          { s with hydrating := false, stack := ⟨b, .mount prev, .recovery :: fr.path.drop 1⟩ :: fs }
        else craise (.svelte "hydration_failed") fs { s with hydrating := prev }

/-- One statement of the running frame `fr`, whose code after it is `rest`. -/
def cexec (s : CSt W V S E) (fr : CFrame W V E) (fs : List (CFrame W V E)) (rest : List (CStm W V E)) :
    CStm W V E → CSt W V S E
  | .call key f caught =>
    let r := hydratableC Z dev s.hydrating s.transferred key f s.now s.heap
    let s' := { s with heap := r.2.1, warnings := s.warnings ++ r.2.2,
                       log := s.log ++ [⟨fr.path, key, f, s.heap, r.1, r.2.1, r.2.2⟩] }
    match r.1, caught with
    | .error e, false => craise e (fr :: fs) s'
    | _, _ => { s' with stack := { fr with code := rest } :: fs }
  | .child b => { s with stack := ⟨b, .inner, .child :: fr.path⟩ :: { fr with code := rest } :: fs }
  | .attempt b => { s with stack := ⟨b, .attempt, .attempt :: fr.path⟩ :: { fr with code := rest } :: fs }
  | .mount b =>
    { s with hydrating := false,
             stack := ⟨b, .mount s.hydrating, .mount :: fr.path⟩ :: { fr with code := rest } :: fs }
  | .hydrate found recover mismatch b =>
    if found then
      { s with hydrating := true,
               stack := ⟨b, .hydrate s.hydrating recover mismatch b, .hydrate :: fr.path⟩ ::
                 { fr with code := rest } :: fs }
    else if recover then
      { s with hydrating := false,
               stack := ⟨b, .mount s.hydrating, .recovery :: fr.path⟩ :: { fr with code := rest } :: fs }
    else craise (.svelte "hydration_failed") (fr :: fs) s
  | .define g b => { s with stack := { fr with code := rest } :: fs, globals := (g, b) :: s.globals }
  | .invoke g =>
    match s.globals.lookup g with
    | some b => { s with stack := ⟨b, .inner, .fn g :: fr.path⟩ :: { fr with code := rest } :: fs }
    | none => craise (.user none) (fr :: fs) s
  | .throw e => craise (.user (some e)) (fr :: fs) s

/-- One step: the next statement, or the end of the running frame. At its end, `hydrate` finds a
    mismatch, warns and mounts the component or throws (sec-hydrate steps 7 to 9). -/
def cstep (s : CSt W V S E) : CSt W V S E :=
  match s.stack with
  | [] => s
  | fr :: fs =>
    match fr.code with
    | c :: rest => cexec Z dev s fr fs rest c
    | [] =>
      match fr.kind with
      | .inner => { s with stack := fs }
      | .attempt => { s with stack := fs }
      | .mount prev => { s with hydrating := prev, stack := fs }
      | .hydrate prev _ mismatch _ =>
        if mismatch then craise (.user none) (fr :: fs) { s with warnings := s.warnings ++ ["hydration_mismatch"] }
        else { s with hydrating := prev, stack := fs }

/-- `k` steps. -/
def crun : Nat → CSt W V S E → CSt W V S E
  | 0, s => s
  | k + 1, s => crun k (cstep Z dev s)

/-! ## The variable and the origins -/

/-- The variable is what the origin of the running code says, and `mount` and `hydrate` keep the
    value that the origin of the code that called them says. -/
def flagsOK : Bool → List (CFrame W V E) → Prop
  | h, [] => h = false
  | h, fr :: fs => h = hydratingAt fr.path ∧
      match fr.kind with
      | .inner => flagsOK h fs
      | .attempt => flagsOK h fs
      | .mount prev => flagsOK prev fs
      | .hydrate prev _ _ _ => flagsOK prev fs

theorem flagsOK_code {h : Bool} {fr : CFrame W V E} {fs : List (CFrame W V E)} (hf : flagsOK h (fr :: fs))
    (c : List (CStm W V E)) : flagsOK h ({ fr with code := c } :: fs) := hf

theorem craise_flags : ∀ (fs : List (CFrame W V E)) (e : Err E) (s : CSt W V S E), flagsOK s.hydrating fs →
    flagsOK (craise e fs s).hydrating (craise e fs s).stack
  | [], _, _, h => h
  | fr :: fs, e, s, h => by
    obtain ⟨h1, h2⟩ := h
    unfold craise
    split
    · rename_i hk; rw [hk] at h2; exact craise_flags fs e s h2
    · rename_i hk; rw [hk] at h2; exact h2
    · rename_i prev hk; rw [hk] at h2; exact craise_flags fs e { s with hydrating := prev } h2
    · rename_i prev recover m b hk
      rw [hk] at h2
      split
      · exact craise_flags fs _ { s with hydrating := prev } h2
      · split
        · exact ⟨rfl, h2⟩
        · exact craise_flags fs _ { s with hydrating := prev } h2

theorem cstep_flags (s : CSt W V S E) (h : flagsOK s.hydrating s.stack) :
    flagsOK (cstep Z dev s).hydrating (cstep Z dev s).stack := by
  unfold cstep
  split
  · exact h
  · rename_i fr fs hs
    rw [hs] at h
    split
    · rename_i c rest _
      cases c with
      | call key f caught =>
        simp only [cexec]
        split
        · exact craise_flags (fr :: fs) _ _ h
        · exact h
      | child b => exact ⟨h.1, h⟩
      | attempt b => exact ⟨h.1, h⟩
      | mount b => exact ⟨rfl, h⟩
      | hydrate found recover mismatch b =>
        simp only [cexec]
        split
        · exact ⟨rfl, h⟩
        · split
          · exact ⟨rfl, h⟩
          · exact craise_flags (fr :: fs) _ _ h
      | define g b => exact h
      | invoke g =>
        simp only [cexec]
        split
        · exact ⟨h.1, h⟩
        · exact craise_flags (fr :: fs) _ _ h
      | throw e => exact craise_flags (fr :: fs) _ _ h
    · obtain ⟨h1, h2⟩ := id h
      split
      · rename_i hk; rw [hk] at h2; exact h2
      · rename_i hk; rw [hk] at h2; exact h2
      · rename_i hk; rw [hk] at h2; exact h2
      · rename_i hk
        rw [hk] at h2
        split
        · exact craise_flags (fr :: fs) _ { s with warnings := s.warnings ++ ["hydration_mismatch"] } h
        · exact h2

theorem crun_flags : ∀ (k : Nat) (s : CSt W V S E), flagsOK s.hydrating s.stack →
    flagsOK (crun Z dev k s).hydrating (crun Z dev k s).stack
  | 0, _, h => h
  | k + 1, s, h => crun_flags k _ (cstep_flags Z dev s h)

/-- **Whether the runtime is hydrating is a fact about the origin of the running code**
    (sec-hydratable-client, sec-hydrate): in every state of every program, for the running frame;
    and when nothing runs, the runtime is not hydrating. -/
theorem flag_agrees (prog : List (CStm W V E)) (w : W) (tr : List (String × S)) (k : Nat) :
    let s := crun Z dev k (cinit prog w tr)
    (s.stack = [] → s.hydrating = false) ∧ ∀ fr fs, s.stack = fr :: fs → s.hydrating = hydratingAt fr.path := by
  have h := crun_flags Z dev k (cinit prog w tr) ⟨rfl, rfl⟩
  refine ⟨fun hs => ?_, fun fr fs hs => ?_⟩
  · rw [hs] at h; exact h
  · rw [hs] at h; exact h.1

/-- Code runs during hydration exactly when `hydrate` is among its reasons to run and neither
    `mount` nor the mount of a recovery is a more inner one. -/
theorem hydratingAt_iff (p : List COrigin) : hydratingAt p = true ↔
    ∃ a b, p = a ++ .hydrate :: b ∧ COrigin.mount ∉ a ∧ COrigin.recovery ∉ a := by
  induction p with
  | nil => simp [hydratingAt]
  | cons o p ih =>
    have pass : o ≠ .hydrate → o ≠ .mount → o ≠ .recovery →
        ((∃ a b, p = a ++ .hydrate :: b ∧ COrigin.mount ∉ a ∧ COrigin.recovery ∉ a) ↔
          ∃ a b, o :: p = a ++ .hydrate :: b ∧ COrigin.mount ∉ a ∧ COrigin.recovery ∉ a) := by
      intro h1 h2 h3
      constructor
      · rintro ⟨a, b, rfl, ha, hb⟩
        exact ⟨o :: a, b, rfl, by simp [ha, Ne.symm h2], by simp [hb, Ne.symm h3]⟩
      · rintro ⟨a, b, hab, ha, hb⟩
        cases a with
        | nil => simp at hab; exact absurd hab.1 h1
        | cons x a => simp at hab ha hb; exact ⟨a, b, hab.2, ha.2, hb.2⟩
    have stop : (o = .mount ∨ o = .recovery) →
        ¬ ∃ a b, o :: p = a ++ .hydrate :: b ∧ COrigin.mount ∉ a ∧ COrigin.recovery ∉ a := by
      rintro ho ⟨a, b, hab, ha, hb⟩
      cases a with
      | nil => simp at hab; rcases ho with rfl | rfl <;> cases hab.1
      | cons x a => simp at hab ha hb; rcases ho with rfl | rfl <;> simp_all
    cases o with
    | hydrate => simp only [hydratingAt, true_iff]; exact ⟨[], p, rfl, by simp, by simp⟩
    | mount => simpa [hydratingAt] using stop (.inl rfl)
    | recovery => simpa [hydratingAt] using stop (.inr rfl)
    | child => rw [← pass (by simp) (by simp) (by simp)]; exact ih
    | attempt => rw [← pass (by simp) (by simp) (by simp)]; exact ih
    | fn g => rw [← pass (by simp) (by simp) (by simp)]; exact ih

theorem craise_rest : ∀ (fs : List (CFrame W V E)) (e : Err E) (s : CSt W V S E),
    (craise e fs s).log = s.log ∧ (craise e fs s).heap = s.heap ∧ (craise e fs s).warnings = s.warnings
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | fr :: fs, e, s => by
    unfold craise
    split
    · exact craise_rest fs e s
    · exact ⟨rfl, rfl, rfl⟩
    · rename_i prev _; exact craise_rest fs e { s with hydrating := prev }
    · rename_i prev recover m b _
      split
      · exact craise_rest fs _ { s with hydrating := prev }
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · exact craise_rest fs _ { s with hydrating := prev }

/-- What a call that is not made during hydration does in one step: it calls `fn` exactly once and
    has its completion, without a warning. -/
def CallsFn (s s' : CSt W V S E) (path : List COrigin) (key : String) (f : Fn W V E) : Prop :=
  ∃ e, s'.log = s.log ++ [e] ∧ e.path = path ∧ e.key = key ∧
    s'.heap = ((f s.now s.heap.1).2, s.heap.2 + 1) ∧ s'.warnings = s.warnings ∧
    e.out = match (f s.now s.heap.1).1 with
      | .ok v => .ok v
      | .error x => .error (.user (some x))

theorem call_not_hydrating (s : CSt W V S E) (h : s.hydrating = false) (fr : CFrame W V E)
    (fs : List (CFrame W V E)) (key : String) (f : Fn W V E) (caught : Bool) (rest : List (CStm W V E))
    (hs : s.stack = fr :: fs) (hc : fr.code = .call key f caught :: rest) :
    CallsFn s (cstep Z dev s) fr.path key f := by
  simp only [CallsFn, cstep, hs, hc, cexec, h, hydratableC, callFn, Bool.false_eq_true, ite_false]
  generalize f s.now s.heap.1 = q
  obtain ⟨c, w'⟩ := q
  cases c with
  | ok v => exact ⟨_, rfl, rfl, rfl, rfl, by simp, rfl⟩
  | error x =>
    cases caught
    · obtain ⟨h1, h2, h3⟩ := craise_rest (S := S) (fr :: fs) (.user (some x))
        { s with hydrating := false, stack := fr :: fs, heap := (w', s.heap.2 + 1), warnings := s.warnings ++ [],
                 log := s.log ++ [⟨fr.path, key, f, s.heap, .error (.user (some x)), (w', s.heap.2 + 1), []⟩] }
      exact ⟨_, h1, rfl, rfl, h2, h3.trans (List.append_nil _), rfl⟩
    · exact ⟨_, rfl, rfl, rfl, rfl, by simp, rfl⟩

/-- **Calls that are not made during hydration call `fn`** (api.hydratable.client.not-hydrating): in
    every state of every program, whatever the server transferred and in both modes, when the
    running code does not belong to an instance that `hydrate` is creating (it belongs to an
    instance of `mount`, also of one that is called during hydration, to the mount after a failed
    hydration, or to code that runs after `hydrate` returned, such as a function that a hydrated
    instance created), its call of `hydratable` calls `fn` exactly once and has its result. -/
theorem not_hydrating (prog : List (CStm W V E)) (w : W) (tr : List (String × S)) (k : Nat)
    (fr : CFrame W V E) (fs : List (CFrame W V E)) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (CStm W V E)) (hs : (crun Z dev k (cinit prog w tr)).stack = fr :: fs)
    (hc : fr.code = .call key f caught :: rest)
    (hp : ¬ ∃ a b, fr.path = a ++ .hydrate :: b ∧ COrigin.mount ∉ a ∧ COrigin.recovery ∉ a) :
    CallsFn (crun Z dev k (cinit prog w tr)) (cstep Z dev (crun Z dev k (cinit prog w tr))) fr.path key f := by
  refine call_not_hydrating Z dev _ ?_ fr fs key f caught rest hs hc
  rw [(flag_agrees Z dev prog w tr k).2 fr fs hs]
  rw [← hydratingAt_iff] at hp
  simpa using hp

/-- **An instance of `mount` calls `fn`** (api.hydratable.client.not-hydrating): in every state, when
    the next statement mounts a component whose script starts with a call of `hydratable`, the
    second step calls `fn`, also while a hydration is in progress. -/
theorem mount_calls (s : CSt W V S E) (fr : CFrame W V E) (fs : List (CFrame W V E)) (key : String)
    (f : Fn W V E) (caught : Bool) (b rest : List (CStm W V E)) (hs : s.stack = fr :: fs)
    (hc : fr.code = .mount (.call key f caught :: b) :: rest) :
    CallsFn s (cstep Z dev (cstep Z dev s)) (.mount :: fr.path) key f := by
  have h1 : cstep Z dev s = { s with
      hydrating := false
      stack := ⟨.call key f caught :: b, .mount s.hydrating, .mount :: fr.path⟩ :: { fr with code := rest } :: fs } := by
    simp [cstep, hs, hc, cexec]
  rw [h1]
  exact call_not_hydrating Z dev _ rfl ⟨.call key f caught :: b, .mount s.hydrating, .mount :: fr.path⟩ _
    key f caught b rfl rfl

end machine

end SvelteSSR.Pkg18SsrHydration03.Client
