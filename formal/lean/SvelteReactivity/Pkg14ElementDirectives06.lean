/-
  Annex D.1, package 14-element-directives-06: the `use:` directives and attach tags of an element
  as effects over the sources and deriveds of the extended machine (`MachineDerived.lean`).

  A page is one host element with a list of directives. `applyUse` and `rerunUpd` are the user
  effect and the action update effect of ApplyAction (sec-applyaction); `evalAtt` is the block
  effect of ApplyAttachment (sec-applyattachment), whose user effect is an effect node (`Eff`), as
  are the effects that the code of an action, of `update` and of an attachment creates with
  `$effect`. User code is `Code`: it reads signals (Get, tracked by the running effect, or inside
  `untrack`), writes sources, prints, creates effects, and may throw. An effect records the
  dependencies of its last run ([[Deps]], sec-adddependency) and runs again in a flush when
  IsDirty finds one of them changed (`stale`, sec-isdirty). `flush` performs rounds: the block
  effects, then the action update effects, then the user effects (sec-processbatch), until a round
  runs nothing.

  Clause references: sec-applyaction, sec-applyattachment, sec-get, sec-untrack, sec-isdirty,
  sec-adddependency, sec-runeffect, sec-createeffect, sec-destroyeffect, sec-processbatch,
  sec-safeequals, sec-effect-tracking, sec-handleerror.
-/
import SvelteReactivity.MachineSimExt

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM

/-- The code of a function that the page calls (an expression of a directive, an action, `update`,
  `destroy`, an attachment, an effect function), over values `V` and exceptions `X`:
  * `ret v`: returns `v`;
  * `payload hu u hd d`: returns an object; `hu` tells whether its `update` is truthy, `u v` is the
    code of the call `update(v)`, `hd` and `d` are the same for `destroy()` (sec-applyaction);
  * `fn c`: returns a function whose call runs `c` (the cleanup of an attachment, the teardown of an
    effect, sec-runeffect);
  * `throw x`: throws `x`;
  * `get s k`, `peek s k`: Get(s) (sec-get), directly or inside `untrack` (sec-untrack);
  * `set i v k`: Set of source `i` (sec-set);
  * `effect b k`: `$effect(b)` (sec-createeffect);
  * `tracking k`: `$effect.tracking()` (sec-effect-tracking);
  * `print t k`: an observable call, such as `console.log`. -/
inductive Code (V X : Type) where
  | ret (v : V)
  | payload (hu : Bool) (u : V → Code V X) (hd : Bool) (d : Code V X)
  | fn (c : Code V X)
  | throw (x : X)
  | get (s : Sig) (k : Except X V → Code V X)
  | peek (s : Sig) (k : Except X V → Code V X)
  | set (i : Nat) (v : V) (k : Code V X)
  | effect (b : Code V X) (k : Code V X)
  | tracking (k : Bool → Code V X)
  | print (t : String) (k : Code V X)

/-- Which effect an effect node is: an effect created by user code with `$effect`, or the user effect
  of step 3.e.i of sec-applyattachment for the attach tag `i`, which calls the function `f` with
  the element `el`. -/
inductive Who (V : Type) where
  | user
  | attach (i : Nat) (f : V) (el : Nat)

/-- An effect node (sec-reactivity-effect-records): its number, its function, whether it has run, the
  dependencies of its last run ([[Deps]]), its [[Teardown]] and its [[Children]]. -/
inductive Eff (V X : Type) where
  | mk (id : Nat) (who : Who V) (body : Code V X) (ran : Bool) (deps : List (Dep (Except X V)))
      (td : Option (Code V X)) (kids : List (Eff V X))

namespace Eff
variable {V X : Type}
/-- The number of the effect (instrumentation of sec-reactivity-effect-records). -/
def id : Eff V X → Nat | mk i _ _ _ _ _ _ => i
/-- Which effect it is. -/
def who : Eff V X → Who V | mk _ w _ _ _ _ _ => w
/-- [[Fn]] (sec-reactivity-effect-records). -/
def body : Eff V X → Code V X | mk _ _ b _ _ _ _ => b
/-- Whether the effect has run ([[HasRun]], sec-reactivity-effect-records). -/
def ran : Eff V X → Bool | mk _ _ _ r _ _ _ => r
/-- [[Deps]] (sec-reactivity-effect-records). -/
def deps : Eff V X → List (Dep (Except X V)) | mk _ _ _ _ d _ _ => d
/-- [[Teardown]] (sec-reactivity-effect-records). -/
def td : Eff V X → Option (Code V X) | mk _ _ _ _ _ t _ => t
/-- [[Children]] (sec-reactivity-effect-records). -/
def kids : Eff V X → List (Eff V X) | mk _ _ _ _ _ _ k => k
end Eff

mutual
/-- The numbers of an effect and of the effects below it (sec-reactivity-effect-records). -/
def Eff.ids {V X : Type} : Eff V X → List Nat
  | .mk i _ _ _ _ _ ks => i :: idsL ks
/-- The numbers of the effects of a list and of those below them. -/
def idsL {V X : Type} : List (Eff V X) → List Nat
  | [] => []
  | e :: es => e.ids ++ idsL es
end

/-- The observable events of a page, in order (instrumentation):
  * `action i f arg el`: the action `f` of directive `i` is called with the element `el` and, if the
    directive has a value, with `arg` (step 1.a.ii of sec-applyaction);
  * `init i v`: the first run of the action update effect evaluated the parameter to `v`;
  * `param i v`: a later run evaluated it (step 1.c.iii.1);
  * `update i f v`: `update` of the object that the call of `f` returned is invoked with `v`
    (step 1.c.iii.3.b);
  * `destroy i f`: its `destroy` is invoked (step 1.d);
  * `expr i v`: the attachment expression of tag `i` was evaluated to `v` (step 3.a of
    sec-applyattachment);
  * `run w n`: effect `n` runs (for `w = attach i f el`, the attachment `f` is called with `el`);
  * `td w n`: its teardown (for an attachment, the cleanup) is called; `kill w n`: it is destroyed;
  * `print t`: user code printed `t`;
  * `handled x`, `uncaught x`: an exception went to the error boundary, or out of the operation. -/
inductive Ev (V X : Type) where
  | action (i : Nat) (f : V) (arg : Option V) (el : Nat)
  | init (i : Nat) (v : V)
  | param (i : Nat) (v : V)
  | update (i : Nat) (f v : V)
  | destroy (i : Nat) (f : V)
  | expr (i : Nat) (v : V)
  | run (w : Who V) (n : Nat)
  | td (w : Who V) (n : Nat)
  | kill (w : Who V) (n : Nat)
  | print (t : String)
  | handled (x : X)
  | uncaught (x : X)

/-- What the page asks of ECMAScript and of the user functions (an oracle, never an axiom):
  * `orphan`: the runtime error `effect_orphan`, which `$effect` throws when no effect is active;
  * `truthy`, `nullish`, `strictEq`, `isObj`: ToBoolean, "is undefined or null", IsStrictlyEqual, and
    "is an Object";
  * `undef`: the value `undefined` (step 1 of sec-applyattachment);
  * `action f el arg`: the code of the call of the action `f` (the call of a value that is not
    callable is code that throws a TypeError);
  * `attach f el`: the code of the call of the attachment `f` with the element;
  * `deep v`: DeepReadState(v) (sec-deepreadstate), whose reads are made with Get. -/
structure Host (V X : Type) where
  orphan : X
  truthy : V → Bool
  nullish : V → Bool
  strictEq : V → V → Bool
  isObj : V → Bool
  undef : V
  action : V → Nat → Option V → Code V X
  attach : V → Nat → Code V X
  deep : V → Code V X

/-- SafeEquals(a, b) (sec-safeequals). -/
def Host.safeEq {V X : Type} (h : Host V X) (a b : V) : Bool :=
  if h.strictEq a a = false then !(h.strictEq b b)
  else h.strictEq a b && !(h.isObj a)

/-- Step 1.c.iii.3 of sec-applyaction: whether a re-evaluation to `v` invokes `update`, when `prev` is
  the value of the last invocation. Before the first one, `previous` is a new object (step 1.c.ii),
  which is SafeEquals to nothing (`none`). -/
def Host.needs {V X : Type} (h : Host V X) (prev : Option V) (v : V) : Bool :=
  match prev with
  | none => true
  | some p => !(h.safeEq p v)

/-- The memory of the page: the sources and deriveds, the number of the next effect, the events, the
  exception that propagates, if any, and the number of effect runs (instrumentation). -/
structure Mem (V X R : Type) where
  ds : DS V X R
  next : Nat
  log : List (Ev V X)
  exc : Option X
  runs : Nat

variable {V X R : Type}

/-- Appends an event. -/
def Mem.push (m : Mem V X R) (e : Ev V X) : Mem V X R := { m with log := m.log ++ [e] }
/-- An exception propagates (sec-handleerror). -/
def Mem.raise (m : Mem V X R) (x : X) : Mem V X R := { m with exc := some x }
/-- Counts a run. -/
def Mem.tick (m : Mem V X R) : Mem V X R := { m with runs := m.runs + 1 }

/-- How a function ends: it returns a value, an object with `update` or `destroy`, or a function, or it
  throws (`Code`). -/
inductive Outc (V X : Type) where
  | val (v : V)
  | obj (hu : Bool) (u : V → Code V X) (hd : Bool) (d : Code V X)
  | fn (c : Code V X)
  | throw (x : X)

/-- The completion as a value: the objects and functions that `Code` can return are not values of the
  model (`undefined` here); the expressions of the examples and of the command return values. -/
def Outc.toVal [Inhabited V] : Outc V X → Except X V
  | .val v => .ok v
  | .throw x => .error x
  | _ => .ok default

/-- The result of running code: how it ends, the dependencies recorded, the effects created, and the
  memory. -/
structure Out (V X R : Type) where
  res : Outc V X
  acc : List (Dep (Except X V))
  kids : List (Eff V X)
  m : Mem V X R

section ops
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (h : Host V X)

/-- Runs code (steps 3 to 6 of sec-updatereaction). `tr`: Untracking is false and the running reaction
  records its reads (step 4 of sec-get). `act`: an effect is active; otherwise `$effect` throws
  (sec-createeffect). -/
def exec (tr act : Bool) : Code V X → List (Dep (Except X V)) → List (Eff V X) → Mem V X R → Out V X R
  | .ret v, acc, ks, m => ⟨.val v, acc, ks, m⟩
  | .payload hu u hd d, acc, ks, m => ⟨.obj hu u hd d, acc, ks, m⟩
  | .fn c, acc, ks, m => ⟨.fn c, acc, ks, m⟩
  | .throw x, acc, ks, m => ⟨.throw x, acc, ks, m⟩
  | .get s k, acc, ks, m =>
    let r := XM.get g s m.ds
    exec tr act (k r.2) (if tr then recordX acc s (r.1.curVer s) r.2 else acc) ks { m with ds := r.1 }
  | .peek s k, acc, ks, m =>
    let r := XM.get g s m.ds
    exec tr act (k r.2) acc ks { m with ds := r.1 }
  | .set i v k, acc, ks, m => exec tr act k acc ks { m with ds := setS g i v m.ds }
  | .effect b k, acc, ks, m =>
    if act then exec tr act k acc (ks ++ [.mk m.next .user b false [] none []]) { m with next := m.next + 1 }
    else ⟨.throw h.orphan, acc, ks, m⟩
  | .tracking k, acc, ks, m => exec tr act (k tr) acc ks m
  | .print t k, acc, ks, m => exec tr act k acc ks (m.push (.print t))

/-- IsDirty (step 4 of sec-isdirty) for the dependencies of an effect, in order: each derived is
  brought up to date, and the first signal whose version differs from the recorded one makes the
  effect dirty. -/
def stale : List (Dep (Except X V)) → DS V X R → Bool × DS V X R
  | [], d => (false, d)
  | p :: ps, d =>
    let d' := (XM.get g p.sig d).1
    if d'.curVer p.sig = p.ver then stale ps d' else (true, d')

/-- RunTeardown (sec-runteardown): the teardown is called without a running reaction and without an
  active effect. An exception of a teardown is not modelled. -/
def runTd (w : Who V) (n : Nat) (td : Option (Code V X)) (m : Mem V X R) : Mem V X R :=
  match td with
  | some c => (exec g h false false c [] [] (m.push (.td w n))).m
  | none => m

mutual
/-- DestroyEffect (sec-destroyeffect): the children, then the teardown. -/
def kill : Eff V X → Mem V X R → Mem V X R
  | .mk n w _ _ _ td ks, m => (runTd g h w n td (killL ks m)).push (.kill w n)
/-- DestroyEffectChildren (sec-destroyeffectchildren). -/
def killL : List (Eff V X) → Mem V X R → Mem V X R
  | [], m => m
  | e :: es, m => killL es (kill e m)
end

/-- The function that a run returns, if it is callable (step 8.a of sec-runeffect). -/
def Outc.td : Outc V X → Option (Code V X)
  | .fn c => some c
  | _ => none

/-- An exception of the run propagates (sec-handleerror). -/
def Out.finish (o : Out V X R) : Mem V X R :=
  match o.res with
  | .throw x => o.m.raise x
  | _ => o.m

/-- RunEffect (sec-runeffect) for a user effect: its children are destroyed, its teardown runs, then
  its function, tracked, with the effect active. -/
def runNode (e : Eff V X) (m : Mem V X R) : Eff V X × Mem V X R :=
  let m1 := (runTd g h e.who e.id e.td (killL g h e.kids m)).push (.run e.who e.id)
  let o := exec g h true true e.body [] [] m1.tick
  (.mk e.id e.who e.body true o.acc o.res.td o.kids, o.finish)

mutual
/-- The visit of a user effect in a flush (sec-runusereffects), in tree order: it runs if it has not
  run or is dirty; otherwise its children are visited. Effects created by a run are visited in the
  next round (effect.order.rounds). Nothing is visited after an exception. -/
def visit : Eff V X → Mem V X R → Eff V X × Mem V X R
  | .mk n w b ran dps td ks, m =>
    if m.exc.isSome then (.mk n w b ran dps td ks, m) else
    if !ran then runNode g h (.mk n w b ran dps td ks) m else
    let r := stale g dps m.ds
    if r.1 then runNode g h (.mk n w b ran dps td ks) { m with ds := r.2 } else
    let q := visitL ks { m with ds := r.2 }
    (.mk n w b ran dps td q.1, q.2)
/-- The visit of a list of user effects, in order. -/
def visitL : List (Eff V X) → Mem V X R → List (Eff V X) × Mem V X R
  | [], m => ([], m)
  | e :: es, m =>
    let r := visit e m
    let q := visitL es r.2
    (r.1 :: q.1, q.2)
end

/-- The action update effect (step 1.c.iii of sec-applyaction): `fn` is the `update` of the returned
  object, `prev` the value of `previous` (`none` before the first call), and the dependencies and
  children of its last run. -/
structure Upd (V X : Type) where
  fn : V → Code V X
  prev : Option V
  deps : List (Dep (Except X V))
  kids : List (Eff V X)

/-- An applied action (sec-applyaction): the value `f` of the action reference when it was applied, the
  dependencies of the user effect, its update effect, the `destroy` that its teardown invokes, and
  the effects that the call created. -/
structure App (V X : Type) where
  f : V
  deps : List (Dep (Except X V))
  upd : Option (Upd V X)
  destroy : Option (Code V X)
  kids : List (Eff V X)

/-- The state of an attach tag (sec-applyattachment): whether its block effect has run, its
  dependencies, `current`, and `child`, the user effect in its branch. -/
structure Att (V X : Type) where
  ran : Bool
  deps : List (Dep (Except X V))
  cur : V
  child : Option (Eff V X)

/-- A directive of the start tag: `use:` with the code of its action reference and of its parameter
  expression, if any, or an attach tag with the code of its expression. -/
inductive Dir (V X : Type) where
  | use (ref : Code V X) (param : Option (Code V X))
  | attach (expr : Code V X)

/-- The state of a directive. An action is `none` until its user effect has run. -/
inductive DSt (V X : Type) where
  | use (a : Option (App V X))
  | att (a : Att V X)

/-- The first run of the update effect, inside the user effect (step 1.c.iii of sec-applyaction, with
  `initialized` false): the parameter is evaluated and read deeply, tracked; `update` is not
  invoked. -/
def initUpd (i : Nat) (u : V → Code V X) (p : Code V X) (m : Mem V X R) : Option (Upd V X) × Mem V X R :=
  let o1 := exec g h true true p [] [] m
  match o1.res.toVal with
  | .error x => (none, o1.m.raise x)
  | .ok v =>
    let o2 := exec g h true true (h.deep v) o1.acc o1.kids o1.m
    match o2.res.toVal with
    | .error x => (none, o2.m.raise x)
    | .ok _ => (some ⟨u, none, o2.acc, o2.kids⟩, o2.m.push (.init i v))

/-- Evaluates the parameter expression for the call (step 1.a.i of sec-applyaction), untracked. -/
def evalArg (p : Option (Code V X)) (m : Mem V X R) : Except X (Option V) × Out V X R :=
  match p with
  | none => (.ok none, ⟨.val default, [], [], m⟩)
  | some c =>
    let o := exec g h false true c [] [] m
    (match o.res.toVal with | .ok v => .ok (some v) | .error x => .error x, o)

/-- The user effect of ApplyAction (sec-applyaction). Everything up to the return of the action is
  untracked (step 1.a), so the dependencies recorded are those of an untracked run. -/
def applyUse (i el : Nat) (ref : Code V X) (p : Option (Code V X)) (m : Mem V X R) : App V X × Mem V X R :=
  let a := evalArg g h p m.tick
  match a.1 with
  | .error x => (⟨h.undef, a.2.acc, none, none, a.2.kids⟩, a.2.m.raise x)
  | .ok arg =>
    let r := exec g h false true ref a.2.acc a.2.kids a.2.m
    match r.res.toVal with
    | .error x => (⟨h.undef, r.acc, none, none, r.kids⟩, r.m.raise x)
    | .ok f =>
      if h.nullish f then (⟨f, r.acc, none, none, r.kids⟩, r.m) else
      let c := exec g h false true (h.action f el arg) r.acc r.kids (r.m.push (.action i f arg el))
      match c.res with
      | .throw x => (⟨f, c.acc, none, none, c.kids⟩, c.m.raise x)
      | .obj hu u hd d =>
        let q := match p with
          | some pc => if hu then initUpd g h i u pc c.m else (none, c.m)
          | none => (none, c.m)
        (⟨f, c.acc, q.1, if hd then some d else none, c.kids⟩, q.2)
      | _ => (⟨f, c.acc, none, none, c.kids⟩, c.m)

/-- A later run of the update effect (step 1.c.iii of sec-applyaction, with `initialized` true). -/
def rerunUpd (i : Nat) (f : V) (p : Code V X) (u : Upd V X) (m : Mem V X R) : Upd V X × Mem V X R :=
  let o1 := exec g h true true p [] [] (killL g h u.kids m).tick
  match o1.res.toVal with
  | .error x => (⟨u.fn, u.prev, o1.acc, o1.kids⟩, o1.m.raise x)
  | .ok v =>
    let o2 := exec g h true true (h.deep v) o1.acc o1.kids o1.m
    match o2.res.toVal with
    | .error x => (⟨u.fn, u.prev, o2.acc, o2.kids⟩, o2.m.raise x)
    | .ok _ =>
      if h.needs u.prev v then
        let o3 := exec g h true true (u.fn v) o2.acc o2.kids ((o2.m.push (.param i v)).push (.update i f v))
        (⟨u.fn, some v, o3.acc, o3.kids⟩, o3.finish)
      else (⟨u.fn, u.prev, o2.acc, o2.kids⟩, o2.m.push (.param i v))

/-- DestroyEffect of the child of the block effect, if any (step 3.d of sec-applyattachment). -/
def killO (c : Option (Eff V X)) (m : Mem V X R) : Mem V X R :=
  match c with
  | some e => kill g h e m
  | none => m

/-- A run of the block effect of ApplyAttachment (step 3 of sec-applyattachment). -/
def evalAtt (i el : Nat) (e : Code V X) (a : Att V X) (m : Mem V X R) : Att V X × Mem V X R :=
  let o := exec g h true false e [] [] m.tick
  match o.res.toVal with
  | .error x => (⟨true, o.acc, a.cur, a.child⟩, o.m.raise x)
  | .ok f =>
    let m1 := o.m.push (.expr i f)
    if h.strictEq f a.cur then (⟨true, o.acc, a.cur, a.child⟩, m1) else
    let m2 := killO g h a.child m1
    if h.truthy f then
      (⟨true, o.acc, f, some (.mk m2.next (.attach i f el) (h.attach f el) false [] none [])⟩,
        { m2 with next := m2.next + 1 })
    else (⟨true, o.acc, f, none⟩, m2)

/-- The invocation of `destroy` (step 1.d of sec-applyaction), the teardown of the user effect. -/
def runDestroy (i : Nat) (a : App V X) (m : Mem V X R) : Mem V X R :=
  match a.destroy with
  | some c => (exec g h false false c [] [] (m.push (.destroy i a.f))).m
  | none => m

/-- DestroyEffect of the user effect of an action (sec-destroyeffect): the effects that the call
  created, the children of the update effect, then `destroy`. -/
def killApp (i : Nat) (a : App V X) (m : Mem V X R) : Mem V X R :=
  let m1 := killL g h a.kids m
  let m2 := match a.upd with | some u => killL g h u.kids m1 | none => m1
  runDestroy g h i a m2

/-- Phase 1 of a round (step 5 of sec-processbatch): the block effects of the attach tags. -/
def stepA (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) : DSt V X × Mem V X R :=
  if m.exc.isSome then (s, m) else
  match d, s with
  | .attach e, .att a =>
    if !a.ran then let q := evalAtt g h i el e a m; (.att q.1, q.2) else
    let r := stale g a.deps m.ds
    if r.1 then let q := evalAtt g h i el e a { m with ds := r.2 }; (.att q.1, q.2)
    else (.att a, { m with ds := r.2 })
  | _, _ => (s, m)

/-- Phase 2 of a round (step 8 of sec-processbatch): the action update effects. -/
def stepB (i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) : DSt V X × Mem V X R :=
  if m.exc.isSome then (s, m) else
  match d, s with
  | .use _ (some p), .use (some a) =>
    match a.upd with
    | some u =>
      let r := stale g u.deps m.ds
      if r.1 then let q := rerunUpd g h i a.f p u { m with ds := r.2 }; (.use (some { a with upd := some q.1 }), q.2)
      else (.use (some a), { m with ds := r.2 })
    | none => (s, m)
  | _, _ => (s, m)

/-- The visit of the children of the user effect of an action that does not run (sec-runusereffects):
  the effects that the call created, then the children of the update effect. -/
def visitApp (a : App V X) (m : Mem V X R) : App V X × Mem V X R :=
  let q := visitL g h a.kids m
  match a.upd with
  | some u => let q' := visitL g h u.kids q.2; ({ a with kids := q.1, upd := some { u with kids := q'.1 } }, q'.2)
  | none => ({ a with kids := q.1 }, q.2)

/-- Phase 3 of a round (sec-runusereffects): the user effects, in tree order. The user effect of an
  action runs again, like any effect, if one of its dependencies has changed: the previous
  application is destroyed and the action is applied again. -/
def stepC (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) : DSt V X × Mem V X R :=
  if m.exc.isSome then (s, m) else
  match d, s with
  | .use ref p, .use none => let q := applyUse g h i el ref p m; (.use (some q.1), q.2)
  | .use ref p, .use (some a) =>
    let r := stale g a.deps m.ds
    if r.1 then
      let q := applyUse g h i el ref p (killApp g h i a { m with ds := r.2 })
      (.use (some q.1), q.2)
    else let q := visitApp g h a { m with ds := r.2 }; (.use (some q.1), q.2)
  | .attach _, .att a =>
    match a.child with
    | some e => let q := visit g h e m; (.att { a with child := some q.1 }, q.2)
    | none => (s, m)
  | _, _ => (s, m)

end ops

/-- The directives of the element in tree order (sec-element-directive-ordering), with their states. -/
abbrev Dirs (V X : Type) := List (Dir V X × DSt V X)

/-- Performs a step for each directive in order; `i` is the index of the first one. -/
def sweep (f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R) :
    Nat → Dirs V X → Mem V X R → Dirs V X × Mem V X R
  | _, [], m => ([], m)
  | i, (d, s) :: l, m =>
    let r := f i d s m
    let q := sweep f (i + 1) l r.2
    ((d, r.1) :: q.1, q.2)

/-- A page: its directives, the host element `el`, the memory, whether the element exists, and whether
  the component is inside an error boundary that handles exceptions. -/
structure Page (V X R : Type) where
  dirs : Dirs V X
  el : Nat
  m : Mem V X R
  alive : Bool
  boundary : Bool

/-- How a flush ends: no effect is dirty, an exception, or the steps allowed are used up. -/
inductive Status (X : Type) where
  | settled
  | failed (x : X)
  | over

section page
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (h : Host V X)

/-- DestroyEffect of the effects of one directive (sec-destroyeffect). -/
def killDir (i : Nat) (_ : Dir V X) (s : DSt V X) (m : Mem V X R) : DSt V X × Mem V X R :=
  match s with
  | .use (some a) => (.use none, killApp g h i a m)
  | .use none => (.use none, m)
  | .att a => (.att { a with child := none }, killO g h a.child m)

/-- The element is removed: the effects of its directives are destroyed, in order. -/
def Page.remove (p : Page V X R) : Page V X R :=
  if p.alive then let q := sweep (killDir g h) 0 p.dirs p.m; { p with dirs := q.1, m := q.2, alive := false } else p

/-- One round of a flush (sec-processbatch): the three phases. -/
def Page.round (p : Page V X R) : Page V X R :=
  let a := sweep (stepA g h p.el) 0 p.dirs p.m
  let b := sweep (stepB g h) 0 a.1 a.2
  let c := sweep (stepC g h p.el) 0 b.1 b.2
  { p with dirs := c.1, m := c.2 }

/-- HandleError (sec-handleerror): the boundary destroys its content, or the exception leaves the
  operation. -/
def Page.fail (x : X) (p : Page V X R) : Page V X R :=
  let p0 := { p with m := { p.m with exc := none } }
  if p.boundary then
    let q := p0.remove g h
    { q with m := q.m.push (.handled x) }
  else { p0 with m := p0.m.push (.uncaught x) }

/-- `flushSync()` (sec-flush): rounds until one of them runs nothing. -/
def Page.flush : Nat → Page V X R → Page V X R × Status X
  | 0, p => (p, .over)
  | n + 1, p =>
    let p' := p.round g h
    match p'.m.exc with
    | some x => (p'.fail g h x, .failed x)
    | none => if p'.m.runs = p.m.runs then (p', .settled) else Page.flush n p'

/-- An operation from outside the effects: the code of an event handler, `flushSync()`, or the removal
  of the element. -/
inductive Op (V X : Type) where
  | handler (c : Code V X)
  | flush (n : Nat)
  | remove

/-- Performs an operation. The code of a handler runs without a reaction and without an effect. -/
def Page.step (p : Page V X R) : Op V X → Page V X R
  | .handler c =>
    let o := exec g h false false c [] [] p.m
    match o.res with
    | .throw x => { p with m := o.m.push (.uncaught x) }
    | _ => { p with m := o.m }
  | .flush n => if p.alive then (p.flush g h n).1 else p
  | .remove => p.remove g h

/-- The state of a directive when the element is created. -/
def Dir.start (d : Dir V X) : DSt V X :=
  match d with
  | .use _ _ => .use none
  | .attach _ => .att ⟨false, [], h.undef, none⟩

/-- The creation of the element (sec-element-directive-ordering): the block effects of the attach tags
  run at once (step 5 of sec-createeffect); the user effects wait for the flush. An exception of an
  attachment expression leaves the creation. -/
def mount (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (boundary : Bool) : Page V X R :=
  let q := sweep (stepA g h el) 0 (dirs.map (fun d => (d, d.start h))) ⟨DS.init vals, 0, [], none, 0⟩
  let p : Page V X R := ⟨q.1, el, q.2, true, boundary⟩
  match q.2.exc with
  | some x => p.fail g h x
  | none => p

/-- The states of a page: its creation, then any operations. -/
def Page.runOps (p : Page V X R) (ops : List (Op V X)) : Page V X R := ops.foldl (fun p o => p.step g h o) p

end page

end SvelteReactivity.Pkg14ElementDirectives06
