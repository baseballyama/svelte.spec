/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: `Spring` and `Tween` objects in the reactivity machine of
  package 07-reactivity-09 (`SvelteReactivity/Pkg07Reactivity09Machine.lean`), whose reactions create sources, deriveds and effects
  while they run and in which every write passes CheckMutation (sec-checkmutation) and marks reactions (sec-markreactions).

  The internal slots that are sources ([[Current]], [[Target]], [[Stiffness]], [[Damping]], [[Precision]]; sec-spring, sec-tween) are
  sources of the machine. The other slots (the frame tasks, the promises, [[LastValue]], ...) are plain variables: they are kept
  together in one more cell, `priv`, that the code reads and writes only as a plain variable (`peek`, `poke`), so no reaction ever depends on it.

  What the methods compute is not defined here: `springSet`, `springFrameP`, `tweenSet`, `tweenTasks` and the constructors read the
  slots, call `set`, `frame`, `runTask` and `construct` of the classes of packages 21-stdlib-motion-07 (`Spring`) and
  21-stdlib-motion-09 (`Tween`), and store the result with one Set for each source, in the order of the algorithms. So the theorems of those
  packages are about the same objects.

  User code is any program `Prog MV` of the machine. The current time is a plain variable of the host.

  Clause references: sec-spring, sec-spring-constructor, sec-spring-accessors, sec-spring-set, sec-springframe, sec-spring-of, sec-tween,
  sec-tween-constructor, sec-tween-accessors, sec-tween-set, sec-tween-of, sec-runframetasks, sec-svelte-motion.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteReactivity.Pkg07Reactivity09Reqs
import SvelteStdlib.Pkg21StdlibMotion09

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09

open Pkg21StdlibMotion01 (Dbl litD)

/-! ### Values -/

/-- An ECMAScript value; objects have an identity (sec-motion-value-types). -/
abbrev Val := Pkg21StdlibMotion09.Val

/-- The state of the class `Spring` of package 21-stdlib-motion-07 (sec-spring). -/
abbrev SpringSt := Pkg21StdlibMotion07.St

/-- The state of the class `Tween` of package 21-stdlib-motion-09 (sec-tween). -/
abbrev TweenSt := Pkg21StdlibMotion09.St

/-- A `Tween` object: the sources [[Current]] and [[Target]], and the plain variable with the other slots. (sec-tween) -/
structure TRef where
  cur : Nat
  tgt : Nat
  priv : Nat
deriving DecidableEq, Repr, Inhabited

/-- A `Spring` object: also the sources [[Stiffness]], [[Damping]] and [[Precision]]. (sec-spring) -/
structure SRef extends TRef where
  k : Nat
  c : Nat
  p : Nat
deriving DecidableEq, Repr, Inhabited

/-- What a cell of the machine holds: an ECMAScript value, a reference to an object, or the plain slots of an object.
    (sec-reactivity-sources) -/
inductive MV where
  | js (v : Val)
  | spring (S : SRef)
  | tween (T : TRef)
  | springSlots (w : SpringSt)
  | tweenSlots (w : TweenSt)

/-- `undefined`. -/
def undef : MV := .js .undef

/-- The value that a program works with; a reference is no springable value. (sec-motion-value-types) -/
def MV.val : MV → Val
  | .js v => v
  | _ => .undef

/-- IsStrictlyEqual (ECMA-262 7.2.15), as Set uses it. The plain slots are replaced by every assignment. (sec-internalset) -/
def same : MV → MV → Bool
  | .js a, .js b => a.seq b
  | .spring a, .spring b => decide (a = b)
  | .tween a, .tween b => decide (a = b)
  | _, _ => false

/-- The parameters of the machine. (sec-get) -/
def cfg : Cfg MV := ⟨undef, same, fun v => match v with
  | .js v => !(v.nullish || v.isNaN || v.seq (.num (.zero false)) || v.seq (.bool false) || v.seq (.str ""))
  | _ => true⟩

mutual
/-- A value as package 21-stdlib-motion-07 has it, without the identity of objects. (sec-springstep) -/
def toS : Val → Pkg21StdlibMotion07.Val
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num x => .num x
  | .str s => .str s
  | .fn n => .fn n
  | .date _ t => .date t
  | .arr _ xs => .arr (toSs xs)
  | .obj _ kvs => .obj (toSkv kvs)
/-- The elements of an Array. (sec-springstep) -/
def toSs : List Val → List Pkg21StdlibMotion07.Val
  | [] => []
  | v :: vs => toS v :: toSs vs
/-- The properties of an object. (sec-springstep) -/
def toSkv : List (String × Val) → List (String × Pkg21StdlibMotion07.Val)
  | [] => []
  | (k, v) :: vs => (k, toS v) :: toSkv vs
end

mutual
/-- A value that SpringStep computed: its objects are new ones. (sec-springstep steps 1.j, 2 and 3.a) -/
def ofS : Pkg21StdlibMotion07.Val → Val
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num x => .num x
  | .str s => .str s
  | .fn n => .fn n
  | .date t => .date 0 t
  | .arr xs => .arr 0 (ofSs xs)
  | .obj kvs => .obj 0 (ofSkv kvs)
/-- The elements of an Array. (sec-springstep) -/
def ofSs : List Pkg21StdlibMotion07.Val → List Val
  | [] => []
  | v :: vs => ofS v :: ofSs vs
/-- The properties of an object. (sec-springstep) -/
def ofSkv : List (String × Pkg21StdlibMotion07.Val) → List (String × Val)
  | [] => []
  | (k, v) :: vs => (k, ofS v) :: ofSkv vs
end

/-! ### Code -/

/-- The host: ToNumber of the values for which it is not given, and the variable with the current time. (sec-frame-tasks) -/
structure Host where
  js : Pkg21StdlibMotion07.Js
  clock : Nat

/-- An exception that is not caught. -/
def orThrow (k : MV → Prog MV) : Except (Err MV) MV → Prog MV
  | .ok v => k v
  | .error x => .throw x

/-- Get(source) (sec-get), inside `untrack` if `u`. -/
def rd (u : Bool) (i : Nat) (k : MV → Prog MV) : Prog MV := .read u (.src i) (orThrow k)

/-- Set(source, value) (sec-set), inside `untrack` if `u`. -/
def asg (u : Bool) (i : Nat) (v : MV) (k : Prog MV) : Prog MV := .write u i v (orThrow fun _ => k)

/-- [[Value]] of a source, or the value of a plain variable: no read for a reaction. (sec-springframe, sec-tween-set step 5) -/
def peek (i : Nat) (k : MV → Prog MV) : Prog MV := rd true i k

/-- An assignment of a plain variable: no write for CheckMutation, and nothing depends on it. (sec-spring, sec-tween) -/
def poke (i : Nat) (v : MV) (k : Prog MV) : Prog MV := asg true i v k

/-- The current time. (sec-frame-tasks) -/
def MV.time : MV → Dbl
  | .js (.num t) => t
  | _ => .nan

/-- A TypeError. -/
def typeError : Err MV := .user (.js (.str "TypeError"))

/-- The steps that `set` of both classes have in common, for the values that it stores: the plain slots `early` before the first Set, Set of
    [[Target]], the plain slots `late`, and, if `now` , Set of [[Current]]. The plain slots are not observable between the two Sets.
    (sec-spring-set, sec-springupdate, sec-tween-set) -/
def setCode (u : Bool) (T : TRef) (early : Option MV) (v : Val) (now : Bool) (late : MV) : Prog MV :=
  let rest := asg u T.tgt (.js v) (poke T.priv late (if now then asg u T.cur (.js v) (.ret undef) else .ret undef))
  match early with
  | some e => poke T.priv e rest
  | none => rest

/-! ### Spring -/

/-- The state of the class from the contents of the cells. (sec-spring) -/
def springOf (w cur tgt k c p : MV) : SpringSt :=
  let w := match w with
    | .springSlots w => w
    | _ => { cur := .undef, tgt := .undef, k := .nan, c := .nan, p := .undef, last := .undef, lastTime := .nan, im := .nan, mom := .undef,
             task := none, deferred := none, tasks := [], proms := [], jobs := [] }
  { w with cur := toS cur.val, tgt := toS tgt.val, k := k.time, c := c.time, p := toS p.val }

/-- Reads the slots of a `Spring`, not as a reaction does. (sec-spring) -/
def loadSpring (S : SRef) (f : SpringSt → Prog MV) : Prog MV :=
  peek S.priv fun w => peek S.cur fun a => peek S.tgt fun b => peek S.k fun k => peek S.c fun c => peek S.p fun p =>
    f (springOf w a b k c p)

/-- The plain slots after the steps 2, 3.a and 4 to 6 of `set`, before the first Set. (sec-spring-set) -/
def earlySpring (w : SpringSt) (o : Pkg21StdlibMotion07.Arg) : SpringSt :=
  let ps := Pkg21StdlibMotion07.rejectPrev w
  if Pkg21StdlibMotion07.isInstant w o then { w with proms := ps, tasks := Pkg21StdlibMotion07.abortTask w, task := none }
  else { Pkg21StdlibMotion07.withMomentum w (o.get "preserveMomentum") with proms := ps ++ [.pending], deferred := some ps.length }

/-- `Spring.prototype.set(value, options)` (sec-spring-set), called inside `untrack` if `u`. The returned promise is not a value of this
    model: its state is in the plain slots. -/
def springSet (H : Host) (u : Bool) (S : SRef) (v : Val) (o : Pkg21StdlibMotion07.Arg) : Prog MV :=
  loadSpring S fun w => peek H.clock fun t =>
    setCode u S.toTRef (some (.springSlots (earlySpring w o))) v (Pkg21StdlibMotion07.isInstant w o)
      (.springSlots (Pkg21StdlibMotion07.set w t.time (toS v) o))

/-- `new Spring(value, options)` (sec-spring-constructor): CreateSource for each source. -/
def newSpring (v : Val) (o : Pkg21StdlibMotion07.Arg) (f : SRef → Prog MV) : Prog MV :=
  match Pkg21StdlibMotion07.construct (toS v) o with
  | none => .throw typeError
  | some w => .mkSrc (.js v) fun cur => .mkSrc (.js v) fun tgt => .mkSrc (.springSlots w) fun priv =>
      .mkSrc (.js (.num w.k)) fun k => .mkSrc (.js (.num w.c)) fun c => .mkSrc (.js (ofS w.p)) fun p => f ⟨⟨cur, tgt, priv⟩, k, c, p⟩

/-- The source of an accessor property. (sec-spring-accessors) -/
def SRef.slot (S : SRef) : Pkg21StdlibMotion07.Slot → Nat
  | .current => S.cur
  | .target => S.tgt
  | .stiffness => S.k
  | .damping => S.c
  | .precision => S.p

/-- The getter of an accessor property: Get of its source. (sec-spring-accessors) -/
def springGet (u : Bool) (S : SRef) (a : Pkg21StdlibMotion07.Slot) (k : MV → Prog MV) : Prog MV := rd u (S.slot a) k

/-- An assignment to an accessor property in strict mode code; `current` has no setter. (sec-spring-accessors) -/
def springAssign (H : Host) (u : Bool) (S : SRef) (a : Pkg21StdlibMotion07.Slot) (v : Val) : Prog MV :=
  match a with
  | .current => .throw typeError
  | .target => springSet H u S v .undef
  | .stiffness => asg u S.k (.js (.num (Pkg21StdlibMotion07.clamp (H.js.num (toS v)) (litD 0 0) (litD 1 0)))) (.ret undef)
  | .damping => asg u S.c (.js (.num (Pkg21StdlibMotion07.clamp (H.js.num (toS v)) (litD 0 0) (litD 1 0)))) (.ret undef)
  | .precision => asg u S.p (.js v) (.ret undef)

/-- The value that a frame stores in [[Current]]: a spring that has settled on a Number or a Date object takes the target value itself.
    (sec-springstep step 1.h, lib.motion.spring.settle) -/
def nextCur (w : SpringSt) (tgt : Val) : Val :=
  match w.task, tgt with
  | none, .num x => .num x
  | none, .date i t => .date i t
  | _, _ => ofS w.cur

/-- The frame tasks of a `Spring` in an animation frame (sec-springframe, sec-runframetasks). -/
def springFrameP (H : Host) (S : SRef) (now : Dbl) : Prog MV :=
  loadSpring S fun w => peek S.tgt fun t =>
    if w.moving then
      let r := Pkg21StdlibMotion07.frame H.js w now
      match r.2 with
      | none => poke S.priv (.springSlots r.1) (asg false S.cur (.js (nextCur r.1 t.val)) (.ret undef))
      | some _ => poke S.priv (.springSlots r.1) (.throw (.user (.js (.str "Error"))))
    else .ret undef

/-! ### Tween -/

/-- The state of the class from the contents of the cells. (sec-tween) -/
def tweenOf (w cur tgt : MV) : TweenSt :=
  let w : TweenSt := match w with
    | .tweenSlots w => w
    | _ => Pkg21StdlibMotion09.construct .undef []
  { w with obj := { w.obj with cur := cur.val, tgt := tgt.val } }

/-- Reads the slots of a `Tween`, not as a reaction does. (sec-tween) -/
def loadTween (T : TRef) (f : TweenSt → Prog MV) : Prog MV :=
  peek T.priv fun w => peek T.cur fun a => peek T.tgt fun b => f (tweenOf w a b)

/-- `Tween.prototype.set(value, options)` (sec-tween-set), called inside `untrack` if `u`. -/
def tweenSet (H : Host) (u : Bool) (T : TRef) (v : Val) (o : Pkg21StdlibMotion09.Props) : Prog MV :=
  loadTween T fun w => peek H.clock fun t =>
    setCode u T none v (Pkg21StdlibMotion09.immediate (Pkg21StdlibMotion09.merge w.obj.defaults o) w.obj.cur)
      (.tweenSlots (Pkg21StdlibMotion09.set w t.time v o))

/-- `new Tween(value, options)` (sec-tween-constructor): CreateSource for each source. -/
def newTween (v : Val) (o : Pkg21StdlibMotion09.Props) (f : TRef → Prog MV) : Prog MV :=
  .mkSrc (.js v) fun cur => .mkSrc (.js v) fun tgt => .mkSrc (.tweenSlots (Pkg21StdlibMotion09.construct v o)) fun priv => f ⟨cur, tgt, priv⟩

/-- The source of an accessor property. (sec-tween-accessors) -/
def TRef.slot (T : TRef) : Pkg21StdlibMotion09.Slot → Nat
  | .current => T.cur
  | .target => T.tgt

/-- The getter of an accessor property: Get of its source. (sec-tween-accessors) -/
def tweenGet (u : Bool) (T : TRef) (a : Pkg21StdlibMotion09.Slot) (k : MV → Prog MV) : Prog MV := rd u (T.slot a) k

/-- An assignment to an accessor property in strict mode code; `current` has no setter. (sec-tween-accessors) -/
def tweenAssign (H : Host) (u : Bool) (T : TRef) (a : Pkg21StdlibMotion09.Slot) (v : Val) : Prog MV :=
  match a with
  | .current => .throw typeError
  | .target => tweenSet H u T v []

/-- Whether the frame task `i` performs a Set of [[Current]] in a frame at the time `now`: it is active, and its start time has come.
    (sec-tween-set steps 8.a, 8.d and 8.e) -/
def moves (w : TweenSt) (now : Dbl) (i : Nat) : Bool :=
  match w.tasks[i]? with
  | some t => t.active && !now.lt t.cb.start
  | none => false

/-- The frame tasks `is` of a `Tween` in an animation frame, in order (sec-tween-set step 8, sec-runframetasks). -/
def tweenTasks (T : TRef) (now : Dbl) : List Nat → Prog MV
  | [] => .ret undef
  | i :: is => loadTween T fun w =>
    match Pkg21StdlibMotion09.runTask Pkg21StdlibMotion09.callback now w i with
    | none => .throw (.user (.js (.str "Error")))
    | some w' => poke T.priv (.tweenSlots w')
        (if moves w now i then asg false T.cur (.js w'.obj.cur) (tweenTasks T now is) else tweenTasks T now is)

/-- All frame tasks of a `Tween`, in creation order. (sec-runframetasks) -/
def tweenFrameP (T : TRef) (now : Dbl) : Prog MV := loadTween T fun w => tweenTasks T now (List.range w.tasks.length)

/-! ### `Spring.of` and `Tween.of` -/

/-- The function of the effect that `Spring.of(fn)` creates (sec-spring-of step 3). -/
def springOfFn (H : Host) (fn : Prog MV) (S : SRef) : Prog MV := fn.bind fun v => springSet H false S v.val .undef

/-- `Spring.of(fn, options)` (sec-spring-of); `f` is what follows with the returned object. -/
def springOfP (H : Host) (fn : Prog MV) (o : Pkg21StdlibMotion07.Arg) (f : SRef → Prog MV) : Prog MV :=
  fn.bind fun v => newSpring v.val o fun S => .mkEff .render (springOfFn H fn S) fun r =>
    match r with
    | .ok _ => f S
    | .error x => .throw x

/-- The function of the effect that `Tween.of(fn)` creates (sec-tween-of step 3). -/
def tweenOfFn (H : Host) (fn : Prog MV) (T : TRef) : Prog MV := fn.bind fun v => tweenSet H false T v.val []

/-- `Tween.of(fn, options)` (sec-tween-of). -/
def tweenOfP (H : Host) (fn : Prog MV) (o : Pkg21StdlibMotion09.Props) (f : TRef → Prog MV) : Prog MV :=
  fn.bind fun v => newTween v.val o fun T => .mkEff .render (tweenOfFn H fn T) fun r =>
    match r with
    | .ok _ => f T
    | .error x => .throw x

/-! ### Template expressions -/

/-- Reads sources with Get, in order. -/
def readAll (u : Bool) : List Nat → (List MV → Prog MV) → Prog MV
  | [], f => f []
  | i :: is, f => rd u i fun v => readAll u is fun vs => f (v :: vs)

/-- How a component evaluates a template expression (sec-legacy-template-expressions): in runes mode and in an unmarked legacy component the
    signals read are its dependencies; in a marked legacy component the expression is evaluated inside `untrack`, and a variable
    that is neither state nor a prop, such as the one with a `Spring`, is no static dependency. -/
inductive Mode where
  | runes
  | legacy (marked : Bool)
deriving DecidableEq, Repr

/-- Whether the reads of a template expression are tracked. (sec-legacy-template-expressions) -/
def Mode.tracked : Mode → Bool
  | .runes => true
  | .legacy marked => !marked

/-- The function of the effect of an expression tag (sec-legacy-template-expressions, reactivity.set.effects-may-write): it evaluates an
    expression whose value is a function `f` of the sources `is`, and writes the text of the node (`say`). -/
def tagFn (m : Mode) (is : List Nat) (f : List MV → MV) : Prog MV := readAll (!m.tracked) is fun vs => .say (f vs) (.ret undef)

/-- The text of the node of the effect `c`: what its last run wrote. -/
def textStep (c : Nat) (s : Option MV × Bool) : Ev MV → Option MV × Bool
  | .start _ (.eff e) => if e = c then (s.1, true) else (s.1, false)
  | .start _ (.der _) => (s.1, false)
  | .say v => if s.2 then (some v, false) else s
  | .fail _ => (s.1, false)
  | _ => s

/-- The text of the node of the effect `c` after the events of a log. -/
def textOf (c : Nat) (log : List (Ev MV)) : Option MV := (log.foldl (textStep c) (none, false)).1

/-! ### Programs -/

/-- An object with frame tasks. (sec-frame-tasks) -/
inductive Obj where
  | spring (S : SRef)
  | tween (T : TRef)
deriving Repr

/-- The callbacks of an animation frame at the time `now`: the frame tasks of the objects, in the order in which the list has them; the order is
    implementation-defined (Annex E). (sec-runframetasks) -/
def frameP (H : Host) (now : Dbl) : List Obj → Prog MV
  | [] => .ret undef
  | .spring S :: os => (springFrameP H S now).bind fun _ => frameP H now os
  | .tween T :: os => (tweenFrameP T now).bind fun _ => frameP H now os

/-- What happens to a page: code outside every reaction (a component script with its template, an event handler), a flush, an animation frame,
    or the destruction of an effect (sec-destroyeffect), such as the unmounting of a component. -/
inductive Act where
  | code (p : Prog MV)
  | flush
  | frame (now : Dbl) (os : List Obj)
  | destroy (e : Nat)

/-- One action, with `n` free resources of the host. The callbacks of a frame run outside every reaction (sec-runframetasks). -/
def act (H : Host) (n : Nat) (st : St MV) : Act → St MV
  | .code p => step cfg n (.handler p) st
  | .flush => step cfg n .flush st
  | .frame now os => step cfg n (.handler (poke H.clock (.js (.num now)) (frameP H now os))) st
  | .destroy e => kill true e st

/-- The state after a list of actions. -/
def acts (H : Host) (n : Nat) (as : List Act) (st : St MV) : St MV := as.foldl (act H n) st

/-- The states that programs reach, between two actions. -/
inductive Reach (H : Host) : St MV → Prop
  | init : Reach H (init cfg)
  | act {st : St MV} (h : Reach H st) (n : Nat) (x : Act) : Reach H (act H n st x)

end Pkg21StdlibMotion12
end SvelteStdlib
