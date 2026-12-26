/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-05 (sec-transition-crossfade): `crossfade`,
  with the functions `send` and `receive`, their maps, and the deferred configurations.

  - `Ev`, `Ex.evs`, `Bl.evs`: what an evaluation of the terms of Pkg21StdlibMotion03.lean asks of the
    host and which functions of the user it calls, in order. The value of an expression does not say
    whether the layout was read; its events do.
  - `Obj`: an object of the user with its prototype chain; Get, for-in, object rest.
  - `Prog`, `runProg`: the statements of the function `transition` inside `crossfade`, evaluated on the
    two maps (`Motion.XState`), and `makeTerm`, `pairTerm`: the source as a term.
    tools/lean-packages/21-stdlib-motion-05.js fails if they are not the parsed source.

  The configuration of a counterpart is `crossfadeConfiguration` of Pkg21StdlibMotion03Source.lean.
-/
import SvelteRender.MotionLib
import SvelteRender.Pkg21StdlibMotion03Proofs

namespace SvelteRender
namespace Pkg21StdlibMotion05

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03

/-! ### Events -/

/-- What a call does that the page or the user can observe: a read of the bounding rectangle of an
    element, of its computed style, of its path length, and a call of a function with its arguments.
    (lib.transition.crossfade.pair, lib.transition.crossfade.params, lib.animate.flip.duration) -/
inductive Ev where
  | rect (n : Nat)
  | style (n : Nat)
  | length (n : Nat)
  | call (f : Val) (args : List Val)
deriving DecidableEq, Repr

/-- The event for an operation of the host on an element. (sec-crossfadeconfiguration) -/
def onNode (e : Nat → Ev) : Val → List Ev
  | .node n => [e n]
  | _ => []

/-- The events of the evaluation of an expression, in order (operands from left to right, one branch
    of a conditional expression). (sec-crossfadeconfiguration, sec-animate-flip) -/
def evs (J : Js) (W : World) : Ex → Env → List Ev
  | .computedStyle a, s => evs J W a s ++ onNode .style (a.eval J W s)
  | .boundingRect a, s => evs J W a s ++ onNode .rect (a.eval J W s)
  | .totalLength a, s => evs J W a s ++ onNode .length (a.eval J W s)
  | .call f a, s => evs J W f s ++ evs J W a s ++ [.call (f.eval J W s) [a.eval J W s]]
  | .cond c a b, s => evs J W c s ++ if toBool (c.eval J W s) then evs J W a s else evs J W b s
  | .mapS x e a, s => evs J W a s ++ match a.eval J W s with
    | .strs l => l.flatMap fun y => evs J W e ((x, .str y) :: s)
    | _ => []
  | .mem a _, s => evs J W a s
  | .item a _, s => evs J W a s
  | .slice1 a, s => evs J W a s
  | .upper a, s => evs J W a s
  | .plus a, s => evs J W a s
  | .sqrt a, s => evs J W a s
  | .parseFloat a, s => evs J W a s
  | .parseInt a, s => evs J W a s
  | .isFn a, s => evs J W a s
  | .memAt a b, s => evs J W a s ++ evs J W b s
  | .add a b, s => evs J W a s ++ evs J W b s
  | .sub a b, s => evs J W a s ++ evs J W b s
  | .mul a b, s => evs J W a s ++ evs J W b s
  | .div a b, s => evs J W a s ++ evs J W b s
  | .min a b, s => evs J W a s ++ evs J W b s
  | .seq a b, s => evs J W a s ++ evs J W b s
  | .sne a b, s => evs J W a s ++ evs J W b s
  | .cat a b, s => evs J W a s ++ evs J W b s
  | .dim p v t, s => evs J W p s ++ evs J W v s ++ evs J W t s
  | .lit _ _, _ => []
  | .str _, _ => []
  | .strs _, _ => []
  | .undef, _ => []
  | .var _, _ => []
  | .fn _, _ => []

/-- The events of the execution of a body, along `exec`; the body of an arrow function is not
    evaluated. (sec-crossfadeconfiguration, sec-animate-flip) -/
def bodyEvs (J : Js) (W : World) : Bl → Env → List Ev
  | .done, _ => []
  | .let_ x e k, s => evs J W e s ++ bodyEvs J W k ((x, e.eval J W s) :: s)
  | .split x y e k, s =>
    let r := splitCssUnit (e.eval J W s)
    evs J W e s ++ bodyEvs J W k ((y, .str r.2) :: (x, r.1) :: s)
  | .set x e k, s => evs J W e s ++ bodyEvs J W k ((x, e.eval J W s) :: s)
  | .ifs c a b k, s =>
    evs J W c s ++ (if toBool (c.eval J W s) then bodyEvs J W a s else bodyEvs J W b s) ++
      match (if toBool (c.eval J W s) then exec J W a s else exec J W b s) with
      | (_, some _) => []
      | (s', none) => bodyEvs J W k s'
  | .warnDisplay k, s => bodyEvs J W k s
  | .ret ps, s => ps.flatMap fun p => match p.2 with | .ex e => evs J W e s | .arrow _ _ => []

/-- The events of a call whose parameters object is read by `g`, along `callFn`. The defaults of the
    parameters are literals and functions, whose evaluation has no events.
    (sec-crossfadeconfiguration, sec-animate-flip) -/
def callEvs (J : Js) (W : World) (f : Fn) (s : Env) (g : String → Val) : List Ev :=
  bodyEvs J W f.body (bindParams J W g f.params s)

/-! ### Objects -/

/-- A property: its name, its value, and whether it is enumerable. (lib.transition.crossfade.params) -/
structure Prp where
  name : String
  val : Val
  enum : Bool
deriving DecidableEq, Repr

/-- An object as the own properties of the object, of its prototype, of the prototype of that, and
    so on. (lib.transition.crossfade.params) -/
abbrev Obj := List (List Prp)

/-- The property that a name denotes: the own one, or the one of the nearest prototype that has it,
    enumerable or not. (lib.transition.crossfade.params) -/
def Obj.find (o : Obj) (k : String) : Option Prp := o.flatten.find? fun p => p.name = k

/-- Get. (sec-transition-crossfade, step 1) -/
def Obj.get (o : Obj) (k : String) : Val :=
  match o.find k with
  | some p => p.val
  | none => .undef

/-- The value of an enumerable property, own or inherited: one that for-in visits. A property that a
    nearer one that is not enumerable hides is not visited. (sec-crossfadeconfiguration, step 1) -/
def Obj.enumerable (o : Obj) (k : String) : Option Val :=
  match o.find k with
  | some p => if p.enum then some p.val else none
  | none => none

/-- The object without its prototypes. (sec-transition-crossfade, step 2) -/
def Obj.own (o : Obj) : Obj := [o.headD []]

/-- The walk of for-in (EnumerateObjectProperties of ECMA-262): `vis` are the names seen so far; a name
    that has been seen is skipped, also if its property was not enumerable. (sec-crossfadeconfiguration, step 1) -/
def walk : List String → List Prp → List (String × Val)
  | _, [] => []
  | vis, p :: r =>
    if p.name ∈ vis then walk vis r
    else if p.enum then (p.name, p.val) :: walk (p.name :: vis) r
    else walk (p.name :: vis) r

/-- `for (const k in o)`, with the values of the properties. (sec-crossfadeconfiguration, step 1) -/
def Obj.forIn (o : Obj) : List (String × Val) := walk [] o.flatten

/-- `const { fallback, ...defaults } = o`: the own enumerable properties except the names listed.
    (sec-transition-crossfade, step 2) -/
def Obj.rest (o : Obj) (names : List String) : List (String × Val) := o.own.forIn.filter fun p => !names.contains p.1

/-! ### The maps -/

/-- A key as a Map compares it (SameValueZero): the two zeros are one key, NaN is equal to itself.
    (sec-transition-crossfade, step 3) -/
def normKey : Val → Val
  | .num (.zero _) => .num (.zero false)
  | v => v

/-- The two maps, `to_send` and `to_receive`, from keys to nodes. (sec-transition-crossfade, step 3) -/
abbrev St := Motion.XState Val Nat

/-- A map of the state: `to_receive` for `true`, `to_send` for `false`. (sec-transition-crossfade) -/
def St.map (st : St) (which : Bool) : Val → Option Nat := if which then st.toReceive else st.toSend

/-- The state with the entry of a key set, or removed (`none`). (sec-makecrossfadetransition) -/
def St.put (st : St) (which : Bool) (k : Val) (v : Option Nat) : St :=
  if which then { st with toReceive := Motion.setK st.toReceive (normKey k) v }
  else { st with toSend := Motion.setK st.toSend (normKey k) v }

/-- The node that is recorded under a key. (sec-makecrossfadetransition) -/
def St.at (st : St) (which : Bool) (k : Val) : Option Nat := st.map which (normKey k)

/-- The maps when `crossfade` returns. (sec-transition-crossfade, step 3) -/
def St.empty : St := ⟨fun _ => none, fun _ => none⟩

/-! ### The function `transition(items, counterparts, intro)` -/

/-- The names of the two parameters that are maps. (sec-makecrossfadetransition) -/
inductive Pm where
  | items | counterparts
deriving DecidableEq, Repr

/-- The statements of the source (sec-makecrossfadetransition), each with what follows it. Every
    operation on a map has the key `params.key`, which is read when the operation runs. -/
inductive Prog where
  /-- the end of a block -/
  | done
  /-- `m.set(params.key, node)` -/
  | set (m : Pm) (k : Prog)
  /-- `m.delete(params.key)` -/
  | del (m : Pm) (k : Prog)
  /-- `const x = m.get(params.key)` -/
  | get (x : String) (m : Pm) (k : Prog)
  /-- `if (m.has(params.key)) { a }` -/
  | ifHas (m : Pm) (a k : Prog)
  /-- `return () => { a }` -/
  | thunk (a : Prog)
  /-- `return crossfade(x, node, params)` -/
  | config (x : String)
  /-- `return fallback && fallback(node, params, intro)` -/
  | fallback
deriving DecidableEq, Repr

/-- The arguments of a call of `transition` in the source: which maps are `items` and
    `counterparts` (`true`: `to_receive`), and `intro`. (sec-transition-crossfade, steps 4 and 5) -/
structure Trans where
  items : Bool
  counterparts : Bool
  intro : Bool
deriving DecidableEq, Repr

/-- The map of a parameter. (sec-makecrossfadetransition) -/
def Trans.side (t : Trans) : Pm → Bool
  | .items => t.items
  | .counterparts => t.counterparts

/-- The body of the function that `transition` returns, called with `node` and `params`.
    (sec-makecrossfadetransition) -/
def makeTerm : Prog :=
  .set .items (.thunk (.ifHas .counterparts (.get "other_node" .counterparts (.del .counterparts (.config "other_node")))
    (.del .items .fallback)))

/-- The Array that `crossfade` returns. (sec-transition-crossfade, step 6) -/
def pairTerm : List Trans := [⟨false, true, false⟩, ⟨true, false, true⟩]

/-- What `crossfade` captures from its argument: `fallback` and `defaults`. (sec-transition-crossfade) -/
structure Factory where
  fallback : Val
  defaults : List (String × Val)

/-- `crossfade({ fallback, ...defaults })`. (sec-transition-crossfade, steps 1 and 2) -/
def crossfade (arg : Obj) : Factory := ⟨arg.get "fallback", arg.rest ["fallback"]⟩

/-- A deferred configuration: a function of no parameters with what it captures, the parameters of
    `transition`, the element `node`, and the identity `params` of the parameters object.
    (sec-makecrossfadetransition, step 1.c) -/
structure Closure where
  t : Trans
  node : Nat
  params : Nat
  body : Prog
deriving DecidableEq, Repr

/-- The result of a call. (sec-makecrossfadetransition) -/
inductive Res where
  | deferred (c : Closure)
  | config (c : Config)
  | value (v : Val)
  | throws
deriving DecidableEq, Repr

/-- The execution of statements: the maps, the events, and the result if a `return` was reached. `H`
    are the objects of the user as they are now, by identity; `l` the constants. A falsy `fallback` is
    the result itself, and a truthy one is called; a call of what is not a function throws.
    (sec-makecrossfadetransition) -/
def runProg (J : Js) (W : World) (H : Nat → Obj) (C : Factory) (t : Trans) (n p : Nat) :
    Prog → List (String × Option Nat) → St → St × List Ev × Option Res
  | .done, _, st => (st, [], none)
  | .set m k, l, st => runProg J W H C t n p k l (st.put (t.side m) ((H p).get "key") (some n))
  | .del m k, l, st => runProg J W H C t n p k l (st.put (t.side m) ((H p).get "key") none)
  | .get x m k, l, st => runProg J W H C t n p k ((x, st.at (t.side m) ((H p).get "key")) :: l) st
  | .ifHas m a k, l, st =>
    if (st.at (t.side m) ((H p).get "key")).isSome then
      match runProg J W H C t n p a l st with
      | (st', e, none) => let r := runProg J W H C t n p k l st'; (r.1, e ++ r.2.1, r.2.2)
      | r => r
    else runProg J W H C t n p k l st
  | .thunk a, _, st => (st, [], some (.deferred ⟨t, n, p, a⟩))
  | .config x, l, st =>
    match l.lookup x with
    | some (some o) =>
      let ps := (H p).forIn
      (st, callEvs J W crossfadeFn [("node", .node n), ("from_node", .node o)] (getP (assign (assign [] C.defaults) ps)),
        match crossfadeConfiguration J W o n C.defaults ps with | some c => some (.config c) | none => some .throws)
    | _ => (st, [], some .throws)
  | .fallback, _, st =>
    if toBool C.fallback then
      if isFn J C.fallback then
        let args : List Val := [.node n, .obj p, .bool t.intro]
        (st, [.call C.fallback args], some (.value (callVal J C.fallback args)))
      else (st, [], some .throws)
    else (st, [], some (.value C.fallback))

/-- The function at a position of the returned Array: `send` for `false`, `receive` for `true`.
    (lib.transition.crossfade.pair) -/
def transOf (receive : Bool) : Option Trans := pairTerm[receive.toNat]?

/-- A call `send(node, params)` or `receive(node, params)`. (sec-makecrossfadetransition, steps 1.a to 1.c) -/
def callT (J : Js) (W : World) (H : Nat → Obj) (C : Factory) (receive : Bool) (n p : Nat) (st : St) :
    St × List Ev × Option Res :=
  match transOf receive with
  | some t => runProg J W H C t n p makeTerm [] st
  | none => (st, [], some .throws)

/-- A call of a deferred configuration. (sec-makecrossfadetransition, step 1.c) -/
def callDeferred (J : Js) (W : World) (H : Nat → Obj) (C : Factory) (c : Closure) (st : St) : St × List Ev × Option Res :=
  runProg J W H C c.t c.node c.params c.body [] st

/-! ### The declarations of CrossfadeConfiguration -/

/-- The numbers of steps 4 and 5 for a counterpart `other` and a node: dx, dy, dw, dh.
    (sec-crossfadeconfiguration) -/
def xDx (W : World) (other n : Nat) : Dbl := (W.rect other "left").sub (W.rect n "left")
/-- *dy*. (sec-crossfadeconfiguration, step 4) -/
def xDy (W : World) (other n : Nat) : Dbl := (W.rect other "top").sub (W.rect n "top")
/-- *dw*. (sec-crossfadeconfiguration, step 4) -/
def xDw (W : World) (other n : Nat) : Dbl := (W.rect other "width").div (W.rect n "width")
/-- *dh*. (sec-crossfadeconfiguration, step 4) -/
def xDh (W : World) (other n : Nat) : Dbl := (W.rect other "height").div (W.rect n "height")

/-- `Math.sqrt(dx * dx + dy * dy)`. (sec-crossfadeconfiguration, step 5; sec-animate-flip, step 11) -/
def hypot (J : Js) (dx dy : Dbl) : Dbl := J.math.sqrt ((dx.mul dx).add (dy.mul dy))

/-- The declarations of step 8. (lib.transition.crossfade.css) -/
def xDecls (J : Js) (W : World) (other n : Nat) (t u : Dbl) : List Decl :=
  [("opacity", [.num (t.mul (opacityOf J W n))]),
   ("transform-origin", [.text "top left"]),
   ("transform", [.base (baseOf (W.style n "transform")), .text "translate(", .num (u.mul (xDx W other n)), .text "px", .comma,
      .num (u.mul (xDy W other n)), .text "px) scale(", .num (t.add (((Dbl.num 1).sub t).mul (xDw W other n))), .comma,
      .num (t.add (((Dbl.num 1).sub t).mul (xDh W other n))), .text ")"])]

/-- The duration of a configuration, for the parameter `v`, the default for the distance `d`, and `d`:
    the default if the parameter is `undefined`, the result of a function called with `d`, and any other
    value as given. (lib.transition.crossfade.params, lib.animate.flip.duration) -/
def durationOf (J : Js) (v : Val) (dflt d : Dbl) : Val :=
  if v = .undef then .num dflt else if isFn J v then callVal J v [.num d] else v

end Pkg21StdlibMotion05
end SvelteRender
