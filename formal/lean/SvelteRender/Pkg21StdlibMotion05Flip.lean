/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-05 (sec-animate-flip): `flip` of
  src/animate/index.js of svelte 5.59.2 as a term of Pkg21StdlibMotion03.lean, and what the clause
  says about it.

  tools/lean-packages/21-stdlib-motion-05.js parses the file of the reference and fails if `flipFn` is
  not the parsed function, with these normalizations: `node.clientWidth`, `node.clientHeight`,
  `get_zoom(node)` and `style.transformOrigin.split(' ')` are variables, which `flipEnv` binds; the
  constants in the body of `css`, each used once, are replaced by their initializers; `cubicOut` is
  the function `cubic_out` (own_easing: the same function); and the call of the default of `duration`,
  `(d) => Math.sqrt(d) * 120`, is replaced by its body.
-/
import SvelteRender.Pkg21StdlibMotion05

namespace SvelteRender
namespace Pkg21StdlibMotion05

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03

/-! ### The host -/

/-- What `flip` asks of the host besides the answers of `World` (sec-animate-flip, sec-effectivezoom):
    `clientWidth` and `clientHeight` of an element, its property `currentCSSZoom` (`none` if it has no such
    property), and its parent element. The ancestors of an element are finitely many (DOM). -/
structure Page where
  world : World
  client : Nat → String → Dbl
  currentZoom : Nat → Option Val
  parent : Nat → Option Nat
  depth : Nat → Nat
  up : ∀ n p, parent n = some p → depth p < depth n

/-- The loop of `get_zoom`: `while (current !== null)`. (sec-effectivezoom, step 4) -/
def zoomLoop (J : Js) (P : Page) (current : Option Nat) (zoom : Dbl) : Dbl :=
  match current with
  | none => zoom
  | some n => zoomLoop J P (P.parent n) (zoom.mul (J.toNumber (P.world.style n "zoom")))
termination_by current.elim 0 fun n => P.depth n + 1
decreasing_by
  cases h : P.parent n with
  | none => simp
  | some p => simpa using P.up n p h

/-- `get_zoom(element)`. (sec-effectivezoom) -/
def getZoom (J : Js) (P : Page) (n : Nat) : Val :=
  match P.currentZoom n with
  | some z => z
  | none => .num (zoomLoop J P (some n) (.num 1))

/-! ### The source -/

/-- flip (sec-animate-flip). -/
def flipFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.fn "flip_duration")), ("easing", (.fn "cubic_out"))],
    body := (.let_ "style" (.computedStyle (.var "node"))
  (.let_ "transform" (.cond (.seq (.mem (.var "style") "transform") (.str "none")) (.str "") (.mem (.var "style") "transform"))
  (.let_ "ox" (.parseFloat (.item (.var "style.transformOrigin.split(' ')") 0))
  (.let_ "oy" (.parseFloat (.item (.var "style.transformOrigin.split(' ')") 1))
  (.set "ox" (.div (.var "ox") (.var "node.clientWidth"))
  (.set "oy" (.div (.var "oy") (.var "node.clientHeight"))
  (.let_ "zoom" (.var "get_zoom(node)")
  (.let_ "sx" (.div (.div (.var "node.clientWidth") (.mem (.var "to") "width")) (.var "zoom"))
  (.let_ "sy" (.div (.div (.var "node.clientHeight") (.mem (.var "to") "height")) (.var "zoom"))
  (.let_ "fx" (.add (.mem (.var "from") "left") (.mul (.mem (.var "from") "width") (.var "ox")))
  (.let_ "fy" (.add (.mem (.var "from") "top") (.mul (.mem (.var "from") "height") (.var "oy")))
  (.let_ "tx" (.add (.mem (.var "to") "left") (.mul (.mem (.var "to") "width") (.var "ox")))
  (.let_ "ty" (.add (.mem (.var "to") "top") (.mul (.mem (.var "to") "height") (.var "oy")))
  (.let_ "dx" (.mul (.sub (.var "fx") (.var "tx")) (.var "sx"))
  (.let_ "dy" (.mul (.sub (.var "fy") (.var "ty")) (.var "sy"))
  (.let_ "dsx" (.div (.mem (.var "from") "width") (.mem (.var "to") "width"))
  (.let_ "dsy" (.div (.mem (.var "from") "height") (.mem (.var "to") "height"))
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.cond (.seq (.var "duration") (.fn "flip_duration")) (.mul (.sqrt (.sqrt (.add (.mul (.var "dx") (.var "dx")) (.mul (.var "dy") (.var "dy"))))) (.lit 120 0)) (.cond (.isFn (.var "duration")) (.call (.var "duration") (.sqrt (.add (.mul (.var "dx") (.var "dx")) (.mul (.var "dy") (.var "dy"))))) (.var "duration")))),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["t", "u"] (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.str "transform: ") (.var "transform")) (.str " translate(")) (.mul (.var "u") (.var "dx"))) (.str "px, ")) (.mul (.var "u") (.var "dy"))) (.str "px) scale(")) (.add (.var "t") (.mul (.var "u") (.var "dsx")))) (.str ", ")) (.add (.var "t") (.mul (.var "u") (.var "dsy")))) (.str ");")))])))))))))))))))))) }

/-- The variables of a call: the parameters `node`, `from`, `to`, and what the source reads from the host.
    (sec-animate-flip) -/
def flipEnv (J : Js) (P : Page) (n fr to : Nat) : Env :=
  [("node", .node n), ("from", .rect fr), ("to", .rect to),
   ("node.clientWidth", .num (P.client n "clientWidth")), ("node.clientHeight", .num (P.client n "clientHeight")),
   ("get_zoom(node)", getZoom J P n),
   ("style.transformOrigin.split(' ')", .strs ((P.world.style n "transformOrigin").splitOn " "))]

/-- A call `flip(node, { from, to }, params)`, for two rectangles of the world. The parameter is
    `params = {}`, so `undefined` is an empty object, and `null` throws (`none`). (sec-animate-flip) -/
def flip (J : Js) (P : Page) (n fr to : Nat) : Arg → Option Config
  | .undef => callFn J P.world flipFn (flipEnv J P n fr to) fun _ => .undef
  | .obj g => callFn J P.world flipFn (flipEnv J P n fr to) g
  | .null => none

/-- The events of such a call; the reads of the computed zooms by `get_zoom` are not among them.
    (lib.animate.flip.duration) -/
def flipEvs (J : Js) (P : Page) (n fr to : Nat) (a : Arg) : List Ev :=
  callEvs J P.world flipFn (flipEnv J P n fr to) a.get

/-! ### The clause -/

/-- The ancestors of an element, itself first: `current.parentElement` until it is null.
    (sec-effectivezoom, steps 3 and 4) -/
inductive Ancestors (P : Page) : Nat → List Nat → Prop
  | root {n} : P.parent n = none → Ancestors P n [n]
  | step {n p l} : P.parent n = some p → Ancestors P p l → Ancestors P n (n :: l)

/-- The product of the computed zooms of elements, from the first. (sec-effectivezoom, step 4.a) -/
def zoomProduct (J : Js) (P : Page) (l : List Nat) : Dbl :=
  l.foldl (fun z m => z.mul (J.toNumber (P.world.style m "zoom"))) (.num 1)

/-- EffectiveZoom (sec-effectivezoom): the value of `currentCSSZoom` if the element has that property,
    and otherwise the product over the element and all its ancestors. (lib.animate.flip.zoom) -/
inductive EffectiveZoom (J : Js) (P : Page) (n : Nat) : Val → Prop
  | current {z} : P.currentZoom n = some z → EffectiveZoom J P n z
  | computed {l} : P.currentZoom n = none → Ancestors P n l → EffectiveZoom J P n (.num (zoomProduct J P l))

/-- An arithmetic: the formulas of steps 4 to 10 are read in the Numbers (`dblA`), as
    sec-stdlib-motion-conventions says, and in a field (`fieldA`), where they have their geometric
    meaning. (sec-animate-flip) -/
structure Arith (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α

/-- The arithmetic of Number values. (sec-stdlib-motion-conventions) -/
def dblA : Arith Dbl := ⟨Dbl.add, Dbl.sub, Dbl.mul, Dbl.div⟩

/-- The exact arithmetic. (sec-animate-flip) -/
def fieldA (F : Type) [Lean.Grind.Field F] : Arith F := ⟨(· + ·), (· - ·), (· * ·), (· / ·)⟩

/-- The numbers that `flip` starts from: the two rectangles, the transform origin in pixels, the
    client size, and the effective zoom. (sec-animate-flip) -/
structure Nums (α : Type) where
  fl : α
  ft : α
  fw : α
  fh : α
  tl : α
  tt : α
  tw : α
  th : α
  ox : α
  oy : α
  cw : α
  ch : α
  zoom : α

/-- One axis of the numbers: start and size in both rectangles, origin, client size, zoom.
    (sec-animate-flip) -/
structure Axis (α : Type) where
  f : α
  fs : α
  t : α
  ts : α
  o : α
  c : α
  zoom : α

/-- The horizontal axis. (sec-animate-flip) -/
def Nums.x {α : Type} (v : Nums α) : Axis α := ⟨v.fl, v.fw, v.tl, v.tw, v.ox, v.cw, v.zoom⟩
/-- The vertical axis. (sec-animate-flip) -/
def Nums.y {α : Type} (v : Nums α) : Axis α := ⟨v.ft, v.fh, v.tt, v.th, v.oy, v.ch, v.zoom⟩

/-- The position of the transform origin in the `from` rectangle: fx or fy. (sec-animate-flip, steps 4 and 7) -/
def Axis.originFrom {α : Type} (A : Arith α) (a : Axis α) : α := A.add a.f (A.mul a.fs (A.div a.o a.c))
/-- The position of the transform origin in the `to` rectangle: tx or ty. (sec-animate-flip, steps 4 and 8) -/
def Axis.originTo {α : Type} (A : Arith α) (a : Axis α) : α := A.add a.t (A.mul a.ts (A.div a.o a.c))
/-- The offset dx or dy. (sec-animate-flip, steps 6 and 9; lib.animate.flip.translate) -/
def Axis.offset {α : Type} (A : Arith α) (a : Axis α) : α :=
  A.mul (A.sub (a.originFrom A) (a.originTo A)) (A.div (A.div a.c a.ts) a.zoom)
/-- The relative scale dsx or dsy. (sec-animate-flip, step 10; lib.animate.flip.scale) -/
def Axis.ratio {α : Type} (A : Arith α) (a : Axis α) : α := A.div a.fs a.ts

/-- ParseFloat of a space-separated component of a text; NaN if there is none.
    (sec-animate-flip, step 3) -/
def originPart (s : String) (i : Nat) : Dbl :=
  match (s.splitOn " ")[i]? with
  | some x => parseFloat x.toList
  | none => .nan

/-- The numbers of a call, for an effective zoom `z`. (sec-animate-flip) -/
def numsOf (J : Js) (P : Page) (n fr to : Nat) (z : Val) : Nums Dbl where
  fl := P.world.rect fr "left"
  ft := P.world.rect fr "top"
  fw := P.world.rect fr "width"
  fh := P.world.rect fr "height"
  tl := P.world.rect to "left"
  tt := P.world.rect to "top"
  tw := P.world.rect to "width"
  th := P.world.rect to "height"
  ox := originPart (P.world.style n "transformOrigin") 0
  oy := originPart (P.world.style n "transformOrigin") 1
  cw := P.client n "clientWidth"
  ch := P.client n "clientHeight"
  zoom := toNum J z

/-- A `transform` declaration with a base transform, a translation in pixels and a scale.
    (sec-animate-flip, step 12) -/
def transformDecl (base : String) (x y sx sy : Dbl) : Decl :=
  ("transform", [.base base, .text "translate(", .num x, .text "px", .comma, .num y, .text "px) scale(", .num sx, .comma, .num sy, .text ")"])

/-- The declarations of step 12 at (*t*, *u*). (lib.animate.flip.css) -/
def flipDecls (P : Page) (n : Nat) (v : Nums Dbl) (t u : Dbl) : List Decl :=
  [transformDecl (baseOf (P.world.style n "transform")) (u.mul (v.x.offset dblA)) (u.mul (v.y.offset dblA))
    (t.add (u.mul (v.x.ratio dblA))) (t.add (u.mul (v.y.ratio dblA)))]

end Pkg21StdlibMotion05
end SvelteRender
