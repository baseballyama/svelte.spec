/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03 (sec-svelte-transition): the part of
  ECMAScript in which src/transition/index.js of the reference implementation is written, as data
  with one evaluator.

  - `Val`: the values that occur, with elements, live computed style declarations and rectangles of
    the host, and opaque objects and functions of the user.
  - `World`: what the host answers at one moment: computed styles, rectangles, path lengths. A
    computed style declaration is live (CSSOM): a property read from it is answered by the world of the
    time of the read, so the time of a read matters.
  - `Js`: the operations that ECMA-262 or the user defines and that the theorems leave open.
  - `Ex`, `Bl`, `Fn`: expressions, function bodies, and functions with a destructured parameter.
  - `Config`: the returned object, as its list of properties; an arrow function is a closure.

  Numbers are those of SvelteStdlib/Pkg21StdlibMotion01 (IEEE 754 binary64 with NaN, infinities and
  signed zeros). The functions themselves are in Pkg21StdlibMotion03Source.lean.
-/
import SvelteStdlib.Pkg21StdlibMotion01Tables

namespace SvelteRender
namespace Pkg21StdlibMotion03

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl Host Module run litD toDbl)

/-! ### Values and the host -/

/-- A value (sec-transition-common). `node`: an element; `decl`: the live declaration that
    `getComputedStyle` returns for an element; `rect`: the result of `getBoundingClientRect` of an
    element; `strs`: an Array of Strings; `own`: a function of the module that is not exported (an easing
    default); `obj`: any other object or function, given by the user. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (d : Dbl)
  | str (s : String)
  | strs (l : List String)
  | node (n : Nat)
  | decl (n : Nat)
  | rect (n : Nat)
  | own (f : String)
  | obj (i : Nat)
deriving DecidableEq, Repr

/-- The answers of the host at one moment (sec-stdlib-motion-conventions, "Computed styles"): the
    computed value of a property of an element, a field of its bounding rectangle, and
    `getTotalLength()`. -/
structure World where
  style : Nat → String → String
  rect : Nat → String → Dbl
  length : Nat → Dbl

/-- The parameters of the model for ECMA-262 and for the user's code (sec-stdlib-motion-conventions):
    `Math` and `**`, StringToNumber, Number::toString, `parseInt`, and for an object of the user whether
    it is a function, what a call returns, and its conversions. -/
structure Js where
  math : Host
  toNumber : String → Dbl
  toStr : Dbl → String
  parseInt : String → Dbl
  isFn : Nat → Bool
  call : Nat → List Val → Val
  objNum : Nat → Dbl
  objStr : Nat → String

/-- The functions of the module that are used as defaults of `easing`, and the default `duration` of
    `crossfade` (sec-transition-fade, sec-crossfadeconfiguration), in the language of the easing functions. The
    parameter is called `t`. -/
def ownFns : Module
  | "linear" => some [.ret (.var "t")]
  | "cubic_out" => some [.let_ "f" (.sub (.var "t") (.lit 1 0)),
      .ret (.add (.mul (.mul (.var "f") (.var "f")) (.var "f")) (.lit 1 0))]
  | "cubic_in_out" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.mul (.mul (.lit 4 0) (.var "t")) (.var "t")) (.var "t")),
      .ret (.add (.mul (.lit 5 1) (.pow (.sub (.mul (.lit 2 0) (.var "t")) (.lit 2 0)) (.lit 3 0))) (.lit 1 0))]
  | "crossfade_duration" => some [.ret (.mul (.math .sqrt (.var "t")) (.lit 30 0))]
  | _ => none

/-- ToNumber. An object of the user is converted by `Js.objNum`; the other objects do not occur as
    numbers. (sec-stdlib-motion-conventions) -/
def toNum (J : Js) : Val → Dbl
  | .null => .zero false
  | .bool b => if b then .num 1 else .zero false
  | .num d => d
  | .str s => J.toNumber s
  | .obj i => J.objNum i
  | _ => .nan

/-- ToString, as in a template literal (sec-stdlib-motion-conventions, "Number formatting"). -/
def toStr (J : Js) : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num d => J.toStr d
  | .str s => s
  | .strs l => ",".intercalate l
  | .obj i => J.objStr i
  | _ => "[object Object]"

/-- ToBoolean. (sec-svelte-transition) -/
def toBool : Val → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num d => !(d == .nan || d == .zero false || d == .zero true)
  | .str s => s != ""
  | _ => true

/-- `===`. (sec-svelte-transition) -/
def seqV : Val → Val → Bool
  | .num a, .num b => a.seq b
  | a, b => decide (a = b)

/-- `typeof v === 'function'`. (lib.transition.draw.duration) -/
def isFn (J : Js) : Val → Bool
  | .own _ => true
  | .obj i => J.isFn i
  | _ => false

/-- A call of a value: a function of the module or of the user. (sec-transition-common) -/
def callVal (J : Js) (f : Val) (args : List Val) : Val :=
  match f with
  | .own f => .num (run J.math ownFns f (toNum J (args.headD .undef)))
  | .obj i => J.call i args
  | _ => .undef

/-! ### `split_css_unit` and `css_dimension` -/

/-- White space of ECMA-262: WhiteSpace and LineTerminator, the class `\s` (sec-splitcssunit). -/
def isWs (c : Char) : Bool :=
  [0x9, 0xA, 0xB, 0xC, 0xD, 0x20, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF].contains c.toNat ||
    (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A)

/-- A decimal digit, the class `\d` (sec-splitcssunit). -/
def isDig (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The character classes of the regular expression (sec-splitcssunit). -/
inductive Cls where
  | ws | minus | digitDot | nonWs
deriving DecidableEq, Repr

/-- Whether a character is in the class (sec-splitcssunit). -/
def Cls.has : Cls → Char → Bool
  | .ws, c => isWs c
  | .minus, c => c == '-'
  | .digitDot, c => isDig c || c == '.'
  | .nonWs, c => !isWs c

/-- The greedy quantifiers (sec-splitcssunit). -/
inductive Quant where
  | star | plus | opt
deriving DecidableEq, Repr

/-- RepeatMatcher of ECMA-262 for a greedy `*` on a class: one more character first, and if the rest
    of the pattern (`k`) then fails, the characters `acc` read so far. (sec-splitcssunit) -/
def star (p : Char → Bool) (k : List Char → List Char → Option (List (List Char))) :
    List Char → List Char → Option (List (List Char))
  | acc, [] => k acc []
  | acc, c :: cs => if p c then (star p k (acc ++ [c]) cs).or (k acc (c :: cs)) else k acc (c :: cs)

/-- The match of a sequence of quantified classes with a whole text, with backtracking: the piece of
    each of them, or `none`. (sec-splitcssunit) -/
def matchAll : List (Quant × Cls) → List Char → Option (List (List Char))
  | [], cs => if cs.isEmpty then some [] else none
  | (.star, p) :: r, cs => star p.has (fun a rest => (matchAll r rest).map (a :: ·)) [] cs
  | (.plus, p) :: r, cs => match cs with
    | [] => none
    | c :: cs => if p.has c then star p.has (fun a rest => (matchAll r rest).map (a :: ·)) [c] cs else none
  | (.opt, p) :: r, cs => match cs with
    | [] => (matchAll r []).map ([] :: ·)
    | c :: cs => if p.has c then ((matchAll r cs).map ([c] :: ·)).or ((matchAll r (c :: cs)).map ([] :: ·))
      else (matchAll r (c :: cs)).map ([] :: ·)

/-- `/^\s*(-?[\d.]+)([^\s]*)\s*$/`; the first capture is the second and third piece, the second
    capture the fourth. (sec-splitcssunit) -/
def unitRe : List (Quant × Cls) :=
  [(.star, .ws), (.opt, .minus), (.plus, .digitDot), (.star, .nonWs), (.star, .ws)]

/-- The number of a sequence of decimal digits. (sec-splitcssunit) -/
def natOf (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- The exponent part at the start of a text, if there is one. (sec-splitcssunit) -/
def expPart : List Char → Int
  | c :: r => if c == 'e' || c == 'E' then
      match r with
      | '-' :: d => -(natOf (d.takeWhile isDig) : Int)
      | '+' :: d => natOf (d.takeWhile isDig)
      | d => natOf (d.takeWhile isDig)
    else 0
  | [] => 0

/-- The Number of a sign, the digits before and after the point, and an exponent.
    (sec-splitcssunit) -/
def decimal (neg : Bool) (ip fp : List Char) (e : Int) : Dbl :=
  let q : Rat := (natOf (ip ++ fp) : Rat) / 10 ^ fp.length * (10 : Rat) ^ e
  toDbl neg (if neg then -q else q)

/-- `parseFloat` of ECMA-262: the longest prefix, after white space, that is a StrDecimalLiteral.
    (sec-splitcssunit, sec-stdlib-motion-conventions) -/
def parseFloat (cs : List Char) : Dbl :=
  let cs := cs.dropWhile isWs
  let neg := cs.head? == some '-'
  let r := if neg || cs.head? == some '+' then cs.drop 1 else cs
  if "Infinity".toList.isPrefixOf r then .inf neg else
  let ip := r.takeWhile isDig
  let r1 := r.dropWhile isDig
  let fp := if r1.head? == some '.' then (r1.drop 1).takeWhile isDig else []
  let r2 := if r1.head? == some '.' then (r1.drop 1).dropWhile isDig else r1
  if ip.isEmpty && fp.isEmpty then .nan else decimal neg ip fp (expPart r2)

/-- SplitCssUnit (sec-splitcssunit), as `split_css_unit` of the reference computes it: the number,
    which is the value itself if it is not a String or does not match, and the unit. -/
def splitCssUnit (v : Val) : Val × String :=
  match v with
  | .str s => match matchAll unitRe s.toList with
    | some [_, m, d, u, _] => (.num (parseFloat (m ++ d)), if u.isEmpty then "px" else String.ofList u)
    | _ => (v, "px")
  | v => (v, "px")

/-- `css_dimension(property, value, t)` of the reference: a declaration in pixels, or nothing for
    NaN. (sec-transition-slide) -/
def cssDimension (J : Js) (p v t : Val) : Val :=
  if toNum J v = .nan then .str "" else .str (toStr J p ++ ": " ++ J.toStr ((toNum J t).mul (toNum J v)) ++ "px;")

/-! ### Expressions -/

/-- The expressions of the source (sec-svelte-transition). `cat` is one step of a template literal;
    `mapS x e a` is `a.map((x) => e)` on an Array of Strings. -/
inductive Ex where
  | lit (m p : Nat)
  | str (s : String)
  | strs (l : List String)
  | undef
  | var (x : String)
  | fn (f : String)
  | computedStyle (a : Ex)
  | boundingRect (a : Ex)
  | totalLength (a : Ex)
  | mem (a : Ex) (p : String)
  | memAt (a b : Ex)
  | item (a : Ex) (i : Nat)
  | slice1 (a : Ex)
  | upper (a : Ex)
  | mapS (x : String) (e a : Ex)
  | plus (a : Ex)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | min (a b : Ex)
  | sqrt (a : Ex)
  | parseFloat (a : Ex)
  | parseInt (a : Ex)
  | seq (a b : Ex)
  | sne (a b : Ex)
  | isFn (a : Ex)
  | cond (c a b : Ex)
  | cat (a b : Ex)
  | call (f a : Ex)
  | dim (p v t : Ex)
deriving DecidableEq, Repr

/-- The variables of a call, the newest first. (sec-svelte-transition) -/
abbrev Env := List (String × Val)

/-- The value of a variable. (sec-svelte-transition) -/
def Env.get : Env → String → Val
  | [], _ => .undef
  | (y, v) :: r, x => if y = x then v else Env.get r x

/-- A property of an object of the host; a computed style is read from the world of now
    (sec-stdlib-motion-conventions). -/
def member (W : World) : Val → String → Val
  | .decl n, p => .str (W.style n p)
  | .rect n, p => .num (W.rect n p)
  | _, _ => .undef

/-- An element of an Array of Strings, or a character of a String. (sec-transition-slide) -/
def itemOf : Val → Nat → Val
  | .strs l, i => match l[i]? with | some s => .str s | none => .undef
  | .str s, i => match s.toList[i]? with | some c => .str (String.singleton c) | none => .undef
  | _, _ => .undef

/-- `+` : concatenation if an operand is a String, otherwise Number::add. (sec-svelte-transition) -/
def plusV (J : Js) : Val → Val → Val
  | .str a, b => .str (a ++ toStr J b)
  | a, .str b => .str (toStr J a ++ b)
  | a, b => .num ((toNum J a).add (toNum J b))

/-- `Math.min` of two Numbers. (sec-transition-slide) -/
def minD (a b : Dbl) : Dbl :=
  if a = .nan ∨ b = .nan then .nan else if a.lt b then a else if b.lt a then b else if a.isNeg then a else b

/-- Evaluation of an expression in the world of now. (sec-svelte-transition) -/
def Ex.eval (J : Js) (W : World) : Ex → Env → Val
  | .lit m p, _ => .num (litD m p)
  | .str s, _ => .str s
  | .strs l, _ => .strs l
  | .undef, _ => .undef
  | .var x, s => s.get x
  | .fn f, _ => .own f
  | .computedStyle a, s => match a.eval J W s with | .node n => .decl n | _ => .undef
  | .boundingRect a, s => match a.eval J W s with | .node n => .rect n | _ => .undef
  | .totalLength a, s => match a.eval J W s with | .node n => .num (W.length n) | _ => .undef
  | .mem a p, s => member W (a.eval J W s) p
  | .memAt a b, s => member W (a.eval J W s) (toStr J (b.eval J W s))
  | .item a i, s => itemOf (a.eval J W s) i
  | .slice1 a, s => .str (String.ofList ((toStr J (a.eval J W s)).toList.drop 1))
  | .upper a, s => .str (String.ofList ((toStr J (a.eval J W s)).toList.map Char.toUpper))
  | .mapS x e a, s => match a.eval J W s with
    | .strs l => .strs (l.map fun y => toStr J (e.eval J W ((x, .str y) :: s)))
    | _ => .undef
  | .plus a, s => .num (toNum J (a.eval J W s))
  | .add a b, s => plusV J (a.eval J W s) (b.eval J W s)
  | .sub a b, s => .num ((toNum J (a.eval J W s)).sub (toNum J (b.eval J W s)))
  | .mul a b, s => .num ((toNum J (a.eval J W s)).mul (toNum J (b.eval J W s)))
  | .div a b, s => .num ((toNum J (a.eval J W s)).div (toNum J (b.eval J W s)))
  | .min a b, s => .num (minD (toNum J (a.eval J W s)) (toNum J (b.eval J W s)))
  | .sqrt a, s => .num (J.math.sqrt (toNum J (a.eval J W s)))
  | .parseFloat a, s => .num (Pkg21StdlibMotion03.parseFloat (toStr J (a.eval J W s)).toList)
  | .parseInt a, s => .num (J.parseInt (toStr J (a.eval J W s)))
  | .seq a b, s => .bool (seqV (a.eval J W s) (b.eval J W s))
  | .sne a b, s => .bool (!seqV (a.eval J W s) (b.eval J W s))
  | .isFn a, s => .bool (Pkg21StdlibMotion03.isFn J (a.eval J W s))
  | .cond c a b, s => if toBool (c.eval J W s) then a.eval J W s else b.eval J W s
  | .cat a b, s => .str (toStr J (a.eval J W s) ++ toStr J (b.eval J W s))
  | .call f a, s => callVal J (f.eval J W s) [a.eval J W s]
  | .dim p v t, s => cssDimension J (p.eval J W s) (v.eval J W s) (t.eval J W s)

/-! ### Bodies, functions and configurations -/

/-- The value of a property in an object literal: an expression, or an arrow function with its
    parameters and the returned expression. (sec-transition-configuration) -/
inductive Rhs where
  | ex (e : Ex)
  | arrow (ps : List String) (e : Ex)
deriving DecidableEq, Repr

/-- A function body, each statement with what follows it (sec-svelte-transition): `let_` a
    declaration, `split x y e` is `const [x, y] = split_css_unit(e)`, `set` an assignment, `ifs` an
    `if` statement, `warnDisplay` the statement of the runtime warning of `slide`
    (sec-transition-slide-warning), which has no effect on the result, and `ret` the returned object. -/
inductive Bl where
  | done
  | let_ (x : String) (e : Ex) (k : Bl)
  | split (x y : String) (e : Ex) (k : Bl)
  | set (x : String) (e : Ex) (k : Bl)
  | ifs (c : Ex) (a b k : Bl)
  | warnDisplay (k : Bl)
  | ret (ps : List (String × Rhs))
deriving DecidableEq, Repr

/-- A property value of the returned object: a value, or a closure with the variables that it
    captured. (sec-transition-configuration) -/
inductive PVal where
  | val (v : Val)
  | clos (s : Env) (ps : List String) (e : Ex)
deriving DecidableEq, Repr

/-- The returned object: its own data properties in order. (sec-transition-common) -/
abbrev Config := List (String × PVal)

/-- The properties of an object literal. (sec-transition-common) -/
def mkConfig (J : Js) (W : World) (ps : List (String × Rhs)) (s : Env) : Config :=
  ps.map fun p => (p.1, match p.2 with | .ex e => .val (e.eval J W s) | .arrow xs e => .clos s xs e)

/-- The execution of a body: the variables, and the returned object if there is one.
    (sec-svelte-transition) -/
def exec (J : Js) (W : World) : Bl → Env → Env × Option Config
  | .done, s => (s, none)
  | .let_ x e k, s => exec J W k ((x, e.eval J W s) :: s)
  | .split x y e k, s =>
    let r := splitCssUnit (e.eval J W s)
    exec J W k ((y, .str r.2) :: (x, r.1) :: s)
  | .set x e k, s => exec J W k ((x, e.eval J W s) :: s)
  | .ifs c a b k, s =>
    match (if toBool (c.eval J W s) then exec J W a s else exec J W b s) with
    | (s', some r) => (s', some r)
    | (s', none) => exec J W k s'
  | .warnDisplay k, s => exec J W k s
  | .ret ps, s => (s, some (mkConfig J W ps s))

/-- A function: the properties that it destructures from its parameters object, each with its
    default (`undef` if it has none), and its body. (sec-transition-common) -/
structure Fn where
  params : List (String × Ex)
  body : Bl
deriving DecidableEq, Repr

/-- The parameters argument (sec-transition-common): `undefined` or omitted, `null`, or an object, by
    the result of Get for each property. -/
inductive Arg where
  | undef
  | null
  | obj (g : String → Val)

/-- The value of a parameter: its default if the property is `undefined`. (lib.transition.params-default) -/
def orDefault (v d : Val) : Val :=
  match v with
  | .undef => d
  | v => v

/-- Object destructuring with defaults, from the first property to the last.
    (lib.transition.params-default) -/
def bindParams (J : Js) (W : World) (g : String → Val) : List (String × Ex) → Env → Env
  | [], s => s
  | (x, d) :: r, s => bindParams J W g r ((x, orDefault (g x) (d.eval J W s)) :: s)

/-- A call of a function whose parameters object has been read by `g`. (sec-svelte-transition) -/
def callFn (J : Js) (W : World) (f : Fn) (s : Env) (g : String → Val) : Option Config :=
  (exec J W f.body (bindParams J W g f.params s)).2

/-- The properties of an object of the result (sec-transition-configuration). -/
def Config.get : Config → String → Option PVal
  | [], _ => none
  | (y, v) :: r, x => if y = x then some v else Config.get r x

/-- A call of `config.css` with the given arguments in the world `W` of the time of this call: the
    returned text. (sec-transition-configuration) -/
def cssText (J : Js) (W : World) (c : Config) (args : List Val) : Option String :=
  match c.get "css" with
  | some (.clos s ps e) => some (toStr J (e.eval J W ((ps.zipIdx.map fun p => (p.1, args.getD p.2 .undef)) ++ s)))
  | _ => none

/-- A list of properties with values, as an object: the value of a property that is not in the list
    is `undefined`. (sec-crossfadeconfiguration) -/
def getP : List (String × Val) → String → Val
  | [], _ => .undef
  | (y, v) :: r, x => if y = x then v else getP r x

/-- `assign(target, source)` of the reference: every enumerable property of the source, in order, is
    set on the target. (sec-crossfadeconfiguration, step 1) -/
def assign (tar src : List (String × Val)) : List (String × Val) := src.foldl (fun t p => p :: t) tar

end Pkg21StdlibMotion03
end SvelteRender
