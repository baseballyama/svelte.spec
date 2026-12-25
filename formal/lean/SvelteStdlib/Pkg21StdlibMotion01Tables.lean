/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the tables of sec-svelte-easing as
  data, the functions of the reference implementation as data, and one evaluation of both over the
  Number values of ECMAScript.

  - `Dbl` with `add`, `sub`, `mul`, `div`, `neg`, `abs`, `lt`, `seq`: the Number operations of
    ECMA-262 (IEEE 754 binary64), with signed zeros, infinities and NaN.
  - `Host`: the functions of `Math` and `**`, whose results ECMA-262 leaves to the implementation
    (implementation-approximated). They are parameters.
  - `Ex`, `Cnd`, `St`: the expressions and statements that the tables and the reference use. An
    assignment has an effect on later reads, as in `(t *= 2) < 1`.
  - `table`: the entries of the clause; `reference`: node_modules/svelte/src/easing/index.js of
    5.59.2. tools/lean-packages/21-stdlib-motion-01.js parses both files and fails if a term here
    is not the parsed one.
  - `run H tbl f t`: the result of calling `f` with the Number `t`.
-/
import SvelteStdlib.Pkg21StdlibMotion01Double

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-! ### Number values -/

/-- A Number value (sec-stdlib-motion-conventions): NaN, an infinity, a zero (each with whether it
    is negative), or a finite nonzero number. `IsDbl` says that the last is a double. -/
inductive Dbl where
  | nan
  | inf (neg : Bool)
  | zero (neg : Bool)
  | num (q : Rat)
deriving DecidableEq, Repr

namespace Dbl

/-- Whether the sign of a Number is negative. (sec-stdlib-motion-conventions) -/
def isNeg : Dbl → Bool
  | nan => false
  | inf s => s
  | zero s => s
  | num q => decide (q < 0)

/-- The mathematical value of a finite Number (0 for the others). (sec-stdlib-motion-conventions) -/
def val : Dbl → Rat
  | num q => q
  | _ => 0

/-- Whether a Number is finite. (sec-stdlib-motion-conventions) -/
def fin : Dbl → Bool
  | nan => false
  | inf _ => false
  | _ => true

end Dbl

/-- The Number for a rational number, rounded to nearest, ties to even; `s` is the sign of a result
    that is zero (sec-stdlib-motion-conventions). -/
def toDbl (s : Bool) (q : Rat) : Dbl :=
  if rnd q = 0 then .zero s else if two 1024 ≤ fabs (rnd q) then .inf (decide (rnd q < 0)) else .num (rnd q)

/-- A finite nonzero Number of the model is a double (sec-stdlib-motion-conventions). -/
def IsDbl : Dbl → Prop
  | .num q => q ≠ 0 ∧ Grid q ∧ fabs q < two 1024
  | _ => True

namespace Dbl

/-- Number::unaryMinus. (sec-stdlib-motion-conventions) -/
def neg : Dbl → Dbl
  | nan => nan
  | inf s => inf (!s)
  | zero s => zero (!s)
  | num q => num (-q)

/-- Number::add. (sec-stdlib-motion-conventions) -/
def add : Dbl → Dbl → Dbl
  | nan, _ => nan
  | _, nan => nan
  | inf s, inf s' => if s = s' then inf s else nan
  | inf s, _ => inf s
  | _, inf s => inf s
  | a, b => toDbl (a.isNeg && b.isNeg) (a.val + b.val)

/-- Number::subtract. (sec-stdlib-motion-conventions) -/
def sub (a b : Dbl) : Dbl := add a (neg b)

/-- Number::multiply. (sec-stdlib-motion-conventions) -/
def mul : Dbl → Dbl → Dbl
  | nan, _ => nan
  | _, nan => nan
  | inf _, zero _ => nan
  | zero _, inf _ => nan
  | inf s, b => inf (s ^^ b.isNeg)
  | a, inf s => inf (a.isNeg ^^ s)
  | a, b => toDbl (a.isNeg ^^ b.isNeg) (a.val * b.val)

/-- Number::divide. (sec-stdlib-motion-conventions) -/
def div : Dbl → Dbl → Dbl
  | nan, _ => nan
  | _, nan => nan
  | inf _, inf _ => nan
  | inf s, b => inf (s ^^ b.isNeg)
  | a, inf s => zero (a.isNeg ^^ s)
  | zero _, zero _ => nan
  | a, zero s => inf (a.isNeg ^^ s)
  | a, b => toDbl (a.isNeg ^^ b.isNeg) (a.val / b.val)

/-- Math.abs. (sec-easing-sine-expo-circ) -/
def abs : Dbl → Dbl
  | nan => nan
  | inf _ => inf false
  | zero _ => zero false
  | num q => num (fabs q)

/-- Number::lessThan, as a condition: false for NaN. (sec-stdlib-motion-conventions) -/
def lt : Dbl → Dbl → Bool
  | nan, _ => false
  | _, nan => false
  | inf s, inf s' => s && !s'
  | inf s, _ => s
  | _, inf s => !s
  | a, b => decide (a.val < b.val)

/-- Number::equal (`===` on Numbers): false for NaN, the zeros are equal. (sec-stdlib-motion-conventions) -/
def seq : Dbl → Dbl → Bool
  | nan, _ => false
  | _, nan => false
  | inf s, inf s' => s == s'
  | inf _, _ => false
  | _, inf _ => false
  | a, b => decide (a.val = b.val)

end Dbl

/-! ### Expressions -/

/-- The functions of ECMA-262 whose results are implementation-approximated: `Math.sin`,
    `Math.cos`, `Math.sqrt`, and `**` (Number::exponentiate, also `Math.pow`). Parameters of the
    model (sec-annex-d-stdlib-javascript). -/
structure Host where
  sin : Dbl → Dbl
  cos : Dbl → Dbl
  sqrt : Dbl → Dbl
  pow : Dbl → Dbl → Dbl

/-- The functions of `Math` with one argument that the formulas use. (sec-svelte-easing) -/
inductive MathFn where
  | sin | cos | sqrt | abs
deriving DecidableEq, Repr

/-- The expressions of the tables and of the reference source (sec-svelte-easing). `lit m p` is the
    decimal literal `m * 10 ** -p`; `assign x e` is `x = e`, to which `x *= e` and `--x` are
    desugared; `call` is a call of another function of the module. -/
inductive Ex where
  | lit (m p : Nat)
  | pi
  | var (x : String)
  | neg (a : Ex)
  | plus (a : Ex)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | pow (a b : Ex)
  | math (f : MathFn) (a : Ex)
  | call (f : String) (a : Ex)
  | assign (x : String) (a : Ex)
deriving DecidableEq, Repr

/-- The conditions (sec-svelte-easing): `<`, `===` and `||`. -/
inductive Cnd where
  | lt (a b : Ex)
  | seq (a b : Ex)
  | or (a b : Cnd)
deriving DecidableEq, Repr

/-- The statements (sec-svelte-easing): a declaration, `if (c) return e`, `return e`, an expression. -/
inductive St where
  | let_ (x : String) (e : Ex)
  | ifRet (c : Cnd) (e : Ex)
  | ret (e : Ex)
  | eff (e : Ex)
deriving DecidableEq, Repr

/-- The variables of a call, the newest first. (sec-svelte-easing) -/
abbrev Env := List (String × Dbl)

/-- The value of a variable. (sec-svelte-easing) -/
def Env.get : Env → String → Dbl
  | [], _ => .nan
  | (y, v) :: r, x => if y = x then v else Env.get r x

/-- The Number of a decimal literal. (sec-stdlib-motion-conventions) -/
def litD (m p : Nat) : Dbl := toDbl false ((m : Rat) / 10 ^ p)

/-- `Math.PI`, the Number for 3.1415926535897932 (ECMA-262). (sec-svelte-easing) -/
def piD : Dbl := litD 31415926535897932 16

/-- A function of `Math` with one argument; `Math.abs` is exact. (sec-svelte-easing) -/
def Host.fn (H : Host) : MathFn → Dbl → Dbl
  | .sin => H.sin
  | .cos => H.cos
  | .sqrt => H.sqrt
  | .abs => Dbl.abs

/-- Evaluation of an expression, from left to right: its value and the variables afterwards.
    `F` gives the results of the other functions of the module. (sec-stdlib-motion-conventions) -/
def Ex.eval (H : Host) (F : String → Dbl → Dbl) : Ex → Env → Dbl × Env
  | .lit m p, s => (litD m p, s)
  | .pi, s => (piD, s)
  | .var x, s => (s.get x, s)
  | .neg a, s => let r := a.eval H F s; (r.1.neg, r.2)
  | .plus a, s => a.eval H F s
  | .add a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (r.1.add r'.1, r'.2)
  | .sub a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (r.1.sub r'.1, r'.2)
  | .mul a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (r.1.mul r'.1, r'.2)
  | .div a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (r.1.div r'.1, r'.2)
  | .pow a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (H.pow r.1 r'.1, r'.2)
  | .math f a, s => let r := a.eval H F s; (H.fn f r.1, r.2)
  | .call f a, s => let r := a.eval H F s; (F f r.1, r.2)
  | .assign x a, s => let r := a.eval H F s; (r.1, (x, r.1) :: r.2)

/-- Evaluation of a condition; the right operand of `||` only if the left one is false.
    (sec-stdlib-motion-conventions) -/
def Cnd.eval (H : Host) (F : String → Dbl → Dbl) : Cnd → Env → Bool × Env
  | .lt a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (r.1.lt r'.1, r'.2)
  | .seq a b, s => let r := a.eval H F s; let r' := b.eval H F r.2; (r.1.seq r'.1, r'.2)
  | .or a b, s => let r := a.eval H F s; if r.1 then r else b.eval H F r.2

/-- The result of a function body (NaN stands for the end of the body, which no function
    reaches). (sec-svelte-easing) -/
def evalBody (H : Host) (F : String → Dbl → Dbl) : List St → Env → Dbl
  | [], _ => .nan
  | .let_ x e :: r, s => let v := e.eval H F s; evalBody H F r ((x, v.1) :: v.2)
  | .ifRet c e :: r, s => let v := c.eval H F s; if v.1 then (e.eval H F v.2).1 else evalBody H F r v.2
  | .ret e :: _, s => (e.eval H F s).1
  | .eff e :: r, s => evalBody H F r (e.eval H F s).2

/-- The functions of a module (sec-svelte-easing): name and body, with the one parameter `t`. -/
abbrev Module := String → Option (List St)

/-- A call with at most `n` nested calls of functions of the module. (sec-svelte-easing) -/
def callFn (H : Host) (M : Module) : Nat → String → Dbl → Dbl
  | 0, _, _ => .nan
  | n + 1, f, t => match M f with
    | none => .nan
    | some b => evalBody H (callFn H M n) b [("t", t)]

/-- The result of calling the function `f` of a module with the Number `t`: `bounceIn` and
    `bounceInOut` call `bounceOut`, which calls nothing, so 2 levels suffice. (sec-svelte-easing) -/
def run (H : Host) (M : Module) (f : String) (t : Dbl) : Dbl := callFn H M 2 f t

/-! ### The tables of sec-svelte-easing -/

/-- The tables of the specification, as data (sec-easing-linear, sec-easing-polynomial,
    sec-easing-sine-expo-circ, sec-easing-back-elastic-bounce; lib.easing.linear, lib.easing.quad,
    lib.easing.cubic, lib.easing.quart, lib.easing.quint, lib.easing.sine, lib.easing.expo,
    lib.easing.circ, lib.easing.back, lib.easing.elastic, lib.easing.bounce). -/
def table : Module
  | "linear" => some [.ret (.var "t")]
  | "quadIn" => some [.ret (.mul (.var "t") (.var "t"))]
  | "quadOut" => some [.ret (.mul (.neg (.var "t")) (.sub (.var "t") (.lit 2 0)))]
  | "quadInOut" => some [.let_ "v" (.mul (.lit 2 0) (.var "t")),
      .ifRet (.lt (.var "v") (.lit 1 0)) (.mul (.mul (.lit 5 1) (.var "v")) (.var "v")),
      .let_ "w" (.sub (.var "v") (.lit 1 0)),
      .ret (.mul (.neg (.lit 5 1)) (.sub (.mul (.var "w") (.sub (.var "w") (.lit 2 0))) (.lit 1 0)))]
  | "cubicIn" => some [.ret (.mul (.mul (.var "t") (.var "t")) (.var "t"))]
  | "cubicOut" => some [.let_ "f" (.sub (.var "t") (.lit 1 0)),
      .ret (.add (.mul (.mul (.var "f") (.var "f")) (.var "f")) (.lit 1 0))]
  | "cubicInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.mul (.mul (.lit 4 0) (.var "t")) (.var "t")) (.var "t")),
      .ret (.add (.mul (.lit 5 1) (.pow (.sub (.mul (.lit 2 0) (.var "t")) (.lit 2 0)) (.lit 3 0))) (.lit 1 0))]
  | "quartIn" => some [.ret (.pow (.var "t") (.lit 4 0))]
  | "quartOut" => some [.ret (.add (.mul (.pow (.sub (.var "t") (.lit 1 0)) (.lit 3 0)) (.sub (.lit 1 0) (.var "t"))) (.lit 1 0))]
  | "quartInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.lit 8 0) (.pow (.var "t") (.lit 4 0))),
      .ret (.add (.mul (.neg (.lit 8 0)) (.pow (.sub (.var "t") (.lit 1 0)) (.lit 4 0))) (.lit 1 0))]
  | "quintIn" => some [.ret (.mul (.mul (.mul (.mul (.var "t") (.var "t")) (.var "t")) (.var "t")) (.var "t"))]
  | "quintOut" => some [.let_ "f" (.sub (.var "t") (.lit 1 0)),
      .ret (.add (.mul (.mul (.mul (.mul (.var "f") (.var "f")) (.var "f")) (.var "f")) (.var "f")) (.lit 1 0))]
  | "quintInOut" => some [.let_ "v" (.mul (.lit 2 0) (.var "t")),
      .ifRet (.lt (.var "v") (.lit 1 0)) (.mul (.mul (.mul (.mul (.mul (.lit 5 1) (.var "v")) (.var "v")) (.var "v")) (.var "v")) (.var "v")),
      .let_ "w" (.sub (.var "v") (.lit 2 0)),
      .ret (.mul (.lit 5 1) (.add (.mul (.mul (.mul (.mul (.var "w") (.var "w")) (.var "w")) (.var "w")) (.var "w")) (.lit 2 0)))]
  | "sineIn" => some [.let_ "v" (.math .cos (.mul (.mul (.var "t") .pi) (.lit 5 1))),
      .ifRet (.lt (.math .abs (.var "v")) (.lit 1 14)) (.lit 1 0),
      .ret (.sub (.lit 1 0) (.var "v"))]
  | "sineOut" => some [.ret (.math .sin (.div (.mul (.var "t") .pi) (.lit 2 0)))]
  | "sineInOut" => some [.ret (.mul (.neg (.lit 5 1)) (.sub (.math .cos (.mul .pi (.var "t"))) (.lit 1 0)))]
  | "expoIn" => some [.ifRet (.seq (.var "t") (.lit 0 0)) (.var "t"),
      .ret (.pow (.lit 2 0) (.mul (.lit 10 0) (.sub (.var "t") (.lit 1 0))))]
  | "expoOut" => some [.ifRet (.seq (.var "t") (.lit 1 0)) (.var "t"),
      .ret (.sub (.lit 1 0) (.pow (.lit 2 0) (.mul (.neg (.lit 10 0)) (.var "t"))))]
  | "expoInOut" => some [.ifRet (.or (.seq (.var "t") (.lit 0 0)) (.seq (.var "t") (.lit 1 0))) (.var "t"),
      .ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.lit 5 1) (.pow (.lit 2 0) (.sub (.mul (.lit 20 0) (.var "t")) (.lit 10 0)))),
      .ret (.add (.mul (.neg (.lit 5 1)) (.pow (.lit 2 0) (.sub (.lit 10 0) (.mul (.lit 20 0) (.var "t"))))) (.lit 1 0))]
  | "circIn" => some [.ret (.sub (.lit 1 0) (.math .sqrt (.sub (.lit 1 0) (.mul (.var "t") (.var "t")))))]
  | "circOut" => some [.let_ "f" (.sub (.var "t") (.lit 1 0)),
      .ret (.math .sqrt (.sub (.lit 1 0) (.mul (.var "f") (.var "f"))))]
  | "circInOut" => some [.let_ "v" (.mul (.lit 2 0) (.var "t")),
      .ifRet (.lt (.var "v") (.lit 1 0)) (.mul (.neg (.lit 5 1)) (.sub (.math .sqrt (.sub (.lit 1 0) (.mul (.var "v") (.var "v")))) (.lit 1 0))),
      .let_ "w" (.sub (.var "v") (.lit 2 0)),
      .ret (.mul (.lit 5 1) (.add (.math .sqrt (.sub (.lit 1 0) (.mul (.var "w") (.var "w")))) (.lit 1 0)))]
  | "backIn" => some [.let_ "s" (.lit 170158 5),
      .ret (.mul (.mul (.var "t") (.var "t")) (.sub (.mul (.add (.var "s") (.lit 1 0)) (.var "t")) (.var "s")))]
  | "backOut" => some [.let_ "s" (.lit 170158 5),
      .let_ "f" (.sub (.var "t") (.lit 1 0)),
      .ret (.add (.mul (.mul (.var "f") (.var "f")) (.add (.mul (.add (.var "s") (.lit 1 0)) (.var "f")) (.var "s"))) (.lit 1 0))]
  | "backInOut" => some [.let_ "s" (.mul (.lit 170158 5) (.lit 1525 3)),
      .let_ "v" (.mul (.lit 2 0) (.var "t")),
      .ifRet (.lt (.var "v") (.lit 1 0)) (.mul (.lit 5 1) (.mul (.mul (.var "v") (.var "v")) (.sub (.mul (.add (.var "s") (.lit 1 0)) (.var "v")) (.var "s")))),
      .let_ "w" (.sub (.var "v") (.lit 2 0)),
      .ret (.mul (.lit 5 1) (.add (.mul (.mul (.var "w") (.var "w")) (.add (.mul (.add (.var "s") (.lit 1 0)) (.var "w")) (.var "s"))) (.lit 2 0)))]
  | "elasticIn" => some [.ret (.mul (.math .sin (.div (.mul (.mul (.lit 13 0) (.var "t")) .pi) (.lit 2 0))) (.pow (.lit 2 0) (.mul (.lit 10 0) (.sub (.var "t") (.lit 1 0)))))]
  | "elasticOut" => some [.ret (.add (.mul (.math .sin (.div (.mul (.mul (.neg (.lit 13 0)) (.add (.var "t") (.lit 1 0))) .pi) (.lit 2 0))) (.pow (.lit 2 0) (.mul (.neg (.lit 10 0)) (.var "t")))) (.lit 1 0))]
  | "elasticInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.mul (.lit 5 1) (.math .sin (.mul (.mul (.div (.mul (.lit 13 0) .pi) (.lit 2 0)) (.lit 2 0)) (.var "t")))) (.pow (.lit 2 0) (.mul (.lit 10 0) (.sub (.mul (.lit 2 0) (.var "t")) (.lit 1 0))))),
      .ret (.add (.mul (.mul (.lit 5 1) (.math .sin (.mul (.div (.mul (.neg (.lit 13 0)) .pi) (.lit 2 0)) (.mul (.lit 2 0) (.var "t"))))) (.pow (.lit 2 0) (.mul (.neg (.lit 10 0)) (.sub (.mul (.lit 2 0) (.var "t")) (.lit 1 0))))) (.lit 1 0))]
  | "bounceOut" => some [.let_ "t2" (.mul (.var "t") (.var "t")),
      .ifRet (.lt (.var "t") (.div (.lit 4 0) (.lit 11 0))) (.mul (.lit 75625 4) (.var "t2")),
      .ifRet (.lt (.var "t") (.div (.lit 8 0) (.lit 11 0))) (.add (.sub (.mul (.lit 9075 3) (.var "t2")) (.mul (.lit 99 1) (.var "t"))) (.lit 34 1)),
      .ifRet (.lt (.var "t") (.div (.lit 9 0) (.lit 10 0))) (.add (.sub (.mul (.div (.lit 4356 0) (.lit 361 0)) (.var "t2")) (.mul (.div (.lit 35442 0) (.lit 1805 0)) (.var "t"))) (.div (.lit 16061 0) (.lit 1805 0))),
      .ret (.add (.sub (.mul (.lit 108 1) (.var "t2")) (.mul (.lit 2052 2) (.var "t"))) (.lit 1072 2))]
  | "bounceIn" => some [.ret (.sub (.lit 1 0) (.call "bounceOut" (.sub (.lit 1 0) (.var "t"))))]
  | "bounceInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.lit 5 1) (.sub (.lit 1 0) (.call "bounceOut" (.sub (.lit 1 0) (.mul (.lit 2 0) (.var "t")))))),
      .ret (.add (.mul (.lit 5 1) (.call "bounceOut" (.sub (.mul (.lit 2 0) (.var "t")) (.lit 1 0)))) (.lit 5 1))]
  | _ => none

/-- The functions of `svelte/easing` of the reference implementation (svelte 5.59.2,
    src/easing/index.js), as data (sec-svelte-easing). -/
def reference : Module
  | "linear" => some [.ret (.var "t")]
  | "quadIn" => some [.ret (.mul (.var "t") (.var "t"))]
  | "quadOut" => some [.ret (.mul (.neg (.var "t")) (.sub (.var "t") (.lit 2 0)))]
  | "quadInOut" => some [.eff (.assign "t" (.div (.var "t") (.lit 5 1))),
      .ifRet (.lt (.var "t") (.lit 1 0)) (.mul (.mul (.lit 5 1) (.var "t")) (.var "t")),
      .eff (.assign "t" (.sub (.var "t") (.lit 1 0))),
      .ret (.mul (.neg (.lit 5 1)) (.sub (.mul (.var "t") (.sub (.var "t") (.lit 2 0))) (.lit 1 0)))]
  | "cubicIn" => some [.ret (.mul (.mul (.var "t") (.var "t")) (.var "t"))]
  | "cubicOut" => some [.let_ "f" (.sub (.var "t") (.lit 1 0)),
      .ret (.add (.mul (.mul (.var "f") (.var "f")) (.var "f")) (.lit 1 0))]
  | "cubicInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.mul (.mul (.lit 4 0) (.var "t")) (.var "t")) (.var "t")),
      .ret (.add (.mul (.lit 5 1) (.pow (.sub (.mul (.lit 2 0) (.var "t")) (.lit 2 0)) (.lit 3 0))) (.lit 1 0))]
  | "quartIn" => some [.ret (.pow (.var "t") (.lit 4 0))]
  | "quartOut" => some [.ret (.add (.mul (.pow (.sub (.var "t") (.lit 1 0)) (.lit 3 0)) (.sub (.lit 1 0) (.var "t"))) (.lit 1 0))]
  | "quartInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.plus (.lit 8 0)) (.pow (.var "t") (.lit 4 0))),
      .ret (.add (.mul (.neg (.lit 8 0)) (.pow (.sub (.var "t") (.lit 1 0)) (.lit 4 0))) (.lit 1 0))]
  | "quintIn" => some [.ret (.mul (.mul (.mul (.mul (.var "t") (.var "t")) (.var "t")) (.var "t")) (.var "t"))]
  | "quintOut" => some [.ret (.add (.mul (.mul (.mul (.mul (.assign "t" (.sub (.var "t") (.lit 1 0))) (.var "t")) (.var "t")) (.var "t")) (.var "t")) (.lit 1 0))]
  | "quintInOut" => some [.ifRet (.lt (.assign "t" (.mul (.var "t") (.lit 2 0))) (.lit 1 0)) (.mul (.mul (.mul (.mul (.mul (.lit 5 1) (.var "t")) (.var "t")) (.var "t")) (.var "t")) (.var "t")),
      .ret (.mul (.lit 5 1) (.add (.mul (.mul (.mul (.mul (.assign "t" (.sub (.var "t") (.lit 2 0))) (.var "t")) (.var "t")) (.var "t")) (.var "t")) (.lit 2 0)))]
  | "sineIn" => some [.let_ "v" (.math .cos (.mul (.mul (.var "t") .pi) (.lit 5 1))),
      .ifRet (.lt (.math .abs (.var "v")) (.lit 1 14)) (.lit 1 0),
      .ret (.sub (.lit 1 0) (.var "v"))]
  | "sineOut" => some [.ret (.math .sin (.div (.mul (.var "t") .pi) (.lit 2 0)))]
  | "sineInOut" => some [.ret (.mul (.neg (.lit 5 1)) (.sub (.math .cos (.mul .pi (.var "t"))) (.lit 1 0)))]
  | "expoIn" => some [.ifRet (.seq (.var "t") (.lit 0 0)) (.var "t"),
      .ret (.pow (.lit 2 0) (.mul (.lit 10 0) (.sub (.var "t") (.lit 1 0))))]
  | "expoOut" => some [.ifRet (.seq (.var "t") (.lit 1 0)) (.var "t"),
      .ret (.sub (.lit 1 0) (.pow (.lit 2 0) (.mul (.neg (.lit 10 0)) (.var "t"))))]
  | "expoInOut" => some [.ifRet (.or (.seq (.var "t") (.lit 0 0)) (.seq (.var "t") (.lit 1 0))) (.var "t"),
      .ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.plus (.lit 5 1)) (.pow (.lit 2 0) (.sub (.mul (.lit 20 0) (.var "t")) (.lit 10 0)))),
      .ret (.add (.mul (.neg (.lit 5 1)) (.pow (.lit 2 0) (.sub (.lit 10 0) (.mul (.var "t") (.lit 20 0))))) (.lit 1 0))]
  | "circIn" => some [.ret (.sub (.lit 1 0) (.math .sqrt (.sub (.lit 1 0) (.mul (.var "t") (.var "t")))))]
  | "circOut" => some [.ret (.math .sqrt (.sub (.lit 1 0) (.mul (.assign "t" (.sub (.var "t") (.lit 1 0))) (.var "t"))))]
  | "circInOut" => some [.ifRet (.lt (.assign "t" (.mul (.var "t") (.lit 2 0))) (.lit 1 0)) (.mul (.neg (.lit 5 1)) (.sub (.math .sqrt (.sub (.lit 1 0) (.mul (.var "t") (.var "t")))) (.lit 1 0))),
      .ret (.mul (.lit 5 1) (.add (.math .sqrt (.sub (.lit 1 0) (.mul (.assign "t" (.sub (.var "t") (.lit 2 0))) (.var "t")))) (.lit 1 0)))]
  | "backIn" => some [.let_ "s" (.lit 170158 5),
      .ret (.mul (.mul (.var "t") (.var "t")) (.sub (.mul (.add (.var "s") (.lit 1 0)) (.var "t")) (.var "s")))]
  | "backOut" => some [.let_ "s" (.lit 170158 5),
      .ret (.add (.mul (.mul (.assign "t" (.sub (.var "t") (.lit 1 0))) (.var "t")) (.add (.mul (.add (.var "s") (.lit 1 0)) (.var "t")) (.var "s"))) (.lit 1 0))]
  | "backInOut" => some [.let_ "s" (.mul (.lit 170158 5) (.lit 1525 3)),
      .ifRet (.lt (.assign "t" (.mul (.var "t") (.lit 2 0))) (.lit 1 0)) (.mul (.lit 5 1) (.mul (.mul (.var "t") (.var "t")) (.sub (.mul (.add (.var "s") (.lit 1 0)) (.var "t")) (.var "s")))),
      .ret (.mul (.lit 5 1) (.add (.mul (.mul (.assign "t" (.sub (.var "t") (.lit 2 0))) (.var "t")) (.add (.mul (.add (.var "s") (.lit 1 0)) (.var "t")) (.var "s"))) (.lit 2 0)))]
  | "elasticIn" => some [.ret (.mul (.math .sin (.div (.mul (.mul (.lit 13 0) (.var "t")) .pi) (.lit 2 0))) (.pow (.lit 2 0) (.mul (.lit 10 0) (.sub (.var "t") (.lit 1 0)))))]
  | "elasticOut" => some [.ret (.add (.mul (.math .sin (.div (.mul (.mul (.neg (.lit 13 0)) (.add (.var "t") (.lit 1 0))) .pi) (.lit 2 0))) (.pow (.lit 2 0) (.mul (.neg (.lit 10 0)) (.var "t")))) (.lit 1 0))]
  | "elasticInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.mul (.lit 5 1) (.math .sin (.mul (.mul (.div (.mul (.plus (.lit 13 0)) .pi) (.lit 2 0)) (.lit 2 0)) (.var "t")))) (.pow (.lit 2 0) (.mul (.lit 10 0) (.sub (.mul (.lit 2 0) (.var "t")) (.lit 1 0))))),
      .ret (.add (.mul (.mul (.lit 5 1) (.math .sin (.mul (.div (.mul (.neg (.lit 13 0)) .pi) (.lit 2 0)) (.add (.sub (.mul (.lit 2 0) (.var "t")) (.lit 1 0)) (.lit 1 0))))) (.pow (.lit 2 0) (.mul (.neg (.lit 10 0)) (.sub (.mul (.lit 2 0) (.var "t")) (.lit 1 0))))) (.lit 1 0))]
  | "bounceOut" => some [.let_ "a" (.div (.lit 4 0) (.lit 11 0)),
      .let_ "b" (.div (.lit 8 0) (.lit 11 0)),
      .let_ "c" (.div (.lit 9 0) (.lit 10 0)),
      .let_ "ca" (.div (.lit 4356 0) (.lit 361 0)),
      .let_ "cb" (.div (.lit 35442 0) (.lit 1805 0)),
      .let_ "cc" (.div (.lit 16061 0) (.lit 1805 0)),
      .let_ "t2" (.mul (.var "t") (.var "t")),
      .ifRet (.lt (.var "t") (.var "a")) (.mul (.lit 75625 4) (.var "t2")),
      .ifRet (.lt (.var "t") (.var "b")) (.add (.sub (.mul (.lit 9075 3) (.var "t2")) (.mul (.lit 99 1) (.var "t"))) (.lit 34 1)),
      .ifRet (.lt (.var "t") (.var "c")) (.add (.sub (.mul (.var "ca") (.var "t2")) (.mul (.var "cb") (.var "t"))) (.var "cc")),
      .ret (.add (.sub (.mul (.mul (.lit 108 1) (.var "t")) (.var "t")) (.mul (.lit 2052 2) (.var "t"))) (.lit 1072 2))]
  | "bounceIn" => some [.ret (.sub (.lit 1 0) (.call "bounceOut" (.sub (.lit 1 0) (.var "t"))))]
  | "bounceInOut" => some [.ifRet (.lt (.var "t") (.lit 5 1)) (.mul (.lit 5 1) (.sub (.lit 1 0) (.call "bounceOut" (.sub (.lit 1 0) (.mul (.var "t") (.lit 2 0)))))),
      .ret (.add (.mul (.lit 5 1) (.call "bounceOut" (.sub (.mul (.var "t") (.lit 2 0)) (.lit 1 0)))) (.lit 5 1))]
  | _ => none

/-! ### Conformance (sec-stdlib-motion-conventions) -/

/-- The tolerance of sec-stdlib-motion-conventions: 1e-9 times the larger of 1 and the magnitude of
    the value. -/
def Close (r v : Rat) : Prop := fabs (r - v) ≤ 1 / 1000000000 * mag v

/-- `r` is a conforming result where the value of the expression is `v`
    (sec-stdlib-motion-conventions): NaN for NaN, the same infinity, and a finite Number within the
    tolerance of a finite one (a zero of either sign for 0). -/
def Conforms (r v : Dbl) : Prop :=
  match v with
  | .nan => r = .nan
  | .inf s => r = .inf s
  | _ => r.fin = true ∧ Close r.val v.val

theorem Close.refl (v : Rat) : Close v v := by
  have h : v - v = 0 := by grind
  have := mag_one v
  simp only [Close, h, fabs]; grind

theorem Conforms.refl (v : Dbl) : Conforms v v := by
  cases v <;> simp [Conforms, Dbl.fin, Close.refl]

theorem Conforms.of_eq {r v : Dbl} (h : r = v) : Conforms r v := h ▸ Conforms.refl v

end Pkg21StdlibMotion01
end SvelteStdlib
