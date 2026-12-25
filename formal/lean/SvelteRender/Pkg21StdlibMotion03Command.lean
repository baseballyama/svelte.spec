/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03: the subcommand `transition-config` of
  `svelte-model` (sec-annex-d-core-executable). It runs `transition` and `crossfadeConfiguration` on
  the source of the reference, and `cssText`, the functions that the theorems are about.

  Input: { "fn": name, "style": { property: value }, "length": N, "rect": { field: N }, "from": { field: N },
           "params": V | { "props": [[name, V], ...] }, "defaults": [[name, V], ...],
           "later": { property: value }, "calls": [[N, N], ...], "samples": [N, ...] }
    N  a Number as in `easing-double`: "NaN", "Infinity", "-Infinity", "0", "-0" or [m, e] for m * 2 ** e
    V  "undefined", "null", true, false, { "num": N }, { "str": s }, { "fn": i }; the functions of the user are
       0: x => x, 1: x => 1 - x, 2: x => x * 2
    `style` is the computed style at the call of the function, `later` the one at the calls of `css`;
    `from` is the rectangle of the counterpart, and `defaults` the argument of `crossfade`.
  Output: { "throws": true }, or { "keys": [...], "delay": V, "duration": V, "easing": V,
    "samples": [V, ...], "css": [text, ...], "decls": [[[property, value], ...], ...] | null }:
    the results of the easing function at `samples`, the texts of `css` for `calls`, and for `fade`,
    `blur`, `fly` and `scale` the declarations of the clause (`specDecls`).
  Input: { "batch": [input, ...] }. Output: the list of the outputs.
  Input: { "terms": true }. Output: { "functions": { name: term }, "own": { name: [statement, ...] },
    "unitRe": source }, for the comparison with the source file.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.Pkg21StdlibMotion01Command
import SvelteRender.Pkg21StdlibMotion03Source
import SvelteRender.Pkg21StdlibMotion03Decls

namespace SvelteRender
namespace Pkg21StdlibMotion03
namespace Cmd

open Lean
open SvelteStdlib.Pkg21StdlibMotion01 (Dbl rnd execHost parseD roundEven St.str)

/-! ### A computable instance of `Js` -/

/-- Whether a text is a StrDecimalLiteral without `Infinity`. (sec-stdlib-motion-conventions) -/
def isDecimal (cs : List Char) : Bool :=
  let r := match cs with | '-' :: r => r | '+' :: r => r | r => r
  let ip := r.takeWhile isDig
  let r := r.dropWhile isDig
  let (fp, r) := match r with | '.' :: r => (r.takeWhile isDig, r.dropWhile isDig) | r => ([], r)
  let e := match r with
    | [] => true
    | c :: r => (c == 'e' || c == 'E') &&
      (let d := match r with | '-' :: r => r | '+' :: r => r | r => r
       !d.isEmpty && d.all isDig)
  !(ip.isEmpty && fp.isEmpty) && e

/-- StringToNumber of ECMA-262 for decimal literals; the literals with a radix prefix are not
    covered (NaN). (sec-stdlib-motion-conventions) -/
def toNumberD (s : String) : Dbl :=
  let cs := ((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse
  let abs := match cs with | '-' :: r => r | '+' :: r => r | r => r
  if cs.isEmpty then .zero false
  else if abs == "Infinity".toList || isDecimal cs then parseFloat cs else .nan

/-- `parseInt` with a decimal integer; the prefix `0x` is not covered. (sec-transition-draw) -/
def parseIntD (s : String) : Dbl :=
  let cs := s.toList.dropWhile isWs
  let neg := cs.head? == some '-'
  let r := if neg || cs.head? == some '+' then cs.drop 1 else cs
  let d := r.takeWhile isDig
  if d.isEmpty then .nan else decimal neg d [] 0

/-- The exponent `n` with `10 ** (n - 1) <= q < 10 ** n`, for a positive double. (sec-stdlib-motion-conventions) -/
def decExp (q : Rat) : Int :=
  if 1 ≤ q then (toString (q.num.toNat / q.den)).length
  else
    let rec go : Nat → Rat → Int → Int
      | 0, _, n => n
      | f + 1, q, n => if 1 ≤ q * 10 then n else go f (q * 10) (n - 1)
    go 330 q 0

/-- The shortest digits `s` and the exponent `n` with `s * 10 ** (n - k)` rounding to `q`, `k` the number of
    digits. (sec-stdlib-motion-conventions) -/
def shortest (q : Rat) : String × Int :=
  let n := decExp q
  let rec go : Nat → Nat → String × Int
    | 0, k => (toString (roundEven (q / (10 : Rat) ^ (n - k))), n)
    | f + 1, k =>
      let s := roundEven (q / (10 : Rat) ^ (n - k))
      if rnd ((s : Rat) * (10 : Rat) ^ (n - k)) = q then
        (if s = 10 ^ k then ("1", n + 1) else (toString s, n))
      else go f (k + 1)
  go 17 1

/-- Number::toString of ECMA-262. (sec-stdlib-motion-conventions) -/
def toStrD : Dbl → String
  | .nan => "NaN"
  | .inf s => if s then "-Infinity" else "Infinity"
  | .zero _ => "0"
  | .num q =>
    let sign := if q < 0 then "-" else ""
    let (s, n) := shortest (SvelteStdlib.Motion.fabs q)
    let k : Int := s.length
    let zeros := fun (m : Int) => String.ofList (List.replicate m.toNat '0')
    sign ++
      if k ≤ n ∧ n ≤ 21 then s ++ zeros (n - k)
      else if 0 < n ∧ n ≤ 21 then String.ofList (s.toList.take n.toNat) ++ "." ++ String.ofList (s.toList.drop n.toNat)
      else if -6 < n ∧ n ≤ 0 then "0." ++ zeros (-n) ++ s
      else
        let e := (if 0 ≤ n - 1 then "+" else "-") ++ toString (n - 1).natAbs
        if k = 1 then s ++ "e" ++ e
        else String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1) ++ "e" ++ e

/-- The functions of the user in the tests. (sec-transition-common) -/
def userCall (i : Nat) (args : List Val) : Val :=
  match i, args.headD .undef with
  | 1, .num x => .num ((Dbl.num 1).sub x)
  | 2, .num x => .num (x.mul (.num 2))
  | _, v => v

/-- The computable instance of the parameter `Js`. (sec-stdlib-motion-conventions) -/
def execJs : Js where
  math := execHost
  toNumber := toNumberD
  toStr := toStrD
  parseInt := parseIntD
  isFn := fun _ => true
  call := userCall
  objNum := fun _ => .nan
  objStr := fun _ => "function"

/-! ### Terms as Lean syntax -/

/-- A String literal. (sec-svelte-transition) -/
def quote (s : String) : String := (Json.str s).compress

/-- A list of String literals. (sec-svelte-transition) -/
def quotes (l : List String) : String := "[" ++ ", ".intercalate (l.map quote) ++ "]"

/-- An expression as a term. (sec-svelte-transition) -/
def exStr : Ex → String
  | .lit m p => s!"(.lit {m} {p})"
  | .str s => s!"(.str {quote s})"
  | .strs l => s!"(.strs {quotes l})"
  | .undef => ".undef"
  | .var x => s!"(.var {quote x})"
  | .fn f => s!"(.fn {quote f})"
  | .computedStyle a => s!"(.computedStyle {exStr a})"
  | .boundingRect a => s!"(.boundingRect {exStr a})"
  | .totalLength a => s!"(.totalLength {exStr a})"
  | .mem a p => s!"(.mem {exStr a} {quote p})"
  | .memAt a b => s!"(.memAt {exStr a} {exStr b})"
  | .item a i => s!"(.item {exStr a} {i})"
  | .slice1 a => s!"(.slice1 {exStr a})"
  | .upper a => s!"(.upper {exStr a})"
  | .mapS x e a => s!"(.mapS {quote x} {exStr e} {exStr a})"
  | .plus a => s!"(.plus {exStr a})"
  | .add a b => s!"(.add {exStr a} {exStr b})"
  | .sub a b => s!"(.sub {exStr a} {exStr b})"
  | .mul a b => s!"(.mul {exStr a} {exStr b})"
  | .div a b => s!"(.div {exStr a} {exStr b})"
  | .min a b => s!"(.min {exStr a} {exStr b})"
  | .sqrt a => s!"(.sqrt {exStr a})"
  | .parseFloat a => s!"(.parseFloat {exStr a})"
  | .parseInt a => s!"(.parseInt {exStr a})"
  | .seq a b => s!"(.seq {exStr a} {exStr b})"
  | .sne a b => s!"(.sne {exStr a} {exStr b})"
  | .isFn a => s!"(.isFn {exStr a})"
  | .cond c a b => s!"(.cond {exStr c} {exStr a} {exStr b})"
  | .cat a b => s!"(.cat {exStr a} {exStr b})"
  | .call f a => s!"(.call {exStr f} {exStr a})"
  | .dim p v t => s!"(.dim {exStr p} {exStr v} {exStr t})"

/-- A body as a term. (sec-svelte-transition) -/
def blStr : Bl → String
  | .done => ".done"
  | .let_ x e k => s!"(.let_ {quote x} {exStr e} {blStr k})"
  | .split x y e k => s!"(.split {quote x} {quote y} {exStr e} {blStr k})"
  | .set x e k => s!"(.set {quote x} {exStr e} {blStr k})"
  | .ifs c a b k => s!"(.ifs {exStr c} {blStr a} {blStr b} {blStr k})"
  | .warnDisplay k => s!"(.warnDisplay {blStr k})"
  | .ret ps => "(.ret [" ++ ", ".intercalate (ps.map fun p => match p.2 with
      | .ex e => s!"({quote p.1}, .ex {exStr e})"
      | .arrow xs e => s!"({quote p.1}, .arrow {quotes xs} {exStr e})") ++ "])"

/-- A function as a term. (sec-svelte-transition) -/
def fnStr (f : Fn) : String :=
  "{ params := [" ++ ", ".intercalate (f.params.map fun p => s!"({quote p.1}, {exStr p.2})") ++ "], body := " ++ blStr f.body ++ " }"

/-- The regular expression of SplitCssUnit without its groups. (sec-splitcssunit) -/
def unitReStr : String :=
  "^" ++ String.join (unitRe.map fun p =>
    (match p.2 with | .ws => "\\s" | .minus => "-" | .digitDot => "[\\d.]" | .nonWs => "[^\\s]") ++
    (match p.1 with | .star => "*" | .plus => "+" | .opt => "?")) ++ "$"

/-- The terms of the model. (sec-svelte-transition) -/
def termsJson : Json :=
  Json.mkObj [
    ("functions", Json.mkObj (["fade", "blur", "fly", "slide", "scale", "draw", "crossfade"].filterMap fun n =>
      (reference n).map fun f => (n, Json.str (fnStr f)))),
    ("own", Json.mkObj (["linear", "cubic_out", "cubic_in_out", "crossfade_duration"].filterMap fun n =>
      (ownFns n).map fun b => (n, toJson (b.map St.str)))),
    ("unitRe", unitReStr)]

/-! ### Input and output -/

/-- A value of the input. (sec-transition-common) -/
def parseV (j : Json) : Except String Val :=
  match j with
  | .str "undefined" => .ok .undef
  | .str "null" => .ok .null
  | .bool b => .ok (.bool b)
  | j => match j.getObjVal? "num", j.getObjValAs? String "str", j.getObjValAs? Nat "fn" with
    | .ok n, _, _ => .num <$> parseD n
    | _, .ok s, _ => .ok (.str s)
    | _, _, .ok i => .ok (.obj i)
    | _, _, _ => .error s!"bad value {j.compress}"

/-- A value of the output. (sec-transition-common) -/
def valJson : Val → Json
  | .undef => "undefined"
  | .null => "null"
  | .bool b => .bool b
  | .num d => Json.mkObj [("num", d.json)]
  | .str s => Json.mkObj [("str", s)]
  | .obj i => Json.mkObj [("fn", i)]
  | .own f => Json.mkObj [("own", f)]
  | _ => "object"

/-- A list of properties of the input. (sec-transition-common) -/
def parseProps (j : Json) : Except String (List (String × Val)) := do
  (← j.getArr?).toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← parseV (← p.getArrVal? 1))

/-- The strings of an object, by property; the empty String for the others. (sec-stdlib-motion-conventions) -/
def styleOf (j : Json) (k : String) : Except String (String → String) :=
  match j.getObjVal? k with
  | .ok o => .ok fun p => (o.getObjValAs? String p).toOption.getD ""
  | .error _ => .ok fun _ => ""

/-- The numbers of an object, by property; 0 for the others. (sec-crossfadeconfiguration) -/
def rectOf (j : Json) (k : String) : String → Dbl :=
  fun p => ((do parseD (← (← j.getObjVal? k).getObjVal? p) : Except String Dbl)).toOption.getD (.zero false)

/-- One call of a transition function and the calls of its `css` (sec-annex-d-core-executable). -/
def oneCall (j : Json) : Except String Json := do
  let f ← j.getObjValAs? String "fn"
  let now ← styleOf j "style"
  let later ← styleOf j "later"
  let world := fun (st : String → String) => ({
    style := fun _ => st
    rect := fun n => rectOf j (if n = 0 then "rect" else "from")
    length := fun _ => ((do parseD (← j.getObjVal? "length") : Except String Dbl)).toOption.getD (.zero false) } : World)
  let W := world now
  let pj ← j.getObjVal? "params"
  let props ← match pj.getObjVal? "props" with | .ok l => parseProps l | .error _ => pure []
  let arg : Arg ← match pj.getObjVal? "props" with
    | .ok _ => pure (.obj (getP props))
    | .error _ => match ← parseV pj with
      | .undef => pure .undef
      | .null => pure .null
      | _ => throw "bad params"
  let c ← if f = "crossfade" then do
      let d ← match j.getObjVal? "defaults" with | .ok l => parseProps l | .error _ => pure []
      pure (crossfadeConfiguration execJs W 1 0 d props)
    else do
      unless (reference f).isSome do throw s!"unknown function {f}"
      pure (transition execJs W f 0 arg)
  match c with
  | none => return Json.mkObj [("throws", true)]
  | some c =>
    let val := fun k => match c.get k with | some (.val v) => v | _ => .undef
    let calls ← (← j.getObjValAs? (List Json) "calls").mapM fun p => do return (← parseD (← p.getArrVal? 0), ← parseD (← p.getArrVal? 1))
    let samples ← (← j.getObjValAs? (List Json) "samples").mapM parseD
    let texts ← calls.mapM fun p => match cssText execJs (world later) c [.num p.1, .num p.2] with
      | some s => pure s
      | none => throw "css is not a function"
    let g := match arg with | .obj g => g | _ => fun _ => .undef
    let decls := calls.mapM fun p => specDecls execJs W f 0 g p.1 p.2
    return Json.mkObj [("keys", toJson (c.map (·.1))), ("delay", valJson (val "delay")), ("duration", valJson (val "duration")),
      ("easing", valJson (val "easing")),
      ("samples", .arr (samples.map fun t => valJson (callVal execJs (val "easing") [.num t])).toArray),
      ("css", toJson texts),
      ("decls", match decls with
        | none => .null
        | some l => toJson (l.map fun ds => ds.map fun d => [d.1, valueText execJs d.2]))]

/-- The subcommand `transition-config`, for one input or a batch. (sec-annex-d-core-executable) -/
def transitionConfig (j : Json) : Except String Json := do
  if let .ok true := j.getObjValAs? Bool "terms" then return termsJson
  match j.getObjValAs? (List Json) "batch" with
  | .ok l => return .arr (← l.mapM oneCall).toArray
  | .error _ => oneCall j

/-- The subcommand `transition-config`. (sec-annex-d-core-executable) -/
def transitionConfigCommand : SvelteCore.Command :=
  { name := "transition-config",
    summary := "the configuration and the css texts of the functions of svelte/transition, from the source of the reference and from the clause",
    run := transitionConfig }

end Cmd
end Pkg21StdlibMotion03
end SvelteRender
