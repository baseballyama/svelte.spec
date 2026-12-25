/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the subcommand `easing-double` of
  `svelte-model` (sec-annex-d-core-executable). It runs `run execHost table` and
  `run execHost reference`, the functions that the theorems are about.

  Input: { "fn": name, "ts": [t, ...] }, with
    t  "NaN", "Infinity", "-Infinity", "0", "-0", or [m, e] for the number m * 2 ** e (rounded to a
       double if it is not one)
  Output: { "table": [v, ...], "reference": [v, ...], "conforms": [b, ...] }: the values of both terms and
    whether the second is a conforming result (`Conforms`); a value v is written like t, with m as a
    string.
  Input: { "terms": true }. Output: { "table": { name: [statement, ...] }, "reference": {...} }, the
    terms of Pkg21StdlibMotion01Tables.lean, for the comparison with the files they transcribe.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.Pkg21StdlibMotion01Host

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Lean

/-- The names of the functions of the module (lib.easing.exports). -/
def names : List String :=
  ["linear", "quadIn", "quadOut", "quadInOut", "cubicIn", "cubicOut", "cubicInOut", "quartIn", "quartOut", "quartInOut",
   "quintIn", "quintOut", "quintInOut", "sineIn", "sineOut", "sineInOut", "expoIn", "expoOut", "expoInOut",
   "circIn", "circOut", "circInOut", "backIn", "backOut", "backInOut", "elasticIn", "elasticOut", "elasticInOut",
   "bounceOut", "bounceIn", "bounceInOut"]

/-- The functions of `Math`, as printed (sec-svelte-easing). -/
def MathFn.str : MathFn → String
  | .sin => ".sin" | .cos => ".cos" | .sqrt => ".sqrt" | .abs => ".abs"

/-- An expression as a term (sec-svelte-easing). -/
def Ex.str : Ex → String
  | .lit m p => s!"(lit {m} {p})"
  | .pi => "pi"
  | .var x => s!"(var \"{x}\")"
  | .neg a => s!"(neg {a.str})"
  | .plus a => s!"(plus {a.str})"
  | .add a b => s!"(add {a.str} {b.str})"
  | .sub a b => s!"(sub {a.str} {b.str})"
  | .mul a b => s!"(mul {a.str} {b.str})"
  | .div a b => s!"(div {a.str} {b.str})"
  | .pow a b => s!"(pow {a.str} {b.str})"
  | .math f a => s!"(math {f.str} {a.str})"
  | .call f a => s!"(call \"{f}\" {a.str})"
  | .assign x a => s!"(assign \"{x}\" {a.str})"

/-- A condition as a term (sec-svelte-easing). -/
def Cnd.str : Cnd → String
  | .lt a b => s!"(lt {a.str} {b.str})"
  | .seq a b => s!"(seq {a.str} {b.str})"
  | .or a b => s!"(or {a.str} {b.str})"

/-- A statement as a term (sec-svelte-easing). -/
def St.str : St → String
  | .let_ x e => s!"(let_ \"{x}\" {e.str})"
  | .ifRet c e => s!"(ifRet {c.str} {e.str})"
  | .ret e => s!"(ret {e.str})"
  | .eff e => s!"(eff {e.str})"

/-- The terms of a module, by name (sec-svelte-easing). -/
def moduleJson (M : Module) : Json :=
  Json.mkObj (names.map fun n => (n, toJson (((M n).getD []).map St.str)))

/-- The pair [m, e] of a number m * 2 ** e. (sec-stdlib-motion-conventions) -/
def parsePair (j : Json) : Except String (Int × Int) := do
  let m ← (← j.getArrVal? 0).getInt?
  let e ← (← j.getArrVal? 1).getInt?
  if e < -1100 ∨ 1100 < e then throw "exponent out of range"
  return (m, e)

/-- A Number of the input (sec-stdlib-motion-conventions). -/
def parseD (j : Json) : Except String Dbl :=
  match j with
  | .str "NaN" => .ok .nan
  | .str "Infinity" => .ok (.inf false)
  | .str "-Infinity" => .ok (.inf true)
  | .str "0" => .ok (.zero false)
  | .str "-0" => .ok (.zero true)
  | j => match parsePair j with
    | .ok (m, e) => .ok (toDbl (decide (m < 0)) ((m : Rat) * two e))
    | .error x => .error x

/-- The JSON form of a Number (sec-stdlib-motion-conventions). -/
def Dbl.json : Dbl → Json
  | .nan => "NaN"
  | .inf s => if s then "-Infinity" else "Infinity"
  | .zero s => if s then "-0" else "0"
  | .num q => .arr #[.str (toString q.num), .num (-(q.den.log2 : Int))]

/-- `Conforms` as a computation (sec-stdlib-motion-conventions). -/
instance (r v : Dbl) : Decidable (Conforms r v) := by
  unfold Conforms Close
  cases v <;> exact inferInstance

/-- Every Number of the input is a double, so the theorems apply to what the subcommand runs. -/
theorem parseD_isDbl {j : Json} {d : Dbl} (h : parseD j = .ok d) : IsDbl d := by
  unfold parseD at h
  repeat' split at h
  all_goals first
    | (injection h with h; subst h; first | trivial | exact isDbl_toDbl _ _)
    | cases h

/-- The subcommand `easing-double` (sec-annex-d-core-executable). -/
def easingDouble (j : Json) : Except String Json := do
  if let .ok true := j.getObjValAs? Bool "terms" then
    return Json.mkObj [("table", moduleJson table), ("reference", moduleJson reference)]
  let f ← j.getObjValAs? String "fn"
  unless names.contains f do throw s!"unknown easing {f}"
  let ts ← (← j.getObjValAs? (List Json) "ts").mapM parseD
  let vs := ts.map (run execHost table f)
  let rs := ts.map (run execHost reference f)
  return Json.mkObj [("table", .arr (vs.map Dbl.json).toArray), ("reference", .arr (rs.map Dbl.json).toArray),
    ("conforms", toJson ((rs.zip vs).map fun p => decide (Conforms p.1 p.2)))]

/-- The subcommands of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "easing-double", summary := "the easing functions of svelte/easing in IEEE 754 double arithmetic, by the tables and by the reference source",
     run := easingDouble }]

end Pkg21StdlibMotion01
end SvelteStdlib
