/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: the command `ssr-deriveds`, which runs a program of
  `Pkg05DerivedEffects09.lean`.

  Input: `{"code": [exp...], "main": exp, "keepExc": bool}`, where an expression is an array whose
  first element is its name. Output: `{"out": [["log", value] | ["text", string]...], "result": ...}`,
  the logged values and the texts of the templates in the order of the run.
-/
import SvelteSSR.Pkg05DerivedEffects09

namespace SvelteSSR.Pkg05DerivedEffects09.Cmd

open Lean (Json)

/-! ### The part of JavaScript that the tests use -/

/-- ToString of a primitive value; other values are not used as operands by the tests. -/
def text : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .str s => s
  | _ => "?"

/-- `+`, `*`, `-`, `===`, `<` on integers and strings, and `typeof` of the first operand. A combination that
  the tests do not use throws. -/
def bin : Nat → Val → Val → Except Val Val
  | 0, .int a, .int b => .ok (.int (a + b))
  | 0, .str a, b => .ok (.str (a ++ text b))
  | 0, a, .str b => .ok (.str (text a ++ b))
  | 1, .int a, .int b => .ok (.int (a * b))
  | 2, .int a, .int b => .ok (.int (a - b))
  | 3, .undef, .undef => .ok (.bool true)
  | 3, .null, .null => .ok (.bool true)
  | 3, .int a, .int b => .ok (.bool (a == b))
  | 3, .str a, .str b => .ok (.bool (a == b))
  | 3, .bool a, .bool b => .ok (.bool (a == b))
  | 3, _, _ => .ok (.bool false)
  | 4, .int a, .int b => .ok (.bool (decide (a < b)))
  | 5, .undef, _ => .ok (.str "undefined")
  | 5, .bool _, _ => .ok (.str "boolean")
  | 5, .int _, _ => .ok (.str "number")
  | 5, .str _, _ => .ok (.str "string")
  | 5, .noop, _ => .ok (.str "function")
  | 5, .clo .., _ => .ok (.str "function")
  | 5, _, _ => .ok (.str "object")
  | _, _, _ => .error .host

def truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .int n => n != 0
  | .str s => s != ""
  | _ => true

/-- The text of an expression tag: `undefined` and `null` are empty (text.values). -/
def str : Val → String
  | .undef | .null => ""
  | v => text v

def js : Js := ⟨bin, truthy, str⟩

/-- A run as a list of its output, oldest first: the logged values and the texts. -/
def output (t : List Ev) : List Ev :=
  t.reverse.filter fun | .log _ | .text _ => true | _ => false

/-! ### JSON -/

def valJson : Val → Json
  | .undef => Json.mkObj [("undef", .bool true)]
  | .null => .null
  | .bool b => .bool b
  | .int n => Lean.toJson n
  | .str s => .str s
  | .noop | .clo .. => Json.mkObj [("fn", .bool true)]
  | .obj _ => Json.mkObj [("obj", .bool true)]
  | .host => Json.mkObj [("host", .bool true)]

def litOf : Json → Except String Lit
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num n => if n.exponent = 0 then pure (.int n.mantissa) else throw "integers only"
  | _ => pure .undef

partial def expOf (j : Json) : Except String Exp := do
  match (← j.getArr?).toList with
  | [.str "lit", l] => .lit <$> litOf l
  | [.str "noop"] => pure .noopFn
  | [.str "fn", i] => .fn <$> i.getNat?
  | [.str "var", .str x] => pure (.var x)
  | [.str "set", .str x, e] => .set x <$> expOf e
  | [.str "self"] => pure .self
  | [.str "fld", e, .str f] => (.fld · f) <$> expOf e
  | [.str "setFld", e, .str f, v] => return .setFld (← expOf e) f (← expOf v)
  | [.str "bin", op, a, b] => return .bin (← op.getNat?) (← expOf a) (← expOf b)
  | [.str "cond", c, a, b] => return .cond (← expOf c) (← expOf a) (← expOf b)
  | [.str "call", f, a] => return .call (← expOf f) (← expOf a)
  | [.str "comp", f, a] => return .comp (← expOf f) (← expOf a)
  | [.str "seq", a, b] => return .seq (← expOf a) (← expOf b)
  | [.str "letc", .str x, e, b] => return .letc x (← expOf e) (← expOf b)
  | [.str "letv", .str x, e, b] => return .letv x (← expOf e) (← expOf b)
  | [.str "letd", .str x, e, b] => return .letd x (← expOf e) (← expOf b)
  | [.str "throw", e] => .throw <$> expOf e
  | [.str "try", a, .str x, b] => return .tryc (← expOf a) x (← expOf b)
  | [.str "log", e] => .log <$> expOf e
  | [.str "text", e] => .text <$> expOf e
  | [.str "tracking"] => pure .tracking
  | [.str "effect", .bool p, e] => .effect p <$> expOf e
  | [.str "root", e] => .root <$> expOf e
  | _ => throw s!"unknown expression {j.compress}"

/-- The subcommand's function. -/
def runJson (j : Json) : Except String Json := do
  let code ← (← (← j.getObjVal? "code").getArr?).toList.mapM expOf
  let main ← expOf (← j.getObjVal? "main")
  let keepExc := match j.getObjVal? "keepExc" with | .ok (.bool b) => b | _ => false
  let r := run ⟨js, code, keepExc⟩ 400 main
  let evs := (output r.2.tr).map fun
    | .log v => Json.arr #[.str "log", valJson v]
    | .text s => Json.arr #[.str "text", .str s]
    | _ => .null
  match r.1 with
  | .val _ => pure (Json.mkObj [("out", .arr evs.toArray), ("result", .str "ok")])
  | .exc v => pure (Json.mkObj [("out", .arr evs.toArray), ("result", .str "throws"), ("value", valJson v)])
  | .oom => throw "the step bound is too small"

/-- The subcommand `ssr-deriveds` (sec-annex-d-core-executable). -/
def ssrDeriveds : SvelteCore.Command where
  name := "ssr-deriveds"
  summary := "server run of a program with deriveds, effects and components: its logs and texts"
  run := runJson

end SvelteSSR.Pkg05DerivedEffects09.Cmd
