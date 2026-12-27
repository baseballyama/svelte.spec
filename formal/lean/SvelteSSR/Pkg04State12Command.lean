/-
  Annex D.7 (SvelteSSR), package 04-state-12: the command `pkg-04-state-12-server` of `svelte-model`: the HTML of a component by `component`. The
  theorems do not use this instance of the operators.
-/
import SvelteSSR.Pkg04State12
import SvelteCore.Command
import Lean.Data.Json

namespace SvelteSSR.Pkg04State12.Cmd

open SvelteCore
open Lean (Json)

/-- ToString of the primitive values; the generator converts no object to a string. -/
def toStr : Val → String
  | .undef => "undefined" | .null => "null"
  | .bool b => toString b
  | .int n => toString n
  | .str s => s
  | .ref _ => "[object]" | .fn _ _ => "[function]"

def truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .int n => n != 0
  | .str s => s != ""
  | _ => true

def bin : String → Val → Val → Option Val
  | "+", .int a, .int b => some (.int (a + b))
  | "+", a, b => match a, b with
    | .str _, .ref _ | .ref _, _ | .str _, .fn _ _ | .fn _ _, _ => none
    | .str _, _ | _, .str _ => some (.str (toStr a ++ toStr b))
    | _, _ => none
  | "*", .int a, .int b => some (.int (a * b))
  | "<", .int a, .int b => some (.bool (a < b))
  | "===", a, b => some (.bool (a == b))
  | _, _, _ => none

partial def exp (j : Json) : Except String Exp := do
  match j with
  | .null => return .lit .undef
  | .num n => return .lit (.int n.mantissa)
  | .bool b => return .lit (.bool b)
  | .str s => return .lit (.str s)
  | .arr #[.str "null"] => return .lit .null
  | .arr #[.str "var", .str x] => return .var x
  | .arr #[.str "bin", .str op, a, b] => return .bin op (← exp a) (← exp b)
  | .arr #[.str "cond", c, a, b] => return .cond (← exp c) (← exp a) (← exp b)
  | .arr #[.str "seq", a, b] => return .seq (← exp a) (← exp b)
  | .arr #[.str "let", .str x, e, b] => return .letIn x (← exp e) (← exp b)
  | .arr #[.str "asg", .str x, e] => return .asg x (← exp e)
  | .arr #[.str "obj", .bool arr] => return .obj arr
  | .arr #[.str "fld", o, .str k, e] => return .fld (← exp o) k (← exp e)
  | .arr #[.str "get", o, .str k] => return .get (← exp o) k
  | .arr #[.str "set", o, .str k, e] => return .set (← exp o) k (← exp e)
  | .arr #[.str "push", o, e] => return .push (← exp o) (← exp e)
  | .arr #[.str "func", i] => return .func (← i.getNat?)
  | .arr #[.str "call", f, a] => return .call (← exp f) (← exp a)
  | .arr #[.str "new", c, a] => return .new (← c.getNat?) (← exp a)
  | .arr #[.str "method", o, .str m, a] => return .method (← exp o) m (← exp a)
  | .arr #[.str "state", .bool raw, e] => return .state raw (← exp e)
  | .arr #[.str "eager", e] => return .eager (← exp e)
  | .arr #[.str "snap", .bool ign, e] => return .snap ign (← exp e)
  | _ => throw s!"invalid expression {j.compress}"

def fn (j : Json) : Except String Fn := do
  return ⟨← (← j.getObjVal? "param").getStr?, ← exp (← j.getObjVal? "body")⟩

def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  match j with
  | .null => return []
  | j => (← j.getArr?).toList.mapM f

def named {α : Type} (f : Json → Except String α) (j : Json) : Except String (String × α) := do
  match j with
  | .arr #[.str k, x] => return (k, ← f x)
  | _ => throw s!"invalid pair {j.compress}"

def cls (j : Json) : Except String Cls := do
  return ⟨← list (named exp) (j.getObjValD "fields"), ← fn (← j.getObjVal? "ctor"), ← list (named fn) (j.getObjValD "methods")⟩

def stm (j : Json) : Except String Stm := do
  match j with
  | .arr #[.str "decl", .str x, e] => return .decl x (← exp e)
  | e => return .exp (← exp e)

/-- A template from its nodes; the template expressions are numbered in document order from `i`. -/
partial def tpl (i : Nat) : List Json → Except String (Tpl × Nat)
  | [] => return (.nil, i)
  | j :: js => do
    match j with
    | .arr #[.str "text", .str t] => let (k, i) ← tpl i js; return (.text t k, i)
    | .arr #[.str "expr", e] => let (k, i') ← tpl (i + 1) js; return (.expr i (← exp e) k, i')
    | .arr #[.str "el", .str tag, as, .arr kids] =>
      let as ← list (named exp) as
      let attrs := as.zipIdx.map (fun ((n, e), k) => (⟨n, i + k, e⟩ : Attr))
      let (kids, i) ← tpl (i + as.length) kids.toList
      let (k, i) ← tpl i js
      return (.el tag attrs kids k, i)
    | .arr #[.str "if", c, .arr a, .arr b] =>
      let (a, i1) ← tpl (i + 1) a.toList
      let (b, i2) ← tpl i1 b.toList
      let (k, i3) ← tpl i2 js
      return (.ifb i (← exp c) a b k, i3)
    | .arr #[.str "each", e, .str x, .arr a, .arr b] =>
      let (a, i1) ← tpl (i + 1) a.toList
      let (b, i2) ← tpl i1 b.toList
      let (k, i3) ← tpl i2 js
      return (.each i (← exp e) x a b k, i3)
    | _ => throw s!"invalid node {j.compress}"

def runOne (j : Json) : Except String Json := do
  let P : Prog := ⟨← list fn (j.getObjValD "code"), ← list cls (j.getObjValD "classes"), (j.getObjValD "dev") == .bool true, bin, truthy, toStr⟩
  let (T, _) ← tpl 0 (← (← j.getObjVal? "tpl").getArr?).toList
  match component P 64 ⟨← list stm (j.getObjValD "script"), T⟩ with
  | none => throw s!"the model does not describe this program: {j.compress}"
  | some (html, s) => return Json.mkObj [("html", .str html), ("warnings", .num (s.tr.countP (· == .warn))),
      ("logs", .arr ((logs s.tr).map (fun v => Json.str (toStr v))).toArray)]

/-- The command: one program, or an array of them. -/
def command : Command :=
  { name := "pkg-04-state-12-server",
    summary := "state variables, state fields, snapshots and $state.eager on the server (sec-state-runtime-server)",
    run := fun j => match j with
      | .arr xs => do return .arr (← xs.mapM runOne)
      | _ => runOne j }

end SvelteSSR.Pkg04State12.Cmd
