/-
  Annex D.6 (SvelteRender): the subcommand `event-handlers` of `svelte-model` (sec-annex-d-core-executable):
  the evaluation of handler expressions and the calls of handler functions of a program
  (`SvelteRender/Pkg12Events04.lean`).

  Input (JSON): { "bodies": [<ex>, ...], "deriveds": [<ex>, ...], "state": [<value>, ...],
  "variables": [<value>, ...], "dev": bool, "memo": bool, "ops": [<op>, ...] }.
  A <value> is ["undef"], ["null"], ["nan"], ["bool", b], ["num", n], ["str", s], ["obj", callish] or
  ["err", code]. An <ex> is an array: the name of a constructor of `Ex` and its arguments. An <op> is
  ["create", dynamic, parent or null, [<item>, ...]] with an <item> ["attr", name, <attribute value>] or
  ["spread", [[key, <attribute value>], ...]] and an <attribute value> ["text", <value>] or ["ex", <ex>];
  ["effect", <ex>], ["text", <ex>], ["run", <ex>], ["listen", element, type, capture, label] or ["flush"].

  Output: { "steps": [{ "log": [string, ...], "warnings": n, "errors": [string, ...] }, ...], "attributes":
  [[[key, string or null], ...], ...] }: for each operation what it logged, the number of warnings
  `event_handler_invalid` and the exceptions reported; at the end, for each element, the content attributes of
  the keys of its merged object. An error if the fuel ran out or if the behavior is implementation-defined.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events04

namespace SvelteRender.Pkg12Events04.Cmd

open Lean SvelteRender.Pkg12Events04

/-- The parts of a JSON array. -/
def parts (j : Json) : Except String (Array Json) := j.getArr?

/-- Part `i` of an array. -/
def part (a : Array Json) (i : Nat) : Except String Json := match a[i]? with
  | some x => .ok x
  | none => .error s!"missing part {i}: {(Json.arr a).compress}"

/-- A value from its JSON form. -/
def valOfJson (j : Json) : Except String Val := do
  let a ← parts j
  match ← (← part a 0).getStr? with
  | "undef" => return .undef
  | "null" => return .null
  | "nan" => return .nan
  | "bool" => return .bool (← (← part a 1).getBool?)
  | "num" => return .num (← (← part a 1).getInt?)
  | "str" => return .str (← (← part a 1).getStr?)
  | "obj" => return .obj (← (← part a 1).getBool?)
  | "err" => return .err (← (← part a 1).getStr?)
  | k => throw s!"unknown value {k}"

/-- An expression from its JSON form, of depth at most the first argument. -/
def exOfJson : Nat → Json → Except String Ex
  | 0, _ => .error "expression too deep"
  | n + 1, j => do
    let a ← parts j
    let nat (i : Nat) := do (← part a i).getNat?
    let ex (i : Nat) := do exOfJson n (← part a i)
    match ← (← part a 0).getStr? with
    | "lit" => return .lit (← valOfJson (← part a 1))
    | "func" => return .func (← (← part a 1).getBool?) (← nat 2)
    | "sv" => return .sv (← nat 1)
    | "dv" => return .dv (← nat 1)
    | "cell" => return .cell (← nat 1)
    | "this" => return .this
    | "tracking" => return .tracking
    | "mkEffect" => return .mkEffect
    | "out" => return .out (← (← part a 1).getStr?) (← ex 2)
    | "fail" => return .fail (← ex 1)
    | "call" => return .call (← ex 1)
    | "tagged" => return .tagged (← ex 1)
    | "pick" => return .pick (← ex 1)
    | "new" => return .new_
    | "setS" => return .setS (← nat 1) (← ex 2)
    | "setC" => return .setC (← nat 1) (← ex 2)
    | "incr" => return .incr (← nat 1)
    | "seq" => return .seq (← ex 1) (← ex 2)
    | "cond" => return .cond (← ex 1) (← ex 2) (← ex 3)
    | "fire" => return .fire (← nat 1) (← (← part a 2).getStr?)
    | k => throw s!"unknown expression {k}"

/-- An expression from its JSON form. -/
def ex (j : Json) : Except String Ex := exOfJson 100 j

/-- An attribute value from its JSON form. -/
def attrV (j : Json) : Except String AttrV := do
  let a ← parts j
  match ← (← part a 0).getStr? with
  | "text" => return .text (← valOfJson (← part a 1))
  | "ex" => return .ex (← ex (← part a 1))
  | k => throw s!"unknown attribute value {k}"

/-- An item of a start tag from its JSON form. -/
def item (j : Json) : Except String Item := do
  let a ← parts j
  match ← (← part a 0).getStr? with
  | "attr" => return .attr (← (← part a 1).getStr?) (← attrV (← part a 2))
  | "spread" =>
    let ps ← (← parts (← part a 1)).toList.mapM fun p => do
      let b ← parts p
      return (← (← part b 0).getStr?, ← attrV (← part b 1))
    return .spread ps
  | k => throw s!"unknown item {k}"

/-- An operation from its JSON form. -/
def op (j : Json) : Except String Op := do
  let a ← parts j
  match ← (← part a 0).getStr? with
  | "create" =>
    let parent ← match ← part a 2 with
      | .null => pure none
      | p => some <$> p.getNat?
    return .create ⟨← (← part a 1).getBool?, parent, ← (← parts (← part a 3)).toList.mapM item⟩
  | "effect" => return .effect (← ex (← part a 1))
  | "text" => return .text (← ex (← part a 1))
  | "run" => return .run (← ex (← part a 1))
  | "listen" =>
    return .listen (← (← part a 1).getNat?) (← (← part a 2).getStr?) (← (← part a 3).getBool?)
      (← (← part a 4).getStr?)
  | "flush" => return .flush
  | k => throw s!"unknown operation {k}"

/-- A value as the generated tests show it. -/
def showV : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .nan => "NaN"
  | .str s => s
  | .fn _ => "function"
  | .obj _ => "object"
  | .el x => s!"element {x}"
  | .err c => s!"error {c}"

/-- What an operation logged, without the instrumentation. -/
def logged (l : List Obs) : List String := l.filterMap fun
  | .out l v => some s!"{l}: {showV v}"
  | .native l => some s!"native {l}"
  | _ => none

/-- Whether an observation is a warning. -/
def isWarn : Obs → Bool
  | .warn .. => true
  | _ => false

/-- The fuel of an operation. -/
def fuel : Nat := 3000

/-- Runs one operation and shows what it did. -/
def stepShown (P : Pr) (r : St × List Json) (o : Op) : Except String (St × List Json) :=
  let s := step P fuel r.1 o
  let l := s.log.drop r.1.log.length
  if s.oof then .error "out of fuel"
  else if l.contains .unspecified then .error "implementation-defined"
  else .ok (s, r.2 ++ [Json.mkObj [("log", toJson (logged l)), ("warnings", toJson (l.filter isWarn).length),
    ("errors", toJson ((s.errs.drop r.1.errs.length).map showV))]])

/-- A function of numbers from a list. -/
def nth {α : Type} (d : α) (l : List α) (i : Nat) : α := l[i]?.getD d

/-- `event-handlers` (sec-annex-d-core-executable). -/
def eventHandlers : SvelteCore.Command where
  name := "event-handlers"
  summary := "the evaluation of handler expressions and the calls of handler functions of a program"
  run j := do
    let list (k : String) := do return (← parts (← j.getObjVal? k)).toList
    let P : Pr :=
      { bodies := nth (.lit .undef) (← (← list "bodies").mapM ex)
        ders := nth (.lit .undef) (← (← list "deriveds").mapM ex)
        src := nth .undef (← (← list "state").mapM valOfJson)
        cells := nth .undef (← (← list "variables").mapM valOfJson)
        dev := ← (← j.getObjVal? "dev").getBool?
        memo := ← (← j.getObjVal? "memo").getBool? }
    let ops ← (← list "ops").mapM op
    let r ← ops.foldlM (stepShown P) (P.init, [])
    let attrs := (List.range r.1.ne).map fun x => match r.1.els x with
      | some el => el.prev.map fun (p : String × Val) =>
          Json.arr #[p.1, match el.dom.attrs p.1 with | some v => toJson (showV v) | none => .null]
      | none => []
    return Json.mkObj [("steps", Json.arr r.2.toArray), ("attributes", toJson attrs)]

end SvelteRender.Pkg12Events04.Cmd
