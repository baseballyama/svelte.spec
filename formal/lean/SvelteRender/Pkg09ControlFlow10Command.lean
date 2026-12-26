/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: the subcommand `block-units` of `svelte-model`
  (sec-annex-d-core-executable). It runs `mount` and the operations of the input with the functions of
  `Pkg09ControlFlow10.lean` and returns, for each, the elements of the document with their numbers (two elements
  are the same DOM node only if they have the same number) and the transitions that start.
-/
import SvelteCore.Command
import SvelteRender.Pkg09ControlFlow10

namespace SvelteRender.Pkg09ControlFlow10

open Lean (Json toJson)
open MotionU (UDir)
open Pkg09ControlFlow05 (JV ofS toS sameValueZero)

namespace Cmd

/-- An optional member of an object. -/
def opt {α : Type} (j : Json) (key : String) (dflt : α) (f : Json → Except String α) : Except String α :=
  match j.getObjVal? key with
  | .ok v => f v
  | .error _ => .ok dflt

/-- A list. -/
def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

/-- A value: `null` is undefined; a Boolean; an integer; a String; an array of values; `{num}` is NaN or -0. -/
partial def value (j : Json) : Except String JV := do
  match j with
  | .null => return .undef
  | .bool b => return .bool b
  | .str s => return ofS s
  | .num _ => return .num (.fin (← j.getInt?))
  | .arr xs => return .arr 0 (← xs.toList.mapM value)
  | _ =>
    match ← (← j.getObjVal? "num").getStr? with
    | "NaN" => return .num .nan
    | "-0" => return .num .negZero
    | s => .error s!"unknown number {s}"

/-- The elements of an array. -/
def elements : JV → List JV
  | .arr _ xs => xs
  | _ => []

/-- An expression: `{v}` a variable, `{item}` and `{index}` the element and the index of the item at this depth (0 is
    the outermost), `{of, at}` an element of an array, `{of, is}` a comparison with a value. -/
partial def expr (j : Json) : Except String Expr := do
  if let .ok i := j.getObjVal? "v" then
    let i ← i.getNat?
    return fun sc => sc.vars i
  if let .ok i := j.getObjVal? "item" then
    let i ← i.getNat?
    return fun sc => (sc.items[i]?).elim .undef (·.1)
  if let .ok i := j.getObjVal? "index" then
    let i ← i.getNat?
    return fun sc => (sc.items[i]?).elim .undef (fun x => .num (.fin (x.2 : Int)))
  let e ← expr (← j.getObjVal? "of")
  if let .ok i := j.getObjVal? "at" then
    let i ← i.getNat?
    return fun sc => (elements (e sc)).getD i .undef
  let x ← value (← j.getObjVal? "is")
  return fun sc => .bool (sameValueZero (e sc) x)

/-- A directive (sec-transition-directive-static-semantics). -/
def dirOf (j : Json) : Except String UDir := do
  return ⟨← opt j "in" false (·.getBool?), ← opt j "out" false (·.getBool?),
    ← opt j "global" false (·.getBool?), 0, none⟩

/-- The kind of a block. -/
def kindOf (j : Json) : Except String Kind := do
  let els ← opt j "else" false (·.getBool?)
  match ← (← j.getObjVal? "blk").getStr? with
  | "if" => return .ifs (← list expr (← j.getObjVal? "tests")) els
  | "key" => return .keyb (← expr (← j.getObjVal? "x"))
  | "each" =>
    let e ← expr (← j.getObjVal? "x")
    return .each (fun sc => elements (e sc)) (← opt j "key" none (fun k => return some (← expr k))) els
  | s => .error s!"unknown block {s}"

/-- A list of template nodes: `{text}`, `{el, dirs, kids}`, `{blk, bodies}`, where the first body is the `{:else}`. -/
def tmplOf : Nat → List Json → Except String T
  | _, [] => .ok .nil
  | 0, _ => .error "the template is too deep"
  | n + 1, j :: rest => do
    let next ← tmplOf n rest
    if let .ok e := j.getObjVal? "text" then return .text (← expr e) next
    if let .ok i := j.getObjVal? "el" then
      return .el (← i.getNat?) (← opt j "dirs" [] (list dirOf))
        (← opt j "kids" .nil (fun k => do tmplOf n (← k.getArr?).toList)) next
    let k ← kindOf j
    let bodies ← (← (← j.getObjVal? "bodies").getArr?).toList.mapM
      (fun b => do tmplOf n (← b.getArr?).toList)
    return .slot k (fun i => bodies.getD i .nil) next

/-- The text nodes directly in an element. -/
def ownText : N → String
  | .text _ _ v n => toS v ++ ownText n
  | .el _ _ _ _ n | .slot _ _ _ _ _ n => ownText n
  | _ => ""

/-- The elements in document order: number, id, parent, text, and whether the element is in a unit of an each block
    that is being removed, whose place among the other units is implementation-defined (Annex E). `each`: the
    units are those of an each block. -/
def elements_ (parent : Option Nat) (free each : Bool) : N → List Json
  | .nil => []
  | .text _ _ _ n => elements_ parent free each n
  | .el e id _ a n =>
    Json.mkObj ([("n", toJson e), ("id", toJson id), ("in", toJson parent), ("text", Json.str (ownText a))] ++
      if free then [("free", Json.bool true)] else []) ::
      (elements_ (some e) free false a ++ elements_ parent free each n)
  | .slot _ k _ _ us n =>
    elements_ parent free (match k with | .each _ _ _ => true | _ => false) us ++ elements_ parent free each n
  | .unit _ st a n =>
    elements_ parent (free || (each && st != .on)) false a ++ elements_ parent free each n

/-- The outros that have not finished, with the id of the element. -/
def todos : N → List (Nat × Nat)
  | .nil => []
  | .text _ _ _ n => todos n
  | .el _ _ _ a n => todos a ++ todos n
  | .slot _ _ _ _ us n => todos us ++ todos n
  | .unit _ st a n => (match st with | .leaving _ ts => ts | _ => []) ++ (todos a ++ todos n)

/-- The numbers of the elements with an id of the list. -/
def numbers (xs : List Nat) : N → List Nat
  | .nil => []
  | .text _ _ _ n => numbers xs n
  | .el e id _ a n => (if xs.contains id then [e] else []) ++ (numbers xs a ++ numbers xs n)
  | .slot _ _ _ _ us n => numbers xs us ++ numbers xs n
  | .unit _ _ a n => numbers xs a ++ numbers xs n

/-- The report of an operation with the events `h`. -/
def report (h : List Ev) (W : World) : Json :=
  Json.mkObj [
    ("starts", toJson (h.filterMap fun
      | .intro e _ => some s!"intro {e}"
      | .outro e _ => some s!"outro {e}"
      | _ => none)),
    ("doc", Json.arr (elements_ none false false W.tree).toArray)]

/-- The values of the variables after the writes `[variable, value]`. -/
def writes (vars : Nat → JV) (ws : List (Nat × JV)) : Nat → JV :=
  fun i => ((ws.reverse.find? (·.1 == i)).map (·.2)).getD (vars i)

/-- A write `[variable, value]`. -/
def write (j : Json) : Except String (Nat × JV) := do
  match (← j.getArr?).toList with
  | [v, x] => return (← v.getNat?, ← value x)
  | _ => .error "expected [variable, value]"

/-- The mount and the operations of one input: `{flush}` writes variables; `{ends}` ends the outros of the elements
    with the ids of the list, or all of them (`true`). -/
def runOne (j : Json) : Except String Json := do
  let P ← tmplOf 1000 (← (← j.getObjVal? "prog").getArr?).toList
  let mut vars := writes (fun _ => .undef) (← opt j "env" [] (list write))
  let mut W := mount P vars (← opt j "intro" true (·.getBool?))
  let mut out := #[report W.S.hist W]
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let mut op := Op.ends (todos W.tree)
    if let .ok w := o.getObjVal? "flush" then
      vars := writes vars (← list write w)
      op := .flush vars
    else if let .ok (.arr is) := o.getObjVal? "ends" then
      let es := numbers (← is.toList.mapM (·.getNat?)) W.tree
      op := .ends ((todos W.tree).filter (fun x => es.contains x.1))
    let W' := step W op
    out := out.push (report (W'.S.hist.drop W.S.hist.length) W')
    W := W'
  return Json.mkObj [("ops", Json.arr out)]

end Cmd

/-- The subcommand `block-units` (sec-annex-d-core-executable). -/
def unitsCommand : SvelteCore.Command where
  name := "block-units"
  summary := "the elements of if, key and each blocks after updates, with content that is kept while its outros " ++
    "run or selected again (input: {prog, env, intro, ops} or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match Cmd.runOne x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => Cmd.runOne j

end SvelteRender.Pkg09ControlFlow10
