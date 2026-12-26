/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the subcommand `spring-class` of `svelte-model`
  (sec-annex-d-core-executable). It runs `construct` and `step`, the functions that the theorems are about.

  Input: { "value": v, "options": o, "ops": [op, ...] } with
    v   {"n": t} for a Number t (as in `easing-double`: "NaN", "Infinity", "-Infinity", "0", "-0" or [m, e]),
        {"date": t}, {"undef": true}, null, true, false, a string, {"fn": name}, an array of values, {"obj": [[key, v], ...]}
    o   missing (undefined), null, or a list [[key, v], ...] of properties
    op  ["set", now, v, o] (without o: no options), ["assign", property, now, v], ["read", property],
        ["frame", now], ["micro"], with times written like t
  Output: "TypeError" if the constructor throws, or { "log": [entry, ...] } with the entry
    { "out": null | {"promise": d} | {"value": v} | "TypeError" | "Error" | "shape", "current": v, "target": v,
      "moving": b, "proms": [state, ...], "reads": [key, ...] } for the state after each operation; "reads" is the properties
    that a `set` reads from its options (`setReads`), and empty for the other operations.
  The input "accessors" gives the table `accessor`: [[property, whether it has a setter], ...].
-/
import SvelteStdlib.Pkg21StdlibMotion01Command
import SvelteStdlib.Pkg21StdlibMotion07Reads

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Lean Pkg21StdlibMotion01

/-- A String of digits with at most one ".", as a Number; NaN for the others. The tests use no other
    Strings as Numbers. (sec-annex-d-stdlib-javascript) -/
def strNum (s : String) : Dbl :=
  match (s.splitOn ".").map (fun p => (p, p.toNat?)) with
  | [(_, some n)] => litD n 0
  | [(_, some n), (q, some f)] => litD (n * 10 ^ q.length + f) q.length
  | _ => .nan

/-- The parameter of the command: ToNumber of Strings, and NaN for functions, Arrays and objects. (sec-annex-d-stdlib-javascript) -/
def tableJs : Js := ⟨fun | .str s => strNum s | _ => .nan⟩

/-- A value of the input (sec-annex-d-core-executable). -/
partial def parseVal (j : Json) : Except String Val :=
  match j with
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | .arr xs => return .arr (← xs.toList.mapM parseVal)
  | j =>
    if let .ok n := j.getObjVal? "n" then return .num (← parseD n)
    else if let .ok n := j.getObjVal? "date" then return .date (← parseD n)
    else if let .ok (.str s) := j.getObjVal? "fn" then return .fn s
    else if let .ok (.arr kvs) := j.getObjVal? "obj" then
      return .obj (← kvs.toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← parseVal (← p.getArrVal? 1)))
    else if let .ok _ := j.getObjVal? "undef" then .ok .undef
    else .error s!"no value: {j.compress}"

/-- The JSON form of a value (sec-annex-d-core-executable). -/
partial def Val.json : Val → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num x => Json.mkObj [("n", x.json)]
  | .str s => .str s
  | .fn s => Json.mkObj [("fn", s)]
  | .date t => Json.mkObj [("date", t.json)]
  | .arr xs => .arr (xs.map Val.json).toArray
  | .obj kvs => Json.mkObj [("obj", .arr (kvs.map fun p => .arr #[.str p.1, p.2.json]).toArray)]

/-- An options argument (sec-annex-d-core-executable). -/
def parseArg (j : Option Json) : Except String Arg :=
  match j with
  | none => .ok .undef
  | some .null => .ok .null
  | some j => do
    match ← parseVal (Json.mkObj [("obj", j)]) with
    | .obj kvs => return .obj fun k => (key? (.obj kvs) k).getD .undef
    | _ => .error "no options"

/-- A property (sec-spring-accessors). -/
def parseSlot : String → Except String Slot
  | "current" => .ok .current
  | "target" => .ok .target
  | "stiffness" => .ok .stiffness
  | "damping" => .ok .damping
  | "precision" => .ok .precision
  | s => .error s!"no property: {s}"

/-- An operation of the input (sec-annex-d-core-executable). -/
def parseOp (j : Json) : Except String Op := do
  match (← j.getArr?).toList with
  | .str "set" :: t :: v :: o => return .set (← parseD t) (← parseVal v) (← parseArg o.head?)
  | [.str "assign", .str a, t, v] => return .assign (← parseSlot a) (← parseD t) (← parseVal v)
  | [.str "read", .str a] => return .read (← parseSlot a)
  | [.str "frame", t] => return .frame (← parseD t)
  | [.str "micro"] => return .micro
  | _ => .error s!"no operation: {j.compress}"

/-- The result of an operation (sec-annex-d-core-executable). -/
def Out.json : Out → Json
  | .none => .null
  | .promise d => Json.mkObj [("promise", d)]
  | .value v => Json.mkObj [("value", v.json)]
  | .typeError => "TypeError"
  | .failed .throws => "Error"
  | .failed .shape => "shape"

/-- The state of a promise (sec-annex-d-core-executable). -/
def PState.json : PState → Json
  | .pending => "pending"
  | .fulfilled => "fulfilled"
  | .rejected => "rejected"

/-- The properties of its options that an operation reads. (sec-spring-set) -/
def readsOf (w : St) : Op → List String
  | .set now v o => (setReads w now v o).2
  | _ => []

/-- The table of sec-spring-accessors: the properties, and whether they have a setter. -/
def accessorTable : Json :=
  .arr <| [("current", Slot.current), ("target", .target), ("stiffness", .stiffness), ("damping", .damping), ("precision", .precision)].toArray.map
    fun p => .arr #[.str p.1, .bool (accessor p.2).set.isSome]

/-- The entries of the log (sec-annex-d-core-executable). -/
def logOf (w : St) : List Op → List Json
  | [] => []
  | op :: ops =>
    let r := step tableJs w op
    Json.mkObj [("out", r.2.json), ("current", (r.1.read .current).json), ("target", (r.1.read .target).json),
      ("moving", r.1.moving), ("proms", .arr (r.1.proms.map PState.json).toArray),
      ("reads", .arr ((readsOf w op).map Json.str).toArray)] :: logOf r.1 ops

/-- The subcommand `spring-class` (sec-annex-d-core-executable). -/
def springClass (j : Json) : Except String Json := do
  let v ← parseVal (← j.getObjVal? "value")
  let o ← parseArg (j.getObjVal? "options").toOption
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM parseOp
  match construct v o with
  | none => return "TypeError"
  | some w => return Json.mkObj [("log", .arr (logOf w ops).toArray)]

/-- A list of programs (sec-annex-d-core-executable). -/
def springClasses (j : Json) : Except String Json :=
  match j with
  | .arr js => return .arr (← js.mapM springClass)
  | .str "accessors" => return accessorTable
  | j => springClass j

/-- The subcommands of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "spring-class", summary := "programs over one Spring in IEEE 754 double arithmetic: constructor, accessors, set, animation frames and promises",
     run := springClasses }]

end Pkg21StdlibMotion07
end SvelteStdlib
