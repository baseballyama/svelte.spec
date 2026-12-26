/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: the command `store-assignments`, which runs `runProg` of
  Pkg03Scoping06.lean on a program.

    { "dev", "fixed", "eager", "shortSet", "unwind": boolean, "stores": [STORE], "objects": [OBJ], "signals": [VAL],
      "locals": [VAL], "subs": [SUB], "legacy": boolean, "decls": [DECL], "items": [ITEM], "props": [[ROOT, [KEY]]],
      "effects": [EXPR], "ops": [[OP]] }
    STORE  { "init": VAL, "writable": boolean, "first": [VAL], "ret": RET } | null (as for `store-subscriptions`)
    OBJ    { "array": [VAL] } | { "object": [[KEY, VAL]] }
    SUB    { "inst": i, "ref": VAL | { "sig": k } | { "var": x } } (the store name of `$n`)
    DECL   { "kind": "let" | "const" | "var", "module": boolean, "prop": boolean, "used": boolean }: with "decls", the
           store names are those of a component in the mode "legacy", and Comp.ref says where `$n` gets its store
           (the signal n or the variable n); the code of the component is that of the effects and operations
    ITEM   { "block": b, "key": KEY, "path": [KEY] }; its store is that of the collection of the each block b
    ROOT   { "sub": n } | { "loc": x } | { "sig": k } | { "name": n } | { "item": b } | { "prop": p }
    EXPR   ["lit", VAL] | ["get", ROOT] | ["mem", EXPR, KEY] | ["assign", OP, ROOT, [KEY], EXPR]
           | ["update", "++" | "--", prefix, ROOT, [KEY]] | ["destr", PAT, EXPR] | ["for", "of" | "in", PAT, EXPR, EXPR]
           | ["seq", EXPR, ...] | ["say", EXPR] | ["set", store, EXPR] | ["each", b, EXPR] | ["comp", i, EXPR]
    PAT    { "to": [ROOT, [KEY]] } | { "default": [PAT, EXPR] } | { "arr": [PAT | null | { "rest": PAT }] }
           | { "obj": [[KEY, PAT] | { "rest": PAT }] }
    OP     { "run": EXPR } | { "input": [ROOT, [KEY], VAL] } | { "mount": effect } | { "close": i } | "flush"
    VAL    null | boolean | integer | string | { "undef": true } | { "nan": true } | { "negz": true } | { "big": n }
           | { "obj": n } | { "store": n }

  Stores and objects are both objects: the object n of the program is the object 100 + n of the model, and the
  store n is the object n. The output has for each list of operations the calls of `subscribe`, of unsubscribers and of
  `set`, the logged texts, and the exceptions that nothing catches.
-/
import SvelteStdlib.Pkg03Scoping06Legacy
import SvelteStdlib.Pkg03Scoping05Command

namespace SvelteStdlib
namespace Pkg03Scoping06
namespace Cmd

open Lean (Json)
open Pkg03Scoping05 (Val Exn Store SCode Ev St)

/-! ## The oracle of the executable -/

def Num.add : Num → Num → Num
  | .nan, _ => .nan
  | _, .nan => .nan
  | .negz, y => y
  | x, .negz => x
  | .int a, .int b => .int (a + b)

def Num.mul : Num → Num → Num
  | .nan, _ => .nan
  | _, .nan => .nan
  | .negz, .negz => .int 0
  | .negz, .int b => if b < 0 then .int 0 else .negz
  | .int a, .negz => if a < 0 then .int 0 else .negz
  | .int a, .int b => if a * b = 0 && (a < 0 || b < 0) then .negz else .int (a * b)

def strNum (s : String) : Num :=
  let t := s.trimAscii.toString
  if t.isEmpty then .int 0 else if t = "-0" then .negz else match t.toInt? with | some n => .int n | none => .nan

def primText : JV → String
  | .obj _ => "[object Object]"
  | .big n => toString n
  | .num .negz => "0"
  | v => text (fun _ => ⟨none, []⟩) 0 v

def base : Js where
  bin _ _ _ := .error .typeError
  strNum := strNum
  prim _ := .ok (.str "[object Object]")
  add := Num.add

/-- The operators `+`, `-` and `*` on integers, BigInts and strings. -/
def binOp (op : String) (a b : JV) : Except Exn JV := do
  let isText := fun v => match v with | .str _ => true | .obj _ => true | _ => false
  if op = "+" && (isText a || isText b) then return .str (primText a ++ primText b)
  match ← toNumeric base a, ← toNumeric base b with
  | .num x, .num y =>
    match op with
    | "+" => return .num (Num.add x y)
    | "-" => return .num (Num.add x (Num.mul (.int (-1)) y))
    | "*" => return .num (Num.mul x y)
    | _ => throw (.code "unsupported")
  | .big x, .big y =>
    match op with
    | "+" => return .big (x + y)
    | "-" => return .big (x - y)
    | "*" => return .big (x * y)
    | _ => throw (.code "unsupported")
  | _, _ => throw .typeError

def js : Js := { base with bin := binOp }

/-! ## Programs -/

def firstObject : Nat := 100

def valOf (j : Json) : Except String JV :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num n => if n.exponent = 0 then pure (.num (.int n.mantissa)) else throw "not an integer"
  | j =>
    if (j.getObjVal? "undef").isOk then pure .undef
    else if (j.getObjVal? "nan").isOk then pure (.num .nan)
    else if (j.getObjVal? "negz").isOk then pure (.num .negz)
    else if let .ok n := j.getObjValAs? Int "big" then pure (.big n)
    else if let .ok n := j.getObjValAs? Nat "obj" then pure (.obj (firstObject + n))
    else if let .ok n := j.getObjValAs? Nat "store" then pure (.obj n)
    else throw s!"bad value {j.compress}"

def listOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f

def optList {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String (List α) :=
  match j.getObjVal? k with
  | .ok l => listOf f l
  | .error _ => pure []

def flag (j : Json) (k : String) (d : Bool) : Bool := (j.getObjValAs? Bool k).toOption.getD d

def rootOf (j : Json) : Except String Root := do
  if let .ok n := j.getObjValAs? Nat "sub" then return .base (.sub n)
  if let .ok n := j.getObjValAs? Nat "loc" then return .base (.loc n)
  if let .ok n := j.getObjValAs? Nat "sig" then return .base (.sig n)
  if let .ok n := j.getObjValAs? Nat "name" then return .base (.name n)
  if let .ok n := j.getObjValAs? Nat "item" then return .base (.item n)
  if let .ok n := j.getObjValAs? Nat "prop" then return .prop n
  throw s!"bad root {j.compress}"

def baseOf (j : Json) : Except String Base := do
  match ← rootOf j with
  | .base b => pure b
  | .prop _ => throw "a prop is no place of the parent"

def pathOf (j : Json) : Except String (List String) := listOf (·.getStr?) j

def opOf : String → AOp
  | "=" => .eq
  | "&&=" => .and
  | "||=" => .or
  | "??=" => .nullish
  | s => .bin (s.dropEnd 1).toString

def tooDeep {α : Type} : Except String α := throw "the program is nested too deeply"

mutual

def exprOf : Nat → Json → Except String Expr
  | 0, _ => tooDeep
  | d + 1, j => do
    let l := (← j.getArr?).toList
    match l with
    | [] => throw "an empty expression"
    | t :: a =>
      match ← t.getStr?, a with
      | "lit", [v] => return .lit (← valOf v)
      | "get", [r] => return .get (← rootOf r)
      | "mem", [e, k] => return .mem (← exprOf d e) (← k.getStr?)
      | "assign", [o, r, p, e] => return .assign (opOf (← o.getStr?)) (← rootOf r) (← pathOf p) (← exprOf d e)
      | "update", [o, pre, r, p] => return .update ((← o.getStr?) = "++") (← pre.getBool?) (← rootOf r) (← pathOf p)
      | "destr", [p, e] => return .destr (← patOf d p) (← exprOf d e)
      | "for", [k, p, e, b] => return .forHead ((← k.getStr?) = "in") (← patOf d p) (← exprOf d e) (← exprOf d b)
      | "seq", es => match (← es.mapM (exprOf d)).reverse with
        | [] => return .lit .undef
        | e :: es => return es.foldl (fun acc e => .seq e acc) e
      | "say", [e] => return .say (← exprOf d e)
      | "set", [s, e] => return .set (← s.getNat?) (← exprOf d e)
      | "each", [b, e] => return .each (← b.getNat?) (← exprOf d e)
      | "comp", [i, e] => return .comp (← i.getNat?) (← exprOf d e)
      | _, _ => throw s!"bad expression {j.compress}"

def patOf : Nat → Json → Except String Pat
  | 0, _ => tooDeep
  | d + 1, j => do
    if let .ok l := j.getObjVal? "to" then return .tgt (← rootOf (← l.getArrVal? 0)) (← pathOf (← l.getArrVal? 1))
    if let .ok l := j.getObjVal? "default" then return .dflt (← patOf d (← l.getArrVal? 0)) (← exprOf d (← l.getArrVal? 1))
    if let .ok l := j.getObjVal? "arr" then
      return .arr (← (← l.getArr?).toList.foldrM (fun x acc => do
        if x.isNull then return .skip acc
        if let .ok p := x.getObjVal? "rest" then return .rest (← patOf d p)
        return .elem (← patOf d x) acc) .nil)
    if let .ok l := j.getObjVal? "obj" then
      return .obj (← (← l.getArr?).toList.foldrM (fun x acc => do
        if let .ok p := x.getObjVal? "rest" then return .rest (← patOf d p)
        return .prop (← (← x.getArrVal? 0).getStr?) (← patOf d (← x.getArrVal? 1)) acc) .nil)
    throw s!"bad pattern {j.compress}"

end

def expr : Json → Except String Expr := exprOf 50

def operOf (j : Json) : Except String Op := do
  if j == .str "flush" then return .flush
  if let .ok e := j.getObjVal? "run" then return .code (← expr e)
  if let .ok n := j.getObjValAs? Nat "mount" then return .mount n
  if let .ok n := j.getObjValAs? Nat "close" then return .close n
  let l ← j.getObjVal? "input"
  return .input ⟨← baseOf (← l.getArrVal? 0), ← pathOf (← l.getArrVal? 1)⟩ (← valOf (← l.getArrVal? 2))

def storeOf (j : Json) : Except String (Option (Val × Store)) := do
  if j.isNull then return none
  let init := enc (← valOf (← j.getObjVal? "init"))
  if flag j "writable" false then return some (init, Pkg03Scoping05.writable)
  let first ← match j.getObjVal? "first" with
    | .ok l => some <$> listOf (fun v => enc <$> valOf v) l
    | .error _ => pure none
  let r ← Pkg03Scoping05.Cmd.retOf ((j.getObjValAs? String "ret").toOption.getD "function")
  return some (init, Pkg03Scoping05.Cmd.custom [] first r)

def objOf (j : Json) : Except String Obj := do
  if let .ok l := j.getObjVal? "array" then return arrayObj (← listOf valOf l)
  return ⟨none, ← listOf (fun p => do return (← (← p.getArrVal? 0).getStr?, ← valOf (← p.getArrVal? 1))) (← j.getObjVal? "object")⟩

def refOf (j : Json) : Except String Ref := do
  if let .ok k := j.getObjValAs? Nat "sig" then return .sig k
  if let .ok x := j.getObjValAs? Nat "var" then return .var x
  return .const (enc (← valOf j))

def subOf (j : Json) : Except String (Nat × Ref) := do
  return ((j.getObjValAs? Nat "inst").toOption.getD 0, ← refOf ((j.getObjVal? "ref").toOption.getD .null))

def declOf (j : Json) : Except String Decl := do
  let kind ← match (j.getObjValAs? String "kind").toOption.getD "let" with
    | "let" => pure Kind.let_
    | "const" => pure Kind.const_
    | "var" => pure Kind.var_
    | k => throw s!"bad kind {k}"
  return ⟨kind, flag j "module" false, flag j "prop" false, flag j "used" false⟩

def itemOf (j : Json) : Except String Item := do
  return ⟨← j.getObjValAs? Nat "block", ← j.getObjValAs? String "key", ← pathOf (← j.getObjVal? "path"), none⟩

def placeOf (j : Json) : Except String Place := do return ⟨← baseOf (← j.getArrVal? 0), ← pathOf (← j.getArrVal? 1)⟩

def Op.code : Op → Option Expr
  | .code e => some e
  | _ => none

/-- What a call of `set` received: an object of the program by its number. -/
def argText (objects : Nat) (v : JV) : String :=
  match v with
  | .obj o => if firstObject ≤ o && o < firstObject + objects then s!"object {o - firstObject}" else if o < firstObject then s!"store {o}" else "new object"
  | v => text (fun _ => ⟨none, []⟩) 0 v

def evJson (objects : Nat) (st : St) : Ev → Option Json
  | .sub _ _ _ s => some (.arr #["subscribe", s])
  | .peek _ s => some (.arr #["subscribe", s])
  | .unsub h _ => some (.arr #["unsubscribe", (st.sub h).s])
  | .setCall s v => some (.arr #["set", s, argText objects (dec v)])
  | .say v => some (.arr #["log", argText objects (dec v)])
  | .threw (.user v) => some (.arr #["threw", argText objects (dec v)])
  | _ => none

def main (j : Json) : Except String Json := do
  let stores ← optList storeOf j "stores"
  let objects ← optList objOf j "objects"
  let sigs ← optList valOf j "signals"
  let locals ← optList valOf j "locals"
  let subs ← optList subOf j "subs"
  let decls ← optList declOf j "decls"
  let items ← optList itemOf j "items"
  let props ← optList placeOf j "props"
  let effs ← optList expr j "effects"
  let steps ← listOf (listOf operOf) (← j.getObjVal? "ops")
  let get := fun s => (stores[s]?).bind id
  let none' : Store := ⟨fun _ => .ret .nullish, fun _ => .ret .nullish, fun _ => .ret .nullish⟩
  let E : Env := {
    cfg := {
      dev := flag j "dev" true, fixed := flag j "fixed" true, eager := flag j "eager" true
      callable := fun o => (get o).isSome
      sto := fun o => ((get o).map (·.2)).getD none'
      nDer := 0, der := fun _ => .ret .undef, nEff := 0, eff := fun _ => .ret .undef, tear := fun _ => none, life := fun _ _ => [], limit := 1 }
    js := js, shortSet := flag j "shortSet" true, unwind := flag j "unwind" false
    sub := fun n => let s := (subs[n]?).getD (0, .const .undef); ⟨s.1, n, s.2⟩
    item := fun b => (items[b]?).getD ⟨0, "0", [], none⟩
    prop := fun p => (props[p]?).getD ⟨.loc 0, []⟩
    nEff := effs.length, eff := fun e => (effs[e]?).getD (.lit .undef), limit := 20 }
  let comp : Comp := { legacy := flag j "legacy" false, decl := fun n => (decls[n]?).getD ⟨.const_, false, false, false⟩
                       code := effs ++ steps.flatten.filterMap Op.code }
  let E := E.items comp.code
  let E := if decls.isEmpty then E else comp.env E
  let w0 := start (fun i => enc ((sigs[i]?).getD .undef)) (fun s => ((get s).map (·.1)).getD .undef)
    (fun o => (objects[o - firstObject]?).getD ⟨none, []⟩) (firstObject + objects.length) (fun x => (locals[x]?).getD .undef)
  let (out, _) := steps.foldl (init := (#[], w0)) fun (out, w) ops =>
    let w' := runProg E ops w
    let new := (w'.st.log.take (w'.st.log.length - w.st.log.length)).reverse
    (out.push (Json.arr (new.filterMap (evJson objects.length w'.st)).toArray), w')
  return .arr out

end Cmd

/-- The command of this package. -/
def commands : List SvelteCore.Command :=
  [{ name := "store-assignments", summary := "run a program that assigns store subscriptions and log the calls of the stores and the values",
     run := Cmd.main }]

end Pkg03Scoping06
end SvelteStdlib
