/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: the command `store-subscriptions`, which runs
  the function `runOps` of Pkg03Scoping05.lean on a program.

    { "dev": boolean, "fixed": boolean, "eager": boolean, "signals": [VAL], "stores": [STORE],
      "deriveds": [[INS]], "effects": [EFFECT], "ops": [[OP]] }
    STORE   { "init": VAL, "writable": boolean, "first": [VAL], "ret": RET, "reads": [signal] } | null
            (`first`: the values passed during `subscribe`, without it the current value; null: an object
            without a callable `subscribe`)
    RET     "function" | "object" | "both" (a function with a method unsubscribe) | "nullish"
    EFFECT  { "code": [INS], "tear": [INS], "life": { "true": [LIFE], "false": [LIFE] } }
    INS     { "log": [i, n, REF] } (evaluate the store subscription n of instance i, and log the value or the
            error) | { "use": [i, n, REF] } | { "der": d } (log a derived) | { "set": [store, VAL] }
            | { "assign": [i, n, signal, VAL] } | { "put": [signal, VAL] } | { "say": VAL }
            | { "ret": signal } | { "get": [i, n, REF] } (the value is the result)
    REF     VAL | { "sig": signal } (the value of a state variable)
    LIFE    { "mount": e } | { "stop": e } | { "close": i } | { "code": [INS] }
    OP      LIFE | "flush"
    VAL     null | boolean | integer | string | { "undef": true } | { "nan": true } | { "negz": true } | { "obj": n }

  The output has for each list of operations the events that can be observed: calls of `subscribe`, of
  unsubscribers and of `set`, logged values and exceptions that nothing catches.
-/
import SvelteStdlib.Pkg03Scoping05Writable
import SvelteCore.Command

namespace SvelteStdlib
namespace Pkg03Scoping05
namespace Cmd

open Lean (Json)

def valOf (j : Json) : Except String Val :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num n => if n.exponent = 0 then pure (.num n.mantissa) else throw "not an integer"
  | j =>
    if (j.getObjVal? "undef").isOk then pure .undef
    else if (j.getObjVal? "nan").isOk then pure .nan
    else if (j.getObjVal? "negz").isOk then pure .negz
    else if let .ok n := j.getObjValAs? Nat "obj" then pure (.obj n)
    else throw s!"bad value {j.compress}"

def valJson : Val → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .negz => Json.mkObj [("negz", true)]
  | .nan => Json.mkObj [("nan", true)]
  | .str s => .str s
  | .obj n => Json.mkObj [("obj", n)]

/-- The name of an exception, as the tests log it. -/
def exnVal : Exn → Val
  | .user v => v
  | .typeError => .str "TypeError"
  | .code c => .str c
  | .cyclic => .str "cyclic"

/-- A store given by data: the signals that `subscribe` reads, the values that it passes (the current
    one if `first` is `none`), and what it returns. `set` stores every value and passes it. -/
def custom (reads : List Nat) (first : Option (List Val)) (r : Ret) : Store where
  subscribe h :=
    let rec pass : List Val → SCode
      | [] => .ret r
      | v :: vs => .run h v fun _ => pass vs
    let rec readAll : List Nat → SCode
      | [] => .opens fun l => .hold (l ++ [h]) (.cur fun c => pass (first.getD [c]))
      | i :: is => .read i fun _ => readAll is
    readAll reads
  unsub h := .opens fun l => .hold (l.filter (· ≠ h)) (.ret .nullish)
  set v := .keep v (.opens fun l => callAll v l)

def listOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def optList {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String (List α) :=
  match j.getObjVal? k with
  | .ok l => listOf f l
  | .error _ => pure []

def nat3 (l : Json) : Except String (Nat × Nat × Json) := do
  return (← (← l.getArrVal? 0).getNat?, ← (← l.getArrVal? 1).getNat?, ← l.getArrVal? 2)

/-- The rest of the code after an operation: an exception ends the code. -/
def next (k : Val → Code) : Res → Code
  | .ok v => k v
  | .err e => .throw (exnVal e)

/-- The value of a REF. -/
def withRef (j : Json) (k : Val → Code) : Except String Code :=
  match j.getObjValAs? Nat "sig" with
  | .ok i => pure (.act (.sig i) (next k))
  | .error _ => do let v ← valOf j; pure (k v)

def codeOf : List Json → Except String Code
  | [] => pure (.ret .undef)
  | j :: js => do
    if let .ok l := j.getObjVal? "log" then
      let k ← codeOf js
      let (i, n, r) ← nat3 l
      return ← withRef r fun v => .act (.store i n v) fun
        | .ok w => .act (.say w) fun _ => k
        | .err e => .act (.say (exnVal e)) fun _ => k
    if let .ok l := j.getObjVal? "use" then
      let k ← codeOf js
      let (i, n, r) ← nat3 l
      return ← withRef r fun v => .act (.store i n v) (next fun _ => k)
    if let .ok l := j.getObjVal? "get" then
      let (i, n, r) ← nat3 l
      return ← withRef r fun v => .act (.store i n v) (next .ret)
    if let .ok i := j.getObjValAs? Nat "ret" then return .act (.sig i) (next .ret)
    let k ← codeOf js
    if let .ok d := j.getObjValAs? Nat "der" then
      return .act (.der d) fun
        | .ok w => .act (.say w) fun _ => k
        | .err e => .act (.say (exnVal e)) fun _ => k
    if let .ok l := j.getObjVal? "set" then
      return .act (.set (← (← l.getArrVal? 0).getNat?) (← valOf (← l.getArrVal? 1))) (next fun _ => k)
    if let .ok l := j.getObjVal? "put" then
      return .act (.put (← (← l.getArrVal? 0).getNat?) (← valOf (← l.getArrVal? 1))) (next fun _ => k)
    if let .ok l := j.getObjVal? "assign" then
      let (i, n, x) ← nat3 l
      return .act (.assign i n (← x.getNat?) (← valOf (← l.getArrVal? 3))) (next fun _ => k)
    if let .ok v := j.getObjVal? "say" then return .act (.say (← valOf v)) fun _ => k
    throw s!"bad instruction {j.compress}"

def codeOfJson (j : Json) : Except String Code := do codeOf (← j.getArr?).toList

def lifeOf (j : Json) : Except String Life := do
  if let .ok e := j.getObjValAs? Nat "mount" then return .mount e
  if let .ok e := j.getObjValAs? Nat "stop" then return .stop e
  if let .ok i := j.getObjValAs? Nat "close" then return .close i
  return .code (← codeOfJson (← j.getObjVal? "code"))

def opOf (j : Json) : Except String Op := do
  if j == .str "flush" then return .flush
  return .life (← lifeOf j)

def retOf : String → Except String Ret
  | "function" => pure (.obj ⟨true, .falsy⟩)
  | "object" => pure (.obj ⟨false, .method⟩)
  | "both" => pure (.obj ⟨true, .method⟩)
  | "nullish" => pure .nullish
  | s => throw s!"bad result {s}"

def storeOf (j : Json) : Except String (Option (Val × Store)) := do
  if j.isNull then return none
  let init ← valOf (← j.getObjVal? "init")
  if (j.getObjValAs? Bool "writable").toOption.getD false then return some (init, writable)
  let first ← match j.getObjVal? "first" with
    | .ok l => some <$> listOf valOf l
    | .error _ => pure none
  let r ← retOf ((j.getObjValAs? String "ret").toOption.getD "function")
  return some (init, custom (← optList (·.getNat?) j "reads") first r)

structure Eff where
  code : Code
  tear : Option Code
  yes : List Life
  no : List Life

def effOf (j : Json) : Except String Eff := do
  let life := (j.getObjVal? "life").toOption.getD (Json.mkObj [])
  let tear ← match j.getObjVal? "tear" with
    | .ok t => some <$> codeOfJson t
    | .error _ => pure none
  return ⟨← codeOfJson (← j.getObjVal? "code"), tear, ← optList lifeOf life "true", ← optList lifeOf life "false"⟩

def evJson (sub : Nat → Sub) : Ev → Option Json
  | .sub _ _ _ s => some (.arr #["subscribe", s])
  | .peek _ s => some (.arr #["subscribe", s])
  | .unsub h t => some (.arr #["unsubscribe", (sub h).s, t.isSome])
  | .setCall s v => some (.arr #["set", s, valJson v])
  | .say v => some (.arr #["log", valJson v])
  | .threw e => some (.arr #["threw", valJson (exnVal e)])
  | _ => none

def main (j : Json) : Except String Json := do
  let flag := fun k d => (j.getObjValAs? Bool k).toOption.getD d
  let sigs ← optList valOf j "signals"
  let stores ← optList storeOf j "stores"
  let ders ← optList codeOfJson j "deriveds"
  let effs ← optList effOf j "effects"
  let none' : Store := ⟨fun _ => .ret .nullish, fun _ => .ret .nullish, fun _ => .ret .nullish⟩
  let get := fun s => (stores[s]?).bind id
  let cfg : Cfg := {
    dev := flag "dev" true, fixed := flag "fixed" true, eager := flag "eager" true
    callable := fun o => (get o).isSome
    sto := fun o => ((get o).map (·.2)).getD none'
    nDer := ders.length, der := fun d => (ders[d]?).getD (.ret .undef)
    nEff := effs.length, eff := fun e => ((effs[e]?).map (·.code)).getD (.ret .undef)
    tear := fun e => (effs[e]?).bind (·.tear)
    life := fun e v => match effs[e]? with
      | some f => if v = .bool true then f.yes else if v = .bool false then f.no else []
      | none => []
    limit := 20 }
  let steps ← listOf (listOf opOf) (← j.getObjVal? "ops")
  let start := init (fun i => (sigs[i]?).getD .undef) (fun s => ((get s).map (·.1)).getD .undef)
  let (out, _) := steps.foldl (init := (#[], start)) fun (out, st) ops =>
    let st' := runOps cfg ops st
    let new := (st'.log.take (st'.log.length - st.log.length)).reverse
    (out.push (Json.arr (new.filterMap (evJson st'.sub)).toArray), st')
  return .arr out

end Cmd

/-- The command of this package. -/
def commands : List SvelteCore.Command :=
  [{ name := "store-subscriptions", summary := "run a program that evaluates store subscriptions and log the calls of the stores and the values",
     run := Cmd.main }]

end Pkg03Scoping05
end SvelteStdlib
