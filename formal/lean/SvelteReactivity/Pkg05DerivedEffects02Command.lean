/-
  Annex D.1, package 05-derived-effects-02: the command `svelte-model pkg-05-derived-effects-02`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package on a program given
  as JSON:

    { "src": [E...], "der": [D...], "eff": [[S...]...], "ops": [O...] }

  * An expression E is a number, a string, a Boolean, `null` (undefined), {"nan": true}, {"nzero": true} (`-0`),
    {"big": n}, {"sym": true} (a Symbol), {"v": k} (the k-th value of the running function), or {"add": [E, E]},
    {"mod": [E, n]}, {"mul": [E, n]}, {"gt": [E, n]} on integers, or {"if": [E, E, E]}.
  * A function is a list of statements S. Those that have a completion append its value to the values of the
    function: {"get": sig}, {"getU": sig} (inside `untrack`), {"prop": [E, key]}, {"setProp": [E, key, E]},
    {"set": [i, E]}, {"assign": [d, E]}, {"update": [d, "++x" | "x++" | "--x" | "x--"]}, {"obj": {key: E}},
    {"state": E} (`$state(E)`), {"local": [E, E]} (`let x = $state(E); x = E`, then a read of `x`), and
    {"try": S}, which appends the exception instead if S throws. {"ret": E} returns, {"throw": E} throws, and
    {"retIf": [E, E]} and {"throwIf": [E, E]} do so if the first value is true. A signal is {"s": i} or {"d": j}.
  * A derived D is {"expr": [S...]} (`$derived(e)`), {"by": [S...]} (`$derived.by(f)`) or {"val": E}
    (`$derived.by(E)` of a value that is not callable).
  * An operation O is {"declare": d}, {"run": [S...]} (an event handler) or {"flush": true}.

  Output: for each operation, its completion, the number of evaluations of each derived and of runs of each effect.

  With {"server": true, "src": [E...], "der": [D...], "ops": [...]} the program runs on the server machine of
  `Pkg05DerivedEffects02Server.lean`, outside a render (nothing is memoized): the functions of the deriveds read state
  variables only, an operation is {"read": d}, {"update": [d, op]}, {"write": [i, E]} or {"assign": [d, E]}, and the
  output has the completion of each.
-/
import SvelteReactivity.Pkg05DerivedEffects02Server
import SvelteCore.Command

namespace SvelteReactivity.Pkg05DerivedEffects02.Cmd

open Lean SvelteReactivity SvelteReactivity.Values

/-- The primitives of the executable: integers, `NaN`, `-0`, BigInts, strings, Booleans, and a Symbol. -/
inductive Prim where
  | num (n : Int)
  | nan
  | nzero
  | big (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | sym
  deriving DecidableEq, Repr

/-- IsStrictlyEqual on the primitives of the executable. -/
def strictEq : Prim → Prim → Bool
  | .nan, _ => false
  | _, .nan => false
  | .nzero, .num n => n == 0
  | .num n, .nzero => n == 0
  | a, b => a == b

/-- ToNumeric on the values of the executable (objects have no numeric value; a Symbol throws). -/
def toNumeric : JV Prim → Option (Numeric Prim)
  | .undef => some (.num .nan)
  | .obj _ => some (.num .nan)
  | .prim (.big n) => some (.big (.big n))
  | .prim (.str s) => some (.num (if s = "" then .num 0 else match s.toInt? with | some n => .num n | none => .nan))
  | .prim (.bool b) => some (.num (.num (if b then 1 else 0)))
  | .prim .sym => none
  | .prim p => some (.num p)

/-- Number::add with `1` or `-1`. -/
def addNum (p : Prim) (inc : Bool) : Prim :=
  match p with
  | .num n => .num (if inc then n + 1 else n - 1)
  | .nzero => .num (if inc then 1 else -1)
  | _ => .nan

/-- BigInt::add with `1n` or `-1n`. -/
def addBig (p : Prim) (inc : Bool) : Prim :=
  match p with
  | .big n => .big (if inc then n + 1 else n - 1)
  | p => p

/-- The oracle of the executable. -/
def N : Ora Prim :=
  { strictEq := strictEq, ofNat := fun n => .num n, toLength := fun p => match p with | .num n => some n.toNat | _ => none,
    posZero := .num 0, negZero := .nzero, toNumeric := toNumeric, addNum := addNum, addBig := addBig }

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def idx (j : Json) (k : Nat) : Json := (arr j).getD k Json.null
def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def int (j : Json) : Int := j.getInt?.toOption.getD 0

def ofInt : JV Prim → Option Int
  | .prim (.num n) => some n
  | .prim .nzero => some 0
  | _ => none

/-- The value of an expression; `env` holds the values of the running function. -/
partial def evalE (env : List (JV Prim)) (j : Json) : JV Prim :=
  match j with
  | .num n => .prim (.num n.mantissa)
  | .str s => .prim (.str s)
  | .bool b => .prim (.bool b)
  | .null => .undef
  | _ =>
    let int2 (k : String) (f : Int → Int → JV Prim) : JV Prim :=
      let a := j.getObjValD k
      match ofInt (evalE env (idx a 0)), ofInt (evalE env (idx a 1)) with
      | some x, some y => f x y
      | _, _ => .prim .nan
    if (j.getObjVal? "nan").isOk then .prim .nan
    else if (j.getObjVal? "nzero").isOk then .prim .nzero
    else if let .ok n := j.getObjVal? "big" then .prim (.big (int n))
    else if (j.getObjVal? "sym").isOk then .prim .sym
    else if let .ok k := j.getObjVal? "v" then env.getD (nat k) .undef
    else if (j.getObjVal? "add").isOk then int2 "add" (fun x y => .prim (.num (x + y)))
    else if (j.getObjVal? "mul").isOk then int2 "mul" (fun x y => .prim (.num (x * y)))
    else if (j.getObjVal? "mod").isOk then int2 "mod" (fun x y => .prim (.num (x % y)))
    else if (j.getObjVal? "gt").isOk then int2 "gt" (fun x y => .prim (.bool (x > y)))
    else if let .ok a := j.getObjVal? "if" then
      if evalE env (idx a 0) = .prim (.bool true) then evalE env (idx a 1) else evalE env (idx a 2)
    else .undef

def sigOf (j : Json) : Sig :=
  match j.getObjVal? "d" with
  | .ok k => .der (nat k)
  | .error _ => .src (nat (j.getObjValD "s"))

/-- The operation of a statement, if it has one. -/
def actOf (env : List (JV Prim)) (j : Json) : Option (Act Prim) :=
  let e := evalE env
  if let .ok s := j.getObjVal? "get" then some (.get true (sigOf s))
  else if let .ok s := j.getObjVal? "getU" then some (.get false (sigOf s))
  else if let .ok a := j.getObjVal? "prop" then some (.prop (e (idx a 0)) ((idx a 1).getStr?.toOption.getD ""))
  else if let .ok a := j.getObjVal? "setProp" then some (.setProp (e (idx a 0)) ((idx a 1).getStr?.toOption.getD "") (e (idx a 2)))
  else if let .ok a := j.getObjVal? "set" then some (.set (nat (idx a 0)) (e (idx a 1)))
  else if let .ok a := j.getObjVal? "assign" then some (.assign (nat (idx a 0)) (e (idx a 1)))
  else if let .ok a := j.getObjVal? "update" then
    let op := (idx a 1).getStr?.toOption.getD ""
    some (.update (nat (idx a 0)) (op = "++x" ∨ op = "--x") (op = "++x" ∨ op = "x++"))
  else if let .ok o := j.getObjVal? "obj" then
    match o with
    | .obj m => some (.obj (m.toList.map (fun p => (p.1, e p.2))))
    | _ => some (.obj [])
  else if let .ok v := j.getObjVal? "state" then some (.state (e v))
  else none

/-- The code of a function (sec-updatereaction). -/
def codeOf : List Json → List (JV Prim) → Code Prim
  | [], _ => .ret .undef
  | j :: rest, env =>
    let e := evalE env
    let push : Cmp Prim → Code Prim := fun r => match r with | .ok v => codeOf rest (env ++ [v]) | .error x => .throw x
    if let .ok v := j.getObjVal? "ret" then .ret (e v)
    else if let .ok v := j.getObjVal? "throw" then .throw (e v)
    else if let .ok a := j.getObjVal? "retIf" then
      if e (idx a 0) = .prim (.bool true) then .ret (e (idx a 1)) else codeOf rest env
    else if let .ok a := j.getObjVal? "throwIf" then
      if e (idx a 0) = .prim (.bool true) then .throw (e (idx a 1)) else codeOf rest env
    else if let .ok a := j.getObjVal? "local" then
      .var (e (idx a 0)) (fun i => .act (.set i (e (idx a 1))) (fun _ => .act (.get true (.src i)) push))
    else if let .ok s := j.getObjVal? "try" then
      match actOf env s with
      | some a => .act a (fun r => match r with | .ok v => codeOf rest (env ++ [v]) | .error x => codeOf rest (env ++ [x]))
      | none => codeOf rest env
    else match actOf env j with
      | some a => .act a push
      | none => codeOf rest env

def declOf (j : Json) : Decl Prim :=
  if let .ok c := j.getObjVal? "expr" then .expr (codeOf (arr c) [])
  else if let .ok c := j.getObjVal? "by" then .byFn (codeOf (arr c) [])
  else .byVal (evalE [] (j.getObjValD "val"))

/-- The program of the input. -/
def graphOf (j : Json) : Graph Prim :=
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  { N := N, decl := fun d => declOf (ders.getD d Json.null), eff := fun e => codeOf (arr (effs.getD e Json.null)) [],
    nEff := effs.size }

/-- An operation of the input. -/
def opOf (j : Json) : Op Prim :=
  if let .ok d := j.getObjVal? "declare" then .declare (nat d)
  else if let .ok c := j.getObjVal? "run" then .handler (codeOf (arr c) [])
  else .flush 100

/-- A value as JSON; an object is its address, and its kind if it is an error. -/
def valJ (st : St Prim) : JV Prim → Json
  | .undef => Json.null
  | .prim (.num n) => toJson n
  | .prim .nan => Json.mkObj [("nan", Json.bool true)]
  | .prim .nzero => Json.mkObj [("nzero", Json.bool true)]
  | .prim (.big n) => Json.mkObj [("big", toJson n)]
  | .prim (.str s) => Json.str s
  | .prim (.bool b) => Json.bool b
  | .prim .sym => Json.mkObj [("sym", Json.bool true)]
  | .obj a => Json.mkObj ([("obj", toJson a)] ++ match st.heap[a]? with
      | some (.err k) => [("err", Json.str k)]
      | _ => [])

/-- A program on the server (sec-derived-runtime-server). -/
def runServer (j : Json) : Json :=
  let g := graphOf j
  let fn : Nat → Server.Srv Prim → Cmp Prim := fun d s => match (g.decl d).code? with
    | some c => Server.stateCode c s
    | none => .ok .undef
  let mem : Nat → Bool := fun _ => false
  let src := (arr (j.getObjValD "src")).map (evalE [])
  let st0 : St Prim := St.init []
  let step := fun (acc : List Json × Server.Srv Prim) (o : Json) =>
    let r : Except (Server.Exn Prim) (JV Prim) × Server.Srv Prim :=
      if let .ok d := o.getObjVal? "read" then Server.read fn mem (nat d) acc.2
      else if let .ok a := o.getObjVal? "update" then
        let op := (idx a 1).getStr?.toOption.getD ""
        Server.update g.N fn mem (nat (idx a 0)) (op = "++x" ∨ op = "--x") (op = "++x" ∨ op = "x++") acc.2
      else if let .ok a := o.getObjVal? "write" then (.ok (evalE [] (idx a 1)), Server.write (nat (idx a 0)) (evalE [] (idx a 1)) acc.2)
      else
        let a := o.getObjValD "assign"
        (.ok (evalE [] (idx a 1)), Server.assign (nat (idx a 0)) (evalE [] (idx a 1)) acc.2)
    let c := match r.1 with
      | .ok v => ("ok", valJ st0 v)
      | .error (.user x) => ("throw", valJ st0 x)
      | .error .typeError => ("throw", Json.mkObj [("err", Json.str "TypeError")])
    (acc.1 ++ [Json.mkObj [c]], r.2)
  Json.mkObj [("steps", Json.arr ((arr (j.getObjValD "ops")).foldl step ([], ⟨fun i => src.getD i .undef, fun _ => none, fun _ => none⟩)).1.toArray)]

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  if (j.getObjVal? "server").isOk then .ok (runServer j) else
  let g := graphOf j
  let nd := (arr (j.getObjValD "der")).length
  let w0 : W Prim := W.init ((arr (j.getObjValD "src")).map (evalE []))
  let step := fun (acc : List Json × W Prim) (o : Json) =>
    let r := (opOf o).run g acc.2
    let c := match r.2 with
      | .ok v => ("ok", valJ r.1.st v)
      | .error x => ("throw", valJ r.1.st x)
    (acc.1 ++ [Json.mkObj [c,
      ("der", Json.arr ((List.range nd).map (fun d => toJson (r.1.st.d.runs d))).toArray),
      ("eff", Json.arr ((List.range g.nEff).map (fun e => toJson (r.1.eruns e))).toArray)]], r.1)
  .ok (Json.mkObj [("steps", Json.arr ((arr (j.getObjValD "ops")).foldl step ([], w0)).1.toArray)])

/-- The command of the package 05-derived-effects-02 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-05-derived-effects-02",
     summary := "run a program of deriveds, effects and event handlers over JavaScript values with objects and state proxies, and count the evaluations (Annex D.1, package 05-derived-effects-02)",
     run := run }]

end SvelteReactivity.Pkg05DerivedEffects02.Cmd
