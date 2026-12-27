/-
  Annex D.1, package 04-state-13: the subcommand `pkg-04-state-13` of `svelte-model` (sec-annex-d-core-executable). It creates a chain of component instances, each the child of the one before, runs code in them, in a Svelte module or in a
  module that is not compiled by Svelte, and gives the warnings, the calls of the methods of `console` and the exceptions; and it runs lists of steps on the global variables (`World`).

  ECMAScript is the executable instance of package 04-state-05 (`Pkg04State05.Cmd`), extended with the global `console`, the searching methods of `Array.prototype`, ToPrimitive of plain objects and arrays, and IsLooselyEqual.

  Input (JSON):
    { "dev": b, "components": [COMP...], "ops": [OP...], "world": [STEP...] }
    COMP ::= { "script": [[kind, name, E]...],            kind: "state" | "raw" | "const" | "wrapper", which is `new Proxy(E, {})` for a state proxy E
               "props": [{"key": s, "name": s, "bindable": b, "fallback": E?}...], "rest": name?,
               "mount": b,                                created by `mount`: no parent component
               "attrs": [{"name": s, "kind": "value" | "bind" | "fn", "e": E}...], "comments": [s...] }        what the parent passes, and the comments before the component element
    OP ::= { "at": n, "code": "component" | "module" | "plain", "params": [name...], "body": [STMT...] }       the parameters have the values of the variables of the component `at`
    STMT ::= {"expr": E, "comments": [s...]} | {"const": [name, E], "comments": [s...]}
    E ::= {"undef": true} | {"lit": primitive} | {"id": s} | {"get": [E, K]} | {"obj": [[s, E]...]} | {"arr": [ARG...]} | {"eq": ["===" | "!==" | "==" | "!=", E, E]} | {"call": [E, [ARG...]]} | {"set": [op, {"get": [E, K]}, E]}
          | {"update": ["++" | "--", prefix, {"get": [E, K]}]} | {"comment": [[s...], E]}
    ARG ::= E | {"spread": E}
    K ::= {"name": s} | {"lit": s | n} | {"ident": s} | {"expr": E}
    STEP ::= {"load": b} | {"assign": [name, n]} | {"assign": [name, null]} (undefined) | {"read": name}
  Output: { "created": [warning...], "ops": [{"warnings": [...], "calls": [[method, value...]...], "error": b}...], "world": [value | "ReferenceError" | code...] }. An object is printed as `@name` for the first variable of the component that has it as its value,
  and as `[object]` if there is none.
-/
import SvelteReactivity.Pkg04State05Command
import SvelteReactivity.Rows46GapSearch
import SvelteReactivity.Pkg04State13World

namespace SvelteReactivity.Pkg04State13.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06 SvelteReactivity.Pkg04State13
open SvelteReactivity.Pkg04State05.Cmd (PV O toNum strOf logLine)
open SvelteReactivity.StateExt.Cmd (arrOf keyOf)
open SvelteReactivity.StateExt.Rows46 (Search consoleMethods aLen)

/-! ### ECMAScript and the host -/

/-- The objects outside the runtime: `console` (10), its methods (100, ...), and the searching methods of `%Array.prototype%` (20, 21, 22). -/
def protoMethod : PKey → Option (XJ PV)
  | .str "includes" => some (.ext 20)
  | .str "indexOf" => some (.ext 21)
  | .str "lastIndexOf" => some (.ext 22)
  | _ => none

/-- The value of a property of `console`. -/
def consoleMember : PKey → Option (XJ PV)
  | .str m => (consoleNames.findIdx? (· == m)).map (fun i => .ext (100 + i))
  | _ => none
where
  /-- The methods of `console` that the tests call, those of a console call first. -/
  consoleNames : List String := consoleMethods ++ ["table"]

/-- Their descriptors. -/
def gop (a : Nat) (k : PKey) : Option (Desc PV) :=
  (if a = 1 then protoMethod k else if a = 10 then consoleMember k else none).map (fun v => .data v true false true)

/-- The oracle of the objects outside the runtime: `1000 + i` is a user `Proxy` without traps whose target is the state proxy `i` (sec-isstateproxy). -/
def T : TOracle PV := { Pkg04State05.Cmd.T with gop := gop, has := fun a k => (gop a k).isSome, kind := fun a => if 1000 ≤ a then .wrapper (a - 1000) else .other }

/-- The environment before ToPrimitive is defined. -/
def E0 : Env PV := { Pkg04State05.Cmd.E with T := T }

/-- The elements of an array as strings, for `join` (ECMA-262 23.1.3.18). -/
def joinParts (v : XJ PV) : List Nat → M PV (List String)
  | [] => M.pure []
  | i :: is => M.bind (vGet E0 v (.idx i)) (fun x => M.bind (joinParts v is) (fun l =>
      M.pure ((match x with | .undef => "" | .prim .null => "" | x => strOf x) :: l)))

/-- ToPrimitive (ECMA-262 7.1.1) of a plain object, `"[object Object]"`, or of an array, its elements joined. -/
def toPrim (v : XJ PV) : M PV PV := M.bind M.getH (fun h =>
  if vIsArray E0 h v then M.bind (aLen E0 v) (fun n => M.bind (joinParts v (List.range n)) (fun l => M.pure (.str (",".intercalate l))))
  else M.pure (.str "[object Object]"))

/-- The environment, in development or production mode. -/
def E (dev : Bool) : Env PV := { E0 with dev := dev, toPrim := toPrim }

/-- IsLooselyEqual (ECMA-262 7.2.13) of two primitives. -/
def looseEq (a b : PV) : Bool :=
  match a, b with
  | .null, .null => true
  | .null, _ | _, .null => false
  | .str x, .str y => x == y
  | _, _ => O.strictEq (toNum a) (toNum b)

/-- SameValueZero (ECMA-262 7.2.12). -/
def sameValueZero (a b : XJ PV) : Bool := xjEq O a b || (a == .prim .nan && b == .prim .nan)

/-- The first index of the list whose element is the item: `includes` reads every index and compares with SameValueZero, the other methods skip the indices that the array does not have (ECMA-262 23.1.3.16, 23.1.3.17, 23.1.3.20). -/
def firstIndex (m : Search) (a item : XJ PV) : List Nat → M PV (Option Nat)
  | [] => M.pure none
  | i :: is => M.bind (if m = .includes then M.pure true else vHas E0 a (.idx i)) (fun has =>
      if has then M.bind (vGet E0 a (.idx i)) (fun x => if (if m = .includes then sameValueZero x item else xjEq O x item) then M.pure (some i) else firstIndex m a item is)
      else firstIndex m a item is)

/-- The integer of a Number, or nothing. -/
def intOf : PV → Option Int
  | .num n => some n
  | .nzero => some 0
  | _ => none

/-- The searching methods, over the indices that they visit (`methodRange`): an argument `undefined` or `null` for `fromIndex` is converted to 0. -/
def search (m : Search) (a item : XJ PV) (fi : Option (XJ PV)) : M PV (Option Nat) :=
  M.bind (aLen E0 a) (fun n => firstIndex m a item (StateExt.Rows46Gap.methodRange m n (fi.map (fun v => match v with
    | .prim p => (intOf p).getD 0
    | _ => 0))))

/-- A value in the log: a primitive, or the identity of an object, which `name` replaces. -/
def showRaw : XJ PV → Json
  | .undef => .str "undefined"
  | .prim p => Pkg04State05.Cmd.show1 (.prim p)
  | .ext i => .arr #[.str "ext", .num i]
  | .prx i => .arr #[.str "prx", .num i]
  | .ho i => .arr #[.str "ho", .num i]

/-- ECMAScript and the host. -/
def J : JS PV where
  global := fun x => if x == "console" then .ext 10 else .undef
  native := fun v => match v with
    | .ext 20 => some (.search .includes)
    | .ext 21 => some (.search .indexOf)
    | .ext 22 => some (.search .lastIndexOf)
    | .ext i => if 100 ≤ i ∧ i < 1000 then (consoleMember.consoleNames[i - 100]?).map .console else none
    | _ => none
  nullish := fun p => decide (p = .null)
  truthy := Pkg04State05.Cmd.J.truthy
  looseEq := looseEq
  bin := Pkg04State05.Cmd.bin
  step := fun dec v => M.bind (Pkg04State05.Cmd.bin "-" v (.prim (.num 0))) (fun old => M.bind (Pkg04State05.Cmd.bin (if dec then "-" else "+") old (.prim (.num 1))) (fun new => M.pure (old, new)))
  toKey := fun v => match v with | .prim (.num n) => if 0 ≤ n then .idx n.toNat else .str (toString n) | v => .str (strOf v)
  int := intOf
  console := fun m l => logLine (Json.compress (.arr ((Json.str m :: l.map showRaw).toArray)))
  search := search
  bool := fun b => .prim (.bool b)
  num := fun n => .prim (.num n)

/-- The context of code outside components: a Svelte module, or one that is not compiled by Svelte. -/
def base (dev svelte : Bool) : Ctx PV :=
  { E := E dev, J := J, client := true, svelte := svelte, mounted := true, args := [], hasParent := false, scope := [], ignores := [] }

/-! ### Programs of the input -/

instance : Inhabited (Ex PV) := ⟨.undef⟩
instance : Inhabited (Key PV) := ⟨.name ""⟩
instance : Inhabited (Pkg04State13.Args PV) := ⟨.nil⟩

/-- A field. -/
def at_ (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
/-- A Boolean field. -/
def flag (j : Json) (k : String) : Bool := (at_ j k).getBool?.toOption.getD false
/-- The text of a string. -/
def text (j : Json) : String := j.getStr?.toOption.getD ""

/-- A primitive. -/
def primOf : Json → PV
  | .num n => .num (n.mantissa / (10 ^ n.exponent : Int))
  | .str s => .str s
  | .bool b => .bool b
  | _ => .null

/-- An assignment operator. -/
def asgOf : String → AsgOp
  | "=" => .assign
  | "&&=" => .and
  | "||=" => .or
  | "??=" => .nullish
  | s => .compound (String.ofList (s.toList.dropLast))

mutual
/-- An expression of the input. -/
partial def exOf (j : Json) : Ex PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arrOf a
      let i (n : Nat) : Json := l.getD n .null
      match op with
      | "lit" => .prim (primOf a)
      | "id" => .ident (text a)
      | "get" => .member (exOf (i 0)) (kOf (i 1))
      | "obj" => .lit false (l.map (fun p => keyOf ((arrOf p).getD 0 .null))) (argsOf (l.map (fun p => (arrOf p).getD 1 .null)))
      | "arr" => .lit true [] (argsOf l)
      | "eq" => .eq ⟨["==", "!="].contains (text (i 0)), ["!==", "!="].contains (text (i 0))⟩ (exOf (i 1)) (exOf (i 2))
      | "call" => match (i 0).getObjVal? "get" with
        | .ok g => .callMember (exOf ((arrOf g).getD 0 .null)) (kOf ((arrOf g).getD 1 .null)) (argsOf (arrOf (i 1)))
        | .error _ => .call (exOf (i 0)) (argsOf (arrOf (i 1)))
      | "set" => let g := arrOf (at_ (i 1) "get"); .assign (asgOf (text (i 0))) (exOf (g.getD 0 .null)) (kOf (g.getD 1 .null)) (exOf (i 2))
      | "update" => let g := arrOf (at_ (i 2) "get"); .update (text (i 0) == "--") ((i 1).getBool?.toOption.getD false) (exOf (g.getD 0 .null)) (kOf (g.getD 1 .null))
      | "comment" => .comment ((arrOf (i 0)).map text) (exOf (i 1))
      | _ => .undef
    | _ => .undef
  | _ => .undef
/-- The property of a member expression. -/
partial def kOf (j : Json) : Key PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [("lit", a)] => .literal (keyOf a)
    | [("ident", a)] => .identifier (text a)
    | [("expr", a)] => .other (exOf a)
    | [(_, a)] => .name (text a)
    | _ => .name ""
  | _ => .name ""
/-- Arguments. -/
partial def argsOf : List Json → Pkg04State13.Args PV
  | [] => .nil
  | j :: l => match j.getObjVal? "spread" with
    | .ok e => .cons true (exOf e) (argsOf l)
    | .error _ => .cons false (exOf j) (argsOf l)
end

/-- The comments of a statement or a component. -/
def comments (j : Json) : List String := (arrOf (at_ j "comments")).map text

/-- A statement. -/
def stmtOf (j : Json) : Stmt PV :=
  match j.getObjVal? "const" with
  | .ok d => .const (comments j) (text ((arrOf d).getD 0 .null)) (exOf ((arrOf d).getD 1 .null))
  | .error _ => .expr (comments j) (exOf (at_ j "expr"))

/-- The declarations of a script, in order; the last declaration comes first in the scope. -/
def script (C : Ctx PV) : List Json → M PV (Ctx PV)
  | [] => M.pure C
  | d :: l =>
    let kind := text ((arrOf d).getD 0 .null)
    let x := text ((arrOf d).getD 1 .null)
    M.bind (eval C true (exOf ((arrOf d).getD 2 .null))) (fun v =>
      if kind == "wrapper" then script { C with scope := (x, .const (match v with | .prx i => .ext (1000 + i) | v => v)) :: C.scope } l
      else if kind == "const" then script { C with scope := (x, .const v) :: C.scope } l
      else M.bind (stateVar C.E (kind == "raw") v) (fun s => script { C with scope := (x, .var s) :: C.scope } l))

/-- The attributes that the parent, in the context `C`, passes. -/
def attrs (C : Ctx PV) (cs : List String) : List Json → M PV (Pkg06Props06.Args PV)
  | [] => M.pure []
  | j :: l =>
    let e := exOf (at_ j "e")
    M.bind (match text (at_ j "kind") with
      | "bind" => bindAttribute C cs (.expr e)
      | "fn" => bindAttribute C cs (.fns (eval C true e) (bindSet C e))
      | _ => M.pure (.getter (eval C true e))) (fun a => M.bind (attrs C cs l) (fun as => M.pure ((.str (text (at_ j "name")), a) :: as)))

/-- The bindings of the `$props()` pattern; the value of a fallback is a state proxy for a bindable prop (sec-propvalue). -/
def pattern (C : Ctx PV) : List Json → M PV (List (String × Loc PV))
  | [] => M.pure []
  | j :: l =>
    M.bind (match (j.getObjVal? "fallback").toOption with
      | none => M.pure none
      | some f => M.bind (eval C true (exOf f)) (fun v => M.bind (conv C.E (!flag j "bindable") v) (fun v => M.pure (some v)))) (fun fb =>
    M.bind (pattern C l) (fun r => M.pure ((text (at_ j "name"), .prop ⟨.str (text (at_ j "key")), .str (text (at_ j "name")), flag j "bindable", fb, none⟩) :: r)))

/-- The creation of the components of the chain: the parent passes the attributes, then the script of the child runs. -/
def create (dev : Bool) (parent : Ctx PV) (first : Bool) : List Json → M PV (List (Ctx PV))
  | [] => M.pure []
  | j :: l =>
    let ps := arrOf (at_ j "props")
    M.bind (attrs parent (comments j) (arrOf (at_ j "attrs"))) (fun as =>
      let C : Ctx PV := { base dev true with args := as, hasParent := !first && !flag j "mount" }
      M.bind (pattern C ps) (fun s =>
        let rest := match (at_ j "rest").getStr?.toOption with | some x => [(x, Loc.rest (ps.map (fun p => .str (text (at_ p "key")))))] | none => []
        M.bind (script { C with scope := s ++ rest } (arrOf (at_ j "script"))) (fun C => M.bind (create dev C false l) (fun r => M.pure (C :: r)))))

/-- The values of the variables. -/
def values (C : Ctx PV) : List (String × Loc PV) → M PV (List (String × XJ PV))
  | [] => M.pure []
  | (_, .rest _) :: l => values C l
  | (x, _) :: l => M.bind (readIdent C x) (fun v => M.bind (values C l) (fun r => M.pure ((x, v) :: r)))

/-- The context and the code of an operation. -/
def runOp (dev : Bool) (cs : List (Ctx PV)) (op : Json) : M PV Unit :=
  let C := cs.getD ((at_ op "at").getNat?.toOption.getD 0) (base dev true)
  let body := (arrOf (at_ op "body")).map stmtOf
  match text (at_ op "code") with
  | "component" => M.bind (exec C body) (fun _ => M.pure ())
  | code => M.bind (values C ((arrOf (at_ op "params")).map (fun p => (text p, .const .undef)))) (fun vs =>
      M.bind (exec { base dev (code == "module") with scope := vs.map (fun (x, v) => (x, .const v)) } body) (fun _ => M.pure ()))

/-- Replaces the identity of an object by the name of a variable. -/
def name (vs : List (String × XJ PV)) (j : Json) : Json :=
  match j with
  | .arr _ => match vs.find? (fun (_, v) => showRaw v == j) with
    | some (x, _) => .str s!"@{x}"
    | none => .str "[object]"
  | j => j

/-- A step on the global variables. -/
def stepOf (j : Json) : Step Int :=
  match (j.getObjVal? "assign").toOption, (j.getObjVal? "read").toOption with
  | some a, _ => .assign (text ((arrOf a).getD 0 .null)) (((arrOf a).getD 1 .null).getInt?.toOption)
  | _, some x => .read (text x)
  | _, _ => .load (flag j "load")

/-- The subcommand. -/
def run (j : Json) : Except String Json := do
  let h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
  let dev := flag j "dev"
  let eq : Nat → SV PV → SV PV → Bool := fun _ => svEq O
  let (r, _, σ) := (create dev (base dev true) true (arrOf (at_ j "components")) h0).exec eq (fun _ => .unset)
  let .ok cs h := r | throw "the creation of the components threw an exception"
  let (_, _, out) := (arrOf (at_ j "ops")).foldl (fun (acc : H PV × (Nat → SV PV) × List Json) op =>
    let (r, _, σ') := (runOp dev cs op acc.1).exec eq acc.2.1
    let h' := r.mem
    let C := cs.getD ((at_ op "at").getNat?.toOption.getD 0) (base dev true)
    let vs := match ((values C C.scope h').exec eq σ').1 with | .ok vs _ => vs.reverse | .err _ _ => []
    let calls := (h'.log.drop acc.1.log.length).map (fun l => Json.arr ((arrOf ((Json.parse l).toOption.getD .null)).map (name vs)).toArray)
    (h', σ', acc.2.2 ++ [Json.mkObj [("warnings", .arr ((h'.warns.drop acc.1.warns.length).map Json.str).toArray), ("calls", .arr calls.toArray),
      ("error", .bool (match r with | .ok _ _ => false | .err _ _ => true))]])) (h, σ, [])
  let world := (World.reads [] ((arrOf (at_ j "world")).map stepOf)).map (fun g => match g with
    | .value v => toJson v
    | .referenceError => .str "ReferenceError"
    | .runtimeError c => .str c)
  pure (Json.mkObj [("created", .arr (h.warns.map Json.str).toArray), ("ops", .arr out.toArray), ("world", .arr world.toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-13`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-13",
     summary := "run code in components and modules and report the state warnings of development mode, and reads of the global rune names (Annex D.1, package 04-state-13)",
     run := run }]

end SvelteReactivity.Pkg04State13.Cmd
