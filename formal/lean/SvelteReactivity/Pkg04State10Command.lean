/-
  Annex D.1, package 04-state-10: the subcommand `pkg-04-state-10` of `svelte-model`
  (sec-annex-d-core-executable). It runs programs with classes that have state fields (`Prog`, `Ex`, `body`) on
  the machine of `Theorems.lean`: a setup, effects that are reactions of the model, and event handlers, each followed
  by a flush.

  ECMAScript is the executable instance of `Pkg04State05Command.lean` for the fragment that the generated tests use:
  integers, strings, Booleans, `null`. The theorems do not depend on it.

  Input (JSON):
    { "fields": [[class, private, name, raw]...], "meths": [[class, name, code]...],
      "classes": [{"base": class?, "superArg": E?, "elems": [L...], "ctor": [L...]}...],
      "fns": [E...], "setup": E, "deriveds": [E...]?, "effects": [E...], "ops": [E...] }
    L ::= {"state": [declaration, E]} | {"own": [name, E]} | {"stmt": E}
    ref ::= name | [class, name]     (`.name`; `.#name` in the body of the class)
    E ::= {"lit": json} | {"undef": true} | {"this": true} | {"arg": true} | {"g": n} | {"setG": [n, E]}
        | {"get": [E, ref]} | {"set": [E, ref, E]} | {"logic": [E, ref, "&&" | "||" | "??", E]} | {"comp": [E, ref, op, E]}
        | {"upd": [E, ref, "++" | "--", prefix]} | {"new": [class, E]} | {"callM": [E, name, E]} | {"callV": [E, E, E]}
        | {"arrow": code} | {"keys": E} | {"json": E} | {"in": [name, E]} | {"hasOwn": [E, name]} | {"proto": [class, name]}
        | {"bin": [op, E, E]} | {"seq": [E...]} | {"ite": [E, E, E]} | {"print": [E...]} | {"derived": E} | {"attempt": E}
  Output: {"log": [...]}: the values printed; an operation starts with the entry {"op": n}. After each flush, the values of the
  deriveds are read, by Get of the machine, and printed.
-/
import SvelteReactivity.Pkg04State05Command
import SvelteReactivity.Pkg04State10Machine

namespace SvelteReactivity.Pkg04State10.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State05.Cmd (PV O E numOf arith strOf show1 logLine memOf)
open SvelteReactivity.StateExt.Cmd (arrOf keyOf)

/-- The binary operators of the tests. -/
def bin (op : String) (a b : XJ PV) : XJ PV :=
  match op with
  | "===" => .prim (.bool (xjEq O a b))
  | "+" => match a, b with
    | .prim (.str _), _ | _, .prim (.str _) => .prim (.str (strOf a ++ strOf b))
    | _, _ => .prim (arith op (numOf a) (numOf b))
  | _ => .prim (arith op (numOf a) (numOf b))

/-- `JSON.stringify` of an object whose properties have primitive values. -/
def jsonText (ps : List (Key × XJ PV)) : String :=
  "{" ++ ",".intercalate (ps.map (fun q => Json.compress (.str q.1.name) ++ ":" ++ Json.compress (show1 q.2))) ++ "}"

/-- ECMAScript for the executable. -/
def J : JS10 PV where
  truthy := Pkg04State05.Cmd.J.truthy
  isNull := Pkg04State05.Cmd.J.isNull
  bin := bin
  numeric := fun v => .prim (numOf v)
  step := Pkg04State05.Cmd.J.step
  str := .str
  bool := .bool
  json := fun ps => .str (jsonText ps)
  «show» := fun v => Json.compress (show1 v)
  thrown := Pkg04State05.Cmd.J.thrown

/-! ### Programs of the input -/

instance : Inhabited (Ex PV) := ⟨.undef⟩

/-- A name of the input. -/
def nameOf (j : Json) : Key :=
  match keyOf j with
  | .idx n => .idx n
  | .str s => .str s
  | .sym n => .idx n

def natOf (j : Json) : Nat := j.getNat?.toOption.getD 0
def boolOf (j : Json) : Bool := j.getBool?.toOption.getD false
def strGet (j : Json) : String := j.getStr?.toOption.getD ""

/-- What follows an object in a member expression. -/
def accOf (j : Json) : Acc :=
  match j with
  | .arr a => .priv (natOf (a.getD 0 .null)) (nameOf (a.getD 1 .null))
  | j => .pub (nameOf j)

def primOf : Json → PV
  | .num n => .num (n.mantissa / (10 ^ n.exponent : Int))
  | .str s => .str s
  | .bool b => .bool b
  | _ => .null

/-- A literal: a primitive, or an object or array of primitives. -/
def litOf : Json → Ex PV
  | .arr a => .obj true (a.toList.zipIdx.map (fun q => (.idx q.2, primOf q.1)))
  | .obj kvs => .obj false (kvs.toList.map (fun q => (nameOf (.str q.1), primOf q.2)))
  | j => .lit (primOf j)

/-- An expression of the input. -/
partial def exOf (j : Json) : Ex PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arrOf a
      let at_ (i : Nat) : Json := l.getD i .null
      let e (i : Nat) : Ex PV := exOf (at_ i)
      match op with
      | "lit" => litOf a
      | "this" => .this
      | "arg" => .arg
      | "g" => .gvar (natOf a)
      | "setG" => .setG (natOf (at_ 0)) (e 1)
      | "get" => .get (e 0) (accOf (at_ 1))
      | "set" => .set (e 0) (accOf (at_ 1)) (e 2)
      | "logic" => .logic (e 0) (accOf (at_ 1)) (match strGet (at_ 2) with | "&&" => .and | "||" => .or | _ => .nullish) (e 3)
      | "comp" => .comp (e 0) (accOf (at_ 1)) (strGet (at_ 2)) (e 3)
      | "upd" => .upd (e 0) (accOf (at_ 1)) (strGet (at_ 2) == "++") (boolOf (at_ 3))
      | "new" => .new (natOf (at_ 0)) (e 1)
      | "callM" => .callM (e 0) (nameOf (at_ 1)) (e 2)
      | "callV" => .callV (e 0) (e 1) (e 2)
      | "arrow" => .arrow (natOf a)
      | "keys" => .keys (exOf a)
      | "json" => .json (exOf a)
      | "in" => .inn (nameOf (at_ 0)) (e 1)
      | "hasOwn" => .hasOwn (e 0) (nameOf (at_ 1))
      | "proto" => .proto (natOf (at_ 0)) (nameOf (at_ 1))
      | "bin" => .bin (strGet (at_ 0)) (e 1) (e 2)
      | "seq" => match l.reverse with
        | [] => .undef
        | x :: xs => xs.foldl (fun r y => .seq (exOf y) r) (exOf x)
      | "ite" => .ite (e 0) (e 1) (e 2)
      | "print" => l.foldr (fun y r => .seq (.print (exOf y)) r) .undef
      | "derived" => .derived (exOf a)
      | "attempt" => .attempt (exOf a)
      | _ => .undef
    | _ => .undef
  | _ => .undef

def fieldList (j : Json) (k : String) : List Json := arrOf ((j.getObjVal? k).toOption.getD .null)

def elemOf (j : Json) : Elem PV :=
  match (j.getObjVal? "state").toOption, (j.getObjVal? "own").toOption with
  | some a, _ => .state (natOf ((arrOf a).getD 0 .null)) (exOf ((arrOf a).getD 1 .null))
  | _, some a => .own (nameOf ((arrOf a).getD 0 .null)) (exOf ((arrOf a).getD 1 .null))
  | _, _ => .stmt (exOf ((j.getObjVal? "stmt").toOption.getD .null))

def clsOf (j : Json) : Cls PV :=
  { base := (j.getObjValAs? Nat "base").toOption, superArg := exOf ((j.getObjVal? "superArg").toOption.getD .null),
    elems := (fieldList j "elems").map elemOf, ctor := (fieldList j "ctor").map elemOf }

/-- The program of the input. -/
def progOf (j : Json) : Prog PV :=
  let classes := (fieldList j "classes").map clsOf
  let fns := (fieldList j "fns").map exOf
  { js := J
    fields := (fieldList j "fields").map (fun f => let l := arrOf f
      ⟨natOf (l.getD 0 .null), boolOf (l.getD 1 .null), nameOf (l.getD 2 .null), boolOf (l.getD 3 .null)⟩)
    meths := (fieldList j "meths").map (fun f => let l := arrOf f
      ⟨natOf (l.getD 0 .null), nameOf (l.getD 1 .null), natOf (l.getD 2 .null)⟩)
    cls := fun c => classes.getD c ⟨none, .undef, [], []⟩
    fns := fun f => fns.getD f .undef }

/-- The machine of a program: one user effect per expression, and one derived per expression of `deriveds`. -/
def graphOf (C : Prog PV) (depth : Nat) (effects : List (Ex PV)) (deriveds : List (Ex PV) := []) : Graph (SV PV) :=
  ⟨fun k => fieldDer E C depth (deriveds.getD k .undef), fun e => react .effect (body E C depth (effects.getD e .undef)), effects.length, fun _ => none,
    fun _ => .user, fun _ _ => none, some (fun _ => svEq O), none, fun _ => false, .spec⟩

/-- The values of the sources at the start: the memory cell holds the first memory. -/
def valsOf (C : Prog PV) : Nat → SV PV := fun i => if i = cell then .mem C.mem0 else .unset

/-- The subcommand: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let C := progOf j
  let deriveds := (fieldList j "deriveds").map exOf
  let g := graphOf C 32 ((fieldList j "effects").map exOf) deriveds
  let readDer (st : St (SV PV)) (k : Nat) : St (SV PV) :=
    let q := get g st.src (.der k) st.ds
    let line := match q.2 with | .js v => J.show v | _ => "\"no value\""
    topRun g (top (logLine line)) { st with ds := q.1 }
  let step (st : St (SV PV)) : Except String (St (SV PV)) :=
    match flush g 2000 st with
    | .ok st' => .ok ((List.range deriveds.length).foldl readDer st')
    | _ => .error "the flush did not complete"
  let mark (n : Nat) : M PV Unit := logLine (Json.compress (Json.mkObj [("op", .num n)]))
  let st0 := topRun g (top (body E C 32 (exOf ((j.getObjVal? "setup").toOption.getD .null)))) (init g (valsOf C))
  let st1 ← step (topRun g (top (mark 0)) st0)
  let (st2, _) ← (fieldList j "ops").foldlM (fun (acc : St (SV PV) × Nat) e => do
    let st := topRun g (top (mark acc.2)) acc.1
    let st ← step (topRun g (top (body E C 32 (exOf e))) st)
    pure (st, acc.2 + 1)) (st1, 1)
  pure (Json.mkObj [("log", .arr ((memOf st2).log.map (fun l => (Json.parse l).toOption.getD .null)).toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-10`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-10",
     summary := "run programs with classes that have state fields: accessors, private fields, receivers, subclasses (Annex D.1, package 04-state-10)",
     run := run }]

end SvelteReactivity.Pkg04State10.Cmd
