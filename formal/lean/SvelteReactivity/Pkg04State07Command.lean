/-
  Annex D.1, package 04-state-07: the executable (`svelte-model pkg-04-state-07`).

  It runs a component whose script declares constants and state variables (`setup`), whose effects have the statements of
  `reactions`, and whose event handlers have the statements of `ops`; the machine flushes after the script and after each handler.

  Input: {"host": [H...], "setup": [S...], "reactions": [[S...]...], "ops": [[S...]...]}, where
    H ::= {"proto"?: a | null, "arr"?: true, "call"?: true, "comp"?: true, "over"?: a, "has"?: b, "ext"?: false, "props"?: [[key, V]...]}
          the object with the address of its position: a prototype (0 if absent), an array, a function, the exports object of a component
          instance, or a user Proxy over an earlier object, with a `has` trap that returns `b`
    V ::= number | string | boolean | null | {"undef": true} | {"ext": a}
    S ::= {"const": [x, E]} | {"state": [x, E]} | {"asg": [x, E]} | {"set": [E, key, E]} | {"del": [E, key]} | {"push": [E, E]}
        | {"setProto": [reflect, E, E]} | {"print": E} | {"try": S}
    E ::= V | {"var": x} | {"obj": [[key, E]...]} | {"arr": [E...]} | {"get": [E, key]} | {"has": [E, key]} | {"same": [E, E]}
        | {"proto": E} | {"isArr": E} | {"wrap": E} | {"create": E}
  The names x are numbers. Output: {"log": [[...]...]}: the values printed by the script with the first flush, and by each handler
  with its flush.
-/
import SvelteReactivity.Pkg04State05Command
import SvelteReactivity.Pkg04State07

namespace SvelteReactivity.Pkg04State07.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg04State05.Cmd (PV O inv show1 memOf)

/-- An object of the input refers only to earlier objects, and its properties hold only primitives and objects of the input. -/
def normal (n a : Nat) (o : Host PV) : Host PV :=
  { o with
    proto := match o.proto with | some (.ext b) => if b < a then some (.ext b) else none | _ => none
    pxy := match o.pxy with | some (.ext b, t) => if b < a then some (.ext b, t) else none | _ => none
    props := o.props.filter (fun p => match p.2 with
      | .data (.ext b) _ _ _ => decide (b < n)
      | .data (.prim _) _ _ _ => true
      | .data .undef _ _ _ => true
      | _ => false) }

/-- The objects that a program makes of the state proxies: `new Proxy(p, {})` of the state proxy `i` at `2 * i`, and `Object.create(p)` at
  `2 * i + 1`. -/
def outer (n : Nat) : Host PV := if n % 2 = 0 then { pxy := some (.prx (n / 2), none) } else { proto := some (.prx (n / 2)) }

/-- The objects of a program: those of the input, and from the address `l.length` on those that it makes of the state proxies. -/
def heapOf (l : List (Host PV)) : Heap PV := fun a =>
  match l[a]? with
  | some o => normal l.length a o
  | none => outer (a - l.length)

/-- The context of the operations. The targets have no accessors, so no user function is called. -/
def envOf (l : List (Host PV)) : Env PV :=
  { O := O, T := (heapOf l).toT, dev := true, fns := fun _ _ _ => M.pure .undef, toPrim := fun _ => M.throw .typeError, inv := inv }

/-- ECMAScript for the executable. -/
def jsOf (l : List (Host PV)) : Js PV where
  bool := .bool
  null := .null
  isNull := fun p => decide (p = .null)
  wrapper := fun i => l.length + 2 * i
  create := fun i => l.length + (2 * i + 1)
  show_ := fun v => Json.compress (show1 v)
  thrown := fun x => Json.compress (.str (match x with | .typeError => "TypeError" | .rangeError => "RangeError" | .rt c => c))

/-- The elements of an array of the input. -/
def arr (j : Json) : List Json := StateExt.Cmd.arrOf j

/-- A number of the input. -/
def natOf (j : Json) : Nat := j.getNat?.toOption.getD 0

/-- A value of the input. -/
def valOf (j : Json) : XJ PV :=
  match j with
  | .num n => .prim (.num (n.mantissa / (10 ^ n.exponent : Int)))
  | .str s => .prim (.str s)
  | .bool b => .prim (.bool b)
  | .null => .prim .null
  | j => match (j.getObjVal? "ext").toOption with | some a => .ext (natOf a) | none => .undef

/-- An object of the input. -/
def hostOf (j : Json) : Host PV :=
  let has (k : String) : Bool := (j.getObjVal? k).isOk
  { proto := match (j.getObjVal? "proto").toOption with
      | none => some (.ext 0)
      | some .null => none
      | some a => some (.ext (natOf a))
    arr := has "arr", call := has "call", comp := has "comp", ext := !(has "ext")
    pxy := (j.getObjVal? "over").toOption.map (fun a => (.ext (natOf a), (j.getObjValAs? Bool "has").toOption))
    props := (arr ((j.getObjVal? "props").toOption.getD .null)).filterMap (fun p => match arr p with
      -- `length` of an array is writable, neither enumerable nor configurable (ECMA-262 10.4.2)
      | [k, v] => let k := StateExt.Cmd.keyOf k; let c := !(has "arr" && decide (k = PKey.length)); some (k, .data (valOf v) true c c)
      | _ => none) }

instance : Inhabited (Ex PV) := ⟨.undef⟩
instance : Inhabited (Sm PV) := ⟨.print .undef⟩

/-- An expression of the input. -/
partial def exOf (j : Json) : Ex PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arr a
      let e (i : Nat) : Ex PV := exOf (l.getD i .null)
      let k (i : Nat) : PKey := StateExt.Cmd.keyOf (l.getD i .null)
      match op with
      | "ext" => .host (natOf a)
      | "var" => .var (natOf a)
      | "obj" => l.foldl (fun o p => match arr p with | [k, v] => .fld o (StateExt.Cmd.keyOf k) (exOf v) | _ => o) (.obj false)
      | "arr" => l.zipIdx.foldl (fun o (v, i) => .fld o (.idx i) (exOf v)) (.obj true)
      | "get" => .get (e 0) (k 1)
      | "has" => .has (e 0) (k 1)
      | "same" => .same (e 0) (e 1)
      | "proto" => .proto (exOf a)
      | "isArr" => .isArr (exOf a)
      | "wrap" => .wrap (exOf a)
      | "create" => .create (exOf a)
      | _ => .undef
    | _ => .undef
  | j => match valOf j with | .prim p => .prim p | _ => .undef

/-- A statement of the input. -/
partial def smOf (j : Json) : Sm PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arr a
      let e (i : Nat) : Ex PV := exOf (l.getD i .null)
      let x : Nat := natOf (l.getD 0 .null)
      let k : PKey := StateExt.Cmd.keyOf (l.getD 1 .null)
      match op with
      | "const" => .const x (e 1)
      | "state" => .state x (e 1)
      | "asg" => .asg x (e 1)
      | "set" => .set (e 0) k (e 2)
      | "del" => .del (e 0) k
      | "push" => .push (e 0) (e 1)
      | "setProto" => .setProto ((l.getD 0 .null).getBool?.toOption.getD false) (e 1) (e 2)
      | "try" => .attempt (smOf a)
      | _ => .print (exOf a)
    | _ => .print .undef
  | _ => .print .undef

/-- The memory before the program. -/
def h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩

/-- The values of the sources before the program. -/
def σ0 : Nat → SV PV := fun i => if i = cell then .mem h0 else .unset

/-- [[Equals]] of every source. -/
def eq0 : Nat → SV PV → SV PV → Bool := fun _ => svEq O

/-- The component as a graph of the machine: the effects of `reactions`. -/
def graphOf (l : List (Host PV)) (rs : List (List (Sm PV))) (ρ : Bds PV) : Graph (SV PV) :=
  ⟨fun _ => .pure .missing, fun e => effectOf (envOf l) (heapOf l) (jsOf l) ((rs[e]?).getD []) ρ, rs.length, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq0, none, fun _ => false, .spec⟩

/-- The subcommand: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let l := (arr (field "host")).map hostOf
  let setup := (arr (field "setup")).map smOf
  let reactions := (arr (field "reactions")).map (fun r => (arr r).map smOf)
  let ops := (arr (field "ops")).map (fun r => (arr r).map smOf)
  let E := envOf l
  let K := heapOf l
  let J := jsOf l
  let ρ : Bds PV ← match ((evalP E K J setup [] (endRun h0)).exec eq0 σ0).1 with
    | .ok ρ _ => .ok ρ
    | .err _ _ => .error "the script throws"
  let g := graphOf l reactions ρ
  let step (st : St (SV PV)) : Except String (St (SV PV)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    | .error _ => .error "an effect throws"
    | .depthExceeded _ => .error "the flush did not complete"
  let mark : M PV Unit := printL "{}"
  let st ← step (topRun g (top (script E K J setup [])) (init g σ0))
  let st ← ops.foldlM (fun (st : St (SV PV)) ss => step (topRun g (top (script E K J ss ρ)) (topRun g (top mark) st))) st
  let line (s : String) : Json := (Json.parse s).toOption.getD (.str s)
  let steps := (memOf st).log.foldl (fun (acc : List (List Json)) s => if s = "{}" then [] :: acc else match acc with
    | x :: xs => (line s :: x) :: xs
    | [] => [[line s]]) [[]]
  pure (Json.mkObj [("log", .arr (steps.reverse.map (fun s => Json.arr s.reverse.toArray)).toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-07`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-07",
     summary := "run a component with state proxies: what is proxied, identity, prototypes, nested proxies, cycles (Annex D.1, package 04-state-07)",
     run := run }]

end SvelteReactivity.Pkg04State07.Cmd
