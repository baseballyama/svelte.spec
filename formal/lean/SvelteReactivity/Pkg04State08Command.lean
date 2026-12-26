/-
  Annex D.1, package 04-state-08: the executable (`svelte-model pkg-04-state-08`).

  It runs a component whose script has the statements of `setup`, whose effects have the statements of `reactions`, and whose event handlers
  have the statements of `ops`; the machine flushes after the script and after each handler. The programs are those of the
  theorems (`Ex`, `Sm`, `evalP`, `body`), and [[Set]], [[DefineOwnProperty]] and `Object.freeze` are `setValY`, `defineY` and `freezeY`.

  Input: {"objs": [<obj>...], "fns": [<fn>...], "setup": [S...], "reactions": [[S...]...], "ops": [[S...]...]}, where <obj> and <fn> are those
  of `StateExtCommand.lean` (0: %Object.prototype%, 1: %Array.prototype%), and
    S ::= {"run": E} | {"state": [x, E]} | {"const": [x, E]} | {"print": E} | {"keys": E} | {"ownKeys": E} | {"desc": [E, key]}
        | {"define": [E, key, <din>]} | {"freeze": E} | {"try": S}
    <din> ::= {"value"?: E, "w"?: b, "e"?: b, "c"?: b, "get"?: true}
    E ::= number | string | boolean | null | {"undef": true} | {"ext": a} | {"var": x} | {"obj": [[key, E]...]} | {"arr": [E...]}
        | {"get": [E, key]} | {"has": [E, key]} | {"same": [E, E]} | {"asg": [E, key, E]} | {"del": [E, key]} | {"untrack": E}
  The names x are numbers. Output: {"log": [[...]...]}: what the script prints with the first flush, and each handler with its
  flush.
-/
import SvelteReactivity.StateExtCommand
import SvelteReactivity.Pkg04State08

namespace SvelteReactivity.Pkg04State08.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.StateExt.Cmd (XP O ObjD FnD tOracle keyOf keyJson valJson valOf arrOf objOf fnOf logLine)

/-- The context of the operations at call depth `n`: the user functions call the operations of depth `n - 1`. The invariants of Proxy objects are those of
  ECMA-262 (`ecma`). -/
def envN (objs : List ObjD) (fns : List FnD) : Nat → Env XP
  | 0 => { O := O, T := tOracle objs, dev := true, fns := fun _ _ _ => M.pure .undef, toPrim := fun _ => M.throw .typeError, inv := ecma O }
  | n + 1 =>
    let E := envN objs fns n
    { O := O, T := tOracle objs, dev := true, toPrim := fun _ => M.throw .typeError, inv := ecma O
      fns := fun f this args => match fns[f]? with
        | some (.getKey k) => vGet E this k
        | some (.setKey k) => M.bind (setValY E this k (args.headD .undef)) (fun _ => M.pure .undef)
        | some (.ret v) => M.pure (valOf v)
        | some (.logRet l v) => M.bind (logLine (Json.compress (.str l))) (fun _ => M.pure v)
        | none => M.pure .undef }

/-- ECMAScript for the executable. -/
def J : Js XP where
  bool := .bool
  value := fun v => Json.compress (valJson v)
  keys := fun ks => Json.compress (.arr (ks.map keyJson).toArray)
  desc := fun d => Json.compress (match d with
    | some (.data x w e c) => Json.mkObj [("value", valJson x), ("writable", .bool w), ("enumerable", .bool e), ("configurable", .bool c)]
    | some (.acc _ _ e c) => Json.mkObj [("enumerable", .bool e), ("configurable", .bool c)]
    | none => .str "undefined")
  thrown := fun x => Json.compress (.str (match x with | .typeError => "TypeError" | .rangeError => "RangeError" | .rt c => c))

/-- A number of the input. -/
def natOf (j : Json) : Nat := j.getNat?.toOption.getD 0

instance : Inhabited (Ex XP) := ⟨.undef⟩
instance : Inhabited (Sm XP) := ⟨.run .undef⟩

/-- An expression of the input. -/
partial def exOf (j : Json) : Ex XP :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arrOf a
      let e (i : Nat) : Ex XP := exOf (l.getD i .null)
      let k : PKey := keyOf (l.getD 1 .null)
      match op with
      | "ext" => .host (natOf a)
      | "var" => .var (natOf a)
      | "obj" => l.foldl (fun o p => match arrOf p with | [k, v] => .fld o (keyOf k) (exOf v) | _ => o) (.obj false)
      | "arr" => l.zipIdx.foldl (fun o (v, i) => .fld o (.idx i) (exOf v)) (.obj true)
      | "get" => .get (e 0) k
      | "has" => .has (e 0) k
      | "same" => .same (e 0) (e 1)
      | "asg" => .asg (e 0) k (e 2)
      | "del" => .del (e 0) k
      | "untrack" => .untrack (exOf a)
      | _ => .undef
    | _ => .undef
  | j => match valOf j with | .prim p => .prim p | _ => .undef

/-- A statement of the input. -/
partial def smOf (j : Json) : Sm XP :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arrOf a
      let e (i : Nat) : Ex XP := exOf (l.getD i .null)
      let x : Nat := natOf (l.getD 0 .null)
      let k : PKey := keyOf (l.getD 1 .null)
      let d : Json := l.getD 2 .null
      let field (n : String) : Option Bool := (d.getObjValAs? Bool n).toOption
      match op with
      | "state" => .state x (e 1)
      | "const" => .const x (e 1)
      | "print" => .print (exOf a)
      | "keys" => .keys false (exOf a)
      | "ownKeys" => .keys true (exOf a)
      | "desc" => .desc (e 0) k
      | "define" => .define (e 0) k ((d.getObjVal? "value").toOption.map exOf) (field "w") (field "e") (field "c") (field "get").isSome
      | "freeze" => .freeze (exOf a)
      | "try" => .attempt (smOf a)
      | _ => .run (exOf a)
    | _ => .run .undef
  | _ => .run .undef

/-- The memory before the program. -/
def h0 : H XP := ⟨[], [], 1, none, 0, false, [], [], [], []⟩

/-- The values of the sources before the program. -/
def σ0 : Nat → SV XP := fun i => if i = cell then .mem h0 else .unset

/-- [[Equals]] of every source. -/
def eq0 : Nat → SV XP → SV XP → Bool := fun _ => svEq O

/-- The component as a graph of the machine: the effects of `reactions`. -/
def graphOf (E : Env XP) (rs : List (List (Sm XP))) (ρ : Env' XP) : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => react .effect (body E J ((rs[e]?).getD []) ρ), rs.length, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq0, none, fun _ => false, .spec⟩

/-- The memory in a state of the machine. -/
def memOf (st : St (SV XP)) : H XP := match st.src.val cell with | .mem h => h | _ => h0

/-- The subcommand: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let E := envN ((arrOf (field "objs")).map objOf) ((arrOf (field "fns")).map fnOf) 4
  let setup := (arrOf (field "setup")).map smOf
  let reactions := (arrOf (field "reactions")).map (fun r => (arrOf r).map smOf)
  let ops := (arrOf (field "ops")).map (fun r => (arrOf r).map smOf)
  let ρ : Env' XP ← match ((evalP E J setup [] (endRun h0)).exec eq0 σ0).1 with
    | .ok ρ _ => .ok ρ
    | .err _ _ => .error "the script throws"
  let g := graphOf E reactions ρ
  let step (st : St (SV XP)) : Except String (St (SV XP)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    | .error _ => .error "an effect throws"
    | .depthExceeded _ => .error "the flush did not complete"
  let mark : M XP Unit := printL "{}"
  let st ← step (topRun g (top (body E J setup [])) (init g σ0))
  let st ← ops.foldlM (fun (st : St (SV XP)) ss => step (topRun g (top (body E J ss ρ)) (topRun g (top mark) st))) st
  let line (s : String) : Json := (Json.parse s).toOption.getD (.str s)
  let steps := (memOf st).log.foldl (fun (acc : List (List Json)) s => if s = "{}" then [] :: acc else match acc with
    | x :: xs => (line s :: x) :: xs
    | [] => [[line s]]) [[]]
  pure (Json.mkObj [("log", .arr (steps.reverse.map (fun s => Json.arr s.reverse.toArray)).toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-08`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-08",
     summary := "run a component with state proxies: get, set, in, defineProperty, delete, freeze and the keys (Annex D.1, package 04-state-08)",
     run := run }]

end SvelteReactivity.Pkg04State08.Cmd
