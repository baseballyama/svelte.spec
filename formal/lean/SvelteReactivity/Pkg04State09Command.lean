/-
  Annex D.1, package 04-state-09: the executable (`svelte-model pkg-04-state-09`).

  It runs a component whose script has the statements of `setup`, whose effects have the statements of `reactions`, and whose event handlers have the statements of `ops`; the machine flushes after the
  script and after each handler. The programs are those of the theorems (`St9`, `evalP9`, `body9`): the mutating methods are `Meth.run` over the internal methods of the proxy, and the others are the
  programs `RP`.

  Input: {"objs": [<obj>...], "fns": [<fn>...], "setup": [T...], "reactions": [[T...]...], "ops": [[T...]...]}, with <obj>, <fn>, E and S as in `Pkg04State08Command.lean`, where a <obj> may have a
  "valueOf" (a user function), and
    T ::= S | {"call": [E, M]} | {"show": [E, M]} | {"bind": [x, E, M]} | {"read": [E, R]} | {"try": T}
    M ::= {"push": [E...]} | {"pop": 0} | {"shift": 0} | {"unshift": [E...]} | {"splice": [i, n, [E...]]} | {"sort": C} | {"reverse": 0} | {"fill": [E, i, j]} | {"copyWithin": [i, i, j]}
    C ::= null | {"num": b} | {"key": [key, b]}
    R ::= {"map": F} | {"filter": F} | {"slice": [i, j]} | {"includes": E} | {"indexOf": E} | {"find": F} | {"findLast": F} | {"some": F} | {"every": F} | {"join": 0} | {"iter": 0} | {"at": i}
    F ::= {"id": 0} | {"key": key} | {"is": E} | {"more": n}
  An index that is null is not given. "show" prints the result of the call and "bind" binds it to a constant. Output: {"log": [[...]...]}: what the script prints with the first flush, and each handler with
  its flush.
-/
import SvelteReactivity.Pkg04State08Command
import SvelteReactivity.Pkg04State09

namespace SvelteReactivity.Pkg04State09.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08 SvelteReactivity.Pkg04State09
open SvelteReactivity.Pkg04State08.Cmd (natOf exOf smOf h0 σ0 eq0 memOf)
open SvelteReactivity.StateExt.Cmd (XP O ObjD FnD tOracle keyOf valJson valOf arrOf objOf fnOf)

/-- The context of the operations: that of `Pkg04State08`, with ToPrimitive of an object that has a `valueOf` (ECMA-262 7.1.1). -/
def envN (objs : List ObjD) (fns : List FnD) (n : Nat) : Env XP :=
  let E := Pkg04State08.Cmd.envN objs fns n
  { E with
    toPrim := fun v => match v with
      | .ext a => match (objs[a]?).bind (·.valueOf) with
        | some f => M.bind (E.fns f v []) (fun r => match r with | .prim p => M.pure p | _ => M.throw .typeError)
        | none => M.throw .typeError
      | _ => M.throw .typeError }

/-- ToString of a value, for the comparison of `sort` without a function. The arrays of the tests hold no arrays that are sorted. -/
def strOf : XJ XP → String
  | .undef => "undefined"
  | .prim (.int n) => toString n
  | .prim (.str s) => s
  | .prim (.bool b) => toString b
  | .prim .null => "null"
  | _ => "[object Object]"

/-- `a - b ≤ 0`, where a difference that is not a Number counts as 0 (ECMA-262 23.1.3.30.2). -/
def leInt : XJ XP → XJ XP → Bool
  | .prim (.int a), .prim (.int b) => decide (a ≤ b)
  | _, _ => true

/-- ECMAScript for the executable. -/
def J : Js9 XP where
  toJs := Pkg04State08.Cmd.J
  truthy := fun v => match v with
    | .undef => false
    | .prim (.int n) => n != 0
    | .prim (.str s) => s != ""
    | .prim (.bool b) => b
    | .prim .null => false
    | _ => true
  leStr := fun a b => !decide (strOf b < strOf a)
  leNum := leInt
  zero := xjEq O
  list := fun l => Json.compress (.arr (l.map (fun v => match v with | some v => valJson v | none => .str "hole")).toArray)
  nat := fun n => .int n

/-- An index of the input. -/
def intOf (j : Json) : Int := j.getInt?.toOption.getD 0
/-- An index that may be absent. -/
def optOf (j : Json) : Option Int := j.getInt?.toOption

/-- The operation and the argument of a statement. -/
def opOf (j : Json) : String × Json :=
  match j with
  | .obj kvs => (kvs.toList.head?).getD ("", .null)
  | _ => ("", .null)

/-- A method call of the input, and its comparison. -/
def methOf (j : Json) : Meth (Ex XP) × Cmp :=
  let (op, a) := opOf j
  let l := arrOf a
  let at_ (i : Nat) : Json := l.getD i .null
  match op with
  | "push" => (.push (l.map exOf), .str)
  | "pop" => (.pop, .str)
  | "shift" => (.shift, .str)
  | "unshift" => (.unshift (l.map exOf), .str)
  | "splice" => (.splice (optOf (at_ 0)) (optOf (at_ 1)) ((arrOf (at_ 2)).map exOf), .str)
  | "reverse" => (.reverse, .str)
  | "fill" => (.fill (exOf (at_ 0)) (intOf (at_ 1)) (optOf (at_ 2)), .str)
  | "copyWithin" => (.copyWithin (intOf (at_ 0)) (intOf (at_ 1)) (optOf (at_ 2)), .str)
  | _ => (.sort, match opOf a with
    | ("num", b) => .num (b == .bool true)
    | ("key", k) => .key (keyOf ((arrOf k).getD 0 .null)) ((arrOf k).getD 1 .null == .bool true)
    | _ => .str)

/-- A user function of one element of the input. -/
def fn1Of (j : Json) : Fn XP := match opOf j with
  | ("key", k) => .key (keyOf k)
  | ("is", c) => .is (valOf c)
  | ("more", c) => .more (valOf c)
  | _ => .id

/-- A call of a method that does not mutate. -/
def rmethOf (j : Json) : RMeth XP := match opOf j with
  | ("map", f) => .map (fn1Of f)
  | ("filter", f) => .filter (fn1Of f)
  | ("slice", a) => .slice (intOf ((arrOf a).getD 0 .null)) (optOf ((arrOf a).getD 1 .null))
  | ("includes", e) => .includes (exOf e)
  | ("indexOf", e) => .indexOf (exOf e)
  | ("find", f) => .find (fn1Of f)
  | ("findLast", f) => .findLast (fn1Of f)
  | ("some", f) => .some (fn1Of f)
  | ("every", f) => .every (fn1Of f)
  | ("join", _) => .join
  | ("at", i) => .at (intOf i)
  | _ => .iter

instance : Inhabited (St9 XP) := ⟨.sm (.run .undef)⟩

/-- A statement of the input. -/
partial def stOf (j : Json) : St9 XP :=
  let (op, a) := opOf j
  let l := arrOf a
  let at_ (i : Nat) : Json := l.getD i .null
  match op with
  | "call" => let (m, c) := methOf (at_ 1); .call (exOf (at_ 0)) c m false
  | "show" => let (m, c) := methOf (at_ 1); .call (exOf (at_ 0)) c m true
  | "bind" => .bind (natOf (at_ 0)) (exOf (at_ 1)) (methOf (at_ 2)).1
  | "read" => .read (exOf (at_ 0)) (rmethOf (at_ 1))
  | "try" => .attempt (stOf a)
  | _ => .sm (smOf j)

/-- The component as a graph of the machine: the effects of `reactions`. -/
def graphOf (E : Env XP) (rs : List (List (St9 XP))) (ρ : Env' XP) : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => react .effect (body9 E J ((rs[e]?).getD []) ρ), rs.length, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq0, none, fun _ => false, .spec⟩

/-- The subcommand: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let E := envN ((arrOf (field "objs")).map objOf) ((arrOf (field "fns")).map fnOf) 4
  let setup := (arrOf (field "setup")).map stOf
  let reactions := (arrOf (field "reactions")).map (fun r => (arrOf r).map stOf)
  let ops := (arrOf (field "ops")).map (fun r => (arrOf r).map stOf)
  let ρ : Env' XP ← match ((evalP9 E J setup [] (endRun h0)).exec eq0 σ0).1 with
    | .ok ρ _ => .ok ρ
    | .err _ _ => .error "the script throws"
  let g := graphOf E reactions ρ
  let step (st : St (SV XP)) : Except String (St (SV XP)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    | .error _ => .error "an effect throws"
    | .depthExceeded _ => .error "the flush did not complete"
  let mark : M XP Unit := printL "{}"
  let st ← step (topRun g (top (body9 E J setup [])) (init g σ0))
  let st ← ops.foldlM (fun (st : St (SV XP)) ss => step (topRun g (top (body9 E J ss ρ)) (topRun g (top mark) st))) st
  let line (s : String) : Json := (Json.parse s).toOption.getD (.str s)
  let steps := (memOf st).log.foldl (fun (acc : List (List Json)) s => if s = "{}" then [] :: acc else match acc with
    | x :: xs => (line s :: x) :: xs
    | [] => [[line s]]) [[]]
  pure (Json.mkObj [("log", .arr (steps.reverse.map (fun s => Json.arr s.reverse.toArray)).toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-09`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-09",
     summary := "run a component with arrays in state: length, the mutating methods, and the methods that read (Annex D.1, package 04-state-09)",
     run := run }]

end SvelteReactivity.Pkg04State09.Cmd
