/-
  Annex D.1, package 04-state-06: the subcommand `pkg-04-state-06` of `svelte-model`
  (sec-annex-d-core-executable). It runs an application of one component and its modules on the machine of
  `Theorems.lean`: the statements of the modules at the top level, the instance script in the effect of the component,
  the reactions that the component creates (`reaction`), and event handlers (`handler`), each followed by a flush.
  The programs are those of the theorems (`Tm`, `Dl`, `evalT`, `evalDs`).

  Input (JSON):
    { "loaded": bool,            a legacy-mode component is loaded in the application
      "mode": "runes" | "legacy", the mode of the component
      "module": [D...],          the statements of the modules, in the order of their evaluation
      "component": [D...],       the statements of the instance script
      "reactions": [[K, E]...],  the reactions that the component creates, in order
      "ops": [E...] }            event handlers, in order, each followed by a flush
    K ::= "block" (an expression of a block) | "tag" (an expression tag with a call) | "plain" (another expression tag)
        | "effect"
    D ::= {"state": [x, E]} | {"raw": [x, E]} | {"const": [x, E]} | {"run": E}
    E ::= json number | string | Boolean | null | {"undef": true} | {"obj": [[key, E]...]} | {"arr": [E...]} | {"var": x}
        | {"let": [x, E, E]} | {"state": [x, E, E]} | {"raw": [x, E, E]} | {"asg": [x, E]} | {"get": [E, key]}
        | {"set": [E, key, E]} | {"del": [E, key]} | {"push": [E, E]} | {"fn": [x, E]} | {"call": [E, E]}
        | {"rec": [M...]} | {"seq": [E...]} | {"if": [E, E, E]} | {"bin": [op, E, E]} | {"untrack": E} | {"derived": E}
        | {"try": E} | {"print": E}
    M ::= ["cell", key, x] | ["get", key, E] | ["val", key, E]
  The names x are numbers.
  Output: {"log": [[...]...], "failed": [n...]}: the values printed by the setup with the first flush and by each
  operation with its flush, and the numbers of the reactions that have failed at the end.
-/
import SvelteReactivity.Pkg04State05Command
import SvelteReactivity.Pkg04State06Sim

namespace SvelteReactivity.Pkg04State06.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State06
open SvelteReactivity.Pkg04State05.Cmd (PV O E strOf numOf arith show1 memOf)

/-- The binary operators of the tests (ECMA-262 13.15.3), whose results are primitives. -/
def bin (op : String) (a b : XJ PV) : PV :=
  match op with
  | "===" => .bool (xjEq O a b)
  | "+" => match a, b with
    | .prim (.str _), _ | _, .prim (.str _) => .str (strOf a ++ strOf b)
    | _, _ => arith op (numOf a) (numOf b)
  | _ => arith op (numOf a) (numOf b)

/-- ECMAScript for the executable. -/
def J : JS PV where
  truthy := Pkg04State05.Cmd.J.truthy
  bin := bin
  thrown := fun x => .str (match x with | .typeError => "TypeError" | .rangeError => "RangeError" | .rt c => c)
  show_ := fun v => Json.compress (show1 v)

/-- The elements of an array of the input. -/
def arr (j : Json) : List Json := StateExt.Cmd.arrOf j

/-- A name of the input. -/
def nameOf (j : Json) : Nat := j.getNat?.toOption.getD 0

instance : Inhabited (Tm PV) := ⟨.undef⟩

/-- An expression of the input. `c` is the mode of the component: the mode of the deriveds that its initialization creates,
  also through functions of the modules (state.unsafe-mutation.mode). -/
partial def tmOf (c : Option Mode) (j : Json) : Tm PV :=
  match j with
  | .num n => .prim (.num (n.mantissa / (10 ^ n.exponent : Int)))
  | .str s => .prim (.str s)
  | .bool b => .prim (.bool b)
  | .null => .prim .null
  | .arr _ => .undef
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arr a
      let at_ (i : Nat) : Json := l.getD i .null
      let e (i : Nat) : Tm PV := tmOf c (at_ i)
      let k (i : Nat) : PKey := StateExt.Cmd.keyOf (at_ i)
      match op with
      | "obj" => l.foldl (fun o p => match arr p with | [k, v] => .fld o (StateExt.Cmd.keyOf k) (tmOf c v) | _ => o) (.obj false)
      | "arr" => l.zipIdx.foldl (fun o (v, i) => .fld o (.idx i) (tmOf c v)) (.obj true)
      | "var" => .var (nameOf a)
      | "let" => .letv (nameOf (at_ 0)) (e 1) (e 2)
      | "state" => .state false (nameOf (at_ 0)) (e 1) (e 2)
      | "raw" => .state true (nameOf (at_ 0)) (e 1) (e 2)
      | "asg" => .asg (nameOf (at_ 0)) (e 1)
      | "get" => .get (e 0) (k 1)
      | "set" => .set (e 0) (k 1) (e 2)
      | "del" => .del (e 0) (k 1)
      | "push" => .push (e 0) (e 1)
      | "fn" => .lam (nameOf (at_ 0)) (e 1)
      | "call" => .app (e 0) (e 1)
      | "rec" => l.foldl (fun r m => match arr m with
        | [.str "cell", key, x] => .rcell r (StateExt.Cmd.keyOf key) (nameOf x)
        | [.str "get", key, b] => .rget r (StateExt.Cmd.keyOf key) (tmOf c b)
        | [.str "val", key, b] => .rval r (StateExt.Cmd.keyOf key) (tmOf c b)
        | _ => r) .rnil
      | "seq" => match l.reverse with
        | [] => .undef
        | x :: xs => xs.foldl (fun r y => .seq (tmOf c y) r) (tmOf c x)
      | "if" => .ite (e 0) (e 1) (e 2)
      | "bin" => .bin ((at_ 0).getStr?.toOption.getD "") (e 1) (e 2)
      | "untrack" => .untrack (tmOf c a)
      | "derived" => .derived c (tmOf c a)
      | "try" => .attempt (tmOf c a)
      | "print" => .print (tmOf c a)
      | _ => .undef
    | _ => .undef

/-- A statement of the input. -/
def dlOf (c : Option Mode) (j : Json) : Dl PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [("state", a)] => .state false (nameOf ((arr a).getD 0 .null)) (tmOf c ((arr a).getD 1 .null))
    | [("raw", a)] => .state true (nameOf ((arr a).getD 0 .null)) (tmOf c ((arr a).getD 1 .null))
    | [("const", a)] => .const (nameOf ((arr a).getD 0 .null)) (tmOf c ((arr a).getD 1 .null))
    | [("run", a)] => .run (tmOf c a)
    | _ => .run .undef
  | _ => .run .undef

/-- The kind of a reaction of the input (sec-reactivity-effect-kinds). -/
def kindOf (j : Json) : RK :=
  match j with
  | .str "block" => Place.blockExpr.kind
  | .str "tag" => Place.callTag.kind
  | .str "plain" => Place.plainTag.kind
  | _ => .effect

/-- The bindings after a run of the statements. -/
def bindings (r : Res PV (Rho PV)) (ρ : Rho PV) : Rho PV := match r with | .ok ρ' _ => ρ' | .err _ _ => ρ

/-- The subcommand: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let loaded := (field "loaded").getBool?.toOption.getD false
  let c : Option Mode := match field "mode" with | .str "runes" => some .runes | .str "legacy" => some .legacy | _ => none
  let fuel := 60
  let modules := (arr (field "module")).map (dlOf c)
  let component := (arr (field "component")).map (dlOf c)
  let reactions := (arr (field "reactions")).map (fun r => (kindOf ((arr r).getD 0 .null), tmOf c ((arr r).getD 1 .null)))
  let ops := (arr (field "ops")).map (tmOf c)
  let h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
  let eq : Nat → SV PV → SV PV → Bool := fun _ => svEq O
  let σ0 : Nat → SV PV := fun i => if i = cell then .mem h0 else .unset
  let M1 : M PV (Rho PV) := evalDs E J loaded fuel modules []
  let r1 := (M1 (endRun h0)).exec eq σ0
  let ρ1 := bindings r1.1 []
  let M2 : M PV (Rho PV) := inRun .effect (evalDs E J loaded fuel component ρ1)
  let ρ := bindings ((M2 (endRun r1.1.mem)).exec eq r1.2.2).1 ρ1
  let unit (m : M PV (Rho PV)) : M PV Unit := M.bind m (fun _ => M.pure ())
  let g : Graph (SV PV) := ⟨fun _ => .pure .missing,
    fun e => match reactions[e]? with
      | some (k, t) => reaction E J loaded c k fuel t ρ
      | none => react .effect (M.pure ()),
    reactions.length, fun _ => none, fun _ => .user, fun _ _ => none, some eq, none, fun _ => false, .spec⟩
  let step (st : St (SV PV)) : Except String (St (SV PV)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    -- an exception that no reaction catches ends the flush; the tests have it in the last reaction
    | .error st' => .ok st'
    | .depthExceeded _ => .error "the flush did not complete"
  let mark : M PV Unit := printM "{}"
  let st ← step (topRun g (top (unit M2)) (topRun g (top (unit M1)) (init g σ0)))
  let st ← ops.foldlM (fun (st : St (SV PV)) t => step (topRun g (top (handler E J loaded fuel t ρ)) (topRun g (top mark) st))) st
  let line (s : String) : Json := (Json.parse s).toOption.getD (.str s)
  let steps := (memOf st).log.foldl (fun (acc : List (List Json)) s => if s = "{}" then [] :: acc else match acc with
    | x :: xs => (line s :: x) :: xs
    | [] => [[line s]]) [[]]
  pure (Json.mkObj [("log", .arr (steps.reverse.map (fun s => Json.arr s.reverse.toArray)).toArray),
    ("failed", .arr (((List.range reactions.length).filter (fun e => decide (e ∈ st.failed))).map (fun (e : Nat) => (.num e : Json))).toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-06`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-06",
     summary := "run a component and its modules: unsafe mutation, modules, passing state (Annex D.1, package 04-state-06)",
     run := run }]

end SvelteReactivity.Pkg04State06.Cmd
