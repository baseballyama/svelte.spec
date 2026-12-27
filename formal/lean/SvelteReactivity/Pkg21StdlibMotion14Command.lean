/-
  Annex D.1, package 21-stdlib-motion-14: the command `svelte-model pkg-21-stdlib-motion-14`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package (`mount`,
  `Page.step`) on a component whose element has one attach tag, or on each of an array of them,
  given as JSON:

    { "vars": [E...], "ders": [E...], "fns": [[S...]...], "objs": [{"update": E, "destroy": E}...],
      "atts": [[E, E]...], "expr": E, "boundary": b, "ops": [{"run": [S...]} | {"hide": true}...] }

  * `vars`: the initial values of the state variables; `ders`: the deriveds; `fns`: the functions;
    `objs`: the objects, with their two properties; `atts`: the attachments `fromAction(a, f)`, where
    the second is undefined if it is not given; `expr`: the attachment expression.
  * E: a JSON primitive, {"undef": true}, {"v": i} (a variable), {"d": i} (a derived), {"fn": i}, {"obj": i},
    {"att": i}, {"arg": i} (an argument of the function), {"add": [E, E]}, {"mod": [E, n]}, {"if": [E, E, E]}.
  * S: {"log": [label, E...]}, {"args": label} (the number of arguments and all of them), {"self": i} (whether
    the this value is the object i), {"set": [i, E]}, {"when": [E, [S...]]}, {"throw": message}, {"return": E},
    {"effect": [S...]}, {"cleanup": [S...]} (returns a function).

  Output: for the mount and for each operation, each followed by a flush: the lines printed, the exception
  that leaves it, the exceptions that the boundary handled, and whether an attachment was applied.
-/
import SvelteReactivity.Pkg21StdlibMotion14
import SvelteCore.Command

namespace SvelteReactivity.Pkg21StdlibMotion14.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06

/-- The values of the executable page: primitives, and the functions, objects, attachments and the element of
  the page by number. -/
inductive Val where
  | undef
  | null
  | num (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | fn (i : Nat)
  | obj (i : Nat)
  | att (i : Nat)
  | el
  deriving DecidableEq, Repr

instance : Inhabited Val := ⟨.undef⟩

/-- ToBoolean. -/
def truthy : Val → Bool
  | .undef | .null => false
  | .num n => n != 0
  | .str s => s != ""
  | .bool b => b
  | _ => true
/-- Whether a value is undefined or null. -/
def nullish : Val → Bool
  | .undef | .null => true
  | _ => false
/-- `a + b`, for the values of the input. -/
def addV : Val → Val → Val
  | .num a, .num b => .num (a + b)
  | .str a, .str b => .str (a ++ b)
  | _, _ => .undef
/-- `a % n`, for integers that are not negative. -/
def modV (n : Nat) : Val → Val
  | .num a => .num (a % n)
  | _ => .undef
/-- A value as the tests show it. -/
def shown : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .num n => toString n
  | .str s => s
  | .bool b => toString b
  | .fn i => s!"f{i}"
  | .obj i => s!"o{i}"
  | .att i => s!"a{i}"
  | .el => "<p>"

/-- The elements of a JSON array. -/
def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
/-- An element of a JSON array. -/
def idx (j : Json) (i : Nat) : Json := (arr j).getD i .null
/-- A natural number of the input. -/
def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
/-- A String of the input. -/
def str (j : Json) : String := j.getStr?.toOption.getD ""
/-- A field of the input. -/
def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- An expression, in terms of how a signal is read. -/
partial def evalE {C : Type} [Inhabited C] (read : Sig → (Val → C) → C) (args : List Val) (j : Json) (k : Val → C) : C :=
  match j with
  | .num n => k (.num n.mantissa)
  | .str s => k (.str s)
  | .bool b => k (.bool b)
  | .null => k .null
  | _ =>
    if let some i := field j "v" then read (.src (nat i)) k
    else if let some i := field j "d" then read (.der (nat i)) k
    else if let some i := field j "fn" then k (.fn (nat i))
    else if let some i := field j "obj" then k (.obj (nat i))
    else if let some i := field j "att" then k (.att (nat i))
    else if let some i := field j "arg" then k (args.getD (nat i) .undef)
    else if let some a := field j "add" then evalE read args (idx a 0) (fun x => evalE read args (idx a 1) (fun y => k (addV x y)))
    else if let some a := field j "mod" then evalE read args (idx a 0) (fun x => k (modV (nat (idx a 1)) x))
    else if let some a := field j "if" then evalE read args (idx a 0) (fun x => evalE read args (idx a (if truthy x then 1 else 2)) k)
    else k .undef

instance : Inhabited (Code Val String) := ⟨.ret .undef⟩
instance : Inhabited (XProg Val String) := ⟨.ret .undef⟩

/-- An expression, in code. -/
def evalC (args : List Val) (j : Json) (k : Val → Code Val String) : Code Val String :=
  evalE (fun s k => .get s (fun r => match r with | .ok v => k v | .error x => .throw x)) args j k

/-- The function of a derived. -/
def derOf (j : Json) : XProg Val String :=
  evalE (fun s k => .read s (fun r => match r with | .ok v => k v | .error x => .throw x)) [] j .ret

/-- The expressions of a list, in order. -/
def evalAll (args : List Val) : List Json → List Val → (List Val → Code Val String) → Code Val String
  | [], acc, k => k acc
  | j :: js, acc, k => evalC args j (fun x => evalAll args js (acc ++ [x]) k)

/-- The statements of a function, then `k`. -/
partial def codeOf (this : Val) (args : List Val) (l : List Json) (k : Code Val String) : Code Val String :=
  match l with
  | [] => k
  | j :: rest =>
    let next := codeOf this args rest k
    if let some p := field j "log" then
      evalAll args (arr p).tail [] (fun vs => .print (" ".intercalate (str (idx p 0) :: vs.map shown)) next)
    else if let some p := field j "args" then .print (" ".intercalate (str p :: toString args.length :: args.map shown)) next
    else if let some i := field j "self" then .print s!"self {decide (this = .obj (nat i))}" next
    else if let some p := field j "set" then evalC args (idx p 1) (fun v => .set (nat (idx p 0)) v next)
    else if let some p := field j "when" then
      evalC args (idx p 0) (fun x => if truthy x then codeOf this args (arr (idx p 1)) next else next)
    else if let some m := field j "throw" then .throw (str m)
    else if let some e := field j "return" then evalC args e .ret
    else if let some b := field j "effect" then .effect (codeOf .undef [] (arr b) (.ret .undef)) next
    else if let some b := field j "cleanup" then .fn (codeOf .undef [] (arr b) (.ret .undef))
    else next

/-- An expression without signals. -/
def constant (j : Json) : Val := evalE (C := Val) (fun _ _ => .undef) [] j id

/-- The host and the functions of a page. -/
def envOf (fns : List Json) (objs : List (Val × Val)) (atts : List (Val × Val)) : Env Val String where
  h := { orphan := "effect_orphan", truthy := truthy, nullish := nullish, strictEq := fun a b => decide (a = b)
         isObj := fun v => match v with | .fn _ | .obj _ | .att _ | .el => true | _ => false
         undef := .undef, action := fun _ _ _ => .ret .undef, attach := fun _ _ => .ret .undef, deep := .ret }
  call := fun f this args => match f with
    | .fn i => match fns[i]? with
      | some b => codeOf this args (arr b) (.ret .undef)
      | none => .throw "TypeError"
    | _ => .throw "TypeError"
  updateOf := fun r => match r with | .obj i => (objs.getD i (.undef, .undef)).1 | _ => .undef
  destroyOf := fun r => match r with | .obj i => (objs.getD i (.undef, .undef)).2 | _ => .undef
  conv := fun f => match f with | .att i => atts[i]? | _ => none
  el := .el
  tdThis := .null

/-- What happened in a page since `n` events. -/
def report (n : Nat) (w : W Val String Unit) : Json :=
  let l := w.log.drop n
  let inner := l.filterMap (fun e => match e with | .inner e => some e | _ => none)
  Json.mkObj [("lines", .arr (inner.filterMap (fun e => match e with | .print t => some (.str t) | _ => none)).toArray),
    ("throws", (inner.filterMap (fun e => match e with | .uncaught x => some (Json.str x) | _ => none)).head?.getD .null),
    ("handled", .arr (inner.filterMap (fun e => match e with | .handled x => some (.str x) | _ => none)).toArray),
    ("applied", .bool (l.any (fun e => match e with | .new _ => true | _ => false)))]

/-- The graph of a page. -/
def graphOf (ders : List Json) : XGraph Val String Unit where
  fn := fun i => derOf (ders.getD i .null)
  strictEq := fun a b => decide (a = b)
  stale := ()
  isError := fun _ => true

/-- Runs a component. -/
def runOne (j : Json) : Json :=
  let get := fun k => arr ((field j k).getD .null)
  let g := graphOf (get "ders")
  let E := envOf (get "fns") ((get "objs").map (fun o => (constant ((field o "update").getD .null), constant ((field o "destroy").getD .null))))
    ((get "atts").map (fun a => (constant (idx a 0), constant (idx a 1))))
  let vals := (get "vars").map constant
  let p0 : Page Val String Unit := mount g E (fun i => vals.getD i .undef) (evalC [] ((field j "expr").getD .null) .ret)
    (match field j "boundary" with | some (.bool b) => b | _ => false)
  let p1 := p0.step g E (.flush 100)
  let ops := (get "ops").map (fun o => match field o "run" with
    | some b => Op.handler (codeOf .undef [] (arr b) (.ret .undef))
    | none => .remove)
  let (_, out) := ops.foldl (fun (acc : Page Val String Unit × List Json) o =>
    let p := acc.1.runOps g E [o, .flush 100]
    (p, acc.2 ++ [report acc.1.w.log.length p.w])) (p1, [report 0 p1.w])
  Json.mkObj [("steps", .arr out.toArray)]

/-- Runs a component, or each component of an array. -/
def run (j : Json) : Except String Json :=
  match j with
  | .arr l => pure (.arr (l.map runOne))
  | _ => pure (runOne j)

/-- The command of the package 21-stdlib-motion-14 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-21-stdlib-motion-14",
     summary := "run an element with an attach tag whose attachments are made with fromAction (Annex D.1, package 21-stdlib-motion-14)",
     run := run }]

end SvelteReactivity.Pkg21StdlibMotion14.Cmd
