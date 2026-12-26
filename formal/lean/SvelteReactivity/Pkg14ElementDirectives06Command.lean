/-
  Annex D.1, package 14-element-directives-06: the command `svelte-model pkg-14-element-directives-06`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package (`mount`,
  `Page.step`, `deepOf`) on a component with one element, or on each
  of an array of them, given as JSON:

    { "objs": [O...]?, "vars": [{"init": E, "raw": b}...], "ders": [E...], "fns": [[S...]...],
      "dirs": [{"use": E, "param": [S...]?} | {"attach": [S...]}...], "boundary": b,
      "ops": [{"run": [S...]} | {"hide": true}...] }

  * `vars`: the state variables, `$state(init)` or `$state.raw(init)`; `ders`: the deriveds;
    `fns`: the functions, by number; `param` and `attach`: the code of the function that the parameter
    expression or the attachment expression calls.
  * O is an object outside the runtime, `{"kind": k, "getters": [i...]?}`: a class instance whose
    prototype has a getter that returns the variable i, or an EventTarget (`"event"`).
  * E: a JSON primitive, {"v": i} (a variable), {"d": i} (a derived; only as a whole expression or an
    operand of `add` and `mod` of a derived), {"arg": true} (the value given to the function), {"fn": i},
    {"undef": true}, {"ext": i}, {"get": [E, key]}, {"obj": [[key, E]...]}, {"arr": [E...]}, {"add": [E, E]},
    {"mod": [E, n]}, {"if": [E, E, E]}.
  * S: {"log": [label, E...]}, {"set": [i, E]}, {"put": [E, key, E]}, {"del": [E, key]}, {"call": [E, method, [E...]]},
    {"effect": [S...]}, {"tracking": true}, {"untrack": [S...]}, {"when": [E, [S...]]}, {"throw": message}, {"return": E},
    {"cleanup": [S...]} (returns a function), {"payload": {"update": [S...]?, "destroy": [S...]?}} (returns an object).

  Output: for the mount and for each operation, each followed by a flush: the lines printed, the exception
  that leaves it, and the exceptions that the boundary handled.
-/
import SvelteReactivity.Pkg14ElementDirectives06DeepPage
import SvelteReactivity.StateExtCommand

namespace SvelteReactivity.Pkg14ElementDirectives06.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.StateExt
open SvelteReactivity.StateExt.Cmd (XP O ObjD tOracle stdInv keyOf callMethod)

/-- The values, the exceptions and the abort reasons of the executable page. -/
abbrev Val := SV XP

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

/-- The name of an exception of the runtime. -/
def errName : Err → String
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .rt c => c

/-- The first number of the objects that are the functions of the page. -/
def fnBase : Nat := 1000

/-- The static data of the page: the sources of the variables, which of them are raw, and the oracles. -/
structure Ctx where
  src : Nat → Nat
  raw : Nat → Bool := fun _ => false
  E : Env XP
  D : DOracle

/-- `a + b`, for the values of the input. -/
def addV : XJ XP → XJ XP → XJ XP
  | .prim (.int a), .prim (.int b) => .prim (.int (a + b))
  | .prim (.str a), .prim (.str b) => .prim (.str (a ++ b))
  | _, _ => .undef
/-- `a % n`, for integers that are not negative. -/
def modV (n : Nat) : XJ XP → XJ XP
  | .prim (.int a) => .prim (.int (a % n))
  | _ => .undef
/-- ToBoolean. -/
def truthyV : XJ XP → Bool
  | .undef => false
  | .prim (.int n) => n != 0
  | .prim (.str s) => s != ""
  | .prim (.bool b) => b
  | .prim .null => false
  | _ => true
/-- An object. -/
def isObjV : XJ XP → Bool
  | .undef => false
  | .prim _ => false
  | _ => true

/-- An expression, as an operation on state proxies. -/
partial def evalM (c : Ctx) (arg : XJ XP) (j : Json) : M XP (XJ XP) :=
  match j with
  | .num n => M.pure (.prim (.int n.mantissa))
  | .str s => M.pure (.prim (.str s))
  | .bool b => M.pure (.prim (.bool b))
  | .null => M.pure (.prim .null)
  | _ =>
    let two (a : Json) (f : XJ XP → XJ XP → XJ XP) : M XP (XJ XP) :=
      M.bind (evalM c arg (idx a 0)) (fun x => M.bind (evalM c arg (idx a 1)) (fun y => M.pure (f x y)))
    if let some i := field j "v" then getVar (c.src (nat i))
    else if (field j "arg").isSome then M.pure arg
    else if let some i := field j "fn" then M.pure (.ext (fnBase + nat i))
    else if let some i := field j "ext" then M.pure (.ext (2 + nat i))
    else if let some a := field j "get" then M.bind (evalM c arg (idx a 0)) (fun o => vGet c.E o (keyOf (idx a 1)))
    else if let some a := field j "add" then two a addV
    else if let some a := field j "mod" then M.bind (evalM c arg (idx a 0)) (fun x => M.pure (modV (nat (idx a 1)) x))
    else if let some a := field j "if" then
      M.bind (evalM c arg (idx a 0)) (fun x => evalM c arg (idx a (if truthyV x then 1 else 2)))
    else if let some a := field j "obj" then
      M.bind ((arr a).foldl (fun acc p => M.bind acc (fun l => M.bind (evalM c arg (idx p 1)) (fun x => M.pure (l ++ [(keyOf (idx p 0), x)])))) (M.pure []))
        (fun ps => allocObj (.ord false ps 0))
    else if let some a := field j "arr" then
      M.bind ((arr a).foldl (fun acc e => M.bind acc (fun l => M.bind (evalM c arg e) (fun x => M.pure (l ++ [x])))) (M.pure []))
        (fun xs => allocObj (.ord true ((List.range xs.length).zip xs |>.map (fun (i, v) => (PKey.idx i, v))) xs.length))
    else M.pure .undef

/-- Whether an expression reads a derived. -/
partial def hasDer (j : Json) : Bool :=
  (field j "d").isSome || ["add", "mod"].any (fun k => match field j k with | some a => (arr a).any hasDer | none => false)

/-- How code of the page runs: `rx`: in an effect; `quiet`: inside `untrack`; `arg`: the argument. -/
structure At where
  rx : Bool
  quiet : Bool
  arg : XJ XP

/-- An operation on state proxies in code. -/
def perform (a : At) {α : Type} (m : M XP α) (k : α → Code Val String) : Code Val String :=
  op errName a.rx (if a.quiet then StateExt.untrack m else m) k

instance : Inhabited (Code Val String) := ⟨.ret .missing⟩

/-- An expression, in code. -/
partial def evalC (c : Ctx) (a : At) (j : Json) (k : XJ XP → Code Val String) : Code Val String :=
  let use (r : Except String Val) : Code Val String := match r with | .ok v => k (decode v) | .error x => .throw x
  if let some i := field j "d" then (if a.quiet then .peek (.der (nat i)) use else .get (.der (nat i)) use)
  else if hasDer j then
    if let some p := field j "add" then evalC c a (idx p 0) (fun x => evalC c a (idx p 1) (fun y => k (addV x y)))
    else if let some p := field j "mod" then evalC c a (idx p 0) (fun x => k (modV (nat (idx p 1)) x))
    else k .undef
  else perform a (evalM c a.arg j) k

/-- The expressions of a list, in order. -/
def evalAll (c : Ctx) (a : At) : List Json → List (XJ XP) → (List (XJ XP) → Code Val String) → Code Val String
  | [], acc, k => k acc
  | j :: js, acc, k => evalC c a j (fun x => evalAll c a js (acc ++ [x]) k)

/-- A value as the tests show it. -/
def shown : XJ XP → String
  | .undef => "undefined"
  | .prim (.int n) => toString n
  | .prim (.str s) => s
  | .prim (.bool b) => toString b
  | .prim .null => "null"
  | .prim (.sym _) => "symbol"
  | .ext a => if a ≥ fnBase then s!"f{a - fnBase}" else "[object]"
  | _ => "[object]"

/-- The statements of a function, then `k`. -/
partial def codeOf (c : Ctx) (a : At) (l : List Json) (k : Code Val String) : Code Val String :=
  match l with
  | [] => k
  | j :: rest =>
    let next := codeOf c a rest k
    if let some p := field j "log" then
      evalAll c a (arr p).tail [] (fun vs => .print (" ".intercalate (str (idx p 0) :: vs.map shown)) next)
    else if let some p := field j "set" then
      evalC c a (idx p 1) (fun v => perform a (setVar c.E (c.src (nat (idx p 0))) (c.raw (nat (idx p 0))) v) (fun _ => next))
    else if let some p := field j "put" then
      perform a (M.bind (evalM c a.arg (idx p 0)) (fun o => M.bind (evalM c a.arg (idx p 2)) (fun v => vSet c.E o (keyOf (idx p 1)) v))) (fun _ => next)
    else if let some p := field j "del" then
      perform a (M.bind (evalM c a.arg (idx p 0)) (fun o => vDelete c.E o (keyOf (idx p 1)))) (fun _ => next)
    else if let some p := field j "call" then
      evalAll c a (arr (idx p 2)) [] (fun vs => perform a (M.bind (evalM c a.arg (idx p 0)) (fun o => callMethod c.E o (str (idx p 1)) vs)) (fun _ => next))
    else if let some b := field j "effect" then .effect (codeOf c { a with rx := true, quiet := false } (arr b) (.ret .missing)) next
    else if (field j "tracking").isSome then .tracking (fun b => .print s!"tracking {b && !a.quiet}" next)
    else if let some b := field j "untrack" then codeOf c { a with quiet := true } (arr b) next
    else if let some p := field j "when" then
      evalC c a (idx p 0) (fun x => if truthyV x then codeOf c a (arr (idx p 1)) next else next)
    else if let some m := field j "throw" then .throw (str m)
    else if let some e := field j "return" then evalC c a e (fun v => .ret (.js v))
    else if let some b := field j "cleanup" then .fn (codeOf c ⟨false, false, .undef⟩ (arr b) (.ret .missing))
    else if let some p := field j "payload" then
      .payload (field p "update").isSome (fun v => codeOf c ⟨true, false, decode v⟩ (arr ((field p "update").getD .null)) (.ret .missing))
        (field p "destroy").isSome (codeOf c ⟨false, false, .undef⟩ (arr ((field p "destroy").getD .null)) (.ret .missing))
    else next

instance : Inhabited (XProg Val String) := ⟨.ret .missing⟩

/-- The function of a derived. -/
partial def derOf (c : Ctx) (j : Json) (k : XJ XP → XProg Val String) : XProg Val String :=
  let use (r : Except String Val) : XProg Val String := match r with | .ok v => k (decode v) | .error x => .throw x
  match j with
  | .num n => k (.prim (.int n.mantissa))
  | .str s => k (.prim (.str s))
  | _ =>
    if let some i := field j "v" then .read (.src (c.src (nat i))) use
    else if let some i := field j "d" then .read (.der (nat i)) use
    else if let some a := field j "add" then derOf c (idx a 0) (fun x => derOf c (idx a 1) (fun y => k (addV x y)))
    else if let some a := field j "mod" then derOf c (idx a 0) (fun x => k (modV (nat (idx a 1)) x))
    else k .undef

/-- The object `i` outside the runtime, from the input. -/
def objOf (j : Json) : ObjD where
  kind := match field j "kind" with | some (.str "event") => .eventTarget | _ => .other
  proto := some 0
  ext := true
  props := []
  toJSON := none
  entries := []
  clone := false
  cloneOf := 0
  valueOf := none

/-- The oracles of a page: `getters`: for each object outside the runtime, the variables that the getters
  of its prototype return. -/
def ctxOf (objs : List Json) (src : Nat → Nat) : Ctx where
  src := src
  E := { O := O, T := tOracle ([{ objOf .null with kind := .plain, proto := none }, { objOf .null with kind := .array }] ++ objs.map objOf), dev := true, inv := stdInv
         fns := fun f _ _ => getVar (src f), toPrim := fun _ => M.throw .typeError }
  D := { callable := fun a => decide (fnBase ≤ a), inhKeys := fun _ => [], getTime := fun _ => none
         getters := fun a => match objs[a - 2]? with | some o => (arr ((field o "getters").getD .null)).map nat | none => [] }

/-- The functions of the page as the oracle of the page asks for them. -/
def callFn (c : Ctx) (fns : List Json) (f : Val) (arg : XJ XP) : Code Val String :=
  match f with
  | .js (.ext a) => match fns[a - fnBase]? with
    | some b => if a ≥ fnBase then codeOf c ⟨true, false, arg⟩ (arr b) (.ret .missing) else .throw "TypeError"
    | none => .throw "TypeError"
  | _ => .throw "TypeError"

/-- The host of a page. -/
def hostOf (c : Ctx) (fns : List Json) : Host Val String where
  orphan := "effect_orphan"
  truthy := fun v => truthyV (decode v)
  nullish := fun v => match decode v with | .undef => true | .prim .null => true | _ => false
  strictEq := fun a b => decide (a = b)
  isObj := fun v => isObjV (decode v)
  undef := .js .undef
  action := fun f _ arg => callFn c fns f (match arg with | some v => decode v | none => .undef)
  attach := fun f _ => callFn c fns f .undef
  deep := deepOf c.E c.D errName 64

/-- The state variables of the page, created in order (sec-state-variables): their sources and the memory. -/
def create (objs : List Json) : List Json → List Nat → H XP → List Nat × H XP
  | [], srcs, hp => (srcs, hp)
  | v :: vs, srcs, hp =>
    let c := ctxOf objs (fun i => srcs.getD i 0)
    let m := M.bind (evalM c .undef ((field v "init").getD .null)) (fun x => stateVar c.E (match field v "raw" with | some (.bool b) => b | _ => false) x)
    match ((m hp).exec (fun _ a b => decide (a = b)) (fun i => if i = cell then .mem hp else .unset)).1 with
    | .ok s hp' => create objs vs (srcs ++ [s]) hp'
    | .err _ hp' => create objs vs (srcs ++ [0]) hp'

/-- What happened in a page since the memory `m`. -/
def report (m m' : Mem Val String Unit) : Json :=
  let l := m'.log.drop m.log.length
  Json.mkObj [("lines", .arr (l.filterMap (fun e => match e with | .print t => some (.str t) | _ => none)).toArray),
    ("throws", (l.filterMap (fun e => match e with | .uncaught x => some (Json.str x) | _ => none)).head?.getD .null),
    ("handled", .arr (l.filterMap (fun e => match e with | .handled x => some (.str x) | _ => none)).toArray)]

/-- Runs a component. -/
def runOne (j : Json) : Except String Json := do
  let get := fun k => arr ((field j k).getD .null)
  let objs := get "objs"
  let (srcs, hp) := create objs (get "vars") [] noMem
  let isRaw := (get "vars").map (fun v => match field v "raw" with | some (.bool b) => b | _ => false)
  let c := { ctxOf objs (fun i => srcs.getD i 0) with raw := fun i => isRaw.getD i false }
  let ders := get "ders"
  let g : XGraph Val String Unit := { fn := fun i => derOf c (ders.getD i .null) (fun v => .ret (.js v)), strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  let h := hostOf c (get "fns")
  let fx : At := ⟨true, false, .undef⟩
  let dirs := (get "dirs").map (fun d => match field d "attach" with
    | some e => Dir.attach (codeOf c fx (arr e) (.ret (.js .undef)))
    | none => Dir.use (evalC c fx ((field d "use").getD .null) (fun v => .ret (.js v))) ((field d "param").map (fun e => codeOf c fx (arr e) (.ret (.js .undef)))))
  let vals : Nat → Val := fun i => if i = cell then .mem hp else M.initOf hp.inits i
  let p0 : Page Val String Unit := mount g h vals dirs 0 (match field j "boundary" with | some (.bool b) => b | _ => false)
  let start : Mem Val String Unit := { p0.m with log := [] }
  let flush : Op Val String := .flush 100
  let p1 := p0.step g h flush
  let ops := (get "ops").map (fun o => match field o "run" with
    | some b => Op.handler (codeOf c ⟨false, false, .undef⟩ (arr b) (.ret .missing))
    | none => .remove)
  let (_, out) := ops.foldl (fun (acc : Page Val String Unit × List Json) o =>
    let p := (acc.1.step g h o).step g h flush
    (p, acc.2 ++ [report acc.1.m p.m])) (p1, [report start p1.m])
  pure (Json.mkObj [("steps", .arr out.toArray)])

/-- Runs a component, or each component of an array. -/
def run (j : Json) : Except String Json :=
  match j with
  | .arr l => do pure (.arr (← l.mapM runOne))
  | _ => runOne j

/-- The command of the package 14-element-directives-06 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-14-element-directives-06",
     summary := "run an element with use: directives and attach tags over state proxies, deriveds and effects (Annex D.1, package 14-element-directives-06)",
     run := run }]

end SvelteReactivity.Pkg14ElementDirectives06.Cmd
