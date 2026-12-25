/-
  Annex D.1, package 05-derived-effects-05: the command `svelte-model pkg-05-derived-effects-05`
  (sec-annex-d-core-executable), which performs the operations of `Pkg05DerivedEffects05Machine.lean` on programs
  of `Pkg05DerivedEffects05Lang.lean`.

  Input: { "module": [S, ...], "effects": [E, ...], "steps": [O, ...] }
    S (a statement at the top level of the module):
      { "let": x, "e": E }                         let x = E
      { "state": x, "e": E }                       let x = $state(E), for a value that is not an object
      { "proxy": x, "e": E, "size": n }            the same for an object or array literal with n properties
      { "derived": P, "e": E, "let": true?, "by": true?, "at": n? }   let/const P = $derived(E) or $derived.by(E);
                                                   "at" gives the first number of its deriveds
      { "new": x, "params": [..], "members": [{ "k": key, "kind": "data" | "state" | "derived" | "derivedBy" | "run",
        "e": E, "ctor": true? }], "args": [E] }    const x = new C(args)
      { "do": E }                                  an expression statement; an exception is caught and logged
    P: { "id": x } | { "obj": [{ "k": key, "p": P, "d": E? } | { "rest": x }] } | { "arr": [null | { "p": P, "d": E? } | { "rest": P }] }
    E: { "v": number | string | boolean | null } | { "undef": true } | { "var": x } | { "this": true } | { "mem": E, "k": key }
       | { "add": [E, E] } | { "mul": [E, E] } | { "eq": [E, E] } | { "if": [E, E, E] } | { "seq": [E, E] }
       | { "fn": [params], "body": E } | { "call": E, "args": [E] } | { "set": x, "to": E } | { "setMem": E, "k": key, "to": E }
       | { "log": E } | { "arr": [E] } | { "obj": [[key, E]], "inh": [[key, E]] } | { "gen": name, "once": true?, "items": [E] }
       | { "untrack": E } | { "raise": E }
    O: { "run": E } (an event handler) | { "flush": true }
  Output: { "module": [entry, ...], "log": [[entry, ...], ...] }: what the module logged, and one list per step; an
    exception of a step is the entry { "throws": value }.
    The JSON of undefined is { "js": "undefined" }, and of NaN { "js": "NaN" }.
  Error: if the function of a derived read a derived with a number that is not smaller (the theorems exclude it).
-/
import SvelteCore.Command
import SvelteReactivity.Pkg05DerivedEffects05Lang

namespace SvelteReactivity.Pkg05DerivedEffects05.Cmd

open Lean SvelteReactivity SvelteReactivity.Pkg05DerivedEffects05

def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def str (j : Json) : String := j.getStr?.toOption.getD ""
def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
def flag (j : Json) (k : String) : Bool := (field j k).isSome

/-- The arrow functions of the program, in the order of their code numbers. -/
abbrev P := StateT (Array FnDef) (Except String)

def lit : Json → Val
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | j => .num (j.getInt?.toOption.getD 0)

def expr : Nat → Json → P Expr
  | 0, _ => throw "nesting"
  | n + 1, j => do
    let two (k : String) (f : Expr → Expr → Expr) : P Expr := do
      match arr (j.getObjValD k) with
      | [a, b] => return f (← expr n a) (← expr n b)
      | _ => throw s!"two operands expected: {j.compress}"
    let props (l : List Json) : P (List (String × Expr)) := l.mapM (fun p => match arr p with
      | [k, e] => do return (str k, ← expr n e)
      | _ => throw "property")
    if let some v := field j "v" then return .lit (lit v)
    else if flag j "undef" then return .lit .undef
    else if let some x := field j "var" then return .var (str x)
    else if flag j "this" then return .this
    else if let some e := field j "mem" then return .mem (← expr n e) (str (j.getObjValD "k"))
    else if flag j "add" then two "add" .add
    else if flag j "mul" then two "mul" .mul
    else if flag j "eq" then two "eq" .eq
    else if flag j "seq" then two "seq" .seq
    else if let some l := field j "if" then
      match arr l with
      | [a, b, c] => return .cond (← expr n a) (← expr n b) (← expr n c)
      | _ => throw "if"
    else if let some ps := field j "fn" then
      let body ← expr n (j.getObjValD "body")
      let fs ← StateT.get
      StateT.set (fs.push ⟨(arr ps).map str, body⟩)
      return .lam fs.size
    else if let some f := field j "call" then
      return .call (← expr n f) (← (arr (j.getObjValD "args")).mapM (expr n))
    else if let some x := field j "set" then return .asg (str x) (← expr n (j.getObjValD "to"))
    else if let some o := field j "setMem" then
      return .asgMem (← expr n o) (str (j.getObjValD "k")) (← expr n (j.getObjValD "to"))
    else if let some e := field j "log" then return .log (← expr n e)
    else if let some l := field j "arr" then return .arr (← (arr l).mapM (expr n))
    else if let some l := field j "obj" then return .obj (← props (arr l)) (← props (arr (j.getObjValD "inh")))
    else if let some x := field j "gen" then return .gen (str x) (flag j "once") (← (arr (j.getObjValD "items")).mapM (expr n))
    else if let some e := field j "untrack" then return .untrack (← expr n e)
    else if let some e := field j "raise" then return .raise (← expr n e)
    else throw s!"unknown expression {j.compress}"

/-- The depth of the evaluation and of the input. -/
def depth : Nat := 200

/-- A pattern; `F` and `ρ` give the code of the default values. -/
def pat (F : Nat → FnDef) (ρ : Scope) : Nat → Json → P Pat
  | 0, _ => throw "nesting"
  | n + 1, j => do
    let dflt (q : Json) : P (Option Code) := do
      match field q "d" with
      | some e => return some (evalE F depth (← expr depth e) ρ .undef)
      | none => return none
    if let some x := field j "id" then return .id (str x)
    else if let some l := field j "obj" then
      let rec props : List Json → P PProps
        | [] => return .nil
        | q :: qs => do
          if let some x := field q "rest" then return .rest (str x)
          let d ← dflt q
          let p ← pat F ρ n (q.getObjValD "p")
          return .cons (str (q.getObjValD "k")) d p (← props qs)
      return .obj (← props (arr l))
    else if let some l := field j "arr" then
      let rec elems : List Json → P PElems
        | [] => return .nil
        | .null :: qs => do return .hole (← elems qs)
        | q :: qs => do
          if let some r := field q "rest" then return .rest (← pat F ρ n r)
          let d ← dflt q
          let p ← pat F ρ n (q.getObjValD "p")
          return .cons d p (← elems qs)
      return .arr (← elems (arr l))
    else throw s!"unknown pattern {j.compress}"

def member (j : Json) : P Member := do
  let kind ← match str (j.getObjValD "kind") with
    | "data" => pure MKind.data
    | "state" => pure .state
    | "derived" => pure .derived
    | "derivedBy" => pure .derivedBy
    | "run" => pure .run
    | k => throw s!"unknown member {k}"
  return ⟨str (j.getObjValD "k"), kind, ← expr depth (j.getObjValD "e"), flag j "ctor"⟩

/-- The statements, with the numbers of their variables: `c` is the next ordinary variable and `b` the next state
  variable or derived. The second result is the scope of the module. -/
def stmts (F : Nat → FnDef) (ρ : Scope) : List Json → Nat → Nat → P (List Stmt × Scope)
  | [], _, _ => return ([], [])
  | j :: js, c, b => do
    let more (s : Stmt) (l : Scope) (c b : Nat) : P (List Stmt × Scope) := do
      let r ← stmts F ρ js c b
      return (s :: r.1, l ++ r.2)
    let e : P Expr := expr depth (j.getObjValD "e")
    if let some x := field j "let" then
      if !(flag j "derived") then return ← more (.letVar c (← e)) [(str x, .cell c)] (c + 1) b
    if let some x := field j "state" then more (.letState b (← e)) [(str x, .src b)] c (b + 1)
    else if let some x := field j "proxy" then
      let n := nat (j.getObjValD "size")
      more (.letProxy (b + n) b (← e)) [(str x, .src (b + n))] c (b + n + 1)
    else if let some q := field j "derived" then
      let p ← pat F ρ depth q
      let k := match field j "at" with | some k => nat k | none => b
      let l := dTgt p (.ret .undef) k
      let e ← e
      more (if flag j "by" then .letDerivedBy (flag j "let") p e k else .letDerived (flag j "let") p e k)
        ((binds l).map (fun q => (q.1, .der q.2))) c (max b (k + l.length))
    else if let some x := field j "new" then
      let ms ← (arr (j.getObjValD "members")).mapM member
      more (.letNew c ⟨(arr (j.getObjValD "params")).map str, ms⟩ (← (arr (j.getObjValD "args")).mapM (expr depth)) b)
        [(str x, .cell c)] (c + 1) (b + ms.length)
    else if let some x := field j "do" then more (.expr (← expr depth x)) [] c b
    else throw s!"unknown statement {j.compress}"

/-- A program: the code of the functions, the scope, the statements, the effects and the steps. -/
structure Prog where
  F : Nat → FnDef
  ρ : Scope
  body : List Stmt
  effects : List Expr
  steps : List (Option Expr)

/-- Reads the program: `F` and `ρ` are the result of a first pass. -/
def pass (F : Nat → FnDef) (ρ : Scope) (j : Json) : Except String Prog := do
  let p : P (List Stmt × Scope × List Expr × List (Option Expr)) := do
    let (body, ρ) ← stmts F ρ (arr (j.getObjValD "module")) 0 0
    let effects ← (arr (j.getObjValD "effects")).mapM (expr depth)
    let steps ← (arr (j.getObjValD "steps")).mapM (fun s => do
      match field s "run" with
      | some e => return some (← expr depth e)
      | none => return none)
    return (body, ρ, effects, steps)
  let ((body, ρ, effects, steps), fs) ← p.run #[]
  return ⟨fun i => fs.getD i ⟨[], .lit .undef⟩, ρ, body, effects, steps⟩

def parse (j : Json) : Except String Prog := do
  let p ← pass (fun _ => ⟨[], .lit .undef⟩) [] j
  pass p.F p.ρ j

/-- The first number of the variables that calls create; the ordinary variables of the module have smaller ones. -/
def firstCell : Nat := 100000

/-- The operations of a program: the statements of the module, then the steps. -/
def Prog.ops (p : Prog) : List Op :=
  .run (.peek (fun h => .poke { h with ncell := firstCell } (.ret .undef))) ::
  (p.body.map (fun s => .run (s.code p.F depth p.ρ)) ++
   p.steps.map (fun s => match s with
     | some e => .run (evalE p.F depth e p.ρ .undef)
     | none => .flush p.effects.length 100))

/-- The function of effect `e`. -/
def Prog.eff (p : Prog) (e : Nat) : Code :=
  match p.effects[e]? with
  | some e => evalE p.F depth e p.ρ .undef
  | none => .ret .undef

/-- The JSON of a value, to a depth. -/
def json : Nat → Val → Json
  | 0, _ => .str "..."
  | n + 1, v =>
    match v with
    | .undef => .mkObj [("js", .str "undefined")]
    | .nan => .mkObj [("js", .str "NaN")]
    | .null => .null
    | .bool b => .bool b
    | .num i => .num i
    | .str s => .str s
    | .err k => .str k
    | .arr _ xs => .arr (xs.toList.map (fun s => json n (itemVal s))).toArray
    | .obj _ ps => .mkObj (ps.toList.map (fun p => (p.1, json n (itemVal p.2.2))))
    | .clo .. => .str "function"
    | .iter .. => .str "iterable"

/-- What a test observes of an operation: the entries of the log, and the exception. -/
def entries (a b : W) (r : Cmp) : List Json :=
  (b.st.host.log.drop a.st.host.log.length).map (json 5) ++
    match r with
    | .ok _ => []
    | .error x => [.mkObj [("throws", json 5 x)]]

/-- Performs the operations: the entries of each, and the last state. -/
def go (eff : Nat → Code) : List Op → W → List (List Json) × W
  | [], w => ([], w)
  | o :: os, w =>
    let r := o.exec eff w
    let q := go eff os r.1
    (entries w r.1 r.2 :: q.1, q.2)

/-- The state that the command computes is that of `runOps`, which the theorems are about. -/
theorem go_runOps (eff : Nat → Code) : ∀ (os : List Op) (w : W), (go eff os w).2 = runOps eff w os
  | [], _ => rfl
  | o :: os, w => go_runOps eff os (o.exec eff w).1

def run (j : Json) : Except String Json := do
  let p ← parse j
  let (l, w) := go p.eff p.ops W.init
  if w.st.bad then throw "a derived read a derived with a number that is not smaller: choose other numbers (\"at\")"
  let n := p.body.length + 1
  return Json.mkObj [("module", .arr (l.take n).flatten.toArray), ("log", .arr ((l.drop n).map (fun e => .arr e.toArray)).toArray)]

/-- The commands of the package. -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-05-derived-effects-05"
     summary := "destructured deriveds, derived class fields, lazy derived expressions (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg05DerivedEffects05.Cmd
