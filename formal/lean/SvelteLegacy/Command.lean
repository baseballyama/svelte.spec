/-
  Annex D (SvelteLegacy): the subcommands `legacy-reactive` and `legacy-on` of `svelte-model`
  (sec-annex-d-legacy-executable).

  The executable cannot evaluate JavaScript. For reactive statements, its body oracle
  (`tinyBody`) is built from data: each body is a list of assignments `x = (a + b + ... + k)`,
  optionally reduced modulo `m`, evaluated in order on integers, which the test generator turns
  into JavaScript. The theorems hold for every body; `tiny_hyp` (CommandProofs.lean) proves that
  this one satisfies their hypotheses whenever the output field `hyp` is true.
-/
import SvelteLegacy.Flush
import SvelteLegacy.Events
import SvelteCore.Command

namespace SvelteLegacy

open Lean (Json FromJson ToJson toJson)

/-! ## legacy-reactive -/

/-- One assignment of a tiny body: `target = (srcs[0] + srcs[1] + ... + add) % modulo`
    (no reduction when `modulo` is 0, sec-annex-d-legacy-executable). -/
structure TinyWrite where
  target : String
  srcs : List String
  add : Int
  modulo : Nat
deriving Repr, Inhabited, FromJson, ToJson

/-- A reactive statement of the executable: its dependencies and assignments as the generator
    computes them from the JavaScript it writes (sec-legacy-reactive-dependencies), and its tiny
    body (sec-annex-d-legacy-executable). -/
structure TinyStmt where
  deps : List String
  assigns : List String
  body : List TinyWrite
deriving Repr, Inhabited, FromJson, ToJson

/-- The input of `legacy-reactive`: the statements in source order, the values of the bindings
    after the instance script, and the writes of each event handler, one list per step
    (sec-annex-d-legacy-executable). -/
structure ReactiveInput where
  stmts : List TinyStmt
  env : List (String × Int)
  steps : List (List (String × Int))
deriving Repr, Inhabited, FromJson

/-- The value of one tiny assignment in the environment `env` (sec-annex-d-legacy-executable). -/
def evalWrite (env : String → Int) (w : TinyWrite) : Int :=
  let s := (w.srcs.map env).foldl (· + ·) 0 + w.add
  if w.modulo = 0 then s else s % (w.modulo : Int)

/-- The body oracle of the executable: the writes of the tiny body of statement `r.id`, each
    assignment seeing the values written before it (sec-annex-d-legacy-executable). -/
def tinyBody (prog : List TinyStmt) (r : RStmt) (env : String → Int) : List (String × Int) :=
  match prog[r.id]? with
  | none => []
  | some st =>
    (st.body.foldl (fun (acc : (String → Int) × List (String × Int)) w =>
      let v := evalWrite acc.1 w
      (upd acc.1 w.target v, acc.2 ++ [(w.target, v)])) (env, [])).2

/-- The reactive statements of a program of the executable, in source order, each identified by
    its source position (sec-orderreactivestatements, sec-annex-d-legacy-executable). -/
def progStmts (prog : List TinyStmt) : List RStmt :=
  prog.zipIdx.map fun (s, i) => ({ id := i, deps := s.deps, assigns := s.assigns } : RStmt)

/-- Whether a program of the executable satisfies the hypotheses `writes` and `unique` of the
    run-time theorems (`Hyp`, sec-annex-d-legacy-theorems): every tiny body assigns only the
    assignments of its statement, and no binding is an assignment of two statements
    (sec-legacy-reactive-dependencies, sec-annex-d-legacy-executable). -/
def hypCheck (prog : List TinyStmt) : Bool :=
  (prog.all fun s => s.body.all fun w => s.assigns.contains w.target) &&
  (progStmts prog).all fun a => (progStmts prog).all fun b =>
    a == b || a.assigns.all fun n => !b.assigns.contains n

/-- The environment given by a list of bindings (undefined names are 0, sec-annex-d-legacy-executable). -/
def envOf (l : List (String × Int)) : String → Int := fun n => (l.lookup n).getD 0

/-- The runs of a trace segment, as JSON: each statement id with the values of its
    dependencies that the body read (sec-annex-d-legacy-executable). -/
def runsJson (seg : List (RStmt × (String → Int))) : Json :=
  Json.arr <| seg.toArray.map fun (r, env) =>
    Json.mkObj [("id", toJson r.id), ("deps", toJson (r.deps.map env))]

/-- `svelte-model legacy-reactive` (sec-annex-d-legacy-executable): the order of
    OrderReactiveStatements, or the error code; then the runs of the initial flush and of the
    flush after each step, and the values of all bindings after each flush; `hyp` says whether the
    program satisfies the hypotheses of the run-time theorems (`hypCheck`, `tiny_hyp`), so that
    every output with `hyp` true is an instance of them. -/
def legacyReactive (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String ReactiveInput)
  let stmts := progStmts inp.stmts
  match orderReactiveStatements stmts with
  | .error e => pure (Json.mkObj [("error", Json.str e)])
  | .ok o =>
    let eq : Int → Int → Bool := (· == ·)
    let body := tinyBody inp.stmts
    let names := (inp.env.map Prod.fst ++ stmts.flatMap (·.assigns)).foldl
      (fun acc n => if acc.contains n then acc else acc ++ [n]) []
    let snap (st : RState Int) : Json := Json.arr <| names.toArray.map fun n =>
      Json.arr #[Json.str n, toJson (st.env n)]
    let st0 := flush eq o body (initial o (envOf inp.env))
    let init := (runsJson st0.trace, snap st0)
    let (_, outs) := inp.steps.foldl (fun (acc : RState Int × List (Json × Json)) ws =>
      let st := flush eq o body (external eq o ws acc.1)
      let seg := st.trace.drop acc.1.trace.length
      (st, acc.2 ++ [(runsJson seg, snap st)])) (st0, [])
    let all := init :: outs
    pure <| Json.mkObj [
      ("hyp", toJson (hypCheck inp.stmts)),
      ("order", toJson (o.map (·.id))),
      ("runs", Json.arr (all.toArray.map (·.1))),
      ("env", Json.arr (all.toArray.map (·.2)))]

/-! ## legacy-on -/

/-- The input of `legacy-on`: the modifiers of an `on:` directive and the events dispatched to
    its element (sec-annex-d-legacy-executable). -/
structure OnInput where
  mods : List Modifier
  events : List Ev
deriving Repr, Inhabited, FromJson

/-- `svelte-model legacy-on` (sec-annex-d-legacy-executable): what each call of the handler of
    the directive does (`handlerRuns`, sec-ondirectivehandler). -/
def legacyOn (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String OnInput)
  pure (toJson (handlerRuns inp.mods inp.events))

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable, sec-annex-d-legacy-executable). -/
def commandList : List SvelteCore.Command :=
  [{ name := "legacy-reactive",
     summary := "order and run the reactive statements of a legacy component (Annex B, sec-legacy-reactive-declarations)",
     run := legacyReactive },
   { name := "legacy-on",
     summary := "the effect of successive calls of the handler of an on: directive with modifiers (sec-ondirectivehandler)",
     run := legacyOn }]

end SvelteLegacy
