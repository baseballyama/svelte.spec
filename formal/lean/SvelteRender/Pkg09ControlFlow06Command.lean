/-
  Annex D.6 (SvelteRender): the subcommand `patterns` of `svelte-model`
  (sec-annex-d-core-executable): each and await blocks with binding patterns, default values that are
  evaluated, and bindings to members of each items.

  Input (JSON), an object or an array of them:
    { "fragment": <SvelteCore.Fragment>,        -- rendered with `mount`, `update` and `render`
      "block": null | { "coll", "pattern", "index", "key": text or null, "body": [text], "binds": [text] },
      "dev": false, "server": false,
      "heap": [<value>, ...], "vars": [[name, <value>], ...],
      "steps": [[<action>, ...], ...] }

  A value is an array: ["undef"], ["null"], ["bool", b], ["int", n], ["str", text], ["ref", location],
  ["obj", [[name, value], ...]], ["arr", [values]], ["iter", [values]] (an iterable), ["prom", null] or
  ["prom", [fulfilled, value]].
  An action is ["cell", location, value] (the contents of a location), ["prop", location, name, value],
  ["var", name, value], or ["input", item, bind, value]: the set function of the binding with this
  number in the item at this position (`Block.setMember`).

  Output: { "steps": [{ "html": ..., "rendered": ..., "values": [[text, ...], ...], "log": [n, ...] } |
  { "error": ... }] }, one for the first run and one for each step, up to the first error. `html` is
  the DOM of `mount` and `update`, `rendered` that of `render`. `values` are the texts of the
  expressions of the body and then of the bindings, for each item (`Block.flush`), and `log` the
  default values evaluated, by their number in the pattern. With "server", there is one step: `html`
  is that of `render`, and `log` that of `serverNotes` for each element.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Reqs
import SvelteRender.Command

namespace SvelteRender.Pkg09ControlFlow06.Cmd

open SvelteCore Lean
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-- The value that a JSON value describes (sec-annex-d-core-executable); `n` bounds the nesting. -/
def valueOf : Nat → Json → Except String Val
  | 0, _ => throw "value nesting"
  | n + 1, j => do
    let a ← j.getArr?
    let at' (i : Nat) : Except String Json := match a[i]? with
      | some x => pure x
      | none => throw "value: missing part"
    let vals (j : Json) : Except String (List Val) := do (← j.getArr?).toList.mapM (valueOf n)
    match (← (← at' 0).getStr?) with
    | "undef" => pure .undef
    | "null" => pure .null
    | "bool" => return .bool (← (← at' 1).getBool?)
    | "int" => return .int (← (← at' 1).getInt?)
    | "str" => return .str (← (← at' 1).getStr?)
    | "ref" => return .ref (← (← at' 1).getNat?)
    | "arr" => return .arr (← vals (← at' 1))
    | "iter" => return .iter (← vals (← at' 1))
    | "obj" => do
      let ps ← (← (← at' 1).getArr?).toList.mapM (fun e => do
        let e ← e.getArr?
        match e[0]?, e[1]? with
        | some k, some v => return (toKey (← k.getStr?), ← valueOf n v)
        | _, _ => throw "property")
      return .obj ps
    | "prom" => match (← at' 1) with
      | .null => pure (.prom none)
      | j => do
        let e ← j.getArr?
        match e[0]?, e[1]? with
        | some b, some v => return .prom (some (← b.getBool?, ← valueOf n v))
        | _, _ => throw "promise"
    | k => throw s!"unknown kind of value {k}"

/-- The each block of the input (sec-annex-d-core-executable). -/
structure BlockIn where
  coll : String
  pattern : String
  index : Option String := none
  key : Option String := none
  body : List String
  binds : List String := []
deriving FromJson

/-- The input of `patterns` (sec-annex-d-core-executable). -/
structure In where
  fragment : SvelteCore.Fragment
  block : Option BlockIn := none
  dev : Bool := false
  server : Bool := false
  heap : List Json
  vars : List (String × Json)
  steps : List (List Json) := []
deriving FromJson

/-- Parse an expression of the block (sec-annex-d-render-tiny). -/
def expr (s : String) : Except String Tiny.TE := match Tiny.parseExpr s with
  | some e => pure e
  | none => throw s!"expression {s}"

/-- The each block of the input (sec-each-block). -/
def blockOf (b : BlockIn) : Except String Block := do
  let pat ← match parsePat b.pattern with
    | some p => pure p
    | none => throw s!"pattern {b.pattern}"
  return { coll := ← expr b.coll, pat := pat, idx := b.index, key := ← b.key.mapM expr,
           body := ← b.body.mapM expr, binds := ← b.binds.mapM expr }

/-- The number, among the default values of the pattern, of the default value of step `n`
    (each.context-pattern.default-once). -/
def defaultNumber (p : Pat) (n : Nat) : Nat := (((codeOf p).1.take n).filter (·.keeps)).length

/-- The JSON form of an exception (sec-annex-d-render-executable). -/
def errJson (e : Val) : Json := Json.mkObj [("error", Json.str (match e with | .err n => n | v => toText v))]

/-- The JSON form of an abrupt completion (sec-annex-d-render-executable). -/
def errJsonR : Err Val → Json
  | .js v => errJson v
  | .model m => Json.mkObj [("error", Json.str s!"model: {m}")]

/-- The state of a run: the state of the program, the instance of the fragment, and the items of the
    block. -/
structure St where
  world : World
  inst : Option (List (Inst Val)) := none
  items : List Item := []
  log : List Nat := []

/-- Perform an action between two runs (each.bind-member for "input"). -/
def action (b : Option Block) (l : Late) (st : St) (j : Json) : Except String St := do
  let a ← j.getArr?
  let get (i : Nat) : Except String Json := match a[i]? with
    | some x => pure x
    | none => throw "action"
  match (← (← get 0).getStr?) with
  | "cell" => do
    let at' ← (← get 1).getNat?
    let v ← valueOf 32 (← get 2)
    let heap := if at' < st.world.heap.length then st.world.heap.set at' v else st.world.heap ++ [v]
    pure { st with world := { st.world with heap := heap } }
  | "prop" => do
    let v ← valueOf 32 (← get 3)
    match st.world.write (← (← get 1).getNat?) (toKey (← (← get 2).getStr?)) v with
    | some w => pure { st with world := w }
    | none => throw "write"
  | "var" => do
    let n ← (← get 1).getStr?
    let v ← valueOf 32 (← get 2)
    pure { st with world := { st.world with vars := (n, v) :: st.world.vars.filter (·.1 ≠ n) } }
  | "input" => do
    let i ← (← get 1).getNat?
    let k ← (← get 2).getNat?
    let v ← valueOf 32 (← get 3)
    match b with
    | none => throw "input without a block"
    | some b => match st.items[i]?, b.binds[k]? with
      | some it, some t => match b.setMember st.world l it t v with
        | (.ok w, it', log) =>
          pure { st with world := w, items := st.items.set i it', log := st.log ++ log }
        | (.error e, _, _) => throw s!"input: {toText e}"
      | _, _ => throw "input"
  | k => throw s!"unknown action {k}"

/-- One run on the client, after the actions of a step: `mount` or `update` of the fragment, and the
    run of the items of the block with their cells (sec-term-flush). -/
def clientRun (P : SvelteRender.Prog) (body : List RNode) (b : Option Block) (l : Late) (dev : Bool)
    (g : Nat) (st : St) : Json × Option St :=
  let C := ctxW st.world l true
  let res := match st.inst with
    | none => mount P C g 64 [] [] body
    | some is => update P C g 64 [] [] body is
  match res with
  | .error e => (errJsonR e, none)
  | .ok is =>
    let html := [("html", Json.str (SvelteRender.Cmd.canon (Tree.stripL (Inst.viewL is)))),
      ("rendered", match render P C 64 [] body with
        | .ok ts => Json.str (SvelteRender.Cmd.canon (Tree.stripL ts))
        | .error e => errJsonR e)]
    match b with
    | none => (Json.mkObj html, some { st with inst := some is, log := [] })
    | some b => match b.flush st.world l dev st.items with
      | (.error e, _) => (errJson e, none)
      | (.ok its, log) =>
        let text (v : Val) : String := if nullish v then "" else toText v
        let log := st.log ++ log.map (·.2)
        (Json.mkObj (html ++ [("values", toJson (its.map (fun q => q.2.map text))),
            ("log", toJson (log.map (defaultNumber b.pat)))]),
          some { st with inst := some is, items := its.map (·.1), log := [] })

/-- The runs on the client: the first one, then one for each step (sec-annex-d-render-executable). -/
def clientRuns (P : SvelteRender.Prog) (body : List RNode) (b : Option Block) (l : Late) (dev : Bool) :
    Nat → St → List (List Json) → Except String (List Json)
  | g, st, steps => do
    match clientRun P body b l dev g st, steps with
    | (j, none), _ => pure [j]
    | (j, some _), [] => pure [j]
    | (j, some st), acts :: rest => do
      let st ← acts.foldlM (action b l) st
      pure (j :: (← clientRuns P body b l dev (g + 1) st rest))

/-- The run of `patterns` (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String In)
  let low : Lower.LM (List RNode) := Unify.lowerComponent [] Tiny.renderCall inp.fragment
  let (body, s) ← low.run {}
  let P : SvelteRender.Prog := { snippets := s.snippets, comps := [] }
  let world : World := { heap := ← inp.heap.mapM (valueOf 32),
                         vars := ← inp.vars.mapM (fun (n, v) => do pure (n, ← valueOf 32 v)) }
  let b ← inp.block.mapM blockOf
  if inp.server then
    let html ← match render P (ctxW world .strict false) 64 [] body with
      | .error e => return Json.mkObj [("steps", Json.arr #[errJsonR e])]
      | .ok ts => pure (Json.str (SvelteRender.Cmd.canon (Tree.stripL ts)))
    let log ← match b with
      | none => pure []
      | some b => match b.list world with
        | .error e => throw (toText e)
        | .ok xs => pure (xs.zipIdx.flatMap fun (x, i) =>
            (serverNotes (world.answers (b.indexVars i) .strict x) b.pat).map (defaultNumber b.pat))
    return Json.mkObj [("steps", Json.arr #[Json.mkObj [("html", html), ("log", toJson log)]])]
  else
    let l := if inp.dev then Late.strict else Late.lenient (fun _ => .undef)
    pure (Json.mkObj [("steps", Json.arr (← clientRuns P body b l inp.dev 0 { world := world } inp.steps).toArray)])

/-- One input object, or an array of them, answered by an array (sec-annex-d-render-executable). -/
def runBatch (j : Json) : Except String Json :=
  match j with
  | .arr items => do
    let outs ← items.mapM run
    pure (Json.arr outs)
  | _ => run j

/-- The subcommand `patterns` (sec-annex-d-core-executable). -/
def patternsCommand : SvelteCore.Command :=
  { name := "patterns"
    summary := "each and await blocks with binding patterns, default values, bindings to members of items"
    run := runBatch }

end SvelteRender.Pkg09ControlFlow06.Cmd
