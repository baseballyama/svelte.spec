/-
  Annex D.6 (SvelteRender): the subcommand `each-values` of `svelte-model`
  (sec-annex-d-core-executable): client rendering, as `render` does it, with the values of
  `Pkg09ControlFlow05Values.lean`, in production or development mode.

  Input (JSON):
    { "main": "Main",
      "components": [{ "name": "Main", "props": [], "fragment": <SvelteCore.Fragment> }, ...],
      "dev": false,
      "iters": [{ "yields": [<value>, ...], "throws": <value> }, ...],   -- the iterators of the
                                                                         -- `plain` objects
      "steps": [[["c", <value>], ...], ...],                             -- the root scope per step
      "syntax": <SvelteCore.SyntaxTable> or absent,                      -- the shapes of the keys
      "fuel": 64 }

  A value is an array whose first element is its kind: ["undef"], ["null"], ["bool", b], ["nan"],
  ["inf", negative], ["-0"], ["num", numerator, denominator], ["big", n], ["str", text],
  ["units", [code units]], ["sym", id], ["arr", id, [values]], ["set", id, [values]],
  ["map", id, [[key, value], ...]], ["obj", id, [[name, value], ...], iterator or null],
  ["fn", id, name, length], ["proxy", id, value], ["arrOwn", id, [values], iterator or null].

  IsKeyedEachBlock uses the shapes of the table `syntax`, in which a key can have parentheses and
  TypeScript wrappers (`shapeName`); the text of such a key is the text after TypeScript erasure.
  Without the table, the parser of the tiny language recognizes the references (`tinyName`).

  Output: { "steps": [{ "html": <canonical DOM>, "rendered": <canonical DOM of `render`>,
                        "elements": [...], "texts": [...] } | { "error": ... }] }, as in the command
  `render`; the exception `each_key_duplicate` or `each_key_volatile` is `{ "error": { "js": code }}`,
  and the steps after an error are not run.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow05Keyed
import SvelteRender.Command

namespace SvelteRender.Pkg09ControlFlow05.Cmd

open SvelteCore Lean

/-- The Set of the values `xs`: a value that is SameValueZero to an earlier one is not added again
    (ECMA-262 24.2.4.1; each.collection.iterable). -/
def mkSet (xs : List JV) : List JV :=
  xs.foldl (fun acc x => if acc.any (sameValueZero x) then acc else acc ++ [x]) []

/-- The Map of the entries `kvs`: a later entry with the same key replaces the value of the earlier
    one, in its place (ECMA-262 24.1.3.9; each.collection.iterable). -/
def mkMap (kvs : List (JV × JV)) : List (JV × JV) :=
  kvs.foldl (fun acc (k, v) =>
    if acc.any (fun e => sameValueZero k e.1) then
      acc.map (fun e => if sameValueZero k e.1 then (e.1, v) else e)
    else acc ++ [(k, v)]) []

/-- The value that a JSON value describes (sec-annex-d-core-executable); `n` bounds the nesting. -/
def valueOf : Nat → Json → Except String JV
  | 0, _ => throw "value nesting"
  | n + 1, j => do
    let a ← j.getArr?
    let at' (i : Nat) : Except String Json := match a[i]? with
      | some x => pure x
      | none => throw "value: missing part"
    let vals (j : Json) : Except String (List JV) := do (← j.getArr?).toList.mapM (valueOf n)
    match (← (← at' 0).getStr?) with
    | "undef" => pure .undef
    | "null" => pure .null
    | "bool" => return .bool (← (← at' 1).getBool?)
    | "nan" => pure (.num .nan)
    | "inf" => return .num (.inf (← (← at' 1).getBool?))
    | "-0" => pure (.num .negZero)
    | "num" => return .num (.fin (mkRat (← (← at' 1).getInt?) (← (← at' 2).getNat?)))
    | "big" => return .big (← (← at' 1).getInt?)
    | "str" => return ofS (← (← at' 1).getStr?)
    | "units" => return .str ((← (← (← at' 1).getArr?).toList.mapM Json.getNat?).map UInt16.ofNat)
    | "sym" => return .sym (← (← at' 1).getNat?)
    | "arr" => return .arr (← (← at' 1).getNat?) (← vals (← at' 2))
    | "arrOwn" => do
      let it ← match (← at' 3) with
        | .null => pure none
        | i => pure (some (← i.getNat?))
      return .arrOwn (← (← at' 1).getNat?) (← vals (← at' 2)) it
    | "set" => return .set (← (← at' 1).getNat?) (mkSet (← vals (← at' 2)))
    | "map" => do
      let kvs ← (← (← at' 2).getArr?).toList.mapM (fun e => do
        match ← vals e with
        | [k, v] => pure (k, v)
        | _ => throw "map entry")
      return .map (← (← at' 1).getNat?) (mkMap kvs)
    | "obj" => do
      let ps ← (← (← at' 2).getArr?).toList.mapM (fun e => do
        let e ← e.getArr?
        match e[0]?, e[1]? with
        | some k, some v => return (toKey (← k.getStr?), ← valueOf n v)
        | _, _ => throw "property")
      let it ← match (← at' 3) with
        | .null => pure none
        | i => return .plain (← (← at' 1).getNat?) ps (some (← i.getNat?))
      return .plain (← (← at' 1).getNat?) ps it
    | "fn" => return .fn (← (← at' 1).getNat?) (← (← at' 2).getStr?) (← (← at' 3).getNat?)
    | "proxy" => return .proxy (← (← at' 1).getNat?) (← valueOf n (← at' 2))
    | k => throw s!"unknown kind of value {k}"

/-- The input of `each-values` (sec-annex-d-core-executable). -/
structure In where
  main : String
  components : List SvelteRender.Cmd.CompIn
  dev : Bool := false
  iters : List Json := []
  steps : List (List (String × Json))
  «syntax» : Option SyntaxTable := none
  fuel : Option Nat := none
deriving FromJson

/-- An iterator of the input: the values that it yields, then the end or the exception `throws`
    (each.collection.iterable). -/
def iterOf (j : Json) : Except String JIter := do
  let ys ← (← (← j.getObjVal? "yields").getArr?).toList.mapM (valueOf 64)
  match j.getObjVal? "throws" with
  | .ok e => return .ofList ys (some (← valueOf 64 e))
  | .error _ => return .ofList ys

/-- The JSON form of an exception or a model error (sec-annex-d-render-executable). -/
def errJson : Err JV → Json
  | .js v => Json.mkObj [("error", Json.mkObj [("js", Json.str (toS v))])]
  | .model m => Json.mkObj [("error", Json.mkObj [("model", Json.str m)])]

/-- The result of one step (sec-annex-d-render-executable). -/
def stepJson (rendered : R JV (List (Tree JV))) (is : List (Inst JV)) : Json :=
  Json.mkObj [("html", Json.str (SvelteRender.Cmd.canon (Tree.stripL (Inst.viewL is)))),
    ("rendered", match rendered with
      | .ok ts => Json.str (SvelteRender.Cmd.canon (Tree.stripL ts))
      | .error e => errJson e),
    ("elements", toJson (SvelteRender.Cmd.elemIdsL is)),
    ("texts", toJson (SvelteRender.Cmd.textIdsL is))]

/-- The steps from number `g` on: `mount` when there is no instance, `update` otherwise, of the
    prepared program in the operations of the mode; each step has its own range of identities for
    new objects. -/
def runSteps (P : Prog) (body : List RNode) (dev : Bool) (iters : List JIter) (fuel : Nat) :
    Nat → Option (List (Inst JV)) → List (Scope JV) → List Json
  | _, _, [] => []
  | g, cur, sc :: rest =>
    let C := modeCtx oracle (envOf { fresh := (g + 1) * 1000000, iters := iters }) dev
    let res := match cur with
      | none => mount P C g fuel [] sc body
      | some is => update P C g fuel [] sc body is
    match res with
    | .ok is => stepJson (render P C fuel sc body) is ::
        runSteps P body dev iters fuel (g + 1) (some is) rest
    | .error e => [errJson e]

/-- The command `each-values` on one input: lower the components (`Unify.lowerComponent`), prepare
    the each blocks (`prepProg`, `prepL`), run the steps. -/
def run (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String In)
  let names := inp.components.map (·.name)
  let lowerAll : Lower.LM (List (String × CompDef)) := inp.components.mapM fun c => do
    let body ← Unify.lowerComponent names Tiny.renderCall c.fragment
    pure (c.name,
      { props := c.props.map (fun p => (p.name, p.default.map SvelteRender.Cmd.mkJs)), body := body })
  let (comps, st) ← lowerAll.run {}
  let nameOf := match inp.syntax with
    | some t => shapeName t.toJsSyntax 64
    | none => tinyName
  let P := prepProg nameOf inp.dev { snippets := st.snippets, comps := comps }
  let d ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let iters ← inp.iters.mapM iterOf
  let scopes ← inp.steps.mapM (fun st => st.mapM (fun (n, v) => do
    pure (n, Bind.val (← valueOf 64 v))))
  pure (Json.mkObj [("steps",
    Json.arr (runSteps P d.body inp.dev iters (inp.fuel.getD 64) 0 none scopes).toArray)])

/-- One input object, or an array of them, answered by an array (sec-annex-d-render-executable). -/
def runBatch (j : Json) : Except String Json :=
  match j with
  | .arr items => do
    let outs ← items.mapM run
    pure (Json.arr outs)
  | _ => run j

/-- The subcommand `each-values` (sec-annex-d-core-executable). -/
def eachValuesCommand : SvelteCore.Command :=
  { name := "each-values"
    summary := "client rendering with all kinds of collections, tests and keys; development mode"
    run := runBatch }

end SvelteRender.Pkg09ControlFlow05.Cmd
