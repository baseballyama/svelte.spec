/-
  Annex D.6 (SvelteRender), package 02-markup-08: the commands `render-markup` and `text-effects` of
  `svelte-model`, from which `tools/lean-packages/02-markup-08.js` makes tests.

  `render-markup` lowers components with `progOf` and runs `mount` and `update`; it prints the DOM that `domL`
  reads from each instance, node by node (texts, comments, elements with their `is` value, their children and
  the contents of a `template`), with the identity of every node in tree order (`orderL`), and the `Text` nodes
  whose data the update writes (`textWrites`). Input:

    { "main": "Main", "preserveComments": false,
      "components": [{ "name": "Main", "props": [{ "name": "a", "default": null }], "fragment": <Fragment> }],
      "steps": [[["a", "1"]], [["a", "2"]]] }

  Output: `{ "steps": [{ "dom": [N], "ids": [id], "writes": [[id, data]] } | { "error": E }] }`, where a node
  `N` is `{"text": d}`, `{"raw": markup}`, `{"comment": d}` or
  `{"name", "ns", "is", "attrs": [[n, v]], "children": [N], "contents": [N]}`. An exception ends the output.

  `text-effects` runs the effects of text runs (`runRd`) in the reactivity machine: one `render` effect for
  each run, below a root. Input:

    { "sources": [["a", "1"]], "runs": [[{"text": "x"}, {"expr": "a + b", "reads": ["a", "b"]}]],
      "ops": [[["a", "2"]]] }

  An expression reads the sources that `reads` lists, in that order; it sees no other name. Output: for the
  first flush and for the flush after the writes of each operation, the runs that were evaluated, in order, and
  the String of each run. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Command
import SvelteRender.Pkg15Components03Command
import SvelteRender.Pkg02Markup08Comments
import SvelteRender.Pkg02Markup08Elements
import SvelteRender.Pkg02Markup08Text

namespace SvelteRender.Pkg02Markup08.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd

/-! ## Spread attributes -/

/-- The source text of a string literal of the tiny language (sec-annex-d-render-tiny). -/
def quote (s : String) : String :=
  "'" ++ s.foldl (fun acc c => acc ++ (if c == '\'' || c == '\\' then s!"\\{c}" else
    if c == '\n' then "\\n" else String.singleton c)) "" ++ "'"

/-- The source text of a literal or a name of the tiny language (sec-annex-d-render-tiny). -/
def atomText : TE → Option String
  | .var n => some n
  | .lit (.str s) => some (quote s)
  | .lit (.num n) => some (toString n)
  | .lit (.bool b) => some (toString b)
  | .lit .null => some "null"
  | _ => none

/-- The properties of a spread attribute whose expression is an object literal of names and literals
    (sec-applyspreadattributes). -/
def spreadOf (e : Js) : Option (List (String × Js)) :=
  match parseExpr e.text with
  | some (.obj kvs) => kvs.mapM fun (k, v) => (atomText v).map fun t => (k, mkJs t)
  | _ => none

/-! ## The DOM -/

mutual
/-- A DOM node as JSON (sec-annex-d-render-executable). -/
def nodeJson : DomNode TV → Json
  | .text _ s => Json.mkObj [("text", Json.str s)]
  | .raw _ s => Json.mkObj [("raw", Json.str s)]
  | .comment _ s => Json.mkObj [("comment", Json.str s)]
  | .elem _ ns t is d cs ts => Json.mkObj
      [("name", Json.str t), ("ns", Json.str (nsPrefix ns)), ("is", toJson is),
        ("attrs", toJson ((sortBy (fun a b => decide (a.1 < b.1)) d.attrs).map fun (n, v) => [n, v])),
        ("children", Json.arr (nodesJson cs).toArray), ("contents", Json.arr (nodesJson ts).toArray)]
/-- DOM nodes as JSON (sec-annex-d-render-executable). -/
def nodesJson : List (DomNode TV) → List Json
  | [] => []
  | x :: xs => nodeJson x :: nodesJson xs
end

/-- The identity of a node (sec-annex-d-render-dom). -/
def idOf : DomNode TV → NodeId
  | .text id _ | .raw id _ | .comment id _ | .elem id .. => id

/-! ## `render-markup` -/

/-- The input of `render-markup` (sec-annex-d-render-executable). -/
structure MarkupIn extends RenderIn where
  preserveComments : Option Bool := none
deriving FromJson

/-- The program of an input: `progOf`, which the theorems of the package are about
    (sec-annex-d-render-executable). -/
def progIn (inp : MarkupIn) (server : Bool) : Except String (Prog × CompDef) := do
  let cfg : Cfg := { preserveComments := inp.preserveComments.getD false, server := server, spread := spreadOf }
  let P ← progOf cfg Tiny.renderCall
    (inp.components.map fun c => (c.name, c.props.map (fun p => (p.name, p.default.map mkJs)), c.fragment))
  match P.comp inp.main with
  | some d => pure (P, d)
  | none => throw s!"unknown main component {inp.main}"

/-- The steps of `render-markup`: `mount` for the first scope, `update` for the others; an exception ends them
    (sec-annex-d-render-executable, markup.expression-tag.throws). -/
def runSteps (P : Prog) (d : CompDef) (fuel : Nat) : Nat → Option (List (Inst TV)) → List (Scope TV) → List Json
  | _, _, [] => []
  | g, cur, sc :: rest =>
    let res := match cur with
      | none => mount P ctx g fuel [] sc d.body
      | some is => update P ctx g fuel [] sc d.body is
    match res with
    | .error e => [errJson e]
    | .ok is =>
      Json.mkObj [("dom", Json.arr (nodesJson (domL is)).toArray),
          ("ids", toJson ((orderL (domL is)).map fun n => idString (idOf n))),
          ("writes", toJson ((textWrites (cur.getD []) is).map fun (id, s) => [idString id, s]))] ::
        runSteps P d fuel (g + 1) (some is) rest

/-- `render-markup` on one input (sec-annex-d-render-executable). -/
def runMarkup (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String MarkupIn)
  let (P, d) ← progIn inp false
  let scopes ← inp.steps.mapM stepScope
  pure (Json.mkObj [("steps", Json.arr (runSteps P d (inp.fuel.getD 64) 0 none scopes).toArray)])

/-! ## `text-effects` -/

/-- A part of a run of `text-effects`: a text, or an expression with the sources that it reads. -/
structure PartIn where
  text : Option String := none
  expr : Option String := none
  reads : Option (List String) := none
deriving FromJson

/-- The input of `text-effects`. -/
structure EffectsIn where
  sources : List (String × String)
  runs : List (List PartIn)
  ops : List (List (String × String))
deriving FromJson

/-- The evaluation of an expression of a run: it reads its sources, in order, and evaluates to a value or an
    exception in the scope of the values read (sec-evaluatetextrun). -/
def siteRd (names : List String) (e : Js) : List String → Scope TV → Rd TV (R TV TV)
  | [], sc => .pure (ctx.eval sc e)
  | n :: ns, sc => .read (.src ((names.idxOf? n).getD 0)) fun v => siteRd names e ns ((n, Bind.val v) :: sc)

/-- `text-effects` on one input: effect 0 is the root, effect `k + 1` is the `render` effect of run `k`, whose
    function is `(runRd …).toEff` (markup.expression-tag.update, markup.expression-tag.static). -/
def runEffects (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String EffectsIn)
  let names := inp.sources.map (·.1)
  let vals ← stepScope inp.sources
  let valAt := fun (l : Scope TV) (i : Nat) => match l[i]? with
    | some (_, .val v) => v
    | _ => .undef
  let reads := inp.runs.flatten.filterMap fun p => p.expr.map fun e => (e, p.reads.getD [])
  if reads.any (fun r => r.2.any fun n => !names.contains n) then throw "an expression reads an unknown source"
  let site := fun (e : Js) => siteRd names e ((reads.lookup e.text).getD []) []
  let runs := (inp.runs.map fun ps => ps.map fun p => match p.expr with
    | some e => TPart.expr (mkJs e)
    | none => TPart.text (p.text.getD "")).toArray
  let prog := fun (e : Nat) => runRd ctx.text site (runs.getD (e - 1) [])
  let G : SvelteReactivity.Graph TV :=
    { fn := fun _ => .pure .undef, nEff := runs.size + 1,
      eff := fun e => if e = 0 then .done else (prog e).toEff,
      parent := fun e => if e = 0 then none else some 0,
      kind := fun e => if e = 0 then .root else .render,
      teardown := fun _ _ => none }
  let step := fun (st : SvelteReactivity.St TV) => do
    match SvelteReactivity.flush G 100 st with
    | .ok st' =>
      let texts ← (List.range runs.size).mapM fun k =>
        match (prog (k + 1)).eval (SvelteReactivity.oracle (st'.effDeps (k + 1))) with
        | .ok s => pure (Json.str s)
        | .error e => pure (errJson e)
      let out := ((st'.log.drop st.log.length).filter (· != 0)).map (· - 1)
      pure (Json.mkObj [("evaluated", toJson out), ("texts", Json.arr texts.toArray)], st')
    | _ => throw "the flush did not end normally"
  let mut (first, st) ← step (SvelteReactivity.init G (valAt vals))
  let mut out := #[first]
  for op in inp.ops do
    let ws ← stepScope op
    for (n, b) in ws do
      match names.idxOf? n, b with
      | some i, .val v => st := SvelteReactivity.set G st i v
      | _, _ => throw s!"write to an unknown source {n}"
    let (o, st') ← step st
    out := out.push o
    st := st'
  pure (Json.mkObj [("steps", Json.arr out)])

/-- An array of inputs, answered by an array (sec-annex-d-render-executable). -/
def batch (f : Json → Except String Json) : Json → Except String Json
  | .arr items => pure (Json.arr (items.map fun i => match f i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.mkObj [("input", Json.str e)])]))
  | j => f j

/-- The commands of the package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "render-markup"
     summary := "client rendering of texts, comments and regular elements: the DOM node by node, with identities and text writes, per step (Annex D.6)"
     run := batch runMarkup },
   { name := "text-effects"
     summary := "the render effects of text runs in the reactivity machine: the evaluations and the Strings after each flush (Annex D.6)"
     run := batch runEffects }]

end SvelteRender.Pkg02Markup08.Cmd
