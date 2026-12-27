/-
  Annex D.5 (SvelteStatic), work package 08-async-12: the command `pkg-08-async-12-syntax`. It runs the machine of
  `SvelteAsync/Pkg08Async12.lean` for the template that `comp` gives for the syntax of a component, so the tests check the
  function that `suspending_positions` is about against the reference, and not only the machine.

  The input is that of `pkg-08-async-12` with `component` (the abstract syntax, sec-annex-d-core) in place of `template`, and
  with the oracle `Lang`: `exprs` maps the position at which an expression starts to its semantics, and `args` that of the
  expression of a `{@render}` tag to those of its arguments. `child` is the same for the component that every component
  element creates. An expression that the oracle does not have is an error.
-/
import SvelteStatic.Pkg08Async12Positions
import SvelteAsync.Pkg08Async12Exe

namespace SvelteStatic.Pkg08Async12.Cmd

open Lean (Json)
open SvelteCore
open SvelteAsync.Pkg08Async12 (T Ex)
open SvelteAsync.Pkg08Async12.Cmd (E exOf arrOf appOf runApp)

/-- The oracle for one source text. (sec-annex-d-core-javascript) -/
structure Table where
  exprs : List (Nat × E)
  args : List (Nat × List E)

/-- The body of the snippet `name` that is declared in the fragment `ns`. (sec-snippet-blocks) -/
def snippetNamed (ns : List Node) (name : String) : List Node :=
  (ns.findSome? (fun | .snippetBlock b => if b.name.name == name then some b.body else none | _ => none)).getD []

/-- The semantics that the tables give, with the content of the component elements and the bodies of the `{@render}` tags. -/
def langWith (tb : Table) (content : T Int) (body : RenderTag → T Int) : Lang Int where
  expr js := ((tb.exprs.lookup js.span.start).map E.ex).getD (.sync (.pure 0))
  operand js := match tb.exprs.lookup js.span.start with
    | some e => (e.locs, e.prg .pure)
    | none => ([], .pure 0)
  args js := ((tb.args.lookup js.span.start).getD []).map E.ex
  content := fun _ => content
  body := body
  text := fun _ => 0

/-- The body of a `{@render}` tag is that of the snippet of the root fragment `ns` whose name is the callee; the number bounds
  the nesting of snippets. -/
def lang (tb : Table) (content : T Int) (ns : List Node) : Nat → Lang Int
  | 0 => langWith tb content (fun _ => .nil)
  | n + 1 => langWith tb content
      (fun t => comp (lang tb content ns n) (snippetNamed ns ((t.expr.text.splitOn "(").headD "")))

def tableOf (j : Json) : Except String Table := do
  let entry {α : Type} (f : Json → Except String α) (x : Json) : Except String (Nat × α) := do
    return (← (x.getObjValD "at").getNat?, ← f (x.getObjValD "value"))
  return { exprs := ← (← arrOf j "exprs").mapM (entry (exOf 32))
           args := ← (← arrOf j "args").mapM (entry (fun v => do (← v.getArr?).toList.mapM (exOf 32))) }

/-- The expressions of the component that the tables do not have. -/
def missing (tb : Table) (c : Component) : List String :=
  (fragVisits { boundNames := fun _ => [], site := fun _ => default } c).flatMap (fun v => v.nodes.flatMap (fun
    | .expressionTag t => need t.expr
    | .htmlTag t => need t.expr
    | .constTag t => need t.init
    | .renderTag t => if (tb.args.lookup t.expr.span.start).isSome then [] else [t.expr.text]
    | .ifBlock b => b.branches.flatMap (fun br => need br.test)
    | .eachBlock b => need b.expression
    | .awaitBlock b => need b.expression
    | .keyBlock b => need b.expression
    | .element e => e.attributes.flatMap (fun
      | .attribute a => (valueExprs a.value).flatMap need
      | .spread js _ => need js
      | .directive d => (d.value.elim [] valueExprs).flatMap need
      | _ => [])
    | _ => []))
where
  need (js : Js) : List String := if (tb.exprs.lookup js.span.start).isSome then [] else [js.text]

/-- The template of the component of the input, with the content `content` of its component elements. -/
def tmplOf (j : Json) (content : T Int) : Except String (T Int) := do
  let c : Component ← Lean.fromJson? (j.getObjValD "component")
  let tb ← tableOf j
  match missing tb c with
  | [] => return comp (lang tb content c.fragment 4) c.fragment
  | ms => throw s!"no semantics for {ms}"

def runOne (j : Json) : Except String Json := do
  let content ← match j.getObjValD "child" with
    | .null => pure .nil
    | ch => tmplOf ch .nil
  runApp j (← appOf j (← tmplOf j content))

/-- The command of the package. (sec-annex-d-core-executable) -/
def commands : List Command :=
  [{ name := "pkg-08-async-12-syntax",
     summary := "async expressions at every position of a component, given by its syntax: the evaluations and the DOM of its template (async.suspending.positions)",
     run := fun j => match j with
       | .arr xs => do return .arr (← xs.mapM runOne)
       | _ => runOne j }]

end SvelteStatic.Pkg08Async12.Cmd
