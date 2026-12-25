/-
  Annex D.6 (SvelteRender), package 14-element-directives-01: the subcommand `directive-values` of
  `svelte-model` (sec-annex-d-core-executable): the values of the `use:`, `class:` and `style:`
  directives and of the attach tags of the elements of a template, on mount.

  Input: one object, or an array of objects, `{"component": Component, "props": [[name, text]]}`:
  the abstract syntax of a component, and the bindings of its instance scope, each the value of an
  expression of the tiny language (a function is `{fn: 'label'}`). The template may contain
  elements, `<svelte:element>`, if and each blocks, snippet blocks, render tags and const tags.
  Output: `{"hosts": [{"attrs", "log", "calls"}]}`, one entry for each element in document order: its
  canonical attributes (`canonAttrs`), the lines that the evaluation of the values of its directives
  and attachment expressions logs, and the lines that its actions (with the evaluation of their
  parameters) and attachments log, each in the order of the start tag.
-/
import SvelteRender.Pkg14ElementDirectives01Trace
import SvelteRender.Command

namespace SvelteRender.Pkg14ElementDirectives01

open SvelteCore Lean SvelteRender.Tiny
open SvelteRender.Lower (avalOf lowerAttrs identJs)

/-- The environment of the trace oracle: the empty log (sec-annex-d-render-javascript). -/
def traceEnv : Env TV (List String) := { heap := [], settled := fun _ => none }

/-- The abstract operations of rendering for the trace oracle (sec-annex-d-render-javascript). -/
def traceCtx : RCtx TV := ctxOf traceOracle traceEnv

/-- What an element shows: its canonical attributes, and what the evaluation of its values and its
    actions and attachments log (sec-applyaction, sec-applyattachment). -/
structure HostOut where
  attrs : String
  log : List String
  calls : List String

/-- A computation of the oracle from the empty log, with the log after it
    (sec-annex-d-render-javascript). -/
def runLog {α : Type} (x : OM TV (List String) α) : R TV (List String) :=
  (x.run traceEnv.heap).map Prod.snd

/-- The lines logged by the items of a start tag: those of the values of the `class:` and `style:`
    directives and of the attachment expressions, which are evaluated when the element is created,
    and those of the actions, with their parameter expressions, and of the attachments
    (`applyAction`, `applyAttachment`) on the element `el`, which run in effects after that
    (sec-element-directive-application-order). -/
def itemLogs (sc : Scope TV) (el : TV) : List AttrItem → R TV (List String × List String)
  | [] => pure ([], [])
  | i :: is => do
    let here : List String × List String ← match i with
      | .directive d =>
        let param := d.value.bind (·.singleExpression?)
        match d.kind with
        | .class_ | .style => match param with
          | some e => do pure (← runLog (traceOracle.evaluate (host sc) e), [])
          | none => pure ([], [])
        | .use => do pure ([], ← runLog (applyAction traceOracle (host sc) d.name param el))
        | _ => pure ([], [])
      | .attach e _ => do
        -- the expression is evaluated by the `block` effect, when the element is created, and the
        -- attachment is called by the `user` effect (sec-applyattachment steps 3 and 3.e.i)
        let all ← runLog (applyAttachment traceOracle (host sc) e el)
        let value ← runLog (traceOracle.evaluate (host sc) e)
        pure (value, all.drop value.length)
      | _ => pure ([], [])
    let rest ← itemLogs sc el is
    pure (here.1 ++ rest.1, here.2 ++ rest.2)

/-- The nodes that declare in the scope of a fragment, for `fragScope` (sec-template-declarations);
    the id of a snippet is the position of its block. -/
def declNodes (ns : List Node) : List RNode := ns.filterMap (fun
  | .constTag t => some (.constTag t.pattern t.init)
  | .snippetBlock b => some (.snippet b.name.name b.span.start)
  | _ => none)

/-- The parameter list of a snippet block without the parentheses that the abstract syntax keeps
    around it, `none` when it is empty (sec-snippet-block-syntax). -/
def paramList (p : Js) : Option Js :=
  let t := p.text.trimAscii.toString
  let t := if t.startsWith "(" && t.endsWith ")" then ((t.drop 1).dropEnd 1).toString else t
  if t.trimAscii.isEmpty then none else some { p with text := t }

/-- The definition of a snippet block for `snippetScope`: its parameters, and the snippets of its
    fragment are in the scope it closes over with their ids (snippet.scope.recursion). -/
def snipDef (group : List (String × Nat)) (b : SnippetBlock) : SnipDef where
  params := paramList b.parameters
  body := []
  group := group

/-- The snippet blocks of a fragment by id, with the definition of each
    (sec-snippet-block). -/
def snipDefs (ns : List Node) : List (Nat × SnippetBlock × SnipDef) :=
  let bs := ns.filterMap (fun | .snippetBlock b => some b | _ => none)
  let group := bs.map (fun b => (b.name.name, b.span.start))
  bs.map (fun b => (b.span.start, b, snipDef group b))

/-- An error of the model (sec-annex-d-render-javascript). -/
def unsupported {α : Type} (s : String) : R TV α := .error (.model s!"unsupported: {s}")

/-- The elements of a fragment in the scope `sc`, in document order, on mount
    (sec-instantiatefragment). `n` bounds the nesting. -/
def hosts : Nat → List (Nat × SnippetBlock × SnipDef) → Scope TV → List Node → R TV (List HostOut)
  | 0, _, _, _ => unsupported "nesting"
  | n + 1, defs, outer, ns => do
    let sc ← fragScope traceCtx outer (declNodes ns)
    let defs := snipDefs ns ++ defs
    let outs ← ns.mapM (fun node => match node with
      | .element e => do
        if e.form != .regular && e.form != .special .element then unsupported "element" else
        let items := e.attributes.filter (fun
          | .attribute a => !(e.form == .special .element && a.name == "this")
          | _ => true)
        let el : TV := .str ((items.findSome? (fun
          | .attribute a => if a.name == "id" then match avalOf a.value with
              | .text t => some t
              | _ => none else none
          | _ => none)).getD e.name)
        let as ← match lowerAttrs items with
          | .ok as => pure as
          | .error m => unsupported m
        let st ← attrsOf traceCtx false sc as
        let (log, calls) ← itemLogs sc el items
        let inner ← hosts n defs sc e.children
        pure (⟨Cmd.canonAttrs st, log, calls⟩ :: inner)
      | .ifBlock b => do
        let rec pick : List IfBranch → R TV (List HostOut)
          | [] => match b.alternate with
            | some alt => hosts n defs sc alt
            | none => pure []
          | br :: brs => do
            let v ← traceCtx.eval sc br.test
            if traceCtx.truthy v then hosts n defs sc br.body else pick brs
        pick b.branches
      | .eachBlock b => do
        let coll ← traceCtx.eval sc b.expression
        let xs ← traceCtx.list coll
        let outs ← (indexed xs 0).mapM (fun (x, i) => do
          let sc' ← itemScope traceCtx sc b.context (b.index.map (·.name)) x i
          hosts n defs sc' b.body)
        pure outs.flatten
      | .renderTag t => match parseExpr t.expr.text with
        | some (.call (.var s) args) => match sc.find? (fun b => b.1 == s) with
          | some (_, .snip sid clo) => match defs.find? (fun d => d.1 == sid) with
            | some (_, b, d) => do
              let vs ← args.mapM (fun a => runO traceEnv
                (evalT (host sc) (fuelOf t.expr.text) a : OM TV (List String) TV))
              hosts n defs (← snippetScope traceCtx clo d vs) b.body
            | none => unsupported "snippet"
          | _ => unsupported "render tag"
        | _ => unsupported "render tag"
      | .text _ | .comment _ | .constTag _ | .snippetBlock _ | .expressionTag _ => pure []
      | _ => unsupported "node")
    pure outs.flatten

/-- The input of `directive-values`
    (sec-annex-d-core-executable). -/
structure ValuesInput where
  component : Component
  props : List (String × String)
deriving Lean.FromJson

/-- The output of `directive-values` for one input
    (sec-annex-d-core-executable). -/
def runValues (j : Json) : Except String Json := do
  let i : ValuesInput ← fromJson? j
  let sc : Scope TV ← i.props.mapM (fun (n, t) =>
    match traceCtx.eval [] { kind := .expression, span := ⟨0, 0⟩, text := t } with
    | .ok v => pure (n, Bind.val v)
    | .error _ => throw s!"prop {n}: {t}")
  match hosts 64 [] sc i.component.fragment with
  | .ok hs => return Json.mkObj [("hosts", Json.arr (hs.map (fun h => Json.mkObj
      [("attrs", toJson h.attrs), ("log", toJson h.log), ("calls", toJson h.calls)])).toArray)]
  | .error (.js v) => return Json.mkObj [("error", Json.mkObj [("js", toJson (toStr v))])]
  | .error (.model m) => throw m

/-- The subcommand `directive-values` (sec-annex-d-core-executable). -/
def valuesCommand : SvelteCore.Command where
  name := "directive-values"
  summary := "the values of the use:, class: and style: directives and attach tags of a template on " ++
    "mount, with the evaluations and calls logged (input: {component, props} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runValues x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runValues j

end SvelteRender.Pkg14ElementDirectives01
