/-
  Annex D.6 (SvelteRender), work package 13-transitions-02: the subcommand `transition-source` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: `{"component": Component, "vars": [[text, n]], "props": [[name, text]], ...}`: the abstract
  syntax of a component, the index of the variable of the machine for each expression text
  (`Names`), the bindings of the instance scope, each the value of an expression of the tiny language
  (a function is `{fn: 'label'}`), and, to run the machine, the fields `cfgs`, `fns`, `env`, `intro`
  and `steps` of `motion-units`.

  Output: `{"refs": [{"kind", "global", "ref", "value", "params", "call"}]}`, one entry for each
  transition and animate directive in document order: whether it is global (`isGlobal`), the
  text of its function reference (`functionRef`), what evaluating it gives (`evalRef`: the label of a
  function, `undefined`, or null when it throws), the lines that its parameters expression logs, and
  the lines that a requested configuration logs (`requestConfig`; null when it throws). With `steps`,
  the output also has what `motion-units` gives for the template `lowerTemplate` of the component.
-/
import SvelteRender.Pkg13Transitions02Motion
import SvelteRender.MotionUnitsCommand
import SvelteRender.Pkg14ElementDirectives01Command

namespace SvelteRender.Pkg13Transitions02

open SvelteCore Lean SvelteRender.Tiny SvelteRender.MotionU
open Pkg14ElementDirectives01 (traceOracle traceCtx showT)

/-- A directive of a manager in the form of `motion-units`. -/
def dirJ (d : UDir) : Json :=
  Json.mkObj ([("in", toJson d.isIn), ("out", toJson d.isOut), ("global", toJson d.global),
    ("fn", toJson d.fnVar)] ++ d.parVar.toList.map (fun p => ("par", toJson p)))

/-- A node of the template in the form of `motion-units`. -/
def nodeJ : Nat → UNode → Json
  | 0, _ => Json.null
  | n + 1, u =>
    let list (k : String) (l : List UNode) := (k, Json.arr (l.map (nodeJ n)).toArray)
    let dirs (ds : List UDir) := ("dirs", Json.arr (ds.map dirJ).toArray)
    match u with
    | .el id ds anim _ kids => Json.mkObj ([("el", toJson id), dirs ds, list "kids" kids] ++
        anim.toList.map (fun a => ("anim", toJson a)))
    | .ifb id v kids => Json.mkObj [("if", toJson id), ("var", toJson v), list "kids" kids]
    | .each id v kids => Json.mkObj [("each", toJson id), ("var", toJson v), list "body" kids]
    | .keyb id v kids => Json.mkObj [("key", toJson id), ("var", toJson v), list "kids" kids]
    | .dyn id v ds _ kids =>
      Json.mkObj [("dyn", toJson id), ("var", toJson v), dirs ds, list "kids" kids]
    | .later kids => Json.mkObj [list "later" kids]
    | .nested => Json.mkObj [("nested", Json.bool true)]

/-- The transition and animate directives of a fragment, in document order. -/
def directivesIn : Nat → List Node → List Directive
  | 0, _ => []
  | n + 1, ns => ns.flatMap (fun
    | .element e => e.attributes.filterMap (fun
        | .directive d => if d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨ d.kind = .animate
            then some d else none
        | _ => none) ++ directivesIn n e.children
    | .ifBlock b => b.branches.flatMap (fun br => directivesIn n br.body) ++
        directivesIn n (b.alternate.getD [])
    | .eachBlock b => directivesIn n b.body ++ directivesIn n (b.fallback.getD [])
    | .keyBlock b => directivesIn n b.body
    | _ => [])

/-- What the function reference of a directive is and does. -/
def refJ (sc : Scope TV) (d : Directive) : Except String Json := do
  let h := host (H := List String) sc
  let ref := functionRef d.name
  let value ← match (evalRef traceOracle h ref).run [] with
    | .ok ((_, f), _) => pure (Json.str (showT f))
    | .error (.js _) => pure Json.null
    | .error (.model m) => throw m
  let param := d.value.bind (·.singleExpression?)
  let params ← match param with
    | none => pure []
    | some e => match (traceOracle.evaluate h e).run [] with
      | .ok (_, log) => pure log
      | .error (.js _) => throw "the parameters expression throws"
      | .error (.model m) => throw m
  let direction := if d.kind = .transition then "both" else if d.kind = .in_ then "in" else "out"
  let call ← match (requestConfig traceOracle .obj h d.name param (.str "el") direction).run [] with
    | .ok (_, log) => pure (toJson log)
    | .error (.js _) => pure Json.null
    | .error (.model m) => throw m
  return Json.mkObj [("kind", toJson d.kind), ("global", Json.bool (isGlobal d)),
    ("ref", Json.str ref.text), ("value", value), ("params", toJson params), ("call", call)]

/-- The input of `transition-source`. -/
structure SourceInput where
  component : Component
  vars : List (String × Nat)
  props : List (String × String)
deriving Lean.FromJson

/-- The output of `transition-source` for one input. -/
def runSource (j : Json) : Except String Json := do
  let i : SourceInput ← fromJson? j
  let sc : Scope TV ← i.props.mapM (fun (n, t) =>
    match traceCtx.eval [] { kind := .expression, span := ⟨0, 0⟩, text := t } with
    | .ok v => pure (n, Bind.val v)
    | .error _ => throw s!"prop {n}: {t}")
  let refs ← (directivesIn 64 i.component.fragment).mapM (refJ sc)
  let out := Json.mkObj [("refs", Json.arr refs.toArray)]
  match j.getObjVal? "steps" with
  | .error _ => return out
  | .ok _ =>
    let prog ← lowerTemplate i.vars i.component
    let r ← MotionU.Cmd.unitsCmd (j.setObjVal! "prog" (Json.arr (prog.map (nodeJ 64)).toArray))
    return out.mergeObj r

/-- The subcommand `transition-source` (sec-annex-d-core-executable). -/
def sourceCommand : SvelteCore.Command where
  name := "transition-source"
  summary := "the function references and the global transitions of the directives of a component, " ++
    "and the transitions of its template on a fake clock (input: {component, vars, props, ...} or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runSource x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runSource j

end SvelteRender.Pkg13Transitions02
