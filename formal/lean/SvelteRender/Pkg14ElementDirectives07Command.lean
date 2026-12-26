/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: the subcommand `apply-attachment` of
  `svelte-model` (sec-annex-d-core-executable): the life of a host element with attach tags
  (`runWrites`), and its oracle.

  Input: one object, or an array of objects, `{"component": Component, "legacy": bool, "vars": [[name,
  text]], "ops": [Op]}`: the abstract syntax of a component whose template has a regular element with
  attach tags, in any nesting of `if` blocks and `<svelte:boundary>`; whether the component is in legacy
  mode; the variables of its scope, each the value of an expression of the tiny language; and the
  operations: `{"set": [[name, text]]}` assigns variables, `{"do": "hide" | "unmount"}` removes the
  element, or the component. A function is `{fn: 'label', ret: value}` or `{fn: 'label', throws:
  'message'}`; with `reads: ['name']` it reads variables of the component when it is called. Values with
  the same content are the same value. An attachment expression is written `ev(e)`: its evaluations are
  shown.

  Output: `{"steps": [{"lines", "throws", "inDocument"}], "handled": [error]}`: for the mount and for each
  operation what happened: `eval v`; `f(<element>)`, with the canonical DOM of the element at that time;
  and `null.g()`, the call of a returned function with its this value, with ` [out]` when the element is
  not in the document; the exception that the operation throws, or null; whether the element is in the
  document afterwards; and at the end the exceptions that the error boundary handled.
-/
import SvelteRender.Pkg14ElementDirectives07Multiple
import SvelteRender.Pkg14ElementDirectives07Legacy
import SvelteRender.Pkg14ElementDirectives05Command
import SvelteRender.Command
import SvelteRender.Pkg15Components03Command

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore Lean SvelteRender.Tiny
open SvelteStatic (Mode)
open SvelteRender.Pkg14ElementDirectives05 (actionOracle readsT valueOf showErr)

/-! ## The oracle -/

/-- The runtime oracle of `apply-attachment` (sec-annex-d-render-javascript): that of `apply-action`, the
    tiny language with functions, where IsStrictlyEqual is equality. Objects and functions have no
    identity in the tiny language: those with the same content are the same value. -/
def attachOracle : JsOracle TV Unit :=
  { actionOracle with isStrictlyEqual := fun a b => decide (a = b) }

/-- The laws that the theorems use hold for this oracle. -/
theorem attachLaws : Laws attachOracle where
  undefined_falsy := rfl
  strict_truthy _ _ h := by rw [of_decide_eq_true h]
  strict_symm _ _ h := decide_eq_true (of_decide_eq_true h).symm
  strict_trans _ _ _ h h' := decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true h'))

/-! ## The input -/

/-- An operation of the input (sec-annex-d-core-executable). -/
structure OpIn where
  set : Option (List (String × String)) := none
  «do» : Option String := none

instance : FromJson OpIn where
  fromJson? j := do
    let get {α : Type} [FromJson α] (k : String) : Except String (Option α) :=
      match j.getObjVal? k with
      | .ok v => (fromJson? v).map some
      | .error _ => .ok none
    pure ⟨← get "set", ← get "do"⟩

/-- The input of `apply-attachment` (sec-annex-d-core-executable). -/
structure AttachInput where
  component : Component
  legacy : Bool
  vars : List (String × String)
  ops : List OpIn
deriving FromJson

/-- The first regular element of a fragment outside other elements that has an attach tag, with whether a
    boundary is around it. -/
def findHost : Nat → Bool → List Node → Option (Bool × Element)
  | 0, _, _ => none
  | n + 1, b, ns => ns.findSome? (fun
    | .element e => match e.form with
      | .regular => if (attachExprs e.attributes).isEmpty then none else some (b, e)
      | .special .boundary => findHost n true e.children
      | _ => none
    | .ifBlock i => i.branches.findSome? (fun br => findHost n b br.body)
    | _ => none)

/-- The host element for `mount`, `update` and `render`: the lowering of the subcommand `render`
    (sec-annex-d-render-core), which has no parameter for the mode of the component. -/
def tmplOf (e : Element) : Except String (Tmpl TV) := do
  if e.attributes.any (fun | .directive d => d.kind != .class_ && d.kind != .style | _ => false) then
    throw "only class: and style: directives"
  let (ns, st) ← (Lower.lowerNode [] Tiny.renderCall 1000 .html false (.element e)).run {}
  match ns with
  | [.element ens tag attrs kids] => pure ⟨{ snippets := st.snippets, comps := [] }, 64, Tiny.env.settled, ens, tag, attrs, kids⟩
  | _ => throw "host element"

/-- The variables that an attachment expression reads, and those that a function reads (`reads`). -/
def depsT : Deps TV where
  expr e := match parseExpr e.text with
    | some t => readsT (fuelOf e.text) t
    | none => []
  fn
    | .obj kvs => match kvs.lookup "reads" with
      | some (.arr xs) => xs.map toStr
      | _ => []
    | _ => []

/-- The action of the user that an operation of the input is. -/
def actOf : OpIn → Except String (Act TV)
  | ⟨some sets, _⟩ => do pure (.write (← sets.mapM (fun (n, t) => do pure (n, ← valueOf t))))
  | ⟨_, some "hide"⟩ => pure .remove
  | ⟨_, some "unmount"⟩ => pure .unmount
  | _ => throw "operation"

/-! ## The output -/

/-- A value as it is shown: a function by its label, another object by its tag. -/
def showV : TV → String
  | .obj kvs => match kvs.lookup "fn", kvs.lookup "tag" with
    | some l, _ => toStr l
    | none, some t => "{" ++ toStr t ++ "}"
    | none, none => "{}"
  | .arr _ => "[]"
  | v => toStr v

/-- An event as it is shown. -/
def showEntry (e : Entry TV) : List String :=
  let arg (v : TV) : String := match v with
    | .host 0 => SvelteRender.Cmd.canon (Tree.stripL e.dom)
    | v => showV v
  let call (f t : TV) (as : List TV) : String :=
    let this := match t with
      | .undef => ""
      | t => arg t ++ "."
    s!"{this}{showV f}({", ".intercalate (as.map arg)}){if e.live then "" else " [out]"}"
  match e.ev with
  | .eval v => [s!"eval {showV v}"]
  | .call f t as => [call f t as]
  | .clean g t as => [call g t as]
  | .ret _ _ => []

/-- The output of `apply-attachment` for one input: one `runWrites` for each prefix of the actions. -/
def runAttach (j : Json) : Except String Json := do
  let i : AttachInput ← fromJson? j
  match findHost 64 false i.component.fragment with
  | none => throw "no element with an attach tag"
  | some (b, e) => do
    let T ← tmplOf e
    let exprs := attachExprs e.attributes
    for x in exprs do
      if (Pkg14ElementDirectives01.evArg x.text.toList).isNone then throw s!"attachment: {x.text}"
    let D : Deps TV := { depsT with expr := fun x =>
      match Pkg14ElementDirectives01.evArg x.text.toList with
      | some a => depsT.expr { x with text := String.ofList a }
      | none => [] }
    let sc : Scope TV ← i.vars.mapM (fun (n, t) => do pure (n, Bind.val (← valueOf t)))
    let acts ← i.ops.mapM actOf
    let m := if i.legacy then Mode.legacy else Mode.runes
    let page := fun k => runWrites attachOracle m D b T (.host 0) exprs sc () (acts.take k)
    let steps ← (List.range (acts.length + 1)).mapM (fun k => do
      let (p, outs) := page k
      let before := match k with
        | 0 => 0
        | k + 1 => (page k).1.log.length
      let throws ← match outs.getLast? with
        | some (some (.js v)) => pure (Json.str (showErr v))
        | some (some (.model m)) => throw m
        | _ => pure Json.null
      pure (Json.mkObj [("lines", toJson ((p.log.drop before).flatMap showEntry)),
        ("throws", throws), ("inDocument", Json.bool (p.phase == .shown))]))
    pure (Json.mkObj [("steps", Json.arr steps.toArray),
      ("handled", toJson ((page acts.length).1.handled.map showErr))])

/-- The subcommand `apply-attachment` (sec-annex-d-core-executable). -/
def attachCommand : SvelteCore.Command where
  name := "apply-attachment"
  summary := "the attach tags of an element from its mount to its removal, in runes mode or legacy mode: " ++
    "evaluations, calls, cleanups, exceptions (input: {component, legacy, vars, ops} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runAttach x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runAttach j

end SvelteRender.Pkg14ElementDirectives07
