/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: the subcommand `apply-action` of
  `svelte-model` (sec-annex-d-core-executable): the life of a host element with `use:` directives
  (`run`), and its oracle.

  Input: one object, or an array of objects, `{"component": Component, "vars": [[name, text]], "ops":
  [Op]}`: the abstract syntax of a component whose template has an element with `use:` directives, in
  any nesting of elements, `if` blocks and `<svelte:boundary>`; the bindings of its scope, each the
  value of an expression of the tiny language; and the operations: `{"set": [[name, text]]}` changes
  variables (the parameter expressions that read a variable whose value changes are evaluated again),
  `{"hide": n}` removes the element, which has `n` outros, `{"do": "outroEnd" | "resume" |
  "unmount"}`. A function is `{fn: 'label', ret: value}` or `{fn: 'label', throws: 'message'}`; an
  object with a property `tag` is shown with it. A parameter expression is written `ev(e)`: its
  evaluations are shown.

  Output: `{"steps": [{"lines", "throws", "inDocument"}], "handled": [error]}`: for the mount and for
  each operation what happened: the evaluations of the parameter expressions and the calls, with
  ` [out]` after the element has been removed; the exception that the operation throws, or null; and
  whether the element is in the document; at the end the exceptions that the error boundary handled.
-/
import SvelteRender.Pkg14ElementDirectives05Reqs
import SvelteRender.Pkg14ElementDirectives05Exact
import SvelteRender.Pkg14ElementDirectives05Multiple
import SvelteRender.Pkg14ElementDirectives01Trace

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore Lean SvelteRender.Tiny

/-! ## The oracle -/

/-- The label of a function value. -/
def fnLabel : TV → Option TV
  | .obj kvs => kvs.lookup "fn"
  | _ => none

/-- IsStrictlyEqual: objects are compared by their content, since they have no identity in the tiny
    language (sec-annex-d-render-tiny). -/
def strictU (a b : TV) : Bool :=
  if typeOf a = .object ∧ typeOf b = .object then reprStr a == reprStr b else strictEq a b

/-- Evaluate a parameter expression: `ev(e)` is `e` (its evaluations are events of the model). -/
def evaluateU {m : Type → Type} [Monad m] [MonadExceptOf TV m] (h : JsHost m TV Unit) (e : Js) : m TV :=
  match Pkg14ElementDirectives01.evArg e.text.toList with
  | some a => Tiny.evaluate h { e with text := String.ofList a }
  | none => Tiny.evaluate h e

/-- Call a function value: it returns `ret`, or throws `throws`. -/
def callU {m : Type → Type} [Monad m] [MonadExceptOf TV m] (f : TV) : m TV :=
  match f with
  | .obj kvs => match kvs.lookup "throws" with
    | some x => throwThe TV x
    | none => pure ((kvs.lookup "ret").getD .undef)
  | _ => throwThe TV (.intr "TypeError")

/-- The runtime oracle of `apply-action` (sec-annex-d-render-javascript): the tiny language with
    functions; its heap carries nothing. -/
def actionOracle : JsOracle TV Unit :=
  { Tiny.oracle with
    isStrictlyEqual := strictU
    isCallable := fun _ v => (fnLabel v).isSome
    evaluate := fun h e => evaluateU h e
    call := fun _ f _ _ => callU f }

/-- The laws of ECMA-262 that the theorems use hold for this oracle. -/
theorem actionLaws : Laws actionOracle where
  undefined_falsy := rfl
  undefined_type := rfl
  strict_type a b h := by
    have h : strictU a b = true := h
    show typeOf a = typeOf b
    unfold strictU at h
    split at h
    · rename_i hc; rw [hc.1, hc.2]
    · cases a <;> cases b <;> first | rfl | cases h
  object_refl a h := by
    show strictU a a = true
    have h : typeOf a = .object := h
    unfold strictU
    rw [ite_eq_left ⟨h, h⟩]
    exact beq_self_eq_true _

/-! ## The input -/

/-- The variables that an expression of the tiny language reads. -/
def readsT : Nat → TE → List String
  | 0, _ => []
  | _ + 1, .lit _ => []
  | _ + 1, .var n => [n]
  | n + 1, .arr es => es.flatMap (readsT n)
  | n + 1, .obj kvs => kvs.flatMap (fun q => readsT n q.2)
  | n + 1, .mem e _ _ => readsT n e
  | n + 1, .idx e i => readsT n e ++ readsT n i
  | n + 1, .un _ e => readsT n e
  | n + 1, .bin _ a b => readsT n a ++ readsT n b
  | n + 1, .cond c a b => readsT n c ++ readsT n a ++ readsT n b
  | n + 1, .call _ args => args.flatMap (readsT n)

/-- The variables that the parameter expression of a directive reads. -/
def readsOf (d : Directive) : List String :=
  match paramOf d with
  | none => []
  | some e => match parseExpr e.text with
    | some t => readsT (fuelOf e.text) t
    | none => []

/-- The first element with a `use:` directive in a fragment, with whether a boundary is around it. -/
def findHost : Nat → Bool → List Node → Option (Bool × Element)
  | 0, _, _ => none
  | n + 1, b, ns => ns.findSome? (fun
    | .element e =>
      if (useDirs e.attributes).isEmpty then findHost n (b || e.form == .special .boundary) e.children
      else some (b, e)
    | .ifBlock i => i.branches.findSome? (fun br => findHost n b br.body)
    | _ => none)

/-- An operation of the input (sec-annex-d-core-executable). -/
structure OpIn where
  set : Option (List (String × String)) := none
  hide : Option Nat := none
  «do» : Option String := none

instance : FromJson OpIn where
  fromJson? j := do
    let get {α : Type} [FromJson α] (k : String) : Except String (Option α) :=
      match j.getObjVal? k with
      | .ok v => (fromJson? v).map some
      | .error _ => .ok none
    pure ⟨← get "set", ← get "hide", ← get "do"⟩

/-- The input of `apply-action` (sec-annex-d-core-executable). -/
structure ActionInput where
  component : Component
  vars : List (String × String)
  ops : List OpIn
deriving FromJson

/-- The value of a text. -/
def valueOf (t : String) : Except String TV :=
  match (Tiny.evaluate (hostH []) { kind := .expression, span := ⟨0, 0⟩, text := t } : HM TV Unit TV) () with
  | (.ok v, _) => .ok v
  | _ => .error s!"value: {t}"

/-- The operations of the model: the scope after each `set`, and the directives whose parameter
    expression reads a variable whose value changed. -/
def opsOf (ds : List Directive) : Scope TV → List OpIn → Except String (List (Op TV))
  | _, [] => .ok []
  | sc, o :: os => do
    match o with
    | ⟨some sets, _, _⟩ => do
      let vs ← sets.mapM (fun (n, t) => do pure (n, ← valueOf t))
      let changed := vs.filterMap (fun (n, v) => match sc.find? (fun q => q.1 == n) with
        | some (_, .val w) => if typeOf v != .object && strictU w v then none else some n
        | _ => some n)
      let sc' := sc.map (fun q => match vs.lookup q.1 with
        | some v => (q.1, .val v)
        | none => q)
      let which := fun i => match ds[i]? with
        | some d => (readsOf d).any changed.contains
        | none => false
      pure (.change sc' which :: (← opsOf ds sc' os))
    | ⟨_, some n, _⟩ => do pure (.hide n :: (← opsOf ds sc os))
    | ⟨_, _, some "outroEnd"⟩ => do pure (.outroEnd :: (← opsOf ds sc os))
    | ⟨_, _, some "resume"⟩ => do pure (.resume :: (← opsOf ds sc os))
    | ⟨_, _, some "unmount"⟩ => do pure (.unmount :: (← opsOf ds sc os))
    | _ => .error "operation"

/-! ## The output -/

/-- A value as it is shown: the host element, a function by its label, an object by its tag. -/
def showV (el : String) : TV → String
  | .host _ => s!"<{el}>"
  | .obj kvs => match kvs.lookup "fn", kvs.lookup "tag" with
    | some l, _ => toStr l
    | none, some t => "{" ++ toStr t ++ "}"
    | none, none => "{}"
  | .arr _ => "[]"
  | v => toStr v

/-- An exception as it is shown. -/
def showErr : TV → String
  | .intr n => n
  | .str s => if s.startsWith "TypeError" then "TypeError" else s
  | v => toStr v

/-- A call as it is shown: the tag of the this value, the label of the function and the arguments. -/
def showCall (el : String) (f t : TV) (args : List TV) : String :=
  let this := match t with
    | .obj kvs => match kvs.lookup "tag" with
      | some n => toStr n ++ "."
      | none => ""
    | _ => ""
  s!"{this}{showV el f}({", ".intercalate (args.map (showV el))})"

/-- The lines of a list of events; `out` is whether the element has been removed. -/
def linesOf (el : String) : Bool → List (PEv TV) → List String
  | _, [] => []
  | _, .removed :: es => linesOf el true es
  | out, .use _ e :: es =>
    let sfx := if out then " [out]" else ""
    let here := match e with
      | .param v | .first v | .reval v => [s!"eval {showV el v}"]
      | .act f t args | .fn f t args => [showCall el f t args ++ sfx]
      | .invoke _ _ _ => []
    here ++ linesOf el out es

/-- The output of `apply-action` for one input: one `run` for each prefix of the operations. -/
def runAction (j : Json) : Except String Json := do
  let i : ActionInput ← fromJson? j
  match findHost 64 false i.component.fragment with
  | none => throw "no element with a use: directive"
  | some (b, e) => do
    let ds := useDirs e.attributes
    for d in ds do
      if let some p := paramOf d then
        if (Pkg14ElementDirectives01.evArg p.text.toList).isNone then throw s!"parameter: {p.text}"
    let sc : Scope TV ← i.vars.mapM (fun (n, t) => do pure (n, Bind.val (← valueOf t)))
    let ops ← opsOf ds sc i.ops
    let page := fun k => run actionOracle b (.host 0) e.attributes sc () (ops.take k)
    let steps ← (List.range (ops.length + 1)).mapM (fun k => do
      let (p, outs) := page k
      let before := match k with
        | 0 => []
        | k + 1 => (page k).1.log
      let out := before.any (fun | .removed => true | _ => false)
      let throws ← match outs.getLast? with
        | some (some (.js v)) => pure (Json.str (showErr v))
        | some (some (.model m)) => throw m
        | _ => pure Json.null
      pure (Json.mkObj [("lines", toJson (linesOf e.name out (p.log.drop before.length))),
        ("throws", throws), ("inDocument", Json.bool (p.phase != .gone))]))
    pure (Json.mkObj [("steps", Json.arr steps.toArray),
      ("handled", toJson ((page ops.length).1.handled.map showErr))])

/-- The subcommand `apply-action` (sec-annex-d-core-executable). -/
def actionCommand : SvelteCore.Command where
  name := "apply-action"
  summary := "the use: directives of an element from its mount to its removal: evaluations, calls, " ++
    "exceptions (input: {component, vars, ops} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runAction x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runAction j

end SvelteRender.Pkg14ElementDirectives05
