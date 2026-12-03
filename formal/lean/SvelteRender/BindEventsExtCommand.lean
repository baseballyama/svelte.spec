/-
  Annex D.6 (SvelteRender), bindings and events, extended: the executable of the models of
  `SvelteRender/BindEventsExtDispatch.lean`, `SvelteRender/BindEventsExtBindings.lean` and
  `SvelteRender/BindEventsExtServer.lean`, the subcommand `bind-events-ext` of `svelte-model`, used
  by `tools/gen-lean-render-bindings-events-ext-tests.js`.

  One JSON object in, one JSON object out, selected by the field `family`:

  * `xdispatch`: `xDispatch` on an event path (as the family `dispatch` of `bind-events`), with the
    labels of the handlers that call `stopPropagation()` (`stops`), `stopImmediatePropagation()`
    (`imm`) and throw (`throws`). Output: the labels of the calls, the node of each call, the value
    of `event.currentTarget` at each call, the exceptions reported by listeners and those thrown in
    microtasks.
  * `ro`: a read-only binding of a name of the event table (`roByName`) with an initial property
    and steps (`{"host": p, "ev": type}`, `{"assign": v}`, `{"destroy": true}`). Output: the values
    assigned, the bound value and the property.
  * `selmulti`: a `select multiple` (`selectMultiple`) with option values, the initially selected
    options, an initial bound value and steps. Output: the bound value and the selection after the
    setup (`setupA`) and after each step.
  * `reset`: the assignments of a form reset (`resetRun`).
  * `resync`: a text input bound with a function binding whose setter keeps (`id`), rejects
    (`reject`) or upper-cases (`upper`) the value, with steps `{"user": e}`, `{"assign": s}` and
    `"tick"` (`stepT`). Output: the bound value and the value property after each step.
  * `hgroup`: `bind:group` mounted and hydrated after user changes (`mountGroup`, `hydrateGroup`).
  * `server`: the contribution of a binding to the server output (`serverBinding`).
  * `scroll`: a scroll binding of `svelte:window` (`scrollSetup`, `scrollStep`).
  * `ws`: CleanFragmentNodes (`Markup.clean`) on nodes `{"text": s}`, `"expr"`, `{"other": k}`,
    `"comment"` and `"hidden"`, with the context `ctx`. Output: the nodes.
  * `ns`: InferFragmentNamespace (`Markup.inferNs`) of a fragment and ElementNamespace
    (`Markup.elementNs`) of its elements. Output: the namespace of the fragment and of each element.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-ext.
-/
import Lean.Data.Json
import SvelteRender.BindEventsCommand
import SvelteRender.BindEventsExtDispatch
import SvelteRender.BindEventsExtServer
import SvelteRender.BindEventsExtMarkup

namespace SvelteRender.BindEventsExt.Cmd

open Lean SvelteRender.BindEvents SvelteRender.BindEvents.Cmd

/-- The Arrays and FileLists of the values of the generated tests (sec-bindfiles,
    sec-selectoptions): no value is a FileList. -/
def foracle : FOracle JV Unit where
  fileList? := fun _ => none
  ofFiles := fun _ => .null
  isArr := fun v => match v with | .arr _ _ => true | _ => false

/-- A list of labels as JSON. -/
def strsJson (l : List String) : Json := Json.arr (l.map Json.str).toArray

/-- The family `xdispatch` (sec-event-delegation). -/
def runXDispatch (j : Json) : Except String Json := do
  let path ← (← j.getObjValAs? (Array Json) "path").toList.mapM nodeOfJson
  let type ← j.getObjValAs? String "type"
  let bubbles ← j.getObjValAs? Bool "bubbles"
  let stops := (j.getObjValAs? (Array String) "stops").toOption.getD #[]
  let imm := (j.getObjValAs? (Array String) "imm").toOption.getD #[]
  let throws := (j.getObjValAs? (Array String) "throws").toOption.getD #[]
  let X : XEnv String := ⟨⟨path, type, fun h => stops.contains h⟩, fun h => imm.contains h,
    fun h => throws.contains h⟩
  let st := xDispatch X bubbles
  return Json.mkObj [
    ("log", strsJson (st.base.log.map (·.h))),
    ("nodes", Json.arr (st.base.log.map (fun c => Json.num (JsonNumber.fromNat c.node))).toArray),
    ("currentTarget", Json.arr (st.cts.map (fun n => Json.num (JsonNumber.fromNat n))).toArray),
    ("errs", strsJson st.errs), ("micro", strsJson st.micro)]

/-- The family `ro` (sec-bind-runtime-read-only). -/
def runRO (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "name"
  let ((p0, steps), _) ← (show Rd (JV × List (ROStep JV JV)) from do
    let p0 ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "initial"))
    let steps ← (← liftM (m := Except String) (j.getObjValAs? (Array Json) "steps")).toList.mapM fun s =>
      match s.getObjVal? "host", s.getObjVal? "assign", s.getObjVal? "destroy" with
      | .ok p, _, _ => do
        let p ← JV.ofJson p
        let ev := (s.getObjValAs? String "ev").toOption
        let rn := (s.getObjValAs? Bool "relNull").toOption.getD false
        pure (ROStep.host p (ev.map (fun t => ⟨t, rn⟩)))
      | _, .ok v, _ => do pure (ROStep.assign (← JV.ofJson v))
      | _, _, .ok _ => pure ROStep.destroy
      | _, _, _ => throw s!"not a step: {s.compress}"
    pure (p0, steps)).run 1
  let st := roRun (roByName name) p0 .undef steps
  return Json.mkObj [("sets", Json.arr (JV.toJsonL st.sets).toArray), ("bound", st.bound.toJson),
    ("prop", st.prop.toJson)]

/-- A list of Booleans as JSON. -/
def boolsJson (l : List Bool) : Json := Json.arr (l.map Json.bool).toArray

/-- The family `selmulti` (sec-bindselectvalue, sec-selectoptions). -/
def runSelMulti (j : Json) : Except String Json := do
  let sel0 ← j.getObjValAs? (Array Bool) "selected"
  let ((ov, init, steps), _) ← (show Rd (List JV × JV × List (Step JV (List Bool))) from do
    let ov ← (← liftM (m := Except String) (j.getObjValAs? (Array Json) "options")).toList.mapM JV.ofJson
    let init ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "init"))
    let steps ← stepsOfJson (fun e => do return (← e.getArr?).toList.map (fun b => b.getBool?.toOption.getD false))
      (← liftM (m := Except String) (j.getObjValAs? (Array Json) "steps")).toList
    pure (ov, init, steps)).run 1
  let B := selectMultiple oracle foracle ov
  let A : Accessors JV JV := ⟨id, fun v _ => v⟩
  let rule : JV → List Bool → Bool := fun v e => (match v with | .undef => true | _ => false) && e.any id
  let x0 := setupA B A rule init sel0.toList
  let mut out : Array Json := #[Json.mkObj [("value", x0.1.toJson), ("elem", boolsJson x0.2),
    ("warn", Json.bool (selectMultipleWarns oracle foracle x0.1))]]
  let mut x := x0
  for s in steps do
    x := step B A x s
    out := out.push (Json.mkObj [("value", x.1.toJson), ("elem", boolsJson x.2),
      ("warn", Json.bool (selectMultipleWarns oracle foracle x.1))])
  return Json.arr out

/-- A reset handler from its JSON form (sec-bind-form-reset). -/
def rhOfJson (j : Json) : Except String (RHandler JV) := do
  match ← j.getObjValAs? String "kind" with
  | "text" => return .value (← j.getObjValAs? String "dv") false
  | "number" => return .value (← j.getObjValAs? String "dv") true
  | "checkbox" => return .checked (← j.getObjValAs? Bool "dc")
  | "radio" => return .radio
  | "checkboxes" => return .checkbox
  | k => throw s!"unknown reset handler {k}"

/-- The family `reset` (sec-bind-form-reset). -/
def runReset (j : Json) : Except String Json := do
  let form ← (← j.getObjValAs? (Array Json) "form").toList.mapM fun el => do
    (← el.getArr?).toList.mapM rhOfJson
  let prevented ← j.getObjValAs? Bool "prevented"
  return Json.arr (JV.toJsonL (resetRun oracle prevented form)).toArray

/-- The setter of the family `resync`: keeps, rejects or upper-cases the value
    (bind.runtime.function). -/
def resyncSet (mode : String) (v s : JV) : JV :=
  match mode, v with
  | "reject", _ => s
  | "upper", .str x => .str x.toUpper
  | _, v => v

/-- The family `resync` (sec-bindvalue steps 2.d and 5, bind.value.resync). -/
def runResync (j : Json) : Except String Json := do
  let mode ← j.getObjValAs? String "mode"
  let init ← j.getObjValAs? String "init"
  let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s =>
    match s.getStr?, s.getObjValAs? String "user", s.getObjValAs? String "assign" with
    | .ok "tick", _, _ => pure (TStep.tick : TStep JV String)
    | _, .ok e, _ => pure (TStep.user e)
    | _, _, .ok a => pure (TStep.assign (fun _ => JV.str a))
    | _, _, _ => throw s!"not a step: {s.compress}"
  let A : Accessors JV JV := ⟨id, fun v s => resyncSet mode v s⟩
  let changed : JV → JV → Bool := fun a b => !JV.strictEq a b
  let st0 : TSt (V := JV) JV String := ⟨.str init, (textValue oracle).effect (.str init) "", none⟩
  let mut out : Array Json := #[Json.mkObj [("value", st0.s.toJson), ("elem", Json.str st0.e)]]
  let mut st := st0
  for s in steps do
    st := stepT oracle (textValue oracle) A changed st s
    out := out.push (Json.mkObj [("value", st.s.toJson), ("elem", Json.str st.e)])
  return Json.arr out

/-- The family `hgroup` (sec-bind-hydration, bind.hydrate.group). -/
def runHGroup (j : Json) : Except String Json := do
  let isCheckbox ← j.getObjValAs? Bool "checkbox"
  let toggled ← j.getObjValAs? (Array Bool) "toggled"
  let ((gv, v), _) ← (show Rd (List JV × JV) from do
    let gv ← (← liftM (m := Except String) (j.getObjValAs? (Array Json) "values")).toList.mapM JV.ofJson
    let v ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "bound"))
    pure (gv, v)).run 1
  let m := mountGroup oracle isCheckbox gv v
  let h := hydrateGroup oracle isCheckbox gv .undef v toggled.toList
  let enc := fun (x : JV × List Bool) => Json.mkObj [("bound", x.1.toJson), ("checked", boolsJson x.2)]
  return Json.mkObj [("mount", enc m), ("hydrate", enc h),
    ("server", boolsJson (gv.map (ssrGroupChecked oracle isCheckbox v)))]

/-- The family `server` (sec-bind-server-rendering). -/
def runServer (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "name"
  let elj ← j.getObjVal? "el"
  let tag ← elj.getObjValAs? String "tag"
  let ty := (elj.getObjValAs? String "type").toOption
  let multiple := (elj.getObjValAs? Bool "multiple").toOption.getD false
  let ((sv, dv, dc, va, opts), _) ← (show Rd (JV × Option JV × Option JV × Option JV × List JV) from do
    let sv ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "value"))
    let opt := fun (k : String) => match elj.getObjVal? k with
      | .ok x => do pure (some (← JV.ofJson x))
      | .error _ => pure none
    let dv ← opt "defaultValue"
    let dc ← opt "defaultChecked"
    let va ← opt "value"
    let opts ← match elj.getObjValAs? (Array Json) "options" with
      | .ok xs => xs.toList.mapM JV.ofJson
      | .error _ => pure []
    pure (sv, dv, dc, va, opts)).run 1
  let isUndef : JV → Bool := fun v => match v with | .undef => true | _ => false
  let o := serverBinding oracle isUndef name sv ⟨tag, ty, dv, dc, va, multiple, opts⟩
  return Json.mkObj [
    ("attrs", Json.arr (o.attrs.map (fun p => Json.arr #[Json.str p.1, Json.str p.2])).toArray),
    ("content", match o.content with
      | some (c, esc) => Json.mkObj [("text", Json.str c), ("escaped", Json.bool esc)]
      | none => Json.null),
    ("selected", Json.arr (o.selected.map (fun n => Json.num (JsonNumber.fromNat n))).toArray)]

/-- The family `scroll` (svelte-window.bind.scroll-write). -/
def runScroll (j : Json) : Except String Json := do
  let busy ← j.getObjValAs? Nat "busy"
  let pos ← j.getObjValAs? Nat "pos"
  let t0 ← j.getObjValAs? Nat "t0"
  let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s => do
    let t ← s.getObjValAs? Nat "t"
    match s.getObjValAs? Nat "scroll", s.getObjVal? "assign" with
    | .ok p, _ => pure (ScrollStep.scroll p t)
    | _, .ok a => pure (ScrollStep.assign a.getNat?.toOption t)
    | _, _ => throw s!"not a step: {s.compress}"
  let st := steps.foldl (scrollStep busy) (scrollSetup busy pos t0)
  return Json.mkObj [("scrolls", Json.arr (st.scrolls.map (fun n => Json.num (JsonNumber.fromNat n))).toArray),
    ("bound", match st.bound with | some n => Json.num (JsonNumber.fromNat n) | none => Json.null)]

/-- A node of the family `ws` from its JSON form (sec-cleanfragmentnodes). -/
def wnodeOfJson (j : Json) : Except String Markup.WNode :=
  match j.getStr?, j.getObjValAs? String "text", j.getObjValAs? Nat "other" with
  | .ok "expr", _, _ => pure .expr
  | .ok "comment", _, _ => pure .comment
  | .ok "hidden", _, _ => pure .hidden
  | _, .ok s, _ => pure (.text s.toList)
  | _, _, .ok k => pure (.other k)
  | _, _, _ => throw s!"not a node: {j.compress}"

/-- A node of the family `ws` as JSON. -/
def wnodeJson : Markup.WNode → Json
  | .text s => Json.mkObj [("text", Json.str (String.ofList s))]
  | .expr => Json.str "expr"
  | .other k => Json.mkObj [("other", Json.num (JsonNumber.fromNat k))]
  | .comment => Json.str "comment"
  | .hidden => Json.str "hidden"

/-- The family `ws` (sec-cleanfragmentnodes). -/
def runWs (j : Json) : Except String Json := do
  let c ← j.getObjVal? "ctx"
  let ctx : Markup.WCtx := ⟨← c.getObjValAs? Bool "preserved", ← c.getObjValAs? Bool "preserveComments",
    ← c.getObjValAs? Bool "removable", ← c.getObjValAs? Bool "parentPre"⟩
  let ns ← (← j.getObjValAs? (Array Json) "nodes").toList.mapM wnodeOfJson
  return Json.arr ((Markup.clean ctx ns).map wnodeJson).toArray

/-- A namespace as JSON. -/
def nsJson : Markup.Ns → Json
  | .html => "html"
  | .svg => "svg"
  | .mathml => "mathml"

/-- A namespace from its JSON form. -/
def nsOfJson (j : Json) : Except String Markup.Ns := do
  match ← j.getStr? with
  | "html" => pure .html
  | "svg" => pure .svg
  | "mathml" => pure .mathml
  | n => throw s!"unknown namespace {n}"

/-- A leaf of a block from its JSON form (sec-inferfragmentnamespace step 2.b). -/
def leafOfJson (j : Json) : Except String Markup.Leaf :=
  match j.getObjValAs? String "elem", j.getObjValAs? String "text" with
  | .ok n, _ => pure (.elem (Markup.clsOfName n))
  | _, .ok s => pure (.text s.toList)
  | _, _ => pure .other

/-- A node of the family `ns` from its JSON form. -/
def nnodeOfJson (j : Json) : Except String Markup.NNode :=
  match j.getObjValAs? String "elem", j.getObjValAs? (Array Json) "block", j.getObjValAs? String "text" with
  | .ok n, _, _ => pure (.elem n (Markup.clsOfName n))
  | _, .ok ls, _ => do pure (.block (← ls.toList.mapM leafOfJson))
  | _, _, .ok s => pure (.text s.toList)
  | _, _, _ => pure .other

/-- The family `ns` (sec-inferfragmentnamespace, sec-elementnamespace). -/
def runNs (j : Json) : Except String Json := do
  let inh ← nsOfJson (← j.getObjVal? "inherited")
  let pj ← j.getObjVal? "parent"
  let parent ← match pj.getStr?, pj.getObjValAs? String "regular" with
    | .ok "root", _ => pure Markup.Parent.rootLike
    | .ok "block", _ => pure Markup.Parent.block
    | _, .ok n => pure (Markup.Parent.regular n (Markup.clsOfName n))
    | _, _ => throw s!"not a parent: {pj.compress}"
  let nodes ← (← j.getObjValAs? (Array Json) "nodes").toList.mapM nnodeOfJson
  let fns := Markup.inferNs inh parent nodes
  let encl ← j.getObjValAs? Bool "encl"
  let els ← j.getObjValAs? (Array String) "elements"
  return Json.mkObj [("ns", nsJson fns),
    ("elements", Json.arr (els.map (fun n => nsJson (Markup.elementNs n fns encl))))]

/-- The executable: dispatches on `family` (sec-annex-d-render-bindings-events-ext). -/
def run (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "family" with
  | "xdispatch" => runXDispatch j
  | "ro" => runRO j
  | "selmulti" => runSelMulti j
  | "reset" => runReset j
  | "resync" => runResync j
  | "hgroup" => runHGroup j
  | "server" => runServer j
  | "scroll" => runScroll j
  | "ws" => runWs j
  | "ns" => runNs j
  | f => throw s!"unknown family {f}"

/-- The subcommand `bind-events-ext` of `svelte-model` (sec-annex-d-core-executable): one input,
    or an array of inputs. -/
def bindEventsExtCommand : SvelteCore.Command where
  name := "bind-events-ext"
  summary := "extended bindings and events: stopImmediatePropagation, exceptions, read-only and media bindings, select multiple, form reset, resynchronisation, group hydration, server output (Annex D.6)"
  run := fun j => match j with
    | .arr xs => (xs.toList.mapM run).map (fun l => Json.arr l.toArray)
    | j => run j

/-! ## Checks of the executable -/

/-- A path for the checks: a target with a delegated handler, a section with a managed listener,
    an element with a delegated handler, the mount target (a delegation root), `body`, `document` (a global delegation root) and
    `window`. -/
def checkPath : List (DNode String) :=
  [⟨[], [("click", "button")], false, false⟩,
   ⟨[.managed "click" false "section"], [], false, false⟩,
   ⟨[], [("click", "div")], false, false⟩,
   ⟨[.root "click"], [], false, false⟩,
   ⟨[], [], false, false⟩,
   ⟨[.root "click"], [], false, true⟩,
   ⟨[], [], false, true⟩]

/-- A throwing delegated handler walked by a managed listener skips that listener's handler
    (step 1.a of AddManagedListener); the exception is reported once (event.delegate.errors). -/
example : (xDispatch ⟨⟨checkPath, "click", fun _ => false⟩, fun _ => false, fun h => h == "button"⟩ true).base.log.map (·.h) =
    ["button", "div"] := by decide

/-- A delegated handler that calls `stopImmediatePropagation()` ends the dispatch. -/
example : (xDispatch ⟨⟨checkPath, "click", fun _ => false⟩, fun h => h == "button", fun _ => false⟩ true).base.log.map (·.h) =
    ["button"] := by decide

/-- Without exceptions and stops, every handler runs once in path order. -/
example : (xDispatch ⟨⟨checkPath, "click", fun _ => false⟩, fun _ => false, fun _ => false⟩ true).base.log.map (·.h) =
    ["button", "section", "div"] := by decide

end SvelteRender.BindEventsExt.Cmd
