/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-02": the subcommand
  `elements-pkg-22-custom-renderers-02` of `svelte-model`
  (tools/lean-packages/22-custom-renderers-02.js).

  Modes:

  * `check`: the fields of the input of `check-unified` (without `renderer`, which follows from the
    compile options). Output: `checkUnifiedFull` of the component and of the component as a DOM
    component (`asDom`), whether it has only allowed constructs (`allowedB`), and what the compiler
    does with its styles (`cssOut`). The input that the functions get is `mkInput`, for which the
    hypothesis `Input` of the theorems holds (`mkInput_input`).
  * `mount`: a project as in `elements-pkg-22-custom-renderers-01`, where a file with `"style": true`
    has a `<style>` element. Output: the instances of the mount (`mountCompL`), the components with a
    style element in the document (`stylesAfter`) and the components whose CSS is returned.
  * `textarea`: a component and the values of its state for each step. Output: the children of the
    target after each step, on the node store (`execRefX` of `runProg`, as in `textarea_store`).
-/
import SvelteElements.Pkg22CustomRenderers02Css
import SvelteElements.Pkg22CustomRenderers02Textarea
import SvelteElements.Pkg22CustomRenderers01Command
import SvelteElements.Pkg18SsrHydration06DocCommand
import SvelteStatic.UnifiedCommand

namespace SvelteElements.Pkg22CustomRenderers02.Cmd

open Lean SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es SvelteStatic.A11y
open SvelteElements.Pkg22CustomRenderers01

/-! ## The mode `check` -/

/-- The input of the unified check whose compile options are `experimental` with `customRenderer` and
    `async`, `filename` and `base`. -/
def mkInput (u : UInput) (base : List OptProp) (async : OptValue) (o : ROpt) (filename : String) :
    UInput :=
  { u with compileOptions := compileOptions base async o filename
           renderer := a11yOption (o.at filename) }

/-- The hypothesis `Input` of the theorems holds for every input that the command builds. -/
theorem mkInput_input (u : UInput) (base : List OptProp) (async : OptValue) (o : ROpt)
    (filename : String) : Input (mkInput u base async o filename) base async o filename := ⟨rfl, rfl⟩

/-- `AllowedComponent` as a Boolean: every node of every visited fragment is allowed, and there is no
    `css` attribute. -/
def allowedB (u : UInput) (c : Component) : Bool :=
  (optAttr c "css").isNone &&
    (fragVisits (uSt u.groups u.syntax u.static) c).all fun v => v.nodes.all allowedNode

theorem allowedB_iff (u : UInput) (c : Component) : allowedB u c = true ↔ AllowedComponent c := by
  unfold allowedB
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun n hn => ?_⟩
    obtain ⟨v, hv, hn⟩ := (occurs_iff_visits (uSt u.groups u.syntax u.static) c n).mpr hn
    exact h2 v hv n hn
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun v hv n hn =>
      h2 n ((occurs_iff_visits (uSt u.groups u.syntax u.static) c n).mp ⟨v, hv, hn⟩)⟩

/-- The parts of a compile options object: `base`, `async`, the renderer option and `filename`. A
    function option is given with its result for this component. -/
def splitOptions (co : OptValue) : Except String (List OptProp × OptValue × ROpt × String) := do
  let .object ps := co | throw "the compile options are not an object"
  let .string filename := co.get "filename" | throw "no filename"
  let ex := co.get "experimental"
  match ex with
  | .undefined => pure ()
  | .object qs => if qs.any fun q => q.key != "customRenderer" && q.key != "async" then
      throw "unknown experimental option"
  | _ => throw "experimental is not an object"
  return (ps.filter fun p => p.key != "filename" && p.key != "experimental", ex.get "async",
    .value (ex.get "customRenderer"), filename)

def diagsJson (ds : List UDiag) : Json := Json.arr (ds.map UDiag.toJson).toArray

/-- The `check` mode. -/
def runCheck (j : Json) : Except String Json := do
  let i : CheckInput ← fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok .null | .error _ => pure {}
    | .ok v => fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok .null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let (base, async, o, filename) ← splitOptions co
  let u := mkInput ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, .unset, text, side⟩
    base async o filename
  let c := i.component
  let css := cssOut (ctxOf (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
    u.compileOptions c)
  return Json.mkObj
    [("mode", toJson (u.ctx c).mode),
     ("module", Pkg22CustomRenderers01.Cmd.moduleJson (moduleOf u o filename c)),
     ("diagnostics", diagsJson (checkUnifiedFull u c)),
     ("dom", diagsJson (checkUnifiedFull (asDom u base async filename) c)),
     ("allowed", .bool (allowedB u c)),
     ("returned", .bool css.returned.isSome), ("injected", .bool css.injected.isSome)]

/-! ## The mode `mount` -/

/-- A `<style>` element; the mode reads only whether there is one. -/
def aStyle : Style := { (default : Style) with span := ⟨0, 0⟩ }

/-- The `mount` mode. Every instance is rendered in the document 0. -/
def runMount (j : Json) : Except String Json := do
  let P0 ← Pkg22CustomRenderers01.Cmd.project j
  let styled ← (← Pkg22CustomRenderers01.Cmd.list j "files").filterMapM fun f => do
    let p ← Pkg22CustomRenderers01.Cmd.str f "path"
    return if (Pkg22CustomRenderers01.Cmd.field f "style") == some (.bool true) then
      some (Pkg22CustomRenderers01.Cmd.pathOf p) else none
  let P : Project := { P0 with files := P0.files.map fun (p, f) => match f with
    | .component c => (p, .component (if styled.contains p then { c with styles := [aStyle] } else c))
    | f => (p, f) }
  let main := Pkg22CustomRenderers01.Cmd.pathOf (← Pkg22CustomRenderers01.Cmd.str j "main")
  match mountCompL P 200 .dom main with
  | .error _ => throw "the mount failed"
  | .ok (hs, ps) =>
    let st := stylesAfter P (fun _ => .document 0) [] ps
    let comps := P.files.filterMap fun (p, f) => match f with | .component c => some (p, c) | _ => none
    let names (f : Path → Component → Bool) : Json :=
      toJson ((comps.filter fun (p, c) => f p c).map fun (p, _) => fileName p)
    return Json.mkObj [("html", .str (Pkg22CustomRenderers01.Cmd.showL hs)),
      ("instances", toJson (ps.map fileName)),
      ("styles", names fun p _ => st.contains (SvelteStyle.appendTarget (.document 0), compId P p)),
      ("count", toJson st.length),
      ("returned", names fun p c => (cssOutAt P p c).returned.isSome)]

/-! ## The mode `textarea` -/

open SvelteRender SvelteElements.Ext SvelteElements.Ext.Blk in
/-- The `textarea` mode: `vars` are the values of the state of each step, the first for the mount. -/
def runTextarea (j : Json) : Except String Json := do
  let c : Component ← j.getObjValAs? Component "component"
  let steps ← j.getObjValAs? (List (List (String × String))) "steps"
  let (ns, _) ← (Unify.lowerComponent [] Tiny.renderCall c.fragment).run {}
  let P : SvelteRender.Prog := { snippets := [], comps := [] }
  let scOf (s : List (String × String)) : Scope Tiny.TV := s.map fun (k, v) => (k, .val (.str v))
  let s0 :: rest := steps | throw "no steps"
  let first ← match SvelteRender.mount P Tiny.ctx 0 64 [] (scOf s0) ns with
    | .ok is => pure is
    | _ => throw "mount"
  let target : XRef String :=
    (fun n => if n = 0 then some ⟨.element "root" [], [], none⟩ else none, [])
  let view (ups : List (List (SvelteRender.Inst Tiny.TV))) : Except String Json :=
    let ups := ups.map iOfInstL
    match execRefX (E := Empty) (runProg 0 (iOfInstL first) ups 1 fun _ => .done) target 1
        (List.replicate (evRun (iOfInstL first) ups 1) .ok) with
    | some (B, _, none, _) => match B.1.view 200 0 with
      | some (.elem _ _ cs) =>
        .ok (Json.arr (cs.map Pkg18SsrHydration06Doc.Cmd.treeJ).toArray)
      | _ => .error "no view"
    | _ => .error "the program did not complete"
  let mut cur := first
  let mut ups : List (List (SvelteRender.Inst Tiny.TV)) := []
  let mut out := [← view []]
  for s in rest do
    match SvelteRender.update P Tiny.ctx (ups.length + 1) 64 [] (scOf s) ns cur with
    | .ok is => cur := is
    | _ => throw "update"
    ups := ups ++ [cur]
    out := out ++ [← view ups]
  return Json.arr out.toArray

/-- The subcommand `elements-pkg-22-custom-renderers-02` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-02"
  summary := "static semantics, styles and textarea elements of custom renderer components (modes check, mount, textarea; SvelteElements/Pkg22CustomRenderers02*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch fun j => match j.getObjVal? "mode" with
    | .ok (.str "check") => runCheck j
    | .ok (.str "mount") => runMount j
    | .ok (.str "textarea") => runTextarea j
    | _ => .error "expected mode check, mount or textarea"

end SvelteElements.Pkg22CustomRenderers02.Cmd
