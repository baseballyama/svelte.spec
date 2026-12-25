/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": the subcommand
  `elements-pkg-19-custom-elements-02`, which computes for a component, from its abstract syntax and
  the syntax trees of its scripts: the diagnostics (`SvelteStatic.checkAll`), whether it is a custom
  element component, the evaluation of its client module (`evalMod` on `modOf`), its props definition,
  and a program on a host of its class (`Pkg19CustomElements03.runP`). The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-02` compare the results with the reference.
-/
import SvelteStatic.Pkg06Props01Command
import SvelteElements.Pkg19CustomElements02Bool
import SvelteElements.Pkg19CustomElements02Option
import SvelteElements.Pkg19CustomElements01Command
import SvelteElements.Pkg19CustomElements03Command

namespace SvelteElements.Pkg19CustomElements02

open Lean SvelteCore SvelteStatic SvelteElements.CE SvelteElements.Concrete SvelteElements.Cmd
  SvelteElements.Pkg19CustomElements01 SvelteElements.Pkg19CustomElements01.Js
open SvelteElements.Pkg19CustomElements03 (PComp PHost TVal parsePStep runScenario lowOf proxyT observedL)

/-- The JavaScript of the executable: the code of a script has no effect and its value is undefined.
    The rest is that of `Pkg19CustomElements01.Js`. The scripts of the generated tests neither throw nor
    use `customElements`. -/
def quiet : ModOracle CV Val Js St where
  evaluate _ _ s _ := ⟨s, [], .ok (.val .undef)⟩
  call := jsOracle.call
  ofClass := jsOracle.ofClass
  toClass := jsOracle.toClass
  toClass_ofClass := jsOracle.toClass_ofClass
  openInit := jsOracle.openInit
  shadowMode := jsOracle.shadowMode
  openInit_mode := jsOracle.openInit_mode
  toBoolean := jsOracle.toBoolean
  attach := jsOracle.attach

/-- The host component of a client module (PropsDefinition with the inferred types, `Mod.comp`). -/
def hostComp (m : Mod TVal Js) (cfg : Config Js) (runes : Bool) (table : List (String × String))
    (bindable : List String) : PComp TVal :=
  { m.comp cfg with low := lowOf table, runes, bindable, proxy := proxyT }

/-- The JSON front end (sec-annex-d-elements-executable). The input is that of `check-placement`, with
    `fallbacks` (the values of the fallbacks of the props, by exposed name), `lower`, `bindable`,
    `steps` and `observe` as for `elements-pkg-19-custom-elements-03`. -/
def runOne (j : Json) : Except String Json := do
  let (u, c) ← Pkg06Props01.readComponent j
  let syn := Unified.uSyn u.groups u.syntax
  let st := Unified.uSt u.groups u.syntax u.static
  let y := xctx syn st u.codes u.compileOptions c
  let fbs ← pairs parseVal (arrField j "fallbacks")
  let table ← pairs (·.getStr?) (arrField j "lower")
  let bindable ← (arrField j "bindable").mapM (·.getStr?)
  let steps ← (arrField j "steps").mapM parsePStep
  let names ← (arrField j "observe").mapM (·.getStr?)
  let m : Mod Val Js := modOf y u.groups "main" false fun n => List.lookup n fbs
  let mT : Mod TVal Js := modOf y u.groups "main" false fun n => (List.lookup n fbs).map (⟨·, false⟩)
  let w0 : World CV Val St := { st := {} }
  let (w, o) := evalMod quiet w0 m
  let codes (ds : List Unified.UDiag) : Json := .arr (ds.map Unified.UDiag.toJson).toArray
  return Json.mkObj
    [("diagnostics", codes ((checkAll syn st u.codes u.compileOptions u.filtered c).map Unified.UDiag.ofX)),
     ("unified", codes (Unified.checkUnifiedFull u c)),
     ("customElement", y.isCustomElement),
     ("threw", exnJson o.threw), ("element", o.element.isSome),
     ("registry", .arr (w.registry.map fun (t, k) =>
        Json.arr #[.str t, o.element.bind quiet.toClass == some k]).toArray),
     ("host", match mT.config with
      | none => .null
      | some cfg =>
        let P := hostComp mT cfg y.x.runes table bindable
        Json.mkObj
          [("definition", .arr (P.defs.map defJson).toArray), ("declared", toJson P.declared),
           ("observedAttributes", toJson (observedL P.low P.defs)),
           ("steps", .arr (runScenario P names PHost.new steps).toArray)])]

/-- The subcommand `elements-pkg-19-custom-elements-02` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-02"
  summary := "custom element components from their syntax: the compile option and attribute, null, slots, inferred Boolean types (SvelteElements/Pkg19CustomElements02.lean), sec-annex-d-elements"
  run := fun j => match j with
    | .arr js => return .arr (← js.mapM runOne)
    | j => runOne j

/-- The host of the executable has the props definition and the props of the client module: the
    hypothesis `hP` of `inferred_change` and `inferred_connect` (ce.compile.boolean-inference). -/
theorem hostComp_comp (m : Mod TVal Js) (cfg : Config Js) (runes : Bool)
    (table : List (String × String)) (bindable : List String) :
    (hostComp m cfg runes table bindable).toComp = m.comp cfg := rfl

end SvelteElements.Pkg19CustomElements02
