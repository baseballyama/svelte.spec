/-
  Annex D.12 (SvelteElements), package "00-front-07": the subcommand `pkg-00-front-07` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: one object, or an array of objects, in the form of `check-unified` (a component), with an
  optional field `clicks` (the numbers of the buttons to click, in order); or, when it has the field
  `roots`, in the form of `check-module-unified` (a Svelte module). Output for a component:
  `{"mode", "accepted", "diagnostics", "firstAwait", "ready", "run"}`: the result of `compile`,
  whether the inputs of mode determination fit together (`Ready`), and `run`: `null`, or the values
  that the DOM of `program` shows after `mount` and after each click. Output for a module:
  `{"accepted", "diagnostics"}`.
-/
import SvelteElements.Pkg00Front07LegacyMode
import SvelteStatic.Pkg08Async01Command

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteLegacy.Pkg91AnnexBLegacy04 (Cfg MState Event)
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val)

/-- The text of a value in an expression tag (sec-expression-tag): `undefined` is the empty text. -/
def showVal : Option Val → Lean.Json
  | some (.num n) => Lean.Json.str (toString n)
  | some (.str s) => Lean.Json.str s
  | some .undef => Lean.Json.str ""
  | _ => Lean.Json.null

/-- The states after `mount` and after each click. -/
def statesOf (g : Cfg) : MState → List Nat → List MState
  | m, [] => [m]
  | m, i :: is => m :: statesOf g (g.step m (.click i)) is

/-- What the DOM of the program shows after `mount` and after each click; `none` when there is no
    program or an evaluation throws. -/
def runOf (u : UInput) (c : Component) (clicks : List Nat) : Option (List Lean.Json) :=
  (program u c).bind fun g =>
    let ms := statesOf g g.mount clicks
    if ms.all (·.ok) then
      some (ms.map fun m => Lean.Json.arr ((shown m.dom).map showVal).toArray)
    else none

/-- `compile` for one component. -/
def runComponent (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← Pkg08Async01.readComponent j
  let clicks : List Nat ← fieldD j "clicks" []
  let r := compile u c
  return Lean.Json.mkObj
    [("mode", Lean.toJson r.mode),
     ("accepted", Lean.toJson r.accepted),
     ("diagnostics", Lean.Json.arr (r.diagnostics.map UDiag.toJson).toArray),
     ("firstAwait", ((Pkg08Async01.firstAwait r.diagnostics).map
       (fun d => Lean.Json.str d.code.name)).getD Lean.Json.null),
     ("ready", Lean.toJson (Pkg01SourceText01.modeInputOk u.groups u.syntax u.static c)),
     ("run", ((runOf u c clicks).map (fun l => Lean.Json.arr l.toArray)).getD Lean.Json.null)]

/-- `checkAsyncModule` for one Svelte module (conformance.profile.experimental-async.gated). -/
def runModule (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let co : OptValue ← fieldD j "compileOptions" (.object [])
  let filtered : List String ← fieldD j "filtered" []
  let ds := Pkg08Async01.checkAsyncModule m side co filtered
  return Lean.Json.mkObj
    [("accepted", Lean.toJson (ds.all fun d => d.severity != .error)),
     ("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray)]

/-- The subcommand `pkg-00-front-07` (sec-annex-d-core-executable). -/
def command : Command where
  name := "pkg-00-front-07"
  summary := "the profiles (sec-conformance-profiles): mode, diagnostics and acceptance of a component, " ++
    "and what its program shows (input: that of check-unified or check-module-unified, or an array of them)"
  run := runEach fun j => match j.getObjVal? "roots" with
    | .ok _ => runModule j
    | .error _ => runComponent j

end SvelteElements.Pkg00Front07
