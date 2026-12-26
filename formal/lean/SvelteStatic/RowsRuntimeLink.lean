/-
  Annex D.5 (SvelteStatic), Annex C: which models of the runtime codes the commands of
  `svelte-model` execute (sec-annex-d-core-executable, sec-diagnostics-catalogue).

  A model of a runtime code is connected to the machines when a command of `svelte-model` executes
  it, so that the generated tests of Annex D can exercise it. `commandClosure` computes the
  constants of the libraries that the commands use, transitively: it starts from every definition
  whose type is `SvelteCore.Command` or `List SvelteCore.Command` (the commands and the lists of
  commands of each library, which `Main.lean` concatenates) and follows the constants that the
  definitions use (not the proofs of theorems, and not the constants of Lean's own libraries).
  `checkLinks` checks every tie of `RowsRuntime.catalogue` that claims `connected`: its model must
  be in the closure. This module imports the libraries that `Main.lean` imports, and is imported
  by `Main.lean` only.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-rows-runtime).
-/
import SvelteSyntax
import SvelteStatic
import SvelteRender
import SvelteSSR
import SvelteAsync
import SvelteStyle
import SvelteStdlib
import SvelteLegacy
import SvelteElements
import SvelteReactivity.ValuesCommand
import SvelteReactivity.StateExtCommand
import SvelteReactivity.MachineCommand
import SvelteReactivity.MachineUnifyCommand
import SvelteReactivity.MachineSimCommand
import SvelteReactivity.Rows0507ViewCommand
import SvelteStatic.RowsRuntime

namespace SvelteStatic.RowsRuntime

open Lean

/-- Whether a constant belongs to the libraries of Annex D (its module is one of `Svelte*`), or is
    not from an imported module (sec-annex-d-core-executable). -/
def ofLibraries (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot.toString.startsWith "Svelte"
  | none => true

/-- The constants of the libraries that the commands of `svelte-model` use, transitively
    (sec-annex-d-core-executable; see the file comment). -/
def commandClosure : CoreM (Std.HashSet Name) := do
  let env ← getEnv
  let cmdTy : Expr := .const ``SvelteCore.Command []
  let listTy : Expr := mkApp (.const ``List [0]) cmdTy
  let mut todo : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if !ci.isTheorem && (ci.type == cmdTy || ci.type == listTy) then todo := todo.push n
  let mut seen : Std.HashSet Name := {}
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      if ci.isTheorem then continue
      let used := ci.type.getUsedConstants ++
        (match ci.value? with | some v => v.getUsedConstants | none => #[])
      for m in used do
        if !seen.contains m && ofLibraries env m then todo := todo.push m
  return seen

/-- The model of a tie that claims to be connected (sec-diagnostics-catalogue). -/
def Tie.connectedModel? : Tie → Option Name
  | .thm _ m _ _ true => some m
  | .defOnly k true => some k
  | _ => none

/-- Check that the model of every tie that claims `connected` is executed by a command
    (sec-annex-d-core-executable, sec-diagnostics-catalogue), and list the codes whose models are
    connected. -/
def checkLinks : CoreM String := do
  let s ← commandClosure
  let mut errs : Array String := #[]
  let mut ok : Array String := #[]
  for e in catalogue do
    if let some m := e.tie.connectedModel? then
      if s.contains m then ok := ok.push e.code
      else errs := errs.push s!"{e.code}: {m} is not executed by a command"
  if !errs.isEmpty then throwError (String.intercalate "\n" errs.toList)
  return s!"{ok.size} codes with a connected model: " ++ String.intercalate ", " ok.toList

/-- info: "11 codes with a connected model: each_key_duplicate, effect_update_depth_exceeded, get_abort_signal_after_await, get_abort_signal_outside_reaction, state_descriptors_fixed, state_prototype_fixed, state_unsafe_mutation, legacy_recursive_reactive_block, select_multiple_invalid_value, experimental_async_required, state_snapshot_uncloneable" -/
#guard_msgs in #eval checkLinks

end SvelteStatic.RowsRuntime
