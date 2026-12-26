/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: the subcommand `transition-reversal` of `svelte-model`
  (sec-annex-d-core-executable), which runs the machine of `Pkg13Transitions05.lean` over the rationals.

  Input: that of `transition-styles`.
  Output: that of `transition-styles` with
    "elements": [[[label, instance, removing], ...], ...]   for `mount` and each step, the elements that are in the document in order, with a
                                   number that identifies the element, and whether one of its transitions is in a unit that is being removed
                                   (`Removing`).
-/
import SvelteRender.Pkg13Transitions06Command

namespace SvelteRender.Pkg13Transitions07

open Lean
open SvelteRender.MotionU (tOfL)
open SvelteRender.MotionU.Cmd (getNode getWrites getFn label)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (itsL)

/-- The managers of the units that are being removed (`Removing`). -/
def removingOf (S : St Rat) : List Nat := (itsL S.u.tree).flatMap (fun it => match it with
  | .lv kids => tOfL S.u true kids
  | .node .. => [])

/-- The elements in the document. -/
def elementsJ (S : St Rat) : Json :=
  let rs := removingOf S
  Json.arr ((itsL S.u.tree).filterMap (fun it => match it with
    | .node iid ms => some (Json.arr #[Json.str (label S.u iid), toJson iid, Json.bool (ms.any rs.contains)])
    | .lv _ => none)).toArray

/-- The output of `transition-reversal` for one input. -/
def runReversal (j : Json) : Except String Json := do
  let out ← Pkg13Transitions06.runStyles j
  let arr {α : Type} (k : String) (f : Json → Except String α) : Except String (List α) :=
    match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM f
    | .error _ => pure []
  let C : Ctx Rat := {
    prog := ← arr "prog" (getNode 64)
    raws := ← arr "raws" Pkg13Transitions03.getRaw
    fns := ← arr "fns" getFn
    kf := fun _ => 1 }
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let mut S := mount C env true
  let mut els := #[elementsJ S]
  for st in (← arr "steps" pure) do
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      S := flush C S (← getWrites a)
    else
      S := frame C S (← SvelteStdlib.Cmd.getRat (← st.getObjVal? "frame"))
    els := els.push (elementsJ S)
  return out.setObjVal! "elements" (Json.arr els)

/-- The subcommand `transition-reversal` (sec-annex-d-core-executable). -/
def reversalCommand : SvelteCore.Command where
  name := "transition-reversal"
  summary := "the elements of a template with transitions after each step on a fake clock, which of them are being removed, " ++
    "with the output of transition-styles (input: that of transition-styles, or an array)"
  run j := match j with
    | .arr xs => do return Json.arr (← xs.toList.mapM runReversal).toArray
    | _ => runReversal j

end SvelteRender.Pkg13Transitions07
