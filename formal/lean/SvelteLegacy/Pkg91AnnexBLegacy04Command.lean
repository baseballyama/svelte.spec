/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): the subcommand `legacy-state` of
  `svelte-model` (sec-annex-d-core-executable). It runs `Cfg.mount` and `Cfg.step`, on which the
  theorems of `Pkg91AnnexBLegacy04Reqs` are stated.

  Input: { "comp": Comp, "steps": [Event, ...] }.
  Output: { "error": code } when OrderReactiveStatements reports a cycle, and otherwise
  { "state": [name, ...], "reactive": [name, ...], "marked": bool,
    "phases": [{ "ok", "logs", "shown", "ran", "callbacks" }, ...] }
  with one phase for the instantiation and one for each event: whether nothing threw, the runs of
  the statements `$: console.log(i, e)` as [i, value], the values of the texts and of the tags
  of `svelte:element` in document order, the positions in the template of those that were
  evaluated in the phase, and whether the `beforeUpdate` and `afterUpdate` callbacks ran.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy04
import SvelteLegacy.Pkg91AnnexBLegacy05Command

namespace SvelteLegacy.Pkg91AnnexBLegacy04

open Lean (Json FromJson ToJson toJson)
open Pkg91AnnexBLegacy05 (Val Heap DKind VV)

deriving instance FromJson for Expr
deriving instance FromJson for Method
deriving instance FromJson for Op
deriving instance FromJson for FnBody
deriving instance FromJson for Fn
deriving instance FromJson for Decl
deriving instance FromJson for Stmt
deriving instance FromJson for Tpl
deriving instance FromJson for Comp
deriving instance FromJson for Event

/-- The input of `legacy-state`. -/
structure Input where
  comp : Comp
  steps : List Event
deriving FromJson

/-- The texts and tags of a DOM in document order, each with its position in the template and the
    indices of the iterations around it. -/
def leaves : Tpl → List Nat → List Nat → Dom → List ((List Nat × List Nat) × Leaf)
  | .text _ nx, pos, is, .leaf l nd | .elem _ nx, pos, is, .leaf l nd =>
    ((pos, is), l) :: leaves nx (Pkg91AnnexBLegacy05.bump pos) is nd
  | .button _ nx, pos, is, .btn nd => leaves nx (Pkg91AnnexBLegacy05.bump pos) is nd
  | .select _ _ b nx, pos, is, .sel bd nd =>
    leaves b (0 :: pos) is bd ++ leaves nx (Pkg91AnnexBLegacy05.bump pos) is nd
  | .each _ _ b nx, pos, is, .each _ its nd =>
    (its.zipIdx.flatMap fun ((_, d), i) => leaves b (0 :: pos) (i :: is) d) ++
      leaves nx (Pkg91AnnexBLegacy05.bump pos) is nd
  | _, _, _, _ => []

/-- One phase of the output. -/
def Cfg.phase (g : Cfg) (m0 : Option MState) (m : MState) : Json :=
  let n0 := (m0.map (·.rs.trace.length)).getD 0
  let old := (m0.map fun m => leaves g.c.tpl [0] [] m.dom).getD []
  let new := leaves g.c.tpl [0] [] m.dom
  Json.mkObj [
    ("ok", toJson m.ok),
    ("logs", Json.arr ((m.rs.trace.drop n0).filterMap fun (r, env) => match g.c.stmts[r.id]? with
      | some (.log e) =>
        some (Json.arr #[toJson r.id, ((g.eval ⟨env, m.heap⟩ [] e).1.getD .undef).json])
      | _ => none).toArray),
    ("shown", Json.arr (new.map fun x => (x.2.v.getD .undef).json).toArray),
    ("ran", toJson ((new.filter fun x => match old.find? (·.1 == x.1) with
      | some y => y.2.runs != x.2.runs
      | none => true).map (·.1.1))),
    ("callbacks", toJson ((m0.map (·.cb.runs)).getD 0 != m.cb.runs))]

/-- `svelte-model legacy-state`. -/
def runLegacyState (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String Input)
  let c := inp.comp
  match orderReactiveStatements c.rstmts with
  | .error e => pure (Json.mkObj [("error", Json.str e)])
  | .ok _ =>
    let g : Cfg := { c }
    let m0 := g.mount
    let (_, phases) := inp.steps.foldl (fun (acc : MState × List Json) ev =>
      let m := g.step acc.1 ev
      (m, acc.2 ++ [g.phase (some acc.1) m])) (m0, [g.phase none m0])
    pure <| Json.mkObj [
      ("state", toJson (c.names.filter (isLegacyState c))),
      ("reactive", toJson (c.names.filter c.reactive)),
      ("marked", toJson c.marked),
      ("phases", Json.arr phases.toArray)]

/-- The subcommand `legacy-state`. -/
def legacyState : SvelteCore.Command :=
  { name := "legacy-state",
    summary := "IsLegacyState, mutations, and the dependencies of template expressions in a legacy component (sec-legacy-state, sec-legacy-template-expressions)",
    run := runLegacyState }

end SvelteLegacy.Pkg91AnnexBLegacy04
