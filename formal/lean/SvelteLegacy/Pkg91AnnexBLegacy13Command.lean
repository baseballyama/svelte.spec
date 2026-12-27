/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): the subcommands `legacy-update-callbacks` and
  `legacy-dynamic-elements` of `svelte-model` (sec-annex-d-core-executable).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy13Prog
import SvelteLegacy.Pkg91AnnexBLegacy13Dyn

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open Lean (Json FromJson ToJson toJson)
open Pkg91AnnexBLegacy07 (Val)

/-- An input of `legacy-update-callbacks`: a program, its events, and the bound on batches. -/
structure RunIn where
  prog : Prog
  events : List Ev
  fuel : Nat := 20
deriving FromJson

/-- What an execution shows: the calls since the last output, what each template shows, and whether a
    flush did not end. -/
def outOf (p : Prog) (before after : E) (unfinished : Bool) : Json :=
  Json.mkObj [("calls", toJson ((logOf after).drop (logOf before).length)),
    ("dom", toJson ((List.range p.insts.length).map (domOf after))), ("unfinished", toJson unfinished)]

def RunIn.run (r : RunIn) : Json :=
  let p := r.prog
  let st0 := p.flush r.fuel p.mounted
  let sts := states p r.fuel st0 r.events
  let segs := ((st0 :: sts).zip sts).map fun (a, b) => outOf p a.env b.env (pending (sysOf p) b)
  Json.mkObj [("server", outOf p p.env0 p.server false),
    ("client", Json.arr (outOf p p.env0 st0.env (pending (sysOf p) st0) :: segs).toArray)]

/-- The subcommand `legacy-update-callbacks`. -/
def legacyUpdateCallbacks : SvelteCore.Command :=
  { name := "legacy-update-callbacks",
    summary := "the calls of beforeUpdate and afterUpdate callbacks of a tree of legacy components, and what the templates show (sec-legacy-lifecycle)",
    run := fun j => do
      let rs ← (FromJson.fromJson? j : Except String (List RunIn))
      pure (Json.arr (rs.map RunIn.run).toArray) }

namespace Dyn

/-- An input of `legacy-dynamic-elements`: the components, the assignments, and the bound on nested
    instances. -/
structure RunIn where
  mods : Mods
  events : List Ev
  fuel : Nat := 20
deriving FromJson

/-- The HTML of a running program, or null if an instantiation failed. -/
def htmlOut : Option Root → Json
  | some r => toJson (Root.html r)
  | none => Json.null

/-- The HTML after each event. -/
def outs (mods : Mods) (f : Nat) : Option Root → List Ev → List Json
  | _, [] => []
  | r, ev :: evs => let r' := r.bind (step mods f · ev); htmlOut r' :: outs mods f r' evs

def RunIn.run (i : RunIn) : Json :=
  let r := mount i.mods i.fuel
  Json.mkObj [("server", toJson (ssr i.mods i.fuel)),
    ("client", Json.arr (htmlOut r :: outs i.mods i.fuel r i.events).toArray)]

end Dyn

/-- The subcommand `legacy-dynamic-elements`. -/
def legacyDynamicElements : SvelteCore.Command :=
  { name := "legacy-dynamic-elements",
    summary := "the instances that component elements, svelte:component and svelte:self show after assignments, and on the server (sec-legacy-dynamic-components)",
    run := fun j => do
      let rs ← (FromJson.fromJson? j : Except String (List Dyn.RunIn))
      pure (Json.arr (rs.map Dyn.RunIn.run).toArray) }

end SvelteLegacy.Pkg91AnnexBLegacy13
