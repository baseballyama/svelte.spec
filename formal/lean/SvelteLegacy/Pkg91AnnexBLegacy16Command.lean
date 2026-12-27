/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the subcommand `legacy-update-signals` of
  `svelte-model` (sec-annex-d-core-executable).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy16

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open Lean (Json FromJson ToJson toJson)
open Pkg91AnnexBLegacy13

/-- An input of `legacy-update-signals`: a program, its events, and the bound on batches. -/
structure RunIn where
  prog : Prog
  events : List Pkg91AnnexBLegacy13.Ev
  fuel : Nat := 20
deriving FromJson

/-- What an execution shows: the calls since the last output, what each template shows, and whether a
    flush did not end. -/
def outOf (p : Prog) (before after : E) (unfinished : Bool) : Json :=
  Json.mkObj [("calls", toJson ((logOf after).drop (logOf before).length)),
    ("dom", toJson ((List.range p.insts.length).map (domOf after))), ("unfinished", toJson unfinished)]

def RunIn.run (r : RunIn) : Json :=
  let p := r.prog
  let st0 := flush p r.fuel (mounted p)
  let sts := states p r.fuel st0 r.events
  let segs := ((st0 :: sts).zip sts).map fun (a, b) => outOf p a.mem.env b.mem.env (pending p b)
  Json.mkObj [("server", outOf p p.env0 (server p) false),
    ("client", Json.arr (outOf p p.env0 st0.mem.env (pending p st0) :: segs).toArray)]

/-- The subcommand `legacy-update-signals`. -/
def legacyUpdateSignals : SvelteCore.Command :=
  { name := "legacy-update-signals",
    summary := "the calls of beforeUpdate and afterUpdate callbacks for the update signals that exist when they run, with lazy deriveds of the props (sec-legacy-lifecycle-client)",
    run := fun j => do
      let rs ← (FromJson.fromJson? j : Except String (List RunIn))
      pure (Json.arr (rs.map RunIn.run).toArray) }

end SvelteLegacy.Pkg91AnnexBLegacy16
