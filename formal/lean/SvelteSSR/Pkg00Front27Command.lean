/-
  Annex D.7 (SvelteSSR), work package 00-front-27: the command `whole-joined` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: { "app": app, "ops": [op, ...] }, in the JSON form that Lean derives from `AppZ` and `OpZ`; a field of the event in an expression
  of a handler is { "fld": field }. Output:
  * "server": { "body", "head" }, the two strings of `render` without comments, or { "threw": value } if `render` throws;
  * "client" and "hydrate": for `mount` (or `hydrate` on the output of `render`) and then each operation what the command `whole-dom`
    gives for a step, and "halt" if the operation ended with an exception that no boundary handled ({ "threw": value }) or at the bound
    ("depth"). There is no "hydrate" if `render` throws, or if "readBack" is false: then the HTML parser does not read the output of
    `render` back (`ReadBackZ`);
  * "agree": for each `flush` operation after which neither run has ended, whether the hydrated and the mounted component have the same values
    (`agree`, the hypothesis of `hydrate_agrees_z`);
  * "noops" and "hydrateNoops": the number of warnings `svelte_boundary_reset_noop`.
-/
import SvelteSSR.Pkg00Front25Command
import SvelteSSR.Pkg00Front26Command
import SvelteSSR.Pkg00Front27Same

namespace SvelteSSR.Pkg00Front27.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front19.Cmd SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25.Cmd

deriving instance FromJson for Fx
deriving instance FromJson for StmtZ

/-- The JSON form of a statement, with its constructor. -/
@[instance_reducible] def stmtJ : FromJson StmtZ := inferInstance

/-- A statement of a script: one of package 00-front-11 is written without the constructor `old`. -/
instance : FromJson StmtZ where
  fromJson? j := match fromJson? (α := Stmt) j with
    | .ok s => .ok (.old s)
    | .error _ => stmtJ.fromJson? j

deriving instance FromJson for Yz

/-- The field `fuel` can be left out. -/
instance : FromJson AppZ where
  fromJson? j := do pure ⟨← j.getObjValAs? _ "props", ← j.getObjValAs? _ "script", ← j.getObjValAs? _ "body",
    (j.getObjValAs? Nat "fuel").toOption.getD 0⟩

deriving instance FromJson for OpZ

/-- The steps that the user sees. -/
def stepsZ (tr : List StepZ) : Json :=
  .arr (tr.map fun s => (Pkg00Front25.Cmd.steps [s.s]).getArrVal? 0 |>.toOption.getD .null |>.mergeObj
    (Json.mkObj (Pkg00Front26.Cmd.halt s.halt))).toArray

/-- After each `flush`, whether the two runs have the same values, as long as both go on. -/
def agrees (thr : Bool) (p : AppZ) : List OpZ → StZ → StZ → List Bool
  | [], _, _ => []
  | o :: os, z, y =>
    let z' := (opZ o z).1
    let y' := (opZ o y).1
    if z'.w.halt.isSome || y'.w.halt.isSome || z'.w.dead then [] else
    let rest := agrees thr p os z' y'
    match o with
    | .flush _ => agree thr p z'.w.S y'.w.S :: rest
    | _ => rest

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let a ← j.getObjVal? "app"
  let p ← fromJson? (α := AppZ) a
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpZ)
  let thr := (a.compress.splitOn "\"throw\"").length > 1
  let M := SvelteSSR.Cmd.modelMarkers
  let c := runZ false thr p ops
  let out := [("client", stepsZ c.2), ("noops", .num c.1.noops)]
  match renderZ M thr p with
  | .error v => pure <| Json.mkObj (("server", Json.mkObj [("threw", val v)]) :: out)
  | .ok s =>
    let out := ("server", Json.mkObj [("body", Pkg00Front23.Cmd.html (parseHtml s.1)), ("head", Pkg00Front23.Cmd.html (parseHtml s.2))]) :: out
    if decide (ReadBackZ M thr p) then match runHydrateZ M thr p s.1 s.2 ops with
      | none => throw "hydration does not match the server output"
      | some h => pure <| Json.mkObj (out ++ [("readBack", .bool true),
        ("agree", .arr ((agrees thr p ops (startZ (p.mount true thr)).1 (startZ (p.mount false thr)).1).map Json.bool).toArray), ("hydrate", stepsZ h.2), ("hydrateNoops", .num h.1.noops)])
    else pure <| Json.mkObj (out ++ [("readBack", .bool false)])

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-joined", "a whole component of the joined language: bindings, events, titles, await blocks, exceptions and boundaries, on the client, on the server and hydrated", run⟩

end SvelteSSR.Pkg00Front27.Cmd
