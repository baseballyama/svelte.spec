/-
  Annex D.7 (SvelteSSR), work package 00-front-34: the command `hydrate-joined` of `svelte-model` (conformance.profile.hydration, conformance.runtime.client).

  It takes a component of the joined language and operations, as `read-joined`, and gives `client` (`mount`, then the operations), `server` (the two strings of `render`, read by the
  HTML parser, or the exception), `reads` (`AppZ.reads`), `same` (`BackZ`), `free` and `alike` (the conditions of `hydrate_is_mount_source` and `hydrate_is_mount`), and `hydrate`:
  `hydrate` on the two strings, then the operations (`runH`).
-/
import SvelteSSR.Pkg00Front31Command
import SvelteSSR.Pkg00Front34Start

namespace SvelteSSR.Pkg00Front34.Cmd

open Lean SvelteSSR SvelteRender
open SvelteSSR.Pkg00Front27 (AppZ OpZ runZ renderZ)
open SvelteSSR.Pkg00Front28 (parseBody parseHead)
open SvelteSSR.Pkg00Front31 (BackZ)

/-- Run a component of the joined language with `mount` and with `render` and `hydrate`. -/
def run (j : Json) : Except String Json := do
  let a ← j.getObjVal? "app"
  let p := (← fromJson? (α := AppZ) a).out
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpZ)
  let thr := (a.compress.splitOn "\"throw\"").length > 1
  let M := SvelteSSR.Cmd.modelMarkers
  let c := runZ false thr p ops
  let out := [("client", Pkg00Front27.Cmd.stepsZ c.2), ("noops", .num c.1.noops), ("reads", .bool (p.reads thr)), ("free", .bool (p.free thr)), ("alike", .bool (p.alike thr))]
  match renderZ M thr p with
  | .error v => pure <| Json.mkObj (("server", Json.mkObj [("threw", Pkg00Front11.Cmd.val v)]) :: out)
  | .ok s =>
    let out := ("server", Json.mkObj [("body", Pkg00Front23.Cmd.html (parseBody s.1)), ("head", Pkg00Front23.Cmd.html (parseHead s.2))]) :: ("same", .bool (decide (BackZ M thr p))) :: out
    match runH M thr p s.1 s.2 ops with
    | none => pure <| Json.mkObj out
    | some h => pure <| Json.mkObj (out ++ [("hydrate", Pkg00Front27.Cmd.stepsZ h.2), ("hydrateNoops", .num h.1.noops)])

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"hydrate-joined", "a whole component of the joined language, mounted, and hydrated with the parsed output of render", run⟩

end SvelteSSR.Pkg00Front34.Cmd
