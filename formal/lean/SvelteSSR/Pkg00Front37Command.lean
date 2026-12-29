/-
  Annex D.7 (SvelteSSR), work package 00-front-37: the command `hydrate-any` of `svelte-model` (conformance.profile.hydration, conformance.runtime.client).

  It takes a component of the joined language (`app`), operations (`ops`), and optionally
  * `server`: the component with the values of the server, whose output the target has;
  * `foreign`: HTML that the target has instead of a server output; `trailing`: HTML before the end marker of the root instance;
  * `edits`: changes of the target: { "cut": k } removes the element number k, { "put": k } puts an element `x-new` before it;
  * `recover`: the option of `hydrate`, true if it is missing;
  * `sheet`: the content of the `<style>` element of the component, whose scope class is `scope` (`AppZ.scoped`).
  It runs `hydrateZ` and gives `client` (`mount`, then the operations), `free`, `alike` (then `any_is_mount` holds), `steady`, `bare`, `reads` (with `alike` the conditions of `any_render`),
  `rough` (the model does not follow this attempt), `spoilt` (5.59.2 has a defect there), and of `hydrate`: `threw` (the code of an error, or null), `failed`, `lost` (what an attempt that was given up has logged; null if that is not known), `warns`, `kept` (for each element after `hydrate` its number
  in the target before) and `steps`.
-/
import SvelteSSR.Pkg00Front34Command
import SvelteSSR.Pkg00Front37Any
import SvelteSSR.Pkg00Front37Scope

namespace SvelteSSR.Pkg00Front37.Cmd

open Lean SvelteSSR SvelteRender
open SvelteSSR.Pkg00Front27 (AppZ OpZ runZ renderZ)
open SvelteSSR.Pkg00Front28 (parseBody parseHead)
open SvelteSSR.Pkg00Front24.Cmd (numberL elsL)
open SvelteSSR.Pkg00Front31.Cmd (editL editJ)

/-- The component of a JSON value, and whether it has exceptions. -/
def appOf (j : Json) : Except String (AppZ × Bool) := do
  pure ((← fromJson? (α := AppZ) j).out, (j.compress.splitOn "\"throw\"").length > 1)

/-- The style sheet of a `<style>` element with the content `css`. -/
def sheetOf (css : String) : Option (List SvelteStyle.Item) :=
  let source := SvelteSyntax.Pkg17Styling01.styleSource (SvelteSyntax.stringToCps css)
  let C : SvelteSyntax.Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  ((SvelteSyntax.Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt).bind (·.styles.head?)).map fun s => SvelteStyle.Pkg17Styling01.ofSheet s.sheet

/-- A boundary has taken an exception of the attempt, and there is content that is created over that of the server: 5.59.2 can then leave server content next to that of the boundary
    (sec-annex-f-boundary-hydrate-mismatch), which a generated test does not follow. -/
def spoilt (M : Markers) (thr : Bool) (p : AppZ) (ns : List Pkg00Front24.NN) (hs : List (List Pkg00Front24.NN)) : Bool :=
  let w := Pkg00Front34.hydrated thr p
  ((Pkg00Front26.bnds w.t).any fun b => [Pkg00Front11.Val.num 1, .num 2].contains (w.S.val (.get b.mode)).v) &&
    !(cuts M (clearN (Pkg00Front22.inst (Pkg00Front34.progH thr p).tm [] [] .empty).n) ns hs).isEmpty

/-- Run `hydrate` on a target. -/
def run (j : Json) : Except String Json := do
  let mark ← match (j.getObjValAs? String "sheet").toOption with
    | none => pure id
    | some css => match sheetOf css with
      | some sheet => pure (AppZ.scoped ((j.getObjValAs? String "scope").toOption.getD "scope") sheet)
      | none => throw "the style sheet has a syntax error"
  let (p, thr) ← appOf (← j.getObjVal? "app")
  let p := mark p
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpZ)
  let (sv, thr) ← match (j.getObjVal? "server").toOption with
    | some s => do let r ← appOf s; pure (mark r.1, thr || r.2)
    | none => pure (p, thr)
  let M := SvelteSSR.Cmd.modelMarkers
  let c := runZ false thr p ops
  let q := (p.prog true thr).lower
  let base := [("client", Pkg00Front27.Cmd.stepsZ c.2), ("noops", .num c.1.noops), ("free", .bool (p.free thr)), ("alike", .bool (p.alike thr)), ("steady", .bool q.clear.steady),
    ("bare", .bool (sv.prog true thr).lower.bare), ("reads", .bool (sv.reads thr))]
  let foreign := (j.getObjValAs? String "foreign").toOption
  let texts ← match foreign, renderZ M thr sv with
    | some h, _ => pure (some (h.toList, []))
    | none, .ok s => pure (some s)
    | none, .error _ => pure none
  let some (body, head) := texts | pure (Json.mkObj (("server", .null) :: base))
  let body := emptyL (parseBody body)
  let head := parseHead head
  let target := match foreign, (j.getObjValAs? String "trailing").toOption with
    | none, some h => body.dropLast ++ parseBody h.toList ++ body.drop (body.length - 1)
    | _, _ => body
  let edits ← ((j.getObjValAs? (Array Json) "edits").toOption.getD #[]).toList.mapM editJ
  let hds := headsOf M head
  let ns := edits.foldl (fun ns e => match e with
    | .cut k => (editL true (some k) ns).1
    | .put k => (editL false (some k) ns).1) (numberL 0 target).1
  let hs := hds.map fun h => (numberL 0 h).1
  let old := elsL ns
  let evs := fun (l : Option (List Pkg00Front11.Ev)) => match l with | none => Json.null | some l => Json.arr (l.map Pkg00Front11.Cmd.ev).toArray
  let base := ("spoilt", .bool (spoilt M thr p ns hs)) :: ("rough", .bool (rough M thr p ns hs)) :: ("same", .bool (foreign.isSome || decide (Pkg00Front31.BackZ M thr sv))) :: ("old", .num old.length) :: base
  match hydrateZ M ((j.getObjValAs? Bool "recover").toOption.getD true) thr p ns hs with
  | .error (code, l, ws) => pure <| Json.mkObj (base ++ [("lost", evs l), ("warns", .arr (ws.map Json.str).toArray), ("threw", .str code)])
  | .ok d =>
    let m := Pkg00Front27.startZ d.w
    let r := Pkg00Front27.opsZ ops m.1
    pure <| Json.mkObj (base ++ [("lost", evs d.lost), ("warns", .arr (d.left.warns.map Json.str).toArray), ("threw", .null), ("failed", .bool d.left.failed), ("hydrateNoops", .num r.1.noops),
      ("kept", .arr ((elsL d.left.here).map fun i => match old.findIdx? (· == i) with | some k => if i.isSome then .num k else .null | none => .null).toArray),
      ("steps", Pkg00Front27.Cmd.stepsZ (m.1.see m.2 :: r.2))])

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"hydrate-any", "a whole component of the joined language, hydrated on any target, with the attempt that is given up", run⟩

end SvelteSSR.Pkg00Front37.Cmd
