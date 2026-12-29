/-
  Annex D.7 (SvelteSSR), work package 00-front-31: the commands `read-joined` and `hydrate-run` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  `read-joined` takes a component of the joined language and operations, as `whole-joined`, and gives the same output, but with the HTML parser of
  package 00-front-28 and with "reads", the condition on the source (`AppZ.reads`), instead of a check of the output. The component is
  translated with the attachments and actions of its void elements before them (`AppZ.out`). "same" says whether the parser gives the nodes
  that hydration expects (`BackZ`); `reads_back` proves that it does if "reads" holds.

  `hydrate-run` takes a component of package 00-front-25 (`app`), operations (`ops`), and optionally
  * `server`: the component with the values of the server;
  * `foreign`: HTML that the target has instead of a server output; `trailing`: HTML before the end marker of the root instance;
  * `edits`: changes of the target: { "cut": k } removes the element number k, { "put": k } puts an element `x-new` before it;
  * `recover`: the option of `hydrate`, true if it is missing.
  It runs `hydrateRun` and gives `steady` (the condition of `run_other`), `lost` (the side effects of an attempt that was given up, and then the teardown functions of its effects), `warns`, `threw` (the code of an error, or null),
  `left` with the document that `hydrate` leaves, the numbers of the elements that it kept, and whether the attempt failed, and `steps`: what the
  user sees after `hydrate` and after each operation.
-/
import SvelteSSR.Pkg00Front27Command
import SvelteSSR.Pkg00Front28Command
import SvelteSSR.Pkg00Front31Other

namespace SvelteSSR.Pkg00Front31.Cmd

open Lean SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (AppY OpY renderY renderHeadY bodyY headY)
open SvelteSSR.Pkg00Front27 (AppZ OpZ runZ renderZ startZ)
open SvelteSSR.Pkg00Front28 (parseBody parseHead)
open SvelteSSR.Pkg00Front24 (NN)
open SvelteSSR.Pkg00Front24.Cmd (numberL elsL)

/-- Run a component of the joined language. -/
def runJoined (j : Json) : Except String Json := do
  let a ← j.getObjVal? "app"
  let p := (← fromJson? (α := AppZ) a).out
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpZ)
  let thr := (a.compress.splitOn "\"throw\"").length > 1
  let M := SvelteSSR.Cmd.modelMarkers
  let c := runZ false thr p ops
  let out := [("client", Pkg00Front27.Cmd.stepsZ c.2), ("noops", .num c.1.noops), ("reads", .bool (p.reads thr))]
  match renderZ M thr p with
  | .error v => pure <| Json.mkObj (("server", Json.mkObj [("threw", Pkg00Front11.Cmd.val v)]) :: out)
  | .ok s =>
    let body := parseBody s.1
    let head := parseHead s.2
    let same := decide (BackZ M thr p)
    let out := ("server", Json.mkObj [("body", Pkg00Front23.Cmd.html body), ("head", Pkg00Front23.Cmd.html head)]) :: ("same", .bool same) :: out
    match runReadZ M thr p s.1 s.2 ops with
    | none => pure <| Json.mkObj out
    | some h => pure <| Json.mkObj (out ++
        [("agree", .arr ((Pkg00Front27.Cmd.agrees thr p ops (startZ (p.mount true thr)).1 (startZ (p.mount false thr)).1).map Json.bool).toArray),
          ("hydrate", Pkg00Front27.Cmd.stepsZ h.2), ("hydrateNoops", .num h.1.noops)])

/-- A change of the target. -/
inductive Edit where
  | cut (k : Nat)
  | put (k : Nat)

mutual
/-- The change at the element that has the number `i` now; `i` counts down, and is none after the change. -/
def editN (e : Bool) (i : Option Nat) : NN → List NN × Option Nat
  | .el j ns n as cs => match i with
    | some 0 => (if e then [] else [.el none .html "x-new".toList [] [], .el j ns n as cs], none)
    | some (i + 1) => let r := editL e (some i) cs; ([.el j ns n as r.1], r.2)
    | none => ([.el j ns n as cs], none)
  | n => ([n], i)

/-- `editN` of each node. -/
def editL (e : Bool) (i : Option Nat) : List NN → List NN × Option Nat
  | [] => ([], i)
  | n :: ns => let r := editN e i n; let q := editL e r.2 ns; (r.1 ++ q.1, q.2)
end

/-- An edit from its JSON form. -/
def editJ (j : Json) : Except String Edit := match j.getObjValAs? Nat "cut" with
  | .ok k => pure (.cut k)
  | .error _ => do pure (.put (← j.getObjValAs? Nat "put"))

/-- Run `hydrate` on a target. -/
def runHydrate (j : Json) : Except String Json := do
  let q := (← (← j.getObjVal? "app") |> fromJson? (α := AppY)).lower.lower
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpY)
  let sv ← match (j.getObjVal? "server").toOption with
    | some s => do pure (← fromJson? (α := AppY) s).lower.lower
    | none => pure q
  let M := SvelteSSR.Cmd.modelMarkers
  let body := parseBody (renderY M sv)
  let head := parseHead (renderHeadY M sv)
  let target := match (j.getObjValAs? String "foreign").toOption, (j.getObjValAs? String "trailing").toOption with
    | some h, _ => parseBody h.toList
    | none, some h => body.dropLast ++ parseBody h.toList ++ body.drop (body.length - 1)
    | none, none => body
  let edits ← ((j.getObjValAs? (Array Json) "edits").toOption.getD #[]).toList.mapM editJ
  let hds := splitHeads (M.opening .head) head
  let ns := edits.foldl (fun ns e => match e with
    | .cut k => (editL true (some k) ns).1
    | .put k => (editL false (some k) ns).1) (numberL 0 target).1
  let hs := hds.map fun h => (numberL 0 h).1
  unless Pkg00Front24.plainL (numberL 0 target).1 = target ∧ hs.map Pkg00Front24.plainL = hds do throw "not covered: the target has handlers"
  let old := elsL ns
  let evs := fun (l : List Pkg00Front11.Ev) => Json.arr (l.map Pkg00Front11.Cmd.ev).toArray
  let base := [("reads", .bool sv.reads), ("steady", .bool q.steady), ("same", .bool (decide (body = bodyY true M sv ∧ head = headY true M sv))), ("target", .num (elsL ns).length)]
  match hydrateRun M ((j.getObjValAs? Bool "recover").toOption.getD true) q ns hs with
  | .error (code, l, ws) => pure <| Json.mkObj (base ++ [("lost", evs (l.evs ++ l.gone)), ("warns", .arr ((l.warns ++ ws).map Json.str).toArray), ("threw", .str code)])
  | .ok d =>
    let r := Pkg00Front25.opsY ops d.st
    pure <| Json.mkObj (base ++ [("lost", evs (d.lost.evs ++ d.lost.gone)), ("warns", .arr ((d.lost.warns ++ d.left.warns).map Json.str).toArray), ("threw", .null),
      ("left", Json.mkObj [("html", Pkg00Front23.Cmd.html (Pkg00Front24.plainL d.left.here)), ("failed", .bool d.left.failed),
        ("kept", .arr ((elsL d.left.here).map fun i => match old.findIdx? (· == i) with | some k => if i.isSome then .num k else .null | none => .null).toArray)]),
      ("ended", .bool r.2), ("steps", Pkg00Front25.Cmd.steps (d.st.see d.evs :: r.1.2))])

/-- The commands. -/
def joined : SvelteCore.Command :=
  ⟨"read-joined", "a whole component of the joined language, hydrated with the parsed output of render, by a condition on its source", runJoined⟩

/-- `hydrate` on any target. -/
def hydrated : SvelteCore.Command :=
  ⟨"hydrate-run", "hydrate run on any target, with the side effects of an attempt that is given up, and with recover: false", runHydrate⟩

end SvelteSSR.Pkg00Front31.Cmd
