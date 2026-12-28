/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the command `whole-machine-24` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: `app`, `ops` and `page` as for `whole-machine`, and optionally `server`, the same component with other values, whose output is then
  the target of `hydrate`. Output: `server` and `serverHead`; `client` and `hydrate`, the steps with their logs, the HTML without comments,
  that of the head, and whether the step threw `effect_update_depth_exceeded` (`runClientT`, `runHydrateT`); `fits`, whether the bound
  of recursive snippets was enough (`fitsOps`); `open`, whether the steps depend on a choice that Annex E leaves open after a throw
  (`openOps`); and `adopt`, the document that `hydrate` leaves (`adoptRoot`), with `kept`: for each
  element the number of the element of the server output that it is, or null, and `warns`, the codes of the warnings; `repaired` is
  true if the client has no value that hydration keeps as the server has it (`mendsN`). With `server` there is no `hydrate`: after
  hydration the machine is in the state of the client, so if `repaired` the steps are those of `client`.
-/
import SvelteSSR.Pkg00Front22Command
import SvelteSSR.Pkg00Front24Server
import SvelteSSR.Pkg00Front24Page
import SvelteSSR.Pkg00Front24Flush

namespace SvelteSSR.Pkg00Front24.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front19.Cmd SvelteSSR.Pkg00Front23

mutual
/-- Names for the nodes: numbers from `i` on, in document order. The parser gives no `raw` node, and `adopted` checks it. -/
def number (i : Nat) : DNode Unit → NN × Nat
  | .text d => (.text (some i) d, i + 1)
  | .comment d => (.com (some i) d, i + 1)
  | .raw _ => (.text (some i) [], i + 1)
  | .element ns n as _ cs => let r := numberL (i + 1) cs; (.el (some i) ns n as r.1, r.2)

/-- `number` for each node. -/
def numberL (i : Nat) : List (DNode Unit) → List NN × Nat
  | [] => ([], i)
  | n :: ns => let r := number i n; let q := numberL r.2 ns; (r.1 :: q.1, q.2)
end

mutual
/-- The names of the elements in a node, in document order. -/
def els : NN → List (Option Nat)
  | .el i _ _ _ cs => i :: elsL cs
  | _ => []

/-- `els` of each node. -/
def elsL : List NN → List (Option Nat)
  | [] => []
  | n :: ns => els n ++ elsL ns
end

/-- The steps that the user sees. -/
def steps (tr : List Seen) : Json :=
  .arr (tr.map fun s => Json.mkObj [("log", .arr (s.evs.map ev).toArray), ("html", Pkg00Front23.Cmd.html (liveL true (stripList s.dom))),
    ("head", Pkg00Front23.Cmd.html (piecesL true (stripList s.dom)).flatten), ("threw", .bool s.threw)]).toArray

/-- What hydration leaves of the nodes `b` and `hs`. -/
def adopted (M : Markers) (q : App) (b : List (DNode Unit)) (hs : List (List (DNode Unit))) : Except String Json := do
  let some n := (Pkg00Front22.mountApp q).1.tree | throw "no instance"
  let ns := (numberL 0 b).1
  let hs' := hs.map fun h => (numberL 0 h).1
  unless plainL ns = b ∧ hs'.map plainL = hs do throw "not covered: the target has handlers"
  let some o := adoptRoot M n ns hs' | throw "hydration does not match the server output"
  let old := elsL ns
  pure <| Json.mkObj
    [("html", Pkg00Front23.Cmd.html (plainL o.here)), ("head", Pkg00Front23.Cmd.html (o.heads.map plainL).flatten),
     ("kept", .arr ((elsL o.here).map fun i => match old.findIdx? (· == i) with | some k => if i.isSome then .num k else .null | none => .null).toArray),
     ("warns", .arr (o.warns.map Json.str).toArray), ("repaired", .bool (mendsN n))]

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let isPage := (j.getObjValAs? Bool "page").toOption.getD false
  let read := fun (name : String) => do
    let p ← (← j.getObjVal? name) |> fromJson? (α := AppX)
    if isPage && !inOrder p then throw "not covered: the order in which special elements are created could matter"
    pure (if isPage then page p else p)
  let p ← read "app"
  let other := (j.getObjVal? "server").toOption.isSome
  let sv ← if other then read "server" else pure p
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List Op)
  let M := SvelteSSR.Cmd.modelMarkers
  unless decide (Pkg00Front22.ReadBack M sv) do throw "not covered: the HTML parser changes the server output"
  let body := parseHtml (L := Unit) (Pkg00Front22.render M sv.lower)
  let head := parseHtml (L := Unit) (Pkg00Front22.renderHead M sv.lower)
  let heads := splitHeads (M.opening .head) head
  let c := runClientT p.lower ops
  let a ← adopted M p.lower body heads
  let h ← if other then pure Json.null else match runHydrateT M p.lower body ops heads with
    | none => throw "hydration does not match the server output"
    | some h => pure (steps h.2)
  pure <| Json.mkObj
    [("server", Pkg00Front23.Cmd.html body), ("serverHead", Pkg00Front23.Cmd.html head), ("client", steps c.2), ("hydrate", h), ("adopt", a),
     ("fits", .bool (fitsOps ops ⟨(Pkg00Front22.mountApp p.lower).1, false⟩)),
     ("open", .bool (openOps ops ⟨(Pkg00Front22.mountApp p.lower).1, false⟩ [] false))]

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-machine-24", "a whole component on the machine with rounds: also flushes that throw, and the nodes that hydration keeps", run⟩

end SvelteSSR.Pkg00Front24.Cmd
