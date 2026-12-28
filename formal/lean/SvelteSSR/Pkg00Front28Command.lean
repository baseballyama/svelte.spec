/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the command `read-back` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: `app` and `ops` as for `whole-dom`, and optionally
  * `server`: the same component with the values of the server, whose output is then in the target;
  * `foreign`: HTML that the target has instead of a server output;
  * `trailing`: HTML after the content of the root instance, before its end marker;
  * `around`: two strings of HTML, before and after the server output;
  * `kept`: pairs of the number of an element and the name of an attribute, or null for the content of an `{@html}` tag that is the
    only child of the element, for which hydration keeps the value of the server.

  Output: `reads`, whether the source satisfies the condition `App.reads`; `same`, whether the parser gives the nodes that hydration
  expects; `server` and `serverHead`, the two strings of `render` as the parser reads them, without comments; `client`, the steps after
  `mount` (`runY`); `hydrate`, those after `hydrate` (`runAny`). With `server`, `foreign`, `trailing` or `around`: `left`, what
  `hydrate` leaves (`hydrateDoc`), with `kept`, for each element the number of the element of the target that it is, or null,
  `warns`, `failed` (the target was emptied) and `repaired` (the component has no value that hydration keeps). With `server`: `held`, the documents of the steps with the values that stay (`Slots`).
-/
import SvelteSSR.Pkg00Front24Command
import SvelteSSR.Pkg00Front25Command
import SvelteSSR.Pkg00Front28Recover
import SvelteSSR.Pkg00Front28Place

namespace SvelteSSR.Pkg00Front28.Cmd

open Lean SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (AppY OpY runY renderY renderHeadY bodyY headY)
open SvelteSSR.Pkg00Front24.Cmd (numberL elsL)

mutual
/-- The attributes and the children of the elements in a node, in document order. -/
def eltsN : DNode Unit → List (List (Str × Str) × List (DNode Unit))
  | .element _ _ as _ cs => (as, cs) :: eltsL cs
  | _ => []

/-- `eltsN` of each node. -/
def eltsL : List (DNode Unit) → List (List (Str × Str) × List (DNode Unit))
  | [] => []
  | n :: ns => eltsN n ++ eltsL ns
end

/-- The slots after hydration, for the documents of the server and of the client. -/
def slots (ks : List (Nat × Option String)) (sv cl : List (DNode Unit)) : Slots :=
  let s := eltsL sv
  let c := eltsL cl
  { attrs := ks.filterMap fun k => do
      let n ← k.2
      let x ← s[k.1]?
      let y ← c[k.1]?
      pure (k.1, n.toList, .start (← List.lookup n.toList x.1) (← List.lookup n.toList y.1))
    kids := ks.filterMap fun k => if k.2.isSome then none else do
      let x ← s[k.1]?
      let y ← c[k.1]?
      pure (k.1, .start x.2 y.2) }

/-- The slots after a step with the document `d`. -/
def next (ks : Slots) (d : List (DNode Unit)) : Slots :=
  let c := eltsL d
  { attrs := ks.attrs.map fun k => match c[k.1]?.bind fun x => List.lookup k.2.1 x.1 with
      | some v => (k.1, k.2.1, k.2.2.set v)
      | none => k
    kids := ks.kids.map fun k => match c[k.1]? with
      | some x => (k.1, k.2.set x.2)
      | none => k }

/-- The documents of the steps with the slots. -/
def held (ks : Slots) : List (List (DNode Unit)) → List Json
  | [] => []
  | d :: ds => let ks := next ks d; Pkg00Front23.Cmd.html (holdL ks 0 d).1 :: held ks ds

/-- What hydration leaves of the nodes `b` and `h`. -/
def adopted (M : Markers) (q : Pkg00Front11.App) (b : List (DNode Unit)) (hs : List (List (DNode Unit))) : Except String Json := do
  let some n := (Pkg00Front22.mountApp q).1.tree | throw "no instance"
  let ns := (numberL 0 b).1
  let hs' := hs.map fun h => (numberL 0 h).1
  unless Pkg00Front24.plainL ns = b ∧ hs'.map Pkg00Front24.plainL = hs do throw "not covered: the target has handlers"
  let o := hydrateDoc M n ns hs'
  let old := elsL ns
  pure <| Json.mkObj
    [("html", Pkg00Front23.Cmd.html (Pkg00Front24.plainL o.here)), ("head", Pkg00Front23.Cmd.html (o.heads.map Pkg00Front24.plainL).flatten),
     ("kept", .arr ((elsL o.here).map fun i => match old.findIdx? (· == i) with | some k => if i.isSome then .num k else .null | none => .null).toArray),
     ("warns", .arr (o.warns.map Json.str).toArray), ("failed", .bool o.failed), ("repaired", .bool (Pkg00Front24.mendsN n))]

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let q := (← (← j.getObjVal? "app") |> fromJson? (α := AppY)).lower.lower
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpY)
  let server := (j.getObjVal? "server").toOption
  let sv ← match server with
    | some s => do pure (← fromJson? (α := AppY) s).lower.lower
    | none => pure q
  let M := SvelteSSR.Cmd.modelMarkers
  let body := parseBody (renderY M sv)
  let head := parseHead (renderHeadY M sv)
  let c := runY q ops
  let foreign := (j.getObjValAs? String "foreign").toOption
  let trailing := (j.getObjValAs? String "trailing").toOption
  let around := (j.getObjVal? "around").toOption.bind fun k => (fromJson? (α := String × String) k).toOption
  let target := match foreign, trailing, around with
    | some h, _, _ => parseBody h.toList
    | none, some h, _ => body.dropLast ++ parseBody h.toList ++ body.drop (body.length - 1)
    | none, none, some h => parseBody h.1.toList ++ body ++ parseBody h.2.toList
    | none, none, none => body
  let out := [("reads", .bool sv.reads), ("same", .bool (body = bodyY true M sv ∧ head = headY true M sv)), ("server", Pkg00Front23.Cmd.html body),
    ("serverHead", Pkg00Front23.Cmd.html head), ("client", Pkg00Front25.Cmd.steps c.1.2), ("ended", .bool c.2)]
  match server with
  | none =>
    let h := runAny M q target head ops
    let left ← if foreign.isSome || trailing.isSome || around.isSome then do
        pure [("left", ← adopted M q target (splitHeads (M.opening .head) head))]
      else pure []
    pure <| Json.mkObj (out ++ ("hydrate", Pkg00Front25.Cmd.steps h.1.2) :: left)
  | some _ =>
    let a ← adopted M q body (splitHeads (M.opening .head) head)
    let kept := ((j.getObjVal? "kept").toOption.bind fun k => (fromJson? (α := List (Nat × Option String)) k).toOption).getD []
    let docs := c.1.2.map fun s => stripList s.body
    let ks := slots kept (stripList body) (docs.head?.getD [])
    pure <| Json.mkObj (out ++ [("left", a), ("held", .arr (held ks docs).toArray)])

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"read-back", "a whole component whose server output the HTML parser reads back, by a condition on its source; recovery, repairs of blocks, and values that hydration keeps", run⟩

end SvelteSSR.Pkg00Front28.Cmd
