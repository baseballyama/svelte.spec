/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: the subcommands `svelte-element-server` and
  `svelte-element-hydrate` of `svelte-model`.

  `svelte-element-server` runs `ssrX` and `parseX`. Input: that of `ssr` (`Exe.lean`), with "dev": bool and
  "transform": bool (whether `render` has a `transformError` function, here the identity). Output:

    { "steps": [{ "body": text, "head": text, "reports": [[child, other, isParent], ...],
                  "parsed": [[name, text], ...], "client": [text, ...], "outer": text }
                | { "error": code | null }, ...] }

  `body` has the hydration markers of the model (comments); `parsed` are the elements at the top level that the
  parser finds in it, with their text; `client` the texts of the elements at the top level that the client creates
  from the same values, and `outer` the HTML serialization of what it creates (`outerL`).

  `svelte-element-hydrate` runs `renderD`, `hydrateD`, `mountD` and `flushD`. Input: that of `hydrate-repair`
  (`Pkg18SsrHydration05Command.lean`) without "cut" and "sets", with the nodes of `DTm`:

    node = { "text": [ex, ...] } | { "if": name, "then": [node, ...], "else": [node, ...] }
         | { "comp": { "name": text, "effects": [[isOnMount, name], ...], "body": [node, ...] } }
         | { "el": tag, "kids": [node, ...] }
         | { "dyn": name, "attrs": [attr, ...], "dirs": [["action" | "attachment" | "bind", name], ...], "kids": [node, ...] }

  and "refs": [name, ...], variables of `bind:this`. Output: { "early": callbacks, "ran": callbacks,
  "refs": [n | "new" | null, ...], "dom": nodes }.
-/
import SvelteSSR.Pkg16SpecialElements10Parse
import SvelteSSR.Pkg16SpecialElements10Hydrate
import SvelteSSR.Pkg18SsrHydration05Command
import SvelteSSR.Exe

namespace SvelteSSR.Pkg16SpecialElements10.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR
open SvelteSSR.Cmd (tinyS modelMarkers lowerInput Lowered)

/-- The server context of the tiny oracle, with the error objects of the runtime. -/
def tinyD (transform : Bool) : DCtx TV :=
  { tinyS with transformError := if transform then some fun v => .ok v else none
               codeErr := fun c => .obj [("code", .str c)] }

/-- The names and texts of the elements at the top level. -/
def texts {L : Type} (ns : List (DNode L)) : List (String × String) :=
  ns.filterMap fun
    | .element _ n _ _ cs => some (String.ofList n, String.ofList (textL cs))
    | _ => none

/-- The escaping of a text by the HTML fragment serialization algorithm. -/
def escOuter (s : Str) : Str := s.flatMap fun c =>
  if c = '&' then "&amp;".toList else if c = '\u00a0' then "&nbsp;".toList else if c = '<' then "&lt;".toList
  else if c = '>' then "&gt;".toList else [c]
/-- The escaping of an attribute value by that algorithm. -/
def escOuterAttr (s : Str) : Str := (escOuter s).flatMap fun c => if c = '"' then "&quot;".toList else [c]

/-- `svelte-element-server` on one input. -/
def runServer (j : Json) : Except String Json := do
  let lw ← lowerInput j
  let dev := (j.getObjValAs? Bool "dev").toOption.getD false
  let D := tinyD ((j.getObjValAs? Bool "transform").toOption.getD false)
  let out := lw.scopes.map fun sc =>
    match ssrX lw.prog D modelMarkers dev lw.fuel sc lw.body with
    | .error (.js (.obj [("code", .str c)])) => Json.mkObj [("error", .str c)]
    | .error _ => Json.mkObj [("error", .null)]
    | .ok (b, h, r) =>
      let dom : List (DNode (Lis TV)) := match render lw.prog D.srv lw.fuel sc lw.body with
        | .ok ts => domOfL ts
        | .error _ => []
      let client := (texts dom).map fun (p : String × String) => p.2
      Json.mkObj [("body", .str (String.ofList b)), ("head", .str (String.ofList h)),
        ("reports", .arr (r.map fun x => Json.arr #[.str x.child, .str x.other, .bool x.direct]).toArray),
        ("parsed", .arr ((texts (parseX b : List (DNode Unit))).map fun (p : String × String) => Json.arr #[.str p.1, .str p.2]).toArray),
        ("client", toJson client), ("outer", .str (String.ofList (outerL escOuterAttr escOuter dom)))]
  pure (Json.mkObj [("steps", .arr out.toArray)])

open SvelteSSR.Pkg18SsrHydration05 (S output)
open SvelteSSR.Pkg18SsrHydration05.Cmd (env attr arr flags ex)
open Hyd

/-- A directive. -/
def dir (j : Json) : Except String Dir := do
  let n := (← (← j.getArrVal? 1).getStr?).toList
  match ← (← j.getArrVal? 0).getStr? with
  | "action" => pure (.action n)
  | "attachment" => pure (.attachment n)
  | "bind" => pure (.bindThis n)
  | k => throw s!"unknown directive {k}"

/-- A node of a template. -/
partial def node (j : Json) : Except String DTm := do
  if let some ps := (j.getObjVal? "text").toOption then
    return .text (← (← ps.getArr?).toList.mapM ex)
  if let some n := (j.getObjValAs? String "if").toOption then
    return .ifb n.toList (← (← arr j "then").mapM node) (← (← arr j "else").mapM node)
  if let some c := (j.getObjVal? "comp").toOption then
    return .comp (← c.getObjValAs? String "name").toList (← flags c "effects") (← (← arr c "body").mapM node)
  if let some n := (j.getObjValAs? String "dyn").toOption then
    return .dyn n.toList (← (← arr j "attrs").mapM attr) (← (← arr j "dirs").mapM dir) (← (← arr j "kids").mapM node)
  return .el (← j.getObjValAs? String "el").toList (← (← arr j "kids").mapM node)

/-- `svelte-element-hydrate` on one input. -/
def runHydrate (j : Json) : Except String Json := do
  let c ← j.getObjVal? "root"
  let r : DRoot := { name := (← c.getObjValAs? String "name").toList, effs := ← flags c "effects",
                     body := ← (← arr c "body").mapM node }
  if !dwfL r.body then throw "adjacent texts"
  let σ ← env (← j.getObjVal? "server")
  let ρ ← env (← j.getObjVal? "client")
  let dev := (j.getObjValAs? Bool "dev").toOption.getD false
  let method ← j.getObjValAs? String "method"
  let refs ← (← arr j "refs").mapM Json.getStr?
  let (s0, it) := renderD σ [] r {}
  let target := output dev it
  let start : S := { nextN := s0.nextN }
  let old := if method = "mount" then [] else Pkg18SsrHydration05.Cmd.elements target
  match (if method = "mount" then mountD ρ dev r start else hydrateD ρ dev r target start) with
  | none => pure (Json.mkObj [("mismatch", .bool true)])
  | some x =>
    let y := flushD x
    pure (Json.mkObj [("early", Pkg18SsrHydration05.Cmd.cbs old x.s.ran), ("ran", Pkg18SsrHydration05.Cmd.cbs old y.s.ran),
      ("refs", .arr (refs.map fun n => match refOf y.s.ran n.toList with
        | some i => (match old.idxOf? i with | some n => toJson n | none => .str "new")
        | none => .null).toArray),
      ("dom", .arr (Pkg18SsrHydration05.Cmd.tree old y.root).toArray)])

/-- `svelte-element-server` (sec-svelte-element-server). -/
def server : SvelteCore.Command :=
  { name := "svelte-element-server",
    summary := "server rendering with svelte:element: text, reports of the nesting check, errors, parsed title and textarea (sec-svelte-element-server)",
    run := SvelteSSR.Cmd.batch runServer }

/-- `svelte-element-hydrate` (svelte-element.hydrate). -/
def hydrateCommand : SvelteCore.Command :=
  { name := "svelte-element-hydrate",
    summary := "hydrate a component with svelte:element over its server output: claimed elements, directives, bind:this, DOM (svelte-element.hydrate)",
    run := SvelteSSR.Cmd.batch runHydrate }

end SvelteSSR.Pkg16SpecialElements10.Cmd
