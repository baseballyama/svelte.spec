/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: the subcommand `nested-style` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: that of `render` with root scopes as steps, `{"main": name, "components": [{"name", "props", "fragment"}],
  "steps": [[[name, text]]]}`. Output: `{"steps": [{"head", "body", "html", "serverHead", "serverBody"}]}`: after
  mounting in the first scope and updating to the others up to the step, the contents of the `style` elements of the
  head and of the body (`page`, `inHead`, `inBody`) and the canonical DOM of the body; and, when the program is
  admissible for the model of the server (`progAdmB`) and server rendering ends normally, the HTML text of the head and of the body that the server
  gives in the scope of the step, without hydration markers. A template that `lowProg` leaves out is lowered with
  `All.allProg`; one that this leaves out too is rejected.
-/
import SvelteStyle.Pkg17Styling12All
import SvelteRender.Command
import SvelteSSR.Exe

namespace SvelteStyle.Pkg17Styling12

open SvelteCore Lean SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Cmd

/-- The components of the input as declarations. -/
def declsIn (cs : List SvelteRender.Cmd.CompIn) : List (String × Decl) :=
  cs.map fun c => (c.name, (c.props.map (fun p => (p.name, p.default.map SvelteRender.Cmd.mkJs)), c.fragment))

/-- A text without its markers. -/
def serverText (ts : List (DNode Unit)) : String := String.ofList (serList (normList ts : List (DNode Unit)))

/-- The program that the command runs: that of `lowProg` (`page_shows`, `server_shows`), or that of `All.allProg`
    (`All.every_sheet`, `All.server_every`) for a template with a construct that `lowProg` leaves out. -/
def progIn (cs : List (String × Decl)) : Except String Prog :=
  match lowProg cs with
  | .ok P => pure P
  | .error _ => All.allProg Tiny.renderCall cs

/-- `nested-style` on one input. -/
def runNested (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String SvelteRender.Cmd.RenderIn)
  let P ← progIn (declsIn inp.components)
  let d ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scs ← inp.steps.mapM SvelteRender.Cmd.stepScope
  let fuel := inp.fuel.getD 64
  let sc0 ← match scs with
    | sc :: _ => pure sc
    | [] => throw "no step"
  let adm := progAdmB P
  let outs ← (List.range scs.length).mapM fun k => do
    let sc := (scs[k]?).getD []
    match page P Tiny.ctx fuel d.body sc0 ((scs.drop 1).take k) with
    | .error (.js v) => pure (Json.mkObj [("error", Json.str (Tiny.toStr v))])
    | .error (.model m) => throw m
    | .ok is => do
      let ts := Inst.viewL is
      let server ← if adm then
          match ssrTree (L := Unit) P tinyS modelMarkers fuel sc d.body with
          | .ok (b, h) => pure [("serverHead", Json.str (serverText h)), ("serverBody", Json.str (serverText b))]
          | .error _ => pure [] -- an error in a boundary, which server rendering does not handle here
        else pure []
      pure (Json.mkObj ([("head", toJson (inHead ts)), ("body", toJson (inBody ts)),
        ("html", Json.str (SvelteRender.Cmd.canon (Tree.stripL ts)))] ++ server))
  pure (Json.mkObj [("steps", Json.arr outs.toArray)])

/-- The subcommand `nested-style`. -/
def nestedCommand : SvelteCore.Command where
  name := "nested-style"
  summary := "the style elements of the template in the document after each step, and in the server output (sec-nested-style-elements); input: that of render, or an array"
  run := SvelteSSR.Cmd.batch runNested

end SvelteStyle.Pkg17Styling12
