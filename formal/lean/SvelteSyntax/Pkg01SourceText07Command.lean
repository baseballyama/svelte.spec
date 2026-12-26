/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the command `svelte-model source-code`. For a
  source text it writes the code of the syntax error (`sourceCode`) and, for an accepted component, the
  scripts, the styles and the template that `Build.construct` gives. `@Program` ends at the first end tag
  (`bounded`, source.script.end-tag). The generator tools/lean-packages/01-source-text-07.js runs it.
-/
import SvelteSyntax.Pkg01SourceText07Req
import SvelteSyntax.Pkg02Markup01Command

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- The kind, the name, the span and the children of a node of the template, down to a depth `d`. -/
def nodeJson : Nat → Node → Json
  | _, .text t => Json.mkObj [("type", "text"), ("raw", t.raw), ("span", toJson t.span)]
  | 0, n => Json.mkObj [("type", "deeper"), ("span", toJson (Pkg02Markup03.nodeSpan n))]
  | d + 1, .element e => Json.mkObj [("type", "element"), ("name", e.name), ("regular", e.form == .regular), ("span", toJson e.span),
      ("children", toJson (e.children.map (nodeJson d)))]
  | d + 1, n => Json.mkObj [("type", "other"), ("span", toJson (Pkg02Markup03.nodeSpan n)),
      ("children", toJson ((Pkg02Markup02.fragmentsOf n).flatten.map (nodeJson d)))]

/-- What an accepted component is made of (sec-component-structure). -/
def componentJson (c : Component) : Json :=
  Json.mkObj [
    ("scripts", toJson (c.scripts.map fun s => Json.mkObj [("span", toJson s.span), ("content", s.content.text),
      ("attributes", toJson (s.attributes.map fun a => Json.mkObj [("name", a.name), ("value", toJson a.value)]))])),
    ("styles", toJson (c.styles.map (·.span))),
    ("fragment", toJson (c.fragment.map (nodeJson 8)))]

/-- The output of `source-code` for one item of `ast-full`, with the positions `slash` of `markupSyntaxCode`:
    the code of the syntax error of the preprocessed source text, and the component if there is none. -/
def runSource (refs : NamedRefs) (it : AstFullItem) (slash : List Nat) : Except String Json := do
  let input : List Nat ←
    match it.units, it.source with
    | some us, _ => pure (utf16ToCps us)
    | none, some s => pure (stringToCps s)
    | none, none => throw "an item needs `source` or `units`"
  let S : Array Nat := (preprocess input).source.toArray
  let es := it.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let ts := it.ts.getD false
  let X := bounded S (tableExt S es)
  let XTs := if ts then none else some (bounded S (tableExt S (it.externalsTs.getD es)))
  let C : Build.Ctx := { S, ts, refs, topLevel := fun _ => [] }
  match sourceCode S X XTs (declOracleOf (it.declarations.getD [])) slash.contains with
  | some code => return Json.mkObj [("code", code)]
  | none => return Json.mkObj [("code", Json.null), ("component", ((Build.construct C X).map componentJson).getD Json.null)]

/-- `svelte-model source-code` (sec-annex-d-core-executable): input as `ast-full`, with an optional `selfClosing` of the
    items as for `syntax-code`. -/
def sourceCodeCommand : SvelteCore.Command where
  name := "source-code"
  summary := "the code of the first syntax error of each component, or its scripts, styles and template (sec-component-syntax, sec-script-element, sec-style-element, Annex D.4); input as ast-full, with an optional `selfClosing` of the items"
  run j := do
    let one ← j.getObjValAs? (Option (List (String × Nat))) "namedReferences"
    let two ← j.getObjValAs? (Option (List (String × Nat × Nat))) "namedReferencesTwo"
    let refs := refsOf one two
    let items ← (← j.getObjVal? "items").getArr?
    return Json.arr (← items.mapM fun x => do
      let slash : Option (List Nat) ← x.getObjValAs? _ "selfClosing"
      runSource refs (← fromJson? x) (slash.getD []))

end SvelteSyntax.Pkg01SourceText07
