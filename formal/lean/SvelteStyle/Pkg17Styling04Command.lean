/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: the subcommand `css-simple` of `svelte-model`
  (sec-annex-d-style-executable). It reads the content of a `style` element from its text (`ofSheet`,
  package 17-styling-01), analyzes it with PruneStyleSheet as the theorems of
  `SvelteStyle/Pkg17Styling04*.lean` are about it (`pruneSimple`), and reports which selectors are used.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling04Prune
import SvelteStyle.Pkg17Styling01Command

namespace SvelteStyle.Pkg17Styling04

open SvelteStyle SvelteCore SvelteSyntax SvelteStyle.Pkg17Styling01
open Lean (Json ToJson FromJson toJson fromJson?)

/-- The input of `css-simple` (sec-annex-d-style-executable): the content of a `style` element, the template,
    and the values of the literals that are not strings (as for `css-full`). -/
structure SimpleInput where
  content : String
  template : List Node
  literals : List (String × JsPrim) := []
deriving FromJson

/-- The output of `css-simple` for one input (sec-annex-d-style-executable): whether the content is a
    style sheet (`syntaxError` is null) and satisfies the hypotheses of `prune_simple` (`plain`), for each
    complex selector of its rules whether `pruneSimple` marks it as used (`used`), and the output of
    `css-full` (`analysis`: the elements that bear the scope and the
    properties that the rules give them in the concrete render). -/
def simpleRun (inp : SimpleInput) : Json :=
  let content := stringToCps inp.content
  let source := SvelteSyntax.Pkg17Styling01.styleSource content
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  match Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt with
  | some c =>
    let sheet := ofSheet ((c.styles.head?.map (·.sheet)).getD { children := [], span := ⟨0, 0⟩ })
    let m := pruneSimple inp.literals sheet inp.template
    let sels := selectorsOf sheet
    Json.mkObj [("syntaxError", toJson false),
      ("plain", toJson (plainSheet sheet && sels.all fun c => (simples c).length + 2 ≤ defaultFuel)),
      ("used", toJson (sels.map fun c => m.used.contains c.id)),
      ("analysis", cssFullRun { template := inp.template, sheet, literals := some inp.literals })]
  | none => Json.mkObj [("syntaxError", toJson true)]

/-- The subcommand `css-simple`: an array of `SimpleInput`, the outputs of `simpleRun`
    (sec-annex-d-style-executable). -/
def simpleCommand : SvelteCore.Command where
  name := "css-simple"
  summary := "which compound selectors of a style sheet might match an element of a template (sec-relativeselectormightapply, sec-attributemightmatch); input [{content, template, literals}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String SimpleInput)
      pure (simpleRun inp)
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling04
