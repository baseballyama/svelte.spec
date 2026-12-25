/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: the subcommand `pkg-10-template-tags-05` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: an object, or an array of objects, with the fields of `check-unified` and `trees`, the syntax
  trees of the statements of the scripts and of the JavaScript fragments of the template (as for
  `pkg-04-state-03`; TypeScript wrappers are erased first, sec-typescript-erasure). Output:
  * `mode` and `ready`: the mode, and the hypothesis `Ready` of the theorems about decl.legacy;
  * `diagnostics`: `checkAsync` (snippet.props.*, decl.legacy, decl.await.option);
  * `check`: the codes of the errors of `check`, and `tagged`: the condition `Tagged` of
    decl.placement;
  * `runes`: `checkRunes` (const.runes-in-initializer, decl.runes);
  * `local`: `checkLocal` (decl.warn.referenced-locally);
  * `missingTrees`: the texts of the template expressions without a syntax tree.
  A caller must reject an output with a false `ready` or a missing tree.
-/
import SvelteStatic.Pkg10TemplateTags05Tags
import SvelteStatic.Pkg10TemplateTags05Runes
import SvelteStatic.Pkg10TemplateTags05Warn
import SvelteStatic.Pkg10TemplateTags05Place
import SvelteStatic.Pkg08Async01Command
import SvelteStatic.Pkg05DerivedEffects01Command

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg08Async01 (readComponent checkAsync templateExprs treesOf)
open SvelteStatic.Pkg05DerivedEffects01 (componentProg treesIn erase)

/-- The output of the command for one input: the results of the functions that the theorems of the
    package are about. -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← readComponent j
  let trees : List Es ← fieldD j "trees" []
  let x := u.ctx c
  let tree := fun js => (treesIn trees js).map erase
  let missing := (templateExprs x.frags).filter (fun fk =>
    ((treesOf u.groups).tmpl fk.1.js).isEmpty || (tree fk.1.js).isEmpty)
  let runes ← checkRunes x.isCustomElement (componentProg tree x.opts.runes c)
  let local' ← checkLocal tree x.opts.runes c
  let show' (ds : List UDiag) := Lean.Json.arr (ds.map UDiag.toJson).toArray
  return Lean.Json.mkObj [
    ("mode", Lean.toJson x.mode),
    ("ready", Lean.toJson (Pkg01SourceText01.modeInputOk u.groups u.syntax u.static c)),
    ("diagnostics", show' (checkAsync u c)),
    ("check", Lean.toJson (((check x.syn x.st x.opts c).filter (·.severity == .error)).map
      (·.code.name))),
    ("tagged", Lean.toJson (taggedB x.syn x.st c)),
    ("runes", show' runes),
    ("local", show' local'),
    ("missingTrees", Lean.toJson (missing.map (·.1.js.text)))]

/-- The subcommand `pkg-10-template-tags-05`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "pkg-10-template-tags-05"
  summary := "the errors of snippet props and declaration tags, and state_referenced_locally for " ++
    "the bindings of declaration tags (input: the fields of check-unified and trees, or an array)"
  run := runEach runOne

/-- The commands of the package. -/
def commands : List Command := [command]

end SvelteStatic.Pkg10TemplateTags05
