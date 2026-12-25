/-
  Annex D.5 (SvelteStatic): the subcommand `check-module-runes` of `svelte-model`
  (sec-annex-d-core-executable, sec-svelte-modules-early-errors, sec-runes-early-errors).

  Input: a Svelte module as for `check-module` (`{"roots": [Es], "span": Span, "exports":
  [Ident]}`), or an array of them. Output: `{"diagnostics": [...]}`: the diagnostics of
  `check-module` (`moduleLate`, SvelteStatic/LateCommand.lean) followed by those of the runes of the
  module (`moduleRuneDiags`, SvelteStatic/ModRunes.lean) and of the names of its class expressions
  (`moduleClassRunes`, SvelteStatic/Pkg03Scoping02ModuleDefs.lean).
-/
import SvelteStatic.ModRunes
import SvelteStatic.LateCommand
import SvelteStatic.Pkg03Scoping02ModuleDefs

namespace SvelteStatic

open SvelteCore

namespace Es

/-- The diagnostics of a Svelte module: the early errors and warnings of `check-module` and the
    early errors of its runes, among them a class expression with the name of a rune
    (sec-svelte-modules-early-errors, sec-runes-early-errors, scope.dollar.class-expression). -/
def checkModuleRunes (m : ModuleInput) : List Lean.Json :=
  (moduleLate m).map EDiag.toJson ++ (moduleRuneDiags m.roots ++
    Pkg03Scoping02.moduleClassRunes (analyze m.roots)).map Diagnostic.toJson

/-- The output of `check-module-runes` for one input. (sec-annex-d-core-executable) -/
def runModuleRunesOne (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (checkModuleRunes m).toArray)]

/-- The subcommand `check-module-runes` (sec-svelte-modules-early-errors,
    sec-runes-early-errors). -/
def checkModuleRunesCommand : Command where
  name := "check-module-runes"
  summary := "check-module with the early errors of the runes of the module (placement, " ++
    "arguments and keypaths) decided over its ECMAScript syntax tree (input: {roots, span, " ++
    "exports} or an array of them)"
  run := runEach runModuleRunesOne

end Es

end SvelteStatic
