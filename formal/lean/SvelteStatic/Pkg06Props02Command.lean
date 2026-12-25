/-
  Annex D.5 (SvelteStatic), package 06-props-02: the subcommand `check-rune-calls` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: that of `check-placement` (`Pkg06Props01Command.lean`): one object or an array of objects,
  each a Svelte module (with the field `roots`) or a component.
  Output: `{"diagnostics", "oracle", "treesWellFormed", "treesShaped"}`: `checkCalls` or `checkModuleCalls` on the
  trees without the type annotations; the diagnostics that these replace, which come from the syntax
  oracle and which the generator of the tests compares with those of the trees; and `treesWF` of the
  groups and `shaped` of their statements (the hypotheses `TreesWF` and `Shaped` of the theorems).
-/
import SvelteStatic.Pkg06Props02Refs
import SvelteStatic.Pkg06Props01Command

namespace SvelteStatic.Pkg06Props02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y SvelteStatic.Pkg06Props01

/-- The output of `check-rune-calls`. -/
def output (ds before : List UDiag) (spans : List Span) (gs : List Group) : Lean.Json :=
  Lean.Json.mkObj
    [("diagnostics", diagsJson ds), ("oracle", diagsJson (before.filter (decided spans))),
     ("treesWellFormed", Lean.toJson (treesWF gs)),
     ("treesShaped", Lean.toJson (gs.all (fun g => shaped g.roots)))]

/-- `check-rune-calls` for a component. -/
def runComponentCalls (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← readComponent j
  return output (checkCalls u c) (checkPlaced u c) (callSpans (compEnv u c) u.groups)
    (toGroups u.groups)

/-- `check-rune-calls` for a Svelte module. -/
def runModuleCalls (j : Lean.Json) : Except String Lean.Json := do
  let m0 : ModuleInput ← Lean.fromJson? j
  let m : ModuleInput := { m0 with roots := eraseAnnL m0.roots }
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let co : OptValue ← fieldD j "compileOptions" (.object [])
  let filtered : List String ← fieldD j "filtered" []
  return output (checkModuleCalls m side co filtered) (checkModulePlaced m side co filtered)
    (callSpans (Pkg06Props01.moduleEnv m.roots side) [moduleGroup m]) [⟨m.roots, m.span⟩]

/-- The subcommand `check-rune-calls`. -/
def checkRuneCallsCommand : Command where
  name := "check-rune-calls"
  summary := "check-placement with the arguments and the duplicates of the calls of the runes of " ++
    "chapter 06 decided over the ECMAScript syntax trees (input: that of check-placement)"
  run := runEach (fun j => match j.getObjVal? "roots" with
    | .ok _ => runModuleCalls j
    | .error _ => runComponentCalls j)

end SvelteStatic.Pkg06Props02
