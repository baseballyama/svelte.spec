/-
  Annex D.5 (SvelteStatic), work package 00-front-08: the hypotheses of the theorems of
  Pkg00Front08Syntax.lean and Pkg00Front08.lean are satisfiable.
-/
import SvelteStatic.Pkg00Front08

namespace SvelteStatic.Pkg00Front08

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- `syntaxErrorInt_mem` and `early_codes_defined` are not empty: the source text `{` has a syntax error. -/
def brace : List Nat := [123]
#guard ((SvelteSyntax.Int.syntaxErrorInt (sourceOf brace) (fun _ _ => none) none (fun _ => none)).map
  (·.code)).any (syntaxCodes.contains ·)

-- The options `{ generate: 'dom' }` of a module give a warning (`module_warnings_defined`).
#guard moduleWarnings ⟨[], ⟨0, 0⟩, []⟩ {} (.object [⟨"generate", .string "dom"⟩]) [] ==
  ["options_renamed_ssr_dom"]

-- With the code of the warning filtered, there is none.
#guard moduleWarnings ⟨[], ⟨0, 0⟩, []⟩ {}
    (.object [⟨"generate", .string "dom"⟩]) ["options_renamed_ssr_dom"] == []

/-- An error of a module, with the filter that names its code: it is reported all the same
    (`module_errors_unfiltered`). -/
theorem module_error : (moduleFullLate ⟨[], ⟨0, 0⟩, []⟩ {} (.object [⟨"generate", .string "x"⟩])
    ["options_invalid_value"]).map (fun d => (d.code.name, d.severity)) =
      [("options_invalid_value", .error)] := by decide +kernel

/-- A component without a template and scripts, whose compile options are `co`. -/
def emptyIn (co : OptValue) (filtered : List String) : UInput :=
  { «syntax» := default, «static» := default, codes := ({} : CodesTable).toJsCodes, compileOptions := co, filtered }

#guard componentWarnings (emptyIn (.object [⟨"generate", .string "dom"⟩]) []) default [()] =
  ["options_renamed_ssr_dom", "css_unused_selector"]
#guard (unifiedLate (emptyIn (.object [⟨"generate", .string "x"⟩]) ["options_invalid_value"]) default).any
  (fun d => d.code.name == "options_invalid_value" && d.severity == .error)

end SvelteStatic.Pkg00Front08
