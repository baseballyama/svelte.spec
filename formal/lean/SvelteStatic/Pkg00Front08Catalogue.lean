/-
  Annex D.5 (SvelteStatic), work package 00-front-08: all the codes of Annex C, compile codes and
  runtime codes, and the command `diagnostic-codes` (conformance.diag.code-form).

  The runtime codes are those of `RowsRuntime.catalogue`. This module imports it, so it is imported by
  `Main.lean` and not by the root of the library (see SvelteStatic/RowsRuntime.lean).
-/
import SvelteStatic.RowsRuntime
import SvelteStatic.Pkg00Front08

namespace SvelteStatic.Pkg00Front08

open SvelteCore

/-- The runtime codes of Annex C, in the order of its six tables (sec-diagnostics-catalogue). -/
def runtimeCodes : List String := RowsRuntime.catalogue.map (·.code)

/-- All the codes of this document: the first columns of the eight tables of Annex C, in their order
    (sec-diagnostic-codes: "the complete catalogue of codes is Annex C"). -/
def allCodes : List String := compileErrors ++ compileWarnings ++ runtimeCodes

/-- **conformance.diag.code-form**: every code of the document, a compile error, a compile warning, a
    runtime error or a runtime warning, is a lower-case ASCII letter followed by lower-case ASCII
    letters, digits and `_`. -/
theorem every_code_form : ∀ s ∈ allCodes, CodeForm s := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact compile_forms s h
  · have hr : ∀ s ∈ runtimeCodes, codeForm s = true := by decide +kernel
    exact (codeForm_iff s).mp (hr s h)

/-- The command `diagnostic-codes`: the tables, for the comparison with Annex C, and for each string
    of the input whether it is a code of the document and whether it has the form of a code. -/
def codesCommand : Command where
  name := "diagnostic-codes"
  summary := "the codes of Annex C: compile errors, compile warnings, runtime codes; for each string " ++
    "of the input (an array) whether it is a code and has the form of a code (conformance.diag.code-form)"
  run j := do
    let l : List String ← Lean.fromJson? j
    pure (Lean.Json.mkObj
      [("compileErrors", Lean.toJson compileErrors), ("compileWarnings", Lean.toJson compileWarnings),
       ("runtime", Lean.toJson runtimeCodes),
       ("answers", Lean.toJson (l.map fun s => (allCodes.contains s, codeForm s)))])

end SvelteStatic.Pkg00Front08
