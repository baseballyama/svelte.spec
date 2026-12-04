/-
  Annex D.5 (SvelteStatic), rows 01, 02, 03 and Annex C: the codes of the unified check
  (`checkUnified`, SvelteStatic/Unified.lean). Until now the compile codes of Annex C were decided
  by separate functions (`check`, `checkAll`, `componentDiags`, `constRefSpans`, `a11yCheck`,
  `moduleDiags`, `moduleRuneDiags`), each with its own code type. `UCode` is their union, with the
  codes that no function decided (`NCode`): `legacy_component_creation`
  (legacy.api.creation-warning), `inspect_trace_generator` and `experimental_async` in Svelte
  modules (inspect.trace.early.generator, async.enable.required-derived), and
  `const_tag_invalid_reference` (snippet.props.const-reference-async), which only `check-rows`
  decided. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.CodesBase
import SvelteStatic.EsCodes
import SvelteStatic.A11y

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es SvelteStatic.A11y

/-- The compile codes of Annex C (sec-diagnostics-catalogue-compile-errors,
    sec-diagnostics-catalogue-compile-warnings) that the unified check decides and that none of
    `Code`, `XCode`, `ECode` and `A11yCode` lists. -/
inductive NCode where
  | legacy_component_creation
  | inspect_trace_generator
  | experimental_async
  | const_tag_invalid_reference
  | tag_invalid_name
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The severity of a code of `NCode` (sec-diagnostics-catalogue). -/
def NCode.severity : NCode → Severity
  | .legacy_component_creation => .warning
  | _ => .error

/-- The code as Annex C writes it (sec-diagnostics-catalogue). -/
def NCode.name : NCode → String
  | .legacy_component_creation => "legacy_component_creation"
  | .inspect_trace_generator => "inspect_trace_generator"
  | .experimental_async => "experimental_async"
  | .const_tag_invalid_reference => "const_tag_invalid_reference"
  | .tag_invalid_name => "tag_invalid_name"

/-- A compile code of the unified check: a code of `check` (`Code`), of `checkAll` (`XCode`), of
    the rules over ECMAScript syntax trees (`ECode`), an accessibility warning (`A11yCode`), or a
    code of `NCode` (sec-diagnostic-codes). Codes of different families may have the same name
    (`dollar_prefix_invalid` is both a `Code` and an `ECode`); the name is what is reported. -/
inductive UCode where
  | base (c : Code)
  | ext (c : XCode)
  | es (c : ECode)
  | a11y (c : A11yCode)
  | new (c : NCode)
deriving Repr, DecidableEq, Inhabited

namespace UCode

/-- The severity of a code (sec-diagnostics-catalogue-compile-errors,
    sec-diagnostics-catalogue-compile-warnings; accessibility diagnostics are warnings,
    sec-a11y-diagnostics). -/
def severity : UCode → Severity
  | base c => c.severity
  | ext c => c.severity
  | es c => c.severity
  | a11y _ => .warning
  | new c => c.severity

/-- The code as Annex C writes it (sec-diagnostic-codes). -/
def name : UCode → String
  | base c => c.name
  | ext c => c.name
  | es c => c.name
  | a11y c => c.name
  | new c => c.name

end UCode

/-- A diagnostic of the unified check: a code and the span of the node it is reported for
    (sec-diagnostic-codes; positions are implementation-defined). -/
structure UDiag where
  code : UCode
  span : Span
deriving Repr, DecidableEq, Inhabited

namespace UDiag

/-- The severity of the diagnostic's code (sec-diagnostic-codes). -/
def severity (d : UDiag) : Severity := d.code.severity

/-- The JSON form `{"code", "severity", "span"}` (sec-annex-d-static-executable). -/
def toJson (d : UDiag) : Lean.Json :=
  Lean.Json.mkObj [("code", Lean.Json.str d.code.name), ("severity", Lean.toJson d.severity),
    ("span", Lean.toJson d.span)]

/-- A diagnostic of `checkAll` (sec-annex-d-static-codes). -/
def ofX (d : XDiagnostic) : UDiag :=
  match d.code with
  | .base c => ⟨.base c, d.span⟩
  | .ext c => ⟨.ext c, d.span⟩

/-- A diagnostic of `check` (sec-annex-d-static). -/
def ofBase (d : Diagnostic) : UDiag := ⟨.base d.code, d.span⟩

/-- A diagnostic of the rules over ECMAScript syntax trees (sec-annex-d-static-es). -/
def ofE (d : EDiag) : UDiag := ⟨.es d.code, d.sp⟩

/-- An accessibility warning (sec-annex-d-static-a11y). -/
def ofA11y (d : A11yDiag) : UDiag := ⟨.a11y d.code, d.span⟩

end UDiag

theorem UDiag.ofX_ofBase (d : Diagnostic) : UDiag.ofX (XDiagnostic.ofBase d) = UDiag.ofBase d := rfl

theorem UDiag.severity_ofX (d : XDiagnostic) : (UDiag.ofX d).severity = d.severity := by
  unfold UDiag.ofX UDiag.severity XDiagnostic.severity
  cases h : d.code <;> simp [UCode.severity, AnyCode.severity]

end SvelteStatic.Unified
