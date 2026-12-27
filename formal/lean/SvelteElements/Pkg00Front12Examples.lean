/-
  Annex D.12 (SvelteElements), package 00-front-12: the hypotheses of the theorems of
  `Pkg00Front12Compile.lean` hold for source texts of every kind: one that is accepted, one that the grammar does
  not match, and one to which an early error applies; and what `compile` gives for them.
-/
import SvelteElements.Pkg00Front12Command

namespace SvelteElements.Pkg00Front12.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteSyntax.Pkg10TemplateTags01 (Parser ParserTable)

/-- No answer of the parsers: the source texts of this file have no ECMAScript. -/
def noParser : Parser := ({ statements := [], typeParameters := [], parameters := [], annotations := [] } : ParserTable).parser

/-- A source text without ECMAScript. -/
def text (s : String) : Source :=
  sourceFor (SvelteSyntax.stringToCps s) false [] noParser noParser (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => [])
    (fun _ => false) noFacts

/-- The test of the command is `Source.Ok`. -/
theorem ok_of {s : String} (h : ((text s).component.all fun c => (text s).facts.okB c) = true) : (text s).Ok := by
  have e1 := SvelteSyntax.Pkg01SourceText07.bounded_sound (SvelteSyntax.Pkg10TemplateTags01.tagExt_spec
    (sourceOf (SvelteSyntax.stringToCps s)) false noParser fun _ _ => none).1
  have e2 := SvelteSyntax.Pkg01SourceText07.bounded_sound (SvelteSyntax.Pkg10TemplateTags01.tagExt_spec
    (sourceOf (SvelteSyntax.stringToCps s)) true noParser fun _ _ => none).1
  refine ⟨SvelteStatic.Pkg00Front12.valid_string s, e1, e2, fun c hc => (CompInput.okB_iff _ _).mp ?_⟩
  rw [hc] at h; exact h

/-- conformance.compiler.accept: a matched source text. -/
example : (text "<p>a</p>").Ok ∧ (text "<p>a</p>").Matched := by
  have ho : (text "<p>a</p>").Ok := ok_of (by decide +kernel)
  exact ⟨ho, (component_iff ho).mp (Option.isSome_iff_exists.mp (by decide +kernel))⟩

/-- conformance.extensions.no-extra-syntax: a source text that is not matched, and its code. -/
example : (text "{#unless x}").Ok ∧ ¬ (text "{#unless x}").Matched ∧
    (text "{#unless x}").compile = .rejected "expected_block_type" := by
  have ho : (text "{#unless x}").Ok := ok_of (by decide +kernel)
  exact ⟨ho, (component_none ho).mp (Option.isNone_iff_eq_none.mp (by decide +kernel)), by decide +kernel⟩

/-- An early error: a matched source text, an element with two attributes of one name. -/
example : (text "<p a a></p>").Ok ∧ ∃ c, (text "<p a a></p>").component = some c :=
  ⟨ok_of (by decide +kernel), Option.isSome_iff_exists.mp (by decide +kernel)⟩

#guard (text "<p>a</p>").compile = .accepted
#guard (text "<p a a></p>").compile = .rejected "attribute_duplicate"
#guard (text "<p>").compile = .rejected "element_unclosed"
#guard (text "<style>a {").compile ≠ .accepted

/-- A Svelte module without statements. -/
def emptyModule : ModInput :=
  { module := { roots := [], span := ⟨0, 0⟩, exports := [] }, trees := [], side := {}, options := .object [], constructs := [] }

example : ∀ i, some emptyModule = some i → i.Ok := by
  rintro _ ⟨⟩
  show emptyModule.prog.ok = true
  decide +kernel

#guard compileModule (some emptyModule) = .accepted
#guard compileModule none = .rejected "js_parse_error"

/-- An early error of a module: `import 'svelte/internal'`. -/
example : ModErr { emptyModule with module := { emptyModule.module with
    roots := [.importDecl "svelte/internal" [] [] ⟨0, 25⟩] } } (.es .import_svelte_internal_forbidden) :=
  .internal (rest := "") (.head _)

end SvelteElements.Pkg00Front12.Examples
