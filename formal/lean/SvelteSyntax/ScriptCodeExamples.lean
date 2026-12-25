/-
  Annex D.4 (SvelteSyntax): `componentSyntaxCode` (ScriptCode.lean) for a `script` element whose
  attribute value has mismatched quotes, and the axioms of its theorems.
-/
import SvelteSyntax.ScriptCode
import SvelteSyntax.Pkg02Markup01Examples

namespace SvelteSyntax.ScriptCode

open SvelteSyntax SvelteSyntax.Pkg02Markup01

set_option maxRecDepth 100000

/-- The source text of the examples. The value of `a` is the unquoted text `"b'`. -/
def quotes : String := "<script a=\"b'>x y</script>"

/-- The content that begins at 14 is rejected (sec-script-element). -/
theorem quotes_rejected :
    rejectedScript (src quotes) (answers (src quotes) []) ((src quotes).size + 1) 0 = some 14 := by
  decide +kernel

/-- The code is `js_parse_error`, where the farthest failure gives `unexpected_eof`, the end of the
    source text in the quoted value that the grammar tries first
    (notation.syntax-error.js-parse-error). -/
theorem quotes_code :
    componentSyntaxCode (src quotes) (answers (src quotes) []) none noDecl (fun _ => false) =
        some "js_parse_error" ∧
      markupSyntaxCode (src quotes) (answers (src quotes) []) none noDecl (fun _ => false) =
        some "unexpected_eof" := by
  decide +kernel

/-- info: 'SvelteSyntax.ScriptCode.component_items' does not depend on any axioms -/
#guard_msgs in #print axioms component_items
/-- info: 'SvelteSyntax.ScriptCode.rejectedScript_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rejectedScript_sound
/-- info: 'SvelteSyntax.ScriptCode.componentSyntaxCode_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms componentSyntaxCode_other
/-- info: 'SvelteSyntax.ScriptCode.componentSyntaxCode_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms componentSyntaxCode_isSome
/-- info: 'SvelteSyntax.ScriptCode.quotes_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quotes_code

end SvelteSyntax.ScriptCode
