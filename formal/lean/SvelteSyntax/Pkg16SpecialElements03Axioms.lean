/-
  Annex D.4 (SvelteSyntax): axiom audit of the syntax of special elements (work package
  16-special-elements-03, sec-special-elements-syntax-grammar), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg16SpecialElements03*` is listed, in file order.
-/
import SvelteSyntax.Pkg16SpecialElements03Theorems
import SvelteSyntax.Pkg16SpecialElements03Examples

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.word_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.word_text

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.text_word' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.text_word

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.tag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.tag_iff

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.word_chars' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.word_chars

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.word_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.word_length

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.words_differ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.words_differ

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.local_options' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.local_options

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.nt_rule' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.nt_rule

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.nt_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.nt_visible

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.isSvelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.isSvelte

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.other_nt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.other_nt

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.nt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.nt_iff

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.SpecialText.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.SpecialText.unique

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.match_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.match_env

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.SpecialText.env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.SpecialText.env

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.no_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.no_options

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.no_svelteOptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.no_svelteOptions

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.kind

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.no_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.no_omitted

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.node_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.node_some

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.node_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.node_none

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.nt_iff.and_some'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.nt_iff.and_some'

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.no_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.no_close

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.size_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.size_le

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.not_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.not_raw

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.enter

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.item_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.item_some

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.item_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.item_none

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.no_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.no_end

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.closes_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.closes_none

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.settled

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.accepts

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.rejects

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.special_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.special_syntax

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.kind_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.kind_mem

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.kind_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.kind_eq

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.kind_nt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.kind_nt

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.node_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.node_eq

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.Shape.env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.Shape.env

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.tag_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.tag_shape

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.node_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.node_shape

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.kids_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.kids_kind

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.listed_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.listed_origin

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.occurs_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.occurs_origin

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.tagged_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.tagged_form

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.tagged_form_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.tagged_form_of

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.special_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.special_tree

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.occurs_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.occurs_special

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.head_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.head_syntax

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.element_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.element_syntax

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.legacy_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.legacy_syntax

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.self_closing

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.boundary_self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.boundary_self_closing

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.Examples.textOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.Examples.textOf

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.Examples.wholeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.Examples.wholeOf

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.Examples.tagOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.Examples.tagOf

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.Examples.otherOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.Examples.otherOf

/-- info: 'SvelteSyntax.Pkg16SpecialElements03.Examples.boundary_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg16SpecialElements03.Examples.boundary_of
