/-
  Annex D.5 (SvelteStatic): axiom audit of the theorems about the compile codes that `check` does
  not decide (SvelteStatic/CodesTheorems.lean, sec-annex-d-static-codes). Each `#guard_msgs` fails
  the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` or `Lean.ofReduceBool`. Every
  theorem of SvelteStatic/CodesTheorems.lean is listed here, in its order.
-/
import SvelteStatic.CodesTheorems

open SvelteCore SvelteStatic

/-- info: 'SvelteStatic.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_mem

/-- info: 'SvelteStatic.closesByStartTag_not_validChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closesByStartTag_not_validChild

/-- info: 'SvelteStatic.textParents_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms textParents_plain

/-- info: 'SvelteStatic.isValidChild_text_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isValidChild_text_iff

/-- info: 'SvelteStatic.isValidChild_custom_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isValidChild_custom_child

/-- info: 'SvelteStatic.isValidChild_custom_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isValidChild_custom_parent

/-- info: 'SvelteStatic.isValidChild_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isValidChild_template

/-- info: 'SvelteStatic.isValidDescendant_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isValidDescendant_custom

/-- info: 'SvelteStatic.elementPlacement_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elementPlacement_blocked

/-- info: 'SvelteStatic.checkPlacement_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkPlacement_parent

/-- info: 'SvelteStatic.validateBindTarget_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateBindTarget_unknown

/-- info: 'SvelteStatic.validateBindTarget_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateBindTarget_this

/-- info: 'SvelteStatic.validateBindTarget_checked_no_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateBindTarget_checked_no_type

/-- info: 'SvelteStatic.validateBindTarget_contenteditable_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateBindTarget_contenteditable_missing

/-- info: 'SvelteStatic.boundElementName_component' depends on axioms: [propext] -/
#guard_msgs in #print axioms boundElementName_component

/-- info: 'SvelteStatic.validateTagName_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateTagName_empty

/-- info: 'SvelteStatic.validateTagName_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateTagName_none

/-- info: 'SvelteStatic.matchesTagName_hyphen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms matchesTagName_hyphen

/-- info: 'SvelteStatic.validateTagName_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateTagName_reserved

/-- info: 'SvelteStatic.validateTagName_uppercase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateTagName_uppercase

/-- info: 'SvelteStatic.validate_not_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_not_object

/-- info: 'SvelteStatic.validate_unrecognised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_unrecognised

/-- info: 'SvelteStatic.accepts_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepts_function

/-- info: 'SvelteStatic.accepts_customRenderer_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepts_customRenderer_relative

/-- info: 'SvelteStatic.isDefined_undefined' depends on axioms: [propext] -/
#guard_msgs in #print axioms isDefined_undefined

/-- info: 'SvelteStatic.except_ok_bind' does not depend on any axioms -/
#guard_msgs in #print axioms except_ok_bind

/-- info: 'SvelteStatic.except_map_error' does not depend on any axioms -/
#guard_msgs in #print axioms except_map_error

/-- info: 'SvelteStatic.validate_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_removed

/-- info: 'SvelteStatic.ignoreWordCode_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ignoreWordCode_warning

/-- info: 'SvelteStatic.ignoreWordCode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ignoreWordCode_legacy

/-- info: 'SvelteStatic.ignoreCodes_legacyTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ignoreCodes_legacyTable

/-- info: 'SvelteStatic.isGlobalRelative_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isGlobalRelative_bare

/-- info: 'SvelteStatic.isGlobalRelative_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isGlobalRelative_not_global

/-- info: 'SvelteStatic.ruleDiags_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ruleDiags_leading

/-- info: 'SvelteStatic.complexDiags_no_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complexDiags_no_nesting

/-- info: 'SvelteStatic.ruleDiags_nested_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ruleDiags_nested_nesting

/-- info: 'SvelteStatic.tsInvalid_namespace_types' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tsInvalid_namespace_types

/-- info: 'SvelteStatic.tsInvalid_namespace_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tsInvalid_namespace_other

/-- info: 'SvelteStatic.tsInvalid_namespace_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tsInvalid_namespace_nested

/-- info: 'SvelteStatic.tsInvalid_ambient' depends on axioms: [propext] -/
#guard_msgs in #print axioms tsInvalid_ambient

/-- info: 'SvelteStatic.bidiLiteralSpans_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bidiLiteralSpans_iff

/-- info: 'SvelteStatic.wordDiags_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wordDiags_legacy

/-- info: 'SvelteStatic.htmlIgnoreDiags_no_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms htmlIgnoreDiags_no_node

/-- info: 'SvelteStatic.checkAll_keeps_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkAll_keeps_errors
