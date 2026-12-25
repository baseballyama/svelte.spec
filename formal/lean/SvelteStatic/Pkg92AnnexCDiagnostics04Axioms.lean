/-
  Annex D.3 (SvelteStatic): axiom audit of the package 92-annex-c-diagnostics-04, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg92AnnexCDiagnostics04.lean` and `Pkg92AnnexCDiagnostics04Examples.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg92AnnexCDiagnostics04Examples

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.tagHas_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.tagHas_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.special_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.special_beq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.regular_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.regular_beq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.component_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.component_beq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.regularOrDynamic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.regularOrDynamic_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.contentNodes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.contentNodes_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.contentElement_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.contentElement_step

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.size_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.size_child

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.contentNode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.contentNode_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.hasContent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.hasContent_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.hasContent_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.hasContent_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.text_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.text_counts

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.other_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.other_counts

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.labelableNode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.labelableNode_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.anyDesc_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.anyDesc_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.anyInOpt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.anyInOpt_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.anyInClause_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.anyInClause_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.anyInBranches_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.anyInBranches_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.anyIn_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.anyIn_step

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.childOf_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.childOf_size

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.anyIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.anyIn_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.hasLabelable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.hasLabelable_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.hasLabelable_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.hasLabelable_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.special_transparent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.special_transparent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.hasLabelable_children' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.hasLabelable_children

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.special_flatten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.special_flatten

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.isValidAutocomplete_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.isValidAutocomplete_str

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.section_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.section_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.tables_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.tables_section

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.dropFirst_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.dropFirst_split

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.dropFirst_optional' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.dropFirst_optional

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.head_any' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.head_any

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.validTokens_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.validTokens_model

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.validTokens_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.validTokens_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.labelled_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.labelled_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.valueNull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.valueNull_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.editableBinding_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.editableBinding_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.considerExplicitLabel_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.considerExplicitLabel_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.missingContent_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.missingContent_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.labelControl_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.labelControl_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.elementNamed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.elementNamed_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.firstTrack_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.firstTrack_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.mediaCaption_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.mediaCaption_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.isFigcaption_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.isFigcaption_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.mem_figureChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.mem_figureChildren

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.figure_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.figure_split

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.figcaptionIndex_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.figcaptionIndex_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.consider_explicit_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.consider_explicit_label

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.missing_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.missing_content

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.label_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.label_control

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.media_caption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.media_caption

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.figcaption_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.figcaption_index

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.inert_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.inert_forms

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete_spread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.counts_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.counts_congr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.contenteditable_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.contenteditable_irrelevant

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.autocomplete_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.tokens_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.tokens_es

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.firstTrack_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.firstTrack_unique

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.media_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.media_later

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_consider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_consider

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_missing_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_missing_content

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_label

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_transparent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_flatten

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_autofill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_autofill

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_contenteditable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_contenteditable

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_autocomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_autocomplete

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_trims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_trims

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_attr_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_attr_forms

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_spread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_media' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_media

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_first_track' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_first_track

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics04.example_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics04.example_figure
