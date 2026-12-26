/-
  Annex D.3 (SvelteStatic), work package 92-annex-c-diagnostics-05: the axioms that the theorems of the package
  depend on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics05Examples

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.applyingIgnores_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.applyingIgnores_append

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mem_applyingIgnores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mem_applyingIgnores

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mem_occBranches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mem_occBranches

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mem_occNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mem_occNode

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.split_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.split_first

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mem_occNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mem_occNodes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.inside_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.inside_size

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.occurs_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.occurs_of_mem

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mem_of_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mem_of_occurs

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mem_checkedElements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mem_checkedElements

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.ignored_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.ignored_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_flatMap

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yCheck_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yCheck_elements

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.ignore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.ignore

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.occurs_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.occurs_content

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.figureChildren_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.figureChildren_comment

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.figcaption_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.figcaption_comment

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.ignore_figcaption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.ignore_figcaption

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.ignore_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.ignore_figure

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.dynamic_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.dynamic_true

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.tag_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.tag_eq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.named_dynamic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.named_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.named_tag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.named_tag

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.named_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.named_attr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.named_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.named_token

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.named_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.named_element

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_guard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_guard

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filter_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filter_flatMap

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.svelteElement_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.svelteElement_warnings

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.svelteElement_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.svelteElement_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.thisAttr_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.thisAttr_name

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.isEvent_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.isEvent_this

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.find_map_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.find_map_this

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_plain

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_attr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_has

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_sv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_sv

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_stv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_stv

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_spread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_handlers

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_handles

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_effective

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_hidden

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_disabled

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_tag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_tag

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_dynamic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_interactivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_interactivity

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_implicit

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_roleName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_roleName

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_closest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_closest

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_attrHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_attrHolds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_tokens

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_tokenHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_tokenHolds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.this_elementHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.this_elementHolds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.zipIdx_map'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.zipIdx_map'

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.svelteElement_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.svelteElement_this

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.readCustom_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.readCustom_none

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.readCustom_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.readCustom_some

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.rendererModule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.rendererModule_eq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.selects_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.selects_sound

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.custom_renderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.custom_renderer

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.custom_renderer_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.custom_renderer_attribute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.muteElement_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.muteElement_eq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.contentNodes_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.contentNodes_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.contentNode_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.contentNode_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.contentElement_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.contentElement_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.labelable_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.labelable_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.anyDesc_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.anyDesc_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.anyIn_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.anyIn_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.anyInBranches_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.anyInBranches_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.anyInOpt_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.anyInOpt_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.anyInClause_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.anyInClause_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.firstTrack_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.firstTrack_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.figureChildren_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.figureChildren_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.figcaption_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.figcaption_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.elementHolds_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.elementHolds_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.elementWarnings_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.elementWarnings_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.isChecked_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.isChecked_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.occNodes_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.occNodes_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.checkedElements_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.checkedElements_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_append

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_none

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_map

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_unifiedLate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_unifiedLate

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yRaw_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yRaw_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_ite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_ite

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.suppression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.suppression

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.before_suppression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.before_suppression

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.mode_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.mode_independent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.suppressed_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.suppressed_only

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.dashed_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.dashed_legacy

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.dashed_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.dashed_runes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.undashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.undashed

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.dashed_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.dashed_code

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filter_errors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filter_errors

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.passes_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.passes_error

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.passes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.passes_nil

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.app_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.app_congr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filter_exact

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.count_filter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.count_filter_eq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.warning_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.warning_filter

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.example_ignore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.example_ignore

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.example_svelteElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.example_svelteElement

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.example_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.example_modes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_filter

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_mem_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.filterMap_mem_congr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.a11yOf_own

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.warnings_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.warnings_mute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.raw_a11y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.raw_a11y

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.raw_a11y_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.raw_a11y_dom

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.check_mode_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.check_mode_independent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.check_filter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.check_filter_exact

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.check_warning_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.check_warning_filter

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.check_custom_renderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.check_custom_renderer

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.selects_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.selects_total

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.check_a11y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.check_a11y

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics05.check_ignore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics05.check_ignore
