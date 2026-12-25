/-
  Annex D.3 (SvelteStatic): axiom audit of the theorems about the accessibility diagnostics
  (SvelteStatic/A11yTheorems.lean, sec-annex-d-static-a11y). Each `#guard_msgs` fails the build if
  a theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx` or `Lean.ofReduceBool`. Every theorem of
  SvelteStatic/A11yTheorems.lean is listed here, in its order.
-/
import SvelteStatic.A11yTheorems

open SvelteCore SvelteStatic.A11y

/-- info: 'SvelteStatic.A11y.ariaAttributes_length' does not depend on any axioms -/
#guard_msgs in #print axioms ariaAttributes_length

/-- info: 'SvelteStatic.A11y.ariaAttributeNames_nodup' does not depend on any axioms -/
#guard_msgs in #print axioms ariaAttributeNames_nodup

/-- info: 'SvelteStatic.A11y.ariaAttributes_tokens' depends on axioms: [propext] -/
#guard_msgs in #print axioms ariaAttributes_tokens

/-- info: 'SvelteStatic.A11y.globalAriaProperties_aria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms globalAriaProperties_aria

/-- info: 'SvelteStatic.A11y.ariaRoles_sizes' does not depend on any axioms -/
#guard_msgs in #print axioms ariaRoles_sizes

/-- info: 'SvelteStatic.A11y.ariaRoles_nodup' does not depend on any axioms -/
#guard_msgs in #print axioms ariaRoles_nodup

/-- info: 'SvelteStatic.A11y.presentationRoles_nonInteractive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms presentationRoles_nonInteractive

/-- info: 'SvelteStatic.A11y.supportedRows_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supportedRows_partition

/-- info: 'SvelteStatic.A11y.supportedRows_aria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supportedRows_aria

/-- info: 'SvelteStatic.A11y.requiredProperties_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requiredProperties_supported

/-- info: 'SvelteStatic.A11y.implicitRoles_aria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms implicitRoles_aria

/-- info: 'SvelteStatic.A11y.interactiveElements_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interactiveElements_disjoint

/-- info: 'SvelteStatic.A11y.semanticRoleRows_aria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms semanticRoleRows_aria

/-- info: 'SvelteStatic.A11y.handlers_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handlers_sub

/-- info: 'SvelteStatic.A11y.interactiveRoleExceptions_roles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interactiveRoleExceptions_roles

/-- info: 'SvelteStatic.A11y.autofillTokens_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms autofillTokens_disjoint

/-- info: 'SvelteStatic.A11y.rules_partition' depends on axioms: [propext] -/
#guard_msgs in #print axioms rules_partition

/-- info: 'SvelteStatic.A11y.a11yCode_warning' does not depend on any axioms -/
#guard_msgs in #print axioms a11yCode_warning

/-- info: 'SvelteStatic.A11y.rule_code_ne_typeId' does not depend on any axioms -/
#guard_msgs in #print axioms rule_code_ne_typeId

/-- info: 'SvelteStatic.A11y.rule_code_surjective' does not depend on any axioms -/
#guard_msgs in #print axioms rule_code_surjective

/-- info: 'SvelteStatic.A11y.splitRunsGo_ne_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms splitRunsGo_ne_nil

/-- info: 'SvelteStatic.A11y.splitRunsGo_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitRunsGo_chars

/-- info: 'SvelteStatic.A11y.toNat_ofNat_valid' depends on axioms: [propext] -/
#guard_msgs in #print axioms toNat_ofNat_valid

/-- info: 'SvelteStatic.A11y.asciiLowerChar_not_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asciiLowerChar_not_upper

/-- info: 'SvelteStatic.A11y.splitRunsGo_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms splitRunsGo_true

/-- info: 'SvelteStatic.A11y.head_dropWhile_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms head_dropWhile_false

/-- info: 'SvelteStatic.A11y.takeWhile_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms takeWhile_true

/-- info: 'SvelteStatic.A11y.length_dropWhile_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms length_dropWhile_le

/-- info: 'SvelteStatic.A11y.splitAt_splitRunsGo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitAt_splitRunsGo

/-- info: 'SvelteStatic.A11y.splitRunsGo_nosep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitRunsGo_nosep

/-- info: 'SvelteStatic.A11y.splitRunsGo_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitRunsGo_sep

/-- info: 'SvelteStatic.A11y.dropWhile_append_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dropWhile_append_of

/-- info: 'SvelteStatic.A11y.splitAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitAt_eq

/-- info: 'SvelteStatic.A11y.splitRuns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitRuns_iff

/-- info: 'SvelteStatic.A11y.splitAt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitAt_unique

/-- info: 'SvelteStatic.A11y.roleTokens_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roleTokens_spec

/-- info: 'SvelteStatic.A11y.roleTokens_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roleTokens_chars

/-- info: 'SvelteStatic.A11y.effectiveRole_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms effectiveRole_spec

/-- info: 'SvelteStatic.A11y.has_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms has_iff

/-- info: 'SvelteStatic.A11y.attr_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms attr_name

/-- info: 'SvelteStatic.A11y.has_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms has_congr

/-- info: 'SvelteStatic.A11y.interactivity_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interactivity_names

/-- info: 'SvelteStatic.A11y.isValidAutocomplete_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isValidAutocomplete_trivial

/-- info: 'SvelteStatic.A11y.attrHolds_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms attrHolds_dynamic

/-- info: 'SvelteStatic.A11y.elementHolds_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elementHolds_dynamic

/-- info: 'SvelteStatic.A11y.imgRedundantAlt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms imgRedundantAlt_iff

/-- info: 'SvelteStatic.A11y.imgRedundantAlt_not_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms imgRedundantAlt_not_hidden

/-- info: 'SvelteStatic.A11y.attrHolds_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms attrHolds_lower

/-- info: 'SvelteStatic.A11y.tokensOf_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tokensOf_lower

/-- info: 'SvelteStatic.A11y.mem_elementWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_elementWarnings

/-- info: 'SvelteStatic.A11y.nodup_tagged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodup_tagged

/-- info: 'SvelteStatic.A11y.zipIdx_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zipIdx_pairwise

/-- info: 'SvelteStatic.A11y.nodup_elementWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodup_elementWarnings

/-- info: 'SvelteStatic.A11y.count_le_one_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_le_one_of_nodup

/-- info: 'SvelteStatic.A11y.reports_elementWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reports_elementWarnings

/-- info: 'SvelteStatic.A11y.reports_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reports_unique

/-- info: 'SvelteStatic.A11y.elementRule_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elementRule_once

/-- info: 'SvelteStatic.A11y.occNodes_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occNodes_all

/-- info: 'SvelteStatic.A11y.checkedElements_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkedElements_form

/-- info: 'SvelteStatic.A11y.ignoreData_of_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ignoreData_of_not

/-- info: 'SvelteStatic.A11y.takeWhile_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms takeWhile_snoc

/-- info: 'SvelteStatic.A11y.takeWhile_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms takeWhile_all

/-- info: 'SvelteStatic.A11y.applyingIgnores_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms applyingIgnores_cons

/-- info: 'SvelteStatic.A11y.occNodes_cot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occNodes_cot

/-- info: 'SvelteStatic.A11y.occNodes_append_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occNodes_append_gen

/-- info: 'SvelteStatic.A11y.occNodes_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occNodes_split

/-- info: 'SvelteStatic.A11y.occNodes_inherit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occNodes_inherit

/-- info: 'SvelteStatic.A11y.occElement_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occElement_children

/-- info: 'SvelteStatic.A11y.mem_a11yWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_a11yWarnings

/-- info: 'SvelteStatic.A11y.a11yWarnings_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yWarnings_module

/-- info: 'SvelteStatic.A11y.rendererModule_unset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rendererModule_unset

/-- info: 'SvelteStatic.A11y.rendererModule_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rendererModule_true

/-- info: 'SvelteStatic.A11y.a11yWarnings_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yWarnings_scope

/-- info: 'SvelteStatic.A11y.a11yWarnings_not_typeId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yWarnings_not_typeId

/-- info: 'SvelteStatic.A11y.a11yWarnings_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yWarnings_ignored

/-- info: 'SvelteStatic.A11y.a11yWarnings_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yWarnings_mode

/-- info: 'SvelteStatic.A11y.ignored_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ignored_nil

/-- info: 'SvelteStatic.A11y.a11yCheck_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yCheck_eq

/-- info: 'SvelteStatic.A11y.a11yCheck_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yCheck_options

/-- info: 'SvelteStatic.A11y.a11yCheck_renderer_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a11yCheck_renderer_module

/-- info: 'SvelteStatic.A11y.mem_a11yReported' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_a11yReported

/-- info: 'SvelteStatic.A11y.example_redundant_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example_redundant_twice

/-- info: 'SvelteStatic.A11y.example_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example_effective

/-- info: 'SvelteStatic.A11y.example_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example_kelvin

/-- info: 'SvelteStatic.A11y.example_prototype_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example_prototype_names

/-- info: 'SvelteStatic.A11y.example_exact_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example_exact_name

/-- info: 'SvelteStatic.A11y.example_ignore_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example_ignore_figure
