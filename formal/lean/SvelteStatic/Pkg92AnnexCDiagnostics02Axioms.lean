/-
  Annex D.3 (SvelteStatic): axiom audit of the package 92-annex-c-diagnostics-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg92AnnexCDiagnostics02.lean`, `Pkg92AnnexCDiagnostics02Effective.lean` and
  `Pkg92AnnexCDiagnostics02Examples.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg92AnnexCDiagnostics02Examples

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.isSeparator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.isSeparator_eq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.asciiLower_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.asciiLower_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.asciiLowered_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.asciiLowered_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.roleTokens_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.roleTokens_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.roleTokens_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.roleTokens_other

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.attrTokens_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.attrTokens_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.tokenAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.tokenAt_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.ofList_drop2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.ofList_drop2

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.mem_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.mem_handlers

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.handles_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.handles_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.disabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.disabled_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.has_iff_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.has_iff_attr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.hidden_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.hidden_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.nonInteractive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.nonInteractive_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.static_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.static_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.semanticRole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.semanticRole_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.requires_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.requires_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.requires_aria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.requires_aria

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.regularAnc_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.regularAnc_elem

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.shadow_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.shadow_cons

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.head_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.head_cons

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.shadow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.shadow_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.head_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.head_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.regularAnc_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.regularAnc_classify

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.regularAnc_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.regularAnc_unique

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closestElement_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closestElement_unique

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closest_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closest_nil

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closest_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closest_here

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closest_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closest_skip

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closestGo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closestGo_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closestAncestorIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closestAncestorIn_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.closestAncestorIn_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.closestAncestorIn_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.a11yCheck_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.a11yCheck_count

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.oncePerToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.oncePerToken

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.oncePerToken_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.oncePerToken_rule

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.tokenHolds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.tokenHolds_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.role_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.role_tokens

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.no_abstract_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.no_abstract_role

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.unknown_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.unknown_role

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.unknownToken_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.unknownToken_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.redundant_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.redundant_disjoint

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.redundant_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.redundant_role

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.required_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.required_props

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.interactive_supports_focus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.interactive_supports_focus

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.interactive_not_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.interactive_not_presentation

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.dynamic_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.dynamic_static

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.interactive_to_noninteractive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.interactive_to_noninteractive

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.noninteractive_to_interactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.noninteractive_to_interactive

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.autofocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.autofocus

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.autofocus_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.autofocus_nearest

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.oncePerElement_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.oncePerElement_rule

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.figcaption_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.figcaption_parent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.role_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.role_plain

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.plain_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.plain_corr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.has_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.has_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.find?_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.find?_corr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.attr_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.attr_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.items_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.items_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.attrNames_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.attrNames_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.effectiveRole_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.effectiveRole_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.effectiveRole_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.effectiveRole_tokens

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.element_checks_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.element_checks_effective

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.effective_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.effective_any

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.effective_any_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.effective_any_false

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.click_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.click_events

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.noninteractive_tabindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.noninteractive_tabindex

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.noninteractive_interactions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.noninteractive_interactions

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.static_interactions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.static_interactions

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.elemIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.elemIn_mono

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.occNodes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.occNodes_sound

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.checkedElements_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.checkedElements_sound

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_attrTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_attrTokens

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_tokens

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_kelvin_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_kelvin_other

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_unknown_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_unknown_role

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_redundant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_redundant

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_redundant_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_redundant_nested

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_slot

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_nested_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_nested_slot

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_required

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_focus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_focus

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_conflicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_conflicts

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_closest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_closest

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_effective_uses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_effective_uses

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_sameButRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_sameButRole

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics02.example_interactions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics02.example_interactions
