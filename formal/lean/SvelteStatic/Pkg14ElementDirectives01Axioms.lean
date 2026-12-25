/-
  Annex D.3 (SvelteStatic): axiom audit of the package 14-element-directives-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg14ElementDirectives01Walk.lean`,
  `Pkg14ElementDirectives01Scope.lean`,
  `Pkg14ElementDirectives01Clean.lean`,
  `Pkg14ElementDirectives01.lean`,
  `Pkg14ElementDirectives01Rules.lean`,
  `Pkg14ElementDirectives01Counts.lean`,
  `Pkg14ElementDirectives01Command.lean`,
  `Pkg14ElementDirectives01Examples.lean`
  is listed here, in file order.
-/

import SvelteStatic.Pkg14ElementDirectives01Walk
import SvelteStatic.Pkg14ElementDirectives01Scope
import SvelteStatic.Pkg14ElementDirectives01Clean
import SvelteStatic.Pkg14ElementDirectives01
import SvelteStatic.Pkg14ElementDirectives01Rules
import SvelteStatic.Pkg14ElementDirectives01Counts
import SvelteStatic.Pkg14ElementDirectives01Command
import SvelteStatic.Pkg14ElementDirectives01Examples

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.scopeIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.scopeIn_mono

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.seen_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.seen_visit

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.seen_of_scopeIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.seen_of_scopeIn

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.within_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.within_mono

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.within_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.within_self

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.within_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.within_of_visit

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.elementScope_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.elementScope_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.segmentChars_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.segmentChars_spec

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.segmentChars_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.segmentChars_plain

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_reference

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.nameRef_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.nameRef_scope

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_innermost

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.resolve_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.resolve_frame

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.find_idents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.find_idents

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.each_context_shadows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.each_context_shadows

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.snippet_parameter_shadows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.snippet_parameter_shadows

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.const_shadows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.const_shadows

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.fragDecls_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.fragDecls_frames

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_nil

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_cons

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_append

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_flatMap

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_map

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_filterMap

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_warn

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanO_none

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanO_some

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanO_map

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_toList_map

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanC_none

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanC_some

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanO_bind

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanC_checkDeclaredName' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkDollarNames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkArguments

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_storeDiags

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkStores

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkDollarSnippets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkImportsExports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkMode

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkBinds

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_callDiags

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_walk

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkRunes

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkProps

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkAssignments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkScriptWarnings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkNonReactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_checkOptionsElement_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_checkOptionsElement_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_checkComponentWide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_dups

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.clean_legacyElementDiags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.singleExpression_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.singleExpression_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.isNone_iff_notSingle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.isNone_iff_notSingle

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.notSingle_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.notSingle_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.badStyleModifiers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.badStyleModifiers_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.kind_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.kind_beq

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.styleTest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.styleTest_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_directiveDiags_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_directiveDiags_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_elementDiags_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.arrowOperand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.arrowOperand_eq

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_binds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_binds_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.nodeFrags_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.nodeFrags_role

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_forbidden_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_forbidden_frags

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_checkAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_checkAwait_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.sameKey_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.sameKey_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.attrKey_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.attrKey_span

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.filterMap_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.filterMap_split

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_laterDuplicates_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_laterDuplicates_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_checkAttributeDuplicates_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_checkAttributeDuplicates_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.severity_of_watched

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_base_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.mem_check_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.missing_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.missing_name

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.missing_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.missing_name_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.invalidValue_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.invalidValue_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.invalid_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.invalid_value

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.invalid_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.invalid_value_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.on_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.on_component

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.on_component_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.on_component_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.style_modifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.style_modifier

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.style_modifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.style_modifier_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.style_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.style_duplicate

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.duplicate_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.style_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.style_duplicate_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.style_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.style_case

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.style_attribute_no_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.style_attribute_no_conflict

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.not_plain_style' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.not_plain_style

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.illegal_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.illegal_await

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_position

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.illegal_await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.illegal_await_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.await_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.await_disabled

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.withTrees_await' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.withTrees_await

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_await

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.attach_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.attach_await

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.attach_component_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.attach_component_sequence

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.attach_component_paren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.attach_component_paren

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.attach_sequence_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.attach_sequence_accepted

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.directive_sequence_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.directive_sequence_accepted

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.sameBinding_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.sameBinding_self

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_occ

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_non_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_non_reactive

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.use_not_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.use_not_unused

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.isEmpty_mid' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.isEmpty_mid

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.value_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.value_irrelevant

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.attach_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.attach_irrelevant

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.actionBindings_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.actionBindings_use

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.Examples.inTemplate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.Examples.inTemplate_iff

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.Examples.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.Examples.distinct

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.Examples.notTop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.Examples.notTop

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.Examples.inT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.Examples.inT

/-- info: 'SvelteStatic.Pkg14ElementDirectives01.Examples.onlyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg14ElementDirectives01.Examples.onlyAt
