/-
  Annex D.3 (SvelteStatic): axiom audit of the package 01-source-text-09, in the form of
  sec-annex-d-lean-checking. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
-/
import SvelteStatic.Pkg01SourceText09Source
import SvelteStatic.Pkg01SourceText09

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_nil

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_cons

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_append

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_map

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_warn

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanO_none

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanO_some

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanO_map

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_toList_map

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanC_none

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanC_some

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanO_bind

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkArguments

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkStores

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkMode

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkBinds

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkAwait

/-- info: 'SvelteStatic.Pkg01SourceText09.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_callDiags

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_walk

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkRunes

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkProps

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_dups

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_elementDiags

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg01SourceText09.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg01SourceText09.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.mem_base_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.severity_of_watched

/-- info: 'SvelteStatic.Pkg01SourceText09.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.mem_check_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.staticValue_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.staticValue_exists

/-- info: 'SvelteStatic.Pkg01SourceText09.staticValue_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.staticValue_unique

/-- info: 'SvelteStatic.Pkg01SourceText09.staticValue_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.staticValue_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.itemError_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.itemError_unique

/-- info: 'SvelteStatic.Pkg01SourceText09.namespaceOf_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.namespaceOf_none_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.shows_bool' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.shows_bool

/-- info: 'SvelteStatic.Pkg01SourceText09.shows_str' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.shows_str

/-- info: 'SvelteStatic.Pkg01SourceText09.not_bool_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.not_bool_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.not_str_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.not_str_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.booleanOption_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.booleanOption_ok

/-- info: 'SvelteStatic.Pkg01SourceText09.booleanOption_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.booleanOption_error

/-- info: 'SvelteStatic.Pkg01SourceText09.ite_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.ite_cases

/-- info: 'SvelteStatic.Pkg01SourceText09.readItem_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.readItem_error_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.readItems_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.readItems_error_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.readItems_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.readItems_ok_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.check_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.check_order

/-- info: 'SvelteStatic.Pkg01SourceText09.record_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.record_ok_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.itemError_iff_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.itemError_iff_read

/-- info: 'SvelteStatic.Pkg01SourceText09.rendererInvalid_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.rendererInvalid_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.invalidOptionValue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.invalidOptionValue_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.mem_checkOptionsElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.mem_checkOptionsElement_iff

/-- info: 'SvelteStatic.Pkg01SourceText09.options_at_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.options_at_top

/-- info: 'SvelteStatic.Pkg01SourceText09.options_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.options_nested

/-- info: 'SvelteStatic.Pkg01SourceText09.options_nested_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.options_nested_source

/-- info: 'SvelteStatic.Pkg01SourceText09.not_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.not_inv

/-- info: 'SvelteStatic.Pkg01SourceText09.options_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.options_rule

/-- info: 'SvelteStatic.Pkg01SourceText09.options_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText09.options_content
