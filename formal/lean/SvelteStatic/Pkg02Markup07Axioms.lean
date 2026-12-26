/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg02Markup07Command
import SvelteStatic.Pkg02Markup07Examples

/-- info: 'SvelteStatic.Pkg02Markup07.isDigit_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.isDigit_mem

/-- info: 'SvelteStatic.Pkg02Markup07.invalidName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.invalidName_iff

/-- info: 'SvelteStatic.Pkg02Markup07.starts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.starts_iff

/-- info: 'SvelteStatic.Pkg02Markup07.illegalColon_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.illegalColon_iff

/-- info: 'SvelteStatic.Pkg02Markup07.prefixChar_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.prefixChar_iff

/-- info: 'SvelteStatic.Pkg02Markup07.colon_not_prefix' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.colon_not_prefix

/-- info: 'SvelteStatic.Pkg02Markup07.prefix_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.prefix_unique

/-- info: 'SvelteStatic.Pkg02Markup07.unprefixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.unprefixed_unique

/-- info: 'SvelteStatic.Pkg02Markup07.take_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.take_prefix

/-- info: 'SvelteStatic.Pkg02Markup07.strip_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.strip_go

/-- info: 'SvelteStatic.Pkg02Markup07.stripPrefixes_unprefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.stripPrefixes_unprefixed

/-- info: 'SvelteStatic.Pkg02Markup07.notSelfClosable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.notSelfClosable_iff

/-- info: 'SvelteStatic.Pkg02Markup07.mem_plainAttrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_plainAttrs

/-- info: 'SvelteStatic.Pkg02Markup07.customTag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.customTag_iff

/-- info: 'SvelteStatic.Pkg02Markup07.quote_beq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.quote_beq

/-- info: 'SvelteStatic.Pkg02Markup07.regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.regular_iff

/-- info: 'SvelteStatic.Pkg02Markup07.exempt_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.exempt_form

/-- info: 'SvelteStatic.Pkg02Markup07.host_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.host_iff

/-- info: 'SvelteStatic.Pkg02Markup07.mem_dropThis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_dropThis

/-- info: 'SvelteStatic.Pkg02Markup07.dropThis_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.dropThis_same

/-- info: 'SvelteStatic.Pkg02Markup07.customTag_dropThis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.customTag_dropThis

/-- info: 'SvelteStatic.Pkg02Markup07.mem_xwarn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_xwarn

/-- info: 'SvelteStatic.Pkg02Markup07.mem_ite_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_ite_nil

/-- info: 'SvelteStatic.Pkg02Markup07.span_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.span_beq

/-- info: 'SvelteStatic.Pkg02Markup07.mem_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_elementDiags

/-- info: 'SvelteStatic.Pkg02Markup07.mem_bwarn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_bwarn

/-- info: 'SvelteStatic.Pkg02Markup07.mem_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_two

/-- info: 'SvelteStatic.Pkg02Markup07.finding_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.finding_code

/-- info: 'SvelteStatic.Pkg02Markup07.mem_ofBase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_ofBase

/-- info: 'SvelteStatic.Pkg02Markup07.mem_markupDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_markupDiags

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_nil

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_cons

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_append

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_flatMap

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_map

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_filterMap

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_warn

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.cleanO_none

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.cleanO_some

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.cleanO_map

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_toList_map

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.cleanC_none

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.cleanC_some

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.cleanO_bind

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_dups

/-- info: 'SvelteStatic.Pkg02Markup07.Clean.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Clean.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.nil

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.cons

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.append

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.flatMap

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.map

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.filterMap

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.warn

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.noneO

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.someO

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.noneC

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.someC

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.mapO

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.toListMap

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.validateFlat_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkValue_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.foldlM_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.validate_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.validateTagName_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.ite_error

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkStructure_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkElements_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkBindings_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkTags_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkBidi_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.wordDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.complexDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg02Markup07.Rules.rules_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Rules.rules_clean

/-- info: 'SvelteStatic.Pkg02Markup07.mem_specialNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_specialNames

/-- info: 'SvelteStatic.Pkg02Markup07.unknown_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.unknown_name

/-- info: 'SvelteStatic.Pkg02Markup07.known_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.known_name

/-- info: 'SvelteStatic.Pkg02Markup07.svelte_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.svelte_form

/-- info: 'SvelteStatic.Pkg02Markup07.unknown_svelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.unknown_svelte

/-- info: 'SvelteStatic.Pkg02Markup07.reports_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.reports_iff

/-- info: 'SvelteStatic.Pkg02Markup07.mem_zipIdx_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_zipIdx_iff

/-- info: 'SvelteStatic.Pkg02Markup07.mem_checkMarkup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_checkMarkup

/-- info: 'SvelteStatic.Pkg02Markup07.mem_checkMarkup_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_checkMarkup_other

/-- info: 'SvelteStatic.Pkg02Markup07.at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.at_iff

/-- info: 'SvelteStatic.Pkg02Markup07.error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.error_iff

/-- info: 'SvelteStatic.Pkg02Markup07.runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.runes_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_invalid_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_invalid_name_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_unquoted_sequence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_unquoted_sequence_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_invalid_sequence_expression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_invalid_sequence_expression_iff

/-- info: 'SvelteStatic.Pkg02Markup07.several_chunks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.several_chunks

/-- info: 'SvelteStatic.Pkg02Markup07.textarea_invalid_content_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.textarea_invalid_content_iff

/-- info: 'SvelteStatic.Pkg02Markup07.svelte_meta_invalid_tag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.svelte_meta_invalid_tag_iff

/-- info: 'SvelteStatic.Pkg02Markup07.svelte_meta_invalid_tag_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.svelte_meta_invalid_tag_source

/-- info: 'SvelteStatic.Pkg02Markup07.warning_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.warning_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_illegal_colon_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_illegal_colon_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_invalid_property_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_invalid_property_name_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_avoid_is_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_avoid_is_iff

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_quoted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_quoted_iff

/-- info: 'SvelteStatic.Pkg02Markup07.element_invalid_self_closing_tag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.element_invalid_self_closing_tag_iff

/-- info: 'SvelteStatic.Pkg02Markup07.component_name_lowercase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.component_name_lowercase_iff

/-- info: 'SvelteStatic.Pkg02Markup07.allowed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.allowed_source

/-- info: 'SvelteStatic.Pkg02Markup07.mem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_base

/-- info: 'SvelteStatic.Pkg02Markup07.attribute_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.attribute_duplicate_iff

/-- info: 'SvelteStatic.Pkg02Markup07.inTemplate_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.inTemplate_at

/-- info: 'SvelteStatic.Pkg02Markup07.slot_regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.slot_regular_iff

/-- info: 'SvelteStatic.Pkg02Markup07.fragAt_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.fragAt_nodes

/-- info: 'SvelteStatic.Pkg02Markup07.slot_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.slot_not_reported

/-- info: 'SvelteStatic.Pkg02Markup07.mem_attrDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_attrDiags

/-- info: 'SvelteStatic.Pkg02Markup07.mem_slotElements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.mem_slotElements

/-- info: 'SvelteStatic.Pkg02Markup07.Examples.one_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Examples.one_of

/-- info: 'SvelteStatic.Pkg02Markup07.Examples.source_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup07.Examples.source_example
