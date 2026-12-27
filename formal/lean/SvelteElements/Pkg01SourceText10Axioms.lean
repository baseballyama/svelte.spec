/-
  Annex D.12 (SvelteElements): axiom audit of the package 01-source-text-10, in the form of
  sec-annex-d-lean-checking. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
-/
import SvelteElements.Pkg01SourceText10Examples

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.nil

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.cons

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.append

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.flatMap

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.map

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.filterMap

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.warn

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.noneO

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.someO

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.noneC

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.someC

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.mapO

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.toListMap

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.validateFlat_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkValue_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.foldlM_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.validate_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkCompileOptions_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkRuneUsage_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkCustomElementProps_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkStructure_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkPlacement_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkAutoClosed_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkElements_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.validateBindTarget_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkBindings_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkTags_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkCustomRenderer_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkTypeScript_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkBidi_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.ignoreWordCode_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.wordDiags_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.checkIgnoreWords_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.complexDiags_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.ruleDiags_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.nodesDiags_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.nodeDiags_clean

/-- info: 'SvelteElements.Pkg01SourceText10.XClean.mem_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.XClean.mem_rules

/-- info: 'SvelteElements.Pkg01SourceText10.isTagNameChar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.isTagNameChar_iff

/-- info: 'SvelteElements.Pkg01SourceText10.matchesTagName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.matchesTagName_iff

/-- info: 'SvelteElements.Pkg01SourceText10.reserved_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.reserved_match

/-- info: 'SvelteElements.Pkg01SourceText10.validateTagName_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.validateTagName_some_iff

/-- info: 'SvelteElements.Pkg01SourceText10.no_tagError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.no_tagError_iff

/-- info: 'SvelteElements.Pkg01SourceText10.key_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.key_beq

/-- info: 'SvelteElements.Pkg01SourceText10.propNamed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.propNamed_iff

/-- info: 'SvelteElements.Pkg01SourceText10.propNamed_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.propNamed_none

/-- info: 'SvelteElements.Pkg01SourceText10.readCustomElement_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.readCustomElement_eq

/-- info: 'SvelteElements.Pkg01SourceText10.tagStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.tagStep_iff

/-- info: 'SvelteElements.Pkg01SourceText10.tagStep_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.tagStep_none

/-- info: 'SvelteElements.Pkg01SourceText10.propsStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.propsStep_iff

/-- info: 'SvelteElements.Pkg01SourceText10.shadowStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.shadowStep_iff

/-- info: 'SvelteElements.Pkg01SourceText10.not_plain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.not_plain_iff

/-- info: 'SvelteElements.Pkg01SourceText10.objectStep_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.objectStep_error_iff

/-- info: 'SvelteElements.Pkg01SourceText10.readCustomElement_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.readCustomElement_error_iff

/-- info: 'SvelteElements.Pkg01SourceText10.valueError_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.valueError_unique

/-- info: 'SvelteElements.Pkg01SourceText10.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.valid_iff

/-- info: 'SvelteElements.Pkg01SourceText10.ok_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.ok_false

/-- info: 'SvelteElements.Pkg01SourceText10.value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.value_iff

/-- info: 'SvelteElements.Pkg01SourceText10.ceError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.ceError_iff

/-- info: 'SvelteElements.Pkg01SourceText10.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.rejected

/-- info: 'SvelteElements.Pkg01SourceText10.one_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.one_code

/-- info: 'SvelteElements.Pkg01SourceText10.invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.invalid_iff

/-- info: 'SvelteElements.Pkg01SourceText10.boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.boolean

/-- info: 'SvelteElements.Pkg01SourceText10.non_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.non_object

/-- info: 'SvelteElements.Pkg01SourceText10.object_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.object_shape

/-- info: 'SvelteElements.Pkg01SourceText10.tagname_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.tagname_iff

/-- info: 'SvelteElements.Pkg01SourceText10.text_with_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.text_with_expression

/-- info: 'SvelteElements.Pkg01SourceText10.reserved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.reserved_iff

/-- info: 'SvelteElements.Pkg01SourceText10.props_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.props_iff

/-- info: 'SvelteElements.Pkg01SourceText10.shadow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.shadow_iff

/-- info: 'SvelteElements.Pkg01SourceText10.no_code_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.no_code_iff

/-- info: 'SvelteElements.Pkg01SourceText10.Setting.attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Setting.attr

/-- info: 'SvelteElements.Pkg01SourceText10.Setting.isCe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Setting.isCe_iff

/-- info: 'SvelteElements.Pkg01SourceText10.Setting.errors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Setting.errors_iff

/-- info: 'SvelteElements.Pkg01SourceText10.Setting.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Setting.accepts

/-- info: 'SvelteElements.Pkg01SourceText10.null_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.null_valid

/-- info: 'SvelteElements.Pkg01SourceText10.null_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.null_accepted

/-- info: 'SvelteElements.Pkg01SourceText10.null_configures_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.null_configures_nothing

/-- info: 'SvelteElements.Pkg01SourceText10.object_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.object_valid_iff

/-- info: 'SvelteElements.Pkg01SourceText10.object_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.object_valid

/-- info: 'SvelteElements.Pkg01SourceText10.valid_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.valid_object

/-- info: 'SvelteElements.Pkg01SourceText10.empty_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.empty_tag

/-- info: 'SvelteElements.Pkg01SourceText10.ceOption_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.ceOption_of

/-- info: 'SvelteElements.Pkg01SourceText10.Setting.option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Setting.option

/-- info: 'SvelteElements.Pkg01SourceText10.Setting.reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Setting.reset

/-- info: 'SvelteElements.Pkg01SourceText10.Examples.setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Examples.setting

/-- info: 'SvelteElements.Pkg01SourceText10.Examples.empty_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText10.Examples.empty_example
