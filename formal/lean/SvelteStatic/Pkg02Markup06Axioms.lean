/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg02Markup06Command
import SvelteStatic.Pkg02Markup06Scripts
import SvelteStatic.Pkg02Markup06Examples
import SvelteStatic.Pkg02Markup06Errors

/-- info: 'SvelteStatic.Pkg02Markup06.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_append

/-- info: 'SvelteStatic.Pkg02Markup06.closeTo_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closeTo_pending

/-- info: 'SvelteStatic.Pkg02Markup06.entered_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.entered_other

/-- info: 'SvelteStatic.Pkg02Markup06.autoClosed_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.autoClosed_leaf

/-- info: 'SvelteStatic.Pkg02Markup06.autoClosed_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.autoClosed_cons

/-- info: 'SvelteStatic.Pkg02Markup06.inner_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.inner_cons

/-- info: 'SvelteStatic.Pkg02Markup06.tags_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tags_cons

/-- info: 'SvelteStatic.Pkg02Markup06.tags_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tags_element

/-- info: 'SvelteStatic.Pkg02Markup06.tags_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tags_block

/-- info: 'SvelteStatic.Pkg02Markup06.Of.frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Of.frag

/-- info: 'SvelteStatic.Pkg02Markup06.entered_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.entered_same

/-- info: 'SvelteStatic.Pkg02Markup06.Of.around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Of.around

/-- info: 'SvelteStatic.Pkg02Markup06.form_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.form_beq

/-- info: 'SvelteStatic.Pkg02Markup06.regular_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.regular_beq

/-- info: 'SvelteStatic.Pkg02Markup06.ending_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.ending_beq

/-- info: 'SvelteStatic.Pkg02Markup06.opens_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.opens_eq

/-- info: 'SvelteStatic.Pkg02Markup06.own_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.own_leaf

/-- info: 'SvelteStatic.Pkg02Markup06.run_cons_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_cons_ok

/-- info: 'SvelteStatic.Pkg02Markup06.run_append_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_append_ok

/-- info: 'SvelteStatic.Pkg02Markup06.entered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.entered_eq

/-- info: 'SvelteStatic.Pkg02Markup06.run_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_tags

/-- info: 'SvelteStatic.Pkg02Markup06.closing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closing_eq

/-- info: 'SvelteStatic.Pkg02Markup06.charOf_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.charOf_nat

/-- info: 'SvelteStatic.Pkg02Markup06.string_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.string_inj

/-- info: 'SvelteStatic.Pkg02Markup06.white_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.white_space

/-- info: 'SvelteStatic.Pkg02Markup06.closes_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closes_str

/-- info: 'SvelteStatic.Pkg02Markup06.endTagName_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.endTagName_eq

/-- info: 'SvelteStatic.Pkg02Markup06.fragments_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.fragments_eq

/-- info: 'SvelteStatic.Pkg02Markup06.occurs_of_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.occurs_of_frag

/-- info: 'SvelteStatic.Pkg02Markup06.listOf_of_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.listOf_of_frag

/-- info: 'SvelteStatic.Pkg02Markup06.around_endTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.around_endTag

/-- info: 'SvelteStatic.Pkg02Markup06.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.source_eq

/-- info: 'SvelteStatic.Pkg02Markup06.implicit_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.implicit_cases

/-- info: 'SvelteStatic.Pkg02Markup06.tagged_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tagged_form

/-- info: 'SvelteStatic.Pkg02Markup06.options_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.options_name

/-- info: 'SvelteStatic.Pkg02Markup06.tagged_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tagged_name

/-- info: 'SvelteStatic.Pkg02Markup06.element_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.element_name

/-- info: 'SvelteStatic.Pkg02Markup06.closing_of_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closing_of_construct

/-- info: 'SvelteStatic.Pkg02Markup06.Under.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Under.mono

/-- info: 'SvelteStatic.Pkg02Markup06.fragAt_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.fragAt_under

/-- info: 'SvelteStatic.Pkg02Markup06.Among.under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Among.under

/-- info: 'SvelteStatic.Pkg02Markup06.under_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.under_of_visit

/-- info: 'SvelteStatic.Pkg02Markup06.visit_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.visit_child

/-- info: 'SvelteStatic.Pkg02Markup06.visited_of_child' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.visited_of_child

/-- info: 'SvelteStatic.Pkg02Markup06.visits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.visits_iff

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.nil

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.cons

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.append

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.flatMap

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.map

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.filterMap

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.warn

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.noneO

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.someO

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.noneC

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.someC

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.mapO

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.toListMap

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.validateFlat_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkValue_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.foldlM_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.validate_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.validateTagName_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.ite_error

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkStructure_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkElements_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkBindings_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkTags_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkBidi_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.wordDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.complexDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup06.Clean.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.Clean.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg02Markup06.endsWalk_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.endsWalk_iff

/-- info: 'SvelteStatic.Pkg02Markup06.enclosing_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.enclosing_step

/-- info: 'SvelteStatic.Pkg02Markup06.reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.reach_iff

/-- info: 'SvelteStatic.Pkg02Markup06.reach_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.reach_split

/-- info: 'SvelteStatic.Pkg02Markup06.reach_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.reach_boundary

/-- info: 'SvelteStatic.Pkg02Markup06.reach_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.reach_nearest

/-- info: 'SvelteStatic.Pkg02Markup06.mem_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.mem_elementPlacement

/-- info: 'SvelteStatic.Pkg02Markup06.significantText_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.significantText_iff

/-- info: 'SvelteStatic.Pkg02Markup06.textPlacement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.textPlacement_iff

/-- info: 'SvelteStatic.Pkg02Markup06.slot_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.slot_of

/-- info: 'SvelteStatic.Pkg02Markup06.mem_checkPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.mem_checkPlacement

/-- info: 'SvelteStatic.Pkg02Markup06.placement_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.placement_error

/-- info: 'SvelteStatic.Pkg02Markup06.placement_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.placement_warning

/-- info: 'SvelteStatic.Pkg02Markup06.mem_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.mem_rules

/-- info: 'SvelteStatic.Pkg02Markup06.mem_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.mem_checkAll

/-- info: 'SvelteStatic.Pkg02Markup06.not_autoClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.not_autoClosed

/-- info: 'SvelteStatic.Pkg02Markup06.not_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.not_placement

/-- info: 'SvelteStatic.Pkg02Markup06.node_invalid_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.node_invalid_placement_iff

/-- info: 'SvelteStatic.Pkg02Markup06.node_invalid_placement_ssr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.node_invalid_placement_ssr_iff

/-- info: 'SvelteStatic.Pkg02Markup06.misplaced_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.misplaced_element

/-- info: 'SvelteStatic.Pkg02Markup06.mem_textParents' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.mem_textParents

/-- info: 'SvelteStatic.Pkg02Markup06.text_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.text_placement

/-- info: 'SvelteStatic.Pkg02Markup06.ancestor_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.ancestor_error

/-- info: 'SvelteStatic.Pkg02Markup06.block_downgrades' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.block_downgrades

/-- info: 'SvelteStatic.Pkg02Markup06.custom_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.custom_child

/-- info: 'SvelteStatic.Pkg02Markup06.custom_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.custom_parent

/-- info: 'SvelteStatic.Pkg02Markup06.reset_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.reset_entries

/-- info: 'SvelteStatic.Pkg02Markup06.custom_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.custom_between

/-- info: 'SvelteStatic.Pkg02Markup06.template_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.template_parent

/-- info: 'SvelteStatic.Pkg02Markup06.template_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.template_children

/-- info: 'SvelteStatic.Pkg02Markup06.template_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.template_only

/-- info: 'SvelteStatic.Pkg02Markup06.top_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.top_level

/-- info: 'SvelteStatic.Pkg02Markup06.root_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.root_element

/-- info: 'SvelteStatic.Pkg02Markup06.boundary_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.boundary_ends

/-- info: 'SvelteStatic.Pkg02Markup06.boundary_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.boundary_inside

/-- info: 'SvelteStatic.Pkg02Markup06.boundary_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.boundary_text

/-- info: 'SvelteStatic.Pkg02Markup06.nested_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.nested_warnings

/-- info: 'SvelteStatic.Pkg02Markup06.own_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.own_warnings

/-- info: 'SvelteStatic.Pkg02Markup06.start_tag_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.start_tag_warning

/-- info: 'SvelteStatic.Pkg02Markup06.own_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.own_implicit

/-- info: 'SvelteStatic.Pkg02Markup06.warning_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.warning_implicit

/-- info: 'SvelteStatic.Pkg02Markup06.element_implicitly_closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.element_implicitly_closed_iff

/-- info: 'SvelteStatic.Pkg02Markup06.handleStartTag_closes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.handleStartTag_closes

/-- info: 'SvelteStatic.Pkg02Markup06.handleStartTag_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.handleStartTag_cases

/-- info: 'SvelteStatic.Pkg02Markup06.closeTo_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closeTo_ok

/-- info: 'SvelteStatic.Pkg02Markup06.handleEndTag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.handleEndTag_iff

/-- info: 'SvelteStatic.Pkg02Markup06.step_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.step_last

/-- info: 'SvelteStatic.Pkg02Markup06.last_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.last_iff

/-- info: 'SvelteStatic.Pkg02Markup06.run_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_out

/-- info: 'SvelteStatic.Pkg02Markup06.run_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_split

/-- info: 'SvelteStatic.Pkg02Markup06.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_cons

/-- info: 'SvelteStatic.Pkg02Markup06.source_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.source_warnings

/-- info: 'SvelteStatic.Pkg02Markup06.warning_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.warning_start

/-- info: 'SvelteStatic.Pkg02Markup06.warning_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.warning_end

/-- info: 'SvelteStatic.Pkg02Markup06.mem_structureDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.mem_structureDiags

/-- info: 'SvelteStatic.Pkg02Markup06.tiled_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tiled_match

/-- info: 'SvelteStatic.Pkg02Markup06.tiled_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tiled_mem

/-- info: 'SvelteStatic.Pkg02Markup06.part_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.part_trans

/-- info: 'SvelteStatic.Pkg02Markup06.part_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.part_within

/-- info: 'SvelteStatic.Pkg02Markup06.part_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.part_split

/-- info: 'SvelteStatic.Pkg02Markup06.script_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.script_closed

/-- info: 'SvelteStatic.Pkg02Markup06.script_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.script_parts

/-- info: 'SvelteStatic.Pkg02Markup06.nullable_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.nullable_closed

/-- info: 'SvelteStatic.Pkg02Markup06.element_not_nullable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.element_not_nullable

/-- info: 'SvelteStatic.Pkg02Markup06.element_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.element_lt

/-- info: 'SvelteStatic.Pkg02Markup06.construct_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.construct_root

/-- info: 'SvelteStatic.Pkg02Markup06.script_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.script_item

/-- info: 'SvelteStatic.Pkg02Markup06.tiled_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.tiled_apart

/-- info: 'SvelteStatic.Pkg02Markup06.element_outside_scripts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.element_outside_scripts

/-- info: 'SvelteStatic.Pkg02Markup06.element_not_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.element_not_ignored

/-- info: 'SvelteStatic.Pkg02Markup06.warning_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.warning_reported

/-- info: 'SvelteStatic.Pkg02Markup06.ssr_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.ssr_reported

/-- info: 'SvelteStatic.Pkg02Markup06.closes_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closes_table

/-- info: 'SvelteStatic.Pkg02Markup06.forbids_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.forbids_iff

/-- info: 'SvelteStatic.Pkg02Markup06.violates_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.violates_table

/-- info: 'SvelteStatic.Pkg02Markup06.closeTo_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closeTo_error

/-- info: 'SvelteStatic.Pkg02Markup06.handleEndTag_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.handleEndTag_error

/-- info: 'SvelteStatic.Pkg02Markup06.run_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.run_error

/-- info: 'SvelteStatic.Pkg02Markup06.closing_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.closing_error_iff

/-- info: 'SvelteStatic.Pkg02Markup06.error_irregular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup06.error_irregular
