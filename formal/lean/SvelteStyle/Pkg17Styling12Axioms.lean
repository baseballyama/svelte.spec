/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling12Examples

/-- info: 'SvelteStyle.Pkg17Styling12.sheetsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.sheetsL_append

/-- info: 'SvelteStyle.Pkg17Styling12.stripL_append'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.stripL_append'

/-- info: 'SvelteStyle.Pkg17Styling12.inHead_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inHead_append

/-- info: 'SvelteStyle.Pkg17Styling12.inBody_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inBody_append

/-- info: 'SvelteStyle.Pkg17Styling12.inHead_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inHead_text

/-- info: 'SvelteStyle.Pkg17Styling12.inBody_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inBody_text

/-- info: 'SvelteStyle.Pkg17Styling12.special_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.special_ne

/-- info: 'SvelteStyle.Pkg17Styling12.inHead_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inHead_elem

/-- info: 'SvelteStyle.Pkg17Styling12.inBody_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inBody_elem

/-- info: 'SvelteStyle.Pkg17Styling12.inHead_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inHead_head

/-- info: 'SvelteStyle.Pkg17Styling12.inBody_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.inBody_head

/-- info: 'SvelteStyle.Pkg17Styling12.showsL_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsL_silent

/-- info: 'SvelteStyle.Pkg17Styling12.loud_reg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.loud_reg

/-- info: 'SvelteStyle.Pkg17Styling12.showsL_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsL_filter

/-- info: 'SvelteStyle.Pkg17Styling12.showsL_unfilter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsL_unfilter

/-- info: 'SvelteStyle.Pkg17Styling12.clean_loud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.clean_loud

/-- info: 'SvelteStyle.Pkg17Styling12.showsL_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsL_clean

/-- info: 'SvelteStyle.Pkg17Styling12.plainPL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.plainPL_append

/-- info: 'SvelteStyle.Pkg17Styling12.plain_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.plain_scope

/-- info: 'SvelteStyle.Pkg17Styling12.rList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.rList_append

/-- info: 'SvelteStyle.Pkg17Styling12.rList_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.rList_one

/-- info: 'SvelteStyle.Pkg17Styling12.raw_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.raw_kids

/-- info: 'SvelteStyle.Pkg17Styling12.scriptKids_scope' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.scriptKids_scope

/-- info: 'SvelteStyle.Pkg17Styling12.raw_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.raw_text

/-- info: 'SvelteStyle.Pkg17Styling12.local_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.local_style

/-- info: 'SvelteStyle.Pkg17Styling12.local_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.local_script

/-- info: 'SvelteStyle.Pkg17Styling12.frag_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.frag_shows

/-- info: 'SvelteStyle.Pkg17Styling12.heads_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.heads_shows

/-- info: 'SvelteStyle.Pkg17Styling12.runs_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.runs_shows

/-- info: 'SvelteStyle.Pkg17Styling12.node_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.node_shows

/-- info: 'SvelteStyle.Pkg17Styling12.branches_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.branches_shows

/-- info: 'SvelteStyle.Pkg17Styling12.lowProg_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.lowProg_comp

/-- info: 'SvelteStyle.Pkg17Styling12.render_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.render_shows

/-- info: 'SvelteStyle.Pkg17Styling12.mapR_healthy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mapR_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.mList_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mList_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.mNode_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mNode_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.uList_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.uList_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.uNode_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.uNode_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.mount_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mount_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.update_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.update_healthy

/-- info: 'SvelteStyle.Pkg17Styling12.steps_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.steps_view

/-- info: 'SvelteStyle.Pkg17Styling12.page_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.page_shows

/-- info: 'SvelteStyle.Pkg17Styling12.update_sheets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.update_sheets

/-- info: 'SvelteStyle.Pkg17Styling12.showsF_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsF_aux

/-- info: 'SvelteStyle.Pkg17Styling12.showsH_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsH_aux

/-- info: 'SvelteStyle.Pkg17Styling12.showsL_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsL_aux

/-- info: 'SvelteStyle.Pkg17Styling12.showsI_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsI_aux

/-- info: 'SvelteStyle.Pkg17Styling12.showsF_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.showsF_unique

/-- info: 'SvelteStyle.Pkg17Styling12.if_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.if_shown

/-- info: 'SvelteStyle.Pkg17Styling12.if_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.if_hidden

/-- info: 'SvelteStyle.Pkg17Styling12.page_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.page_applied

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.nil

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.cons

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.append

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.flatMap

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.map

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.filterMap

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.warn

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.noneO

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.someO

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.noneC

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.someC

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.mapO

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.toListMap

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.validateFlat_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkValue_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.foldlM_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.validate_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkCompileOptions_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.validateTagName_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.ite_error

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.readCustomElement_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkOptionsAttributes_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkCustomElementProps_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkStructure_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkPlacement_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkAutoClosed_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkElements_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.validateBindTarget_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkBindings_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkRuneUsage_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkTags_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkCustomRenderer_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkTypeScript_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkBidi_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.ignoreWordCode_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.wordDiags_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkIgnoreWords_clean

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.rules_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.rules_css

/-- info: 'SvelteStyle.Pkg17Styling12.Clean.checkAll_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Clean.checkAll_css

/-- info: 'SvelteStyle.Pkg17Styling12.nested_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.nested_content

/-- info: 'SvelteStyle.Pkg17Styling12.nested_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.nested_brace

/-- info: 'SvelteStyle.Pkg17Styling12.nested_self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.nested_self_closing

/-- info: 'SvelteStyle.Pkg17Styling12.any_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.any_content

/-- info: 'SvelteStyle.Pkg17Styling12.css_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.css_errors

/-- info: 'SvelteStyle.Pkg17Styling12.unused_selectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.unused_selectors

/-- info: 'SvelteStyle.Pkg17Styling12.dSheetsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.dSheetsL_append

/-- info: 'SvelteStyle.Pkg17Styling12.rawText_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.rawText_append

/-- info: 'SvelteStyle.Pkg17Styling12.rawText_norm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.rawText_norm

/-- info: 'SvelteStyle.Pkg17Styling12.dSheets_norm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.dSheets_norm

/-- info: 'SvelteStyle.Pkg17Styling12.dSheetsL_norm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.dSheetsL_norm

/-- info: 'SvelteStyle.Pkg17Styling12.rawText_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.rawText_dom

/-- info: 'SvelteStyle.Pkg17Styling12.name_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.name_style

/-- info: 'SvelteStyle.Pkg17Styling12.dSheets_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.dSheets_dom

/-- info: 'SvelteStyle.Pkg17Styling12.dSheetsL_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.dSheetsL_dom

/-- info: 'SvelteStyle.Pkg17Styling12.server_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.server_shows

/-- info: 'SvelteStyle.Pkg17Styling12.Written.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Written.append

/-- info: 'SvelteStyle.Pkg17Styling12.Written.plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.Written.plain

/-- info: 'SvelteStyle.Pkg17Styling12.written_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.written_node

/-- info: 'SvelteStyle.Pkg17Styling12.written_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.written_list

/-- info: 'SvelteStyle.Pkg17Styling12.server_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.server_written

/-- info: 'SvelteStyle.Pkg17Styling12.mark_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mark_iff

/-- info: 'SvelteStyle.Pkg17Styling12.mark_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mark_stable

/-- info: 'SvelteStyle.Pkg17Styling12.mark_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.mark_runs

/-- info: 'SvelteStyle.Pkg17Styling12.All.contains_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.contains_occurs

/-- info: 'SvelteStyle.Pkg17Styling12.All.in_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.in_nil

/-- info: 'SvelteStyle.Pkg17Styling12.All.in_frag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.in_frag

/-- info: 'SvelteStyle.Pkg17Styling12.All.in_getD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.in_getD

/-- info: 'SvelteStyle.Pkg17Styling12.All.in_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.in_from

/-- info: 'SvelteStyle.Pkg17Styling12.All.in_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.in_sub

/-- info: 'SvelteStyle.Pkg17Styling12.All.okL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.okL_append

/-- info: 'SvelteStyle.Pkg17Styling12.All.okL_script' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.okL_script

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_bind

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_pure

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_throw

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_lift

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_alloc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_alloc

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_register' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_register

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_group' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_group

/-- info: 'SvelteStyle.Pkg17Styling12.All.runs_foldr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.runs_foldr

/-- info: 'SvelteStyle.Pkg17Styling12.All.local_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.local_raw

/-- info: 'SvelteStyle.Pkg17Styling12.All.all_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.all_ok

/-- info: 'SvelteStyle.Pkg17Styling12.All.allProg_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.allProg_ok

/-- info: 'SvelteStyle.Pkg17Styling12.All.textsL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.textsL_mem

/-- info: 'SvelteStyle.Pkg17Styling12.All.made_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.made_raw

/-- info: 'SvelteStyle.Pkg17Styling12.All.made_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.made_ok

/-- info: 'SvelteStyle.Pkg17Styling12.All.madeL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.madeL_ok

/-- info: 'SvelteStyle.Pkg17Styling12.All.items_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.items_ok

/-- info: 'SvelteStyle.Pkg17Styling12.All.sheets_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.sheets_texts

/-- info: 'SvelteStyle.Pkg17Styling12.All.sheetsL_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.sheetsL_texts

/-- info: 'SvelteStyle.Pkg17Styling12.All.childText_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.childText_append

/-- info: 'SvelteStyle.Pkg17Styling12.All.childText_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.childText_strip

/-- info: 'SvelteStyle.Pkg17Styling12.All.strip_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.strip_sub

/-- info: 'SvelteStyle.Pkg17Styling12.All.stripL_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.stripL_sub

/-- info: 'SvelteStyle.Pkg17Styling12.All.specials_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.specials_sub

/-- info: 'SvelteStyle.Pkg17Styling12.All.specialsL_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.specialsL_sub

/-- info: 'SvelteStyle.Pkg17Styling12.All.sheetsL_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.sheetsL_flatMap

/-- info: 'SvelteStyle.Pkg17Styling12.All.page_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.page_sub

/-- info: 'SvelteStyle.Pkg17Styling12.All.reach_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.reach_made

/-- info: 'SvelteStyle.Pkg17Styling12.All.every_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.every_text

/-- info: 'SvelteStyle.Pkg17Styling12.All.every_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.every_sheet

/-- info: 'SvelteStyle.Pkg17Styling12.All.server_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStyle.Pkg17Styling12.All.server_every
