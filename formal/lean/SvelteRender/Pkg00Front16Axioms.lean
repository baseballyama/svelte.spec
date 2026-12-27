/-
  Annex D.6 (SvelteRender), work package 00-front-16: axiom audit of the modules `SvelteRender/Pkg00Front16*.lean`
  (notation.tests.whitespace-insignificant), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem that is written in the modules is listed, in file order; those
  that the command `param` proves (SvelteStatic/Pkg00Front16Tool.lean) are used by the listed ones.
-/
import SvelteRender.Pkg00Front16Lower
import SvelteRender.Pkg00Front16Runs
import SvelteRender.Pkg00Front16Same
import SvelteRender.Pkg00Front16Types

/-- info: 'SvelteRender.Pkg00Front16.cleanWs_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.cleanWs_steps

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteRender.Lower.cleanWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteRender.Lower.cleanWs

/-- info: 'SvelteRender.Pkg00Front16.textRun_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.textRun_j

/-- info: 'SvelteRender.Pkg00Front16.attrValue_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.attrValue_j

/-- info: 'SvelteRender.Pkg00Front16.attrString_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.attrString_j

/-- info: 'SvelteRender.Pkg00Front16.classBase_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.classBase_j

/-- info: 'SvelteRender.Pkg00Front16.styleBase_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.styleBase_j

/-- info: 'SvelteRender.Pkg00Front16.attrStep_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.attrStep_j

/-- info: 'SvelteRender.Pkg00Front16.attrsOf_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.attrsOf_j

/-- info: 'SvelteRender.Pkg00Front16.snippetBinds_j' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.snippetBinds_j

/-- info: 'SvelteRender.Pkg00Front16.constBinds_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.constBinds_j

/-- info: 'SvelteRender.Pkg00Front16.fragScope_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.fragScope_j

/-- info: 'SvelteRender.Pkg00Front16.itemScope_j' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.itemScope_j

/-- info: 'SvelteRender.Pkg00Front16.eachKeys_j' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.eachKeys_j

/-- info: 'SvelteRender.Pkg00Front16.snippetScope_j' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.snippetScope_j

/-- info: 'SvelteRender.Pkg00Front16.propScope_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.propScope_j

/-- info: 'SvelteRender.Pkg00Front16.lookup_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.lookup_map

/-- info: 'SvelteRender.Pkg00Front16.snip_j' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.snip_j

/-- info: 'SvelteRender.Pkg00Front16.comp_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.comp_j

/-- info: 'SvelteRender.Pkg00Front16.mapM_args' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.mapM_args

/-- info: 'SvelteRender.Pkg00Front16.mapM_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.mapM_props

/-- info: 'SvelteRender.Pkg00Front16.jSnip_body' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jSnip_body

/-- info: 'SvelteRender.Pkg00Front16.jComp_body' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jComp_body

/-- info: 'SvelteRender.Pkg00Front16.rList_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.rList_j

/-- info: 'SvelteRender.Pkg00Front16.rNode_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.rNode_j

/-- info: 'SvelteRender.Pkg00Front16.render_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.render_j

/-- info: 'SvelteRender.Pkg00Front16.mList_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.mList_j

/-- info: 'SvelteRender.Pkg00Front16.mNode_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.mNode_j

/-- info: 'SvelteRender.Pkg00Front16.mount_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.mount_j

/-- info: 'SvelteRender.Pkg00Front16.uList_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.uList_j

/-- info: 'SvelteRender.Pkg00Front16.uNode_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.uNode_j

/-- info: 'SvelteRender.Pkg00Front16.update_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.update_j

/-- info: 'SvelteRender.Pkg00Front16.SameComp.name' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.SameComp.name

/-- info: 'SvelteRender.Pkg00Front16.SameComp.props' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.SameComp.props

/-- info: 'SvelteRender.Pkg00Front16.SameComp.fragment' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.SameComp.fragment

/-- info: 'SvelteRender.Pkg00Front16.snippets_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.snippets_iff

/-- info: 'SvelteRender.Pkg00Front16.state_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.state_iff

/-- info: 'SvelteRender.Pkg00Front16.moves_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.moves_of

/-- info: 'SvelteRender.Pkg00Front16.renderCall_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.renderCall_moves

/-- info: 'SvelteRender.Pkg00Front16.unify_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.unify_moves

/-- info: 'SvelteRender.Pkg00Front16.lower_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.lower_moves

/-- info: 'SvelteRender.Pkg00Front16.lowerAll_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.lowerAll_cons

/-- info: 'SvelteRender.Pkg00Front16.lowerAll_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.lowerAll_same

/-- info: 'SvelteRender.Pkg00Front16.progOf_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.progOf_same

/-- info: 'SvelteRender.Pkg00Front16.OracleText.evaluate' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.OracleText.evaluate

/-- info: 'SvelteRender.Pkg00Front16.OracleText.bindPattern' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.OracleText.bindPattern

/-- info: 'SvelteRender.Pkg00Front16.OracleText.bindParameters' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.OracleText.bindParameters

/-- info: 'SvelteRender.Pkg00Front16.OracleText.ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.OracleText.ctx

/-- info: 'SvelteRender.Pkg00Front16.oracle_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.oracle_text

/-- info: 'SvelteRender.Pkg00Front16.ctx_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.ctx_text

/-- info: 'SvelteRender.Pkg00Front16.render_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.render_same

/-- info: 'SvelteRender.Pkg00Front16.mount_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.mount_same

/-- info: 'SvelteRender.Pkg00Front16.update_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.update_same

/-- info: 'SvelteRender.Pkg00Front16.runRender_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.runRender_eq

/-- info: 'SvelteRender.Pkg00Front16.ite_j' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.ite_j

/-- info: 'SvelteRender.Pkg00Front16.hasBound_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.hasBound_j

/-- info: 'SvelteRender.Pkg00Front16.hasBoundL_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.hasBoundL_j

/-- info: 'SvelteRender.Pkg00Front16.boundSites_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.boundSites_j

/-- info: 'SvelteRender.Pkg00Front16.boundSite_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.boundSite_j

/-- info: 'SvelteRender.Pkg00Front16.eventScope_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.eventScope_j

/-- info: 'SvelteRender.Pkg00Front16.stepsOf_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.stepsOf_j

/-- info: 'SvelteRender.Pkg00Front16.names_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.names_same

/-- info: 'SvelteRender.Pkg00Front16.runRender_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.runRender_in

/-- info: 'SvelteRender.Pkg00Front16.renderIn_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.renderIn_same

/-- info: 'SvelteRender.Pkg00Front16.runRender_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.runRender_same

/-- info: 'SvelteRender.Pkg00Front16.jL_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jL_map

/-- info: 'SvelteRender.Pkg00Front16.jPart_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jPart_comp

/-- info: 'SvelteRender.Pkg00Front16.jVal_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jVal_comp

/-- info: 'SvelteRender.Pkg00Front16.jAttr_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jAttr_comp

/-- info: 'SvelteRender.Pkg00Front16.jPart_fun' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jPart_fun

/-- info: 'SvelteRender.Pkg00Front16.jAttr_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jAttr_fun

/-- info: 'SvelteRender.Pkg00Front16.jN_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jN_comp

/-- info: 'SvelteRender.Pkg00Front16.jL_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jL_comp

/-- info: 'SvelteRender.Pkg00Front16.jSnip_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.jSnip_comp

/-- info: 'SvelteRender.Pkg00Front16.noPos_move' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front16.noPos_move

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteRender.RNode_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteRender.RNode_map

/-- info: 'SvelteStatic.Pkg00Front16.part_j' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.part_j

/-- info: 'SvelteStatic.Pkg00Front16.val_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.val_j

/-- info: 'SvelteStatic.Pkg00Front16.attr_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.attr_j

/-- info: 'SvelteStatic.Pkg00Front16.node_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.node_j

/-- info: 'SvelteStatic.Pkg00Front16.nodes_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nodes_j

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteRender.SnipDef.mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteRender.SnipDef.mk
