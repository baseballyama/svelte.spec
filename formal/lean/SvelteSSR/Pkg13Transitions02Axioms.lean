/-
  Annex D.7 (SvelteSSR), work package 13-transitions-02: axiom audit of server rendering without transition and animate directives,
  in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSSR.Pkg13Transitions02
import SvelteSSR.Pkg13Transitions02Examples

/-- info: 'SvelteSSR.Pkg13Transitions02.dropNodes_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.dropNodes_eq

/-- info: 'SvelteSSR.Pkg13Transitions02.dropBranches_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.dropBranches_eq

/-- info: 'SvelteSSR.Pkg13Transitions02.isMotion_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.isMotion_kind

/-- info: 'SvelteSSR.Pkg13Transitions02.isMotion_dir' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.isMotion_dir

/-- info: 'SvelteSSR.Pkg13Transitions02.lowerAttrs_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.lowerAttrs_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.drop_findSome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.drop_findSome

/-- info: 'SvelteSSR.Pkg13Transitions02.staticType_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.staticType_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.checkBindings_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.checkBindings_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.inPlace_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.inPlace_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.allText_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.allText_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.exprTag_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.exprTag_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.cleanWs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.cleanWs_eq

/-- info: 'SvelteSSR.Pkg13Transitions02.blank_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.blank_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.trimHead_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.trimHead_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.collapse_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.collapse_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.cleanOne_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.cleanOne_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.filterMap_congr'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.filterMap_congr'

/-- info: 'SvelteSSR.Pkg13Transitions02.cleanWs_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.cleanWs_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.dropElement_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.dropElement_form

/-- info: 'SvelteSSR.Pkg13Transitions02.dropElement_children' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.dropElement_children

/-- info: 'SvelteSSR.Pkg13Transitions02.dropSnippet_name' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.dropSnippet_name

/-- info: 'SvelteSSR.Pkg13Transitions02.snips_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.snips_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.groupOf_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.groupOf_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.filter_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.filter_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.notSnip_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.notSnip_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.notBlank_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.notBlank_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.notProp_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.notProp_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.frag_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.frag_succ

/-- info: 'SvelteSSR.Pkg13Transitions02.runs_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.runs_text

/-- info: 'SvelteSSR.Pkg13Transitions02.runs_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.runs_node

/-- info: 'SvelteSSR.Pkg13Transitions02.frag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.frag_step

/-- info: 'SvelteSSR.Pkg13Transitions02.specials_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.specials_step

/-- info: 'SvelteSSR.Pkg13Transitions02.decls_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.decls_step

/-- info: 'SvelteSSR.Pkg13Transitions02.inRun_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.inRun_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.partOf_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.partOf_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.runs_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.runs_step

/-- info: 'SvelteSSR.Pkg13Transitions02.node_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.node_component

/-- info: 'SvelteSSR.Pkg13Transitions02.node_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.node_boundary

/-- info: 'SvelteSSR.Pkg13Transitions02.node_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.node_dynamic

/-- info: 'SvelteSSR.Pkg13Transitions02.dynAttrs_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.dynAttrs_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.node_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.node_step

/-- info: 'SvelteSSR.Pkg13Transitions02.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.same

/-- info: 'SvelteSSR.Pkg13Transitions02.lowerComponent_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.lowerComponent_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.lowerInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.lowerInput_eq

/-- info: 'SvelteSSR.Pkg13Transitions02.lowerIn_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.lowerIn_drop

/-- info: 'SvelteSSR.Pkg13Transitions02.server_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.server_ignores

/-- info: 'SvelteSSR.Pkg13Transitions02.server_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.server_any

/-- info: 'SvelteSSR.Pkg13Transitions02.runSsr_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg13Transitions02.runSsr_any
