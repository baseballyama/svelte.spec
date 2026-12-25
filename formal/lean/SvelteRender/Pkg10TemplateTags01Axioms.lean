/-
  Annex D.6 (SvelteRender): axiom audit of the work package 10-template-tags-01 (`Pkg10TemplateTags01*.lean`), in the
  form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteRender.Pkg10TemplateTags01Types

/-- info: 'SvelteRender.Pkg10TemplateTags01.eraseTypes_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.eraseTypes_map

/-- info: 'SvelteRender.Pkg10TemplateTags01.eraseTypes_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.eraseTypes_empty

/-- info: 'SvelteRender.Pkg10TemplateTags01.rendersInPlace_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.rendersInPlace_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.proj_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.proj_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.setText_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.setText_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.trimLeadN_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.trimLeadN_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.trimTrailN_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.trimTrailN_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.step5N_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.step5N_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.step7N_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.step7N_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.cleanN_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.cleanN_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.clsU_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.clsU_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.leaves_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.leaves_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.fragNs_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.fragNs_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.snippets_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.snippets_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.run_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.run_length

/-- info: 'SvelteRender.Pkg10TemplateTags01.run_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.run_parts

/-- info: 'SvelteRender.Pkg10TemplateTags01.filter_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.filter_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.titles_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.titles_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.runs_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.runs_other

/-- info: 'SvelteRender.Pkg10TemplateTags01.inRun_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.inRun_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.lower_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.lower_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.flatMap_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.flatMap_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.runOptions_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.runOptions_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.lowerComponent_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.lowerComponent_erase

/-- info: 'SvelteRender.Pkg10TemplateTags01.lowerComponent_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags01.lowerComponent_types
