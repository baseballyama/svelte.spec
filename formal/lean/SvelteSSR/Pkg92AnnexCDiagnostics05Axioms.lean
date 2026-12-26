/-
  Annex D.7 (SvelteSSR), work package 92-annex-c-diagnostics-05: the axioms that the theorems of the package
  depend on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteSSR.Pkg92AnnexCDiagnostics05Examples

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.inPlace_mute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.inPlace_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.proj_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.proj_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.setText_mute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.setText_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.wsOnly_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.wsOnly_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.step1_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.step1_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.dropWhile_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.dropWhile_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.trimLead_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.trimLead_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.trimTrail_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.trimTrail_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.step5_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.step5_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.step7_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.step7_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.clean_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.clean_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.svgChild_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.svgChild_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.isSvgEl_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.isSvgEl_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.cls_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.cls_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.leaves_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.leaves_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.leavesL_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.leavesL_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.nnode_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.nnode_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.fragNs_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.fragNs_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.snippet_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.snippet_name

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.group_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.group_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.isTitle_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.isTitle_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.slotAttr_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.slotAttr_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.isContent_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.isContent_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.filter_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.filter_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.frag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.frag_step

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.specials_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.specials_step

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.decls_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.decls_step

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.takeWhile_mute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.takeWhile_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.parts_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.parts_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.runs_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.runs_text

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.runs_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.runs_node

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.inRun_mute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.inRun_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.runs_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.runs_step

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.checkComp_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.checkComp_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.passes_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.passes_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.foldrM_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.foldrM_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.node_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.node_step

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.mute_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.mute_all

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.resolve_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.resolve_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.lowerCo_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.lowerCo_mute

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.errors_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.errors_eq

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.a11y_not_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.a11y_not_error

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.compiles

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.lowered_silence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.lowered_silence

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.allSame_eqs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.allSame_eqs

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.outcome_silence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.outcome_silence

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.mem_a11yNames' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.mem_a11yNames

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.silent_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.silent_same

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.allSame_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.allSame_silent

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.silent_reports_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.silent_reports_none

/-- info: 'SvelteSSR.Pkg92AnnexCDiagnostics05.warning_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg92AnnexCDiagnostics05.warning_only
