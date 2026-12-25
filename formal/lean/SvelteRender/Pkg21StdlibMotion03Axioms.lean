/-
  The axioms of the theorems of work package 21-stdlib-motion-03 in SvelteRender
  (formal/lean/README.md, sec-annex-d-lean-checking).
-/
import SvelteRender.Pkg21StdlibMotion03Examples

/-- info: 'SvelteRender.Pkg21StdlibMotion03.star_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.star_run
/-- info: 'SvelteRender.Pkg21StdlibMotion03.isWs_dig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.isWs_dig
/-- info: 'SvelteRender.Pkg21StdlibMotion03.ne_minus' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.ne_minus
/-- info: 'SvelteRender.Pkg21StdlibMotion03.match_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.match_unit
/-- info: 'SvelteRender.Pkg21StdlibMotion03.takeWhile_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.takeWhile_all
/-- info: 'SvelteRender.Pkg21StdlibMotion03.parseFloat_numeral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.parseFloat_numeral
/-- info: 'SvelteRender.Pkg21StdlibMotion03.split_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.split_unit
/-- info: 'SvelteRender.Pkg21StdlibMotion03.squash_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.squash_append
/-- info: 'SvelteRender.Pkg21StdlibMotion03.squash_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.squash_blank
/-- info: 'SvelteRender.Pkg21StdlibMotion03.blank_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.blank_empty
/-- info: 'SvelteRender.Pkg21StdlibMotion03.blank_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.blank_space
/-- info: 'SvelteRender.Pkg21StdlibMotion03.squash_tok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.squash_tok
/-- info: 'SvelteRender.Pkg21StdlibMotion03.squash_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.squash_value
/-- info: 'SvelteRender.Pkg21StdlibMotion03.squash_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.squash_decl
/-- info: 'SvelteRender.Pkg21StdlibMotion03.spells_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.spells_text
/-- info: 'SvelteRender.Pkg21StdlibMotion03.lit0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.lit0
/-- info: 'SvelteRender.Pkg21StdlibMotion03.lit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.lit1
/-- info: 'SvelteRender.Pkg21StdlibMotion03.lit5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.lit5
/-- info: 'SvelteRender.Pkg21StdlibMotion03.lit400' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.lit400
/-- info: 'SvelteRender.Pkg21StdlibMotion03.bind_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.bind_eff
/-- info: 'SvelteRender.Pkg21StdlibMotion03.call_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.call_eff
/-- info: 'SvelteRender.Pkg21StdlibMotion03.eff_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.eff_default
/-- info: 'SvelteRender.Pkg21StdlibMotion03.params_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.params_default
/-- info: 'SvelteRender.Pkg21StdlibMotion03.params_default_crossfade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.params_default_crossfade
/-- info: 'SvelteRender.Pkg21StdlibMotion03.own_easing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.own_easing
/-- info: 'SvelteRender.Pkg21StdlibMotion03.seqV_undef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.seqV_undef
/-- info: 'SvelteRender.Pkg21StdlibMotion03.exec_ifs_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.exec_ifs_set
/-- info: 'SvelteRender.Pkg21StdlibMotion03.exec_ifs_dur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.exec_ifs_dur
/-- info: 'SvelteRender.Pkg21StdlibMotion03.draw_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.draw_shape
/-- info: 'SvelteRender.Pkg21StdlibMotion03.config_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.config_shape
/-- info: 'SvelteRender.Pkg21StdlibMotion03.fade_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.fade_config
/-- info: 'SvelteRender.Pkg21StdlibMotion03.blur_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.blur_config
/-- info: 'SvelteRender.Pkg21StdlibMotion03.fly_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.fly_config
/-- info: 'SvelteRender.Pkg21StdlibMotion03.scale_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.scale_config
/-- info: 'SvelteRender.Pkg21StdlibMotion03.eval_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.eval_still
/-- info: 'SvelteRender.Pkg21StdlibMotion03.exec_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.exec_still
/-- info: 'SvelteRender.Pkg21StdlibMotion03.get_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.get_mem
/-- info: 'SvelteRender.Pkg21StdlibMotion03.reference_still' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.reference_still
/-- info: 'SvelteRender.Pkg21StdlibMotion03.call_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.call_still
/-- info: 'SvelteRender.Pkg21StdlibMotion03.computed_at_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.computed_at_call
/-- info: 'SvelteRender.Pkg21StdlibMotion03.crossfade_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.crossfade_returns
/-- info: 'SvelteRender.Pkg21StdlibMotion03.computed_at_call_crossfade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.computed_at_call_crossfade
/-- info: 'SvelteRender.Pkg21StdlibMotion03.base_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.base_val
/-- info: 'SvelteRender.Pkg21StdlibMotion03.spells_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.spells_base
/-- info: 'SvelteRender.Pkg21StdlibMotion03.blank_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.blank_nl
/-- info: 'SvelteRender.Pkg21StdlibMotion03.spells_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.spells_comma
/-- info: 'SvelteRender.Pkg21StdlibMotion03.fade_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.fade_css
/-- info: 'SvelteRender.Pkg21StdlibMotion03.blur_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.blur_css
/-- info: 'SvelteRender.Pkg21StdlibMotion03.fly_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.fly_css
/-- info: 'SvelteRender.Pkg21StdlibMotion03.scale_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.scale_css
/-- info: 'SvelteRender.Pkg21StdlibMotion03.Length.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.Length.split
/-- info: 'SvelteRender.Pkg21StdlibMotion03.Length.eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.Length.eff
/-- info: 'SvelteRender.Pkg21StdlibMotion03.css_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.css_unit
/-- info: 'SvelteRender.Pkg21StdlibMotion03.Examples.six5_wf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.Examples.six5_wf
/-- info: 'SvelteRender.Pkg21StdlibMotion03.Examples.late_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion03.Examples.late_read
