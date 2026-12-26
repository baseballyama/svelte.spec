/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the axioms that the theorems use. Only the axioms of
  Lean's core library occur: propext, Classical.choice and Quot.sound.
-/
import SvelteRender.Pkg05DerivedEffects08Rounds
import SvelteRender.Pkg05DerivedEffects08Context
import SvelteRender.Pkg05DerivedEffects08Binding

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Ext.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Ext.refl

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Ext.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Ext.trans

/-- info: 'SvelteRender.Pkg05DerivedEffects08.ext_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.ext_set

/-- info: 'SvelteRender.Pkg05DerivedEffects08.set_ver' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.set_ver

/-- info: 'SvelteRender.Pkg05DerivedEffects08.set_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.set_val

/-- info: 'SvelteRender.Pkg05DerivedEffects08.set_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.set_other

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stale_iff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.fresh_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.fresh_iff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stale_snap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stale_snap

/-- info: 'SvelteRender.Pkg05DerivedEffects08.past_snap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.past_snap

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Past.ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Past.ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stale_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stale_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stale_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stale_set

/-- info: 'SvelteRender.Pkg05DerivedEffects08.exp_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.exp_congr

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Made.past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Made.past

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Made.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Made.ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effL_append

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effN_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effN_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effL_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effL_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execOk_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execOk_nil

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execOk_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execOk_seq

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execS_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execS_ok

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execL_ok

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execL_append

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execL_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execL_runs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.repN_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.repN_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.repL_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.repL_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.script_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.script_ok

/-- info: 'SvelteRender.Pkg05DerivedEffects08.script_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.script_keeps

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effL_defs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effL_defs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_eff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_eff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Keeps.trav' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Keeps.trav

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.joinN_rep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.joinN_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.joinL_rep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.joinL_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_doc

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_doc

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_doc

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_doc

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_ext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_doc

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_doc

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_eff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_eff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Keeps.userL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Keeps.userL

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.roundN_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.roundN_ok

/-- info: 'SvelteRender.Pkg05DerivedEffects08.flushN_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.flushN_ok

/-- info: 'SvelteRender.Pkg05DerivedEffects08.reach_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.reach_rep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Ord.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Ord.after

/-- info: 'SvelteRender.Pkg05DerivedEffects08.ord_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.ord_append

/-- info: 'SvelteRender.Pkg05DerivedEffects08.bef_irrefl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.bef_irrefl

/-- info: 'SvelteRender.Pkg05DerivedEffects08.AllT.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.AllT.append

/-- info: 'SvelteRender.Pkg05DerivedEffects08.AllT.ord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.AllT.ord

/-- info: 'SvelteRender.Pkg05DerivedEffects08.goodF_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.goodF_nil

/-- info: 'SvelteRender.Pkg05DerivedEffects08.good_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.good_nil

/-- info: 'SvelteRender.Pkg05DerivedEffects08.good_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.good_text

/-- info: 'SvelteRender.Pkg05DerivedEffects08.prefix_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.prefix_pos

/-- info: 'SvelteRender.Pkg05DerivedEffects08.not_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.not_prefix

/-- info: 'SvelteRender.Pkg05DerivedEffects08.places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.places

/-- info: 'SvelteRender.Pkg05DerivedEffects08.goodF_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.goodF_cons

/-- info: 'SvelteRender.Pkg05DerivedEffects08.good_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.good_inst

/-- info: 'SvelteRender.Pkg05DerivedEffects08.good_arm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.good_arm

/-- info: 'SvelteRender.Pkg05DerivedEffects08.good_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.good_swap

/-- info: 'SvelteRender.Pkg05DerivedEffects08.prefix_arm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.prefix_arm

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopN_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopN_tag

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopL_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopL_tag

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopN_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopN_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopL_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopL_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_tag

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_tag

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_tag

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_tag

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_good

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Quiet.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Quiet.append

/-- info: 'SvelteRender.Pkg05DerivedEffects08.quiet_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.quiet_nil

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopN_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopN_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopL_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopL_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stop_userEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stop_userEv

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopN_notext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopN_notext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopL_notext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopL_notext

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_ev

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_ev

/-- info: 'SvelteRender.Pkg05DerivedEffects08.topsL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.topsL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.topsN_join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.topsN_join

/-- info: 'SvelteRender.Pkg05DerivedEffects08.topsL_join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.topsL_join

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_runs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_runs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Waits.imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Waits.imp

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_waits

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_waits

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_waits

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_waits

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execS_notRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execS_notRun

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execL_notRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execL_notRun

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_notRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_notRun

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_notRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_notRun

/-- info: 'SvelteRender.Pkg05DerivedEffects08.dirtyL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.dirtyL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.dirtyN_tops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.dirtyN_tops

/-- info: 'SvelteRender.Pkg05DerivedEffects08.dirtyL_tops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.dirtyL_tops

/-- info: 'SvelteRender.Pkg05DerivedEffects08.metL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.metL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_pre

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_pre

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_stay

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_stay

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stayN_tops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stayN_tops

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stayL_tops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stayL_tops

/-- info: 'SvelteRender.Pkg05DerivedEffects08.ownL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.ownL_mem

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopN_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopN_all

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stopL_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stopL_all

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effN_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effN_own

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effL_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effL_own

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_stops

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_stops

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_insts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_insts

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_insts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_insts

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_insts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_insts

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_insts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_insts

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instsN_join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instsN_join

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instsL_join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instsL_join

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_insts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_insts

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_insts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_insts

/-- info: 'SvelteRender.Pkg05DerivedEffects08.flush_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.flush_rounds

/-- info: 'SvelteRender.Pkg05DerivedEffects08.flush_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.flush_first

/-- info: 'SvelteRender.Pkg05DerivedEffects08.run_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.run_rounds

/-- info: 'SvelteRender.Pkg05DerivedEffects08.writes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.writes_ok

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execS_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execS_init

/-- info: 'SvelteRender.Pkg05DerivedEffects08.evs_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.evs_init

/-- info: 'SvelteRender.Pkg05DerivedEffects08.stmt_evs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.stmt_evs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.code_evs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.code_evs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.pre_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.pre_init

/-- info: 'SvelteRender.Pkg05DerivedEffects08.start_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.start_evs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effN_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effN_made

/-- info: 'SvelteRender.Pkg05DerivedEffects08.effL_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.effL_made

/-- info: 'SvelteRender.Pkg05DerivedEffects08.repN_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.repN_made

/-- info: 'SvelteRender.Pkg05DerivedEffects08.repL_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.repL_made

/-- info: 'SvelteRender.Pkg05DerivedEffects08.deps_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.deps_read

/-- info: 'SvelteRender.Pkg05DerivedEffects08.round_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.round_ord

/-- info: 'SvelteRender.Pkg05DerivedEffects08.pre_timing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.pre_timing

/-- info: 'SvelteRender.Pkg05DerivedEffects08.mount_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.mount_quiet

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_clean

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_clean

/-- info: 'SvelteRender.Pkg05DerivedEffects08.waits_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.waits_dirty

/-- info: 'SvelteRender.Pkg05DerivedEffects08.waits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.waits_run

/-- info: 'SvelteRender.Pkg05DerivedEffects08.mount_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.mount_runs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.created_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.created_runs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.update_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.update_dom

/-- info: 'SvelteRender.Pkg05DerivedEffects08.update_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.update_runs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.order_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.order_component

/-- info: 'SvelteRender.Pkg05DerivedEffects08.topsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.topsL_append

/-- info: 'SvelteRender.Pkg05DerivedEffects08.script_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.script_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execS_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execS_stay

/-- info: 'SvelteRender.Pkg05DerivedEffects08.execL_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.execL_stay

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instN_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instN_stay

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instL_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instL_stay

/-- info: 'SvelteRender.Pkg05DerivedEffects08.mount_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.mount_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.compN_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.compN_at

/-- info: 'SvelteRender.Pkg05DerivedEffects08.compL_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.compL_at

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instsN_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instsN_at

/-- info: 'SvelteRender.Pkg05DerivedEffects08.instsL_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.instsL_at

/-- info: 'SvelteRender.Pkg05DerivedEffects08.below_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.below_self

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Keeps.eff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Keeps.eff

/-- info: 'SvelteRender.Pkg05DerivedEffects08.repN_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.repN_own

/-- info: 'SvelteRender.Pkg05DerivedEffects08.repL_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.repL_own

/-- info: 'SvelteRender.Pkg05DerivedEffects08.class_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.class_child

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userN_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userN_same

/-- info: 'SvelteRender.Pkg05DerivedEffects08.userL_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.userL_same

/-- info: 'SvelteRender.Pkg05DerivedEffects08.class_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.class_destroyed

/-- info: 'SvelteRender.Pkg05DerivedEffects08.class_unmount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.class_unmount

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travN_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travN_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.travL_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.travL_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.due_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.due_run

/-- info: 'SvelteRender.Pkg05DerivedEffects08.created_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.created_nested

/-- info: 'SvelteRender.Pkg05DerivedEffects08.flush_settles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.flush_settles

/-- info: 'SvelteRender.Pkg05DerivedEffects08.flush_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.flush_next

/-- info: 'SvelteRender.Pkg05DerivedEffects08.round_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.round_pre

/-- info: 'SvelteRender.Pkg05DerivedEffects08.next_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.next_round

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Creates.of_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Creates.of_init

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Creates.of_reaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Creates.of_reaction

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Creates.rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Creates.rs

/-- info: 'SvelteRender.Pkg05DerivedEffects08.derived_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.derived_start

/-- info: 'SvelteRender.Pkg05DerivedEffects08.derived_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.derived_context

/-- info: 'SvelteRender.Pkg05DerivedEffects08.derived_first_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.derived_first_read

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.shown_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.shown_step

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.sync_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.sync_eq

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.sync_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.sync_shown

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.assign_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.assign_step

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.set_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.set_step

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.setS_der' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.setS_der

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.run_inv

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.mount_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.mount_inv

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.runs_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.runs_inv

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.reflects

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.dependsOn_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.dependsOn_deps

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.sets_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.sets_run

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.sets_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.sets_fresh

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.input_overrides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.input_overrides

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.upd_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.upd_dep

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.input_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.input_reset

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.sets_sver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.sets_sver

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.input_reset_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.input_reset_source

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.BE.toX_below' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.BE.toX_below

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.BE.toX_eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.BE.toX_eval

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.graph_acyclic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.graph_acyclic

/-- info: 'SvelteRender.Pkg05DerivedEffects08.Bind.graph_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg05DerivedEffects08.Bind.graph_strict
