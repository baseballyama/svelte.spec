/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-nest,
  sec-annex-d-async-row08-destroy): axiom audit. Each `#guard_msgs` fails the build if a theorem of
  the files `Row08Nest.lean`, `Row08Destroy.lean` and `Row08bExe.lean` depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every
  theorem of those files is listed here: 65, the 55 stated theorems and the 10
  fields of the structures of propositions `NestWF`, `RInv` and `AbInv`
  (sec-annex-d-lean-checking, sec-annex-d-async-row08-nest, sec-annex-d-async-row08-destroy).
-/
import SvelteAsync.Row08bExe

/-- info: 'SvelteAsync.Full.Row08.NestWF.bpar_lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.NestWF.bpar_lt

/-- info: 'SvelteAsync.Full.Row08.NestWF.tmpl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.NestWF.tmpl

/-- info: 'SvelteAsync.Full.Row08.NestWF.reads' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.NestWF.reads

/-- info: 'SvelteAsync.Full.Row08.RInv.chain' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.chain

/-- info: 'SvelteAsync.Full.Row08.RInv.vis0' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.vis0

/-- info: 'SvelteAsync.Full.Row08.RInv.visS' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.visS

/-- info: 'SvelteAsync.Full.Row08.AbInv.sound' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.AbInv.sound

/-- info: 'SvelteAsync.Full.Row08.AbInv.log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.AbInv.log

/-- info: 'SvelteAsync.Full.Row08.AbInv.cmt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.AbInv.cmt

/-- info: 'SvelteAsync.Full.Row08.AbInv.destroyed' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.AbInv.destroyed

/-- info: 'SvelteAsync.Full.Row08.banc_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.banc_trans

/-- info: 'SvelteAsync.Full.Row08.banc_root' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.banc_root

/-- info: 'SvelteAsync.Full.Row08.banc_zero' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.banc_zero

/-- info: 'SvelteAsync.Full.Row08.bencl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.bencl_sound

/-- info: 'SvelteAsync.Full.Row08.bencl_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.bencl_complete

/-- info: 'SvelteAsync.Full.Row08.bencl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.bencl_iff

/-- info: 'SvelteAsync.Full.Row08.hidB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hidB_iff

/-- info: 'SvelteAsync.Full.Row08.hb_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hb_spec

/-- info: 'SvelteAsync.Full.Row08.heb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.heb_spec

/-- info: 'SvelteAsync.Full.Row08.heb_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.heb_all

/-- info: 'SvelteAsync.Full.Row08.ancU_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ancU_trans

/-- info: 'SvelteAsync.Full.Row08.nest_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nest_scoped

/-- info: 'SvelteAsync.Full.Row08.renderN_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.renderN_erase

/-- info: 'SvelteAsync.Full.Row08.renderN_aw_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.renderN_aw_val

/-- info: 'SvelteAsync.Full.Row08.chain_tail' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.chain_tail

/-- info: 'SvelteAsync.Full.Row08.chain_ancU' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.chain_ancU

/-- info: 'SvelteAsync.Full.Row08.chain_banc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.chain_banc

/-- info: 'SvelteAsync.Full.Row08.chain_banc_inv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.chain_banc_inv

/-- info: 'SvelteAsync.Full.Row08.hid_curB_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hid_curB_false

/-- info: 'SvelteAsync.Full.Row08.curU_rev' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.curU_rev

/-- info: 'SvelteAsync.Full.Row08.anc_in_rev'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.anc_in_rev'

/-- info: 'SvelteAsync.Full.Row08.hidden_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hidden_pos

/-- info: 'SvelteAsync.Full.Row08.RInv.hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.hidden

/-- info: 'SvelteAsync.Full.Row08.RInv.push_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.push_skip

/-- info: 'SvelteAsync.Full.Row08.RInv.pop_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.pop_skip

/-- info: 'SvelteAsync.Full.Row08.RInv.pop0' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.RInv.pop0

/-- info: 'SvelteAsync.Full.Row08.renderN_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.renderN_marks

/-- info: 'SvelteAsync.Full.Row08.tMarks_aw_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.tMarks_aw_lt

/-- info: 'SvelteAsync.Full.Row08.row08_nest_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_nest_dom

/-- info: 'SvelteAsync.Full.Row08.zreach_failed_eb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.zreach_failed_eb

/-- info: 'SvelteAsync.Full.Row08.row08_nest_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_nest_failed

/-- info: 'SvelteAsync.Full.Row08.row08_nest_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_nest_commit

/-- info: 'SvelteAsync.Full.Row08.mem_logAborts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_logAborts

/-- info: 'SvelteAsync.Full.Row08.fresh_wi_rid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.fresh_wi_rid

/-- info: 'SvelteAsync.Full.Row08.yreach_wi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.yreach_wi

/-- info: 'SvelteAsync.Full.Row08.yreach_zreach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.yreach_zreach

/-- info: 'SvelteAsync.Full.Row08.zstep_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.zstep_log

/-- info: 'SvelteAsync.Full.Row08.mem_destroyedBy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_destroyedBy

/-- info: 'SvelteAsync.Full.Row08.yreach_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.yreach_ab

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_signal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_signal

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_abort

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_withdrawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_withdrawn

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_only

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_reason' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_reason

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_reason_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_reason_error

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_any

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_user_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_user_frame

/-- info: 'SvelteAsync.Full.Row08.row08_destroy_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_destroy_nest

/-- info: 'SvelteAsync.Full.Row08.strErr_lawful' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.strErr_lawful

/-- info: 'SvelteAsync.Full.Row08.nestedPar_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nestedPar_lt

/-- info: 'SvelteAsync.Full.Row08.nested_nestWF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nested_nestWF

/-- info: 'SvelteAsync.Full.Row08.nestedAsy_nestWF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nestedAsy_nestWF

/-- info: 'SvelteAsync.Full.Row08.nested_heb' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nested_heb

/-- info: 'SvelteAsync.Full.Row08.encl_eq_bencl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.encl_eq_bencl

/-- info: 'SvelteAsync.Full.Row08.fparams_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.fparams_nest
