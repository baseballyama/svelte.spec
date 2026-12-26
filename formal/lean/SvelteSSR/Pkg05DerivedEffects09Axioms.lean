/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteSSR.Pkg05DerivedEffects09Examples

namespace SvelteSSR.Pkg05DerivedEffects09

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.code_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms code_map

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.callV_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms callV_map

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readB_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readB_map

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.eval_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_strip

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.strip_no_rune' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms strip_no_rune

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.strip_mapArgs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms strip_mapArgs

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.run_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_strip

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.run_mapArgs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_mapArgs

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.root_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms root_noop

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.root_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms root_stop

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.tracking_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tracking_false

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.dCall_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms dCall_sim

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.dRead_sim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms dRead_sim

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.oThen_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms oThen_sim

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.dStep_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dStep_sim

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.den_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms den_sim

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.value_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_mono

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.value_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_det

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Good.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Good.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Seg.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Seg.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Seg.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Seg.trans

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Seg.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Seg.one

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.then_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms then_res

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Res.ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Res.ret

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Res.up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Res.up

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.callV_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callV_res

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readC_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readC_res

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readB_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readB_res

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.eval_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_agrees

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.read_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_value

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.value_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_fresh

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Good.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Good.den

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.read_same_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_same_values

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Ext.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Ext.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Ext.trans

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.trans

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.andThen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.andThen

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Ok.free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Ok.free

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.emit

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.write

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.assign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.assign

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.alloc

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Rel.known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.known

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.callV_rel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms callV_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.started_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms started_inv

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.call_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readC_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readC_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readB_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readB_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.writeB_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeB_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.step_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.eval_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_inv

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms init_inv

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Harmless.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Harmless.append

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.ReadsTo.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReadsTo.append

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.ReadsTo.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReadsTo.none

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Kept.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Kept.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Kept.andThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Kept.andThen

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Kept.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Kept.one

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.writeB_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeB_kept

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.alloc_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms alloc_kept

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.callV_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callV_kept

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readC_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readC_kept

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readB_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readB_kept

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.eval_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_kept

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.AllOk.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms AllOk.split

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.AllOk.tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms AllOk.tail

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.keptIn_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms keptIn_mem

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.openIn_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms openIn_quiet

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.fin_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms fin_open

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.open_created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms open_created

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.created_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms created_stable

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.kept_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_stable

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.kept_of_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_of_fin

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_ok

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.first_read_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms first_read_calls

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.read_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_result

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.called_by_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms called_by_read

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.never_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms never_read

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.state_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms state_current

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.memo_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memo_read

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.memo_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memo_once

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.override_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms override_read

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.assignment_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assignment_event

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.outside_read_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside_read_calls

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.outside_read_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside_read_value

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.error_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms error_later

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.VR.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms VR.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.BR.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms BR.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.ER.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms ER.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Bal.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Bal.nil

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Bal.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Bal.append

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Bal.direct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Bal.direct

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Bal.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Bal.one

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.bal_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bal_read

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Adds.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Adds.refl

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Adds.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Adds.trans

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Adds.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Adds.one

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Adds.andThen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Adds.andThen

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.callV_adds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms callV_adds

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readC_adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readC_adds

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readB_adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readB_adds

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.writeB_adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeB_adds

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.eval_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_adds

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Same.older' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Same.older

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Same.newer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Same.newer

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cancel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Alike.ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Alike.ret

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Alike.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Alike.one

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Alike.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Alike.trans

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Alike.andThen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Alike.andThen

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Alike.created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Alike.created

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.lookup_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.fieldOf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fieldOf_rel

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.readB_alike' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readB_alike

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.writeB_alike' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeB_alike

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.eval_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_alike

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.read_is_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_is_call

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.error_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms error_again

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.known_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms known_exception

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaration

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.IsDer.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsDer.eval

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.IsDer.started' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms IsDer.started

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.due_read_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms due_read_runs

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.due_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms due_first

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.due_outside' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms due_outside

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.first_read_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms first_read_runs

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.outside_read_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside_read_runs

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.field_assignment_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms field_assignment_event

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Examples.decls_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.decls_inv

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Examples.h0_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.h0_settled

/-- info: 'SvelteSSR.Pkg05DerivedEffects09.Examples.js_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.js_ok

end SvelteSSR.Pkg05DerivedEffects09
