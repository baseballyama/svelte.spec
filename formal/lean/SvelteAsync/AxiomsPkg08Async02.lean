/-
  Annex D.9 (SvelteAsync), work package 08-async-02 (async.expr.value, async.expr.update,
  async.derived.value, async.derived.equal, async.derived.independent, async.script.sequential,
  async.effect-pending.count, async.effect-pending.root): axiom audit. Each `#guard_msgs` fails the
  build if a theorem of the files `Pkg08Async02*.lean` depends on anything beyond Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those
  files is listed here, with the fields of the structures of propositions `Mid`, `Post`, `PInv` and
  `Same`: 179 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async02Examples
import SvelteAsync.Pkg08Async02Pending

/-- info: 'SvelteAsync.Full.Pkg08Async02.net_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.net_append

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_nil

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_append

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_cons

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_startEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_startEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_dropEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_dropEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_filter

/-- info: 'SvelteAsync.Full.Pkg08Async02.filter_expr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.filter_expr_eq

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_remove

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_revalJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_revalJ

/-- info: 'SvelteAsync.Full.Pkg08Async02.bEv_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.bEv_fst

/-- info: 'SvelteAsync.Full.Pkg08Async02.hEv_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.hEv_fst

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_revalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_revalB

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_revalHJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_revalHJ

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_revalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_revalH

/-- info: 'SvelteAsync.Full.Pkg08Async02.pendingIn_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.pendingIn_runs

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_ready

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_bs_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_bs_split

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_mergeInto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_mergeInto

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_mergeSt

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_commitB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_commitB

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_revealB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_revealB

/-- info: 'SvelteAsync.Full.Pkg08Async02.advance_advOp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advance_advOp

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_cases

/-- info: 'SvelteAsync.Full.Pkg08Async02.earlier_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.earlier_lt

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_advOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_advOp

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_resolve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_resolve

/-- info: 'SvelteAsync.Full.Pkg08Async02.pendingRid_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.pendingRid_iff

/-- info: 'SvelteAsync.Full.Pkg08Async02.runsOf_resolveSt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.runsOf_resolveSt

/-- info: 'SvelteAsync.Full.Pkg08Async02.cnt_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cnt_pre

/-- info: 'SvelteAsync.Full.Pkg08Async02.anc_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.anc_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.anc_of_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.anc_of_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.tmpl_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.tmpl_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.mem_gate_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mem_gate_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.wf_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.wf_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.base_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.base_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.base_of_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.base_of_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.valid_of_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.valid_of_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.valid_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.valid_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.cur_revalAll_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cur_revalAll_new

/-- info: 'SvelteAsync.Full.Pkg08Async02.fresh_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.fresh_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async02.fresh_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.fresh_sub

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_sub

/-- info: 'SvelteAsync.Full.Pkg08Async02.mem_dropEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mem_dropEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.mem_startEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mem_startEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.startEv_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.startEv_mem

/-- info: 'SvelteAsync.Full.Pkg08Async02.noSettle_dropEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.noSettle_dropEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.noSettle_startEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.noSettle_startEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.jEv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.jEv_spec

/-- info: 'SvelteAsync.Full.Pkg08Async02.bEv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.bEv_spec

/-- info: 'SvelteAsync.Full.Pkg08Async02.mkHeld_started' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mkHeld_started

/-- info: 'SvelteAsync.Full.Pkg08Async02.hEv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.hEv_spec

/-- info: 'SvelteAsync.Full.Pkg08Async02.allEv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.allEv_spec

/-- info: 'SvelteAsync.Full.Pkg08Async02.Settled.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Settled.mono

/-- info: 'SvelteAsync.Full.Pkg08Async02.seq_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.seq_append

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.gates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.gates

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.gateV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.gateV

/-- info: 'SvelteAsync.Full.Pkg08Async02.mem_crtUpd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mem_crtUpd

/-- info: 'SvelteAsync.Full.Pkg08Async02.validH_crtUpd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.validH_crtUpd

/-- info: 'SvelteAsync.Full.Pkg08Async02.revalAll_rev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.revalAll_rev

/-- info: 'SvelteAsync.Full.Pkg08Async02.revalAll_shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.revalAll_shown

/-- info: 'SvelteAsync.Full.Pkg08Async02.mid_reval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mid_reval

/-- info: 'SvelteAsync.Full.Pkg08Async02.mergeEv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mergeEv_spec

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_evs

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_shown

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_state

/-- info: 'SvelteAsync.Full.Pkg08Async02.post_advOp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.post_advOp

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_none

/-- info: 'SvelteAsync.Full.Pkg08Async02.measure_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.measure_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_measure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_measure

/-- info: 'SvelteAsync.Full.Pkg08Async02.reval_measure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.reval_measure

/-- info: 'SvelteAsync.Full.Pkg08Async02.post_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.post_stab

/-- info: 'SvelteAsync.Full.Pkg08Async02.post_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.post_settle

/-- info: 'SvelteAsync.Full.Pkg08Async02.gap_reval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.gap_reval

/-- info: 'SvelteAsync.Full.Pkg08Async02.gap_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.gap_stab

/-- info: 'SvelteAsync.Full.Pkg08Async02.gap_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.gap_settle

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.base' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.base

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.ids' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.ids

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.si' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.si

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.doneHist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.doneHist

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.val

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.shown

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.led' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.led

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.done

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.uniq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.uniq

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.started' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.started

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.seq

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.crtLt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.crtLt

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.startCrt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.startCrt

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.revCrt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.revCrt

/-- info: 'SvelteAsync.Full.Pkg08Async02.Post.valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Post.valid

/-- info: 'SvelteAsync.Full.Pkg08Async02.Post.validH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Post.validH

/-- info: 'SvelteAsync.Full.Pkg08Async02.FulfilledBy.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.FulfilledBy.snoc

/-- info: 'SvelteAsync.Full.Pkg08Async02.cur_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cur_iff

/-- info: 'SvelteAsync.Full.Pkg08Async02.rid_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.rid_unique

/-- info: 'SvelteAsync.Full.Pkg08Async02.cur_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.cur_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async02.resolveRun_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.resolveRun_id

/-- info: 'SvelteAsync.Full.Pkg08Async02.resolveRun_hit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.resolveRun_hit

/-- info: 'SvelteAsync.Full.Pkg08Async02.resolveRun_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.resolveRun_same

/-- info: 'SvelteAsync.Full.Pkg08Async02.runsOf_pre_resolve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.runsOf_pre_resolve

/-- info: 'SvelteAsync.Full.Pkg08Async02.hit_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.hit_spec

/-- info: 'SvelteAsync.Full.Pkg08Async02.pre_shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.pre_shown

/-- info: 'SvelteAsync.Full.Pkg08Async02.outcome_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.outcome_eq

/-- info: 'SvelteAsync.Full.Pkg08Async02.Mid.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Mid.mono

/-- info: 'SvelteAsync.Full.Pkg08Async02.Post.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Post.mono

/-- info: 'SvelteAsync.Full.Pkg08Async02.mid_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mid_pre

/-- info: 'SvelteAsync.Full.Pkg08Async02.mid_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.mid_empty

/-- info: 'SvelteAsync.Full.Pkg08Async02.post_led' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.post_led

/-- info: 'SvelteAsync.Full.Pkg08Async02.curNow_crt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.curNow_crt

/-- info: 'SvelteAsync.Full.Pkg08Async02.ucnt_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.ucnt_append

/-- info: 'SvelteAsync.Full.Pkg08Async02.ucnt_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.ucnt_cons

/-- info: 'SvelteAsync.Full.Pkg08Async02.net_cur_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.net_cur_drop

/-- info: 'SvelteAsync.Full.Pkg08Async02.net_cur_start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.net_cur_start

/-- info: 'SvelteAsync.Full.Pkg08Async02.net_curEv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.net_curEv

/-- info: 'SvelteAsync.Full.Pkg08Async02.net_settleCur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.net_settleCur

/-- info: 'SvelteAsync.Full.Pkg08Async02.curNow_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.curNow_inj

/-- info: 'SvelteAsync.Full.Pkg08Async02.nodup_flatten_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.nodup_flatten_of

/-- info: 'SvelteAsync.Full.Pkg08Async02.filterMap_fst_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.filterMap_fst_nodup

/-- info: 'SvelteAsync.Full.Pkg08Async02.nodup_rid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.nodup_rid

/-- info: 'SvelteAsync.Full.Pkg08Async02.pairwise_bs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.pairwise_bs

/-- info: 'SvelteAsync.Full.Pkg08Async02.curNow_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.curNow_nodup

/-- info: 'SvelteAsync.Full.Pkg08Async02.finish_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.finish_inv

/-- info: 'SvelteAsync.Full.Pkg08Async02.preach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.preach_inv

/-- info: 'SvelteAsync.Full.Pkg08Async02.PInv.post' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.PInv.post

/-- info: 'SvelteAsync.Full.Pkg08Async02.PInv.noReady' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.PInv.noReady

/-- info: 'SvelteAsync.Full.Pkg08Async02.PInv.cur1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.PInv.cur1

/-- info: 'SvelteAsync.Full.Pkg08Async02.PInv.cur2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.PInv.cur2

/-- info: 'SvelteAsync.Full.Pkg08Async02.PInv.curNd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.PInv.curNd

/-- info: 'SvelteAsync.Full.Pkg08Async02.PInv.count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.PInv.count

/-- info: 'SvelteAsync.Full.Pkg08Async02.expr_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.expr_value

/-- info: 'SvelteAsync.Full.Pkg08Async02.settled_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.settled_once

/-- info: 'SvelteAsync.Full.Pkg08Async02.shown_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.shown_real

/-- info: 'SvelteAsync.Full.Pkg08Async02.dom_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.dom_real

/-- info: 'SvelteAsync.Full.Pkg08Async02.script_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.script_sequential

/-- info: 'SvelteAsync.Full.Pkg08Async02.script_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.script_progress

/-- info: 'SvelteAsync.Full.Pkg08Async02.derived_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.derived_independent

/-- info: 'SvelteAsync.Full.Pkg08Async02.derived_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.derived_value

/-- info: 'SvelteAsync.Full.Pkg08Async02.expr_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.expr_update

/-- info: 'SvelteAsync.Full.Pkg08Async02.advOp_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.advOp_hist

/-- info: 'SvelteAsync.Full.Pkg08Async02.stab_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.stab_hist

/-- info: 'SvelteAsync.Full.Pkg08Async02.settle_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.settle_hist

/-- info: 'SvelteAsync.Full.Pkg08Async02.dedup_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.dedup_unique

/-- info: 'SvelteAsync.Full.Pkg08Async02.srcVal_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.srcVal_latest

/-- info: 'SvelteAsync.Full.Pkg08Async02.expr_update_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.expr_update_source

/-- info: 'SvelteAsync.Full.Pkg08Async02.run_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.run_first

/-- info: 'SvelteAsync.Full.Pkg08Async02.jEv_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.jEv_same

/-- info: 'SvelteAsync.Full.Pkg08Async02.bEv_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.bEv_same

/-- info: 'SvelteAsync.Full.Pkg08Async02.same_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.same_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async02.same_advOp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.same_advOp

/-- info: 'SvelteAsync.Full.Pkg08Async02.same_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.same_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.same_of_ungate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.same_of_ungate

/-- info: 'SvelteAsync.Full.Pkg08Async02.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Quiet.trans

/-- info: 'SvelteAsync.Full.Pkg08Async02.same_reval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.same_reval

/-- info: 'SvelteAsync.Full.Pkg08Async02.same_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.same_stab

/-- info: 'SvelteAsync.Full.Pkg08Async02.derived_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.derived_equal

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.jlt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.jlt

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.jrev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.jrev

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.shownJ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.shownJ

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.deps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.deps

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.dep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.dep

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.shownK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.shownK

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.runsK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.runsK

/-- info: 'SvelteAsync.Full.Pkg08Async02.Same.runsJ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Same.runsJ

/-- info: 'SvelteAsync.Full.Pkg08Async02.frames_cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.frames_cur

/-- info: 'SvelteAsync.Full.Pkg08Async02.frames_tl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.frames_tl

/-- info: 'SvelteAsync.Full.Pkg08Async02.frames_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.frames_cons

/-- info: 'SvelteAsync.Full.Pkg08Async02.nb_frames' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.nb_frames

/-- info: 'SvelteAsync.Full.Pkg08Async02.nb_nearest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.nb_nearest

/-- info: 'SvelteAsync.Full.Pkg08Async02.runsOf_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.runsOf_nodup

/-- info: 'SvelteAsync.Full.Pkg08Async02.effect_pending_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.effect_pending_count

/-- info: 'SvelteAsync.Full.Pkg08Async02.nearest_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.nearest_outside

/-- info: 'SvelteAsync.Full.Pkg08Async02.effect_pending_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.effect_pending_root

/-- info: 'SvelteAsync.Full.Pkg08Async02.Examples.prog_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Examples.prog_wf

/-- info: 'SvelteAsync.Full.Pkg08Async02.Examples.prog_script' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Examples.prog_script

/-- info: 'SvelteAsync.Full.Pkg08Async02.Examples.run_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Examples.run_reach

/-- info: 'SvelteAsync.Full.Pkg08Async02.Examples.same_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Examples.same_example

/-- info: 'SvelteAsync.Full.Pkg08Async02.independent_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.independent_update

/-- info: 'SvelteAsync.Full.Pkg08Async02.Examples.equal_in_batch_restarts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async02.Examples.equal_in_batch_restarts
