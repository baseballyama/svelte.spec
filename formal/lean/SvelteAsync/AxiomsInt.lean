/-
  Annex D.9 (SvelteAsync), the connected models of the extended machine (sec-annex-d-async-int):
  axiom audit. Each `#guard_msgs` fails the build if a theorem of the files `IntSettled.lean`,
  `IntSignal.lean` and `IntHydrate.lean` depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those
  files is listed here: 73, the 64 stated theorems and the 9 fields of the structure of propositions
  `SI` (sec-annex-d-lean-checking, sec-annex-d-async-int).
-/
import SvelteAsync.IntExe

/-- info: 'SvelteAsync.Full.Conn.SI.cmt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.cmt

/-- info: 'SvelteAsync.Full.Conn.SI.disj' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.disj

/-- info: 'SvelteAsync.Full.Conn.SI.empty' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.empty

/-- info: 'SvelteAsync.Full.Conn.SI.hist' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.hist

/-- info: 'SvelteAsync.Full.Conn.SI.lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.lt

/-- info: 'SvelteAsync.Full.Conn.SI.own' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.own

/-- info: 'SvelteAsync.Full.Conn.SI.wsHist' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.wsHist

/-- info: 'SvelteAsync.Full.Conn.SI.wsIds' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.wsIds

/-- info: 'SvelteAsync.Full.Conn.SI.wsOf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.SI.wsOf

/-- info: 'SvelteAsync.Full.Conn.Tr.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.Tr.refl

/-- info: 'SvelteAsync.Full.Conn.Tr.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.Tr.trans

/-- info: 'SvelteAsync.Full.Conn.advance_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.advance_si

/-- info: 'SvelteAsync.Full.Conn.carried' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.carried

/-- info: 'SvelteAsync.Full.Conn.closed_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.closed_stays

/-- info: 'SvelteAsync.Full.Conn.cmtd_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.cmtd_mono

/-- info: 'SvelteAsync.Full.Conn.earlier_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.earlier_spec

/-- info: 'SvelteAsync.Full.Conn.empty_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.empty_si

/-- info: 'SvelteAsync.Full.Conn.init_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.init_si

/-- info: 'SvelteAsync.Full.Conn.int_settled_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_settled_idle

/-- info: 'SvelteAsync.Full.Conn.int_settled_merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_settled_merged

/-- info: 'SvelteAsync.Full.Conn.int_settled_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_settled_resolves

/-- info: 'SvelteAsync.Full.Conn.int_settled_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_settled_waits

/-- info: 'SvelteAsync.Full.Conn.inter_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.inter_ne

/-- info: 'SvelteAsync.Full.Conn.newBatch_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.newBatch_ws

/-- info: 'SvelteAsync.Full.Conn.openId_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.openId_iff

/-- info: 'SvelteAsync.Full.Conn.post_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.post_si

/-- info: 'SvelteAsync.Full.Conn.pre_carries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.pre_carries

/-- info: 'SvelteAsync.Full.Conn.pre_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.pre_si

/-- info: 'SvelteAsync.Full.Conn.reach_si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.reach_si

/-- info: 'SvelteAsync.Full.Conn.resolveP_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.resolveP_mem

/-- info: 'SvelteAsync.Full.Conn.resolveP_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.resolveP_spec

/-- info: 'SvelteAsync.Full.Conn.revalAll_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.revalAll_log

/-- info: 'SvelteAsync.Full.Conn.revalB_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.revalB_empty

/-- info: 'SvelteAsync.Full.Conn.revalB_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.revalB_evs

/-- info: 'SvelteAsync.Full.Conn.revalH_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.revalH_evs

/-- info: 'SvelteAsync.Full.Conn.revalJ_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.revalJ_evs

/-- info: 'SvelteAsync.Full.Conn.si_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.si_commitB

/-- info: 'SvelteAsync.Full.Conn.si_mapBs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.si_mapBs

/-- info: 'SvelteAsync.Full.Conn.si_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.si_mergeSt

/-- info: 'SvelteAsync.Full.Conn.si_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.si_revalAll

/-- info: 'SvelteAsync.Full.Conn.si_revealB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.si_revealB

/-- info: 'SvelteAsync.Full.Conn.stab_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.stab_si

/-- info: 'SvelteAsync.Full.Conn.step_si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.step_si

/-- info: 'SvelteAsync.Full.Conn.tr_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.tr_commitB

/-- info: 'SvelteAsync.Full.Conn.tr_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.tr_mergeSt

/-- info: 'SvelteAsync.Full.Conn.tr_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.tr_revalAll

/-- info: 'SvelteAsync.Full.Conn.tr_revealB' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.tr_revealB

/-- info: 'SvelteAsync.Full.Conn.treach_reach' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.treach_reach

/-- info: 'SvelteAsync.Full.Conn.treach_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.treach_ti

/-- info: 'SvelteAsync.Full.Conn.areach_oreach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.areach_oreach

/-- info: 'SvelteAsync.Full.Conn.int_signal_aborted' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_aborted

/-- info: 'SvelteAsync.Full.Conn.int_signal_event_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_event_once

/-- info: 'SvelteAsync.Full.Conn.int_signal_listener_obsolete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_listener_obsolete

/-- info: 'SvelteAsync.Full.Conn.int_signal_reason' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_reason

/-- info: 'SvelteAsync.Full.Conn.int_signal_stable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_stable

/-- info: 'SvelteAsync.Full.Conn.int_signal_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_state

/-- info: 'SvelteAsync.Full.Conn.int_signal_throw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_signal_throw

/-- info: 'SvelteAsync.Full.Conn.hrevF_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hrevF_eq

/-- info: 'SvelteAsync.Full.Conn.hrevF_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hrevF_stable

/-- info: 'SvelteAsync.Full.Conn.hrevF_succ' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hrevF_succ

/-- info: 'SvelteAsync.Full.Conn.hrev_of_rev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hrev_of_rev

/-- info: 'SvelteAsync.Full.Conn.hrev_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hrev_spec

/-- info: 'SvelteAsync.Full.Conn.hrev_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hrev_zero

/-- info: 'SvelteAsync.Full.Conn.hval_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hval_server

/-- info: 'SvelteAsync.Full.Conn.hydrate_dom_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hydrate_dom_shown

/-- info: 'SvelteAsync.Full.Conn.hydrate_held_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.hydrate_held_val

/-- info: 'SvelteAsync.Full.Conn.int_hydrate_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_hydrate_agrees

/-- info: 'SvelteAsync.Full.Conn.int_hydrate_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_hydrate_boundary

/-- info: 'SvelteAsync.Full.Conn.int_hydrate_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_hydrate_doc

/-- info: 'SvelteAsync.Full.Conn.int_hydrate_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_hydrate_final

/-- info: 'SvelteAsync.Full.Conn.int_hydrate_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.int_hydrate_server

/-- info: 'SvelteAsync.Full.Conn.mem_hR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.mem_hR

/-- info: 'SvelteAsync.Full.Conn.ssrAwait_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Conn.ssrAwait_eq
