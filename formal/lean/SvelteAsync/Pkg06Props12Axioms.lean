/-
  Annex D.9 (SvelteAsync), work package 06-props-12 (inspect.fork): axiom audit. Each `#guard_msgs` fails the
  build if a theorem of the files `Pkg06Props12*.lean` depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is listed
  here: 83 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg06Props12Examples

/-- info: 'SvelteAsync.Pkg06Props12.RealW.any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.RealW.any

/-- info: 'SvelteAsync.Pkg06Props12.realW_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.realW_iff

/-- info: 'SvelteAsync.Pkg06Props12.srcVal_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.srcVal_mem

/-- info: 'SvelteAsync.Pkg06Props12.eagerSrc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.eagerSrc_mem

/-- info: 'SvelteAsync.Pkg06Props12.Same.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Same.refl

/-- info: 'SvelteAsync.Pkg06Props12.Same.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Same.trans

/-- info: 'SvelteAsync.Pkg06Props12.Same.inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Same.inv

/-- info: 'SvelteAsync.Pkg06Props12.same_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.same_revalAll

/-- info: 'SvelteAsync.Pkg06Props12.same_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.same_commitB

/-- info: 'SvelteAsync.Pkg06Props12.same_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.same_mergeSt

/-- info: 'SvelteAsync.Pkg06Props12.same_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.same_advance

/-- info: 'SvelteAsync.Pkg06Props12.same_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.same_stab

/-- info: 'SvelteAsync.Pkg06Props12.same_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.same_step

/-- info: 'SvelteAsync.Pkg06Props12.dedup_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.dedup_mem

/-- info: 'SvelteAsync.Pkg06Props12.dedup_uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.dedup_uniq

/-- info: 'SvelteAsync.Pkg06Props12.addBatch_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.addBatch_any

/-- info: 'SvelteAsync.Pkg06Props12.uinv_addBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.uinv_addBatch

/-- info: 'SvelteAsync.Pkg06Props12.commit_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_real

/-- info: 'SvelteAsync.Pkg06Props12.uinv_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.uinv_pre

/-- info: 'SvelteAsync.Pkg06Props12.uinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.uinv_reach

/-- info: 'SvelteAsync.Pkg06Props12.eagerSrc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.eagerSrc_step

/-- info: 'SvelteAsync.Pkg06Props12.eagerSrc_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.eagerSrc_fork

/-- info: 'SvelteAsync.Pkg06Props12.eagerSrc_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.eagerSrc_discard

/-- info: 'SvelteAsync.Pkg06Props12.eagerSrc_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.eagerSrc_resolve

/-- info: 'SvelteAsync.Pkg06Props12.eagerSrc_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.eagerSrc_update

/-- info: 'SvelteAsync.Pkg06Props12.commit_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_applies

/-- info: 'SvelteAsync.Pkg06Props12.commit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_keeps

/-- info: 'SvelteAsync.Pkg06Props12.cons_snap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.cons_snap

/-- info: 'SvelteAsync.Pkg06Props12.snap_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.snap_congr

/-- info: 'SvelteAsync.Pkg06Props12.changed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.changed_iff

/-- info: 'SvelteAsync.Pkg06Props12.runI_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.runI_eq

/-- info: 'SvelteAsync.Pkg06Props12.cur_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.cur_pass

/-- info: 'SvelteAsync.Pkg06Props12.pass_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.pass_calls

/-- info: 'SvelteAsync.Pkg06Props12.pass_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.pass_id

/-- info: 'SvelteAsync.Pkg06Props12.foldl_pass_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.foldl_pass_id

/-- info: 'SvelteAsync.Pkg06Props12.cur_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.cur_foldl

/-- info: 'SvelteAsync.Pkg06Props12.foldl_pass_base' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.foldl_pass_base

/-- info: 'SvelteAsync.Pkg06Props12.ireach_base' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.ireach_base

/-- info: 'SvelteAsync.Pkg06Props12.ireach_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.ireach_cur

/-- info: 'SvelteAsync.Pkg06Props12.quiet_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.quiet_event

/-- info: 'SvelteAsync.Pkg06Props12.fork_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.fork_silent

/-- info: 'SvelteAsync.Pkg06Props12.discard_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.discard_silent

/-- info: 'SvelteAsync.Pkg06Props12.resolve_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.resolve_silent

/-- info: 'SvelteAsync.Pkg06Props12.keep_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.keep_mem

/-- info: 'SvelteAsync.Pkg06Props12.keep_assign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.keep_assign

/-- info: 'SvelteAsync.Pkg06Props12.unrelated_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.unrelated_silent

/-- info: 'SvelteAsync.Pkg06Props12.rel_eagerSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.rel_eagerSrc

/-- info: 'SvelteAsync.Pkg06Props12.foldl_pass_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.foldl_pass_eq

/-- info: 'SvelteAsync.Pkg06Props12.rel_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.rel_worlds

/-- info: 'SvelteAsync.Pkg06Props12.avoids_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.avoids_drop

/-- info: 'SvelteAsync.Pkg06Props12.rel_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.rel_drop

/-- info: 'SvelteAsync.Pkg06Props12.irel_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.irel_step

/-- info: 'SvelteAsync.Pkg06Props12.irel_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.irel_exec

/-- info: 'SvelteAsync.Pkg06Props12.irel_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.irel_fork

/-- info: 'SvelteAsync.Pkg06Props12.ireach_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.ireach_exec

/-- info: 'SvelteAsync.Pkg06Props12.iexec_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.iexec_append

/-- info: 'SvelteAsync.Pkg06Props12.rel_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.rel_discard

/-- info: 'SvelteAsync.Pkg06Props12.fork_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.fork_invisible

/-- info: 'SvelteAsync.Pkg06Props12.discard_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.discard_invisible

/-- info: 'SvelteAsync.Pkg06Props12.commit_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_calls

/-- info: 'SvelteAsync.Pkg06Props12.ids_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.ids_nodup

/-- info: 'SvelteAsync.Pkg06Props12.filter_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.filter_id

/-- info: 'SvelteAsync.Pkg06Props12.commit_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_update

/-- info: 'SvelteAsync.Pkg06Props12.commit_superseded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_superseded

/-- info: 'SvelteAsync.Pkg06Props12.commit_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.commit_gone

/-- info: 'SvelteAsync.Pkg06Props12.Examples.forked_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Examples.forked_reach

/-- info: 'SvelteAsync.Pkg06Props12.Keeps.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Keeps.refl

/-- info: 'SvelteAsync.Pkg06Props12.Keeps.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Keeps.trans

/-- info: 'SvelteAsync.Pkg06Props12.keeps_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.keeps_revalAll

/-- info: 'SvelteAsync.Pkg06Props12.fork_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.fork_ne

/-- info: 'SvelteAsync.Pkg06Props12.keeps_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.keeps_advance

/-- info: 'SvelteAsync.Pkg06Props12.keeps_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.keeps_stab

/-- info: 'SvelteAsync.Pkg06Props12.keeps_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.keeps_step

/-- info: 'SvelteAsync.Pkg06Props12.Keeps.open' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.Keeps.open

/-- info: 'SvelteAsync.Pkg06Props12.open_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.open_pre

/-- info: 'SvelteAsync.Pkg06Props12.open_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.open_exec

/-- info: 'SvelteAsync.Pkg06Props12.open_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.open_find

/-- info: 'SvelteAsync.Pkg06Props12.assign_other' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.assign_other

/-- info: 'SvelteAsync.Pkg06Props12.assign_dedup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.assign_dedup

/-- info: 'SvelteAsync.Pkg06Props12.dedup_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.dedup_src

/-- info: 'SvelteAsync.Pkg06Props12.fork_commit_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.fork_commit_src

/-- info: 'SvelteAsync.Pkg06Props12.fork_commit_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.fork_commit_calls

/-- info: 'SvelteAsync.Pkg06Props12.fork_commit_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg06Props12.fork_commit_update
