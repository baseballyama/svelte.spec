/-
  Annex D.1, package 07-reactivity-14: the axioms of every theorem of the `Pkg07Reactivity14` modules. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg07Reactivity14Exc
import SvelteReactivity.Pkg07Reactivity14Exit
import SvelteReactivity.Pkg07Reactivity14Alone
import SvelteReactivity.Pkg07Reactivity14States
import SvelteReactivity.Pkg07Reactivity14
import SvelteReactivity.Pkg07Reactivity14Command
import SvelteReactivity.Pkg07Reactivity14Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity14.foldl_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.foldl_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.upE_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.upE_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.ensure_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.ensure_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.upF_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.upF_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.scheduleE_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.scheduleE_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.markOne_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.markOne_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.addW_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.addW_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.weaken_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.weaken_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.selfInv_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.selfInv_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.startRun_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.startRun_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.schedM_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.schedM_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.resched_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.resched_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.attach_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.attach_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.attachS_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.attachS_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.detach_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.detach_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.markDead_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.markDead_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.pauseE_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.pauseE_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.resumeE_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.resumeE_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.climb_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.climb_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.resolveL_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.resolveL_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.openB_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.openB_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.recollect_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.recollect_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.commitB_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.commitB_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.wr_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.wr_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.wrL_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.wrL_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.asg_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.asg_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.rd_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.rd_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.isDirty_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.isDirty_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.tear_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.tear_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.commit_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.commit_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.kill_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.kill_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.cov_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.cov_all

/-- info: 'SvelteReactivity.Pkg07Reactivity14.all_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.all_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Xp.after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Xp.after

/-- info: 'SvelteReactivity.Pkg07Reactivity14.raise_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.raise_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity14.raise_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.raise_xp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.upE_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.upE_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity14.abrupt_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.abrupt_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.abrupt_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.abrupt_xp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.abrupt_dry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.abrupt_dry

/-- info: 'SvelteReactivity.Pkg07Reactivity14.ask_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.ask_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity14.unfresh_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.unfresh_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity14.undo_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.undo_xp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.go_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.go_xp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Fd.none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Fd.none

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Fd.k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Fd.k

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.fd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Fd.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Fd.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Fd.seq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Fd.seq

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Fd.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Fd.pre

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Fd.post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Fd.post

/-- info: 'SvelteReactivity.Pkg07Reactivity14.finish_fd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.finish_fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.kill_fd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.kill_fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.not_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.not_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.go_fd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.go_fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.opGo_fd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.opGo_fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.step_fd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.step_fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.runs_fd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.runs_fd

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Pt.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Pt.of

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Pt.qs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Pt.qs

/-- info: 'SvelteReactivity.Pkg07Reactivity14.unmark_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.unmark_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.step_dry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.step_dry

/-- info: 'SvelteReactivity.Pkg07Reactivity14.opGo_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.opGo_xp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.step_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.step_xp

/-- info: 'SvelteReactivity.Pkg07Reactivity14.runs_dry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.runs_dry

/-- info: 'SvelteReactivity.Pkg07Reactivity14.runs_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.runs_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity14.live_no_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.live_no_destroy

/-- info: 'SvelteReactivity.Pkg07Reactivity14.reach_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.reach_pt

/-- info: 'SvelteReactivity.Pkg07Reactivity14.step_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.step_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity14.runs_lf'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.runs_lf'

/-- info: 'SvelteReactivity.Pkg07Reactivity14.runs_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.runs_calm

/-- info: 'SvelteReactivity.Pkg07Reactivity14.stays_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.stays_open

/-- info: 'SvelteReactivity.Pkg07Reactivity14.open_of_unpaused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.open_of_unpaused

/-- info: 'SvelteReactivity.Pkg07Reactivity14.after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.after_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity14.keeps_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.keeps_running

/-- info: 'SvelteReactivity.Pkg07Reactivity14.change_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.change_marks

/-- info: 'SvelteReactivity.Pkg07Reactivity14.change_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.change_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity14.write_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.write_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity14.root_effects_keep_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.root_effects_keep_running

/-- info: 'SvelteReactivity.Pkg07Reactivity14.root_effects_see_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.root_effects_see_changes

/-- info: 'SvelteReactivity.Pkg07Reactivity14.left_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.left_alone

/-- info: 'SvelteReactivity.Pkg07Reactivity14.root_effects_keep_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.root_effects_keep_teardown

/-- info: 'SvelteReactivity.Pkg07Reactivity14.root_effects_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.root_effects_settle

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.acyclic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.st_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.st_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.root3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.root3

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.user4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.user4

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.rt3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.rt3

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.below4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.below4

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.open4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.open4

/-- info: 'SvelteReactivity.Pkg07Reactivity14.Examples.between' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity14.Examples.between
