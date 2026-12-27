/-
  Annex D.9 (SvelteAsync): axiom audit of the package 16-special-elements-12, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg16SpecialElements12*.lean` is listed here.
-/
import SvelteAsync.Pkg16SpecialElements12Exe
import SvelteAsync.Pkg16SpecialElements12Examples

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.sub' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.sub

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.congr

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.next

/-- info: 'SvelteAsync.Pkg16SpecialElements12.split_took' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.split_took

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.append

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.emit

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.node' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.node

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.run

/-- info: 'SvelteAsync.Pkg16SpecialElements12.live_of_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.live_of_at

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.kill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.kill

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.take

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Inv.undo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Inv.undo

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Grow.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Grow.refl

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Grow.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Grow.nil

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Grow.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Grow.trans

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Grow.app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Grow.app

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Grow.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Grow.cons

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_stack' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_stack

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mk_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mk_inv

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Sep.next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Sep.next

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Sep.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Sep.left

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Sep.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Sep.right

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Sep.inside' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Sep.inside

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_app

/-- info: 'SvelteAsync.Pkg16SpecialElements12.bids_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.bids_app

/-- info: 'SvelteAsync.Pkg16SpecialElements12.guard_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.guard_inv

/-- info: 'SvelteAsync.Pkg16SpecialElements12.act_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.act_inv

/-- info: 'SvelteAsync.Pkg16SpecialElements12.walk_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.walk_inv

/-- info: 'SvelteAsync.Pkg16SpecialElements12.look_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.look_none

/-- info: 'SvelteAsync.Pkg16SpecialElements12.look_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.look_some

/-- info: 'SvelteAsync.Pkg16SpecialElements12.look_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.look_mem

/-- info: 'SvelteAsync.Pkg16SpecialElements12.put_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.put_absent

/-- info: 'SvelteAsync.Pkg16SpecialElements12.look_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.look_E

/-- info: 'SvelteAsync.Pkg16SpecialElements12.bids_put_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.bids_put_mem

/-- info: 'SvelteAsync.Pkg16SpecialElements12.dom_put' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.dom_put

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fill_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fill_absent

/-- info: 'SvelteAsync.Pkg16SpecialElements12.dom_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.dom_look

/-- info: 'SvelteAsync.Pkg16SpecialElements12.walk_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.walk_absent

/-- info: 'SvelteAsync.Pkg16SpecialElements12.walk_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.walk_at

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Adds.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Adds.refl

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Adds.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Adds.trans

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Adds.then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Adds.then

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_next

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_emit

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_quiet

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_kill

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_take

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_run

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_undo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_undo

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mk_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mk_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.guard_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.guard_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.act_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.act_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.walk_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.walk_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.OkO.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.OkO.refl

/-- info: 'SvelteAsync.Pkg16SpecialElements12.OkO.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.OkO.trans

/-- info: 'SvelteAsync.Pkg16SpecialElements12.OkO.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.OkO.same

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Page.WFo.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Page.WFo.same

/-- info: 'SvelteAsync.Pkg16SpecialElements12.emit_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.emit_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.newReset_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.newReset_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.unmount_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.unmount_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.called_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.called_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.after_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.after_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.walk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.walk_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pass_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pass_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.raise_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.raise_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.start_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.start_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pop_wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pop_wf

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.settle_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.settle_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.reset_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.reset_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.takes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.takes_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.commit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.commit_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.run_ok

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mount_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mount_wf

/-- info: 'SvelteAsync.Pkg16SpecialElements12.reach_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.reach_wf

/-- info: 'SvelteAsync.Pkg16SpecialElements12.props_look' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.props_look

/-- info: 'SvelteAsync.Pkg16SpecialElements12.props_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.props_none

/-- info: 'SvelteAsync.Pkg16SpecialElements12.props_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.props_some

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_some

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_none

/-- info: 'SvelteAsync.Pkg16SpecialElements12.after_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.after_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.atRes_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.atRes_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pass_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pass_adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Doing.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Doing.trans

/-- info: 'SvelteAsync.Pkg16SpecialElements12.raise_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.raise_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.drop_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.drop_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.called_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.called_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.word_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.word_append

/-- info: 'SvelteAsync.Pkg16SpecialElements12.word_nil_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.word_nil_of

/-- info: 'SvelteAsync.Pkg16SpecialElements12.num_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.num_quiet

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_mem

/-- info: 'SvelteAsync.Pkg16SpecialElements12.word_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.word_own

/-- info: 'SvelteAsync.Pkg16SpecialElements12.word_took' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.word_took

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mem_of_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mem_of_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Story.adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Story.adds

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Story.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Story.quiet

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Story.fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Story.fin

/-- info: 'SvelteAsync.Pkg16SpecialElements12.ShowW.nums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.ShowW.nums

/-- info: 'SvelteAsync.Pkg16SpecialElements12.FailW.nums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.FailW.nums

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_doing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_doing

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pass_doing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pass_doing

/-- info: 'SvelteAsync.Pkg16SpecialElements12.takes_doing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.takes_doing

/-- info: 'SvelteAsync.Pkg16SpecialElements12.commit_doing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.commit_doing

/-- info: 'SvelteAsync.Pkg16SpecialElements12.reset_doing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.reset_doing

/-- info: 'SvelteAsync.Pkg16SpecialElements12.start_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.start_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_story' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_story

/-- info: 'SvelteAsync.Pkg16SpecialElements12.settle_story' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.settle_story

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_story' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_story

/-- info: 'SvelteAsync.Pkg16SpecialElements12.run_story' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.run_story

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mount_story' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mount_story

/-- info: 'SvelteAsync.Pkg16SpecialElements12.reach_story' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.reach_story

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Hd.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Hd.mono

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Hd.kill' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Hd.kill

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Hd.new' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Hd.new

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Hd.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Hd.take

/-- info: 'SvelteAsync.Pkg16SpecialElements12.full_bids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.full_bids

/-- info: 'SvelteAsync.Pkg16SpecialElements12.full_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.full_app

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mk_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mk_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Sep.left0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Sep.left0

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Sep.up' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Sep.up

/-- info: 'SvelteAsync.Pkg16SpecialElements12.walk_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.walk_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.inj_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.inj_of_nodup

/-- info: 'SvelteAsync.Pkg16SpecialElements12.full_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.full_put

/-- info: 'SvelteAsync.Pkg16SpecialElements12.full_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.full_E

/-- info: 'SvelteAsync.Pkg16SpecialElements12.look_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.look_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.full_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.full_look

/-- info: 'SvelteAsync.Pkg16SpecialElements12.put_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.put_look

/-- info: 'SvelteAsync.Pkg16SpecialElements12.atRes_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.atRes_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.after_hold' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.after_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_raise_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_raise_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pass_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pass_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.HoldE.hold' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.HoldE.hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.called_hold' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.called_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.settle_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.settle_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.scan_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.scan_nodup

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_forks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_forks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_forks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.settle_forks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.settle_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pass_forks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pass_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.reset_forks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.reset_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.takes_forks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.takes_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.commit_forks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.commit_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_forksOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_forksOk

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Safe.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Safe.reach

/-- info: 'SvelteAsync.Pkg16SpecialElements12.free_hold' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.free_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.takes_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.takes_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mount_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mount_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.safe_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.safe_hold

/-- info: 'SvelteAsync.Pkg16SpecialElements12.ShowW.single' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.ShowW.single

/-- info: 'SvelteAsync.Pkg16SpecialElements12.single_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.single_last

/-- info: 'SvelteAsync.Pkg16SpecialElements12.cons_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.cons_last

/-- info: 'SvelteAsync.Pkg16SpecialElements12.FailW.last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.FailW.last

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Fin.last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Fin.last

/-- info: 'SvelteAsync.Pkg16SpecialElements12.ShowW.no_onerror' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.ShowW.no_onerror

/-- info: 'SvelteAsync.Pkg16SpecialElements12.ShowW.of_shown' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.ShowW.of_shown

/-- info: 'SvelteAsync.Pkg16SpecialElements12.FailW.of_onerror' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.FailW.of_onerror

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Fin.fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Fin.fail

/-- info: 'SvelteAsync.Pkg16SpecialElements12.handled_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.handled_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_args

/-- info: 'SvelteAsync.Pkg16SpecialElements12.shown_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.shown_args

/-- info: 'SvelteAsync.Pkg16SpecialElements12.word_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.word_split

/-- info: 'SvelteAsync.Pkg16SpecialElements12.last_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.last_event

/-- info: 'SvelteAsync.Pkg16SpecialElements12.teardown_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.teardown_before

/-- info: 'SvelteAsync.Pkg16SpecialElements12.firstAble_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.firstAble_some

/-- info: 'SvelteAsync.Pkg16SpecialElements12.firstAble_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.firstAble_none

/-- info: 'SvelteAsync.Pkg16SpecialElements12.kill_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.kill_log

/-- info: 'SvelteAsync.Pkg16SpecialElements12.raise_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.raise_passed

/-- info: 'SvelteAsync.Pkg16SpecialElements12.props_of_look' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.props_of_look

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_val

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_throw

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_wait

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_gone

/-- info: 'SvelteAsync.Pkg16SpecialElements12.find_waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.find_waiting

/-- info: 'SvelteAsync.Pkg16SpecialElements12.settle_fulfilled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.settle_fulfilled

/-- info: 'SvelteAsync.Pkg16SpecialElements12.settle_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.settle_rejected

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Mid.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Mid.step

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_fn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_fn

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_fn_throws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_fn_throws

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_nullish' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_nullish

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_junk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_junk

/-- info: 'SvelteAsync.Pkg16SpecialElements12.args_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.args_append

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mk_args' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mk_args

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_snip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_snip

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_falsy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_falsy

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_throws

/-- info: 'SvelteAsync.Pkg16SpecialElements12.mk_first_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.mk_first_run

/-- info: 'SvelteAsync.Pkg16SpecialElements12.handles_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.handles_num

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Doing.log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Doing.log

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Ext.refl

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Doing.mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Doing.mem

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_log

/-- info: 'SvelteAsync.Pkg16SpecialElements12.run_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.run_log

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Reach.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Reach.step

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Reach.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Reach.run

/-- info: 'SvelteAsync.Pkg16SpecialElements12.word_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.word_stable

/-- info: 'SvelteAsync.Pkg16SpecialElements12.last_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.last_unique

/-- info: 'SvelteAsync.Pkg16SpecialElements12.raised_not_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.raised_not_shown

/-- info: 'SvelteAsync.Pkg16SpecialElements12.able_of_fn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.able_of_fn

/-- info: 'SvelteAsync.Pkg16SpecialElements12.update_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.update_takes

/-- info: 'SvelteAsync.Pkg16SpecialElements12.create_takes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.create_takes

/-- info: 'SvelteAsync.Pkg16SpecialElements12.content_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.content_gone

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Mid.mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Mid.mem

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_called

/-- info: 'SvelteAsync.Pkg16SpecialElements12.no_onerror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.no_onerror

/-- info: 'SvelteAsync.Pkg16SpecialElements12.failed_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.failed_rendered

/-- info: 'SvelteAsync.Pkg16SpecialElements12.nothing_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.nothing_rendered

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Passed.raised' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Passed.raised

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_throws

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_junk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_junk

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_unmounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_unmounts

/-- info: 'SvelteAsync.Pkg16SpecialElements12.adds_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.adds_word

/-- info: 'SvelteAsync.Pkg16SpecialElements12.transform_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.transform_throws

/-- info: 'SvelteAsync.Pkg16SpecialElements12.transform_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.transform_rejects

/-- info: 'SvelteAsync.Pkg16SpecialElements12.failed_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.failed_throws

/-- info: 'SvelteAsync.Pkg16SpecialElements12.value_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.value_absent

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_handles

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_handles

/-- info: 'SvelteAsync.Pkg16SpecialElements12.not_during_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.not_during_throw

/-- info: 'SvelteAsync.Pkg16SpecialElements12.not_during_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.not_during_mount

/-- info: 'SvelteAsync.Pkg16SpecialElements12.destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.destroyed

/-- info: 'SvelteAsync.Pkg16SpecialElements12.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.run_append

/-- info: 'SvelteAsync.Pkg16SpecialElements12.flush_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.flush_run

/-- info: 'SvelteAsync.Pkg16SpecialElements12.flush_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.flush_handles

/-- info: 'SvelteAsync.Pkg16SpecialElements12.task_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.task_queue

/-- info: 'SvelteAsync.Pkg16SpecialElements12.tasks_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.tasks_queue

/-- info: 'SvelteAsync.Pkg16SpecialElements12.queued_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.queued_handled

/-- info: 'SvelteAsync.Pkg16SpecialElements12.flush_tasks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.flush_tasks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.ids_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.ids_append

/-- info: 'SvelteAsync.Pkg16SpecialElements12.ids_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.ids_at

/-- info: 'SvelteAsync.Pkg16SpecialElements12.at_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.at_look

/-- info: 'SvelteAsync.Pkg16SpecialElements12.dom_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.dom_app

/-- info: 'SvelteAsync.Pkg16SpecialElements12.place_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.place_fresh

/-- info: 'SvelteAsync.Pkg16SpecialElements12.content_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.content_removed

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pending_took' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pending_took

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_called_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_called_any

/-- info: 'SvelteAsync.Pkg16SpecialElements12.failed_rendered_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.failed_rendered_any

/-- info: 'SvelteAsync.Pkg16SpecialElements12.nothing_rendered_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.nothing_rendered_any

/-- info: 'SvelteAsync.Pkg16SpecialElements12.failed_junk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.failed_junk

/-- info: 'SvelteAsync.Pkg16SpecialElements12.onerror_unmounts_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.onerror_unmounts_throws

/-- info: 'SvelteAsync.Pkg16SpecialElements12.show_withForks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.show_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.called_withForks' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.called_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fail_withForks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fail_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.start_withForks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.start_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.pass_withForks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.pass_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.reset_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.reset_cases

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_withForks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.clear_clear' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.clear_clear

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_forks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_forks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.takes_withForks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.takes_withForks

/-- info: 'SvelteAsync.Pkg16SpecialElements12.step_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.step_clear

/-- info: 'SvelteAsync.Pkg16SpecialElements12.run_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.run_clear

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fork_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fork_clear

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fork_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fork_pending

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fork_discarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fork_discarded

/-- info: 'SvelteAsync.Pkg16SpecialElements12.commit_discarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.commit_discarded

/-- info: 'SvelteAsync.Pkg16SpecialElements12.scan_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.scan_sound

/-- info: 'SvelteAsync.Pkg16SpecialElements12.scan_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.scan_keeps

/-- info: 'SvelteAsync.Pkg16SpecialElements12.join_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.join_mem

/-- info: 'SvelteAsync.Pkg16SpecialElements12.join_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.join_none

/-- info: 'SvelteAsync.Pkg16SpecialElements12.scan_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.scan_complete

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fork_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fork_kept

/-- info: 'SvelteAsync.Pkg16SpecialElements12.takes_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.takes_env

/-- info: 'SvelteAsync.Pkg16SpecialElements12.commit_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.commit_handles

/-- info: 'SvelteAsync.Pkg16SpecialElements12.fork_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.fork_commit

/-- info: 'SvelteAsync.Pkg16SpecialElements12.Examples.page_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Pkg16SpecialElements12.Examples.page_safe
