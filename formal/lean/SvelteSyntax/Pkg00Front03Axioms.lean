/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: axiom audit of the white space that `_` and
  `__` match (`Pkg00Front03*.lean`), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg00Front03Places

/-- info: 'SvelteSyntax.Pkg00Front03.visible_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.visible_hidden

/-- info: 'SvelteSyntax.Pkg00Front03.hideL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.hideL_append

/-- info: 'SvelteSyntax.Pkg00Front03.hide_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.hide_match

/-- info: 'SvelteSyntax.Pkg00Front03.match_visible' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.match_visible

/-- info: 'SvelteSyntax.Pkg00Front03.skeletonOf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.skeletonOf_sound

/-- info: 'SvelteSyntax.Pkg00Front03.runsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.runsL_append

/-- info: 'SvelteSyntax.Pkg00Front03.mem_wsList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.mem_wsList

/-- info: 'SvelteSyntax.Pkg00Front03.WsIn.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.WsIn.mono

/-- info: 'SvelteSyntax.Pkg00Front03.behave_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.behave_table

/-- info: 'SvelteSyntax.Pkg00Front03.behave_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.behave_rule

/-- info: 'SvelteSyntax.Pkg00Front03.local_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.local_ws

/-- info: 'SvelteSyntax.Pkg00Front03.left_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.left_append

/-- info: 'SvelteSyntax.Pkg00Front03.right_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.right_append

/-- info: 'SvelteSyntax.Pkg00Front03.left_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.left_cons

/-- info: 'SvelteSyntax.Pkg00Front03.right_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.right_cons

/-- info: 'SvelteSyntax.Pkg00Front03.left_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.left_nil

/-- info: 'SvelteSyntax.Pkg00Front03.right_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.right_nil

/-- info: 'SvelteSyntax.Pkg00Front03.left_chars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.left_chars

/-- info: 'SvelteSyntax.Pkg00Front03.right_chars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.right_chars

/-- info: 'SvelteSyntax.Pkg00Front03.getL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.getL

/-- info: 'SvelteSyntax.Pkg00Front03.getR' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.getR

/-- info: 'SvelteSyntax.Pkg00Front03.getL0' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.getL0

/-- info: 'SvelteSyntax.Pkg00Front03.getR0' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.getR0

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.l_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.l_ne

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.r_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.r_ne

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.split_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.split_unique

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.getA' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.getA

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.getB' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.getB

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.varAt_ws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.varAt_ws

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.after_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.after_run

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.varAt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.varAt_iff

/-- info: 'SvelteSyntax.Pkg00Front03.WsRun.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.WsRun.refl

/-- info: 'SvelteSyntax.Pkg00Front03.WsRun.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.WsRun.cons

/-- info: 'SvelteSyntax.Pkg00Front03.WsRun.through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.WsRun.through

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.run_sim

/-- info: 'SvelteSyntax.Pkg00Front03.ready_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ready_table

/-- info: 'SvelteSyntax.Pkg00Front03.ready_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ready_rule

/-- info: 'SvelteSyntax.Pkg00Front03.ends_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ends_match

/-- info: 'SvelteSyntax.Pkg00Front03.not_ws_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.not_ws_of_list

/-- info: 'SvelteSyntax.Pkg00Front03.lower_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.lower_ws

/-- info: 'SvelteSyntax.Pkg00Front03.lit_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.lit_sim

/-- info: 'SvelteSyntax.Pkg00Front03.litStep_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.litStep_sim

/-- info: 'SvelteSyntax.Pkg00Front03.step_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.step_sim

/-- info: 'SvelteSyntax.Pkg00Front03.star_through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.star_through

/-- info: 'SvelteSyntax.Pkg00Front03.Behave.full_of_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Behave.full_of_ne

/-- info: 'SvelteSyntax.Pkg00Front03.full_seqL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.full_seqL

/-- info: 'SvelteSyntax.Pkg00Front03.full_choiceL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.full_choiceL

/-- info: 'SvelteSyntax.Pkg00Front03.full_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.full_opt

/-- info: 'SvelteSyntax.Pkg00Front03.full_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.full_and

/-- info: 'SvelteSyntax.Pkg00Front03.full_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.full_not

/-- info: 'SvelteSyntax.Pkg00Front03.full_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.full_star

/-- info: 'SvelteSyntax.Pkg00Front03.behave_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.behave_plus

/-- info: 'SvelteSyntax.Pkg00Front03.ready_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ready_plus

/-- info: 'SvelteSyntax.Pkg00Front03.elementName_noWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.elementName_noWs

/-- info: 'SvelteSyntax.Pkg00Front03.plain_of_noWs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.plain_of_noWs

/-- info: 'SvelteSyntax.Pkg00Front03.slice_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.slice_plain

/-- info: 'SvelteSyntax.Pkg00Front03.Rel.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Rel.mono

/-- info: 'SvelteSyntax.Pkg00Front03.Rel.none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Rel.none

/-- info: 'SvelteSyntax.Pkg00Front03.Rel.some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Rel.some

/-- info: 'SvelteSyntax.Pkg00Front03.StyleBefore.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.StyleBefore.mono

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.wsIn' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.wsIn

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.inRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.inRun

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.varIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.varIn

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.varIn'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.varIn'

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.star_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.star_one

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.after_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.after_one

/-- info: 'SvelteSyntax.Pkg00Front03.sim_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.sim_aux

/-- info: 'SvelteSyntax.Pkg00Front03.simE_of_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.simE_of_ready

/-- info: 'SvelteSyntax.Pkg00Front03.SimE.choice' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.SimE.choice

/-- info: 'SvelteSyntax.Pkg00Front03.SimE.opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.SimE.opt

/-- info: 'SvelteSyntax.Pkg00Front03.SimE.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.SimE.lit

/-- info: 'SvelteSyntax.Pkg00Front03.SimE.cls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.SimE.cls

/-- info: 'SvelteSyntax.Pkg00Front03.line_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.line_sim

/-- info: 'SvelteSyntax.Pkg00Front03.comment_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.comment_sim

/-- info: 'SvelteSyntax.Pkg00Front03.Swap.after_esc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Swap.after_esc

/-- info: 'SvelteSyntax.Pkg00Front03.isHex_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.isHex_of

/-- info: 'SvelteSyntax.Pkg00Front03.EscAt.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.EscAt.before

/-- info: 'SvelteSyntax.Pkg00Front03.EscAt.succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.EscAt.succ

/-- info: 'SvelteSyntax.Pkg00Front03.escWs_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.escWs_sim

/-- info: 'SvelteSyntax.Pkg00Front03.escDigit_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.escDigit_sim

/-- info: 'SvelteSyntax.Pkg00Front03.escAny_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.escAny_sim

/-- info: 'SvelteSyntax.Pkg00Front03.escape_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.escape_sim

/-- info: 'SvelteSyntax.Pkg00Front03.special_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.special_sim

/-- info: 'SvelteSyntax.Pkg00Front03.sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.sim

/-- info: 'SvelteSyntax.Pkg00Front03.Tiled.le' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Tiled.le

/-- info: 'SvelteSyntax.Pkg00Front03.Tiled.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Tiled.append

/-- info: 'SvelteSyntax.Pkg00Front03.tiled_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.tiled_of_match

/-- info: 'SvelteSyntax.Pkg00Front03.slice_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.slice_append

/-- info: 'SvelteSyntax.Pkg00Front03.items_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_append

/-- info: 'SvelteSyntax.Pkg00Front03.runs_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.runs_of_match

/-- info: 'SvelteSyntax.Pkg00Front03.forest_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.forest_nil

/-- info: 'SvelteSyntax.Pkg00Front03.Covered.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Covered.plain

/-- info: 'SvelteSyntax.Pkg00Front03.fail_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.fail_sim

/-- info: 'SvelteSyntax.Pkg00Front03.styleBefore_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.styleBefore_after

/-- info: 'SvelteSyntax.Pkg00Front03.items_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_empty

/-- info: 'SvelteSyntax.Pkg00Front03.right_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.right_le

/-- info: 'SvelteSyntax.Pkg00Front03.leaf_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.leaf_transfer

/-- info: 'SvelteSyntax.Pkg00Front03.look_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.look_nil

/-- info: 'SvelteSyntax.Pkg00Front03.look_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.look_transfer

/-- info: 'SvelteSyntax.Pkg00Front03.visible_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.visible_ref

/-- info: 'SvelteSyntax.Pkg00Front03.items_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_node

/-- info: 'SvelteSyntax.Pkg00Front03.Covered.left_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Covered.left_part

/-- info: 'SvelteSyntax.Pkg00Front03.Covered.right_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Covered.right_part

/-- info: 'SvelteSyntax.Pkg00Front03.Transferred.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Transferred.seq

/-- info: 'SvelteSyntax.Pkg00Front03.transfer_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.transfer_aux

/-- info: 'SvelteSyntax.Pkg00Front03.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.transfer

/-- info: 'SvelteSyntax.Pkg00Front03.seq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.seq_inv

/-- info: 'SvelteSyntax.Pkg00Front03.choice_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.choice_inv

/-- info: 'SvelteSyntax.Pkg00Front03.choice_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.choice_none

/-- info: 'SvelteSyntax.Pkg00Front03.lit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.lit_inv

/-- info: 'SvelteSyntax.Pkg00Front03.capture_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.capture_inv

/-- info: 'SvelteSyntax.Pkg00Front03.and_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.and_inv

/-- info: 'SvelteSyntax.Pkg00Front03.not_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.not_inv

/-- info: 'SvelteSyntax.Pkg00Front03.ref_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ref_none

/-- info: 'SvelteSyntax.Pkg00Front03.cls_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.cls_inv

/-- info: 'SvelteSyntax.Pkg00Front03.star_cls_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.star_cls_stop

/-- info: 'SvelteSyntax.Pkg00Front03.slice_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.slice_get

/-- info: 'SvelteSyntax.Pkg00Front03.slice_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.slice_length

/-- info: 'SvelteSyntax.Pkg00Front03.litAt_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.litAt_ext

/-- info: 'SvelteSyntax.Pkg00Front03.litAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.litAt_get

/-- info: 'SvelteSyntax.Pkg00Front03.litAt_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.litAt_slice

/-- info: 'SvelteSyntax.Pkg00Front03.textL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.textL_append

/-- info: 'SvelteSyntax.Pkg00Front03.textL_chars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.textL_chars

/-- info: 'SvelteSyntax.Pkg00Front03.solid_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.solid_table

/-- info: 'SvelteSyntax.Pkg00Front03.solid_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.solid_rule

/-- info: 'SvelteSyntax.Pkg00Front03.solid_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.solid_text

/-- info: 'SvelteSyntax.Pkg00Front03.trees_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.trees_all

/-- info: 'SvelteSyntax.Pkg00Front03.itemT_ne_char' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.itemT_ne_char

/-- info: 'SvelteSyntax.Pkg00Front03.slice_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.slice_cons

/-- info: 'SvelteSyntax.Pkg00Front03.items_uncons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_uncons

/-- info: 'SvelteSyntax.Pkg00Front03.items_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_lit

/-- info: 'SvelteSyntax.Pkg00Front03.items_chars' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_chars

/-- info: 'SvelteSyntax.Pkg00Front03.items_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_mem

/-- info: 'SvelteSyntax.Pkg00Front03.items_of_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_of_lit

/-- info: 'SvelteSyntax.Pkg00Front03.items_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_seq

/-- info: 'SvelteSyntax.Pkg00Front03.gt_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.gt_items

/-- info: 'SvelteSyntax.Pkg00Front03.after_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.after_items

/-- info: 'SvelteSyntax.Pkg00Front03.after_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.after_table

/-- info: 'SvelteSyntax.Pkg00Front03.headNotS_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.headNotS_get

/-- info: 'SvelteSyntax.Pkg00Front03.alts_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.alts_table

/-- info: 'SvelteSyntax.Pkg00Front03.name_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.name_end

/-- info: 'SvelteSyntax.Pkg00Front03.rawNames_s' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.rawNames_s

/-- info: 'SvelteSyntax.Pkg00Front03.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.excluded

/-- info: 'SvelteSyntax.Pkg00Front03.named_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.named_inv

/-- info: 'SvelteSyntax.Pkg00Front03.raw_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.raw_items

/-- info: 'SvelteSyntax.Pkg00Front03.value_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.value_table

/-- info: 'SvelteSyntax.Pkg00Front03.plus_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.plus_lt

/-- info: 'SvelteSyntax.Pkg00Front03.quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.quoted

/-- info: 'SvelteSyntax.Pkg00Front03.value_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.value_shape

/-- info: 'SvelteSyntax.Pkg00Front03.nullable_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.nullable_table

/-- info: 'SvelteSyntax.Pkg00Front03.value_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.value_lt

/-- info: 'SvelteSyntax.Pkg00Front03.await_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.await_items

/-- info: 'SvelteSyntax.Pkg00Front03.kind_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.kind_text

/-- info: 'SvelteSyntax.Pkg00Front03.eNodes_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eNodes_map

/-- info: 'SvelteSyntax.Pkg00Front03.eBranches_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eBranches_map

/-- info: 'SvelteSyntax.Pkg00Front03.eOptNodes_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eOptNodes_map

/-- info: 'SvelteSyntax.Pkg00Front03.eOptClause_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eOptClause_map

/-- info: 'SvelteSyntax.Pkg00Front03.DerL.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.DerL.append

/-- info: 'SvelteSyntax.Pkg00Front03.DerL.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.DerL.mem

/-- info: 'SvelteSyntax.Pkg00Front03.der_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.der_of_match

/-- info: 'SvelteSyntax.Pkg00Front03.hidden_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.hidden_table

/-- info: 'SvelteSyntax.Pkg00Front03.hideL_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.hideL_filter

/-- info: 'SvelteSyntax.Pkg00Front03.All₂.map_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.All₂.map_eq

/-- info: 'SvelteSyntax.Pkg00Front03.All₂.map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.All₂.map

/-- info: 'SvelteSyntax.Pkg00Front03.All₂.filterMap' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.All₂.filterMap

/-- info: 'SvelteSyntax.Pkg00Front03.All₂.isEmpty_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.All₂.isEmpty_eq

/-- info: 'SvelteSyntax.Pkg00Front03.isTree_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.isTree_item

/-- info: 'SvelteSyntax.Pkg00Front03.trees_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.trees_items

/-- info: 'SvelteSyntax.Pkg00Front03.kids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.kids_rel

/-- info: 'SvelteSyntax.Pkg00Front03.H.cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.H.cases

/-- info: 'SvelteSyntax.Pkg00Front03.H.label_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.H.label_eq

/-- info: 'SvelteSyntax.Pkg00Front03.pick_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.pick_rel

/-- info: 'SvelteSyntax.Pkg00Front03.need_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.need_rel

/-- info: 'SvelteSyntax.Pkg00Front03.pickq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.pickq_rel

/-- info: 'SvelteSyntax.Pkg00Front03.picks_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.picks_rel

/-- info: 'SvelteSyntax.Pkg00Front03.slice_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.slice_part

/-- info: 'SvelteSyntax.Pkg00Front03.len_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.len_eq

/-- info: 'SvelteSyntax.Pkg00Front03.drop_takeWhile' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.drop_takeWhile

/-- info: 'SvelteSyntax.Pkg00Front03.jsOf_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.jsOf_text

/-- info: 'SvelteSyntax.Pkg00Front03.H.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.H.text

/-- info: 'SvelteSyntax.Pkg00Front03.H.text_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.H.text_of

/-- info: 'SvelteSyntax.Pkg00Front03.T.textOf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.T.textOf

/-- info: 'SvelteSyntax.Pkg00Front03.T.js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.T.js

/-- info: 'SvelteSyntax.Pkg00Front03.T.ident' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.T.ident

/-- info: 'SvelteSyntax.Pkg00Front03.H.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.H.node

/-- info: 'SvelteSyntax.Pkg00Front03.split_tree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.split_tree

/-- info: 'SvelteSyntax.Pkg00Front03.items_cons_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_cons_inj

/-- info: 'SvelteSyntax.Pkg00Front03.items_nil_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_nil_cons

/-- info: 'SvelteSyntax.Pkg00Front03.text_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.text_rel

/-- info: 'SvelteSyntax.Pkg00Front03.chunks_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.chunks_rel

/-- info: 'SvelteSyntax.Pkg00Front03.picks_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.picks_val

/-- info: 'SvelteSyntax.Pkg00Front03.attrValue_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.attrValue_eq

/-- info: 'SvelteSyntax.Pkg00Front03.exprs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.exprs_rel

/-- info: 'SvelteSyntax.Pkg00Front03.attrValue_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.attrValue_rel

/-- info: 'SvelteSyntax.Pkg00Front03.H.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.H.children

/-- info: 'SvelteSyntax.Pkg00Front03.optValue_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.optValue_rel

/-- info: 'SvelteSyntax.Pkg00Front03.value_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.value_ok

/-- info: 'SvelteSyntax.Pkg00Front03.innerValue_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.innerValue_rel

/-- info: 'SvelteSyntax.Pkg00Front03.simpleD_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.simpleD_rel

/-- info: 'SvelteSyntax.Pkg00Front03.partsD_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.partsD_rel

/-- info: 'SvelteSyntax.Pkg00Front03.T.part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.T.part

/-- info: 'SvelteSyntax.Pkg00Front03.namedD_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.namedD_rel

/-- info: 'SvelteSyntax.Pkg00Front03.kind_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.kind_rel

/-- info: 'SvelteSyntax.Pkg00Front03.directive_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.directive_rel

/-- info: 'SvelteSyntax.Pkg00Front03.attrItem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.attrItem_eq

/-- info: 'SvelteSyntax.Pkg00Front03.attributeOf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.attributeOf_rel

/-- info: 'SvelteSyntax.Pkg00Front03.itemOf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.itemOf_rel

/-- info: 'SvelteSyntax.Pkg00Front03.filterMap_rel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.filterMap_rel

/-- info: 'SvelteSyntax.Pkg00Front03.startTag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.startTag_rel

/-- info: 'SvelteSyntax.Pkg00Front03.staticAttr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.staticAttr_rel

/-- info: 'SvelteSyntax.Pkg00Front03.textarea_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.textarea_rel

/-- info: 'SvelteSyntax.Pkg00Front03.Tiled.split' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Tiled.split

/-- info: 'SvelteSyntax.Pkg00Front03.items_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.items_split

/-- info: 'SvelteSyntax.Pkg00Front03.pick_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.pick_split

/-- info: 'SvelteSyntax.Pkg00Front03.split_node' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.split_node

/-- info: 'SvelteSyntax.Pkg00Front03.tag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.tag_rel

/-- info: 'SvelteSyntax.Pkg00Front03.selfClosing_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.selfClosing_rel

/-- info: 'SvelteSyntax.Pkg00Front03.pick_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.pick_eq

/-- info: 'SvelteSyntax.Pkg00Front03.cpsToString_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.cpsToString_inv

/-- info: 'SvelteSyntax.Pkg00Front03.raw_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.raw_rel

/-- info: 'SvelteSyntax.Pkg00Front03.await_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.await_rel

/-- info: 'SvelteSyntax.Pkg00Front03.scan_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.scan_ge

/-- info: 'SvelteSyntax.Pkg00Front03.scan_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.scan_rel

/-- info: 'SvelteSyntax.Pkg00Front03.skipWs_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.skipWs_slice

/-- info: 'SvelteSyntax.Pkg00Front03.params_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.params_rel

/-- info: 'SvelteSyntax.Pkg00Front03.content_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.content_rel

/-- info: 'SvelteSyntax.Pkg00Front03.tagged_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.tagged_rel

/-- info: 'SvelteSyntax.Pkg00Front03.element_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.element_rel

/-- info: 'SvelteSyntax.Pkg00Front03.elseFragment_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.elseFragment_rel

/-- info: 'SvelteSyntax.Pkg00Front03.needExt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.needExt_rel

/-- info: 'SvelteSyntax.Pkg00Front03.ifAlternate_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ifAlternate_rel

/-- info: 'SvelteSyntax.Pkg00Front03.inner_ext_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.inner_ext_rel

/-- info: 'SvelteSyntax.Pkg00Front03.awaitClause_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.awaitClause_rel

/-- info: 'SvelteSyntax.Pkg00Front03.awaitRest_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.awaitRest_rel

/-- info: 'SvelteSyntax.Pkg00Front03.block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.block_rel

/-- info: 'SvelteSyntax.Pkg00Front03.specialTag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.specialTag_rel

/-- info: 'SvelteSyntax.Pkg00Front03.inner_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.inner_rel

/-- info: 'SvelteSyntax.Pkg00Front03.node_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.node_rel

/-- info: 'SvelteSyntax.Pkg00Front03.All₂.attach_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.All₂.attach_map

/-- info: 'SvelteSyntax.Pkg00Front03.nodes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.nodes_rel

/-- info: 'SvelteSyntax.Pkg00Front03.statics_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.statics_rel

/-- info: 'SvelteSyntax.Pkg00Front03.script_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.script_rel

/-- info: 'SvelteSyntax.Pkg00Front03.style_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.style_rel

/-- info: 'SvelteSyntax.Pkg00Front03.isOptions_eNode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.isOptions_eNode

/-- info: 'SvelteSyntax.Pkg00Front03.optionsOf_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.optionsOf_map

/-- info: 'SvelteSyntax.Pkg00Front03.template_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.template_map

/-- info: 'SvelteSyntax.Pkg00Front03.component_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.component_rel

/-- info: 'SvelteSyntax.Pkg00Front03.same_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.same_meaning

/-- info: 'SvelteSyntax.Pkg00Front03.ws_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ws_everywhere

/-- info: 'SvelteSyntax.Pkg00Front03.in_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.in_tags

/-- info: 'SvelteSyntax.Pkg00Front03.mem_runsOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.mem_runsOf

/-- info: 'SvelteSyntax.Pkg00Front03.hasStyle_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.hasStyle_of

/-- info: 'SvelteSyntax.Pkg00Front03.inLineComment_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.inLineComment_of

/-- info: 'SvelteSyntax.Pkg00Front03.replaceable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.replaceable_sound

/-- info: 'SvelteSyntax.Pkg00Front03.coveredBy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.coveredBy_sound

/-- info: 'SvelteSyntax.Pkg00Front03.lineTerminator_ws' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.lineTerminator_ws

/-- info: 'SvelteSyntax.Pkg00Front03.line_terminators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.line_terminators

/-- info: 'SvelteSyntax.Pkg00Front03.optional_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.optional_match

/-- info: 'SvelteSyntax.Pkg00Front03.optional_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.optional_parts

/-- info: 'SvelteSyntax.Pkg00Front03.optional_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.optional_same

/-- info: 'SvelteSyntax.Pkg00Front03.eqI_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eqI_eq

/-- info: 'SvelteSyntax.Pkg00Front03.eqL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eqL_eq

/-- info: 'SvelteSyntax.Pkg00Front03.sameSkeleton_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.sameSkeleton_sound

/-- info: 'SvelteSyntax.Pkg00Front03.wsRuns_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.wsRuns_sound

/-- info: 'SvelteSyntax.Pkg00Front03.mem_cuts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.mem_cuts

/-- info: 'SvelteSyntax.Pkg00Front03.cuts_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.cuts_mem

/-- info: 'SvelteSyntax.Pkg00Front03.sameExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.sameExt_sound

/-- info: 'SvelteSyntax.Pkg00Front03.certified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.certified_sound

/-- info: 'SvelteSyntax.Pkg00Front03.noExt_inputs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.noExt_inputs

/-- info: 'SvelteSyntax.Pkg00Front03.example_in_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_in_tags

/-- info: 'SvelteSyntax.Pkg00Front03.example_every_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_every_kind

/-- info: 'SvelteSyntax.Pkg00Front03.example_line_terminators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_line_terminators

/-- info: 'SvelteSyntax.Pkg00Front03.example_optional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_optional

/-- info: 'SvelteSyntax.Pkg00Front03.example_optional_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_optional_meaning

/-- info: 'SvelteSyntax.Pkg00Front03.example_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_snippet

/-- info: 'SvelteSyntax.Pkg00Front03.example_not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_not_ws

/-- info: 'SvelteSyntax.Pkg00Front03.example_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.example_joined

/-- info: 'SvelteSyntax.Pkg00Front03.many_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.many_mem

/-- info: 'SvelteSyntax.Pkg00Front03.many1_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.many1_mem

/-- info: 'SvelteSyntax.Pkg00Front03.eat_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.eat_mem

/-- info: 'SvelteSyntax.Pkg00Front03.split_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.split_at

/-- info: 'SvelteSyntax.Pkg00Front03.Plain.right' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Plain.right

/-- info: 'SvelteSyntax.Pkg00Front03.Plain.ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.Plain.ws

/-- info: 'SvelteSyntax.Pkg00Front03.isWs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.isWs_iff

/-- info: 'SvelteSyntax.Pkg00Front03.tsAttr_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.tsAttr_plain

/-- info: 'SvelteSyntax.Pkg00Front03.lang_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.lang_plain

/-- info: 'SvelteSyntax.Pkg00Front03.tsAttr_lang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.tsAttr_lang

/-- info: 'SvelteSyntax.Pkg00Front03.ts_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ts_prefix

/-- info: 'SvelteSyntax.Pkg00Front03.tsLang_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.tsLang_quoted

/-- info: 'SvelteSyntax.Pkg00Front03.ts_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ts_quoted

/-- info: 'SvelteSyntax.Pkg00Front03.ts_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ts_unquoted

/-- info: 'SvelteSyntax.Pkg00Front03.ts_after_equals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ts_after_equals

/-- info: 'SvelteSyntax.Pkg00Front03.ts_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.ts_examples

/-- info: 'SvelteSyntax.Pkg00Front03.sameWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.sameWith_sound

/-- info: 'SvelteSyntax.Pkg00Front03.everyRun_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.everyRun_ws

/-- info: 'SvelteSyntax.Pkg00Front03.everywhere_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.everywhere_sound

/-- info: 'SvelteSyntax.Pkg00Front03.places_top_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.places_top_level

/-- info: 'SvelteSyntax.Pkg00Front03.places_start_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.places_start_tag

/-- info: 'SvelteSyntax.Pkg00Front03.places_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.places_block

/-- info: 'SvelteSyntax.Pkg00Front03.places_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.places_tag

/-- info: 'SvelteSyntax.Pkg00Front03.places_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front03.places_not
