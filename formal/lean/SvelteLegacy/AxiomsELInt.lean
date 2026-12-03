/-
  Annex D.11 (SvelteLegacy): axiom audit of the files `SvelteLegacy/ELInt*.lean` (area "el-int":
  the server side of lifecycle callbacks and of `svelte:self`). Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed
  here (sec-annex-d-lean-checking, sec-annex-d-legacy-el-int).
-/

import SvelteLegacy.ELIntServer

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.visit_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.visit_eq

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.visitL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.visitL_eq

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.postL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.postL_append

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.visit_post' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.visit_post

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.serL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.serL_append

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.serL_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.serL_rep

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rN_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rN_ser

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rL_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rL_ser

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.odOf_onDestroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.odOf_onDestroy

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.server_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.server_self

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rep_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rep_ok

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rN_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rN_ok

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rL_ok

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.visit_onDestroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.visit_onDestroy

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.server_only_ondestroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.server_only_ondestroy

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.ownL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.ownL_append

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.kidsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.kidsL_append

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rep_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rep_own

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rep_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rep_kids

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rN_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rN_tree

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.rL_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.rL_tree

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.server_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.server_order

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.post_numI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.post_numI

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.post_numL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.post_numL

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.post_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.post_num

/-- info: 'SvelteLegacy.LegacyFull.ELIntServer.server_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.ELIntServer.server_render
