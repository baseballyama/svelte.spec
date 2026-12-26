/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the axioms of its theorems.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Examples

/-- info: 'SvelteRender.Pkg13Transitions06.splitAt_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.splitAt_ne

/-- info: 'SvelteRender.Pkg13Transitions06.splitAt_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.splitAt_cons

/-- info: 'SvelteRender.Pkg13Transitions06.splitAt_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.splitAt_one

/-- info: 'SvelteRender.Pkg13Transitions06.splitAt_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.splitAt_first

/-- info: 'SvelteRender.Pkg13Transitions06.cut_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.cut_none

/-- info: 'SvelteRender.Pkg13Transitions06.cut_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.cut_some

/-- info: 'SvelteRender.Pkg13Transitions06.dropWhile_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dropWhile_head

/-- info: 'SvelteRender.Pkg13Transitions06.dropWhile_white' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dropWhile_white

/-- info: 'SvelteRender.Pkg13Transitions06.trim_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.trim_pad

/-- info: 'SvelteRender.Pkg13Transitions06.white_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.white_not

/-- info: 'SvelteRender.Pkg13Transitions06.text_semi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.text_semi

/-- info: 'SvelteRender.Pkg13Transitions06.parse_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.parse_text

/-- info: 'SvelteRender.Pkg13Transitions06.parse_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.parse_empty

/-- info: 'SvelteRender.Pkg13Transitions06.parse_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.parse_rest

/-- info: 'SvelteRender.Pkg13Transitions06.parse_decls_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.parse_decls_from

/-- info: 'SvelteRender.Pkg13Transitions06.parse_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.parse_decls

/-- info: 'SvelteRender.Pkg13Transitions06.lookup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lookup_map

/-- info: 'SvelteRender.Pkg13Transitions06.lookup_none_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lookup_none_of

/-- info: 'SvelteRender.Pkg13Transitions06.lookup_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lookup_setProp

/-- info: 'SvelteRender.Pkg13Transitions06.lookup_setAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lookup_setAll

/-- info: 'SvelteRender.Pkg13Transitions06.parse_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.parse_lookup

/-- info: 'SvelteRender.Pkg13Transitions06.natF_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.natF_lt

/-- info: 'SvelteRender.Pkg13Transitions06.natF_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.natF_le

/-- info: 'SvelteRender.Pkg13Transitions06.points_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.points_pos

/-- info: 'SvelteRender.Pkg13Transitions06.points_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.points_append

/-- info: 'SvelteRender.Pkg13Transitions06.between_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.between_skip

/-- info: 'SvelteRender.Pkg13Transitions06.keyframeValue_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.keyframeValue_from

/-- info: 'SvelteRender.Pkg13Transitions06.natF_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.natF_ne

/-- info: 'SvelteRender.Pkg13Transitions06.div_self_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.div_self_sub

/-- info: 'SvelteRender.Pkg13Transitions06.keyframeValue_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.keyframeValue_at

/-- info: 'SvelteRender.Pkg13Transitions06.keyframeValue_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.keyframeValue_between

/-- info: 'SvelteRender.Pkg13Transitions06.keyframeValue_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.keyframeValue_none

/-- info: 'SvelteRender.Pkg13Transitions06.run_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.run_set

/-- info: 'SvelteRender.Pkg13Transitions06.mgr_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.mgr_set

/-- info: 'SvelteRender.Pkg13Transitions06.run_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.run_abort

/-- info: 'SvelteRender.Pkg13Transitions06.run_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.run_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.of_eq

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.refl

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.trans

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.setRun

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.abort

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.abortOpt

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.deact

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.setMgr

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.decr

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.getConfig

/-- info: 'SvelteRender.Pkg13Transitions06.I.cps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.I.cps

/-- info: 'SvelteRender.Pkg13Transitions06.V.quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.quiet

/-- info: 'SvelteRender.Pkg13Transitions06.V.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.same

/-- info: 'SvelteRender.Pkg13Transitions06.V.log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.log

/-- info: 'SvelteRender.Pkg13Transitions06.V.tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.tasks

/-- info: 'SvelteRender.Pkg13Transitions06.V.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.finish

/-- info: 'SvelteRender.Pkg13Transitions06.V.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.start

/-- info: 'SvelteRender.Pkg13Transitions06.I.Mi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.I.Mi

/-- info: 'SvelteRender.Pkg13Transitions06.I.Mo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.I.Mo

/-- info: 'SvelteRender.Pkg13Transitions06.Mi.simple' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Mi.simple

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.of_eq

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.refl

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.trans

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.setRun

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.abort

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.abortOpt

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.deact

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.setMgr

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.decr

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.finish

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.mono

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.back

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.start

/-- info: 'SvelteRender.Pkg13Transitions06.V.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.push

/-- info: 'SvelteRender.Pkg13Transitions06.V.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.launch

/-- info: 'SvelteRender.Pkg13Transitions06.V.dropX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.dropX

/-- info: 'SvelteRender.Pkg13Transitions06.V.runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.runTransition

/-- info: 'SvelteRender.Pkg13Transitions06.V.setIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.setIn

/-- info: 'SvelteRender.Pkg13Transitions06.V.setOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.setOut

/-- info: 'SvelteRender.Pkg13Transitions06.V.doTask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.doTask

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.cps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.cps

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.mi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.mi

/-- info: 'SvelteRender.Pkg13Transitions06.Qu.mo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Qu.mo

/-- info: 'SvelteRender.Pkg13Transitions06.Ab.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Ab.trans

/-- info: 'SvelteRender.Pkg13Transitions06.Ab.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Ab.mono

/-- info: 'SvelteRender.Pkg13Transitions06.Ab.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Ab.of_eq

/-- info: 'SvelteRender.Pkg13Transitions06.Dz.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Dz.trans

/-- info: 'SvelteRender.Pkg13Transitions06.Dz.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Dz.mono

/-- info: 'SvelteRender.Pkg13Transitions06.Dz.quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Dz.quiet

/-- info: 'SvelteRender.Pkg13Transitions06.Dz.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Dz.refl

/-- info: 'SvelteRender.Pkg13Transitions06.dz_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_stop

/-- info: 'SvelteRender.Pkg13Transitions06.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lookup_mem

/-- info: 'SvelteRender.Pkg13Transitions06.dz_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_anim

/-- info: 'SvelteRender.Pkg13Transitions06.dz_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_el

/-- info: 'SvelteRender.Pkg13Transitions06.dz_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_L

/-- info: 'SvelteRender.Pkg13Transitions06.dz_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_U

/-- info: 'SvelteRender.Pkg13Transitions06.dz_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_sweepL

/-- info: 'SvelteRender.Pkg13Transitions06.dz_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.dz_sweepU

/-- info: 'SvelteRender.Pkg13Transitions06.L.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.L.keep

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.refl

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.trans

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.mono

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.rs

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.rt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.rt

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.mgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.mgr

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.keepL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.keepL

/-- info: 'SvelteRender.Pkg13Transitions06.Rs.config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rs.config

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.keepR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.keepR

/-- info: 'SvelteRender.Pkg13Transitions06.inRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.inRun

/-- info: 'SvelteRender.Pkg13Transitions06.V.transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.transitionIn

/-- info: 'SvelteRender.Pkg13Transitions06.outRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.outRun

/-- info: 'SvelteRender.Pkg13Transitions06.V.transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.transitionOut

/-- info: 'SvelteRender.Pkg13Transitions06.V.animate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.animate

/-- info: 'SvelteRender.Pkg13Transitions06.TI.mgr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.mgr

/-- info: 'SvelteRender.Pkg13Transitions06.TI.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.lt

/-- info: 'SvelteRender.Pkg13Transitions06.TI.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.left

/-- info: 'SvelteRender.Pkg13Transitions06.TI.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.right

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.tOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.tOf

/-- info: 'SvelteRender.Pkg13Transitions06.Gn.fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Gn.fr

/-- info: 'SvelteRender.Pkg13Transitions06.TI.keep'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.keep'

/-- info: 'SvelteRender.Pkg13Transitions06.TI.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.keep

/-- info: 'SvelteRender.Pkg13Transitions06.Old.keep'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Old.keep'

/-- info: 'SvelteRender.Pkg13Transitions06.Old.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Old.left

/-- info: 'SvelteRender.Pkg13Transitions06.Old.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Old.right

/-- info: 'SvelteRender.Pkg13Transitions06.Fr.bnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fr.bnd

/-- info: 'SvelteRender.Pkg13Transitions06.Fresh.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Fresh.keep

/-- info: 'SvelteRender.Pkg13Transitions06.Up.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Up.refl

/-- info: 'SvelteRender.Pkg13Transitions06.Pre.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Pre.left

/-- info: 'SvelteRender.Pkg13Transitions06.disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.disj

/-- info: 'SvelteRender.Pkg13Transitions06.Up.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Up.next

/-- info: 'SvelteRender.Pkg13Transitions06.Up.old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Up.old

/-- info: 'SvelteRender.Pkg13Transitions06.Up.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Up.seq

/-- info: 'SvelteRender.Pkg13Transitions06.Up.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Up.trans

/-- info: 'SvelteRender.Pkg13Transitions06.len_abortOpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions06.len_setMgr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_setMgr

/-- info: 'SvelteRender.Pkg13Transitions06.len_deact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_deact

/-- info: 'SvelteRender.Pkg13Transitions06.len_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_config

/-- info: 'SvelteRender.Pkg13Transitions06.len_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_finish

/-- info: 'SvelteRender.Pkg13Transitions06.len_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_start

/-- info: 'SvelteRender.Pkg13Transitions06.len_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.len_run

/-- info: 'SvelteRender.Pkg13Transitions06.transitionIn_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.transitionIn_len

/-- info: 'SvelteRender.Pkg13Transitions06.transitionOut_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.transitionOut_len

/-- info: 'SvelteRender.Pkg13Transitions06.animate_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.animate_len

/-- info: 'SvelteRender.Pkg13Transitions06.inFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.inFold

/-- info: 'SvelteRender.Pkg13Transitions06.outFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.outFold

/-- info: 'SvelteRender.Pkg13Transitions06.lvI_mans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lvI_mans

/-- info: 'SvelteRender.Pkg13Transitions06.pauseUnit_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.pauseUnit_up

/-- info: 'SvelteRender.Pkg13Transitions06.resumeUnit_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.resumeUnit_up

/-- info: 'SvelteRender.Pkg13Transitions06.mapU_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.mapU_up

/-- info: 'SvelteRender.Pkg13Transitions06.addU_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.addU_up

/-- info: 'SvelteRender.Pkg13Transitions06.blockUpd_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.blockUpd_up

/-- info: 'SvelteRender.Pkg13Transitions06.instL_anims' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.instL_anims

/-- info: 'SvelteRender.Pkg13Transitions06.New.qu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.New.qu

/-- info: 'SvelteRender.Pkg13Transitions06.create_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.create_up

/-- info: 'SvelteRender.Pkg13Transitions06.animateItems_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.animateItems_up

/-- info: 'SvelteRender.Pkg13Transitions06.Good.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Good.groups

/-- info: 'SvelteRender.Pkg13Transitions06.updL_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.updL_up

/-- info: 'SvelteRender.Pkg13Transitions06.tree_abortOpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions06.tree_deact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_deact

/-- info: 'SvelteRender.Pkg13Transitions06.tree_decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_decr

/-- info: 'SvelteRender.Pkg13Transitions06.tree_config' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_config

/-- info: 'SvelteRender.Pkg13Transitions06.tree_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_finish

/-- info: 'SvelteRender.Pkg13Transitions06.tree_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_start

/-- info: 'SvelteRender.Pkg13Transitions06.tree_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_launch

/-- info: 'SvelteRender.Pkg13Transitions06.tree_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_run

/-- info: 'SvelteRender.Pkg13Transitions06.tree_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_in

/-- info: 'SvelteRender.Pkg13Transitions06.tree_doTask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.tree_doTask

/-- info: 'SvelteRender.Pkg13Transitions06.launch_tasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.launch_tasks

/-- info: 'SvelteRender.Pkg13Transitions06.doTask_tasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.doTask_tasks

/-- info: 'SvelteRender.Pkg13Transitions06.TI.rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.rs

/-- info: 'SvelteRender.Pkg13Transitions06.Bnd.rs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Bnd.rs

/-- info: 'SvelteRender.Pkg13Transitions06.Bnd.dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Bnd.dk

/-- info: 'SvelteRender.Pkg13Transitions06.TI.owns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.owns

/-- info: 'SvelteRender.Pkg13Transitions06.TI.sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.sweep

/-- info: 'SvelteRender.Pkg13Transitions06.I.w' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.I.w

/-- info: 'SvelteRender.Pkg13Transitions06.drain1_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.drain1_up

/-- info: 'SvelteRender.Pkg13Transitions06.drain_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.drain_up

/-- info: 'SvelteRender.Pkg13Transitions06.V.ex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.V.ex

/-- info: 'SvelteRender.Pkg13Transitions06.stepAt_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.stepAt_i

/-- info: 'SvelteRender.Pkg13Transitions06.settle_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.settle_up

/-- info: 'SvelteRender.Pkg13Transitions06.TI.base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.TI.base

/-- info: 'SvelteRender.Pkg13Transitions06.runEffs_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.runEffs_up

/-- info: 'SvelteRender.Pkg13Transitions06.finish_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.finish_rest

/-- info: 'SvelteRender.Pkg13Transitions06.finish_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.finish_tree

/-- info: 'SvelteRender.Pkg13Transitions06.reach_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.reach_rest

/-- info: 'SvelteRender.Pkg13Transitions06.started_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.started_before

/-- info: 'SvelteRender.Pkg13Transitions06.started_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.started_after

/-- info: 'SvelteRender.Pkg13Transitions06.lookup_getLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.lookup_getLast

/-- info: 'SvelteRender.Pkg13Transitions06.run_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.run_css

/-- info: 'SvelteRender.Pkg13Transitions06.kfs_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.kfs_get

/-- info: 'SvelteRender.Pkg13Transitions06.kfs_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.kfs_len

/-- info: 'SvelteRender.Pkg13Transitions06.run_css_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.run_css_identity

/-- info: 'SvelteRender.Pkg13Transitions06.css_upfront' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.css_upfront

/-- info: 'SvelteRender.Pkg13Transitions06.begin_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.begin_unique

/-- info: 'SvelteRender.Pkg13Transitions06.step_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.step_adds

/-- info: 'SvelteRender.Pkg13Transitions06.css_no_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.css_no_later

/-- info: 'SvelteRender.Pkg13Transitions06.run_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.run_fill

/-- info: 'SvelteRender.Pkg13Transitions06.runValue_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.runValue_aborted

/-- info: 'SvelteRender.Pkg13Transitions06.intro_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.intro_gone

/-- info: 'SvelteRender.Pkg13Transitions06.outro_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.outro_stays

/-- info: 'SvelteRender.Pkg13Transitions06.wait_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.wait_log

/-- info: 'SvelteRender.Pkg13Transitions06.intro_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.intro_waits

/-- info: 'SvelteRender.Pkg13Transitions06.intro_replaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.intro_replaces

/-- info: 'SvelteRender.Pkg13Transitions06.outro_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.outro_waits

/-- info: 'SvelteRender.Pkg13Transitions06.foldl_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.foldl_none

/-- info: 'SvelteRender.Pkg13Transitions06.elValue_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.elValue_run

/-- info: 'SvelteRender.Pkg13Transitions06.elValue_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.elValue_own

/-- info: 'SvelteRender.Pkg13Transitions06.rf3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.rf3

/-- info: 'SvelteRender.Pkg13Transitions06.rg3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.rg3

/-- info: 'SvelteRender.Pkg13Transitions06.rg4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.rg4

/-- info: 'SvelteRender.Pkg13Transitions06.rg5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.rg5

/-- info: 'SvelteRender.Pkg13Transitions06.rh6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.rh6

/-- info: 'SvelteRender.Pkg13Transitions06.sig_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_runs

/-- info: 'SvelteRender.Pkg13Transitions06.map_modify_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.map_modify_same

/-- info: 'SvelteRender.Pkg13Transitions06.sig_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_setRun

/-- info: 'SvelteRender.Pkg13Transitions06.sig_setMgr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_setMgr

/-- info: 'SvelteRender.Pkg13Transitions06.sig_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_abort

/-- info: 'SvelteRender.Pkg13Transitions06.sig_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions06.sig_stopAnim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_stopAnim

/-- info: 'SvelteRender.Pkg13Transitions06.sig_decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_decr

/-- info: 'SvelteRender.Pkg13Transitions06.sig_config' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_config

/-- info: 'SvelteRender.Pkg13Transitions06.sig_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_finish

/-- info: 'SvelteRender.Pkg13Transitions06.sig_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_start

/-- info: 'SvelteRender.Pkg13Transitions06.sig_stopFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_stopFold

/-- info: 'SvelteRender.Pkg13Transitions06.sig_destroyEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_destroyEl

/-- info: 'SvelteRender.Pkg13Transitions06.sig_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_destroyL

/-- info: 'SvelteRender.Pkg13Transitions06.sig_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_destroyU

/-- info: 'SvelteRender.Pkg13Transitions06.sig_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_sweepL

/-- info: 'SvelteRender.Pkg13Transitions06.sig_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_sweepU

/-- info: 'SvelteRender.Pkg13Transitions06.sig_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_sweep

/-- info: 'SvelteRender.Pkg13Transitions06.sig_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.sig_failCheck

/-- info: 'SvelteRender.Pkg13Transitions06.Rep.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rep.deact

/-- info: 'SvelteRender.Pkg13Transitions06.Rep.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Rep.push

/-- info: 'SvelteRender.Pkg13Transitions06.Kp.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Kp.refl

/-- info: 'SvelteRender.Pkg13Transitions06.Kp.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Kp.trans

/-- info: 'SvelteRender.Pkg13Transitions06.Kp.u' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.Kp.u

/-- info: 'SvelteRender.Pkg13Transitions06.startRun_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.startRun_kp

/-- info: 'SvelteRender.Pkg13Transitions06.finishRun_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.finishRun_kp

/-- info: 'SvelteRender.Pkg13Transitions06.launch_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.launch_kp

/-- info: 'SvelteRender.Pkg13Transitions06.pushRun_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.pushRun_kp

/-- info: 'SvelteRender.Pkg13Transitions06.runTransition_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.runTransition_kp

/-- info: 'SvelteRender.Pkg13Transitions06.doTask_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.doTask_kp

/-- info: 'SvelteRender.Pkg13Transitions06.foldl_kp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.foldl_kp

/-- info: 'SvelteRender.Pkg13Transitions06.drain_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.drain_kp

/-- info: 'SvelteRender.Pkg13Transitions06.resetRun_kp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.resetRun_kp

/-- info: 'SvelteRender.Pkg13Transitions06.transitionIn_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.transitionIn_kp

/-- info: 'SvelteRender.Pkg13Transitions06.transitionOut_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.transitionOut_kp

/-- info: 'SvelteRender.Pkg13Transitions06.applyAnimation_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.applyAnimation_kp

/-- info: 'SvelteRender.Pkg13Transitions06.create_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.create_kp

/-- info: 'SvelteRender.Pkg13Transitions06.pauseUnit_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.pauseUnit_kp

/-- info: 'SvelteRender.Pkg13Transitions06.resumeUnit_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.resumeUnit_kp

/-- info: 'SvelteRender.Pkg13Transitions06.mapU_kp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.mapU_kp

/-- info: 'SvelteRender.Pkg13Transitions06.addU_kp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.addU_kp

/-- info: 'SvelteRender.Pkg13Transitions06.blockUpd_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.blockUpd_kp

/-- info: 'SvelteRender.Pkg13Transitions06.animateItems_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.animateItems_kp

/-- info: 'SvelteRender.Pkg13Transitions06.updL_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.updL_kp

/-- info: 'SvelteRender.Pkg13Transitions06.settle_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.settle_kp

/-- info: 'SvelteRender.Pkg13Transitions06.finish_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.finish_kp

/-- info: 'SvelteRender.Pkg13Transitions06.reach_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.reach_rep

/-- info: 'SvelteRender.Pkg13Transitions06.replaced_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.replaced_gone

/-- info: 'SvelteRender.Pkg13Transitions06.intro_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.intro_fin

/-- info: 'SvelteRender.Pkg13Transitions06.runValue_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.runValue_css

/-- info: 'SvelteRender.Pkg13Transitions06.foldl_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.foldl_one

/-- info: 'SvelteRender.Pkg13Transitions06.elValue_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions06.elValue_only
