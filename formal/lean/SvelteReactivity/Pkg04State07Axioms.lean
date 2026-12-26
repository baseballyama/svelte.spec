/-
  Annex D.1, package 04-state-07: the axioms of the theorems. The build fails if a theorem uses another axiom than those of Lean's core
  library that are listed here (sec-annex-d-lean).
-/
import SvelteReactivity.Pkg04State07Examples

/-- info: 'SvelteReactivity.Pkg04State07.Heap.mark_prx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.mark_prx

/-- info: 'SvelteReactivity.Pkg04State07.Heap.mark_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.mark_ext

/-- info: 'SvelteReactivity.Pkg04State07.Heap.mark_trap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.mark_trap

/-- info: 'SvelteReactivity.Pkg04State07.Heap.strip_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.strip_self

/-- info: 'SvelteReactivity.Pkg04State07.Heap.strip_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.strip_ext

/-- info: 'SvelteReactivity.Pkg04State07.Heap.mem_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.mem_find

/-- info: 'SvelteReactivity.Pkg04State07.Heap.chain_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.chain_own

/-- info: 'SvelteReactivity.Pkg04State07.Heap.laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Heap.laws

/-- info: 'SvelteReactivity.Pkg04State07.mark_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.mark_beq

/-- info: 'SvelteReactivity.Pkg04State07.getProto_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.getProto_ext

/-- info: 'SvelteReactivity.Pkg04State07.proxifyO_steps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.proxifyO_steps

/-- info: 'SvelteReactivity.Pkg04State07.proxify_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.proxify_kept

/-- info: 'SvelteReactivity.Pkg04State07.createSP_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.createSP_kept

/-- info: 'SvelteReactivity.Pkg04State07.createSP_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.createSP_made

/-- info: 'SvelteReactivity.Pkg04State07.made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.made

/-- info: 'SvelteReactivity.Pkg04State07.kept_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.kept_iff

/-- info: 'SvelteReactivity.Pkg04State07.non_proxyable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.non_proxyable

/-- info: 'SvelteReactivity.Pkg04State07.exports_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.exports_kept

/-- info: 'SvelteReactivity.Pkg04State07.proxy_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.proxy_kept

/-- info: 'SvelteReactivity.Pkg04State07.marked_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.marked_kept

/-- info: 'SvelteReactivity.Pkg04State07.wrapper_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.wrapper_kept

/-- info: 'SvelteReactivity.Pkg04State07.wrapper_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.wrapper_nested

/-- info: 'SvelteReactivity.Pkg04State07.wrapper_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.wrapper_plain

/-- info: 'SvelteReactivity.Pkg04State07.Wr.imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Wr.imp

/-- info: 'SvelteReactivity.Pkg04State07.Wr.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Wr.bind

/-- info: 'SvelteReactivity.Pkg04State07.Wr.of_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Wr.of_all

/-- info: 'SvelteReactivity.Pkg04State07.Wr.exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Wr.exec

/-- info: 'SvelteReactivity.Pkg04State07.Wr.quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Wr.quiet

/-- info: 'SvelteReactivity.Pkg04State07.lset_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.lset_length

/-- info: 'SvelteReactivity.Pkg04State07.prxAt_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.prxAt_lt

/-- info: 'SvelteReactivity.Pkg04State07.Grow.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Grow.of

/-- info: 'SvelteReactivity.Pkg04State07.Grow.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Grow.refl

/-- info: 'SvelteReactivity.Pkg04State07.Grow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Grow.trans

/-- info: 'SvelteReactivity.Pkg04State07.Grow.has' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Grow.has

/-- info: 'SvelteReactivity.Pkg04State07.Grow.has'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Grow.has'

/-- info: 'SvelteReactivity.Pkg04State07.Foot.ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.ret

/-- info: 'SvelteReactivity.Pkg04State07.Foot.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.pure

/-- info: 'SvelteReactivity.Pkg04State07.Foot.throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.throw

/-- info: 'SvelteReactivity.Pkg04State07.Foot.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.bind

/-- info: 'SvelteReactivity.Pkg04State07.Foot.getS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.getS

/-- info: 'SvelteReactivity.Pkg04State07.Foot.peekS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.peekS

/-- info: 'SvelteReactivity.Pkg04State07.Foot.getH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.getH

/-- info: 'SvelteReactivity.Pkg04State07.Foot.setS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.setS

/-- info: 'SvelteReactivity.Pkg04State07.Foot.setSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.setSrc

/-- info: 'SvelteReactivity.Pkg04State07.Foot.check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.check

/-- info: 'SvelteReactivity.Pkg04State07.Foot.newSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.newSrc

/-- info: 'SvelteReactivity.Pkg04State07.Foot.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.step

/-- info: 'SvelteReactivity.Pkg04State07.createProp_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.createProp_grow

/-- info: 'SvelteReactivity.Pkg04State07.proxifyO_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.proxifyO_grow

/-- info: 'SvelteReactivity.Pkg04State07.Foot.proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.proxify

/-- info: 'SvelteReactivity.Pkg04State07.Hd.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Hd.of

/-- info: 'SvelteReactivity.Pkg04State07.Hd.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Hd.grow

/-- info: 'SvelteReactivity.Pkg04State07.Hd.ver' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Hd.ver

/-- info: 'SvelteReactivity.Pkg04State07.Hd.src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Hd.src

/-- info: 'SvelteReactivity.Pkg04State07.Foot.inS_ver' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.inS_ver

/-- info: 'SvelteReactivity.Pkg04State07.Foot.inS_missing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.inS_missing

/-- info: 'SvelteReactivity.Pkg04State07.Foot.in_prim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.in_prim

/-- info: 'SvelteReactivity.Pkg04State07.Foot.inS_js' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.inS_js

/-- info: 'SvelteReactivity.Pkg04State07.Foot.inS_bump' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.inS_bump

/-- info: 'SvelteReactivity.Pkg04State07.Foot.bumpVersion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.bumpVersion

/-- info: 'SvelteReactivity.Pkg04State07.Foot.extendLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.extendLen

/-- info: 'SvelteReactivity.Pkg04State07.Foot.createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.createProp

/-- info: 'SvelteReactivity.Pkg04State07.Foot.truncOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.truncOne

/-- info: 'SvelteReactivity.Pkg04State07.Foot.truncate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.truncate

/-- info: 'SvelteReactivity.Pkg04State07.Foot.toLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.toLen

/-- info: 'SvelteReactivity.Pkg04State07.Foot.added' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.added

/-- info: 'SvelteReactivity.Pkg04State07.Foot.callSetter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.callSetter

/-- info: 'SvelteReactivity.Pkg04State07.Foot.psetRest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.psetRest

/-- info: 'SvelteReactivity.Pkg04State07.Foot.psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.psetTail

/-- info: 'SvelteReactivity.Pkg04State07.Foot.psetHit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.psetHit

/-- info: 'SvelteReactivity.Pkg04State07.Foot.pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.pset

/-- info: 'SvelteReactivity.Pkg04State07.Foot.psetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.psetX

/-- info: 'SvelteReactivity.Pkg04State07.Foot.proxySetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.proxySetX

/-- info: 'SvelteReactivity.Pkg04State07.Foot.objs_lset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.objs_lset

/-- info: 'SvelteReactivity.Pkg04State07.Foot.objSet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.objSet

/-- info: 'SvelteReactivity.Pkg04State07.Foot.objDel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.objDel

/-- info: 'SvelteReactivity.Pkg04State07.Foot.pdelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.pdelete

/-- info: 'SvelteReactivity.Pkg04State07.Foot.tGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.tGet

/-- info: 'SvelteReactivity.Pkg04State07.initial_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.initial_grow

/-- info: 'SvelteReactivity.Pkg04State07.Foot.pget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.pget

/-- info: 'SvelteReactivity.Pkg04State07.Foot.vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.vGet

/-- info: 'SvelteReactivity.Pkg04State07.Foot.setVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.setVal

/-- info: 'SvelteReactivity.Pkg04State07.Foot.delVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.delVal

/-- info: 'SvelteReactivity.Pkg04State07.Foot.pushVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.pushVal

/-- info: 'SvelteReactivity.Pkg04State07.Foot.conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.conv

/-- info: 'SvelteReactivity.Pkg04State07.Foot.setVarX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.setVarX

/-- info: 'SvelteReactivity.Pkg04State07.Foot.stateVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.stateVar

/-- info: 'SvelteReactivity.Pkg04State07.Foot.getVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.getVar

/-- info: 'SvelteReactivity.Pkg04State07.Foot.alloc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.alloc

/-- info: 'SvelteReactivity.Pkg04State07.Foot.attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.attempt

/-- info: 'SvelteReactivity.Pkg04State07.foot_ctx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.foot_ctx

/-- info: 'SvelteReactivity.Pkg04State07.Act.foot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Act.foot

/-- info: 'SvelteReactivity.Pkg04State07.runActs_foot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.runActs_foot

/-- info: 'SvelteReactivity.Pkg04State07.pre_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.pre_all

/-- info: 'SvelteReactivity.Pkg04State07.Foot.exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Foot.exec

/-- info: 'SvelteReactivity.Pkg04State07.target_unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.target_unchanged

/-- info: 'SvelteReactivity.Pkg04State07.nodup_proxy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.nodup_proxy

/-- info: 'SvelteReactivity.Pkg04State07.mem_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.mem_unique

/-- info: 'SvelteReactivity.Pkg04State07.not_has_but' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.not_has_but

/-- info: 'SvelteReactivity.Pkg04State07.SrcAt.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.SrcAt.grow

/-- info: 'SvelteReactivity.Pkg04State07.Holds.foot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Holds.foot

/-- info: 'SvelteReactivity.Pkg04State07.Holds.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Holds.run

/-- info: 'SvelteReactivity.Pkg04State07.Holds.read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Holds.read

/-- info: 'SvelteReactivity.Pkg04State07.new_cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.new_cur

/-- info: 'SvelteReactivity.Pkg04State07.createProp_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.createProp_val

/-- info: 'SvelteReactivity.Pkg04State07.tHas_of_gop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.tHas_of_gop

/-- info: 'SvelteReactivity.Pkg04State07.get_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.get_holds

/-- info: 'SvelteReactivity.Pkg04State07.Settable.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Settable.grow

/-- info: 'SvelteReactivity.Pkg04State07.bind_ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.bind_ret

/-- info: 'SvelteReactivity.Pkg04State07.bind_err'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.bind_err'

/-- info: 'SvelteReactivity.Pkg04State07.Stored.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Stored.of

/-- info: 'SvelteReactivity.Pkg04State07.Stored.foot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Stored.foot

/-- info: 'SvelteReactivity.Pkg04State07.Stored.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Stored.after

/-- info: 'SvelteReactivity.Pkg04State07.Stored.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Stored.first

/-- info: 'SvelteReactivity.Pkg04State07.conv_obj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.conv_obj

/-- info: 'SvelteReactivity.Pkg04State07.set_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.set_holds

/-- info: 'SvelteReactivity.Pkg04State07.stored_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.stored_state

/-- info: 'SvelteReactivity.Pkg04State07.stored_assign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.stored_assign

/-- info: 'SvelteReactivity.Pkg04State07.stored_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.stored_prop

/-- info: 'SvelteReactivity.Pkg04State07.kindOf_lset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.kindOf_lset

/-- info: 'SvelteReactivity.Pkg04State07.good_lset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.good_lset

/-- info: 'SvelteReactivity.Pkg04State07.prm_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.prm_good

/-- info: 'SvelteReactivity.Pkg04State07.prm_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.prm_fresh

/-- info: 'SvelteReactivity.Pkg04State07.Ok.op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Ok.op

/-- info: 'SvelteReactivity.Pkg04State07.attempt_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.attempt_exec

/-- info: 'SvelteReactivity.Pkg04State07.act_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.act_ok

/-- info: 'SvelteReactivity.Pkg04State07.act_ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.act_ret

/-- info: 'SvelteReactivity.Pkg04State07.runActs_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.runActs_cons

/-- info: 'SvelteReactivity.Pkg04State07.runActs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.runActs_ok

/-- info: 'SvelteReactivity.Pkg04State07.act_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.act_mono

/-- info: 'SvelteReactivity.Pkg04State07.runActs_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.runActs_mono

/-- info: 'SvelteReactivity.Pkg04State07.kept_proto' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.kept_proto

/-- info: 'SvelteReactivity.Pkg04State07.Proxyable.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Proxyable.mono

/-- info: 'SvelteReactivity.Pkg04State07.holds_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.holds_run

/-- info: 'SvelteReactivity.Pkg04State07.holds_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.holds_after

/-- info: 'SvelteReactivity.Pkg04State07.get_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.get_deep

/-- info: 'SvelteReactivity.Pkg04State07.shared_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.shared_initial

/-- info: 'SvelteReactivity.Pkg04State07.get_deep_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.get_deep_assigned

/-- info: 'SvelteReactivity.Pkg04State07.objs_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.objs_dep

/-- info: 'SvelteReactivity.Pkg04State07.Ready.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Ready.grow

/-- info: 'SvelteReactivity.Pkg04State07.links_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.links_run

/-- info: 'SvelteReactivity.Pkg04State07.walk_path' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.walk_path

/-- info: 'SvelteReactivity.Pkg04State07.cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.cycle

/-- info: 'SvelteReactivity.Pkg04State07.cycle_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.cycle_self

/-- info: 'SvelteReactivity.Pkg04State07.prx_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.prx_kept

/-- info: 'SvelteReactivity.Pkg04State07.distinct_proxies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.distinct_proxies

/-- info: 'SvelteReactivity.Pkg04State07.Closed.cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Closed.cur

/-- info: 'SvelteReactivity.Pkg04State07.inS_unset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.inS_unset

/-- info: 'SvelteReactivity.Pkg04State07.inS_initOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.inS_initOf

/-- info: 'SvelteReactivity.Pkg04State07.closed_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.closed_step

/-- info: 'SvelteReactivity.Pkg04State07.Inside.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Inside.pre

/-- info: 'SvelteReactivity.Pkg04State07.same_objs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.same_objs

/-- info: 'SvelteReactivity.Pkg04State07.Inside.op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Inside.op

/-- info: 'SvelteReactivity.Pkg04State07.vGet_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.vGet_in

/-- info: 'SvelteReactivity.Pkg04State07.changes_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.changes_bind

/-- info: 'SvelteReactivity.Pkg04State07.walk_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.walk_region

/-- info: 'SvelteReactivity.Pkg04State07.not_ho' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.not_ho

/-- info: 'SvelteReactivity.Pkg04State07.last_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.last_foot

/-- info: 'SvelteReactivity.Pkg04State07.Ran.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Ran.of

/-- info: 'SvelteReactivity.Pkg04State07.Ran.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Ran.bind

/-- info: 'SvelteReactivity.Pkg04State07.runP_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.runP_region

/-- info: 'SvelteReactivity.Pkg04State07.Reads.walk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Reads.walk

/-- info: 'SvelteReactivity.Pkg04State07.Seen.walk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Seen.walk

/-- info: 'SvelteReactivity.Pkg04State07.holds_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.holds_read

/-- info: 'SvelteReactivity.Pkg04State07.Reads.seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Reads.seen

/-- info: 'SvelteReactivity.Pkg04State07.other_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.other_ran

/-- info: 'SvelteReactivity.Pkg04State07.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.independent

/-- info: 'SvelteReactivity.Pkg04State07.blank_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.blank_new

/-- info: 'SvelteReactivity.Pkg04State07.blank_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.blank_other

/-- info: 'SvelteReactivity.Pkg04State07.blank_inits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.blank_inits

/-- info: 'SvelteReactivity.Pkg04State07.ok_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.ok_state

/-- info: 'SvelteReactivity.Pkg04State07.state_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.state_new

/-- info: 'SvelteReactivity.Pkg04State07.distinct_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.distinct_states

/-- info: 'SvelteReactivity.Pkg04State07.independent_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.independent_quiet

/-- info: 'SvelteReactivity.Pkg04State07.Proxyable.base_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Proxyable.base_ne

/-- info: 'SvelteReactivity.Pkg04State07.Proxyable.objs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Proxyable.objs

/-- info: 'SvelteReactivity.Pkg04State07.Conv.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Conv.back

/-- info: 'SvelteReactivity.Pkg04State07.RawPath.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.RawPath.mono

/-- info: 'SvelteReactivity.Pkg04State07.made_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.made_length

/-- info: 'SvelteReactivity.Pkg04State07.get_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.get_absent

/-- info: 'SvelteReactivity.Pkg04State07.get_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.get_first

/-- info: 'SvelteReactivity.Pkg04State07.unread_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.unread_walk

/-- info: 'SvelteReactivity.Pkg04State07.independent_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.independent_unread

/-- info: 'SvelteReactivity.Pkg04State07.distinct_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.distinct_unread

/-- info: 'SvelteReactivity.Pkg04State07.nested_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.nested_read

/-- info: 'SvelteReactivity.Pkg04State07.srcInv_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.srcInv_start

/-- info: 'SvelteReactivity.Pkg04State07.ok_start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.ok_start

/-- info: 'SvelteReactivity.Pkg04State07.nested_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.nested_depends

/-- info: 'SvelteReactivity.Pkg04State07.nested_push_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.nested_push_reruns

/-- info: 'SvelteReactivity.Pkg04State07.target_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.target_base

/-- info: 'SvelteReactivity.Pkg04State07.proto_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.proto_target

/-- info: 'SvelteReactivity.Pkg04State07.proto_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.proto_kept

/-- info: 'SvelteReactivity.Pkg04State07.prototype_fixed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.prototype_fixed

/-- info: 'SvelteReactivity.Pkg04State07.prototype_fixed_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.prototype_fixed_run

/-- info: 'SvelteReactivity.Pkg04State07.Examples.heapOf_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.heapOf_lt

/-- info: 'SvelteReactivity.Pkg04State07.Examples.heapOf_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.heapOf_ge

/-- info: 'SvelteReactivity.Pkg04State07.Examples.outer_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.outer_cases

/-- info: 'SvelteReactivity.Pkg04State07.Examples.outer_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.outer_mark

/-- info: 'SvelteReactivity.Pkg04State07.Examples.normal_pxy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.normal_pxy

/-- info: 'SvelteReactivity.Pkg04State07.Examples.normal_proto' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.normal_proto

/-- info: 'SvelteReactivity.Pkg04State07.Examples.strip_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.strip_lt

/-- info: 'SvelteReactivity.Pkg04State07.Examples.heap_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.heap_ok

/-- info: 'SvelteReactivity.Pkg04State07.Examples.env_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.env_ok

/-- info: 'SvelteReactivity.Pkg04State07.Examples.ok_start0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.ok_start0

/-- info: 'SvelteReactivity.Pkg04State07.Examples.eq0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.eq0_eq

/-- info: 'SvelteReactivity.Pkg04State07.Examples.find_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.find_mem

/-- info: 'SvelteReactivity.Pkg04State07.Examples.no_proxy_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.no_proxy_lt

/-- info: 'SvelteReactivity.Pkg04State07.Examples.gop_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.gop_plain

/-- info: 'SvelteReactivity.Pkg04State07.Examples.chain_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.chain_plain

/-- info: 'SvelteReactivity.Pkg04State07.Examples.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.clean

/-- info: 'SvelteReactivity.Pkg04State07.Examples.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.plain

/-- info: 'SvelteReactivity.Pkg04State07.Examples.avoids_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.avoids_other

/-- info: 'SvelteReactivity.Pkg04State07.Examples.plain_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.plain_mark

/-- info: 'SvelteReactivity.Pkg04State07.Examples.proxyable_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.proxyable_of

/-- info: 'SvelteReactivity.Pkg04State07.Examples.isArray_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.isArray_self

/-- info: 'SvelteReactivity.Pkg04State07.Examples.gop10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.gop10

/-- info: 'SvelteReactivity.Pkg04State07.Examples.ok_hp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SvelteReactivity.Pkg04State07.Examples.ok_hp
