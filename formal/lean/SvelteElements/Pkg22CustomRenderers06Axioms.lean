/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": the axioms of the theorems
  (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg22CustomRenderers06Reqs
import SvelteElements.Pkg22CustomRenderers06Examples

/-- info: 'SvelteElements.Pkg22CustomRenderers06.look_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.look_eq

/-- info: 'SvelteElements.Pkg22CustomRenderers06.on_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.on_st

/-- info: 'SvelteElements.Pkg22CustomRenderers06.showT_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.showT_mono

/-- info: 'SvelteElements.Pkg22CustomRenderers06.showL_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.showL_mono

/-- info: 'SvelteElements.Pkg22CustomRenderers06.showL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.showL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.showL_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.showL_one

/-- info: 'SvelteElements.Pkg22CustomRenderers06.traceL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.traceL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.traceL_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.traceL_fin

/-- info: 'SvelteElements.Pkg22CustomRenderers06.direct_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.direct_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.direct_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.direct_fin

/-- info: 'SvelteElements.Pkg22CustomRenderers06.direct_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.direct_none

/-- info: 'SvelteElements.Pkg22CustomRenderers06.insBefore_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.insBefore_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.insBefore_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.insBefore_none

/-- info: 'SvelteElements.Pkg22CustomRenderers06.eraseN_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.eraseN_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.between_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.between_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.insert_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.insert_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.insert_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.insert_end

/-- info: 'SvelteElements.Pkg22CustomRenderers06.detach_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.detach_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.insert_move' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.insert_move

/-- info: 'SvelteElements.Pkg22CustomRenderers06.insert_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.insert_children

/-- info: 'SvelteElements.Pkg22CustomRenderers06.At.a_pre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.At.a_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers06.At.parent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.At.parent

/-- info: 'SvelteElements.Pkg22CustomRenderers06.At.kidsEq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.At.kidsEq

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Quiet.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Quiet.grow

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Quiet.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Quiet.refl

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Quiet.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Quiet.trans

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Grow.at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Grow.at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Grow.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Grow.trans

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Grow.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Grow.keep

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Grow.site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Grow.site

/-- info: 'SvelteElements.Pkg22CustomRenderers06.on_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.on_cur

/-- info: 'SvelteElements.Pkg22CustomRenderers06.on_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.on_other

/-- info: 'SvelteElements.Pkg22CustomRenderers06.new_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.new_st

/-- info: 'SvelteElements.Pkg22CustomRenderers06.new_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.new_wf

/-- info: 'SvelteElements.Pkg22CustomRenderers06.before_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.before_st

/-- info: 'SvelteElements.Pkg22CustomRenderers06.add_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.add_grow

/-- info: 'SvelteElements.Pkg22CustomRenderers06.app_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.app_st

/-- info: 'SvelteElements.Pkg22CustomRenderers06.box_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.box_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.before_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.before_grow

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Grow.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Grow.quiet

/-- info: 'SvelteElements.Pkg22CustomRenderers06.foldl_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.foldl_on

/-- info: 'SvelteElements.Pkg22CustomRenderers06.flush_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.flush_st

/-- info: 'SvelteElements.Pkg22CustomRenderers06.flush_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.flush_grow

/-- info: 'SvelteElements.Pkg22CustomRenderers06.drop_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.drop_st

/-- info: 'SvelteElements.Pkg22CustomRenderers06.end_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.end_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.LogE.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.LogE.refl

/-- info: 'SvelteElements.Pkg22CustomRenderers06.LogE.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.LogE.trans

/-- info: 'SvelteElements.Pkg22CustomRenderers06.LogE.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.LogE.left

/-- info: 'SvelteElements.Pkg22CustomRenderers06.LogE.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.LogE.right

/-- info: 'SvelteElements.Pkg22CustomRenderers06.geo_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.geo_empty

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Geo.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Geo.seq

/-- info: 'SvelteElements.Pkg22CustomRenderers06.add_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.add_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.add_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.add_geo

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Geo.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Geo.site

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cut_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cut_geo

/-- info: 'SvelteElements.Pkg22CustomRenderers06.recover_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.recover_not

/-- info: 'SvelteElements.Pkg22CustomRenderers06.recover_able' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.recover_able

/-- info: 'SvelteElements.Pkg22CustomRenderers06.leaf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.leaf

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.embed_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.embed_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.host_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.host_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.place_embed_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.place_embed_inv

/-- info: 'SvelteElements.Pkg22CustomRenderers06.place_host_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.place_host_inv

/-- info: 'SvelteElements.Pkg22CustomRenderers06.seq_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.seq_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.run_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.placesL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.placesL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.placesL_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.placesL_fin

/-- info: 'SvelteElements.Pkg22CustomRenderers06.elemsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.elemsL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.elemsL_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.elemsL_fin

/-- info: 'SvelteElements.Pkg22CustomRenderers06.caughtL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.caughtL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.caughtL_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.caughtL_fin

/-- info: 'SvelteElements.Pkg22CustomRenderers06.thrownL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.thrownL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.thrownL_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.thrownL_fin

/-- info: 'SvelteElements.Pkg22CustomRenderers06.callsOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.callsOf_append

/-- info: 'SvelteElements.Pkg22CustomRenderers06.callsOf_how' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.callsOf_how

/-- info: 'SvelteElements.Pkg22CustomRenderers06.callsT_places' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.callsT_places

/-- info: 'SvelteElements.Pkg22CustomRenderers06.callsL_places' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.callsL_places

/-- info: 'SvelteElements.Pkg22CustomRenderers06.sem_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.sem_places

/-- info: 'SvelteElements.Pkg22CustomRenderers06.sem_elems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.sem_elems

/-- info: 'SvelteElements.Pkg22CustomRenderers06.sem_thrown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.sem_thrown

/-- info: 'SvelteElements.Pkg22CustomRenderers06.sem_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.sem_caught

/-- info: 'SvelteElements.Pkg22CustomRenderers06.sem_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.sem_reps

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Declares.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Declares.sub

/-- info: 'SvelteElements.Pkg22CustomRenderers06.eval_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.eval_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.decl_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.decl_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.scope_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.scope_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.props_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.props_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.FragOk.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.FragOk.sub

/-- info: 'SvelteElements.Pkg22CustomRenderers06.comp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.comp_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.snip_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.snip_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.sem_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.sem_owner

/-- info: 'SvelteElements.Pkg22CustomRenderers06.drop_pend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.drop_pend

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cut_pend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cut_pend

/-- info: 'SvelteElements.Pkg22CustomRenderers06.flush_pend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.flush_pend

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_pend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_pend

/-- info: 'SvelteElements.Pkg22CustomRenderers06.run_pend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.run_pend

/-- info: 'SvelteElements.Pkg22CustomRenderers06.mount_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.mount_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.split_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.split_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.takeWhile_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.takeWhile_ne

/-- info: 'SvelteElements.Pkg22CustomRenderers06.kids_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.kids_some

/-- info: 'SvelteElements.Pkg22CustomRenderers06.parent_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.parent_some

/-- info: 'SvelteElements.Pkg22CustomRenderers06.placed_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.placed_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.bounded_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.bounded_cut

/-- info: 'SvelteElements.Pkg22CustomRenderers06.handle_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.handle_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.show_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.show_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_when' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_when

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_embed

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_host

/-- info: 'SvelteElements.Pkg22CustomRenderers06.calls_of_instances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.calls_of_instances

/-- info: 'SvelteElements.Pkg22CustomRenderers06.each_own_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.each_own_crossing

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_error

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cannot_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cannot_cross

/-- info: 'SvelteElements.Pkg22CustomRenderers06.boundary_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.boundary_cases

/-- info: 'SvelteElements.Pkg22CustomRenderers06.content_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.content_cross

/-- info: 'SvelteElements.Pkg22CustomRenderers06.connection_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.connection_error

/-- info: 'SvelteElements.Pkg22CustomRenderers06.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.crossing

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_parent

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_parent_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_parent_element

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cross_no_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cross_no_node

/-- info: 'SvelteElements.Pkg22CustomRenderers06.custom_in_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.custom_in_custom

/-- info: 'SvelteElements.Pkg22CustomRenderers06.component_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.component_in_place

/-- info: 'SvelteElements.Pkg22CustomRenderers06.mount_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.mount_owner

/-- info: 'SvelteElements.Pkg22CustomRenderers06.show_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.show_owner

/-- info: 'SvelteElements.Pkg22CustomRenderers06.snippet_as_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.snippet_as_component

/-- info: 'SvelteElements.Pkg22CustomRenderers06.render_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.render_mismatch

/-- info: 'SvelteElements.Pkg22CustomRenderers06.render_no_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.render_no_check

/-- info: 'SvelteElements.Pkg22CustomRenderers06.raw_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.raw_invalid

/-- info: 'SvelteElements.Pkg22CustomRenderers06.cut_cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.cut_cur

/-- info: 'SvelteElements.Pkg22CustomRenderers06.raw_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.raw_failed

/-- info: 'SvelteElements.Pkg22CustomRenderers06.raw_failed_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.raw_failed_update

/-- info: 'SvelteElements.Pkg22CustomRenderers06.callsOf_onEv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.callsOf_onEv

/-- info: 'SvelteElements.Pkg22CustomRenderers06.take_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.take_log

/-- info: 'SvelteElements.Pkg22CustomRenderers06.take_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.take_at

/-- info: 'SvelteElements.Pkg22CustomRenderers06.prop_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.prop_passes

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Examples.w0_wf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Examples.w0_wf

/-- info: 'SvelteElements.Pkg22CustomRenderers06.Examples.w1_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers06.Examples.w1_at
