/-
  Annex D.1, package 06-props-06: the axioms on which the theorems of `Pkg06Props06*.lean` depend. The build fails if a theorem comes to depend on another axiom.
-/
import SvelteReactivity.Pkg06Props06Examples

/-- info: 'SvelteReactivity.Pkg06Props06.bind_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bind_ok

/-- info: 'SvelteReactivity.Pkg06Props06.bind_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bind_err

/-- info: 'SvelteReactivity.Pkg06Props06.bind_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bind_inv

/-- info: 'SvelteReactivity.Pkg06Props06.prg_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.prg_assoc

/-- info: 'SvelteReactivity.Pkg06Props06.bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bind_assoc

/-- info: 'SvelteReactivity.Pkg06Props06.bind_unit' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bind_unit

/-- info: 'SvelteReactivity.Pkg06Props06.pure_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.pure_bind

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.app' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.app

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.pure

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.pure'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.pure'

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.throw

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.getH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.getH

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.getS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.getS

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.peekS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.peekS

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.newSrc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.newSrc

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.bind

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.of_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.of_mem

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.run

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.addSource' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.addSource

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.createProp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.createProp

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.mkProxyO

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.proxifyO

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.tGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.tGet

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.vGet

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.follow

/-- info: 'SvelteReactivity.Pkg06Props06.follow_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.follow_iff

/-- info: 'SvelteReactivity.Pkg06Props06.getS_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.getS_exec

/-- info: 'SvelteReactivity.Pkg06Props06.setter_unbound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setter_unbound

/-- info: 'SvelteReactivity.Pkg06Props06.readLocal_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.readLocal_value

/-- info: 'SvelteReactivity.Pkg06Props06.propValue_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.propValue_run

/-- info: 'SvelteReactivity.Pkg06Props06.mutate_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutate_split

/-- info: 'SvelteReactivity.Pkg06Props06.unbound_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.unbound_iff

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_warning_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_warning_iff

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_undefined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_undefined

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_no_warning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_no_warning

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_bound

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_bound_warns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_bound_warns

/-- info: 'SvelteReactivity.Pkg06Props06.binding_warning_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.binding_warning_iff

/-- info: 'SvelteReactivity.Pkg06Props06.binding_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.binding_bound

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_warn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_warn

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_getMember' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_getMember

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_walk

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_follow

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_propValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_propValue

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_readLocal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_readLocal

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_receiver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_receiver

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_check

/-- info: 'SvelteReactivity.Pkg06Props06.QuietOp.run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.QuietOp.run

/-- info: 'SvelteReactivity.Pkg06Props06.quiet_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.quiet_upd

/-- info: 'SvelteReactivity.Pkg06Props06.mutate_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutate_run

/-- info: 'SvelteReactivity.Pkg06Props06.plainFor_ho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.plainFor_ho

/-- info: 'SvelteReactivity.Pkg06Props06.ret_eta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.ret_eta

/-- info: 'SvelteReactivity.Pkg06Props06.putMember_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.putMember_plain

/-- info: 'SvelteReactivity.Pkg06Props06.propOf_putKey' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.propOf_putKey

/-- info: 'SvelteReactivity.Pkg06Props06.no_set_machine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.no_set_machine

/-- info: 'SvelteReactivity.Pkg06Props06.plain_mutation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.plain_mutation

/-- info: 'SvelteReactivity.Pkg06Props06.ordSet_read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.ordSet_read

/-- info: 'SvelteReactivity.Pkg06Props06.putMember_proxy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.putMember_proxy

/-- info: 'SvelteReactivity.Pkg06Props06.proxy_mutation_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxy_mutation_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.dependsOn_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.dependsOn_set

/-- info: 'SvelteReactivity.Pkg06Props06.setAll_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setAll_change

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_change_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_change_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.proxy_mutation_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxy_mutation_current

/-- info: 'SvelteReactivity.Pkg06Props06.proxifyO_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxifyO_ret

/-- info: 'SvelteReactivity.Pkg06Props06.pget_records' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.pget_records

/-- info: 'SvelteReactivity.Pkg06Props06.reader_depends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.reader_depends

/-- info: 'SvelteReactivity.Pkg06Props06.mutate_notified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutate_notified

/-- info: 'SvelteReactivity.Pkg06Props06.mutate_not_notified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutate_not_notified

/-- info: 'SvelteReactivity.Pkg06Props06.setSafe_object' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setSafe_object

/-- info: 'SvelteReactivity.Pkg06Props06.store_notify_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.store_notify_schedules

-- Pkg06Props06Readers

/-- info: 'SvelteReactivity.Pkg06Props06.same_or_changes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.same_or_changes

/-- info: 'SvelteReactivity.Pkg06Props06.bindR_changes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bindR_changes

/-- info: 'SvelteReactivity.Pkg06Props06.bindL_changes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bindL_changes

/-- info: 'SvelteReactivity.Pkg06Props06.setAll_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setAll_changes

/-- info: 'SvelteReactivity.Pkg06Props06.top_changes_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.top_changes_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.mutate_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutate_changes

/-- info: 'SvelteReactivity.Pkg06Props06.Later.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.Later.refl

/-- info: 'SvelteReactivity.Pkg06Props06.Later.src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.Later.src

/-- info: 'SvelteReactivity.Pkg06Props06.Later.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.Later.trans

/-- info: 'SvelteReactivity.Pkg06Props06.later_proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.later_proxify

/-- info: 'SvelteReactivity.Pkg06Props06.later_added' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.later_added

/-- info: 'SvelteReactivity.Pkg06Props06.setS_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setS_run

/-- info: 'SvelteReactivity.Pkg06Props06.setSrc_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setSrc_run

/-- info: 'SvelteReactivity.Pkg06Props06.bump_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bump_run

/-- info: 'SvelteReactivity.Pkg06Props06.extendLen_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.extendLen_run

/-- info: 'SvelteReactivity.Pkg06Props06.newKey_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.newKey_tail

/-- info: 'SvelteReactivity.Pkg06Props06.newKey_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.newKey_version

/-- info: 'SvelteReactivity.Pkg06Props06.setLen_changes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.setLen_changes

/-- info: 'SvelteReactivity.Pkg06Props06.newIndex_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.newIndex_length

/-- info: 'SvelteReactivity.Pkg06Props06.truncOne_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.truncOne_run

/-- info: 'SvelteReactivity.Pkg06Props06.truncate_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.truncate_run

/-- info: 'SvelteReactivity.Pkg06Props06.truncate_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.truncate_changes

/-- info: 'SvelteReactivity.Pkg06Props06.psetX_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.psetX_length

/-- info: 'SvelteReactivity.Pkg06Props06.toLen_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.toLen_run

/-- info: 'SvelteReactivity.Pkg06Props06.length_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.length_changes

/-- info: 'SvelteReactivity.Pkg06Props06.removed_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.removed_changes

/-- info: 'SvelteReactivity.Pkg06Props06.computes_rx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.computes_rx

/-- info: 'SvelteReactivity.Pkg06Props06.proxy_new_key_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxy_new_key_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.proxy_index_length_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxy_index_length_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.proxy_length_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxy_length_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.proxy_removed_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.proxy_removed_schedules

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.setS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.setS

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.setSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.setSrc

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.setSafe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.setSafe

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.checkMutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.checkMutation

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.proxify

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.bumpVersion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.bumpVersion

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.extendLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.extendLen

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.truncOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.truncOne

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.truncate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.truncate

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.toLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.toLen

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.psetTail

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.pset

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.psetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.psetX

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.proxySetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.proxySetX

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.putMember' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.putMember

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.getMember' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.getMember

/-- info: 'SvelteReactivity.Pkg06Props06.KeepW.walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.KeepW.walk

/-- info: 'SvelteReactivity.Pkg06Props06.keepW_readLocal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.keepW_readLocal

/-- info: 'SvelteReactivity.Pkg06Props06.keepW_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.keepW_plain

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_production_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_production_none

/-- info: 'SvelteReactivity.Pkg06Props06.mutation_bound_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutation_bound_none

/-- info: 'SvelteReactivity.Pkg06Props06.ToStore.arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.ToStore.arg

/-- info: 'SvelteReactivity.Pkg06Props06.mutate_notified_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.mutate_notified_store

/-- info: 'SvelteReactivity.Pkg06Props06.bindAttr_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props06.bindAttr_store
