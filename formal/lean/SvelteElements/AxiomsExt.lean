/-
  Annex D.12 (SvelteElements): axiom audit of the files `SvelteElements/Ext*.lean` (area "ext":
  the host composed with events, slots, styles and shadow roots, own assignments of undefined,
  DOM event propagation, custom element data before the definition, `extend`). Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed
  here (sec-annex-d-lean-checking, sec-annex-d-elements-ext).
-/

import SvelteElements.ExtCompose
import SvelteElements.ExtComposeProofs
import SvelteElements.ExtOwn
import SvelteElements.ExtDom
import SvelteElements.ExtData
import SvelteElements.ExtExtend

/-- info: 'SvelteElements.CE.Ext.xstep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xstep_ok

/-- info: 'SvelteElements.CE.Ext.xrunT_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_cons

/-- info: 'SvelteElements.CE.Ext.xpost_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_h

/-- info: 'SvelteElements.CE.Ext.xrun_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrun_host

/-- info: 'SvelteElements.CE.Ext.xpost_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_inv

/-- info: 'SvelteElements.CE.Ext.xinv_new' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xinv_new

/-- info: 'SvelteElements.CE.Ext.xrunT_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_inv

/-- info: 'SvelteElements.CE.Ext.hstep_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hstep_add

/-- info: 'SvelteElements.CE.Ext.hstep_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hstep_remove

/-- info: 'SvelteElements.CE.Ext.xpost_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_log

/-- info: 'SvelteElements.CE.Ext.xpost_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_ev

/-- info: 'SvelteElements.CE.Ext.runE_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.runE_append

/-- info: 'SvelteElements.CE.Ext.xpost_destroyed_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_destroyed_log

/-- info: 'SvelteElements.CE.Ext.log_mem_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.log_mem_run

/-- info: 'SvelteElements.CE.Ext.xrunT_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_ev

/-- info: 'SvelteElements.CE.Ext.active_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.active_create

/-- info: 'SvelteElements.CE.Ext.evOps_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.evOps_active

/-- info: 'SvelteElements.CE.Ext.xrunT_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_active

/-- info: 'SvelteElements.CE.Ext.x_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_dispatch

/-- info: 'SvelteElements.CE.Ext.x_slots_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_slots_create

/-- info: 'SvelteElements.CE.Ext.x_dollar_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_dollar_slots

/-- info: 'SvelteElements.CE.Ext.x_kids_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_kids_frame

/-- info: 'SvelteElements.CE.Ext.x_kids_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_kids_run

/-- info: 'SvelteElements.CE.Ext.x_assigned_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_assigned_append

/-- info: 'SvelteElements.CE.Ext.x_comment_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_comment_only

/-- info: 'SvelteElements.CE.Ext.styleFirst_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.styleFirst_append

/-- info: 'SvelteElements.CE.Ext.destroyed_style' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.destroyed_style

/-- info: 'SvelteElements.CE.Ext.xlife_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xlife_log

/-- info: 'SvelteElements.CE.Ext.xpost_sinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_sinv

/-- info: 'SvelteElements.CE.Ext.xrunT_sinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_sinv

/-- info: 'SvelteElements.CE.Ext.x_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_style

/-- info: 'SvelteElements.CE.Ext.x_style_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_style_flush

/-- info: 'SvelteElements.CE.Ext.xpost_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_shadow

/-- info: 'SvelteElements.CE.Ext.xstep_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xstep_shadow

/-- info: 'SvelteElements.CE.Ext.xrunT_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_shadow

/-- info: 'SvelteElements.CE.Ext.x_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_closed

/-- info: 'SvelteElements.CE.Ext.good_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.good_mono

/-- info: 'SvelteElements.CE.Ext.evalProp_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.evalProp_stale

/-- info: 'SvelteElements.CE.Ext.evalAll_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.evalAll_stale

/-- info: 'SvelteElements.CE.Ext.good_evalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.good_evalAll

/-- info: 'SvelteElements.CE.Ext.good_assignProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.good_assignProp

/-- info: 'SvelteElements.CE.Ext.good_writeProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.good_writeProp

/-- info: 'SvelteElements.CE.Ext.hgood_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_schedule

/-- info: 'SvelteElements.CE.Ext.reflect_inst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.reflect_inst_eq

/-- info: 'SvelteElements.CE.Ext.hgood_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_reflect

/-- info: 'SvelteElements.CE.Ext.hgood_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_flush

/-- info: 'SvelteElements.CE.Ext.hgood_flushSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_flushSync

/-- info: 'SvelteElements.CE.Ext.toProp_defined' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.toProp_defined

/-- info: 'SvelteElements.CE.Ext.hgood_attributeChanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_attributeChanged

/-- info: 'SvelteElements.CE.Ext.hgood_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_setProp

/-- info: 'SvelteElements.CE.Ext.hgood_initial_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_initial_create

/-- info: 'SvelteElements.CE.Ext.hgood_hstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_hstep

/-- info: 'SvelteElements.CE.Ext.hgood_hrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.hgood_hrun

/-- info: 'SvelteElements.CE.Ext.stale_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.stale_defined

/-- info: 'SvelteElements.CE.Ext.x_stale_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_stale_defined

/-- info: 'SvelteElements.CE.Ext.own_undefined_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.own_undefined_read

/-- info: 'SvelteElements.CE.Ext.own_undefined_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.own_undefined_reflect

/-- info: 'SvelteElements.CE.Ext.getAttr_map_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.getAttr_map_pair

/-- info: 'SvelteElements.CE.Ext.own_undefined_reconnect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.own_undefined_reconnect

/-- info: 'SvelteElements.CE.Ext.filter_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.filter_ff

/-- info: 'SvelteElements.CE.Ext.callsAt_invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.callsAt_invoke

/-- info: 'SvelteElements.CE.Ext.flatMap_const' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.flatMap_const

/-- info: 'SvelteElements.CE.Ext.callsAt_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.callsAt_flatMap

/-- info: 'SvelteElements.CE.Ext.host_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.host_called

/-- info: 'SvelteElements.CE.Ext.not_composed_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.not_composed_stays

/-- info: 'SvelteElements.CE.Ext.filter_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.filter_eq_one

/-- info: 'SvelteElements.CE.Ext.ancestor_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.ancestor_called

/-- info: 'SvelteElements.CE.Ext.xpost_listener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xpost_listener

/-- info: 'SvelteElements.CE.Ext.remove_capture_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.remove_capture_mismatch

/-- info: 'SvelteElements.CE.Ext.data_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.data_defined

/-- info: 'SvelteElements.CE.Ext.data_object_before_define' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.data_object_before_define

/-- info: 'SvelteElements.CE.Ext.data_primitive_before_define' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.data_primitive_before_define

/-- info: 'SvelteElements.CE.Ext.extend_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_member

/-- info: 'SvelteElements.CE.Ext.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.lookup_none

/-- info: 'SvelteElements.CE.Ext.lookup_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.lookup_prop

/-- info: 'SvelteElements.CE.Ext.extend_prop_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_prop_get

/-- info: 'SvelteElements.CE.Ext.extend_prop_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_prop_set

/-- info: 'SvelteElements.CE.Ext.extend_prop_shadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_prop_shadowed

/-- info: 'SvelteElements.CE.Ext.extend_attach_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_attach_shadow

/-- info: 'SvelteElements.CE.Ext.extend_no_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_no_shadow

/-- info: 'SvelteElements.CE.Ext.extend_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.extend_static

/-- info: 'SvelteElements.CE.Ext.xmid_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_h

/-- info: 'SvelteElements.CE.Ext.xmid_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_inst

/-- info: 'SvelteElements.CE.Ext.xmid_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_slots

/-- info: 'SvelteElements.CE.Ext.xmid_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_children

/-- info: 'SvelteElements.CE.Ext.xmid_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_fresh

/-- info: 'SvelteElements.CE.Ext.xmid_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_log

/-- info: 'SvelteElements.CE.Ext.xmid_styled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_styled

/-- info: 'SvelteElements.CE.Ext.xmid_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xmid_shadow

/-- info: 'SvelteElements.CE.Ext.xlife_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xlife_h

/-- info: 'SvelteElements.CE.Ext.xlife_styled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xlife_styled

/-- info: 'SvelteElements.CE.Ext.xlife_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xlife_shadow

/-- info: 'SvelteElements.CE.Ext.xlife_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xlife_dom

/-- info: 'SvelteElements.CE.Ext.xfirst_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_h

/-- info: 'SvelteElements.CE.Ext.xfirst_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_ev

/-- info: 'SvelteElements.CE.Ext.xfirst_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_slots

/-- info: 'SvelteElements.CE.Ext.xfirst_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_children

/-- info: 'SvelteElements.CE.Ext.xfirst_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_shadow

/-- info: 'SvelteElements.CE.Ext.xfirst_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_kids

/-- info: 'SvelteElements.CE.Ext.xfirst_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xfirst_dom

/-- info: 'SvelteElements.CE.Ext.xrunT_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xrunT_dom

/-- info: 'SvelteElements.CE.Ext.map_erase_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.map_erase_of

/-- info: 'SvelteElements.CE.Ext.xactiveDom_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.xactiveDom_proj

/-- info: 'SvelteElements.CE.Ext.x_default_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_default_attr

/-- info: 'SvelteElements.CE.Ext.x_capture_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_capture_mismatch

/-- info: 'SvelteElements.CE.Ext.x_dom_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_dom_host

/-- info: 'SvelteElements.CE.Ext.filter_split_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.filter_split_perm

/-- info: 'SvelteElements.CE.Ext.x_dom_same_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Ext.x_dom_same_listeners
