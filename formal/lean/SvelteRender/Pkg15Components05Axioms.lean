/-
  Annex D.6 (SvelteRender): axiom audit of the package 15-components-05, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components05*.lean` is listed here, in file order, and the witness `tinyTree`.
-/
import SvelteRender.Pkg15Components05
import SvelteRender.Pkg15Components05Elements
import SvelteRender.Pkg15Components05Props
import SvelteRender.Pkg15Components05Render
import SvelteRender.Pkg15Components05Recursion
import SvelteRender.Pkg15Components05Layers
import SvelteRender.Pkg15Components05Command
import SvelteRender.Pkg15Components05Examples

/-- info: 'SvelteRender.Pkg15Components05.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.bind_ok

/-- info: 'SvelteRender.Pkg15Components05.pure_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.pure_ok

/-- info: 'SvelteRender.Pkg15Components05.throw_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.throw_ok

/-- info: 'SvelteRender.Pkg15Components05.lift_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lift_ok

/-- info: 'SvelteRender.Pkg15Components05.alloc_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.alloc_ok

/-- info: 'SvelteRender.Pkg15Components05.register_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.register_ok

/-- info: 'SvelteRender.Pkg15Components05.numbered_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.numbered_names

/-- info: 'SvelteRender.Pkg15Components05.numbered_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.numbered_range

/-- info: 'SvelteRender.Pkg15Components05.numbered_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.numbered_lookup

/-- info: 'SvelteRender.Pkg15Components05.numbered_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.numbered_inj

/-- info: 'SvelteRender.Pkg15Components05.group_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.group_ok

/-- info: 'SvelteRender.Pkg15Components05.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.Ext.refl

/-- info: 'SvelteRender.Pkg15Components05.Ext.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.Ext.trans

/-- info: 'SvelteRender.Pkg15Components05.Ext.prefix' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.Ext.prefix

/-- info: 'SvelteRender.Pkg15Components05.fresh_init' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.fresh_init

/-- info: 'SvelteRender.Pkg15Components05.Ext.fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.Ext.fresh

/-- info: 'SvelteRender.Pkg15Components05.keeps_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_bind

/-- info: 'SvelteRender.Pkg15Components05.keeps_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_pure

/-- info: 'SvelteRender.Pkg15Components05.keeps_throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_throw

/-- info: 'SvelteRender.Pkg15Components05.keeps_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_lift

/-- info: 'SvelteRender.Pkg15Components05.keeps_foldrM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_foldrM

/-- info: 'SvelteRender.Pkg15Components05.keeps_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_reg

/-- info: 'SvelteRender.Pkg15Components05.group_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.group_decls

/-- info: 'SvelteRender.Pkg15Components05.keeps_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keeps_group

/-- info: 'SvelteRender.Pkg15Components05.keep_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keep_frag

/-- info: 'SvelteRender.Pkg15Components05.keep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keep_spec

/-- info: 'SvelteRender.Pkg15Components05.keep_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keep_runs

/-- info: 'SvelteRender.Pkg15Components05.DeclExt.cons_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.DeclExt.cons_other

/-- info: 'SvelteRender.Pkg15Components05.keep_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keep_decls

/-- info: 'SvelteRender.Pkg15Components05.keep_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keep_node

/-- info: 'SvelteRender.Pkg15Components05.keep_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.keep_all

/-- info: 'SvelteRender.Pkg15Components05.lookup_none_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lookup_none_of

/-- info: 'SvelteRender.Pkg15Components05.lookup_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lookup_prefix

/-- info: 'SvelteRender.Pkg15Components05.decls_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.decls_lookup

/-- info: 'SvelteRender.Pkg15Components05.at_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.at_trans

/-- info: 'SvelteRender.Pkg15Components05.at_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.at_mono

/-- info: 'SvelteRender.Pkg15Components05.nodeIn_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.nodeIn_append

/-- info: 'SvelteRender.Pkg15Components05.gd_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_bind

/-- info: 'SvelteRender.Pkg15Components05.gd_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_pure

/-- info: 'SvelteRender.Pkg15Components05.gd_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_throw

/-- info: 'SvelteRender.Pkg15Components05.gd_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_lift

/-- info: 'SvelteRender.Pkg15Components05.gd_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_weaken

/-- info: 'SvelteRender.Pkg15Components05.gd_foldrM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_foldrM

/-- info: 'SvelteRender.Pkg15Components05.allC_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_nil

/-- info: 'SvelteRender.Pkg15Components05.allC_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_append

/-- info: 'SvelteRender.Pkg15Components05.allC_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_node

/-- info: 'SvelteRender.Pkg15Components05.allC_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_cons

/-- info: 'SvelteRender.Pkg15Components05.allC_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_leaf

/-- info: 'SvelteRender.Pkg15Components05.inT_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.inT_mem

/-- info: 'SvelteRender.Pkg15Components05.inT_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.inT_child

/-- info: 'SvelteRender.Pkg15Components05.inT_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.inT_sub

/-- info: 'SvelteRender.Pkg15Components05.runsT_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.runsT_clean

/-- info: 'SvelteRender.Pkg15Components05.DeclExt.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.DeclExt.fresh

/-- info: 'SvelteRender.Pkg15Components05.numbered_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.numbered_ok

/-- info: 'SvelteRender.Pkg15Components05.blocks_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.blocks_cons

/-- info: 'SvelteRender.Pkg15Components05.gd_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_group

/-- info: 'SvelteRender.Pkg15Components05.g_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_frag

/-- info: 'SvelteRender.Pkg15Components05.allC_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_element

/-- info: 'SvelteRender.Pkg15Components05.g_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_spec

/-- info: 'SvelteRender.Pkg15Components05.g_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_runs

/-- info: 'SvelteRender.Pkg15Components05.g_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_decls

/-- info: 'SvelteRender.Pkg15Components05.component_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.component_node

/-- info: 'SvelteRender.Pkg15Components05.gd_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.gd_reg

/-- info: 'SvelteRender.Pkg15Components05.g_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_component

/-- info: 'SvelteRender.Pkg15Components05.allC_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allC_renders

/-- info: 'SvelteRender.Pkg15Components05.g_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_await

/-- info: 'SvelteRender.Pkg15Components05.g_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_dynamic

/-- info: 'SvelteRender.Pkg15Components05.g_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_node

/-- info: 'SvelteRender.Pkg15Components05.g_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.g_all

/-- info: 'SvelteRender.Pkg15Components05.root_inT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.root_inT

/-- info: 'SvelteRender.Pkg15Components05.srcs_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.srcs_keep

/-- info: 'SvelteRender.Pkg15Components05.srcs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.srcs_ok

/-- info: 'SvelteRender.Pkg15Components05.program_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.program_component

/-- info: 'SvelteRender.Pkg15Components05.isWs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.isWs_iff

/-- info: 'SvelteRender.Pkg15Components05.allWs_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.allWs_false_iff

/-- info: 'SvelteRender.Pkg15Components05.isContentN_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.isContentN_iff

/-- info: 'SvelteRender.Pkg15Components05.any_named_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.any_named_iff

/-- info: 'SvelteRender.Pkg15Components05.passesContent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.passesContent_iff

/-- info: 'SvelteRender.Pkg15Components05.mem_blocksOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mem_blocksOf

/-- info: 'SvelteRender.Pkg15Components05.compProps_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.compProps_mem

/-- info: 'SvelteRender.Pkg15Components05.compProps_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.compProps_lookup

/-- info: 'SvelteRender.Pkg15Components05.mem_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mem_names

/-- info: 'SvelteRender.Pkg15Components05.lookup_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lookup_isSome_iff

/-- info: 'SvelteRender.Pkg15Components05.snippetProp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.snippetProp_iff

/-- info: 'SvelteRender.Pkg15Components05.lookup_filter_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lookup_filter_ne

/-- info: 'SvelteRender.Pkg15Components05.snippet_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.snippet_prop

/-- info: 'SvelteRender.Pkg15Components05.content_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.content_prop

/-- info: 'SvelteRender.Pkg15Components05.children_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.children_iff

/-- info: 'SvelteRender.Pkg15Components05.attribute_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.attribute_prop

/-- info: 'SvelteRender.Pkg15Components05.fallback_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.fallback_ok

/-- info: 'SvelteRender.Pkg15Components05.propScope_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.propScope_lookup

/-- info: 'SvelteRender.Pkg15Components05.element_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.element_of

/-- info: 'SvelteRender.Pkg15Components05.values_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.values_lookup

/-- info: 'SvelteRender.Pkg15Components05.lookup_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lookup_none_iff

/-- info: 'SvelteRender.Pkg15Components05.child_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.child_snippet

/-- info: 'SvelteRender.Pkg15Components05.child_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.child_content

/-- info: 'SvelteRender.Pkg15Components05.child_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.child_attribute

/-- info: 'SvelteRender.Pkg15Components05.child_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.child_absent

/-- info: 'SvelteRender.Pkg15Components05.content_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.content_rendered

/-- info: 'SvelteRender.Pkg15Components05.content_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.content_times

/-- info: 'SvelteRender.Pkg15Components05.rList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.rList_append

/-- info: 'SvelteRender.Pkg15Components05.in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.in_place

/-- info: 'SvelteRender.Pkg15Components05.mount_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mount_in_place

/-- info: 'SvelteRender.Pkg15Components05.update_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.update_in_place

/-- info: 'SvelteRender.Pkg15Components05.instance_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.instance_content

/-- info: 'SvelteRender.Pkg15Components05.updated_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.updated_content

/-- info: 'SvelteRender.Pkg15Components05.runs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.runs_run

/-- info: 'SvelteRender.Pkg15Components05.runs_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.runs_node

/-- info: 'SvelteRender.Pkg15Components05.take_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.take_split

/-- info: 'SvelteRender.Pkg15Components05.runs_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.runs_split

/-- info: 'SvelteRender.Pkg15Components05.clean_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.clean_split

/-- info: 'SvelteRender.Pkg15Components05.decls_offPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.decls_offPlace

/-- info: 'SvelteRender.Pkg15Components05.specials_offPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.specials_offPlace

/-- info: 'SvelteRender.Pkg15Components05.lowered_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lowered_in_place

/-- info: 'SvelteRender.Pkg15Components05.render_eq_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.render_eq_from

/-- info: 'SvelteRender.Pkg15Components05.steady_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_const

/-- info: 'SvelteRender.Pkg15Components05.steady_bind_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_bind_const

/-- info: 'SvelteRender.Pkg15Components05.steady_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_bind

/-- info: 'SvelteRender.Pkg15Components05.steady_mapR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_mapR

/-- info: 'SvelteRender.Pkg15Components05.boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.boundary_eq

/-- info: 'SvelteRender.Pkg15Components05.steady_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_caught

/-- info: 'SvelteRender.Pkg15Components05.steady_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_list

/-- info: 'SvelteRender.Pkg15Components05.steady_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.steady_node

/-- info: 'SvelteRender.Pkg15Components05.recursion_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.recursion_terminates

/-- info: 'SvelteRender.Pkg15Components05.recursion_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.recursion_measure

/-- info: 'SvelteRender.Pkg15Components05.recursion_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.recursion_mount

/-- info: 'SvelteRender.Pkg15Components05.tree_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_items

/-- info: 'SvelteRender.Pkg15Components05.tree_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_props

/-- info: 'SvelteRender.Pkg15Components05.tree_propScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_propScope

/-- info: 'SvelteRender.Pkg15Components05.height_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.height_le

/-- info: 'SvelteRender.Pkg15Components05.tree_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_render

/-- info: 'SvelteRender.Pkg15Components05.starts_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.starts_comp

/-- info: 'SvelteRender.Pkg15Components05.tree_instantiates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_instantiates

/-- info: 'SvelteRender.Pkg15Components05.tree_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_acc

/-- info: 'SvelteRender.Pkg15Components05.loop_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.loop_never

/-- info: 'SvelteRender.Pkg15Components05.loop_not_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.loop_not_acc

/-- info: 'SvelteRender.Pkg15Components05.lowered_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lowered_names

/-- info: 'SvelteRender.Pkg15Components05.content_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.content_last

/-- info: 'SvelteRender.Pkg15Components05.content_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.content_wins

/-- info: 'SvelteRender.Pkg15Components05.snippet_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.snippet_wins

/-- info: 'SvelteRender.Pkg15Components05.made_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.made_other

/-- info: 'SvelteRender.Pkg15Components05.children_only_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.children_only_from

/-- info: 'SvelteRender.Pkg15Components05.children_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.children_undefined

/-- info: 'SvelteRender.Pkg15Components05.encTrees_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.encTrees_map

/-- info: 'SvelteRender.Pkg15Components05.read_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.read_lookup

/-- info: 'SvelteRender.Pkg15Components05.read_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.read_var

/-- info: 'SvelteRender.Pkg15Components05.parse_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.parse_label

/-- info: 'SvelteRender.Pkg15Components05.parse_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.parse_kids

/-- info: 'SvelteRender.Pkg15Components05.parse_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.parse_k

/-- info: 'SvelteRender.Pkg15Components05.eval_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.eval_member

/-- info: 'SvelteRender.Pkg15Components05.tiny_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tiny_tree

/-- info: 'SvelteRender.Pkg15Components05.content_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.content_lowered

/-- info: 'SvelteRender.Pkg15Components05.absent_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.absent_lowered

/-- info: 'SvelteRender.Pkg15Components05.attribute_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.attribute_lowered

/-- info: 'SvelteRender.Pkg15Components05.preserved_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.preserved_lowered

/-- info: 'SvelteRender.Pkg15Components05.ex_satisfied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.ex_satisfied

/-- info: 'SvelteRender.Pkg15Components05.tinyTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tinyTree

/-- info: 'SvelteRender.Pkg15Components05.at_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.at_preserved

/-- info: 'SvelteRender.Pkg15Components05.at_preserved_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.at_preserved_only

/-- info: 'SvelteRender.Pkg15Components05.tree_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_lowered

/-- info: 'SvelteRender.Pkg15Components05.tree_source_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.tree_source_render

/-- info: 'SvelteRender.Pkg15Components05.optOf_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.optOf_compile

/-- info: 'SvelteRender.Pkg15Components05.child_text_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.child_text_preserved

/-- info: 'SvelteRender.Pkg15Components05.child_absent_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.child_absent_default

/-- info: 'SvelteRender.Pkg15Components05.mark_setText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mark_setText

/-- info: 'SvelteRender.Pkg15Components05.mark_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mark_text

/-- info: 'SvelteRender.Pkg15Components05.mark_wsOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mark_wsOnly

/-- info: 'SvelteRender.Pkg15Components05.lead_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.lead_mark

/-- info: 'SvelteRender.Pkg15Components05.trail_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.trail_mark

/-- info: 'SvelteRender.Pkg15Components05.collapse_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.collapse_mark

/-- info: 'SvelteRender.Pkg15Components05.pre_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.pre_mark

/-- info: 'SvelteRender.Pkg15Components05.cleanN_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.cleanN_mark

/-- info: 'SvelteRender.Pkg15Components05.mark_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components05.mark_split
