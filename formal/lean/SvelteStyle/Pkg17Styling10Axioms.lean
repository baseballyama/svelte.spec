/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling10Examples

/-- info: 'SvelteStyle.Pkg17Styling10.eqS_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.eqS_iff

/-- info: 'SvelteStyle.Pkg17Styling10.eqL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.eqL_iff

/-- info: 'SvelteStyle.Pkg17Styling10.eqR_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.eqR_iff

/-- info: 'SvelteStyle.Pkg17Styling10.eqSs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.eqSs_iff

/-- info: 'SvelteStyle.Pkg17Styling10.hexDigit_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexDigit_inj

/-- info: 'SvelteStyle.Pkg17Styling10.hexDigit_ne_dash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexDigit_ne_dash

/-- info: 'SvelteStyle.Pkg17Styling10.hexN_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexN_length

/-- info: 'SvelteStyle.Pkg17Styling10.hexN_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexN_inj

/-- info: 'SvelteStyle.Pkg17Styling10.char_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.char_small

/-- info: 'SvelteStyle.Pkg17Styling10.hexChars_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexChars_inj

/-- info: 'SvelteStyle.Pkg17Styling10.hexText_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexText_inj

/-- info: 'SvelteStyle.Pkg17Styling10.hexN_dash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hexN_dash

/-- info: 'SvelteStyle.Pkg17Styling10.hash_dash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hash_dash

/-- info: 'SvelteStyle.Pkg17Styling10.hash_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hash_ne

/-- info: 'SvelteStyle.Pkg17Styling10.scope_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.scope_ne

/-- info: 'SvelteStyle.Pkg17Styling10.kfScoped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.kfScoped_eq

/-- info: 'SvelteStyle.Pkg17Styling10.keyframes_per_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.keyframes_per_component

/-- info: 'SvelteStyle.Pkg17Styling10.kfScoped_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.kfScoped_ne

/-- info: 'SvelteStyle.Pkg17Styling10.mapInfo_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mapInfo_congr

/-- info: 'SvelteStyle.Pkg17Styling10.mapInfo_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mapInfo_comp

/-- info: 'SvelteStyle.Pkg17Styling10.mapInfos_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mapInfos_comp

/-- info: 'SvelteStyle.Pkg17Styling10.treePos_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.treePos_map

/-- info: 'SvelteStyle.Pkg17Styling10.kidsPos_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.kidsPos_map

/-- info: 'SvelteStyle.Pkg17Styling10.view_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.view_bears

/-- info: 'SvelteStyle.Pkg17Styling10.scopesOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.scopesOf_iff

/-- info: 'SvelteStyle.Pkg17Styling10.compiled_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.compiled_get

/-- info: 'SvelteStyle.Pkg17Styling10.other_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.other_free

/-- info: 'SvelteStyle.Pkg17Styling10.scope_per_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.scope_per_component

/-- info: 'SvelteStyle.Pkg17Styling10.view_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.view_own

/-- info: 'SvelteStyle.Pkg17Styling10.steps_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.steps_unique

/-- info: 'SvelteStyle.Pkg17Styling10.root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.root_unique

/-- info: 'SvelteStyle.Pkg17Styling10.way_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.way_length

/-- info: 'SvelteStyle.Pkg17Styling10.way_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.way_steps

/-- info: 'SvelteStyle.Pkg17Styling10.way_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.way_nodup

/-- info: 'SvelteStyle.Pkg17Styling10.steps_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.steps_short

/-- info: 'SvelteStyle.Pkg17Styling10.climb_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.climb_steps

/-- info: 'SvelteStyle.Pkg17Styling10.rootOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.rootOf_eq

/-- info: 'SvelteStyle.Pkg17Styling10.root_node' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.root_node

/-- info: 'SvelteStyle.Pkg17Styling10.root_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.root_lt

/-- info: 'SvelteStyle.Pkg17Styling10.get_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.get_append

/-- info: 'SvelteStyle.Pkg17Styling10.root_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.root_append

/-- info: 'SvelteStyle.Pkg17Styling10.root_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.root_child

/-- info: 'SvelteStyle.Pkg17Styling10.headOf_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.headOf_append

/-- info: 'SvelteStyle.Pkg17Styling10.headOf_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.headOf_node

/-- info: 'SvelteStyle.Pkg17Styling10.target_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_append

/-- info: 'SvelteStyle.Pkg17Styling10.target_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_shadow

/-- info: 'SvelteStyle.Pkg17Styling10.target_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_doc

/-- info: 'SvelteStyle.Pkg17Styling10.target_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_other

/-- info: 'SvelteStyle.Pkg17Styling10.adds_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.adds_ext

/-- info: 'SvelteStyle.Pkg17Styling10.adds_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.adds_same

/-- info: 'SvelteStyle.Pkg17Styling10.stylesIn_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.stylesIn_append

/-- info: 'SvelteStyle.Pkg17Styling10.appendTo_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.appendTo_ext

/-- info: 'SvelteStyle.Pkg17Styling10.appendTo_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.appendTo_styles

/-- info: 'SvelteStyle.Pkg17Styling10.adds_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.adds_append

/-- info: 'SvelteStyle.Pkg17Styling10.flush_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.flush_styles

/-- info: 'SvelteStyle.Pkg17Styling10.movable_noHead' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.movable_noHead

/-- info: 'SvelteStyle.Pkg17Styling10.movable_styles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.movable_styles

/-- info: 'SvelteStyle.Pkg17Styling10.allMovable_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.allMovable_append

/-- info: 'SvelteStyle.Pkg17Styling10.put_nodes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.put_nodes

/-- info: 'SvelteStyle.Pkg17Styling10.putL_nodes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.putL_nodes

/-- info: 'SvelteStyle.Pkg17Styling10.put_pend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.put_pend

/-- info: 'SvelteStyle.Pkg17Styling10.putL_pend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.putL_pend

/-- info: 'SvelteStyle.Pkg17Styling10.free_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.free_append

/-- info: 'SvelteStyle.Pkg17Styling10.movable_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.movable_free

/-- info: 'SvelteStyle.Pkg17Styling10.movable_kind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.movable_kind

/-- info: 'SvelteStyle.Pkg17Styling10.free_mapIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.free_mapIdx

/-- info: 'SvelteStyle.Pkg17Styling10.topOf_movable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.topOf_movable

/-- info: 'SvelteStyle.Pkg17Styling10.stylesIn_mapIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.stylesIn_mapIdx

/-- info: 'SvelteStyle.Pkg17Styling10.headOf_mapIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.headOf_mapIdx

/-- info: 'SvelteStyle.Pkg17Styling10.styleIn_movable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.styleIn_movable

/-- info: 'SvelteStyle.Pkg17Styling10.isHeadOf_movable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.isHeadOf_movable

/-- info: 'SvelteStyle.Pkg17Styling10.mild_styleIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mild_styleIn

/-- info: 'SvelteStyle.Pkg17Styling10.mild_isHeadOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mild_isHeadOf

/-- info: 'SvelteStyle.Pkg17Styling10.mild_reparent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mild_reparent

/-- info: 'SvelteStyle.Pkg17Styling10.stays_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.stays_refl

/-- info: 'SvelteStyle.Pkg17Styling10.stays_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.stays_trans

/-- info: 'SvelteStyle.Pkg17Styling10.stays_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.stays_append

/-- info: 'SvelteStyle.Pkg17Styling10.grows_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.grows_refl

/-- info: 'SvelteStyle.Pkg17Styling10.grows_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.grows_trans

/-- info: 'SvelteStyle.Pkg17Styling10.later_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_refl

/-- info: 'SvelteStyle.Pkg17Styling10.later_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_trans

/-- info: 'SvelteStyle.Pkg17Styling10.later_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_mild

/-- info: 'SvelteStyle.Pkg17Styling10.later_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_append

/-- info: 'SvelteStyle.Pkg17Styling10.later_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_flush

/-- info: 'SvelteStyle.Pkg17Styling10.mild_adopt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mild_adopt

/-- info: 'SvelteStyle.Pkg17Styling10.later_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_step

/-- info: 'SvelteStyle.Pkg17Styling10.later_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.later_run

/-- info: 'SvelteStyle.Pkg17Styling10.mem_styles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mem_styles

/-- info: 'SvelteStyle.Pkg17Styling10.mem_injected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mem_injected

/-- info: 'SvelteStyle.Pkg17Styling10.target_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_root

/-- info: 'SvelteStyle.Pkg17Styling10.due_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.due_same

/-- info: 'SvelteStyle.Pkg17Styling10.mount_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mount_styles

/-- info: 'SvelteStyle.Pkg17Styling10.climb_mapIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.climb_mapIdx

/-- info: 'SvelteStyle.Pkg17Styling10.target_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_claim

/-- info: 'SvelteStyle.Pkg17Styling10.steps_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.steps_claim

/-- info: 'SvelteStyle.Pkg17Styling10.hydrate_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hydrate_styles

/-- info: 'SvelteStyle.Pkg17Styling10.sheet_injected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.sheet_injected

/-- info: 'SvelteStyle.Pkg17Styling10.mount_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mount_target

/-- info: 'SvelteStyle.Pkg17Styling10.mem_propsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mem_propsFor

/-- info: 'SvelteStyle.Pkg17Styling10.sheets_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.sheets_doc

/-- info: 'SvelteStyle.Pkg17Styling10.injected_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_client

/-- info: 'SvelteStyle.Pkg17Styling10.injected_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_shadow

/-- info: 'SvelteStyle.Pkg17Styling10.injected_detached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_detached

/-- info: 'SvelteStyle.Pkg17Styling10.injected_other_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_other_document

/-- info: 'SvelteStyle.Pkg17Styling10.injected_at_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_at_flush

/-- info: 'SvelteStyle.Pkg17Styling10.injected_per_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_per_component

/-- info: 'SvelteStyle.Pkg17Styling10.injected_persist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_persist

/-- info: 'SvelteStyle.Pkg17Styling10.injected_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_kept

/-- info: 'SvelteStyle.Pkg17Styling10.put_comps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.put_comps

/-- info: 'SvelteStyle.Pkg17Styling10.putL_comps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.putL_comps

/-- info: 'SvelteStyle.Pkg17Styling10.step_pend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.step_pend

/-- info: 'SvelteStyle.Pkg17Styling10.flush_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.flush_origin

/-- info: 'SvelteStyle.Pkg17Styling10.reparent_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.reparent_mem

/-- info: 'SvelteStyle.Pkg17Styling10.style_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.style_origin

/-- info: 'SvelteStyle.Pkg17Styling10.external_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.external_client

/-- info: 'SvelteStyle.Pkg17Styling10.mem_serverHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mem_serverHead

/-- info: 'SvelteStyle.Pkg17Styling10.mem_rendered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mem_rendered

/-- info: 'SvelteStyle.Pkg17Styling10.external_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.external_server

/-- info: 'SvelteStyle.Pkg17Styling10.external_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.external_applies

/-- info: 'SvelteStyle.Pkg17Styling10.headNodes_noHead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.headNodes_noHead

/-- info: 'SvelteStyle.Pkg17Styling10.mem_headNodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.mem_headNodes

/-- info: 'SvelteStyle.Pkg17Styling10.no_second_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.no_second_copy

/-- info: 'SvelteStyle.Pkg17Styling10.hydrate_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.hydrate_server

/-- info: 'SvelteStyle.Pkg17Styling10.dom_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.dom_child

/-- info: 'SvelteStyle.Pkg17Styling10.put_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.put_dom

/-- info: 'SvelteStyle.Pkg17Styling10.putL_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.putL_dom

/-- info: 'SvelteStyle.Pkg17Styling10.dom_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.dom_same

/-- info: 'SvelteStyle.Pkg17Styling10.dom_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.dom_cut

/-- info: 'SvelteStyle.Pkg17Styling10.steps_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.steps_move

/-- info: 'SvelteStyle.Pkg17Styling10.dom_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.dom_move

/-- info: 'SvelteStyle.Pkg17Styling10.target_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.target_lt

/-- info: 'SvelteStyle.Pkg17Styling10.appendTo_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.appendTo_dom

/-- info: 'SvelteStyle.Pkg17Styling10.flush_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.flush_dom

/-- info: 'SvelteStyle.Pkg17Styling10.step_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.step_length

/-- info: 'SvelteStyle.Pkg17Styling10.valid_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.valid_first

/-- info: 'SvelteStyle.Pkg17Styling10.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.good_step

/-- info: 'SvelteStyle.Pkg17Styling10.good_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.good_run

/-- info: 'SvelteStyle.Pkg17Styling10.pend_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.pend_run

/-- info: 'SvelteStyle.Pkg17Styling10.flush_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.flush_exact

/-- info: 'SvelteStyle.Pkg17Styling10.injected_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_history

/-- info: 'SvelteStyle.Pkg17Styling10.injected_any_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.injected_any_state

/-- info: 'SvelteStyle.Pkg17Styling10.exFree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exFree

/-- info: 'SvelteStyle.Pkg17Styling10.exRoot2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exRoot2

/-- info: 'SvelteStyle.Pkg17Styling10.exRoot5' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exRoot5

/-- info: 'SvelteStyle.Pkg17Styling10.exRoot6' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exRoot6

/-- info: 'SvelteStyle.Pkg17Styling10.exRoot7' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exRoot7

/-- info: 'SvelteStyle.Pkg17Styling10.exGood' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exGood

/-- info: 'SvelteStyle.Pkg17Styling10.exKf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling10.exKf
