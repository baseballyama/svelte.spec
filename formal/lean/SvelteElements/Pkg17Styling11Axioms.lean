/-
  Annex D.8 (SvelteStyle), package "17-styling-11": the axioms of the theorems (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg17Styling11
import SvelteElements.Pkg17Styling11Tree
import SvelteElements.Pkg17Styling11Upd
import SvelteElements.Pkg17Styling11Reqs
import SvelteElements.Pkg17Styling11Command
import SvelteElements.Pkg17Styling11Examples

/-- info: 'SvelteElements.Pkg17Styling11.domL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.domL_append

/-- info: 'SvelteElements.Pkg17Styling11.domT_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.domT_pre

/-- info: 'SvelteElements.Pkg17Styling11.domL_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.domL_pre

/-- info: 'SvelteElements.Pkg17Styling11.domL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.domL_mem

/-- info: 'SvelteElements.Pkg17Styling11.map_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.map_bind

/-- info: 'SvelteElements.Pkg17Styling11.bind_same' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.bind_same

/-- info: 'SvelteElements.Pkg17Styling11.bind_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.bind_map

/-- info: 'SvelteElements.Pkg17Styling11.map_pure'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.map_pure'

/-- info: 'SvelteElements.Pkg17Styling11.own_dom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.own_dom

/-- info: 'SvelteElements.Pkg17Styling11.parts_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.parts_dom

/-- info: 'SvelteElements.Pkg17Styling11.wrap_domL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrap_domL

/-- info: 'SvelteElements.Pkg17Styling11.dom_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.dom_all

/-- info: 'SvelteElements.Pkg17Styling11.dom_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.dom_ev

/-- info: 'SvelteElements.Pkg17Styling11.dom_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.dom_root

/-- info: 'SvelteElements.Pkg17Styling11.compProps_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.compProps_names

/-- info: 'SvelteElements.Pkg17Styling11.compScope_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.compScope_lookup

/-- info: 'SvelteElements.Pkg17Styling11.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.lookup_none

/-- info: 'SvelteElements.Pkg17Styling11.comp_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.comp_part

/-- info: 'SvelteElements.Pkg17Styling11.comp_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.comp_node

/-- info: 'SvelteElements.Pkg17Styling11.wrapper_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapper_node

/-- info: 'SvelteElements.Pkg17Styling11.no_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.no_wrapper

/-- info: 'SvelteElements.Pkg17Styling11.runs_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.runs_split

/-- info: 'SvelteElements.Pkg17Styling11.wrapper_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapper_place

/-- info: 'SvelteElements.Pkg17Styling11.wrapper_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapper_fragment

/-- info: 'SvelteElements.Pkg17Styling11.inside_mathml' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.inside_mathml

/-- info: 'SvelteElements.Pkg17Styling11.walk_svg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.walk_svg

/-- info: 'SvelteElements.Pkg17Styling11.root_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.root_svg

/-- info: 'SvelteElements.Pkg17Styling11.wrapper_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapper_name

/-- info: 'SvelteElements.Pkg17Styling11.selfL_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.selfL_mem

/-- info: 'SvelteElements.Pkg17Styling11.self_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.self_comp

/-- info: 'SvelteElements.Pkg17Styling11.get_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.get_none

/-- info: 'SvelteElements.Pkg17Styling11.live_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.live_names

/-- info: 'SvelteElements.Pkg17Styling11.live_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.live_cons

/-- info: 'SvelteElements.Pkg17Styling11.expected_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.expected_live

/-- info: 'SvelteElements.Pkg17Styling11.names_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.names_of

/-- info: 'SvelteElements.Pkg17Styling11.init_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.init_none

/-- info: 'SvelteElements.Pkg17Styling11.effect_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.effect_first

/-- info: 'SvelteElements.Pkg17Styling11.effect_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.effect_next

/-- info: 'SvelteElements.Pkg17Styling11.effect_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.effect_history

/-- info: 'SvelteElements.Pkg17Styling11.lays_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.lays_sub

/-- info: 'SvelteElements.Pkg17Styling11.pick_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.pick_kept

/-- info: 'SvelteElements.Pkg17Styling11.kept_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.kept_sub

/-- info: 'SvelteElements.Pkg17Styling11.preK_dom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.preK_dom

/-- info: 'SvelteElements.Pkg17Styling11.wrapper_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapper_update

/-- info: 'SvelteElements.Pkg17Styling11.update_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.update_again

/-- info: 'SvelteElements.Pkg17Styling11.compT_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.compT_val

/-- info: 'SvelteElements.Pkg17Styling11.compL_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.compL_val

/-- info: 'SvelteElements.Pkg17Styling11.comp_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.comp_val

/-- info: 'SvelteElements.Pkg17Styling11.compT_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.compT_all

/-- info: 'SvelteElements.Pkg17Styling11.compL_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.compL_all

/-- info: 'SvelteElements.Pkg17Styling11.comp_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.comp_all

/-- info: 'SvelteElements.Pkg17Styling11.val_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.val_clear

/-- info: 'SvelteElements.Pkg17Styling11.val_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.val_split

/-- info: 'SvelteElements.Pkg17Styling11.wrapDecl_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapDecl_of

/-- info: 'SvelteElements.Pkg17Styling11.computed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.computed_plain

/-- info: 'SvelteElements.Pkg17Styling11.custom_inherit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.custom_inherit

/-- info: 'SvelteElements.Pkg17Styling11.custom_unset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.custom_unset

/-- info: 'SvelteElements.Pkg17Styling11.srvL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.srvL_append

/-- info: 'SvelteElements.Pkg17Styling11.serList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.serList_append

/-- info: 'SvelteElements.Pkg17Styling11.srvHtml_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.srvHtml_append

/-- info: 'SvelteElements.Pkg17Styling11.server_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_wrapper

/-- info: 'SvelteElements.Pkg17Styling11.escAttr_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.escAttr_append

/-- info: 'SvelteElements.Pkg17Styling11.escAttr_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.escAttr_id

/-- info: 'SvelteElements.Pkg17Styling11.declsHtml_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.declsHtml_text

/-- info: 'SvelteElements.Pkg17Styling11.custom_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.custom_mem

/-- info: 'SvelteElements.Pkg17Styling11.server_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_style

/-- info: 'SvelteElements.Pkg17Styling11.server_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_tag

/-- info: 'SvelteElements.Pkg17Styling11.server_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_live

/-- info: 'SvelteElements.Pkg17Styling11.server_as_client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_as_client

/-- info: 'SvelteElements.Pkg17Styling11.server_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_fragment

/-- info: 'SvelteElements.Pkg17Styling11.server_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.server_none

/-- info: 'SvelteElements.Pkg17Styling11.Cmd.cmd_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.Cmd.cmd_dom

/-- info: 'SvelteElements.Pkg17Styling11.Examples.ex_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.Examples.ex_dom

/-- info: 'SvelteElements.Pkg17Styling11.Examples.ex_same'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.Examples.ex_same'

/-- info: 'SvelteElements.Pkg17Styling11.Examples.ex_key'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.Examples.ex_key'

/-- info: 'SvelteElements.Pkg17Styling11.same_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.same_ns

/-- info: 'SvelteElements.Pkg17Styling11.elem_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.elem_inside

/-- info: 'SvelteElements.Pkg17Styling11.wrapper_mounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg17Styling11.wrapper_mounted
