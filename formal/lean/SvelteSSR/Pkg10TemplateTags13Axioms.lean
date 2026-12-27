/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: axiom audit of the theorems of the package
  (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg10TemplateTags13Examples

/-- info: 'SvelteSSR.Pkg10TemplateTags13.bind_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.bind_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.ite_rel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.ite_rel

/-- info: 'SvelteSSR.Pkg10TemplateTags13.pure_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.pure_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.id_mem_ids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.id_mem_ids

/-- info: 'SvelteSSR.Pkg10TemplateTags13.id_mem_idsL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.id_mem_idsL

/-- info: 'SvelteSSR.Pkg10TemplateTags13.stripL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.stripL_append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.idsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.idsL_append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.create_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.create_strip

/-- info: 'SvelteSSR.Pkg10TemplateTags13.createL_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.createL_strip

/-- info: 'SvelteSSR.Pkg10TemplateTags13.create_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.create_ids

/-- info: 'SvelteSSR.Pkg10TemplateTags13.createL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.createL_ids

/-- info: 'SvelteSSR.Pkg10TemplateTags13.create_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.create_runs

/-- info: 'SvelteSSR.Pkg10TemplateTags13.createL_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.createL_runs

/-- info: 'SvelteSSR.Pkg10TemplateTags13.toStr_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.toStr_norm

/-- info: 'SvelteSSR.Pkg10TemplateTags13.insertBefore_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.insertBefore_at

/-- info: 'SvelteSSR.Pkg10TemplateTags13.filter_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.filter_place

/-- info: 'SvelteSSR.Pkg10TemplateTags13.inserted_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.inserted_set

/-- info: 'SvelteSSR.Pkg10TemplateTags13.runTag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.runTag_eq

/-- info: 'SvelteSSR.Pkg10TemplateTags13.runTag_sole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.runTag_sole

/-- info: 'SvelteSSR.Pkg10TemplateTags13.fresh_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.fresh_strip

/-- info: 'SvelteSSR.Pkg10TemplateTags13.fresh_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.fresh_ids

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Shape.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Shape.mono

/-- info: 'SvelteSSR.Pkg10TemplateTags13.ShapeL.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.ShapeL.mono

/-- info: 'SvelteSSR.Pkg10TemplateTags13.htmlText_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.htmlText_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.idsL_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.idsL_id

/-- info: 'SvelteSSR.Pkg10TemplateTags13.stripL_anchor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.stripL_anchor

/-- info: 'SvelteSSR.Pkg10TemplateTags13.idsL_anchor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.idsL_anchor

/-- info: 'SvelteSSR.Pkg10TemplateTags13.init_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.init_eq

/-- info: 'SvelteSSR.Pkg10TemplateTags13.mount_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.mount_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.mountL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.mountL_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.made_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.made_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.update_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.update_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.updateL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.updateL_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Rel.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Rel.mono

/-- info: 'SvelteSSR.Pkg10TemplateTags13.RelL.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.RelL.mono

/-- info: 'SvelteSSR.Pkg10TemplateTags13.TagRel.view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.TagRel.view

/-- info: 'SvelteSSR.Pkg10TemplateTags13.rel_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.rel_view

/-- info: 'SvelteSSR.Pkg10TemplateTags13.relL_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.relL_view

/-- info: 'SvelteSSR.Pkg10TemplateTags13.runTag_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.runTag_ran

/-- info: 'SvelteSSR.Pkg10TemplateTags13.RanIn.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.RanIn.same

/-- info: 'SvelteSSR.Pkg10TemplateTags13.RanIn.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.RanIn.trans

/-- info: 'SvelteSSR.Pkg10TemplateTags13.RanIn.made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.RanIn.made

/-- info: 'SvelteSSR.Pkg10TemplateTags13.mount_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.mount_ran

/-- info: 'SvelteSSR.Pkg10TemplateTags13.mountL_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.mountL_ran

/-- info: 'SvelteSSR.Pkg10TemplateTags13.update_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.update_ran

/-- info: 'SvelteSSR.Pkg10TemplateTags13.updateL_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.updateL_ran

/-- info: 'SvelteSSR.Pkg10TemplateTags13.edit_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.edit_shape

/-- info: 'SvelteSSR.Pkg10TemplateTags13.editL_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.editL_shape

/-- info: 'SvelteSSR.Pkg10TemplateTags13.async_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.async_iff

/-- info: 'SvelteSSR.Pkg10TemplateTags13.before_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.before_eq

/-- info: 'SvelteSSR.Pkg10TemplateTags13.covered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.covered_iff

/-- info: 'SvelteSSR.Pkg10TemplateTags13.push_node' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.push_node

/-- info: 'SvelteSSR.Pkg10TemplateTags13.items_tag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.items_tag

/-- info: 'SvelteSSR.Pkg10TemplateTags13.lowerItems_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.lowerItems_append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.lower_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.lower_tag

/-- info: 'SvelteSSR.Pkg10TemplateTags13.soleTag_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.soleTag_iff

/-- info: 'SvelteSSR.Pkg10TemplateTags13.lower_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.lower_element

/-- info: 'SvelteSSR.Pkg10TemplateTags13.svg_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.svg_content

/-- info: 'SvelteSSR.Pkg10TemplateTags13.mathml_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.mathml_content

/-- info: 'SvelteSSR.Pkg10TemplateTags13.inferTop_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.inferTop_keep

/-- info: 'SvelteSSR.Pkg10TemplateTags13.block_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.block_content

/-- info: 'SvelteSSR.Pkg10TemplateTags13.namespace_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.namespace_elements

/-- info: 'SvelteSSR.Pkg10TemplateTags13.namespace_sole' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.namespace_sole

/-- info: 'SvelteSSR.Pkg10TemplateTags13.steps_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.steps_shape

/-- info: 'SvelteSSR.Pkg10TemplateTags13.update_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.update_any

/-- info: 'SvelteSSR.Pkg10TemplateTags13.steps_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.steps_view

/-- info: 'SvelteSSR.Pkg10TemplateTags13.dom_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.dom_view

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Below.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Below.append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.viewL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.viewL_append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.viewL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.viewL_mem

/-- info: 'SvelteSSR.Pkg10TemplateTags13.active_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.active_below

/-- info: 'SvelteSSR.Pkg10TemplateTags13.htmlText_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.htmlText_cases

/-- info: 'SvelteSSR.Pkg10TemplateTags13.inserted_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.inserted_nodes

/-- info: 'SvelteSSR.Pkg10TemplateTags13.sole_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.sole_nodes

/-- info: 'SvelteSSR.Pkg10TemplateTags13.scripts_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.scripts_nil

/-- info: 'SvelteSSR.Pkg10TemplateTags13.scriptsL_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.scriptsL_nil

/-- info: 'SvelteSSR.Pkg10TemplateTags13.RanIn.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.RanIn.nil

/-- info: 'SvelteSSR.Pkg10TemplateTags13.no_script_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.no_script_runs

/-- info: 'SvelteSSR.Pkg10TemplateTags13.out_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.out_append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.srvL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.srvL_append

/-- info: 'SvelteSSR.Pkg10TemplateTags13.srvL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.srvL_mem

/-- info: 'SvelteSSR.Pkg10TemplateTags13.elem_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.elem_out

/-- info: 'SvelteSSR.Pkg10TemplateTags13.toStr_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.toStr_cases

/-- info: 'SvelteSSR.Pkg10TemplateTags13.active_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.active_ne

/-- info: 'SvelteSSR.Pkg10TemplateTags13.srvL_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.srvL_ne

/-- info: 'SvelteSSR.Pkg10TemplateTags13.active_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.active_out

/-- info: 'SvelteSSR.Pkg10TemplateTags13.server_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.server_tag

/-- info: 'SvelteSSR.Pkg10TemplateTags13.server_sole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.server_sole

/-- info: 'SvelteSSR.Pkg10TemplateTags13.claim_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.claim_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.warn_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.warn_filter

/-- info: 'SvelteSSR.Pkg10TemplateTags13.name_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.name_some

/-- info: 'SvelteSSR.Pkg10TemplateTags13.name_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.name_none

/-- info: 'SvelteSSR.Pkg10TemplateTags13.hydrate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.hydrate_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.hydrateL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.hydrateL_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.pairsL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.pairsL_mem

/-- info: 'SvelteSSR.Pkg10TemplateTags13.both_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.both_pairs

/-- info: 'SvelteSSR.Pkg10TemplateTags13.warning_emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.warning_emitted

/-- info: 'SvelteSSR.Pkg10TemplateTags13.warning_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.warning_ignored

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.laws

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.stable

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.foreign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.foreign

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.digest_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.digest_ok

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.evals

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.active

/-- info: 'SvelteSSR.Pkg10TemplateTags13.Examples.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.Examples.both

/-- info: 'SvelteSSR.Pkg10TemplateTags13.fragment_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.fragment_dom

/-- info: 'SvelteSSR.Pkg10TemplateTags13.fragment_namespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.fragment_namespace

/-- info: 'SvelteSSR.Pkg10TemplateTags13.sole_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.sole_dom

/-- info: 'SvelteSSR.Pkg10TemplateTags13.root_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg10TemplateTags13.root_content
