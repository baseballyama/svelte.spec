/-
  Annex D.6 (SvelteRender): axiom audit of the package 10-template-tags-07, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg10TemplateTags07*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg10TemplateTags07
import SvelteRender.Pkg10TemplateTags07Props
import SvelteRender.Pkg10TemplateTags07Command
import SvelteRender.Pkg10TemplateTags07Examples

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepL_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepL_map

/-- info: 'SvelteRender.Pkg10TemplateTags07.mem_prepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.mem_prepL

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepKids_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepKids_flat

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepBrs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepBrs_map

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_snippet

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_if

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_each

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_await

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_key

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_comp

/-- info: 'SvelteRender.Pkg10TemplateTags07.prepN_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prepN_other

/-- info: 'SvelteRender.Pkg10TemplateTags07.img_prepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.img_prepL

/-- info: 'SvelteRender.Pkg10TemplateTags07.img_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.img_place

/-- info: 'SvelteRender.Pkg10TemplateTags07.img_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.img_kids

/-- info: 'SvelteRender.Pkg10TemplateTags07.isPre_prepN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.isPre_prepN

/-- info: 'SvelteRender.Pkg10TemplateTags07.child_img' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.child_img

/-- info: 'SvelteRender.Pkg10TemplateTags07.origin_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.origin_node

/-- info: 'SvelteRender.Pkg10TemplateTags07.prep_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.prep_origin

/-- info: 'SvelteRender.Pkg10TemplateTags07.optionAttrs_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.optionAttrs_prep

/-- info: 'SvelteRender.Pkg10TemplateTags07.blocksOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.blocksOf_append

/-- info: 'SvelteRender.Pkg10TemplateTags07.blocks_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.blocks_place

/-- info: 'SvelteRender.Pkg10TemplateTags07.blocks_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.blocks_kids

/-- info: 'SvelteRender.Pkg10TemplateTags07.names_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.names_kids

/-- info: 'SvelteRender.Pkg10TemplateTags07.counts_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.counts_place

/-- info: 'SvelteRender.Pkg10TemplateTags07.counts_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.counts_kids

/-- info: 'SvelteRender.Pkg10TemplateTags07.kept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.kept_iff

/-- info: 'SvelteRender.Pkg10TemplateTags07.any_kept_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.any_kept_children

/-- info: 'SvelteRender.Pkg10TemplateTags07.passes_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.passes_prep

/-- info: 'SvelteRender.Pkg10TemplateTags07.content_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.content_prep

/-- info: 'SvelteRender.Pkg10TemplateTags07.optOf_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.optOf_prep

/-- info: 'SvelteRender.Pkg10TemplateTags07.origin_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.origin_of

/-- info: 'SvelteRender.Pkg10TemplateTags07.inChildren_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.inChildren_iff

/-- info: 'SvelteRender.Pkg10TemplateTags07.hasBlock_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.hasBlock_iff

/-- info: 'SvelteRender.Pkg10TemplateTags07.passes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.passes_iff

/-- info: 'SvelteRender.Pkg10TemplateTags07.lookup_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.lookup_blocks

/-- info: 'SvelteRender.Pkg10TemplateTags07.mem_of_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.mem_of_lookup

/-- info: 'SvelteRender.Pkg10TemplateTags07.lookup_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.lookup_ne

/-- info: 'SvelteRender.Pkg10TemplateTags07.lookup_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.lookup_filtered

/-- info: 'SvelteRender.Pkg10TemplateTags07.props_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.props_content

/-- info: 'SvelteRender.Pkg10TemplateTags07.props_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.props_blocks

/-- info: 'SvelteRender.Pkg10TemplateTags07.lookup_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.lookup_content

/-- info: 'SvelteRender.Pkg10TemplateTags07.lookup_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.lookup_block

/-- info: 'SvelteRender.Pkg10TemplateTags07.children_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.children_iff

/-- info: 'SvelteRender.Pkg10TemplateTags07.names_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.names_eq

/-- info: 'SvelteRender.Pkg10TemplateTags07.no_attr_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.no_attr_kept

/-- info: 'SvelteRender.Pkg10TemplateTags07.content_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.content_kids

/-- info: 'SvelteRender.Pkg10TemplateTags07.counts_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.counts_prep

/-- info: 'SvelteRender.Pkg10TemplateTags07.names_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.names_nodup

/-- info: 'SvelteRender.Pkg10TemplateTags07.block_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.block_prep

/-- info: 'SvelteRender.Pkg10TemplateTags07.lookup_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.lookup_cases

/-- info: 'SvelteRender.Pkg10TemplateTags07.not_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.not_passes

/-- info: 'SvelteRender.Pkg10TemplateTags07.props_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.props_computed

/-- info: 'SvelteRender.Pkg10TemplateTags07.child_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.child_prop

/-- info: 'SvelteRender.Pkg10TemplateTags07.named_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.named_prop

/-- info: 'SvelteRender.Pkg10TemplateTags07.dynamic_shadowing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.dynamic_shadowing

/-- info: 'SvelteRender.Pkg10TemplateTags07.explicit_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.explicit_children

/-- info: 'SvelteRender.Pkg10TemplateTags07.implicit_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.implicit_children

/-- info: 'SvelteRender.Pkg10TemplateTags07.preserved_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.preserved_option

/-- info: 'SvelteRender.Pkg10TemplateTags07.preserved_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.preserved_pre

/-- info: 'SvelteRender.Pkg10TemplateTags07.children_override' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.children_override

/-- info: 'SvelteRender.Pkg10TemplateTags07.no_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.no_children

/-- info: 'SvelteRender.Pkg10TemplateTags07.no_children_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.no_children_default

/-- info: 'SvelteRender.Pkg10TemplateTags07.children_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.children_attribute

/-- info: 'SvelteRender.Pkg10TemplateTags07.render_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.render_arguments

/-- info: 'SvelteRender.Pkg10TemplateTags07.children_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.children_live

/-- info: 'SvelteRender.Pkg10TemplateTags07.content_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.content_bound

/-- info: 'SvelteRender.Pkg10TemplateTags07.children_live_anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.children_live_anywhere

/-- info: 'SvelteRender.Pkg10TemplateTags07.flat_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.flat_none

/-- info: 'SvelteRender.Pkg10TemplateTags07.ex_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.ex_origin

/-- info: 'SvelteRender.Pkg10TemplateTags07.dynamic_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.dynamic_lowered

/-- info: 'SvelteRender.Pkg10TemplateTags07.exDyn_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.exDyn_flat

/-- info: 'SvelteRender.Pkg10TemplateTags07.comment_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.comment_lowered

/-- info: 'SvelteRender.Pkg10TemplateTags07.comment_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.comment_default

/-- info: 'SvelteRender.Pkg10TemplateTags07.exComment_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.exComment_flat

/-- info: 'SvelteRender.Pkg10TemplateTags07.exComment_attr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.exComment_attr

/-- info: 'SvelteRender.Pkg10TemplateTags07.none_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.none_lowered

/-- info: 'SvelteRender.Pkg10TemplateTags07.exNone_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.exNone_flat

/-- info: 'SvelteRender.Pkg10TemplateTags07.value_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags07.value_lowered
