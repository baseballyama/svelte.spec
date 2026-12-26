/-
  Annex D.6 (SvelteRender): axiom audit of the package 02-markup-08, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteRender.Pkg02Markup08
import SvelteRender.Pkg02Markup08Made
import SvelteRender.Pkg02Markup08Order
import SvelteRender.Pkg02Markup08Elements
import SvelteRender.Pkg02Markup08Comments
import SvelteRender.Pkg02Markup08Text
import SvelteRender.Pkg02Markup08Throws
import SvelteRender.Pkg02Markup08Command
import SvelteRender.Pkg02Markup08Examples

/-- info: 'SvelteRender.Pkg02Markup08.mList_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mList_made

/-- info: 'SvelteRender.Pkg02Markup08.uList_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.uList_made

/-- info: 'SvelteRender.Pkg02Markup08.mount_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mount_made

/-- info: 'SvelteRender.Pkg02Markup08.update_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.update_made

/-- info: 'SvelteRender.Pkg02Markup08.madeL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.madeL_append

/-- info: 'SvelteRender.Pkg02Markup08.made_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.made_text

/-- info: 'SvelteRender.Pkg02Markup08.made_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.made_element

/-- info: 'SvelteRender.Pkg02Markup08.made_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.made_decl

/-- info: 'SvelteRender.Pkg02Markup08.domL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.domL_append

/-- info: 'SvelteRender.Pkg02Markup08.toList_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.toList_inj

/-- info: 'SvelteRender.Pkg02Markup08.dec_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.dec_comment

/-- info: 'SvelteRender.Pkg02Markup08.dropWhile_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.dropWhile_none

/-- info: 'SvelteRender.Pkg02Markup08.split_space' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.split_space

/-- info: 'SvelteRender.Pkg02Markup08.dec_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.dec_tag

/-- info: 'SvelteRender.Pkg02Markup08.lm_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.lm_bind

/-- info: 'SvelteRender.Pkg02Markup08.lm_pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.lm_pure

/-- info: 'SvelteRender.Pkg02Markup08.lm_lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.lm_lift

/-- info: 'SvelteRender.Pkg02Markup08.lm_throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.lm_throw

/-- info: 'SvelteRender.Pkg02Markup08.shell_setText' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.shell_setText

/-- info: 'SvelteRender.Pkg02Markup08.map_shell_dropWhile' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.map_shell_dropWhile

/-- info: 'SvelteRender.Pkg02Markup08.trimLead_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.trimLead_order

/-- info: 'SvelteRender.Pkg02Markup08.trimTrail_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.trimTrail_order

/-- info: 'SvelteRender.Pkg02Markup08.step5_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.step5_order

/-- info: 'SvelteRender.Pkg02Markup08.step7_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.step7_order

/-- info: 'SvelteRender.Pkg02Markup08.clean_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.clean_order

/-- info: 'SvelteRender.Pkg02Markup08.head_dropWhile' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.head_dropWhile

/-- info: 'SvelteRender.Pkg02Markup08.mem_takeWhile_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mem_takeWhile_run

/-- info: 'SvelteRender.Pkg02Markup08.runs_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_pieces

/-- info: 'SvelteRender.Pkg02Markup08.decls_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.decls_decl

/-- info: 'SvelteRender.Pkg02Markup08.decls_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.decls_dom

/-- info: 'SvelteRender.Pkg02Markup08.fragment_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.fragment_order

/-- info: 'SvelteRender.Pkg02Markup08.mount_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mount_order

/-- info: 'SvelteRender.Pkg02Markup08.update_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.update_order

/-- info: 'SvelteRender.Pkg02Markup08.pieces_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.pieces_split

/-- info: 'SvelteRender.Pkg02Markup08.text_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.text_node

/-- info: 'SvelteRender.Pkg02Markup08.comment_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.comment_node

/-- info: 'SvelteRender.Pkg02Markup08.comments_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.comments_kept

/-- info: 'SvelteRender.Pkg02Markup08.element_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.element_create

/-- info: 'SvelteRender.Pkg02Markup08.toLower_ascii' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.toLower_ascii

/-- info: 'SvelteRender.Pkg02Markup08.local_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.local_name

/-- info: 'SvelteRender.Pkg02Markup08.element_noscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.element_noscript

/-- info: 'SvelteRender.Pkg02Markup08.staticIs_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.staticIs_append

/-- info: 'SvelteRender.Pkg02Markup08.staticIs_spread' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.staticIs_spread

/-- info: 'SvelteRender.Pkg02Markup08.staticIs_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.staticIs_expand

/-- info: 'SvelteRender.Pkg02Markup08.staticIs_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.staticIs_mem

/-- info: 'SvelteRender.Pkg02Markup08.element_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.element_is

/-- info: 'SvelteRender.Pkg02Markup08.element_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.element_script

/-- info: 'SvelteRender.Pkg02Markup08.element_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.element_template

/-- info: 'SvelteRender.Pkg02Markup08.orderL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.orderL_append

/-- info: 'SvelteRender.Pkg02Markup08.order_nest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.order_nest

/-- info: 'SvelteRender.Pkg02Markup08.command_following' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.command_following

/-- info: 'SvelteRender.Pkg02Markup08.noCL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.noCL_append

/-- info: 'SvelteRender.Pkg02Markup08.encTag_noCom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.encTag_noCom

/-- info: 'SvelteRender.Pkg02Markup08.runs_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_bind

/-- info: 'SvelteRender.Pkg02Markup08.runs_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_pure

/-- info: 'SvelteRender.Pkg02Markup08.runs_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_throw

/-- info: 'SvelteRender.Pkg02Markup08.runs_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_lift

/-- info: 'SvelteRender.Pkg02Markup08.runs_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_alloc

/-- info: 'SvelteRender.Pkg02Markup08.runs_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_register

/-- info: 'SvelteRender.Pkg02Markup08.runs_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_group

/-- info: 'SvelteRender.Pkg02Markup08.runs_foldr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runs_foldr

/-- info: 'SvelteRender.Pkg02Markup08.scriptKids_noC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.scriptKids_noC

/-- info: 'SvelteRender.Pkg02Markup08.lower_noC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.lower_noC

/-- info: 'SvelteRender.Pkg02Markup08.mNode_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mNode_shape

/-- info: 'SvelteRender.Pkg02Markup08.uNode_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.uNode_shape

/-- info: 'SvelteRender.Pkg02Markup08.made_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.made_shape

/-- info: 'SvelteRender.Pkg02Markup08.madeL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.madeL_mem

/-- info: 'SvelteRender.Pkg02Markup08.noCommentL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.noCommentL_append

/-- info: 'SvelteRender.Pkg02Markup08.dec_noCom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.dec_noCom

/-- info: 'SvelteRender.Pkg02Markup08.made_noComment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.made_noComment

/-- info: 'SvelteRender.Pkg02Markup08.madeL_noComment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.madeL_noComment

/-- info: 'SvelteRender.Pkg02Markup08.items_noComment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.items_noComment

/-- info: 'SvelteRender.Pkg02Markup08.lookup_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.lookup_mem

/-- info: 'SvelteRender.Pkg02Markup08.progOf_noC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.progOf_noC

/-- info: 'SvelteRender.Pkg02Markup08.comments_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.comments_removed

/-- info: 'SvelteRender.Pkg02Markup08.comments_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.comments_first

/-- info: 'SvelteRender.Pkg02Markup08.run_string' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_string

/-- info: 'SvelteRender.Pkg02Markup08.run_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_append

/-- info: 'SvelteRender.Pkg02Markup08.run_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_nullish

/-- info: 'SvelteRender.Pkg02Markup08.run_is_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_is_text

/-- info: 'SvelteRender.Pkg02Markup08.text_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.text_update

/-- info: 'SvelteRender.Pkg02Markup08.text_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.text_written

/-- info: 'SvelteRender.Pkg02Markup08.rdBind_eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.rdBind_eval

/-- info: 'SvelteRender.Pkg02Markup08.runRd_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runRd_eval

/-- info: 'SvelteRender.Pkg02Markup08.run_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_effect

/-- info: 'SvelteRender.Pkg02Markup08.run_dependency_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_dependency_change

/-- info: 'SvelteRender.Pkg02Markup08.runRd_static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.runRd_static

/-- info: 'SvelteRender.Pkg02Markup08.path_noReads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.path_noReads

/-- info: 'SvelteRender.Pkg02Markup08.run_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_static

/-- info: 'SvelteRender.Pkg02Markup08.run_throws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_throws

/-- info: 'SvelteRender.Pkg02Markup08.mapR_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mapR_error

/-- info: 'SvelteRender.Pkg02Markup08.raises_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.raises_node

/-- info: 'SvelteRender.Pkg02Markup08.raises_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.raises_list

/-- info: 'SvelteRender.Pkg02Markup08.raises_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.raises_mount

/-- info: 'SvelteRender.Pkg02Markup08.boundary_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.boundary_mount

/-- info: 'SvelteRender.Pkg02Markup08.uraises_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.uraises_node

/-- info: 'SvelteRender.Pkg02Markup08.uraises_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.uraises_list

/-- info: 'SvelteRender.Pkg02Markup08.raises_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.raises_update

/-- info: 'SvelteRender.Pkg02Markup08.boundary_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.boundary_update

/-- info: 'SvelteRender.Pkg02Markup08.Examples.bad_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.Examples.bad_throws

/-- info: 'SvelteRender.Pkg02Markup08.nameOf_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.nameOf_script

/-- info: 'SvelteRender.Pkg02Markup08.ne_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.ne_script

/-- info: 'SvelteRender.Pkg02Markup08.mList_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mList_s

/-- info: 'SvelteRender.Pkg02Markup08.uList_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.uList_s

/-- info: 'SvelteRender.Pkg02Markup08.mount_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.mount_s

/-- info: 'SvelteRender.Pkg02Markup08.update_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.update_s

/-- info: 'SvelteRender.Pkg02Markup08.stringify_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.stringify_value

/-- info: 'SvelteRender.Pkg02Markup08.path_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.path_deps

/-- info: 'SvelteRender.Pkg02Markup08.writes_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.writes_keep

/-- info: 'SvelteRender.Pkg02Markup08.writes_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.writes_reachable

/-- info: 'SvelteRender.Pkg02Markup08.run_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.run_again

/-- info: 'SvelteRender.Pkg02Markup08.boundary_failed_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup08.boundary_failed_update
