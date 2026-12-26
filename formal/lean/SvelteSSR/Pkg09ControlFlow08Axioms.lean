/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: axiom audit of the theorems of the package
  (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg09ControlFlow08Examples

/-- info: 'SvelteSSR.Pkg09ControlFlow08.pure_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.pure_eq

/-- info: 'SvelteSSR.Pkg09ControlFlow08.bind_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.bind_eq

/-- info: 'SvelteSSR.Pkg09ControlFlow08.bind_snd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.bind_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.bind_of_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.bind_of_ok

/-- info: 'SvelteSSR.Pkg09ControlFlow08.bind_of_error' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.bind_of_error

/-- info: 'SvelteSSR.Pkg09ControlFlow08.tell_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.tell_bind

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lift_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lift_bind

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mapW_snd' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mapW_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mapR_mapM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mapR_mapM

/-- info: 'SvelteSSR.Pkg09ControlFlow08.textW_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.textW_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lList_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lList_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lNode_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lNode_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lRender_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lRender_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lSsr_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lSsr_snd

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lookup_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lookup_map

/-- info: 'SvelteSSR.Pkg09ControlFlow08.noKeysP_snip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.noKeysP_snip

/-- info: 'SvelteSSR.Pkg09ControlFlow08.noKeysP_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.noKeysP_comp

/-- info: 'SvelteSSR.Pkg09ControlFlow08.constBinds_noKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.constBinds_noKeys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.snippetBinds_noKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.snippetBinds_noKeys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.fragScope_noKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.fragScope_noKeys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mapW_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mapW_congr

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lList_noKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lList_noKeys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lNode_noKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lNode_noKeys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lRender_noKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lRender_noKeys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.server_ignores_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.server_ignores_keys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ssr_ignores_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ssr_ignores_keys

/-- info: 'SvelteSSR.Pkg09ControlFlow08.stripList_blk1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.stripList_blk1

/-- info: 'SvelteSSR.Pkg09ControlFlow08.wrap_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.wrap_eq

/-- info: 'SvelteSSR.Pkg09ControlFlow08.bare_before' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.bare_before

/-- info: 'SvelteSSR.Pkg09ControlFlow08.before_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.before_nil

/-- info: 'SvelteSSR.Pkg09ControlFlow08.before_before' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.before_before

/-- info: 'SvelteSSR.Pkg09ControlFlow08.frag_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.frag_block

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lFrag_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lFrag_nil

/-- info: 'SvelteSSR.Pkg09ControlFlow08.frag_single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.frag_single

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lFrag_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lFrag_single

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ifb_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ifb_true

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ifb_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ifb_false

/-- info: 'SvelteSSR.Pkg09ControlFlow08.chain_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.chain_skip

/-- info: 'SvelteSSR.Pkg09ControlFlow08.if_server_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.if_server_selected

/-- info: 'SvelteSSR.Pkg09ControlFlow08.if_server_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.if_server_else

/-- info: 'SvelteSSR.Pkg09ControlFlow08.if_server_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.if_server_throws

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_pending

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_then_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_then_throws

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_calls_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_calls_first

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_value

/-- info: 'SvelteSSR.Pkg09ControlFlow08.evalW_agree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.evalW_agree

/-- info: 'SvelteSSR.Pkg09ControlFlow08.textW_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.textW_agree

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lList_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lList_agree

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lNode_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lNode_agree

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lRender_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lRender_agree

/-- info: 'SvelteSSR.Pkg09ControlFlow08.runThen_state' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.runThen_state

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_unsettled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_unsettled

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.nil

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.append

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.bind

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.lift

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.eval

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.mapW' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.mapW

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.text

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.thenable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.thenable

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Paired.other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Paired.other

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lList_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lList_paired

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lNode_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lNode_paired

/-- info: 'SvelteSSR.Pkg09ControlFlow08.then_called_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.then_called_once

/-- info: 'SvelteSSR.Pkg09ControlFlow08.no_unhandled_rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.no_unhandled_rejection

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Like.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Like.refl

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Like.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Like.append

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Like.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Like.of_eq

/-- info: 'SvelteSSR.Pkg09ControlFlow08.textsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.textsL_append

/-- info: 'SvelteSSR.Pkg09ControlFlow08.textsL_raw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.textsL_raw

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Like.texts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Like.texts_eq

/-- info: 'SvelteSSR.Pkg09ControlFlow08.setAttrIn_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.setAttrIn_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.setAll_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.setAll_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.nodup_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.nodup_fst

/-- info: 'SvelteSSR.Pkg09ControlFlow08.repairAttrs_like' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.repairAttrs_like

/-- info: 'SvelteSSR.Pkg09ControlFlow08.block_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.block_same

/-- info: 'SvelteSSR.Pkg09ControlFlow08.block_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.block_other

/-- info: 'SvelteSSR.Pkg09ControlFlow08.block_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.block_any

/-- info: 'SvelteSSR.Pkg09ControlFlow08.claimNode_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.claimNode_twin

/-- info: 'SvelteSSR.Pkg09ControlFlow08.claimList_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.claimList_twin

/-- info: 'SvelteSSR.Pkg09ControlFlow08.claimItems_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.claimItems_twin

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Names.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Names.nil

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Names.filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Names.filter

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Names.set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Names.set

/-- info: 'SvelteSSR.Pkg09ControlFlow08.names_dAttrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.names_dAttrs

/-- info: 'SvelteSSR.Pkg09ControlFlow08.attrStep_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.attrStep_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.srvStep_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.srvStep_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.fold_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.fold_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.attrsOf_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.attrsOf_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.srvData_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.srvData_names

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mapR_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mapR_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mList_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mList_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mNode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mNode_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mount_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mount_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.mapR_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.mapR_srv

/-- info: 'SvelteSSR.Pkg09ControlFlow08.sList_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.sList_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.sNode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.sNode_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.sRender_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.sRender_of

/-- info: 'SvelteSSR.Pkg09ControlFlow08.dyn_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.dyn_content

/-- info: 'SvelteSSR.Pkg09ControlFlow08.dyn_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.dyn_empty

/-- info: 'SvelteSSR.Pkg09ControlFlow08.of_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.of_eok

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofL_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofL_eok

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofI_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofI_eok

/-- info: 'SvelteSSR.Pkg09ControlFlow08.of_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.of_tidy

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofL_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofL_tidy

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofI_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofI_tidy

/-- info: 'SvelteSSR.Pkg09ControlFlow08.head_blk1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.head_blk1

/-- info: 'SvelteSSR.Pkg09ControlFlow08.head_rootOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.head_rootOut

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofL_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofL_head

/-- info: 'SvelteSSR.Pkg09ControlFlow08.of_tsep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.of_tsep

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofL_tsep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofL_tsep

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofI_tsep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofI_tsep

/-- info: 'SvelteSSR.Pkg09ControlFlow08.of_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.of_twin

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofL_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofL_twin

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofI_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofI_twin

/-- info: 'SvelteSSR.Pkg09ControlFlow08.of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.of_agrees

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofL_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofL_agrees

/-- info: 'SvelteSSR.Pkg09ControlFlow08.ofI_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.ofI_agrees

/-- info: 'SvelteSSR.Pkg09ControlFlow08.each_hydrate_count_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.each_hydrate_count_agrees

/-- info: 'SvelteSSR.Pkg09ControlFlow08.each_hydrate_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.each_hydrate_count

/-- info: 'SvelteSSR.Pkg09ControlFlow08.hydrate_other_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.hydrate_other_values

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Cmd.tinyT_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Cmd.tinyT_lawful

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Cmd.neatB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Cmd.neatB_sound

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Cmd.stillB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Cmd.stillB_sound

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Examples.noProg_neat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Examples.noProg_neat

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Examples.noProg_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Examples.noProg_still

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lm_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lm_bind

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lm_pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lm_pure

/-- info: 'SvelteSSR.Pkg09ControlFlow08.arms_foldr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.arms_foldr

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lower_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lower_if

/-- info: 'SvelteSSR.Pkg09ControlFlow08.lower_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.lower_await

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Arms.split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Arms.split

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Arms.tests' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Arms.tests

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Arms.falsy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Arms.falsy

/-- info: 'SvelteSSR.Pkg09ControlFlow08.Arms.testsOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.Arms.testsOf

/-- info: 'SvelteSSR.Pkg09ControlFlow08.if_block_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.if_block_server

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_block_pending_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_block_pending_none

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_block_value_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_block_value_none

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_expr_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_expr_throws

/-- info: 'SvelteSSR.Pkg09ControlFlow08.await_server_pattern_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow08.await_server_pattern_throws
