/-
  Annex D.6 (SvelteRender): axiom audit of the package 14-element-directives-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg14ElementDirectives03.lean`, `...Tree.lean`, `...Reqs.lean`, `...Tiny.lean`,
  `...Command.lean` and `...Examples.lean` is listed here, in file order.
-/

import SvelteRender.Pkg14ElementDirectives03Examples

/-- info: 'SvelteRender.Pkg14ElementDirectives03.segs_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.segs_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives03.splitChars_segs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.splitChars_segs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_dedup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_dedup

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_classTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_classTokens

/-- info: 'SvelteRender.Pkg14ElementDirectives03.segs_noWs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.segs_noWs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.segs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.segs_append

/-- info: 'SvelteRender.Pkg14ElementDirectives03.noWs_segs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.noWs_segs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.valid_of_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.valid_of_token

/-- info: 'SvelteRender.Pkg14ElementDirectives03.classState_tokenSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.classState_tokenSet

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lastValue_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lastValue_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_dirStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_dirStep

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_fold

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_tokenSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_tokenSet

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lastValue_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lastValue_isSome

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lastValue_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lastValue_of_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lastValue_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lastValue_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives03.cutWord_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.cutWord_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_addWord' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_addWord

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_cutWord' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_cutWord

/-- info: 'SvelteRender.Pkg14ElementDirectives03.toList_inj'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.toList_inj'

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_wordFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_wordFold

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_toClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_toClass

/-- info: 'SvelteRender.Pkg14ElementDirectives03.writes' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.writes

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_joinWords' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_joinWords

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_joined

/-- info: 'SvelteRender.Pkg14ElementDirectives03.valid_attrTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.valid_attrTokens

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_toggle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_toggle

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_toggleChanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_toggleChanged

/-- info: 'SvelteRender.Pkg14ElementDirectives03.setClass_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.setClass_good

/-- info: 'SvelteRender.Pkg14ElementDirectives03.run_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.run_tokens

/-- info: 'SvelteRender.Pkg14ElementDirectives03.setClass_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.setClass_ns

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tight_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tight_mono

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tight_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tight_word

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tight_cut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tight_cut

/-- info: 'SvelteRender.Pkg14ElementDirectives03.empty_of_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.empty_of_tight

/-- info: 'SvelteRender.Pkg14ElementDirectives03.toClass_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.toClass_none

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mount_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mount_attribute

/-- info: 'SvelteRender.Pkg14ElementDirectives03.bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.bind_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.conditions_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.conditions_own

/-- info: 'SvelteRender.Pkg14ElementDirectives03.conditions_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.conditions_names

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowered_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowered_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.evalDirs_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.evalDirs_names

/-- info: 'SvelteRender.Pkg14ElementDirectives03.evalDirs_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.evalDirs_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives03.attrStep_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.attrStep_base

/-- info: 'SvelteRender.Pkg14ElementDirectives03.attrStep_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.attrStep_class

/-- info: 'SvelteRender.Pkg14ElementDirectives03.fold_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.fold_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.fold_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.fold_base

/-- info: 'SvelteRender.Pkg14ElementDirectives03.classIn_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.classIn_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.startTag_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.startTag_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.startTag_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.startTag_names

/-- info: 'SvelteRender.Pkg14ElementDirectives03.apply_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.apply_class

/-- info: 'SvelteRender.Pkg14ElementDirectives03.elStep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.elStep_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives03.elStep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.elStep_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives03.elStep_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.elStep_now

/-- info: 'SvelteRender.Pkg14ElementDirectives03.Now.was' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.Now.was

/-- info: 'SvelteRender.Pkg14ElementDirectives03.hostsL_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.hostsL_nil

/-- info: 'SvelteRender.Pkg14ElementDirectives03.kept_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.kept_el

/-- info: 'SvelteRender.Pkg14ElementDirectives03.kept_dyn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.kept_dyn

/-- info: 'SvelteRender.Pkg14ElementDirectives03.stepN_hosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.stepN_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives03.stepL_hosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.stepL_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives03.run_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.run_snoc

/-- info: 'SvelteRender.Pkg14ElementDirectives03.run_was' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.run_was

/-- info: 'SvelteRender.Pkg14ElementDirectives03.step_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.step_good

/-- info: 'SvelteRender.Pkg14ElementDirectives03.classAttribute_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.classAttribute_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lastClass_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lastClass_lowered

/-- info: 'SvelteRender.Pkg14ElementDirectives03.classAttribute_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.classAttribute_own

/-- info: 'SvelteRender.Pkg14ElementDirectives03.startTag_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.startTag_base

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_mem_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_mem_names

/-- info: 'SvelteRender.Pkg14ElementDirectives03.mem_conditions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.mem_conditions

/-- info: 'SvelteRender.Pkg14ElementDirectives03.host_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.host_tag

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_set

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_truthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_truthy

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_precedence

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_update

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_position' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_position

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_no_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_no_attribute

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_spread

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_svg

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_svelte_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_svelte_element

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_svelte_element_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_svelte_element_none

/-- info: 'SvelteRender.Pkg14ElementDirectives03.attrsOf_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.attrsOf_classes

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_svelte_element_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_svelte_element_render

/-- info: 'SvelteRender.Pkg14ElementDirectives03.SameLow.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.SameLow.append

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_one

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_error

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_dir

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowerAttrs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowerAttrs_same

/-- info: 'SvelteRender.Pkg14ElementDirectives03.SameLow.evalDirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.SameLow.evalDirs

/-- info: 'SvelteRender.Pkg14ElementDirectives03.SameLow.classIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.SameLow.classIn

/-- info: 'SvelteRender.Pkg14ElementDirectives03.SameTag.spread' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.SameTag.spread

/-- info: 'SvelteRender.Pkg14ElementDirectives03.SameTag.merged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.SameTag.merged

/-- info: 'SvelteRender.Pkg14ElementDirectives03.elStep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.elStep_same

/-- info: 'SvelteRender.Pkg14ElementDirectives03.stepN_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.stepN_map

/-- info: 'SvelteRender.Pkg14ElementDirectives03.stepL_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.stepL_map

/-- info: 'SvelteRender.Pkg14ElementDirectives03.run_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.run_map

/-- info: 'SvelteRender.Pkg14ElementDirectives03.longhand_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.longhand_same

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_shorthand

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_shorthand_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_shorthand_reads

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_shorthand_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_shorthand_store

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_shorthand_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_shorthand_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_shorthand_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_shorthand_reference

/-- info: 'SvelteRender.Pkg14ElementDirectives03.modifiers_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.modifiers_same

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_modifiers

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_modifiers_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_modifiers_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives03.distinct_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.distinct_names

/-- info: 'SvelteRender.Pkg14ElementDirectives03.partChar_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.partChar_valid

/-- info: 'SvelteRender.Pkg14ElementDirectives03.verbatim_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.verbatim_name

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_name_verbatim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.class_name_verbatim

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tinyLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tinyLaws

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tinyText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tinyText

/-- info: 'SvelteRender.Pkg14ElementDirectives03.takeWhile_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.takeWhile_all

/-- info: 'SvelteRender.Pkg14ElementDirectives03.idStart_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.idStart_not

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tokenize_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tokenize_ident

/-- info: 'SvelteRender.Pkg14ElementDirectives03.parse_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.parse_ident

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tinyIdent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tinyIdent

/-- info: 'SvelteRender.Pkg14ElementDirectives03.tagOK_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.tagOK_iff

/-- info: 'SvelteRender.Pkg14ElementDirectives03.outN_hosts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.outN_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives03.outL_hosts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.outL_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives03.Examples.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.Examples.ok

/-- info: 'SvelteRender.Pkg14ElementDirectives03.Examples.runs_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.Examples.runs_

/-- info: 'SvelteRender.Pkg14ElementDirectives03.lowered_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.lowered_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives03.own_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives03.own_of_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_no_attribute_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives03.class_no_attribute_created

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_svelte_element_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives03.class_svelte_element_run

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_shorthand_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives03.class_shorthand_lowered

/-- info: 'SvelteRender.Pkg14ElementDirectives03.class_modifiers_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives03.class_modifiers_lowered
