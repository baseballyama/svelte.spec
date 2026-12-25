/-
  Annex D.6 (SvelteRender): axiom audit of the package 14-element-directives-04, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg14ElementDirectives04.lean`, `...Tree.lean`, `...Reqs.lean`, `...Tiny.lean`,
  `...Command.lean` and `...Examples.lean` is listed here, in file order.
-/

import SvelteRender.Pkg14ElementDirectives04Examples

/-- info: 'SvelteRender.Pkg14ElementDirectives04.isWhitespace_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.isWhitespace_of

/-- info: 'SvelteRender.Pkg14ElementDirectives04.trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.trim_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.cssName_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.cssName_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.cssName_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.cssName_custom

/-- info: 'SvelteRender.Pkg14ElementDirectives04.cssName_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.cssName_case

/-- info: 'SvelteRender.Pkg14ElementDirectives04.toLower_dash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.toLower_dash

/-- info: 'SvelteRender.Pkg14ElementDirectives04.cssName_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.cssName_ordinary

/--
info: 'SvelteRender.Pkg14ElementDirectives04.declarations_styleDecls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.declarations_styleDecls

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lookup_filter_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lookup_filter_ne

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lookup_del' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lookup_del

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lookup_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lookup_put

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lookup_blockOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lookup_blockOf

/-- info: 'SvelteRender.Pkg14ElementDirectives04.winner_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.winner_skip

/-- info: 'SvelteRender.Pkg14ElementDirectives04.beats_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.beats_self

/-- info: 'SvelteRender.Pkg14ElementDirectives04.winner_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.winner_only

/-- info: 'SvelteRender.Pkg14ElementDirectives04.winner_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.winner_filter

/-- info: 'SvelteRender.Pkg14ElementDirectives04.fitAll_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.fitAll_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives04.mem_dirDecls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.mem_dirDecls

/-- info: 'SvelteRender.Pkg14ElementDirectives04.nodup_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.nodup_unique

/-- info: 'SvelteRender.Pkg14ElementDirectives04.winner_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.winner_dir

/-- info: 'SvelteRender.Pkg14ElementDirectives04.winner_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.winner_other

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lookup_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives04.applyDir_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.applyDir_other

/-- info: 'SvelteRender.Pkg14ElementDirectives04.applyDir_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.applyDir_self

/-- info: 'SvelteRender.Pkg14ElementDirectives04.apply_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.apply_other

/-- info: 'SvelteRender.Pkg14ElementDirectives04.apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.apply_self

/-- info: 'SvelteRender.Pkg14ElementDirectives04.keys_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.keys_names

/-- info: 'SvelteRender.Pkg14ElementDirectives04.setStyle_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.setStyle_good

/-- info: 'SvelteRender.Pkg14ElementDirectives04.mount_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.mount_attribute

/-- info: 'SvelteRender.Pkg14ElementDirectives04.bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.bind_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.styleDirs_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.styleDirs_own

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowered_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowered_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.evalDirs_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.evalDirs_keys

/-- info: 'SvelteRender.Pkg14ElementDirectives04.evalDirs_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.evalDirs_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives04.attrStep_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.attrStep_base

/-- info: 'SvelteRender.Pkg14ElementDirectives04.renderValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.renderValue_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.evalWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.evalWith_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.attrStep_styleDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.attrStep_styleDir

/-- info: 'SvelteRender.Pkg14ElementDirectives04.attrStep_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.attrStep_style

/-- info: 'SvelteRender.Pkg14ElementDirectives04.fold_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.fold_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.fold_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.fold_base

/-- info: 'SvelteRender.Pkg14ElementDirectives04.styleIn_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.styleIn_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.checked_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.checked_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives04.startTag_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.startTag_dirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.startTag_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.startTag_keys

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tagKeys_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tagKeys_names

/-- info: 'SvelteRender.Pkg14ElementDirectives04.startTag_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.startTag_names

/-- info: 'SvelteRender.Pkg14ElementDirectives04.apply_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.apply_style

/-- info: 'SvelteRender.Pkg14ElementDirectives04.elStep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.elStep_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.elStep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.elStep_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives04.elStep_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.elStep_now

/-- info: 'SvelteRender.Pkg14ElementDirectives04.Now.was' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.Now.was

/-- info: 'SvelteRender.Pkg14ElementDirectives04.hostsL_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.hostsL_nil

/-- info: 'SvelteRender.Pkg14ElementDirectives04.kept_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.kept_el

/-- info: 'SvelteRender.Pkg14ElementDirectives04.kept_dyn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.kept_dyn

/-- info: 'SvelteRender.Pkg14ElementDirectives04.stepN_hosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.stepN_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives04.stepL_hosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.stepL_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives04.run_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.run_snoc

/-- info: 'SvelteRender.Pkg14ElementDirectives04.run_was' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.run_was

/-- info: 'SvelteRender.Pkg14ElementDirectives04.step_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.step_good

/-- info: 'SvelteRender.Pkg14ElementDirectives04.styleAttribute_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.styleAttribute_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lastStyle_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lastStyle_lowered

/-- info: 'SvelteRender.Pkg14ElementDirectives04.ownItems_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.ownItems_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.startTag_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.startTag_base

/-- info: 'SvelteRender.Pkg14ElementDirectives04.mem_styleDirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.mem_styleDirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.mem_cssNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.mem_cssNames

/-- info: 'SvelteRender.Pkg14ElementDirectives04.dirValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.dirValue_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives04.now_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.now_dir

/-- info: 'SvelteRender.Pkg14ElementDirectives04.now_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.now_other

/-- info: 'SvelteRender.Pkg14ElementDirectives04.host_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.host_tag

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_directive

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_set

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_absent

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_important' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_important

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_text_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_text_value

/--
info: 'SvelteRender.Pkg14ElementDirectives04.style_expression_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_expression_value

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_custom_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_custom_property

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_name_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_name_lower

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_precedence

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_update

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_position

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_order

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_no_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_no_attribute

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_spread

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_svelte_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_svelte_element

/--
info: 'SvelteRender.Pkg14ElementDirectives04.style_svelte_element_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_svelte_element_run

/--
info: 'SvelteRender.Pkg14ElementDirectives04.style_svelte_element_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_svelte_element_none

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_render

/-- info: 'SvelteRender.Pkg14ElementDirectives04.SameLow.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.SameLow.append

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_one

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_error

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_dir

/-- info: 'SvelteRender.Pkg14ElementDirectives04.lowerAttrs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.lowerAttrs_same

/-- info: 'SvelteRender.Pkg14ElementDirectives04.dirValue_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.dirValue_congr

/-- info: 'SvelteRender.Pkg14ElementDirectives04.renderValue_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.renderValue_congr

/-- info: 'SvelteRender.Pkg14ElementDirectives04.SameLow.evalDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.SameLow.evalDirs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.attrStep_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.attrStep_dir

/-- info: 'SvelteRender.Pkg14ElementDirectives04.rel_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.rel_step

/-- info: 'SvelteRender.Pkg14ElementDirectives04.rel_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.rel_bind

/-- info: 'SvelteRender.Pkg14ElementDirectives04.rel_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.rel_same

/-- info: 'SvelteRender.Pkg14ElementDirectives04.SameLow.styleIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.SameLow.styleIn

/-- info: 'SvelteRender.Pkg14ElementDirectives04.SameTag.spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.SameTag.spread

/-- info: 'SvelteRender.Pkg14ElementDirectives04.SameTag.merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.SameTag.merged

/-- info: 'SvelteRender.Pkg14ElementDirectives04.elStep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.elStep_same

/-- info: 'SvelteRender.Pkg14ElementDirectives04.stepN_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.stepN_map

/-- info: 'SvelteRender.Pkg14ElementDirectives04.stepL_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.stepL_map

/-- info: 'SvelteRender.Pkg14ElementDirectives04.run_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.run_map

/-- info: 'SvelteRender.Pkg14ElementDirectives04.rename_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.rename_same

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_name_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_name_case

/-- info: 'SvelteRender.Pkg14ElementDirectives04.longhand_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.longhand_same

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_shorthand

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_shorthand_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_shorthand_step

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_shorthand_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_shorthand_reads

/-- info: 'SvelteRender.Pkg14ElementDirectives04.find_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.find_store

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_shorthand_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_shorthand_store

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_text_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_text_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives04.style_shorthand_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_shorthand_rules

/--
info: 'SvelteRender.Pkg14ElementDirectives04.style_shorthand_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.style_shorthand_reference

/-- info: 'SvelteRender.Pkg14ElementDirectives04.distinct_css_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.distinct_css_names

/-- info: 'SvelteRender.Pkg14ElementDirectives04.partChar_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.partChar_valid

/-- info: 'SvelteRender.Pkg14ElementDirectives04.name_noWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.name_noWs

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tinyLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tinyLaws

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tiny_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tiny_string

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tinyString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tinyString

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tinyText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tinyText

/-- info: 'SvelteRender.Pkg14ElementDirectives04.takeWhile_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.takeWhile_all

/-- info: 'SvelteRender.Pkg14ElementDirectives04.idStart_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.idStart_not

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tokenize_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tokenize_ident

/-- info: 'SvelteRender.Pkg14ElementDirectives04.parse_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.parse_ident

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tinyIdent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tinyIdent

/-- info: 'SvelteRender.Pkg14ElementDirectives04.tagOK_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.tagOK_iff

/-- info: 'SvelteRender.Pkg14ElementDirectives04.outN_hosts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.outN_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives04.outL_hosts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.outL_hosts

/-- info: 'SvelteRender.Pkg14ElementDirectives04.Examples.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.Examples.ok

/-- info: 'SvelteRender.Pkg14ElementDirectives04.Examples.ctxT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.Examples.ctxT_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives04.Examples.runs_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.Examples.runs_

/-- info: 'SvelteRender.Pkg14ElementDirectives04.Examples.small_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives04.Examples.small_ok
