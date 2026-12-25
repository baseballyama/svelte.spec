/-
  Annex D.3 (SvelteStatic): axiom audit of the package 92-annex-c-diagnostics-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg92AnnexCDiagnostics01.lean`, `Pkg92AnnexCDiagnostics01Dynamic.lean` and
  `Pkg92AnnexCDiagnostics01Examples.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg92AnnexCDiagnostics01Examples

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.mem_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.mem_plain

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.has_iff_hasAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.has_iff_hasAttr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.has_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.has_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.hasSpread_false_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.hasSpread_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_false_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_false_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.tag_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.tag_spec

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.interactive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.interactive_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_boolean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_boolean

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_str' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_str

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_null' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_null

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.ariaValue_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.ariaValue_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.ariaValueIs_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.ariaValueIs_unique

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.startsWith_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.startsWith_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.isAria_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.isAria_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.find?_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.find?_key

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.lookup_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.lookup_key

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.ariaAttribute?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.ariaAttribute?_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.isAria_prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.isAria_prefixed

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.supports_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.supports_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.stv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.stv_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.effectiveRole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.effectiveRole_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.implicitRole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.implicitRole_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.countP_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.countP_unique

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sum_map_ite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sum_map_ite

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.oncePerAttribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.oncePerAttribute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.oncePerAttribute_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.oncePerAttribute_rule

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_attributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_attributes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.unknown_aria_attribute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.unknown_aria_attribute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.hidden

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_activedescendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_activedescendant

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.typed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.typed_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.no_tokens' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.no_tokens

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.typeString_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.typeString_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.typeNumber_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.typeNumber_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_string_number' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_string_number

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_boolean

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_idlist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_idlist

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.idlist_accepts_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.idlist_accepts_nonempty

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_integer

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_token

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_tokenlist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_tokenlist

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.tokenlist_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.tokenlist_split

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.tokenlist_leading_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.tokenlist_leading_space

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_tristate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.aria_type_tristate

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.misplaced_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.misplaced_role

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.accesskey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.accesskey

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.misplaced_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.misplaced_scope

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.positive_tabindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.positive_tabindex

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.unsupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.unsupported_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.supports_props_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.supports_props_explicit

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.supports_props_implicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.supports_props_implicit

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_dynamic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.staticValue_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_of_null' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_of_null

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.AttrSim.of_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.AttrSim.of_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.ListSim.of_refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.ListSim.of_refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.NodesSim.of_refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.NodesSim.of_refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.elementSim_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.elementSim_parts

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.attrNames_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.attrNames_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.itemsHave_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.itemsHave_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.any_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.any_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_tag

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_hasSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_hasSpread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_contentEditable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_contentEditable

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_plain

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_handlers

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_has

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_sv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_sv

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_stv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_stv

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_closest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_closest

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_interactivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_interactivity

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_implicitRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_implicitRole

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_effectiveRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_effectiveRole

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_isHidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_isHidden

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_hasDisabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_hasDisabled

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_labelled

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_handles

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_isSemantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_isSemantic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.contentNode_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.contentNode_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.contentNodes_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.contentNodes_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.anyIn_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.anyIn_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.anyDesc_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.anyDesc_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.anyInOpt_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.anyInOpt_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.anyInBranches_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.anyInBranches_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.anyInClause_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.anyInClause_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.figure_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.figure_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.track_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.track_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.childAnc_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.childAnc_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_hasContent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_hasContent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_labelable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_labelable

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_figure

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.sim_track' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.sim_track

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.attrHolds_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.attrHolds_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.tokenHolds_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.tokenHolds_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.attr_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.attr_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.elementHolds_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.elementHolds_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.flatMap_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.flatMap_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.elementWarnings_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.elementWarnings_static

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.elementWarnings_dynamic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.elementWarnings_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.ListSim.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.ListSim.append

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.OccSim.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.OccSim.refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.occNode_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.occNode_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.occNodes_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.occNodes_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.occOpt_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.occOpt_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.occBranches_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.occBranches_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.occClause_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.occClause_sim

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.a11yRaw_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.a11yRaw_static

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.a11yWarnings_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.a11yWarnings_static

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.isEvent_of_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.isEvent_of_name

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_no_value_warning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.dynamic_no_value_warning

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_splitsAsEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_splitsAsEs

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_renderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_renderer

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_invisible

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_unknown

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_hidden

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_activedescendant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_activedescendant

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_values

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_other

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_supports

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_roles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_roles

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.example_dynamic_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.example_dynamic_block

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics01.isDefaultText_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics01.isDefaultText_sim
