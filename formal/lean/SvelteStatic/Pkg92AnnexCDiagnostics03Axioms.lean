/-
  Annex D.3 (SvelteStatic): axiom audit of the package 92-annex-c-diagnostics-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg92AnnexCDiagnostics03.lean`, `Pkg92AnnexCDiagnostics03View.lean`,
  `Pkg92AnnexCDiagnostics03Names.lean`, `Pkg92AnnexCDiagnostics03Examples.lean` and
  `Pkg92AnnexCDiagnostics03Component.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg92AnnexCDiagnostics03Examples
import SvelteStatic.Pkg92AnnexCDiagnostics03Component

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.elementRule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.elementRule_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.emittedFor_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.emittedFor_rules

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.mouseover_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.mouseover_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.mouseout_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.mouseout_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.mouse_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.mouse_events

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.mouseover_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.mouseover_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.mouseout_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.mouseout_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.mouse_events_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.mouse_events_both

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.sv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.sv_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.nullOrEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.nullOrEmpty_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.linkAttr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.linkAttr_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.invalidAttribute_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.invalidAttribute_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missingHref_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missingHref_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missingInputImage_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missingInputImage_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missingRequired_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missingRequired_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.imgRedundantAlt_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.imgRedundantAlt_holds

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.invalid_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.invalid_attribute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missing_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missing_attribute

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missing_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missing_disjoint

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missing_href_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missing_href_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missing_input_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missing_input_image_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missing_required_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missing_required_iff

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.nullOrEmpty_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.nullOrEmpty_forms

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.img_redundant_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.img_redundant_alt

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.distracting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.distracting

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.invalid_attribute_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.invalid_attribute_es

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.img_redundant_alt_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.img_redundant_alt_es

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.TagView.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.TagView.refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.NodesView.of_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.NodesView.of_refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.nodeView_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.nodeView_parts

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.mem

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.contains

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.beq

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.lookup_none

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.NameView.lookup

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.has_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.has_isSome

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.itemsHave_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.itemsHave_plain

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.TagView.itemsHave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.TagView.itemsHave

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.attrNames_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.attrNames_shadow

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.TagView.shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.TagView.shadow

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.enclosing_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.enclosing_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.closestGo_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.closestGo_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.ListSim.ancView_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.ListSim.ancView_refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.contentNode_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.contentNode_refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.contentNodes_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.contentNodes_refl

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.contentNode_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.contentNode_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.contentNodes_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.contentNodes_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.anyIn_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.anyIn_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.anyDesc_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.anyDesc_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.anyInOpt_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.anyInOpt_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.anyInBranches_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.anyInBranches_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.anyInClause_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.anyInClause_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.figure_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.figure_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.track_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.track_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_attr

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_has

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_sv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_sv

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_stv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_stv

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_dynamic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_tag

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_hasSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_hasSpread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_editable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_editable

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_handler

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_handles

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_closest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_closest

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_interactivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_interactivity

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_implicitRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_implicitRole

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_effectiveRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_effectiveRole

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_isHidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_isHidden

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_hasDisabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_hasDisabled

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_labelled

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_isSemantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_isSemantic

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_hasContent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_hasContent

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_labelable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_labelable

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_figure

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.view_track' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.view_track

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.attrHolds_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.attrHolds_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.tokenHolds_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.tokenHolds_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.elementHolds_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.elementHolds_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.countP_tagged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.countP_tagged

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.map_zipIdx_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.map_zipIdx_fst

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.warnings_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.warnings_count

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.ownCount_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.ownCount_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.elementWarnings_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.elementWarnings_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.isEvent_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.isEvent_starts

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.tagView_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.tagView_insert

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.elemView_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.elemView_tag

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.exact_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.exact_name

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.upper_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.upper_unread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.img_exact_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.img_exact_alt

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.supports_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.supports_exact

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.handler_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.handler_names

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.handler_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.handler_unread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.unread_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.unread_handlers

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.capture_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.capture_unread

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.on_directive_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.on_directive_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_rename

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.not_tag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.not_tag

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_no_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_no_entry

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_no_warning

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.unlisted_accepted

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.prototype_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.prototype_unlisted

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_mouse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_mouse

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_mouse_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_mouse_both

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_invalid

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_missing_href' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_missing_href

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_forms

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_missing

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_img' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_img

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_matchesAsEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_matchesAsEs

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_regexps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_regexps

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_exact

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_handlers

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_unlisted

/-! Pkg92AnnexCDiagnostics03Component.lean -/

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.isChecked_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.isChecked_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occNode_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occNode_anc

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occNodes_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occNodes_anc

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occOpt_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occOpt_anc

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occBranches_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occBranches_anc

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occClause_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occClause_anc

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occNode_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occNode_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occNodes_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occNodes_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occOpt_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occOpt_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occBranches_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occBranches_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.occClause_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.occClause_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.component_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.component_checked

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.a11yWarnings_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.a11yWarnings_codes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.component_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.component_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.element_code_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.element_code_view

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.component_element_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.component_element_codes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.element_codes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.element_codes

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.missing_required_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.missing_required_rows

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.interactive_handler_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.interactive_handler_names

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.noninteractive_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.noninteractive_tags

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_component_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_component_same

/-- info: 'SvelteStatic.Pkg92AnnexCDiagnostics03.example_component_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg92AnnexCDiagnostics03.example_component_names
