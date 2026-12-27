/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the axioms of the theorems that state the requirements.
  Only the axioms of Lean's core library occur (formal/lean/README.md).
-/
import SvelteRender.Pkg10TemplateTags12Examples

/-! ## decl.const-order -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.const_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.const_order

/-- info: 'SvelteRender.Pkg10TemplateTags12.const_order_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.const_order_runes

/-- info: 'SvelteRender.Pkg10TemplateTags12.const_order_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.const_order_legacy

/-- info: 'SvelteRender.Pkg10TemplateTags12.legacy_keeps_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.legacy_keeps_tags

/-- info: 'SvelteRender.Pkg10TemplateTags12.reads_preceding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.reads_preceding

/-- info: 'SvelteRender.Pkg10TemplateTags12.legacyOrder_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.legacyOrder_sound

/-- info: 'SvelteRender.Pkg10TemplateTags12.legacyOrder_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.legacyOrder_total

/-- info: 'SvelteRender.Pkg10TemplateTags12.vis_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.vis_refs

/-- info: 'SvelteRender.Pkg10TemplateTags12.vis_decl_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.vis_decl_order

/-! ## decl.evaluate-once -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.evaluate_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.evaluate_once

/-- info: 'SvelteRender.Pkg10TemplateTags12.evaluated_at_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.evaluated_at_creation

/-- info: 'SvelteRender.Pkg10TemplateTags12.plain_keeps_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.plain_keeps_value

/-- info: 'SvelteRender.Pkg10TemplateTags12.instance_kept_or_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.instance_kept_or_new

/-! ## decl.before-use -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.before_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.before_use

/-- info: 'SvelteRender.Pkg10TemplateTags12.nodes_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.nodes_use

/-- info: 'SvelteRender.Pkg10TemplateTags12.nested_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.nested_use

/-! ## decl.let-plain -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.let_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.let_plain

/-- info: 'SvelteRender.Pkg10TemplateTags12.let_plain_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.let_plain_value

/-! ## decl.state -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.state_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.state_shown

/-- info: 'SvelteRender.Pkg10TemplateTags12.state_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.state_assigned

/-- info: 'SvelteRender.Pkg10TemplateTags12.state_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.state_own

/-! ## decl.derived -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.derived_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.derived_shown

/-- info: 'SvelteRender.Pkg10TemplateTags12.derived_shown_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.derived_shown_unique

/-- info: 'SvelteRender.Pkg10TemplateTags12.derived_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.derived_read

/-- info: 'SvelteRender.Pkg10TemplateTags12.now_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.now_unique

/-- info: 'SvelteRender.Pkg10TemplateTags12.gives_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.gives_unique

/-! ## decl.destructuring -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.destructuring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.destructuring

/-- info: 'SvelteRender.Pkg10TemplateTags12.destructuring_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.destructuring_derived

/-- info: 'SvelteRender.Pkg10TemplateTags12.prog_destructures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.prog_destructures

/-! ## decl.tdz -/

/-- info: 'SvelteRender.Pkg10TemplateTags12.tdz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.tdz

/-- info: 'SvelteRender.Pkg10TemplateTags12.tdz_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.tdz_later

/-- info: 'SvelteRender.Pkg10TemplateTags12.tdz_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.tdz_derived

/-- info: 'SvelteRender.Pkg10TemplateTags12.tdz_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.tdz_through

/-- info: 'SvelteRender.Pkg10TemplateTags12.no_tdz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg10TemplateTags12.no_tdz
