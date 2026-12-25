/-
  The axioms that the theorems of package 10-template-tags-04 (SvelteRender) depend on, checked when the
  library is built (formal/lean/README.md).
-/
import SvelteRender.Pkg10TemplateTags04
import SvelteRender.Pkg10TemplateTags04Command
import SvelteRender.Pkg10TemplateTags04Examples

/-- info: 'SvelteRender.Pkg10TemplateTags04.filterMap_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.filterMap_lookup
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_pure
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_bind
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_throw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_throw
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_lift' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_lift
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_alloc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_alloc
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_register' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_register
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_forIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_forIn
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_foldrM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_foldrM
/-- info: 'SvelteRender.Pkg10TemplateTags04.keeps_filterMapM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.keeps_filterMapM
/-- info: 'SvelteRender.Pkg10TemplateTags04.lower_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.lower_keeps
/-- info: 'SvelteRender.Pkg10TemplateTags04.decls_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.decls_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags04.forIn_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.forIn_keys
/-- info: 'SvelteRender.Pkg10TemplateTags04.lookup_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.lookup_isSome
/-- info: 'SvelteRender.Pkg10TemplateTags04.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.lookup_mem
/-- info: 'SvelteRender.Pkg10TemplateTags04.table_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.table_lookup
/-- info: 'SvelteRender.Pkg10TemplateTags04.snippetBinds_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.snippetBinds_append
/-- info: 'SvelteRender.Pkg10TemplateTags04.lookup_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.lookup_append
/-- info: 'SvelteRender.Pkg10TemplateTags04.lookup_append_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.lookup_append_none
/-- info: 'SvelteRender.Pkg10TemplateTags04.snippetBinds_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.snippetBinds_lookup
/-- info: 'SvelteRender.Pkg10TemplateTags04.groupBinds_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.groupBinds_lookup
/-- info: 'SvelteRender.Pkg10TemplateTags04.root_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.root_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags04.render_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.render_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags04.export_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.export_rendered
/-- info: 'SvelteRender.Pkg10TemplateTags04.Examples.lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags04.Examples.lowered
