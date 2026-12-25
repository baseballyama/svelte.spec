/-
  The axioms that the theorems of package 10-template-tags-04 (SvelteStatic) depend on, checked when the
  library is built (formal/lean/README.md).
-/
import SvelteStatic.Pkg10TemplateTags04Scope
import SvelteStatic.Pkg10TemplateTags04Exports
import SvelteStatic.Pkg10TemplateTags04Command
import SvelteStatic.Pkg10TemplateTags04Examples

/-- info: 'SvelteStatic.Pkg10TemplateTags04.nodeIn_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.nodeIn_trans
/-- info: 'SvelteStatic.Pkg10TemplateTags04.in_body' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.in_body
/-- info: 'SvelteStatic.Pkg10TemplateTags04.const_tag_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.const_tag_constant
/-- info: 'SvelteStatic.Pkg10TemplateTags04.const_declaration_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.const_declaration_binding
/-- info: 'SvelteStatic.Pkg10TemplateTags04.snippet_parameter_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.snippet_parameter_assigned
/-- info: 'SvelteStatic.Pkg10TemplateTags04.snippet_parameter_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.snippet_parameter_only
/-- info: 'SvelteStatic.Pkg10TemplateTags04.own_declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.own_declarations
/-- info: 'SvelteStatic.Pkg10TemplateTags04.later_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.later_declaration
/-- info: 'SvelteStatic.Pkg10TemplateTags04.same_name_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.same_name_duplicate
/-- info: 'SvelteStatic.Pkg10TemplateTags04.parameter_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.parameter_duplicate
/-- info: 'SvelteStatic.Pkg10TemplateTags04.name_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.name_duplicate
/-- info: 'SvelteStatic.Pkg10TemplateTags04.namespace_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.namespace_duplicate
/-- info: 'SvelteStatic.Pkg10TemplateTags04.parameter_names_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.parameter_names_duplicate
/-- info: 'SvelteStatic.Pkg10TemplateTags04.own_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.own_nodup
/-- info: 'SvelteStatic.Pkg10TemplateTags04.split_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.split_unique
/-- info: 'SvelteStatic.Pkg10TemplateTags04.duplicate_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.duplicate_at_iff
/-- info: 'SvelteStatic.Pkg10TemplateTags04.snippet_scope_duplicate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.snippet_scope_duplicate_iff
/-- info: 'SvelteStatic.Pkg10TemplateTags04.snippet_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.snippet_duplicate_iff
/-- info: 'SvelteStatic.Pkg10TemplateTags04.head_not_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.head_not_declares
/-- info: 'SvelteStatic.Pkg10TemplateTags04.scope_in_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.scope_in_chain
/-- info: 'SvelteStatic.Pkg10TemplateTags04.visible_only_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.visible_only_inside
/-- info: 'SvelteStatic.Pkg10TemplateTags04.innermost_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.innermost_resolve
/-- info: 'SvelteStatic.Pkg10TemplateTags04.outside_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.outside_outer
/-- info: 'SvelteStatic.Pkg10TemplateTags04.parent_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.parent_outside
/-- info: 'SvelteStatic.Pkg10TemplateTags04.content_not_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.content_not_key
/-- info: 'SvelteStatic.Pkg10TemplateTags04.content_visibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.content_visibility
/-- info: 'SvelteStatic.Pkg10TemplateTags04.declaration_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.declaration_scope
/-- info: 'SvelteStatic.Pkg10TemplateTags04.snippet_not_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.snippet_not_outside
/-- info: 'SvelteStatic.Pkg10TemplateTags04.snippet_prop_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.snippet_prop_scope
/-- info: 'SvelteStatic.Pkg10TemplateTags04.unique_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.unique_snippet
/-- info: 'SvelteStatic.Pkg10TemplateTags04.not_exportable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.not_exportable
/-- info: 'SvelteStatic.Pkg10TemplateTags04.export_invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.export_invalid_iff
/-- info: 'SvelteStatic.Pkg10TemplateTags04.export_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.export_valid
/-- info: 'SvelteStatic.Pkg10TemplateTags04.moduleSnippet_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.moduleSnippet_lookup
/-- info: 'SvelteStatic.Pkg10TemplateTags04.module_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.module_visible
/-- info: 'SvelteStatic.Pkg10TemplateTags04.mem_moduleSpecifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.mem_moduleSpecifiers
/-- info: 'SvelteStatic.Pkg10TemplateTags04.specifier_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.specifier_unique
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.acc
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.dist
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.in_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.in_div
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.in_foo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.in_foo
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.no_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.no_prefix
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.dup_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.dup_dist
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.xacc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.xacc
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.xspec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.xspec
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.bad_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.bad_acc
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.s_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.s_bad
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.runA
/-- info: 'SvelteStatic.Pkg10TemplateTags04.Examples.nameK' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg10TemplateTags04.Examples.nameK
