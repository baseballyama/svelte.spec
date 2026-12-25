/-
  The axioms of the theorems of work package 14-element-directives-02 (formal/lean/README.md,
  sec-annex-d-lean-checking). Each `#guard_msgs` fails the build if a theorem depends on anything
  but the three axioms of Lean's core library.
-/
import SvelteStatic.Pkg14ElementDirectives02
import SvelteStatic.Pkg14ElementDirectives02Accept
import SvelteStatic.Pkg14ElementDirectives02Source
import SvelteStatic.Pkg14ElementDirectives02Nested
import SvelteStatic.Pkg14ElementDirectives02Quoted

/-- info: 'SvelteStatic.Pkg14ElementDirectives02.ItemError.severity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.ItemError.severity
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.filterMap_skip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.filterMap_skip
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.findSome_skip' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.findSome_skip
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.any_skip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.any_skip
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.mem_filterMap_ins' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.mem_filterMap_ins
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.mem_flatMap_ins' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.mem_flatMap_ins
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.flatMap_dirs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.flatMap_dirs
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.filter_dirs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.filter_dirs
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.any_dirs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.any_dirs
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.kind_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.kind_eq
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.legacy_same' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.legacy_same
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.directiveDiags_ins' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.directiveDiags_ins
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.itemError_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.itemError_iff
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.adds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.adds
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.adds_all' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.adds_all
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.site_frag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.site_frag
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.site_ref' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.site_ref
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.content_nil' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.content_nil
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.site_quiet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.site_quiet
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.site_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.site_diag
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.duplicate_error' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.duplicate_error
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.bare_hosts' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.bare_hosts
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.items_accepted' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.items_accepted
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.fine_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.fine_iff
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.source_accepted' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.source_accepted
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.isItem_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.isItem_iff
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.adds_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.adds_every
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.item_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.item_reported
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.code_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.code_of
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.fragment_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.fragment_error
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.wide_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.wide_error
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.template_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.template_error
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.error_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.error_sources
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.nested_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.nested_accepted
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.sameExpression_quoted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.sameExpression_quoted
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.SameExpression.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.SameExpression.symm
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.error_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.error_swap
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.quoted_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.quoted_rules
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.valueExprs_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.valueExprs_eq
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.quoted_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.quoted_reads
/-- info: 'SvelteStatic.Pkg14ElementDirectives02.quoted_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg14ElementDirectives02.quoted_accepted
