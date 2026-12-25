/-
  Annex D.5 (SvelteStatic): axiom audit of the package 08-async-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg08Async01Tree.lean`, `Pkg08Async01.lean` and `Pkg08Async01Examples.lean` is listed here, in
  file order.
-/

import SvelteStatic.Pkg08Async01Examples

/-- info: 'SvelteStatic.Pkg08Async01.slots_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.slots_children

/-- info: 'SvelteStatic.Pkg08Async01.slot_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.slot_child

/-- info: 'SvelteStatic.Pkg08Async01.At.graft' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.At.graft

/-- info: 'SvelteStatic.Pkg08Async01.At.split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.At.split

/-- info: 'SvelteStatic.Pkg08Async01.mem_occsFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_occsFrom

/-- info: 'SvelteStatic.Pkg08Async01.mem_occs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_occs

/-- info: 'SvelteStatic.Pkg08Async01.isFn_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.isFn_iff

/-- info: 'SvelteStatic.Pkg08Async01.runeArg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.runeArg_iff

/-- info: 'SvelteStatic.Pkg08Async01.propsPattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.propsPattern_iff

/-- info: 'SvelteStatic.Pkg08Async01.isAccessor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.isAccessor_iff

/-- info: 'SvelteStatic.Pkg08Async01.topLevelB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.topLevelB_iff

/-- info: 'SvelteStatic.Pkg08Async01.templateB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.templateB_iff

/-- info: 'SvelteStatic.Pkg08Async01.derivedB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.derivedB_iff

/-- info: 'SvelteStatic.Pkg08Async01.suspB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.suspB_iff

/-- info: 'SvelteStatic.Pkg08Async01.split_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.split_cases

/-- info: 'SvelteStatic.Pkg08Async01.function_nonsuspending' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.function_nonsuspending

/-- info: 'SvelteStatic.Pkg08Async01.derived_by_nonsuspending' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.derived_by_nonsuspending

/-- info: 'SvelteStatic.Pkg08Async01.module_suspending' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.module_suspending

/-- info: 'SvelteStatic.Pkg08Async01.accessor_derived' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.accessor_derived

/-- info: 'SvelteStatic.Pkg08Async01.accessor_suspending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.accessor_suspending

/-- info: 'SvelteStatic.Pkg08Async01.function_expression_nonsuspending' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.function_expression_nonsuspending

/-- info: 'SvelteStatic.Pkg08Async01.nested_function_nonsuspending' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.nested_function_nonsuspending

/-- info: 'SvelteStatic.Pkg08Async01.attrFrags_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.attrFrags_position

/-- info: 'SvelteStatic.Pkg08Async01.nodeFrags_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.nodeFrags_position

/-- info: 'SvelteStatic.Pkg08Async01.frags_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.frags_position

/-- info: 'SvelteStatic.Pkg08Async01.mem_templateExprs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_templateExprs

/-- info: 'SvelteStatic.Pkg08Async01.mem_awaits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_awaits

/-- info: 'SvelteStatic.Pkg08Async01.mem_forAwaits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_forAwaits

/-- info: 'SvelteStatic.Pkg08Async01.mem_illegalSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_illegalSpans

/-- info: 'SvelteStatic.Pkg08Async01.mem_topAwaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_topAwaits

/-- info: 'SvelteStatic.Pkg08Async01.mem_derivedAwaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_derivedAwaits

/-- info: 'SvelteStatic.Pkg08Async01.mem_templateAwaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_templateAwaits

/-- info: 'SvelteStatic.Pkg08Async01.suspending_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.suspending_cases

/-- info: 'SvelteStatic.Pkg08Async01.name_experimental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.name_experimental

/-- info: 'SvelteStatic.Pkg08Async01.name_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.name_legacy

/-- info: 'SvelteStatic.Pkg08Async01.name_illegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.name_illegal

/-- info: 'SvelteStatic.Pkg08Async01.mem_suspendingSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_suspendingSpans

/-- info: 'SvelteStatic.Pkg08Async01.mem_checkAsync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.mem_checkAsync

/-- info: 'SvelteStatic.Pkg08Async01.checkAsync_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.checkAsync_other

/-- info: 'SvelteStatic.Pkg08Async01.checkAsync_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.checkAsync_await

/-- info: 'SvelteStatic.Pkg08Async01.experimental_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.experimental_iff

/-- info: 'SvelteStatic.Pkg08Async01.required_tla' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.required_tla

/-- info: 'SvelteStatic.Pkg08Async01.required_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.required_derived

/-- info: 'SvelteStatic.Pkg08Async01.required_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.required_template

/-- info: 'SvelteStatic.Pkg08Async01.order_option_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.order_option_first

/-- info: 'SvelteStatic.Pkg08Async01.runes_only_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.runes_only_iff

/-- info: 'SvelteStatic.Pkg08Async01.runes_only_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.runes_only_first

/-- info: 'SvelteStatic.Pkg08Async01.illegal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.illegal_iff

/-- info: 'SvelteStatic.Pkg08Async01.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.accepted_iff

/-- info: 'SvelteStatic.Pkg08Async01.nonsuspending_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.nonsuspending_accepted

/-- info: 'SvelteStatic.Pkg08Async01.listed_nonsuspending' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.listed_nonsuspending

/-- info: 'SvelteStatic.Pkg08Async01.listed_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.listed_accepted

/-- info: 'SvelteStatic.Pkg08Async01.asyncOption_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.asyncOption_iff

/-- info: 'SvelteStatic.Pkg08Async01.option_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.option_iff

/-- info: 'SvelteStatic.Pkg08Async01.option_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.option_default

/-- info: 'SvelteStatic.Pkg08Async01.experimental_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.experimental_boolean

/-- info: 'SvelteStatic.Pkg08Async01.option_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.option_boolean

/-- info: 'SvelteStatic.Pkg08Async01.module_option_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.module_option_boolean

/-- info: 'SvelteStatic.Pkg08Async01.moduleRunes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.moduleRunes_iff

/-- info: 'SvelteStatic.Pkg08Async01.declared_not_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.declared_not_rune

/-- info: 'SvelteStatic.Pkg08Async01.module_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.module_iff

/-- info: 'SvelteStatic.Pkg08Async01.module_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.module_other

/-- info: 'SvelteStatic.Pkg08Async01.Examples.on_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.on_true

/-- info: 'SvelteStatic.Pkg08Async01.Examples.on_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.on_false

/-- info: 'SvelteStatic.Pkg08Async01.Examples.mode_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.mode_runes

/-- info: 'SvelteStatic.Pkg08Async01.Examples.mode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.mode_legacy

/-- info: 'SvelteStatic.Pkg08Async01.Examples.stmtA_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.stmtA_src

/-- info: 'SvelteStatic.Pkg08Async01.Examples.at_a' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.at_a

/-- info: 'SvelteStatic.Pkg08Async01.Examples.topLevel_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.topLevel_example

/-- info: 'SvelteStatic.Pkg08Async01.Examples.occs_srcF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg08Async01.Examples.occs_srcF
