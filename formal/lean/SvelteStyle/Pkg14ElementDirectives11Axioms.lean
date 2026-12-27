/-
  Annex D.8 (SvelteStyle), work package 14-element-directives-11: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg14ElementDirectives11Examples

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.class_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.class_other

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.provided_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.provided_ok

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.provided_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.provided_simple

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.might_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.might_all

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.might_provided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.might_provided

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.before_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.before_reach

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.At.applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.At.applies

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.applies_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.applies_at

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.At.provided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.At.provided

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.scoped_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.scoped_place

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.provided_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.provided_not_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.class_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.class_not_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.style_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.style_not_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.alone_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.alone_not_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.used_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.used_app

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.simples_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.simples_go

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.collect_used' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.collect_used

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.simples_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.simples_argument

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.marks_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.marks_bwd

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.marks_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.marks_here

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.marks_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.marks_at

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.after_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.after_reach

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Fwd.applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Fwd.applies

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.might_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.might_add

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.At.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.At.add

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Fwd.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Fwd.add

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Sat.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Sat.simple

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Sat.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Sat.ok

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.satisfied_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.satisfied_not_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Down.marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Down.marks

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.argRes_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.argRes_marks

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Walk.marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Walk.marks

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.argument_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.argument_not_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Linked.after' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Linked.after

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.rootHas_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.rootHas_comb

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.linked_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.linked_truncate

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.linked_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.linked_matching

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.At.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.At.mem

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.forward_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.forward_mem

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.class_not_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.class_not_glob

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.other_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.other_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.only_others_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.only_others_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.truncate_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.truncate_one

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.might_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.might_eta

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.compared

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.keeps_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.keeps_not

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.not_glob_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.not_glob_of

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Never.scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Never.scoped

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Never.not_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Never.not_glob

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Never.no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Never.no

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.never_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.never_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.never_nested_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.never_nested_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.never_argument_reported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.never_argument_reported

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.elements_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.elements_comp

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.at_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.at_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.env_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.env_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.distinct_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.distinct_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.rule_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.rule_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.class_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.class_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.other_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.other_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.isEnv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.isEnv

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.argument_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.argument_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.elements_comp2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.elements_comp2

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.hasEnv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.hasEnv

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.has_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.has_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.has_other_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.has_other_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.nestEnv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.nestEnv

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.nestRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.nestRule

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.nest_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.nest_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.nest_other_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.nest_other_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.is_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.is_example

/-- info: 'SvelteStyle.Pkg14ElementDirectives11.Examples.argument_other_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg14ElementDirectives11.Examples.argument_other_example
