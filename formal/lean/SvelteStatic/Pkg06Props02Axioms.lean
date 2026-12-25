/-
  Annex D (sec-annex-d-static), package 06-props-02: the axioms used by every theorem of the argument,
  spread and duplicate errors of the runes of chapter 06 (`Pkg06Props02*.lean`). `#guard_msgs` makes
  the build fail if a proof depends on another axiom: only `propext`, `Quot.sound` and
  `Classical.choice` of the Lean core library are allowed.
-/
import SvelteStatic.Pkg06Props02Command

/-! ## `Pkg06Props02Thm.lean` -/

/-- info: 'SvelteStatic.Pkg06Props02.calleeOf06_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.calleeOf06_iff

/-- info: 'SvelteStatic.Pkg06Props02.of_runeCall' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.of_runeCall

/-- info: 'SvelteStatic.Pkg06Props02.mem_callsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.mem_callsOf

/-- info: 'SvelteStatic.Pkg06Props02.mem_argDiags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.mem_argDiags

/-- info: 'SvelteStatic.Pkg06Props02.callee06_rune' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.callee06_rune

/-- info: 'SvelteStatic.Pkg06Props02.Call06.mem_spans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.Call06.mem_spans

/-- info: 'SvelteStatic.Pkg06Props02.ident_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.ident_at

/-- info: 'SvelteStatic.Pkg06Props02.ident_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.ident_unique

/-- info: 'SvelteStatic.Pkg06Props02.call06_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.call06_unique

/-- info: 'SvelteStatic.Pkg06Props02.with_of_inner' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.with_of_inner

/-- info: 'SvelteStatic.Pkg06Props02.inner_of_with' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inner_of_with

/-- info: 'SvelteStatic.Pkg06Props02.attach_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.attach_flatMap

/-- info: 'SvelteStatic.Pkg06Props02.occ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.occ_eq

/-- info: 'SvelteStatic.Pkg06Props02.occ_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.occ_ident

/-- info: 'SvelteStatic.Pkg06Props02.zip_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.zip_sub

/-- info: 'SvelteStatic.Pkg06Props02.calls_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.calls_sub

/-- info: 'SvelteStatic.Pkg06Props02.callsOf_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.callsOf_nodup

/-- info: 'SvelteStatic.Pkg06Props02.mem_drop_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.mem_drop_one

/-- info: 'SvelteStatic.Pkg06Props02.mem_dupDiags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.mem_dupDiags

/-- info: 'SvelteStatic.Pkg06Props02.pair_sublist' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.pair_sublist

/-- info: 'SvelteStatic.Pkg06Props02.Before.calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.Before.calls

/-- info: 'SvelteStatic.Pkg06Props02.Before.ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.Before.ne

/-- info: 'SvelteStatic.Pkg06Props02.argCodes_isArg' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.argCodes_isArg

/-- info: 'SvelteStatic.Pkg06Props02.ofBase_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.ofBase_mem

/-- info: 'SvelteStatic.Pkg06Props02.mem_filter_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.mem_filter_app

/-- info: 'SvelteStatic.Pkg06Props02.not_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.not_dup

/-- info: 'SvelteStatic.Pkg06Props02.not_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.not_arg

/-- info: 'SvelteStatic.Pkg06Props02.filtered_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.filtered_checked

/-- info: 'SvelteStatic.Pkg06Props02.component_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.component_checked

/-- info: 'SvelteStatic.Pkg06Props02.module_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.module_checked

/-- info: 'SvelteStatic.Pkg06Props02.checkCalls_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.checkCalls_other

/-! ## `Pkg06Props02Reqs.lean` -/

/-- info: 'SvelteStatic.Pkg06Props02.hasSpread_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.hasSpread_iff

/-- info: 'SvelteStatic.Pkg06Props02.not_spread_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.not_spread_iff

/-- info: 'SvelteStatic.Pkg06Props02.code_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.code_error

/-- info: 'SvelteStatic.Pkg06Props02.spread_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.spread_mem

/-- info: 'SvelteStatic.Pkg06Props02.first_spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.first_spread

/-- info: 'SvelteStatic.Pkg06Props02.none_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.none_mem

/-- info: 'SvelteStatic.Pkg06Props02.atMostOne_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.atMostOne_mem

/-- info: 'SvelteStatic.Pkg06Props02.inspect_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspect_mem

/-- info: 'SvelteStatic.Pkg06Props02.with_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.with_mem

/-- info: 'SvelteStatic.Pkg06Props02.with_no_arguments' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.with_no_arguments

/-- info: 'SvelteStatic.Pkg06Props02.call_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.call_codes

/-- info: 'SvelteStatic.Pkg06Props02.inspect_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspect_codes

/-- info: 'SvelteStatic.Pkg06Props02.placement_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.placement_codes

/-- info: 'SvelteStatic.Pkg06Props02.spread_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.spread_iff

/-- info: 'SvelteStatic.Pkg06Props02.noArgs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.noArgs_iff

/-- info: 'SvelteStatic.Pkg06Props02.atMostOne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.atMostOne_iff

/-- info: 'SvelteStatic.Pkg06Props02.spread_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.spread_only

/-- info: 'SvelteStatic.Pkg06Props02.host_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.host_all

/-- info: 'SvelteStatic.Pkg06Props02.inspect_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspect_all

/-- info: 'SvelteStatic.Pkg06Props02.with_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.with_all

/-- info: 'SvelteStatic.Pkg06Props02.props_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.props_arguments

/-- info: 'SvelteStatic.Pkg06Props02.props_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.props_spread

/-- info: 'SvelteStatic.Pkg06Props02.propsId_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.propsId_arguments

/-- info: 'SvelteStatic.Pkg06Props02.bindable_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.bindable_arguments

/-- info: 'SvelteStatic.Pkg06Props02.host_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.host_arguments

/-- info: 'SvelteStatic.Pkg06Props02.trace_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.trace_arguments

/-- info: 'SvelteStatic.Pkg06Props02.inspect_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspect_arguments

/-- info: 'SvelteStatic.Pkg06Props02.inspectWith_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspectWith_arguments

/-- info: 'SvelteStatic.Pkg06Props02.spread_precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.spread_precedence

/-- info: 'SvelteStatic.Pkg06Props02.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.duplicate_iff

/-- info: 'SvelteStatic.Pkg06Props02.duplicate_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.duplicate_call

/-- info: 'SvelteStatic.Pkg06Props02.duplicate_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.duplicate_reported

/-- info: 'SvelteStatic.Pkg06Props02.duplicate_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.duplicate_component

/-- info: 'SvelteStatic.Pkg06Props02.no_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.no_duplicate

/-- info: 'SvelteStatic.Pkg06Props02.props_arguments_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.props_arguments_module

/-- info: 'SvelteStatic.Pkg06Props02.atMostOne_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.atMostOne_module

/-- info: 'SvelteStatic.Pkg06Props02.host_arguments_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.host_arguments_module

/-- info: 'SvelteStatic.Pkg06Props02.inspect_arguments_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspect_arguments_module

/-- info: 'SvelteStatic.Pkg06Props02.inspectWith_arguments_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.inspectWith_arguments_module

/-- info: 'SvelteStatic.Pkg06Props02.spread_precedence_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.spread_precedence_module

/-! ## `Pkg06Props02Refs.lean`, and the filter of `checkPlaced` -/

/-- info: 'SvelteStatic.Pkg06Props02.checkPlaced_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.checkPlaced_alias

/-- info: 'SvelteStatic.Pkg06Props02.checkModulePlaced_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.checkModulePlaced_alias

/-- info: 'SvelteStatic.Pkg06Props02.walk_records_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.walk_records_ident

/-- info: 'SvelteStatic.Pkg06Props02.analyze_records06' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.analyze_records06

/-- info: 'SvelteStatic.Pkg06Props02.chainOf_inner' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.chainOf_inner

/-- info: 'SvelteStatic.Pkg06Props02.moduleCall06_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.moduleCall06_iff

/-- info: 'SvelteStatic.Pkg06Props02.componentCall06' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.componentCall06

/-- info: 'SvelteStatic.Pkg06Props02.call06_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props02.call06_unbound
