/-
  Annex D.6 (SvelteRender): axiom audit of the package 00-front-14, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules
  `SvelteRender/Pkg00Front14*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg00Front14Examples

/-- info: 'SvelteRender.Pkg00Front14.now_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.now_plus

/-- info: 'SvelteRender.Pkg00Front14.now_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.now_same

/-- info: 'SvelteRender.Pkg00Front14.owns_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.owns_name

/-- info: 'SvelteRender.Pkg00Front14.lowerE_evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.lowerE_evals

/-- info: 'SvelteRender.Pkg00Front14.evals_lowerE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.evals_lowerE

/-- info: 'SvelteRender.Pkg00Front14.Evals.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.Evals.unique

/-- info: 'SvelteRender.Pkg00Front14.EvalsTs.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.EvalsTs.kept

/-- info: 'SvelteRender.Pkg00Front14.erase_evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.erase_evals

/-- info: 'SvelteRender.Pkg00Front14.now_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.now_src

/-- info: 'SvelteRender.Pkg00Front14.builds_of_lowerE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.builds_of_lowerE

/-- info: 'SvelteRender.Pkg00Front14.lowerI_builds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.lowerI_builds

/-- info: 'SvelteRender.Pkg00Front14.lowerIL_builds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.lowerIL_builds

/-- info: 'SvelteRender.Pkg00Front14.initOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.initOf_iff

/-- info: 'SvelteRender.Pkg00Front14.lowerDeclarator_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.lowerDeclarator_creates

/-- info: 'SvelteRender.Pkg00Front14.store_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.store_put

/-- info: 'SvelteRender.Pkg00Front14.declared_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.declared_value

/-- info: 'SvelteRender.Pkg00Front14.derived_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.derived_value

/-- info: 'SvelteRender.Pkg00Front14.bnd_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.bnd_own

/-- info: 'SvelteRender.Pkg00Front14.assigned_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.assigned_value

/-- info: 'SvelteRender.Pkg00Front14.added_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.added_value

/-- info: 'SvelteRender.Pkg00Front14.logged_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.logged_value

/-- info: 'SvelteRender.Pkg00Front14.rootEffect_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.rootEffect_lower

/-- info: 'SvelteRender.Pkg00Front14.effect_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.effect_value

/-- info: 'SvelteRender.Pkg00Front14.declarator_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.declarator_names

/-- info: 'SvelteRender.Pkg00Front14.declarators_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.declarators_names

/-- info: 'SvelteRender.Pkg00Front14.decl_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.decl_names

/-- info: 'SvelteRender.Pkg00Front14.exported_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.exported_names

/-- info: 'SvelteRender.Pkg00Front14.import_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.import_local

/-- info: 'SvelteRender.Pkg00Front14.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.compile_spec

/-- info: 'SvelteRender.Pkg00Front14.compileFiles_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.compileFiles_ok

/-- info: 'SvelteRender.Pkg00Front14.compileFiles_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.compileFiles_rejected

/-- info: 'SvelteRender.Pkg00Front14.programOf_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.programOf_items

/-- info: 'SvelteRender.Pkg00Front14.runs_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.runs_once

/-- info: 'SvelteRender.Pkg00Front14.linked_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_item

/-- info: 'SvelteRender.Pkg00Front14.linked_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_unique

/-- info: 'SvelteRender.Pkg00Front14.boundE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.boundE_spec

/-- info: 'SvelteRender.Pkg00Front14.boundI_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.boundI_spec

/-- info: 'SvelteRender.Pkg00Front14.boundL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.boundL_spec

/-- info: 'SvelteRender.Pkg00Front14.linked_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_decl

/-- info: 'SvelteRender.Pkg00Front14.linked_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_set

/-- info: 'SvelteRender.Pkg00Front14.linked_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_record

/-- info: 'SvelteRender.Pkg00Front14.direct_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.direct_mem

/-- info: 'SvelteRender.Pkg00Front14.joinStar_found' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.joinStar_found

/-- info: 'SvelteRender.Pkg00Front14.foldl_found' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.foldl_found

/-- info: 'SvelteRender.Pkg00Front14.linked_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_resolve

/-- info: 'SvelteRender.Pkg00Front14.read_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.read_plain

/-- info: 'SvelteRender.Pkg00Front14.linked_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_reads

/-- info: 'SvelteRender.Pkg00Front14.linked_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.linked_derived

/-- info: 'SvelteRender.Pkg00Front14.programOf_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.programOf_comp

/-- info: 'SvelteRender.Pkg00Front14.compiled_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front14.compiled_derived
