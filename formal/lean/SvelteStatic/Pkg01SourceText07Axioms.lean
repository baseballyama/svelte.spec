/-
  Annex D.3 (SvelteStatic), work package 01-source-text-07: the axioms that the theorems of the package depend on. The
  build fails if a theorem depends on anything other than `propext`, `Classical.choice` and `Quot.sound`.
  Every theorem of the modules is listed, in file order.
-/
import SvelteStatic.Pkg01SourceText07Examples

/-- info: 'SvelteStatic.Pkg01SourceText07.script_not_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.script_not_component

/-- info: 'SvelteStatic.Pkg01SourceText07.nested_script_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.nested_script_element

/-- info: 'SvelteStatic.Pkg01SourceText07.scripts_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.scripts_outside

/-- info: 'SvelteStatic.Pkg01SourceText07.nested_script_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.nested_script_accepted

/-- info: 'SvelteStatic.Pkg01SourceText07.case_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.case_script

/-- info: 'SvelteStatic.Pkg01SourceText07.listed_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.listed_script

/-- info: 'SvelteStatic.Pkg01SourceText07.no_script_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.no_script_end

/-- info: 'SvelteStatic.Pkg01SourceText07.nested_script_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.nested_script_kept

/-- info: 'SvelteStatic.Pkg01SourceText07.mismatched_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.mismatched_context

/-- info: 'SvelteStatic.Pkg01SourceText07.instance_specifier_not_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.instance_specifier_not_undefined

/-- info: 'SvelteStatic.Pkg01SourceText07.instance_name_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.instance_name_resolved

/-- info: 'SvelteStatic.Pkg01SourceText07.instance_name_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText07.instance_name_binding
