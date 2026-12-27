/-
  Annex D.5 (SvelteStatic): axiom audit of the package 01-source-text-11, in the form of
  sec-annex-d-lean-checking. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
-/
import SvelteStatic.Pkg01SourceText11

/-- info: 'SvelteStatic.Pkg01SourceText11.startsWith_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.startsWith_iff

/-- info: 'SvelteStatic.Pkg01SourceText11.relative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.relative_iff

/-- info: 'SvelteStatic.Pkg01SourceText11.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.accepts_iff

/-- info: 'SvelteStatic.Pkg01SourceText11.isDefined_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.isDefined_iff

/-- info: 'SvelteStatic.Pkg01SourceText11.validateFlat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validateFlat_spec

/-- info: 'SvelteStatic.Pkg01SourceText11.checkValue_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.checkValue_spec

/-- info: 'SvelteStatic.Pkg01SourceText11.foldlM_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.foldlM_spec

/-- info: 'SvelteStatic.Pkg01SourceText11.rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.rows_spec

/-- info: 'SvelteStatic.Pkg01SourceText11.unknown_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.unknown_iff

/-- info: 'SvelteStatic.Pkg01SourceText11.fault_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.fault_of_row

/-- info: 'SvelteStatic.Pkg01SourceText11.fault_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.fault_cases

/-- info: 'SvelteStatic.Pkg01SourceText11.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validate_spec

/-- info: 'SvelteStatic.Pkg01SourceText11.validate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validate_error

/-- info: 'SvelteStatic.Pkg01SourceText11.validate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validate_ok

/-- info: 'SvelteStatic.Pkg01SourceText11.validate_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validate_ok_iff

/-- info: 'SvelteStatic.Pkg01SourceText11.validateModule_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validateModule_spec

/-- info: 'SvelteStatic.Pkg01SourceText11.validateModule_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validateModule_error

/-- info: 'SvelteStatic.Pkg01SourceText11.validateModule_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText11.validateModule_ok_iff
