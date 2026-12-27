/-
  Annex D.5 (SvelteStatic): axiom audit of the package 00-front-14, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules
  `SvelteStatic/Pkg00Front14*.lean` is listed here, in file order.
-/
import SvelteStatic.Pkg00Front14Examples

/-- info: 'SvelteStatic.Pkg00Front14.validParent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.validParent_iff

/-- info: 'SvelteStatic.Pkg00Front14.isPropsCall_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.isPropsCall_iff

/-- info: 'SvelteStatic.Pkg00Front14.misplaced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.misplaced_iff

/-- info: 'SvelteStatic.Pkg00Front14.mem_modPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.mem_modPlace

/-- info: 'SvelteStatic.Pkg00Front14.place_oneG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.place_oneG

/-- info: 'SvelteStatic.Pkg00Front14.place_callG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.place_callG

/-- info: 'SvelteStatic.Pkg00Front14.place_codesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.place_codesG

/-- info: 'SvelteStatic.Pkg00Front14.runeRef_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.runeRef_iff

/-- info: 'SvelteStatic.Pkg00Front14.mem_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.mem_runeDiags

/-- info: 'SvelteStatic.Pkg00Front14.placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.placement_iff

/-- info: 'SvelteStatic.Pkg00Front14.runeErr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.runeErr_iff

/-- info: 'SvelteStatic.Pkg00Front14.runeDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.runeDiags_code

/-- info: 'SvelteStatic.Pkg00Front14.mem_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.mem_full

/-- info: 'SvelteStatic.Pkg00Front14.mem_classLate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.mem_classLate

/-- info: 'SvelteStatic.Pkg00Front14.classCode_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.classCode_iff

/-- info: 'SvelteStatic.Pkg00Front14.classLate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.classLate_iff

/-- info: 'SvelteStatic.Pkg00Front14.moduleDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.moduleDiags_iff

/-- info: 'SvelteStatic.Pkg00Front14.scopeDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.scopeDiags_code

/-- info: 'SvelteStatic.Pkg00Front14.placeCode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.placeCode_of

/-- info: 'SvelteStatic.Pkg00Front14.runeCode_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.runeCode_error

/-- info: 'SvelteStatic.Pkg00Front14.base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.base_iff

/-- info: 'SvelteStatic.Pkg00Front14.earlyError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.earlyError_iff

/-- info: 'SvelteStatic.Pkg00Front14.no_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.no_errors

/-- info: 'SvelteStatic.Pkg00Front14.wellFormed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.wellFormed_iff

/-- info: 'SvelteStatic.Pkg00Front14.options_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.options_ok

/-- info: 'SvelteStatic.Pkg00Front14.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.accepted_iff

/-- info: 'SvelteStatic.Pkg00Front14.accepted_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.accepted_syntax

/-- info: 'SvelteStatic.Pkg00Front14.rejected_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.rejected_codes

/-- info: 'SvelteStatic.Pkg00Front14.unerasable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.unerasable_iff

/-- info: 'SvelteStatic.Pkg00Front14.erase_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.erase_none

/-- info: 'SvelteStatic.Pkg00Front14.erase_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.erase_some

/-- info: 'SvelteStatic.Pkg00Front14.parser_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.parser_wellFormed

/-- info: 'SvelteStatic.Pkg00Front14.compile_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.compile_accepted

/-- info: 'SvelteStatic.Pkg00Front14.ts_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.ts_accepted

/-- info: 'SvelteStatic.Pkg00Front14.Examples.good_erasable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front14.Examples.good_erasable
