/-
  Annex D.5 (SvelteStatic): axiom audit of the package 00-front-08, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import SvelteStatic.Pkg00Front08Examples

/-- info: 'SvelteStatic.Pkg00Front08.Known.none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.Known.none

/-- info: 'SvelteStatic.Pkg00Front08.Known.some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.Known.some

/-- info: 'SvelteStatic.Pkg00Front08.Known.ite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.Known.ite

/-- info: 'SvelteStatic.Pkg00Front08.Known.findSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.Known.findSome

/-- info: 'SvelteStatic.Pkg00Front08.Known.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.Known.bind

/-- info: 'SvelteStatic.Pkg00Front08.bracketScan_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.bracketScan_known

/-- info: 'SvelteStatic.Pkg00Front08.tagCode_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.tagCode_known

/-- info: 'SvelteStatic.Pkg00Front08.specificCode_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.specificCode_known

/-- info: 'SvelteStatic.Pkg00Front08.cssEof_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.cssEof_known

/-- info: 'SvelteStatic.Pkg00Front08.elseRest_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.elseRest_known

/-- info: 'SvelteStatic.Pkg00Front08.ifCont_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.ifCont_known

/-- info: 'SvelteStatic.Pkg00Front08.eachCont_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.eachCont_known

/-- info: 'SvelteStatic.Pkg00Front08.awaitCont_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.awaitCont_known

/-- info: 'SvelteStatic.Pkg00Front08.fixCont_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.fixCont_known

/-- info: 'SvelteStatic.Pkg00Front08.refineAuto_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.refineAuto_known

/-- info: 'SvelteStatic.Pkg00Front08.contPrecedence_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.contPrecedence_known

/-- info: 'SvelteStatic.Pkg00Front08.extCode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.extCode_mem

/-- info: 'SvelteStatic.Pkg00Front08.defaultCode_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.defaultCode_known

/-- info: 'SvelteStatic.Pkg00Front08.declCodeInt_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.declCodeInt_known

/-- info: 'SvelteStatic.Pkg00Front08.classifyRest_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.classifyRest_mem

/-- info: 'SvelteStatic.Pkg00Front08.classifyInt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.classifyInt_mem

/-- info: 'SvelteStatic.Pkg00Front08.tsRetry_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.tsRetry_mem

/-- info: 'SvelteStatic.Pkg00Front08.syntaxErrorIntWith_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.syntaxErrorIntWith_mem

/-- info: 'SvelteStatic.Pkg00Front08.syntaxErrorInt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.syntaxErrorInt_mem

/-- info: 'SvelteStatic.Pkg00Front08.codeForm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.codeForm_iff

/-- info: 'SvelteStatic.Pkg00Front08.codeForm_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.codeForm_rejects

/-- info: 'SvelteStatic.Pkg00Front08.compile_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.compile_forms

/-- info: 'SvelteStatic.Pkg00Front08.tables_nodup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.tables_nodup

/-- info: 'SvelteStatic.Pkg00Front08.code_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.code_mem

/-- info: 'SvelteStatic.Pkg00Front08.xcode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.xcode_mem

/-- info: 'SvelteStatic.Pkg00Front08.ecode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.ecode_mem

/-- info: 'SvelteStatic.Pkg00Front08.a11yCode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.a11yCode_mem

/-- info: 'SvelteStatic.Pkg00Front08.ncode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.ncode_mem

/-- info: 'SvelteStatic.Pkg00Front08.ucode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.ucode_mem

/-- info: 'SvelteStatic.Pkg00Front08.syntaxCodes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.syntaxCodes_sub

/-- info: 'SvelteStatic.Pkg00Front08.warning_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.warning_mem

/-- info: 'SvelteStatic.Pkg00Front08.component_warnings_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.component_warnings_defined

/-- info: 'SvelteStatic.Pkg00Front08.module_warnings_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.module_warnings_defined

/-- info: 'SvelteStatic.Pkg00Front08.early_codes_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.early_codes_defined

/-- info: 'SvelteStatic.Pkg00Front08.early_codes_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.early_codes_form

/-- info: 'SvelteStatic.Pkg00Front08.checks_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.checks_form

/-- info: 'SvelteStatic.Pkg00Front08.checkAll_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.checkAll_errors

/-- info: 'SvelteStatic.Pkg00Front08.full_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.full_errors

/-- info: 'SvelteStatic.Pkg00Front08.errors_unfiltered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.errors_unfiltered

/-- info: 'SvelteStatic.Pkg00Front08.module_errors_unfiltered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.module_errors_unfiltered

/-- info: 'SvelteStatic.Pkg00Front08.module_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.module_error
