/-
  Annex D.12 (SvelteElements): axiom audit of the package 00-front-13, in the form of
  sec-annex-d-lean-checking. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
-/
import SvelteElements.Pkg00Front13Examples

/-- info: 'SvelteElements.Pkg00Front13.warnsB_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.warnsB_iff

/-- info: 'SvelteElements.Pkg00Front13.optionHits_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.optionHits_times

/-- info: 'SvelteElements.Pkg00Front13.passesB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.passesB_iff

/-- info: 'SvelteElements.Pkg00Front13.missing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.missing_eq

/-- info: 'SvelteElements.Pkg00Front13.nodup_ext_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.nodup_ext_times

/-- info: 'SvelteElements.Pkg00Front13.selectorSpan_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.selectorSpan_inj

/-- info: 'SvelteElements.Pkg00Front13.css_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.css_times

/-- info: 'SvelteElements.Pkg00Front13.rawAll_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.rawAll_times

/-- info: 'SvelteElements.Pkg00Front13.styleIgnores_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.styleIgnores_iff

/-- info: 'SvelteElements.Pkg00Front13.requiredB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.requiredB_iff

/-- info: 'SvelteElements.Pkg00Front13.conditions_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.conditions_code

/-- info: 'SvelteElements.Pkg00Front13.finish_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.finish_times

/-- info: 'SvelteElements.Pkg00Front13.run_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.run_accepted

/-- info: 'SvelteElements.Pkg00Front13.mem_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.mem_marks

/-- info: 'SvelteElements.Pkg00Front13.session_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.session_get

/-- info: 'SvelteElements.Pkg00Front13.session_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.session_warnings

/-- info: 'SvelteElements.Pkg00Front13.no_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.no_other

/-- info: 'SvelteElements.Pkg00Front13.codes_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.codes_covered

/-- info: 'SvelteElements.Pkg00Front13.sourceOcc_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.sourceOcc_component

/-- info: 'SvelteElements.Pkg00Front13.options_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.options_once

/-- info: 'SvelteElements.Pkg00Front13.rejected_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.rejected_module

/-- info: 'SvelteElements.Pkg00Front13.rejected_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.rejected_component

/-- info: 'SvelteElements.Pkg00Front13.compWarnings_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.compWarnings_times

/-- info: 'SvelteElements.Pkg00Front13.modWarnings_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.modWarnings_times

/-- info: 'SvelteElements.Pkg00Front13.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.accepts_iff

/-- info: 'SvelteElements.Pkg00Front13.accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.accepts_eq

/-- info: 'SvelteElements.Pkg00Front13.options_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.options_reported

/-- info: 'SvelteElements.Pkg00Front13.reported_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front13.reported_used
