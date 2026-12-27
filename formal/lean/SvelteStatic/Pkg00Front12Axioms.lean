/-
  Annex D.5 (SvelteStatic), package 00-front-12: axiom audit of the files `SvelteStatic/Pkg00Front12*.lean`. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond the standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteStatic.Pkg00Front12
import SvelteStatic.Pkg00Front12Prog
import SvelteStatic.Pkg00Front12Rules
import SvelteStatic.Pkg00Front12Runes
import SvelteStatic.Pkg00Front12Closed

/-- info: 'SvelteStatic.Pkg00Front12.mem_check_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_check_error

/-- info: 'SvelteStatic.Pkg00Front12.mem_check_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_check_view

/-- info: 'SvelteStatic.Pkg00Front12.transition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.transition_iff

/-- info: 'SvelteStatic.Pkg00Front12.directive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.directive_iff

/-- info: 'SvelteStatic.Pkg00Front12.component_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.component_iff

/-- info: 'SvelteStatic.Pkg00Front12.special_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.special_iff

/-- info: 'SvelteStatic.Pkg00Front12.meta_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.meta_iff

/-- info: 'SvelteStatic.Pkg00Front12.legacyElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.legacyElement_iff

/-- info: 'SvelteStatic.Pkg00Front12.views_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.views_visits

/-- info: 'SvelteStatic.Pkg00Front12.modifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.modifier_iff

/-- info: 'SvelteStatic.Pkg00Front12.snippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.snippet_iff

/-- info: 'SvelteStatic.Pkg00Front12.block_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.block_iff

/-- info: 'SvelteStatic.Pkg00Front12.script_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.script_iff

/-- info: 'SvelteStatic.Pkg00Front12.options_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.options_iff

/-- info: 'SvelteStatic.Pkg00Front12.views_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.views_mkCtx

/-- info: 'SvelteStatic.Pkg00Front12.mem_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_names

/-- info: 'SvelteStatic.Pkg00Front12.name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.name_iff

/-- info: 'SvelteStatic.Pkg00Front12.codeOf_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.codeOf_iff

/-- info: 'SvelteStatic.Pkg00Front12.lookup_refers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.lookup_refers

/-- info: 'SvelteStatic.Pkg00Front12.assign_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.assign_iff

/-- info: 'SvelteStatic.Pkg00Front12.class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.class_iff

/-- info: 'SvelteStatic.Pkg00Front12.prog_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.prog_iff

/-- info: 'SvelteStatic.Pkg00Front12.mode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mode_iff

/-- info: 'SvelteStatic.Pkg00Front12.runeName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.runeName_iff

/-- info: 'SvelteStatic.Pkg00Front12.store_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.store_iff

/-- info: 'SvelteStatic.Pkg00Front12.mem_take_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_take_one

/-- info: 'SvelteStatic.Pkg00Front12.mem_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_cycle

/-- info: 'SvelteStatic.Pkg00Front12.legacy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.legacy_iff

/-- info: 'SvelteStatic.Pkg00Front12.slot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.slot_iff

/-- info: 'SvelteStatic.Pkg00Front12.bind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.bind_iff

/-- info: 'SvelteStatic.Pkg00Front12.eachContext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.eachContext_iff

/-- info: 'SvelteStatic.Pkg00Front12.callee45_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.callee45_iff

/-- info: 'SvelteStatic.Pkg00Front12.validKey_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.validKey_iff

/-- info: 'SvelteStatic.Pkg00Front12.thisMember_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.thisMember_iff

/-- info: 'SvelteStatic.Pkg00Front12.stateOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.stateOk_iff

/-- info: 'SvelteStatic.Pkg00Front12.effectOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.effectOk_iff

/-- info: 'SvelteStatic.Pkg00Front12.mem_placement45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_placement45

/-- info: 'SvelteStatic.Pkg00Front12.mem_callDiags45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_callDiags45

/-- info: 'SvelteStatic.Pkg00Front12.mem_runeCallDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.mem_runeCallDiags

/-- info: 'SvelteStatic.Pkg00Front12.handleEndTag_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.handleEndTag_others

/-- info: 'SvelteStatic.Pkg00Front12.regular_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.regular_of_closed

/-- info: 'SvelteStatic.Pkg00Front12.run_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.run_reads

/-- info: 'SvelteStatic.Pkg00Front12.closing_ne_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.closing_ne_unclosed

/-- info: 'SvelteStatic.Pkg00Front12.constructFull_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.constructFull_closed

/-- info: 'SvelteStatic.Pkg00Front12.encoded_source' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.encoded_source

/-- info: 'SvelteStatic.Pkg00Front12.valid_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front12.valid_string
