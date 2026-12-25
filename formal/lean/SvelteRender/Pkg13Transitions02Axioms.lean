/-
  Annex D.6 (SvelteRender), work package 13-transitions-02: axiom audit of function references and global transitions,
  in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteRender.Pkg13Transitions02
import SvelteRender.Pkg13Transitions02Motion
import SvelteRender.Pkg13Transitions02Command
import SvelteRender.Pkg13Transitions02Examples

/-- info: 'SvelteRender.Pkg13Transitions02.splitName_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.splitName_plain

/-- info: 'SvelteRender.Pkg13Transitions02.splitName_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.splitName_split

/-- info: 'SvelteRender.Pkg13Transitions02.split_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.split_unique

/-- info: 'SvelteRender.Pkg13Transitions02.splitName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.splitName_iff

/-- info: 'SvelteRender.Pkg13Transitions02.functionRef_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.functionRef_parts

/-- info: 'SvelteRender.Pkg13Transitions02.access_dot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.access_dot_iff

/-- info: 'SvelteRender.Pkg13Transitions02.evalChain_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.evalChain_access

/-- info: 'SvelteRender.Pkg13Transitions02.evalChain_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.evalChain_foldl

/-- info: 'SvelteRender.Pkg13Transitions02.evalRef_functionRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.evalRef_functionRef

/-- info: 'SvelteRender.Pkg13Transitions02.request_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.request_calls

/-- info: 'SvelteRender.Pkg13Transitions02.isGlobal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.isGlobal_iff

/-- info: 'SvelteRender.Pkg13Transitions02.dirOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.dirOf_spec

/-- info: 'SvelteRender.Pkg13Transitions02.schedules_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.schedules_iff

/-- info: 'SvelteRender.Pkg13Transitions02.mem_tOfL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.mem_tOfL

/-- info: 'SvelteRender.Pkg13Transitions02.mem_tOfU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.mem_tOfU

/-- info: 'SvelteRender.Pkg13Transitions02.transitionsOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.transitionsOf_iff

/-- info: 'SvelteRender.Pkg13Transitions02.dirOf_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.dirOf_modifiers

/-- info: 'SvelteRender.Pkg13Transitions02.dirsOf_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.dirsOf_modifiers

/-- info: 'SvelteRender.Pkg13Transitions02.findSome_modifiers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.findSome_modifiers

/-- info: 'SvelteRender.Pkg13Transitions02.lowerNodes_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.lowerNodes_modifiers

/-- info: 'SvelteRender.Pkg13Transitions02.template_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.template_modifiers

/-- info: 'SvelteRender.Pkg13Transitions02.template_onlyGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.template_onlyGlobal

/-- info: 'SvelteRender.Pkg13Transitions02.Examples.dir_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.Examples.dir_ok

/-- info: 'SvelteRender.Pkg13Transitions02.Examples.holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions02.Examples.holds
