/-
  Annex D.10 (SvelteStdlib), work package 11-bindings-10: the axioms of every theorem of Pkg11Bindings10*.lean (sec-annex-d-core-axioms).
  Only the standard axioms propext, Classical.choice and Quot.sound may appear.
-/
import SvelteStdlib.Pkg11Bindings10Examples

/-- info: 'SvelteStdlib.Pkg11Bindings10.heap_refVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.heap_refVal

/-- info: 'SvelteStdlib.Pkg11Bindings10.assignment_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.assignment_heap

/-- info: 'SvelteStdlib.Pkg11Bindings10.assignment_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.assignment_calls

/-- info: 'SvelteStdlib.Pkg11Bindings10.binding_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.binding_set

/-- info: 'SvelteStdlib.Pkg11Bindings10.calls_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.calls_outside

/-- info: 'SvelteStdlib.Pkg11Bindings10.event_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.event_store

/-- info: 'SvelteStdlib.Pkg11Bindings10.child_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.child_store

/-- info: 'SvelteStdlib.Pkg11Bindings10.child_event_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg11Bindings10.child_event_store
