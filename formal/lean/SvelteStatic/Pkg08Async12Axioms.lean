/-
  Annex D.5 (SvelteStatic): axiom audit of work package 08-async-12, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the package is listed here, in file order.
-/
import SvelteStatic.Pkg08Async12Examples

/-- info: 'SvelteStatic.Pkg08Async12.Sub.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Sub.trans

/-- info: 'SvelteStatic.Pkg08Async12.sel_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.sel_sub

/-- info: 'SvelteStatic.Pkg08Async12.comp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.comp_mem

/-- info: 'SvelteStatic.Pkg08Async12.branches_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.branches_sub

/-- info: 'SvelteStatic.Pkg08Async12.branches_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.branches_alt

/-- info: 'SvelteStatic.Pkg08Async12.inside_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.inside_sub

/-- info: 'SvelteStatic.Pkg08Async12.thisAttr_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.thisAttr_mem

/-- info: 'SvelteStatic.Pkg08Async12.listed_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.listed_position

/-- info: 'SvelteStatic.Pkg08Async12.listed_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.listed_complete

/-- info: 'SvelteStatic.Pkg08Async12.parts_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.parts_mem

/-- info: 'SvelteStatic.Pkg08Async12.listed_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.listed_comp

/-- info: 'SvelteStatic.Pkg08Async12.listed_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.listed_evaluated

/-- info: 'SvelteStatic.Pkg08Async12.await_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.await_evaluated

/-- info: 'SvelteStatic.Pkg08Async12.call_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.call_split

/-- info: 'SvelteStatic.Pkg08Async12.suspending_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.suspending_positions

/-- info: 'SvelteStatic.Pkg08Async12.Examples.visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.visits

/-- info: 'SvelteStatic.Pkg08Async12.Examples.no_banned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.no_banned

/-- info: 'SvelteStatic.Pkg08Async12.Examples.on_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.on_

/-- info: 'SvelteStatic.Pkg08Async12.Examples.runes_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.runes_

/-- info: 'SvelteStatic.Pkg08Async12.Examples.in_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.in_root

/-- info: 'SvelteStatic.Pkg08Async12.Examples.in_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.in_el

/-- info: 'SvelteStatic.Pkg08Async12.Examples.title_suspends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.title_suspends

/-- info: 'SvelteStatic.Pkg08Async12.Examples.arg_suspends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.arg_suspends

/-- info: 'SvelteStatic.Pkg08Async12.Examples.treesB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.treesB

/-- info: 'SvelteStatic.Pkg08Async12.Examples.respectsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.respectsB

/-- info: 'SvelteStatic.Pkg08Async12.Examples.visitsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg08Async12.Examples.visitsB
