/-
  Annex D.8 (SvelteStyle), work package 00-front-16: axiom audit of the modules `SvelteStyle/Pkg00Front16*.lean`
  (notation.tests.whitespace-insignificant), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem that is written in the modules is listed, in file order; those
  that the command `param` proves (SvelteStatic/Pkg00Front16Tool.lean) are used by the listed ones.
-/
import SvelteStyle.Pkg00Front16

/-- info: 'SvelteStyle.Pkg00Front16.noWs_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.noWs_idem

/-- info: 'SvelteStyle.Pkg00Front16.simple_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.simple_w

/-- info: 'SvelteStyle.Pkg00Front16.simples_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.simples_w

/-- info: 'SvelteStyle.Pkg00Front16.args_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.args_w

/-- info: 'SvelteStyle.Pkg00Front16.complexes_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.complexes_w

/-- info: 'SvelteStyle.Pkg00Front16.relatives_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.relatives_w

/-- info: 'SvelteStyle.Pkg00Front16.node_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.node_w

/-- info: 'SvelteStyle.Pkg00Front16.nodes_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.nodes_w

/-- info: 'SvelteStyle.Pkg00Front16.sheetInput_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.sheetInput_w

/-- info: 'SvelteStyle.Pkg00Front16.value_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.value_m

/-- info: 'SvelteStyle.Pkg00Front16.attr_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.attr_m

/-- info: 'SvelteStyle.Pkg00Front16.attrs_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.attrs_m

/-- info: 'SvelteStyle.Pkg00Front16.node_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.node_m

/-- info: 'SvelteStyle.Pkg00Front16.nodes_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.nodes_m

/-- info: 'SvelteStyle.Pkg00Front16.opt_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.opt_m

/-- info: 'SvelteStyle.Pkg00Front16.clause_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.clause_m

/-- info: 'SvelteStyle.Pkg00Front16.branches_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.branches_m

/-- info: 'SvelteStyle.Pkg00Front16.elem_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.elem_m

/-- info: 'SvelteStyle.Pkg00Front16.nodes_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.nodes_map

/-- info: 'SvelteStyle.Pkg00Front16.css_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg00Front16.css_same
