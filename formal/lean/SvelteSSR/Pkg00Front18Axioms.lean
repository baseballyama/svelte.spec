/-
  Annex D.7 (SvelteSSR), work package 00-front-18: axiom audit of the files `SvelteSSR/Pkg00Front18*.lean`. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteSSR.Pkg00Front18
import SvelteSSR.Pkg00Front18Reqs

/-- info: 'SvelteSSR.Pkg00Front18.near_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.near_cut

/-- info: 'SvelteSSR.Pkg00Front18.set_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.set_cut

/-- info: 'SvelteSSR.Pkg00Front18.getMap_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.getMap_cut

/-- info: 'SvelteSSR.Pkg00Front18.get_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.get_cut

/-- info: 'SvelteSSR.Pkg00Front18.has_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.has_cut

/-- info: 'SvelteSSR.Pkg00Front18.all_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.all_cut

/-- info: 'SvelteSSR.Pkg00Front18.setc_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.setc_cut

/-- info: 'SvelteSSR.Pkg00Front18.callFn_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.callFn_cut

/-- info: 'SvelteSSR.Pkg00Front18.evalOp_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.evalOp_cut

/-- info: 'SvelteSSR.Pkg00Front18.push_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.push_cut

/-- info: 'SvelteSSR.Pkg00Front18.root_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.root_cut

/-- info: 'SvelteSSR.Pkg00Front18.pop_cut' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.pop_cut

/-- info: 'SvelteSSR.Pkg00Front18.sstep_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.sstep_cut

/-- info: 'SvelteSSR.Pkg00Front18.srun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_eq

/-- info: 'SvelteSSR.Pkg00Front18.chain_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.chain_cut

/-- info: 'SvelteSSR.Pkg00Front18.setsOf_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.setsOf_cut

/-- info: 'SvelteSSR.Pkg00Front18.nearest_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.nearest_cut

/-- info: 'SvelteSSR.Pkg00Front18.seval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.seval

/-- info: 'SvelteSSR.Pkg00Front18.srun_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_wf

/-- info: 'SvelteSSR.Pkg00Front18.srun_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_snoc

/-- info: 'SvelteSSR.Pkg00Front18.srun_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_cur

/-- info: 'SvelteSSR.Pkg00Front18.srun_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_nearest

/-- info: 'SvelteSSR.Pkg00Front18.srun_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_chain

/-- info: 'SvelteSSR.Pkg00Front18.srun_setsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_setsOf

/-- info: 'SvelteSSR.Pkg00Front18.srun_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_arg

/-- info: 'SvelteSSR.Pkg00Front18.srun_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_heap

/-- info: 'SvelteSSR.Pkg00Front18.seval_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.seval_out

/-- info: 'SvelteSSR.Pkg00Front18.srun_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_lt

/-- info: 'SvelteSSR.Pkg00Front18.server_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_reads

/-- info: 'SvelteSSR.Pkg00Front18.server_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_set

/-- info: 'SvelteSSR.Pkg00Front18.server_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_outside

/-- info: 'SvelteSSR.Pkg00Front18.server_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_all

/-- info: 'SvelteSSR.Pkg00Front18.server_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_parent

/-- info: 'SvelteSSR.Pkg00Front18.sflat_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.sflat_flat

/-- info: 'SvelteSSR.Pkg00Front18.server_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_top

/-- info: 'SvelteSSR.Pkg00Front18.server_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_leaves

/-- info: 'SvelteSSR.Pkg00Front18.server_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_key

/-- info: 'SvelteSSR.Pkg00Front18.occurs_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.occurs_cut

/-- info: 'SvelteSSR.Pkg00Front18.server_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_create

/-- info: 'SvelteSSR.Pkg00Front18.server_create_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_create_distinct

/-- info: 'SvelteSSR.Pkg00Front18.server_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_elements

/-- info: 'SvelteSSR.Pkg00Front18.srun_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.srun_is

/-- info: 'SvelteSSR.Pkg00Front18.server_create_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_create_get

/-- info: 'SvelteSSR.Pkg00Front18.server_create_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_create_set

/-- info: 'SvelteSSR.Pkg00Front18.server_create_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_create_has

/-- info: 'SvelteSSR.Pkg00Front18.server_key_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.server_key_secret

/-- info: 'SvelteSSR.Pkg00Front18.rendered_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.rendered_parent

/-- info: 'SvelteSSR.Pkg00Front18.read_anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.read_anywhere

/-- info: 'SvelteSSR.Pkg00Front18.outside_anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front18.outside_anywhere
