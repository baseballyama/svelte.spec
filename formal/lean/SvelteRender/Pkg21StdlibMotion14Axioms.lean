/-
  Annex D.6 (SvelteRender), package 21-stdlib-motion-14: the axioms of its theorems (sec-annex-d-soundness).
-/
import SvelteRender.Pkg21StdlibMotion14

/-- info: 'SvelteRender.Pkg21StdlibMotion14.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.lookup_mem

/-- info: 'SvelteRender.Pkg21StdlibMotion14.op_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.op_run

/-- info: 'SvelteRender.Pkg21StdlibMotion14.runKeys_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.runKeys_ok

/-- info: 'SvelteRender.Pkg21StdlibMotion14.runKeys_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.runKeys_append

/-- info: 'SvelteRender.Pkg21StdlibMotion14.runKeys_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.runKeys_length

/-- info: 'SvelteRender.Pkg21StdlibMotion14.key_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.key_symbol

/-- info: 'SvelteRender.Pkg21StdlibMotion14.key_symbols_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.key_symbols_differ

/-- info: 'SvelteRender.Pkg21StdlibMotion14.keyOf_att' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.keyOf_att

/-- info: 'SvelteRender.Pkg21StdlibMotion14.spread_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.spread_key

/-- info: 'SvelteRender.Pkg21StdlibMotion14.spread_key_no_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion14.spread_key_no_attribute
