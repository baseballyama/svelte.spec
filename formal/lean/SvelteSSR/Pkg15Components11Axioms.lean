/-
  Annex D.7 (SvelteSSR), package 15-components-11: axiom audit of the theorems (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg15Components11Examples

/-- info: 'SvelteSSR.Pkg15Components11.server_api' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.server_api

/-- info: 'SvelteSSR.Pkg15Components11.server_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.server_error

/-- info: 'SvelteSSR.Pkg15Components11.server_api_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.server_api_fails

/-- info: 'SvelteSSR.Pkg15Components11.onMount_never_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.onMount_never_called

/-- info: 'SvelteSSR.Pkg15Components11.onMount_does_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.onMount_does_nothing

/-- info: 'SvelteSSR.Pkg15Components11.render_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.render_strip

/-- info: 'SvelteSSR.Pkg15Components11.name_evaluated_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.name_evaluated_once

/-- info: 'SvelteSSR.Pkg15Components11.dynamic_server' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.dynamic_server

/-- info: 'SvelteSSR.Pkg15Components11.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.run_sim

/-- info: 'SvelteSSR.Pkg15Components11.play_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.play_sim

/-- info: 'SvelteSSR.Pkg15Components11.depends_on_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.depends_on_visible

/-- info: 'SvelteSSR.Pkg15Components11.wrapper_behaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.wrapper_behaves

/-- info: 'SvelteSSR.Pkg15Components11.option_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.option_only

/-- info: 'SvelteSSR.Pkg15Components11.option_as_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.option_as_ancestor

/-- info: 'SvelteSSR.Pkg15Components11.run_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.run_frame

/-- info: 'SvelteSSR.Pkg15Components11.play_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.play_frame

/-- info: 'SvelteSSR.Pkg15Components11.run_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.run_good

/-- info: 'SvelteSSR.Pkg15Components11.wrapper_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.wrapper_context

/-- info: 'SvelteSSR.Pkg15Components11.wrapper_context_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.wrapper_context_life

/-- info: 'SvelteSSR.Pkg15Components11.given_map_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.given_map_unchanged

/-- info: 'SvelteSSR.Pkg15Components11.render_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.render_fails

/-- info: 'SvelteSSR.Pkg15Components11.server_api_never_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.server_api_never_returns

/-- info: 'SvelteSSR.Pkg15Components11.wrapper_as_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg15Components11.wrapper_as_ancestor
