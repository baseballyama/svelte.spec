/-
  Annex D (SvelteSSR): axiom audit of the package 02-markup-09, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteSSR.Pkg02Markup09
import SvelteSSR.Pkg02Markup09Command
import SvelteSSR.Pkg02Markup09Examples

/-- info: 'SvelteSSR.Pkg02Markup09.no_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.no_spread

/-- info: 'SvelteSSR.Pkg02Markup09.srvName_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.srvName_twice

/-- info: 'SvelteSSR.Pkg02Markup09.write_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.write_look

/-- info: 'SvelteSSR.Pkg02Markup09.writes_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.writes_one

/-- info: 'SvelteSSR.Pkg02Markup09.writes_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.writes_none

/-- info: 'SvelteSSR.Pkg02Markup09.server_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.server_from

/-- info: 'SvelteSSR.Pkg02Markup09.server_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.server_attr

/-- info: 'SvelteSSR.Pkg02Markup09.outcome_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.outcome_plain

/-- info: 'SvelteSSR.Pkg02Markup09.server_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.server_value

/-- info: 'SvelteSSR.Pkg02Markup09.on_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.on_plain

/-- info: 'SvelteSSR.Pkg02Markup09.server_uppercase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.server_uppercase

/-- info: 'SvelteSSR.Pkg02Markup09.server_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.server_alias

/-- info: 'SvelteSSR.Pkg02Markup09.serverAttrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.serverAttrs_ok

/-- info: 'SvelteSSR.Pkg02Markup09.server_alias_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup09.server_alias_plain
