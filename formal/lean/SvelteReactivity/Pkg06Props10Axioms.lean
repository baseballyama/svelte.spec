/-
  Annex D.1, package 06-props-10: axiom audit of the theorems of the package
  (sec-annex-d-guarantees).
-/
import SvelteReactivity.Pkg06Props10

/-- info: 'SvelteReactivity.Pkg06Props10.srvStep_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props10.srvStep_ok

/-- info: 'SvelteReactivity.Pkg06Props10.server_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props10.server_off

/-- info: 'SvelteReactivity.Pkg06Props10.server_with_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props10.server_with_once
