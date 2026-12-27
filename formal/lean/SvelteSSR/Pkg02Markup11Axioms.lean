/-
  Annex D (SvelteSSR): axiom audit of the package 02-markup-11, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteSSR.Pkg02Markup11
import SvelteSSR.Pkg02Markup11Command
import SvelteSSR.Pkg02Markup11Examples

/-- info: 'SvelteSSR.Pkg02Markup11.foldParts_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.foldParts_run

/-- info: 'SvelteSSR.Pkg02Markup11.folded_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.folded_run

/-- info: 'SvelteSSR.Pkg02Markup11.serverClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.serverClass_eq

/-- info: 'SvelteSSR.Pkg02Markup11.serverStyleString_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.serverStyleString_eq

/-- info: 'SvelteSSR.Pkg02Markup11.server_hydrates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_hydrates

/-- info: 'SvelteSSR.Pkg02Markup11.server_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_tokens

/-- info: 'SvelteSSR.Pkg02Markup11.server_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_class

/-- info: 'SvelteSSR.Pkg02Markup11.server_class_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_class_empty

/-- info: 'SvelteSSR.Pkg02Markup11.server_static_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_static_empty

/-- info: 'SvelteSSR.Pkg02Markup11.server_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_style

/-- info: 'SvelteSSR.Pkg02Markup11.Cmd.compiler_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.Cmd.compiler_sound

/-- info: 'SvelteSSR.Pkg02Markup11.Examples.lawsD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.Examples.lawsD

/-- info: 'SvelteSSR.Pkg02Markup11.Examples.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.Examples.sound

/-- info: 'SvelteSSR.Pkg02Markup11.server_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup11.server_text
