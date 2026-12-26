/-
  Package 06-props-07: the axioms on which the theorems of `SvelteRender/Pkg06Props07*.lean` depend (props.rest.contents, props.identifier.contents, props.rest.reactive, props.rest.readonly, props.rest.reassign). The build fails if a theorem comes to depend on another axiom.
-/
import SvelteRender.Pkg06Props07Command

/-- info: 'SvelteRender.Pkg06Props07.keysOf_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg06Props07.keysOf_prop

/-- info: 'SvelteRender.Pkg06Props07.children_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg06Props07.children_exposed

/-- info: 'SvelteRender.Pkg06Props07.Cmd.reservedNames_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg06Props07.Cmd.reservedNames_ok

/-- info: 'SvelteRender.Pkg06Props07.snippet_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg06Props07.snippet_exposed
