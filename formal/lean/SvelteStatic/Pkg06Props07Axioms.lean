/-
  Package 06-props-07: the axioms on which the theorems of `SvelteStatic/Pkg06Props07*.lean` depend (props.rest.contents, props.identifier.contents, props.rest.reactive, props.rest.readonly, props.rest.reassign). The build fails if a theorem comes to depend on another axiom.
-/
import SvelteStatic.Pkg06Props07Examples

/-- info: 'SvelteStatic.Pkg06Props07.props_not_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props07.props_not_id

/-- info: 'SvelteStatic.Pkg06Props07.reassign_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props07.reassign_allowed

/-- info: 'SvelteStatic.Pkg06Props07.reassign_no_update_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props07.reassign_no_update_warning

/-- info: 'SvelteStatic.Pkg06Props07.reassign_no_local_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props07.reassign_no_local_warning
