/-
  Annex D.3 (SvelteStatic): axiom audit of the package 04-state-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg04State01Runtime.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg04State01Runtime
import SvelteStatic.Pkg04State01Examples

/-- info: 'SvelteStatic.Pkg04State01.prg_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.prg_assoc

/-- info: 'SvelteStatic.Pkg04State01.prg_ret' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.prg_ret

/-- info: 'SvelteStatic.Pkg04State01.m_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.m_assoc

/-- info: 'SvelteStatic.Pkg04State01.m_pure_bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.m_pure_bind

/-- info: 'SvelteStatic.Pkg04State01.m_bind_pure' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.m_bind_pure

/-- info: 'SvelteStatic.Pkg04State01.valueOf_plainValue' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.valueOf_plainValue

/-- info: 'SvelteStatic.Pkg04State01.evR_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.evR_rune

/-- info: 'SvelteStatic.Pkg04State01.optionalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.optionalCall_eq

/-- info: 'SvelteStatic.Pkg04State01.optionalCall_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.optionalCall_inside

/-- info: 'SvelteStatic.Pkg04State01.optionalCall_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.optionalCall_snapshot

/-- info: 'SvelteStatic.Pkg04State01.optionalCall_eager' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.optionalCall_eager

/-- info: 'SvelteStatic.Pkg04State01.ordinary_optional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.ordinary_optional

/-- info: 'SvelteStatic.Pkg04State01.shadowed_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_ident

/-- info: 'SvelteStatic.Pkg04State01.rune_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.rune_dollar

/-- info: 'SvelteStatic.Pkg04State01.shadowed_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_root

/-- info: 'SvelteStatic.Pkg04State01.shadowed_noRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_noRune

/-- info: 'SvelteStatic.Pkg04State01.named_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.named_root

/-- info: 'SvelteStatic.Pkg04State01.ident_shadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.ident_shadowed

/-- info: 'SvelteStatic.Pkg04State01.evR_shadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.evR_shadowed

/-- info: 'SvelteStatic.Pkg04State01.evL_shadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.evL_shadowed

/-- info: 'SvelteStatic.Pkg04State01.shadowed_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_eval

/-- info: 'SvelteStatic.Pkg04State01.legacy_state_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.legacy_state_call

/-- info: 'SvelteStatic.Pkg04State01.legacy_stateRaw_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.legacy_stateRaw_call
