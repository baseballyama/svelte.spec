/-
  Annex D.3 (SvelteCore): axiom audit. Each `#guard_msgs` fails the build if a theorem of
  `SvelteCore/Theorems.lean` depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the library is
  listed here.
-/
import SvelteCore.Theorems

open SvelteCore

/-- info: 'SvelteCore.Rune.ofName?_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rune.ofName?_name

/-- info: 'SvelteCore.AttrValue.singleExpression?_quoted' depends on axioms: [propext] -/
#guard_msgs in #print axioms AttrValue.singleExpression?_quoted

/-- info: 'SvelteCore.AttrValue.singleExpression?_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms AttrValue.singleExpression?_text

/-- info: 'SvelteCore.AttrValue.singleExpression?_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AttrValue.singleExpression?_iff
