/-
  Annex D.7 (SvelteSSR), package 00-front-33: axiom audit of the theorems of `Pkg00Front33See.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg00Front33Examples.lean` are imported so that they are built.
-/
import SvelteSSR.Pkg00Front33Examples

/-- info: 'SvelteSSR.Pkg00Front33See.bind_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.bind_means

/-- info: 'SvelteSSR.Pkg00Front33See.andThen_calm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.andThen_calm

/-- info: 'SvelteSSR.Pkg00Front33See.throw_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.throw_means

/-- info: 'SvelteSSR.Pkg00Front33See.cond_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.cond_means

/-- info: 'SvelteSSR.Pkg00Front33See.textK_calm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.textK_calm

/-- info: 'SvelteSSR.Pkg00Front33See.attrK_calm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.attrK_calm

/-- info: 'SvelteSSR.Pkg00Front33See.itemsK_calm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.itemsK_calm

/-- info: 'SvelteSSR.Pkg00Front33See.text_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.text_shows

/-- info: 'SvelteSSR.Pkg00Front33See.attrs_show' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.attrs_show

/-- info: 'SvelteSSR.Pkg00Front33See.el_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.el_shows

/-- info: 'SvelteSSR.Pkg00Front33See.if_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.if_shows

/-- info: 'SvelteSSR.Pkg00Front33See.each_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.each_shows

/-- info: 'SvelteSSR.Pkg00Front33See.each2_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.each2_congr

/-- info: 'SvelteSSR.Pkg00Front33See.each_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.each_congr

/-- info: 'SvelteSSR.Pkg00Front33See.if_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.if_congr

/-- info: 'SvelteSSR.Pkg00Front33See.el_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.el_congr

/-- info: 'SvelteSSR.Pkg00Front33See.old_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.old_means

/-- info: 'SvelteSSR.Pkg00Front33See.means_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.means_map

/-- info: 'SvelteSSR.Pkg00Front33See.old_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.old_eval

/-- info: 'SvelteSSR.Pkg00Front33See.old_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.old_text

/-- info: 'SvelteSSR.Pkg00Front33See.old_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.old_attr

/-- info: 'SvelteSSR.Pkg00Front33See.old_ifb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.old_ifb

/-- info: 'SvelteSSR.Pkg00Front33See.old_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.old_each

/-- info: 'SvelteSSR.Pkg00Front33See.attrs_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front33See.attrs_old
