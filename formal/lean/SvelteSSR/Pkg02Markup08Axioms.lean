/-
  Annex D.7 (SvelteSSR): axiom audit of the package 02-markup-08, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteSSR.Pkg02Markup08
import SvelteSSR.Pkg02Markup08Command
import SvelteSSR.Pkg02Markup08Examples

/-- info: 'SvelteSSR.Pkg02Markup08.marksL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.marksL_append

/-- info: 'SvelteSSR.Pkg02Markup08.marks_blk1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.marks_blk1

/-- info: 'SvelteSSR.Pkg02Markup08.marks_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.marks_root

/-- info: 'SvelteSSR.Pkg02Markup08.marks_items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.marks_items

/-- info: 'SvelteSSR.Pkg02Markup08.mapR_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.mapR_all

/-- info: 'SvelteSSR.Pkg02Markup08.sList_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.sList_marks

/-- info: 'SvelteSSR.Pkg02Markup08.sNode_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.sNode_marks

/-- info: 'SvelteSSR.Pkg02Markup08.sRender_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.sRender_marks

/-- info: 'SvelteSSR.Pkg02Markup08.strip_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.strip_marks

/-- info: 'SvelteSSR.Pkg02Markup08.stripL_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.stripL_marks

/-- info: 'SvelteSSR.Pkg02Markup08.specials_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.specials_marks

/-- info: 'SvelteSSR.Pkg02Markup08.specialsL_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.specialsL_marks

/-- info: 'SvelteSSR.Pkg02Markup08.flat_marks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.flat_marks

/-- info: 'SvelteSSR.Pkg02Markup08.server_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.server_comments

/-- info: 'SvelteSSR.Pkg02Markup08.void_start_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.void_start_tag

/-- info: 'SvelteSSR.Pkg02Markup08.command_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.command_void

/-- info: 'SvelteSSR.Pkg02Markup08.escText_no_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.escText_no_lt

/-- info: 'SvelteSSR.Pkg02Markup08.run_no_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup08.run_no_tag
