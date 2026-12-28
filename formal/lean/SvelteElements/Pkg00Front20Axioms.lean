/-
  Annex D.12 (SvelteElements), package "00-front-20": the axioms of its theorems. Only `propext`,
  `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteElements.Pkg00Front20Run

/-- info: 'SvelteElements.Pkg00Front20.lower_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.lower_checked

/-- info: 'SvelteElements.Pkg00Front20.views_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.views_legacy

/-- info: 'SvelteElements.Pkg00Front20.runes_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.runes_false

/-- info: 'SvelteElements.Pkg00Front20.arg_codes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.arg_codes

/-- info: 'SvelteElements.Pkg00Front20.place_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.place_code

/-- info: 'SvelteElements.Pkg00Front20.call_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.call_codes

/-- info: 'SvelteElements.Pkg00Front20.early_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.early_legacy

/-- info: 'SvelteElements.Pkg00Front20.legacy_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.legacy_selected

/-- info: 'SvelteElements.Pkg00Front20.runesOnly_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.runesOnly_name

/-- info: 'SvelteElements.Pkg00Front20.early_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.early_module

/-- info: 'SvelteElements.Pkg00Front20.legacy_not_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.legacy_not_rejected

/-- info: 'SvelteElements.Pkg00Front20.early_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.early_space

/-- info: 'SvelteElements.Pkg00Front20.early_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.early_sequence

/-- info: 'SvelteElements.Pkg00Front20.rejected_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.rejected_early

/-- info: 'SvelteElements.Pkg00Front20.legacy_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.legacy_space

/-- info: 'SvelteElements.Pkg00Front20.legacy_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.legacy_sequence

/-- info: 'SvelteElements.Pkg00Front20.reach_transGen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.reach_transGen

/-- info: 'SvelteElements.Pkg00Front20.order_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.order_exists

/-- info: 'SvelteElements.Pkg00Front20.Marks.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.Marks.same

/-- info: 'SvelteElements.Pkg00Front20.Marks.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.Marks.trans

/-- info: 'SvelteElements.Pkg00Front20.Marks.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.Marks.after

/-- info: 'SvelteElements.Pkg00Front20.marks_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_store

/-- info: 'SvelteElements.Pkg00Front20.marks_invalidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_invalidate

/-- info: 'SvelteElements.Pkg00Front20.marks_foldB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_foldB

/-- info: 'SvelteElements.Pkg00Front20.marks_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_mutation

/-- info: 'SvelteElements.Pkg00Front20.marks_execOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_execOp

/-- info: 'SvelteElements.Pkg00Front20.marks_foldOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_foldOps

/-- info: 'SvelteElements.Pkg00Front20.marks_callProc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_callProc

/-- info: 'SvelteElements.Pkg00Front20.marks_fire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.marks_fire

/-- info: 'SvelteElements.Pkg00Front20.body_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.body_writes

/-- info: 'SvelteElements.Pkg00Front20.body_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.body_form

/-- info: 'SvelteElements.Pkg00Front20.runEffect_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.runEffect_later

/-- info: 'SvelteElements.Pkg00Front20.runEffect_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.runEffect_dirty

/-- info: 'SvelteElements.Pkg00Front20.visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.visit

/-- info: 'SvelteElements.Pkg00Front20.visit_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.visit_all

/-- info: 'SvelteElements.Pkg00Front20.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.flush_runs

/-- info: 'SvelteElements.Pkg00Front20.legacy_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.legacy_program

/-- info: 'SvelteElements.Pkg00Front20.Legacy.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.Legacy.order

/-- info: 'SvelteElements.Pkg00Front20.statements_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.statements_mount

/-- info: 'SvelteElements.Pkg00Front20.statements_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.statements_step

/-- info: 'SvelteElements.Pkg00Front20.statement_runs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.statement_runs_iff

/-- info: 'SvelteElements.Pkg00Front20.template_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.template_mount

/-- info: 'SvelteElements.Pkg00Front20.template_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.template_step

/-- info: 'SvelteElements.Pkg00Front20.template_invalidated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front20.template_invalidated
