/-
  Annex D.5 (SvelteStatic): axiom audit of the theorems of the rows 01, 02, 03 and Annex C part of
  the model (SvelteStatic/RowsConstRef.lean, SvelteStatic/RowsEsAgree.lean,
  sec-annex-d-static-rows). Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  these files is listed here, in its order.
-/
import SvelteStatic.RowsConstRef
import SvelteStatic.RowsEsAgree

open SvelteCore SvelteStatic SvelteStatic.Rows

/-- info: 'SvelteStatic.Rows.elemIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elemIn_mono

/-- info: 'SvelteStatic.Rows.visitNodes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms visitNodes_sub

/-- info: 'SvelteStatic.Rows.visitBranches_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms visitBranches_sub

/-- info: 'SvelteStatic.Rows.visit_of_elemIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms visit_of_elemIn

/-- info: 'SvelteStatic.Rows.fromElem_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fromElem_mono

/-- info: 'SvelteStatic.Rows.elemIn_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elemIn_of_visit

/-- info: 'SvelteStatic.Rows.mem_snippetsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_snippetsOf

/-- info: 'SvelteStatic.Rows.mem_contentDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_contentDecls

/-- info: 'SvelteStatic.Rows.mem_visitConstRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_visitConstRefs

/-- info: 'SvelteStatic.Rows.constRefSpans_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constRefSpans_iff

/-- info: 'SvelteStatic.Rows.constRefSpans_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constRefSpans_sync

/-- info: 'SvelteStatic.Rows.span_eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span_eq_of_beq

/-- info: 'SvelteStatic.Rows.span_beq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span_beq_self

/-- info: 'SvelteStatic.Rows.kind_eq_of_beq' does not depend on any axioms -/
#guard_msgs in #print axioms kind_eq_of_beq

/-- info: 'SvelteStatic.Rows.kind_beq_self' does not depend on any axioms -/
#guard_msgs in #print axioms kind_beq_self

/-- info: 'SvelteStatic.Rows.tag_eq_of_beq' does not depend on any axioms -/
#guard_msgs in #print axioms tag_eq_of_beq

/-- info: 'SvelteStatic.Rows.tag_beq_self' does not depend on any axioms -/
#guard_msgs in #print axioms tag_beq_self

/-- info: 'SvelteStatic.Rows.scopeId_eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scopeId_eq_of_beq

/-- info: 'SvelteStatic.Rows.scopeId_beq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scopeId_beq_self

/-- info: 'SvelteStatic.Rows.fragment?_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragment?_some

/-- info: 'SvelteStatic.Rows.find?_map_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms find?_map_keep

/-- info: 'SvelteStatic.Rows.derive_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms derive_fragment

/-- info: 'SvelteStatic.Rows.derived_declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms derived_declarations

/-- info: 'SvelteStatic.Rows.derived_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms derived_references

/-- info: 'SvelteStatic.Rows.analysis_refOcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analysis_refOcc

/-- info: 'SvelteStatic.Rows.checkEs_assign_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkEs_assign_constant

/-- info: 'SvelteStatic.Rows.itemOcc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms itemOcc_mem

/-- info: 'SvelteStatic.Rows.resolve_instance_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_instance_declared

/-- info: 'SvelteStatic.Rows.checkEs_assign_script_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkEs_assign_script_constant

/-- info: 'SvelteStatic.Rows.checkEs_assign_eachItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkEs_assign_eachItem

/-- info: 'SvelteStatic.Rows.derived_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms derived_forAwait

/-- info: 'SvelteStatic.Rows.checkEs_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkEs_forAwait

/-- info: 'SvelteStatic.Rows.mem_scopeList_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_scopeList_foldl

/-- info: 'SvelteStatic.Rows.mem_scopeList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_scopeList

/-- info: 'SvelteStatic.Rows.scopeNumber_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scopeNumber_inj

