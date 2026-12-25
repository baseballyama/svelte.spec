/-
  Annex D.5 (SvelteStatic), package 04-state-04: the axioms of every theorem of the package
  (formal/lean/README.md: only `propext`, `Classical.choice` and `Quot.sound`).
-/
import SvelteStatic.Pkg04State04Command
import SvelteStatic.Pkg04State04Examples

/-- info: 'SvelteStatic.Pkg04State04.ok_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ok_of_check

/-- info: 'SvelteStatic.Pkg04State04.entry_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_method

/-- info: 'SvelteStatic.Pkg04State04.str_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.str_get

/-- info: 'SvelteStatic.Pkg04State04.str_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.str_set

/-- info: 'SvelteStatic.Pkg04State04.str_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.str_method

/-- info: 'SvelteStatic.Pkg04State04.scan_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.scan_eq

/-- info: 'SvelteStatic.Pkg04State04.lookup_append_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.lookup_append_other

/-- info: 'SvelteStatic.Pkg04State04.lookup_setKinds_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.lookup_setKinds_other

/-- info: 'SvelteStatic.Pkg04State04.kindsOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.kindsOf_append

/-- info: 'SvelteStatic.Pkg04State04.mem_kindsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_kindsOf

/-- info: 'SvelteStatic.Pkg04State04.only_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.only_other

/-- info: 'SvelteStatic.Pkg04State04.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.step_ok

/-- info: 'SvelteStatic.Pkg04State04.scanE_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.scanE_iff

/-- info: 'SvelteStatic.Pkg04State04.entry_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_kind

/-- info: 'SvelteStatic.Pkg04State04.scan_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.scan_ok_iff

/-- info: 'SvelteStatic.Pkg04State04.checkMember_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.checkMember_iff

/-- info: 'SvelteStatic.Pkg04State04.bodyDecl_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.bodyDecl_entry

/-- info: 'SvelteStatic.Pkg04State04.clash_field_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.clash_field_left

/-- info: 'SvelteStatic.Pkg04State04.clash_field_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.clash_field_right

/-- info: 'SvelteStatic.Pkg04State04.firstDecls_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.firstDecls_sub

/-- info: 'SvelteStatic.Pkg04State04.firstDecls_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.firstDecls_cover

/-- info: 'SvelteStatic.Pkg04State04.firstDecls_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.firstDecls_apart

/-- info: 'SvelteStatic.Pkg04State04.pairwise_firstDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.pairwise_firstDecls

/-- info: 'SvelteStatic.Pkg04State04.duplicated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.duplicated_iff

/-- info: 'SvelteStatic.Pkg04State04.fieldMember_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.fieldMember_iff

/-- info: 'SvelteStatic.Pkg04State04.ctorOf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ctorOf_iff

/-- info: 'SvelteStatic.Pkg04State04.bodyDecl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.bodyDecl_iff

/-- info: 'SvelteStatic.Pkg04State04.mem_bodyDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_bodyDecls

/-- info: 'SvelteStatic.Pkg04State04.ctorDecl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ctorDecl_iff

/-- info: 'SvelteStatic.Pkg04State04.mem_ctorFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_ctorFields

/-- info: 'SvelteStatic.Pkg04State04.mem_ctorDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_ctorDecls

/-- info: 'SvelteStatic.Pkg04State04.mem_stateDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_stateDecls

/-- info: 'SvelteStatic.Pkg04State04.isCreation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.isCreation_iff

/-- info: 'SvelteStatic.Pkg04State04.outerL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.outerL_append

/-- info: 'SvelteStatic.Pkg04State04.mem_outerL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_outerL

/-- info: 'SvelteStatic.Pkg04State04.outer_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.outer_eq

/-- info: 'SvelteStatic.Pkg04State04.outerKids_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.outerKids_sub

/-- info: 'SvelteStatic.Pkg04State04.mem_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_outer

/-- info: 'SvelteStatic.Pkg04State04.Outer.under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.Outer.under

/-- info: 'SvelteStatic.Pkg04State04.outer_of_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.outer_of_under

/-- info: 'SvelteStatic.Pkg04State04.fieldTarget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.fieldTarget_iff

/-- info: 'SvelteStatic.Pkg04State04.before_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.before_iff

/-- info: 'SvelteStatic.Pkg04State04.mem_earlyAssigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_earlyAssigns

/-- info: 'SvelteStatic.Pkg04State04.mem_earlyFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_earlyFields

/-- info: 'SvelteStatic.Pkg04State04.mem_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_repeated

/-- info: 'SvelteStatic.Pkg04State04.mem_repeatedDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.mem_repeatedDecls

/-- info: 'SvelteStatic.Pkg04State04.pair_sublist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.pair_sublist

/-- info: 'SvelteStatic.Pkg04State04.twice_of_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.twice_of_declares

/-- info: 'SvelteStatic.Pkg04State04.dup_class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.dup_class_iff

/-- info: 'SvelteStatic.Pkg04State04.state_dup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.state_dup_iff

/-- info: 'SvelteStatic.Pkg04State04.invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_iff

/-- info: 'SvelteStatic.Pkg04State04.classErrors_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.classErrors_code

/-- info: 'SvelteStatic.Pkg04State04.classErrors_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.classErrors_nil

/-- info: 'SvelteStatic.Pkg04State04.not_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.not_other

/-- info: 'SvelteStatic.Pkg04State04.program_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.program_iff

/-- info: 'SvelteStatic.Pkg04State04.program_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.program_other

/-- info: 'SvelteStatic.Pkg04State04.runesMode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.runesMode_iff

/-- info: 'SvelteStatic.Pkg04State04.runesClass_of_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.runesClass_of_occ

/-- info: 'SvelteStatic.Pkg04State04.report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.report

/-- info: 'SvelteStatic.Pkg04State04.duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.duplicate

/-- info: 'SvelteStatic.Pkg04State04.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.duplicate_iff

/-- info: 'SvelteStatic.Pkg04State04.invalid_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_assignment

/-- info: 'SvelteStatic.Pkg04State04.invalid_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_field

/-- info: 'SvelteStatic.Pkg04State04.invalid_assignment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_assignment_iff

/-- info: 'SvelteStatic.Pkg04State04.nested_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.nested_accepted

/-- info: 'SvelteStatic.Pkg04State04.nested_function_outer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.nested_function_outer

/-- info: 'SvelteStatic.Pkg04State04.firstDecls_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.firstDecls_insert

/-- info: 'SvelteStatic.Pkg04State04.bodyDecls_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.bodyDecls_insert

/-- info: 'SvelteStatic.Pkg04State04.ctorDecls_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ctorDecls_insert

/-- info: 'SvelteStatic.Pkg04State04.stateDecls_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.stateDecls_insert

/-- info: 'SvelteStatic.Pkg04State04.earlyAssigns_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.earlyAssigns_insert

/-- info: 'SvelteStatic.Pkg04State04.irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.irrelevant

/-- info: 'SvelteStatic.Pkg04State04.fieldDecl_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.fieldDecl_none

/-- info: 'SvelteStatic.Pkg04State04.static_field_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.static_field_irrelevant

/-- info: 'SvelteStatic.Pkg04State04.static_fields_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.static_fields_irrelevant

/-- info: 'SvelteStatic.Pkg04State04.computed_field_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.computed_field_irrelevant

/-- info: 'SvelteStatic.Pkg04State04.field_after_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.field_after_accepted

/-- info: 'SvelteStatic.Pkg04State04.identifier_key_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.identifier_key_accepted

/-- info: 'SvelteStatic.Pkg04State04.no_initializer_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.no_initializer_accepted

/-- info: 'SvelteStatic.Pkg04State04.publicName_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.publicName_head

/-- info: 'SvelteStatic.Pkg04State04.publicName_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.publicName_inj

/-- info: 'SvelteStatic.Pkg04State04.fieldName_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.fieldName_eq_iff

/-- info: 'SvelteStatic.Pkg04State04.slot_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.slot_eq_iff

/-- info: 'SvelteStatic.Pkg04State04.excludes_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.excludes_same

/-- info: 'SvelteStatic.Pkg04State04.slot_static_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.slot_static_ne

/-- info: 'SvelteStatic.Pkg04State04.str_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.str_inj

/-- info: 'SvelteStatic.Pkg04State04.method_not_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.method_not_field

/-- info: 'SvelteStatic.Pkg04State04.entry_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_cases

/-- info: 'SvelteStatic.Pkg04State04.entry_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_field

/-- info: 'SvelteStatic.Pkg04State04.entry_method'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_method'

/-- info: 'SvelteStatic.Pkg04State04.fieldKind_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.fieldKind_ite

/-- info: 'SvelteStatic.Pkg04State04.clash_of_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.clash_of_field

/-- info: 'SvelteStatic.Pkg04State04.excludes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.excludes_iff

/-- info: 'SvelteStatic.Pkg04State04.occupies_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.occupies_entry

/-- info: 'SvelteStatic.Pkg04State04.entry_occupies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_occupies

/-- info: 'SvelteStatic.Pkg04State04.duplicated_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.duplicated_iff'

/-- info: 'SvelteStatic.Pkg04State04.duplicate_class_field_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.duplicate_class_field_iff

/-- info: 'SvelteStatic.Pkg04State04.conflict_of_occupies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.conflict_of_occupies

/-- info: 'SvelteStatic.Pkg04State04.member_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.member_conflict

/-- info: 'SvelteStatic.Pkg04State04.plain_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.plain_conflict

/-- info: 'SvelteStatic.Pkg04State04.accessor_then_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.accessor_then_method

/-- info: 'SvelteStatic.Pkg04State04.accessor_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.accessor_pair

/-- info: 'SvelteStatic.Pkg04State04.static_and_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.static_and_instance

/-- info: 'SvelteStatic.Pkg04State04.no_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.no_conflict

/-- info: 'SvelteStatic.Pkg04State04.methods_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.methods_only

/-- info: 'SvelteStatic.Pkg04State04.two_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.two_fields

/-- info: 'SvelteStatic.Pkg04State04.predeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.predeclared

/-- info: 'SvelteStatic.Pkg04State04.predeclared_no_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.predeclared_no_own

/-- info: 'SvelteStatic.Pkg04State04.accepted_reads_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.accepted_reads_state

/-- info: 'SvelteStatic.Pkg04State04.legacy_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.legacy_none

/-- info: 'SvelteStatic.Pkg04State04.creation_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.creation_of_call

/-- info: 'SvelteStatic.Pkg04State04.placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.placement

/-- info: 'SvelteStatic.Pkg04State04.nothing_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.nothing_at

/-- info: 'SvelteStatic.Pkg04State04.field_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.field_form

/-- info: 'SvelteStatic.Pkg04State04.forms_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.forms_names

/-- info: 'SvelteStatic.Pkg04State04.constructor_occ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.constructor_occ

/-- info: 'SvelteStatic.Pkg04State04.constructor_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.constructor_form

/-- info: 'SvelteStatic.Pkg04State04.single_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.single_field

/-- info: 'SvelteStatic.Pkg04State04.entry_ctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.entry_ctor

/-- info: 'SvelteStatic.Pkg04State04.single_constructor_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.single_constructor_field

/-- info: 'SvelteStatic.Pkg04State04.invalid_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_static

/-- info: 'SvelteStatic.Pkg04State04.invalid_computed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_computed_field

/-- info: 'SvelteStatic.Pkg04State04.invalid_computed_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_computed_member

/-- info: 'SvelteStatic.Pkg04State04.invalid_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_nested

/-- info: 'SvelteStatic.Pkg04State04.invalid_other_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_other_method

/-- info: 'SvelteStatic.Pkg04State04.invalid_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_operator

/-- info: 'SvelteStatic.Pkg04State04.invalid_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_object

/-- info: 'SvelteStatic.Pkg04State04.invalid_chained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.invalid_chained

/-- info: 'SvelteStatic.Pkg04State04.xClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.xClass

/-- info: 'SvelteStatic.Pkg04State04.ex_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_distinct

/-- info: 'SvelteStatic.Pkg04State04.ex_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_dup

/-- info: 'SvelteStatic.Pkg04State04.ex_two_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_two_state

/-- info: 'SvelteStatic.Pkg04State04.ex_two_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_two_plain

/-- info: 'SvelteStatic.Pkg04State04.ex_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_shadow

/-- info: 'SvelteStatic.Pkg04State04.ex_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_early

/-- info: 'SvelteStatic.Pkg04State04.ex_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_nested

/-- info: 'SvelteStatic.Pkg04State04.ex_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_inner

/-- info: 'SvelteStatic.Pkg04State04.ex_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_field

/-- info: 'SvelteStatic.Pkg04State04.ex_field_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_field_accepted

/-- info: 'SvelteStatic.Pkg04State04.ex_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_member

/-- info: 'SvelteStatic.Pkg04State04.ex_member_ctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_member_ctor

/-- info: 'SvelteStatic.Pkg04State04.ex_accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_accessors

/-- info: 'SvelteStatic.Pkg04State04.ex_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_legacy

/-- info: 'SvelteStatic.Pkg04State04.ex_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_pre

/-- info: 'SvelteStatic.Pkg04State04.ex_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_hidden

/-- info: 'SvelteStatic.Pkg04State04.ex_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_static

/-- info: 'SvelteStatic.Pkg04State04.ex_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_computed

/-- info: 'SvelteStatic.Pkg04State04.ex_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_key

/-- info: 'SvelteStatic.Pkg04State04.ex_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_block

/-- info: 'SvelteStatic.Pkg04State04.ex_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_operator

/-- info: 'SvelteStatic.Pkg04State04.ex_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_super

/-- info: 'SvelteStatic.Pkg04State04.ex_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State04.ex_forms
