/-
  Annex D.5 (SvelteStatic): axiom audit of the package 00-front-09, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import SvelteStatic.Pkg00Front09Scenarios

/-- info: 'SvelteStatic.Pkg00Front09.stripPrefix_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.stripPrefix_append

/-- info: 'SvelteStatic.Pkg00Front09.codeForm_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.codeForm_chars

/-- info: 'SvelteStatic.Pkg00Front09.takeWhile_stop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.takeWhile_stop

/-- info: 'SvelteStatic.Pkg00Front09.firstCode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.firstCode_of

/-- info: 'SvelteStatic.Pkg00Front09.code_of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.code_of_error

/-- info: 'SvelteStatic.Pkg00Front09.code_of_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.code_of_warning

/-- info: 'SvelteStatic.Pkg00Front09.entry_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.entry_mem

/-- info: 'SvelteStatic.Pkg00Front09.warnsIn_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.warnsIn_mem

/-- info: 'SvelteStatic.Pkg00Front09.isError_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.isError_mem

/-- info: 'SvelteStatic.Pkg00Front09.devOnly_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.devOnly_prod

/-- info: 'SvelteStatic.Pkg00Front09.devOnly_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.devOnly_dev

/-- info: 'SvelteStatic.Pkg00Front09.warnings_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.warnings_form

/-- info: 'SvelteStatic.Pkg00Front09.errors_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.errors_form

/-- info: 'SvelteStatic.Pkg00Front09.read_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.read_perform

/-- info: 'SvelteStatic.Pkg00Front09.read_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.read_trace

/-- info: 'SvelteStatic.Pkg00Front09.newWarns_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.newWarns_of

/-- info: 'SvelteStatic.Pkg00Front09.newWarns_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.newWarns_keep

/-- info: 'SvelteStatic.Pkg00Front09.console_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.console_new

/-- info: 'SvelteStatic.Pkg00Front09.equality_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.equality_new

/-- info: 'SvelteStatic.Pkg00Front09.equalityExpr_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.equalityExpr_strict

/-- info: 'SvelteStatic.Pkg00Front09.operator_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.operator_new

/-- info: 'SvelteStatic.Pkg00Front09.search_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.search_new

/-- info: 'SvelteStatic.Pkg00Front09.kw_bind'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_bind'

/-- info: 'SvelteStatic.Pkg00Front09.kw_warnless' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_warnless

/-- info: 'SvelteStatic.Pkg00Front09.kw_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_initial

/-- info: 'SvelteStatic.Pkg00Front09.kw_phas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_phas

/-- info: 'SvelteStatic.Pkg00Front09.kw_pgop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_pgop

/-- info: 'SvelteStatic.Pkg00Front09.kw_presentKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_presentKeys

/-- info: 'SvelteStatic.Pkg00Front09.kw_addedKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_addedKeys

/-- info: 'SvelteStatic.Pkg00Front09.kw_pownKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_pownKeys

/-- info: 'SvelteStatic.Pkg00Front09.kw_vHas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_vHas

/-- info: 'SvelteStatic.Pkg00Front09.kw_vOwnKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_vOwnKeys

/-- info: 'SvelteStatic.Pkg00Front09.kw_vGop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_vGop

/-- info: 'SvelteStatic.Pkg00Front09.kw_vKeys_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_vKeys_go

/-- info: 'SvelteStatic.Pkg00Front09.kw_vKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_vKeys

/-- info: 'SvelteStatic.Pkg00Front09.kw_allocObj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_allocObj

/-- info: 'SvelteStatic.Pkg00Front09.kw_fillObj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_fillObj

/-- info: 'SvelteStatic.Pkg00Front09.kw_cloneIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_cloneIdx

/-- info: 'SvelteStatic.Pkg00Front09.kw_cloneKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_cloneKeys

/-- info: 'SvelteStatic.Pkg00Front09.kw_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_clone

/-- info: 'SvelteStatic.Pkg00Front09.snapshot_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.snapshot_new

/-- info: 'SvelteStatic.Pkg00Front09.asDev_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.asDev_eq

/-- info: 'SvelteStatic.Pkg00Front09.mutation_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.mutation_new

/-- info: 'SvelteStatic.Pkg00Front09.binding_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.binding_new

/-- info: 'SvelteStatic.Pkg00Front09.kw_untrack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_untrack

/-- info: 'SvelteStatic.Pkg00Front09.kw_assignMember' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_assignMember

/-- info: 'SvelteStatic.Pkg00Front09.assign_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.assign_new

/-- info: 'SvelteStatic.Pkg00Front09.bindRuns_warned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.bindRuns_warned

/-- info: 'SvelteStatic.Pkg00Front09.binding_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.binding_check

/-- info: 'SvelteStatic.Pkg00Front09.site_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.site_check

/-- info: 'SvelteStatic.Pkg00Front09.plain_no_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.plain_no_deps

/-- info: 'SvelteStatic.Pkg00Front09.proxy_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.proxy_deps

/-- info: 'SvelteStatic.Pkg00Front09.lookup_applyOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.lookup_applyOne

/-- info: 'SvelteStatic.Pkg00Front09.foldl_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.foldl_count

/-- info: 'SvelteStatic.Pkg00Front09.applyAll_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.applyAll_count

/-- info: 'SvelteStatic.Pkg00Front09.differs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.differs_iff

/-- info: 'SvelteStatic.Pkg00Front09.html_emits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.html_emits

/-- info: 'SvelteStatic.Pkg00Front09.hydL_diffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.hydL_diffs

/-- info: 'SvelteStatic.Pkg00Front09.hydrate_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.hydrate_new

/-- info: 'SvelteStatic.Pkg00Front09.attr_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.attr_new

/-- info: 'SvelteStatic.Pkg00Front09.html_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.html_new

/-- info: 'SvelteStatic.Pkg00Front09.mismatch_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.mismatch_new

/-- info: 'SvelteStatic.Pkg00Front09.slide_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.slide_new

/-- info: 'SvelteStatic.Pkg00Front09.mounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.mounted_iff

/-- info: 'SvelteStatic.Pkg00Front09.unmount_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.unmount_new

/-- info: 'SvelteStatic.Pkg00Front09.afterResets_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.afterResets_eq

/-- info: 'SvelteStatic.Pkg00Front09.reset_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.reset_new

/-- info: 'SvelteStatic.Pkg00Front09.raw_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.raw_new

/-- info: 'SvelteStatic.Pkg00Front09.hydratableCli_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.hydratableCli_warns

/-- info: 'SvelteStatic.Pkg00Front09.void_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.void_new

/-- info: 'SvelteStatic.Pkg00Front09.Adds.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.Adds.keep

/-- info: 'SvelteStatic.Pkg00Front09.Adds.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.Adds.bind

/-- info: 'SvelteStatic.Pkg00Front09.Adds.bind'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.Adds.bind'

/-- info: 'SvelteStatic.Pkg00Front09.Adds.warn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.Adds.warn

/-- info: 'SvelteStatic.Pkg00Front09.Adds.ite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.Adds.ite

/-- info: 'SvelteStatic.Pkg00Front09.Adds.new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.Adds.new

/-- info: 'SvelteStatic.Pkg00Front09.adds_console' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_console

/-- info: 'SvelteStatic.Pkg00Front09.adds_equality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_equality

/-- info: 'SvelteStatic.Pkg00Front09.kw_readAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_readAll

/-- info: 'SvelteStatic.Pkg00Front09.kw_searchA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_searchA

/-- info: 'SvelteStatic.Pkg00Front09.search_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.search_any

/-- info: 'SvelteStatic.Pkg00Front09.adds_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_search

/-- info: 'SvelteStatic.Pkg00Front09.adds_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_snapshot

/-- info: 'SvelteStatic.Pkg00Front09.adds_mutation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_mutation

/-- info: 'SvelteStatic.Pkg00Front09.adds_binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_binding

/-- info: 'SvelteStatic.Pkg00Front09.adds_assign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_assign

/-- info: 'SvelteStatic.Pkg00Front09.adds_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.adds_check

/-- info: 'SvelteStatic.Pkg00Front09.foldl_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.foldl_quiet

/-- info: 'SvelteStatic.Pkg00Front09.applyAll_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.applyAll_quiet

/-- info: 'SvelteStatic.Pkg00Front09.bindR_warns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.bindR_warns

/-- info: 'SvelteStatic.Pkg00Front09.claimUid_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.claimUid_warns

/-- info: 'SvelteStatic.Pkg00Front09.inst_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.inst_quiet

/-- info: 'SvelteStatic.Pkg00Front09.instL_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.instL_quiet

/-- info: 'SvelteStatic.Pkg00Front09.hydrate_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.hydrate_quiet

/-- info: 'SvelteStatic.Pkg00Front09.waterfall_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.waterfall_quiet

/-- info: 'SvelteStatic.Pkg00Front09.getM_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.getM_state

/-- info: 'SvelteStatic.Pkg00Front09.touch_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.touch_eq

/-- info: 'SvelteStatic.Pkg00Front09.touch_aborted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.touch_aborted

/-- info: 'SvelteStatic.Pkg00Front09.unresolved_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.unresolved_all

/-- info: 'SvelteStatic.Pkg00Front09.mem_when' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.mem_when

/-- info: 'SvelteStatic.Pkg00Front09.run_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.run_allowed

/-- info: 'SvelteStatic.Pkg00Front09.trace_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.trace_allowed

/-- info: 'SvelteStatic.Pkg00Front09.no_implementation_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.no_implementation_warnings

/-- info: 'SvelteStatic.Pkg00Front09.dev_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.dev_only

/-- info: 'SvelteStatic.Pkg00Front09.runtime_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.runtime_warning

/-- info: 'SvelteStatic.Pkg00Front09.runtime_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.runtime_error

/-- info: 'SvelteStatic.Pkg00Front09.occ_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.occ_true

/-- info: 'SvelteStatic.Pkg00Front09.occ_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.occ_false

/-- info: 'SvelteStatic.Pkg00Front09.of_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.of_dev

/-- info: 'SvelteStatic.Pkg00Front09.of_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.of_both

/-- info: 'SvelteStatic.Pkg00Front09.of_when' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.of_when

/-- info: 'SvelteStatic.Pkg00Front09.inertOf_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.inertOf_none

/-- info: 'SvelteStatic.Pkg00Front09.handler_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.handler_none

/-- info: 'SvelteStatic.Pkg00Front09.nodup_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.nodup_filter

/-- info: 'SvelteStatic.Pkg00Front09.diffs_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.diffs_codes

/-- info: 'SvelteStatic.Pkg00Front09.diffsL_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.diffsL_codes

/-- info: 'SvelteStatic.Pkg00Front09.filter_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.filter_dev

/-- info: 'SvelteStatic.Pkg00Front09.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.exact

/-- info: 'SvelteStatic.Pkg00Front09.program_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.program_exact

/-- info: 'SvelteStatic.Pkg00Front09.warning_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.warning_code

/-- info: 'SvelteStatic.Pkg00Front09.no_other_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.no_other_warnings

/-- info: 'SvelteStatic.Pkg00Front09.dev_diagnostics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.dev_diagnostics

/-- info: 'SvelteStatic.Pkg00Front09.env_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.env_silent

/-- info: 'SvelteStatic.Pkg00Front09.kw_prop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.kw_prop

/-- info: 'SvelteStatic.Pkg00Front09.case_console' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_console

/-- info: 'SvelteStatic.Pkg00Front09.case_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_compare

/-- info: 'SvelteStatic.Pkg00Front09.case_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_search

/-- info: 'SvelteStatic.Pkg00Front09.case_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_snapshot

/-- info: 'SvelteStatic.Pkg00Front09.case_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_binding

/-- info: 'SvelteStatic.Pkg00Front09.case_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_check

/-- info: 'SvelteStatic.Pkg00Front09.case_checkProxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_checkProxy

/-- info: 'SvelteStatic.Pkg00Front09.case_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_mutation

/-- info: 'SvelteStatic.Pkg00Front09.case_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_assign

/-- info: 'SvelteStatic.Pkg00Front09.case_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_inert

/-- info: 'SvelteStatic.Pkg00Front09.case_unwritten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_unwritten

/-- info: 'SvelteStatic.Pkg00Front09.case_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_loss

/-- info: 'SvelteStatic.Pkg00Front09.case_fall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_fall

/-- info: 'SvelteStatic.Pkg00Front09.setS_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.setS_value

/-- info: 'SvelteStatic.Pkg00Front09.case_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_handler

/-- info: 'SvelteStatic.Pkg00Front09.case_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_select

/-- info: 'SvelteStatic.Pkg00Front09.case_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_slide

/-- info: 'SvelteStatic.Pkg00Front09.case_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_unmount

/-- info: 'SvelteStatic.Pkg00Front09.case_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_reset

/-- info: 'SvelteStatic.Pkg00Front09.case_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_raw

/-- info: 'SvelteStatic.Pkg00Front09.case_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_void

/-- info: 'SvelteStatic.Pkg00Front09.case_hydrateOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_hydrateOf

/-- info: 'SvelteStatic.Pkg00Front09.case_hydration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_hydration

/-- info: 'SvelteStatic.Pkg00Front09.case_hydrationEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_hydrationEmpty

/-- info: 'SvelteStatic.Pkg00Front09.case_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_mismatch

/-- info: 'SvelteStatic.Pkg00Front09.case_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_missing

/-- info: 'SvelteStatic.Pkg00Front09.case_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_unresolved

/-- info: 'SvelteStatic.Pkg00Front09.case_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.case_legacy

/-- info: 'SvelteStatic.Pkg00Front09.scenarios_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.scenarios_cases

/-- info: 'SvelteStatic.Pkg00Front09.raw_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.raw_text

/-- info: 'SvelteStatic.Pkg00Front09.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front09.covered
