/-
  Annex D.5 (SvelteStatic): axiom audit of the package 00-front-13, in the form of
  sec-annex-d-lean-checking. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
-/
import SvelteStatic.Pkg00Front13Main

/-- info: 'SvelteStatic.Pkg00Front13.hits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.hits_eq

/-- info: 'SvelteStatic.Pkg00Front13.mem_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_occ

/-- info: 'SvelteStatic.Pkg00Front13.occ_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.occ_congr

/-- info: 'SvelteStatic.Pkg00Front13.nodup_map_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.nodup_map_on

/-- info: 'SvelteStatic.Pkg00Front13.occ_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.occ_nodup

/-- info: 'SvelteStatic.Pkg00Front13.mem_elems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_elems

/-- info: 'SvelteStatic.Pkg00Front13.mem_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_attrs

/-- info: 'SvelteStatic.Pkg00Front13.mem_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_dirs

/-- info: 'SvelteStatic.Pkg00Front13.hostB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.hostB_iff

/-- info: 'SvelteStatic.Pkg00Front13.regularB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.regularB_iff

/-- info: 'SvelteStatic.Pkg00Front13.runesB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.runesB_iff

/-- info: 'SvelteStatic.Pkg00Front13.avoidIs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.avoidIs_eq

/-- info: 'SvelteStatic.Pkg00Front13.illegalColon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.illegalColon_eq

/-- info: 'SvelteStatic.Pkg00Front13.propertyName_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.propertyName_eq

/-- info: 'SvelteStatic.Pkg00Front13.quotedB_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.quotedB_iff

/-- info: 'SvelteStatic.Pkg00Front13.quoted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.quoted_eq

/-- info: 'SvelteStatic.Pkg00Front13.globalEvent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.globalEvent_eq

/-- info: 'SvelteStatic.Pkg00Front13.selfClosing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.selfClosing_eq

/-- info: 'SvelteStatic.Pkg00Front13.unusedImportB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.unusedImportB_iff

/-- info: 'SvelteStatic.Pkg00Front13.lowercase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.lowercase_eq

/-- info: 'SvelteStatic.Pkg00Front13.slotDeprecated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.slotDeprecated_eq

/-- info: 'SvelteStatic.Pkg00Front13.specialDeprecated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.specialDeprecated_eq

/-- info: 'SvelteStatic.Pkg00Front13.invalidThis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.invalidThis_eq

/-- info: 'SvelteStatic.Pkg00Front13.onDeprecated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.onDeprecated_eq

/-- info: 'SvelteStatic.Pkg00Front13.restBinding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.restBinding_iff

/-- info: 'SvelteStatic.Pkg00Front13.bindRest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.bindRest_eq

/-- info: 'SvelteStatic.Pkg00Front13.placementSsr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.placementSsr_eq

/-- info: 'SvelteStatic.Pkg00Front13.mem_clausesOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_clausesOf

/-- info: 'SvelteStatic.Pkg00Front13.mem_clauseFragments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_clauseFragments

/-- info: 'SvelteStatic.Pkg00Front13.blockEmpty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.blockEmpty_eq

/-- info: 'SvelteStatic.Pkg00Front13.scriptAttribute_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.scriptAttribute_eq

/-- info: 'SvelteStatic.Pkg00Front13.scriptContext_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.scriptContext_eq

/-- info: 'SvelteStatic.Pkg00Front13.optionsAttribute_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.optionsAttribute_eq

/-- info: 'SvelteStatic.Pkg00Front13.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.run_append

/-- info: 'SvelteStatic.Pkg00Front13.mem_closeSites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_closeSites

/-- info: 'SvelteStatic.Pkg00Front13.named_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.named_iff

/-- info: 'SvelteStatic.Pkg00Front13.implicitlyClosed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.implicitlyClosed_eq

/-- info: 'SvelteStatic.Pkg00Front13.token_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.token_count

/-- info: 'SvelteStatic.Pkg00Front13.elementWarnings_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.elementWarnings_count

/-- info: 'SvelteStatic.Pkg00Front13.count_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.count_const

/-- info: 'SvelteStatic.Pkg00Front13.a11yHits_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.a11yHits_count

/-- info: 'SvelteStatic.Pkg00Front13.runCount_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.runCount_spec

/-- info: 'SvelteStatic.Pkg00Front13.bidi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.bidi_eq

/-- info: 'SvelteStatic.Pkg00Front13.bidiM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.bidiM_eq

/-- info: 'SvelteStatic.Pkg00Front13.mem_evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_evals

/-- info: 'SvelteStatic.Pkg00Front13.wordHits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.wordHits_eq

/-- info: 'SvelteStatic.Pkg00Front13.mem_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_reads

/-- info: 'SvelteStatic.Pkg00Front13.propB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.propB_iff

/-- info: 'SvelteStatic.Pkg00Front13.placeB_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.placeB_iff

/-- info: 'SvelteStatic.Pkg00Front13.referencedLocally_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.referencedLocally_eq

/-- info: 'SvelteStatic.Pkg00Front13.nonReactive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.nonReactive_eq

/-- info: 'SvelteStatic.Pkg00Front13.mem_nodesD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_nodesD

/-- info: 'SvelteStatic.Pkg00Front13.mem_deepNodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_deepNodes

/-- info: 'SvelteStatic.Pkg00Front13.inlineClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.inlineClass_eq

/-- info: 'SvelteStatic.Pkg00Front13.nestedClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.nestedClass_eq

/-- info: 'SvelteStatic.Pkg00Front13.mem_placedNodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.mem_placedNodes

/-- info: 'SvelteStatic.Pkg00Front13.misplacedLabel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.misplacedLabel_eq

/-- info: 'SvelteStatic.Pkg00Front13.moduleDependency_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.moduleDependency_eq

/-- info: 'SvelteStatic.Pkg00Front13.unusedExport_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.unusedExport_eq

/-- info: 'SvelteStatic.Pkg00Front13.storeConflict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.storeConflict_eq

/-- info: 'SvelteStatic.Pkg00Front13.creation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.creation_eq

/-- info: 'SvelteStatic.Pkg00Front13.creationM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.creationM_eq

/-- info: 'SvelteStatic.Pkg00Front13.customProps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.customProps_eq

/-- info: 'SvelteStatic.Pkg00Front13.times_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.times_append

/-- info: 'SvelteStatic.Pkg00Front13.times_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.times_pos

/-- info: 'SvelteStatic.Pkg00Front13.times_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.times_filter

/-- info: 'SvelteStatic.Pkg00Front13.times_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.times_nodup

/-- info: 'SvelteStatic.Pkg00Front13.times_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.times_label

/-- info: 'SvelteStatic.Pkg00Front13.unfoldTable_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.unfoldTable_times

/-- info: 'SvelteStatic.Pkg00Front13.table_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.table_eq

/-- info: 'SvelteStatic.Pkg00Front13.a11yNamed_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.a11yNamed_name

/-- info: 'SvelteStatic.Pkg00Front13.a11yNamed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.a11yNamed_iff

/-- info: 'SvelteStatic.Pkg00Front13.a11y_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.a11y_times

/-- info: 'SvelteStatic.Pkg00Front13.raw_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.raw_times

/-- info: 'SvelteStatic.Pkg00Front13.lookupAll_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.lookupAll_code

/-- info: 'SvelteStatic.Pkg00Front13.clauses_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.clauses_codes

/-- info: 'SvelteStatic.Pkg00Front13.occurrences_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.occurrences_code

/-- info: 'SvelteStatic.Pkg00Front13.kept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.kept_iff

/-- info: 'SvelteStatic.Pkg00Front13.tableM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.tableM_eq

/-- info: 'SvelteStatic.Pkg00Front13.rawM_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.rawM_times

/-- info: 'SvelteStatic.Pkg00Front13.occurrencesM_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.occurrencesM_code

/-- info: 'SvelteStatic.Pkg00Front13.known_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.known_code

/-- info: 'SvelteStatic.Pkg00Front13.source_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front13.source_runes
