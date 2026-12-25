/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: axiom audit of the theorems of the package
  (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg18SsrHydration05Examples

/-- info: 'SvelteSSR.Pkg18SsrHydration05.HydL.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.HydL.cons

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Bal.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Bal.append

/-- info: 'SvelteSSR.Pkg18SsrHydration05.ser_bal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.ser_bal

/-- info: 'SvelteSSR.Pkg18SsrHydration05.serL_bal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.serL_bal

/-- info: 'SvelteSSR.Pkg18SsrHydration05.dropTexts_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.dropTexts_of

/-- info: 'SvelteSSR.Pkg18SsrHydration05.ser_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.ser_head

/-- info: 'SvelteSSR.Pkg18SsrHydration05.serL_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.serL_head

/-- info: 'SvelteSSR.Pkg18SsrHydration05.inst_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.inst_fresh

/-- info: 'SvelteSSR.Pkg18SsrHydration05.instL_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.instL_fresh

/-- info: 'SvelteSSR.Pkg18SsrHydration05.claimHtml_ser' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.claimHtml_ser

/-- info: 'SvelteSSR.Pkg18SsrHydration05.inst_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.inst_srv

/-- info: 'SvelteSSR.Pkg18SsrHydration05.instL_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.instL_srv

/-- info: 'SvelteSSR.Pkg18SsrHydration05.dropTexts_texts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.dropTexts_texts

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Split.dropTexts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Split.dropTexts

/-- info: 'SvelteSSR.Pkg18SsrHydration05.skip_texts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.skip_texts

/-- info: 'SvelteSSR.Pkg18SsrHydration05.SplitR.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.SplitR.bind

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Split.skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Split.skip

/-- info: 'SvelteSSR.Pkg18SsrHydration05.units_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.units_append

/-- info: 'SvelteSSR.Pkg18SsrHydration05.SplitC.close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.SplitC.close

/-- info: 'SvelteSSR.Pkg18SsrHydration05.SplitC.openC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.SplitC.openC

/-- info: 'SvelteSSR.Pkg18SsrHydration05.SplitC.uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.SplitC.uid

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Split.html' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Split.html

/-- info: 'SvelteSSR.Pkg18SsrHydration05.inst_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.inst_split

/-- info: 'SvelteSSR.Pkg18SsrHydration05.instL_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.instL_split

/-- info: 'SvelteSSR.Pkg18SsrHydration05.bindR_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.bindR_some

/-- info: 'SvelteSSR.Pkg18SsrHydration05.useCbs_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.useCbs_strip

/-- info: 'SvelteSSR.Pkg18SsrHydration05.effCbs_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.effCbs_strip

/-- info: 'SvelteSSR.Pkg18SsrHydration05.map_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.map_pair

/-- info: 'SvelteSSR.Pkg18SsrHydration05.inst_cbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.inst_cbs

/-- info: 'SvelteSSR.Pkg18SsrHydration05.instL_cbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.instL_cbs

/-- info: 'SvelteSSR.Pkg18SsrHydration05.lookup_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.lookup_remove

/-- info: 'SvelteSSR.Pkg18SsrHydration05.keeps_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.keeps_ne

/-- info: 'SvelteSSR.Pkg18SsrHydration05.applyOne_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.applyOne_other

/-- info: 'SvelteSSR.Pkg18SsrHydration05.applyOne_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.applyOne_self

/-- info: 'SvelteSSR.Pkg18SsrHydration05.applyOne_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.applyOne_keep

/-- info: 'SvelteSSR.Pkg18SsrHydration05.applyOne_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.applyOne_warn

/-- info: 'SvelteSSR.Pkg18SsrHydration05.foldl_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.foldl_other

/-- info: 'SvelteSSR.Pkg18SsrHydration05.foldl_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.foldl_self

/-- info: 'SvelteSSR.Pkg18SsrHydration05.foldl_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.foldl_keep

/-- info: 'SvelteSSR.Pkg18SsrHydration05.shown_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.shown_keeps

/-- info: 'SvelteSSR.Pkg18SsrHydration05.foldl_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.foldl_warn

/-- info: 'SvelteSSR.Pkg18SsrHydration05.upsert_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.upsert_keys

/-- info: 'SvelteSSR.Pkg18SsrHydration05.upsert_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.upsert_nodup

/-- info: 'SvelteSSR.Pkg18SsrHydration05.foldl_upsert_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.foldl_upsert_nodup

/-- info: 'SvelteSSR.Pkg18SsrHydration05.entries_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.entries_nodup

/-- info: 'SvelteSSR.Pkg18SsrHydration05.mem_upsert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.mem_upsert

/-- info: 'SvelteSSR.Pkg18SsrHydration05.mem_upsert_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.mem_upsert_ne

/-- info: 'SvelteSSR.Pkg18SsrHydration05.foldl_upsert_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.foldl_upsert_mem

/-- info: 'SvelteSSR.Pkg18SsrHydration05.entries_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.entries_mem

/-- info: 'SvelteSSR.Pkg18SsrHydration05.drops_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.drops_input

/-- info: 'SvelteSSR.Pkg18SsrHydration05.applyAll_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.applyAll_shown

/-- info: 'SvelteSSR.Pkg18SsrHydration05.applyAll_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.applyAll_warn

/-- info: 'SvelteSSR.Pkg18SsrHydration05.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.repair

/-- info: 'SvelteSSR.Pkg18SsrHydration05.created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.created

/-- info: 'SvelteSSR.Pkg18SsrHydration05.findStart_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.findStart_append

/-- info: 'SvelteSSR.Pkg18SsrHydration05.findStart_texts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.findStart_texts

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Split.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Split.start

/-- info: 'SvelteSSR.Pkg18SsrHydration05.hydrate_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.hydrate_srv

/-- info: 'SvelteSSR.Pkg18SsrHydration05.hydrate_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.hydrate_succeeds

/-- info: 'SvelteSSR.Pkg18SsrHydration05.atL_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.atL_nil

/-- info: 'SvelteSSR.Pkg18SsrHydration05.HydL.at_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.HydL.at_

/-- info: 'SvelteSSR.Pkg18SsrHydration05.HydL.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.HydL.total

/-- info: 'SvelteSSR.Pkg18SsrHydration05.attribute_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.attribute_repair

/-- info: 'SvelteSSR.Pkg18SsrHydration05.at_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.at_nil

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Warns.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Warns.cons

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Warns.kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Warns.kids

/-- info: 'SvelteSSR.Pkg18SsrHydration05.false_or_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.false_or_iff

/-- info: 'SvelteSSR.Pkg18SsrHydration05.HydL.warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.HydL.warns

/-- info: 'SvelteSSR.Pkg18SsrHydration05.warns_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.warns_root

/-- info: 'SvelteSSR.Pkg18SsrHydration05.local_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.local_attr

/-- info: 'SvelteSSR.Pkg18SsrHydration05.local_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.local_html

/-- info: 'SvelteSSR.Pkg18SsrHydration05.attribute_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.attribute_warning

/-- info: 'SvelteSSR.Pkg18SsrHydration05.html_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.html_warning

/-- info: 'SvelteSSR.Pkg18SsrHydration05.html_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.html_no_warning

/-- info: 'SvelteSSR.Pkg18SsrHydration05.no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.no_warning

/-- info: 'SvelteSSR.Pkg18SsrHydration05.hydrate_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.hydrate_split

/-- info: 'SvelteSSR.Pkg18SsrHydration05.upd_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.upd_at

/-- info: 'SvelteSSR.Pkg18SsrHydration05.updL_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.updL_at

/-- info: 'SvelteSSR.Pkg18SsrHydration05.srv_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.srv_text

/-- info: 'SvelteSSR.Pkg18SsrHydration05.srvL_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.srvL_text

/-- info: 'SvelteSSR.Pkg18SsrHydration05.text_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.text_split

/-- info: 'SvelteSSR.Pkg18SsrHydration05.props_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.props_id

/-- info: 'SvelteSSR.Pkg18SsrHydration05.cbs_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.cbs_at

/-- info: 'SvelteSSR.Pkg18SsrHydration05.cbsL_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.cbsL_at

/-- info: 'SvelteSSR.Pkg18SsrHydration05.flushRuns_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.flushRuns_of

/-- info: 'SvelteSSR.Pkg18SsrHydration05.effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.effects

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Split.reflN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Split.reflN

/-- info: 'SvelteSSR.Pkg18SsrHydration05.Split.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.Split.refl

/-- info: 'SvelteSSR.Pkg18SsrHydration05.holds_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.holds_self

/-- info: 'SvelteSSR.Pkg18SsrHydration05.long_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.long_first

/-- info: 'SvelteSSR.Pkg18SsrHydration05.split_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration05.split_two
