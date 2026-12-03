/-
  Annex D.7 (SvelteSSR): axiom audit of the files of the serialization of hydratable values and of
  the hydratable table of a render (sec-annex-d-ssr-hydser): `HydSerText.lean`, `HydSer.lean`,
  `HydSerProps.lean`, `HydTable.lean` and `HydTableSer.lean`. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`. Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteSSR.HydSerText
import SvelteSSR.HydSer
import SvelteSSR.HydSerProps
import SvelteSSR.HydTable
import SvelteSSR.HydTableSer

/-- info: 'SvelteSSR.HSer.escC_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.escC_cases

/-- info: 'SvelteSSR.HSer.pStr_q' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pStr_q

/-- info: 'SvelteSSR.HSer.pStr_esc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pStr_esc

/-- info: 'SvelteSSR.HSer.pStr_u' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pStr_u

/-- info: 'SvelteSSR.HSer.pStr_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pStr_plain

/-- info: 'SvelteSSR.HSer.pStr_escS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pStr_escS

/-- info: 'SvelteSSR.HSer.escC_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.escC_safe

/-- info: 'SvelteSSR.HSer.isW_safe' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.HSer.isW_safe

/-- info: 'SvelteSSR.HSer.Safe.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.Safe.append

/-- info: 'SvelteSSR.HSer.Safe.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.Safe.cons

/-- info: 'SvelteSSR.HSer.Safe.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.Safe.nil

/-- info: 'SvelteSSR.HSer.escS_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.escS_safe

/-- info: 'SvelteSSR.HSer.Safe.word' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.HSer.Safe.word

/-- info: 'SvelteSSR.HSer.prE_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.prE_safe

/-- info: 'SvelteSSR.HSer.prSeq_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.prSeq_safe

/-- info: 'SvelteSSR.HSer.prRest_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.prRest_safe

/-- info: 'SvelteSSR.HSer.escLt_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.escLt_id

/-- info: 'SvelteSSR.HSer.span_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.span_word

/-- info: 'SvelteSSR.HSer.prE_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.prE_head

/-- info: 'SvelteSSR.HSer.pE_prE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pE_prE

/-- info: 'SvelteSSR.HSer.pSeq_prSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pSeq_prSeq

/-- info: 'SvelteSSR.HSer.pItems_prSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.pItems_prSeq

/-- info: 'SvelteSSR.HSer.szE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.szE_le

/-- info: 'SvelteSSR.HSer.szItems_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.szItems_le

/-- info: 'SvelteSSR.HSer.szRest_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.szRest_le

/-- info: 'SvelteSSR.HSer.readAll_prE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.readAll_prE

/-- info: 'SvelteSSR.HSer.ser_deser' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_deser

/-- info: 'SvelteSSR.HSer.ser_deserO' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_deserO

/-- info: 'SvelteSSR.HSer.ser_deserL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_deserL

/-- info: 'SvelteSSR.HSer.ser_deserP' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_deserP

/-- info: 'SvelteSSR.HSer.ser_deserM' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_deserM

/-- info: 'SvelteSSR.HSer.ofStr_numText' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ofStr_numText

/-- info: 'SvelteSSR.HSer.ofJE_toJE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ofJE_toJE

/-- info: 'SvelteSSR.HSer.ofJE_toJEL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ofJE_toJEL

/-- info: 'SvelteSSR.HSer.ofJE_toJEP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ofJE_toJEP

/-- info: 'SvelteSSR.HSer.ofJE_toJEM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ofJE_toJEM

/-- info: 'SvelteSSR.HSer.wfw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.wfw

/-- info: 'SvelteSSR.HSer.toJE_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.toJE_wf

/-- info: 'SvelteSSR.HSer.toJEL_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.toJEL_wf

/-- info: 'SvelteSSR.HSer.toJEP_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.toJEP_wf

/-- info: 'SvelteSSR.HSer.toJEM_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.toJEM_wf

/-- info: 'SvelteSSR.HSer.entries_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.entries_wf

/-- info: 'SvelteSSR.HSer.entriesOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.entriesOf_map

/-- info: 'SvelteSSR.HSer.run_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.run_enc

/-- info: 'SvelteSSR.HSer.hser_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.hser_lawful

/-- info: 'SvelteSSR.HSer.ser_none_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_none_iff

/-- info: 'SvelteSSR.HSer.serL_none_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serL_none_iff

/-- info: 'SvelteSSR.HSer.serP_none_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serP_none_iff

/-- info: 'SvelteSSR.HSer.serM_none_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serM_none_iff

/-- info: 'SvelteSSR.HSer.deser_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.deser_ser

/-- info: 'SvelteSSR.HSer.deser_serO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.deser_serO

/-- info: 'SvelteSSR.HSer.deser_serL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.deser_serL

/-- info: 'SvelteSSR.HSer.deser_serP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.deser_serP

/-- info: 'SvelteSSR.HSer.deser_serM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.deser_serM

/-- info: 'SvelteSSR.HSer.settled_noProm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.settled_noProm

/-- info: 'SvelteSSR.HSer.settledL_noProm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.settledL_noProm

/-- info: 'SvelteSSR.HSer.settledP_noProm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.settledP_noProm

/-- info: 'SvelteSSR.HSer.settledM_noProm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.settledM_noProm

/-- info: 'SvelteSSR.HSer.deser_ser_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.deser_ser_plain

/-- info: 'SvelteSSR.HSer.ser_untime' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_untime

/-- info: 'SvelteSSR.HSer.serO_untime' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serO_untime

/-- info: 'SvelteSSR.HSer.serL_untime' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serL_untime

/-- info: 'SvelteSSR.HSer.serP_untime' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serP_untime

/-- info: 'SvelteSSR.HSer.serM_untime' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.serM_untime

/-- info: 'SvelteSSR.HSer.ser_same_time' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_same_time

/-- info: 'SvelteSSR.HSer.ser_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.ser_eq_iff

/-- info: 'SvelteSSR.HSer.rejFree_settled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.rejFree_settled

/-- info: 'SvelteSSR.HSer.rejFreeL_settled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.rejFreeL_settled

/-- info: 'SvelteSSR.HSer.rejFreeP_settled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.rejFreeP_settled

/-- info: 'SvelteSSR.HSer.rejFreeM_settled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.HSer.rejFreeM_settled

/-- info: 'SvelteSSR.HSer.transfer_hser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.transfer_hser

/-- info: 'SvelteSSR.HSer.transfer_render_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.transfer_render_ok

/-- info: 'SvelteSSR.HSer.srvRun_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRun_length

/-- info: 'SvelteSSR.HSer.srvRun_tableOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRun_tableOK

/-- info: 'SvelteSSR.HSer.find_append_of_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.find_append_of_some

/-- info: 'SvelteSSR.HSer.find_append_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.find_append_self

/-- info: 'SvelteSSR.HSer.srv_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srv_keeps

/-- info: 'SvelteSSR.HSer.srv_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srv_entry

/-- info: 'SvelteSSR.HSer.srvRun_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRun_keeps

/-- info: 'SvelteSSR.HSer.srvRun_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRun_entry

/-- info: 'SvelteSSR.HSer.srvRun_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRun_missing

/-- info: 'SvelteSSR.HSer.render_hydrate_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.render_hydrate_calls

/-- info: 'SvelteSSR.HSer.render_hydrate_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.render_hydrate_missing

/-- info: 'SvelteSSR.HSer.render_hydrate_hser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.render_hydrate_hser
