/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the axioms used by every theorem about scopes at
  run time (`Pkg03Scoping07*.lean`). `#guard_msgs` makes the build fail if a proof depends on another
  axiom: only `propext`, `Quot.sound` and `Classical.choice` of the Lean core library are allowed.
-/
import SvelteStatic.Pkg03Scoping07Examples
import SvelteStatic.Pkg03Scoping07Command

/-! ## `Pkg03Scoping07Inv.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.Ext.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Ext.refl

/-- info: 'SvelteStatic.Pkg03Scoping07.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Ext.trans

/-- info: 'SvelteStatic.Pkg03Scoping07.ActOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.ActOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.ChainOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.ChainOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.SiteOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.SiteOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.EnvOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.EnvOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.FragOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.FragOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.VOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.VOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.EvOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.EvOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.TraceOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.TraceOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.ModOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.ModOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.InstOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.InstOk.mono

/-- info: 'SvelteStatic.Pkg03Scoping07.slots_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.slots_get

/-- info: 'SvelteStatic.Pkg03Scoping07.view_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.view_cell

/-- info: 'SvelteStatic.Pkg03Scoping07.view_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.view_act

/-- info: 'SvelteStatic.Pkg03Scoping07.ChainOk.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.ChainOk.mem

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.weaken

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.pure

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.fail

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.bind

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.get

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.orFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.orFail

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.forEach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.forEach

/-- info: 'SvelteStatic.Pkg03Scoping07.Tri.ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Tri.ite

/-- info: 'SvelteStatic.Pkg03Scoping07.Good.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Good.rest

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_cellVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_cellVal

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_put

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_record

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_out

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_say' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_say

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_attempt

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_setGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_setGlobal

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_handlers

/-- info: 'SvelteStatic.Pkg03Scoping07.lt_of_getElem?' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.lt_of_getElem?

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_newCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_newCells

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_activate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_activate

/-! ## `Pkg03Scoping07Eval.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.hygienic_noGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.hygienic_noGen

/-- info: 'SvelteStatic.Pkg03Scoping07.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.lookup_mem

/-- info: 'SvelteStatic.Pkg03Scoping07.chainNames_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainNames_cons

/-- info: 'SvelteStatic.Pkg03Scoping07.chainLook_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainLook_user

/-- info: 'SvelteStatic.Pkg03Scoping07.slot_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.slot_name

/-- info: 'SvelteStatic.Pkg03Scoping07.chainLook_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainLook_gen

/-- info: 'SvelteStatic.Pkg03Scoping07.genCheck_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.genCheck_ok

/-- info: 'SvelteStatic.Pkg03Scoping07.userNames_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.userNames_code

/-- info: 'SvelteStatic.Pkg03Scoping07.SiteOk.chainNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.SiteOk.chainNames

/-- info: 'SvelteStatic.Pkg03Scoping07.SiteOk.user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.SiteOk.user

/-- info: 'SvelteStatic.Pkg03Scoping07.look_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.look_user

/-- info: 'SvelteStatic.Pkg03Scoping07.envCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.envCheck

/-- info: 'SvelteStatic.Pkg03Scoping07.look_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.look_cell

/-- info: 'SvelteStatic.Pkg03Scoping07.NamesOk.sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.NamesOk.sub

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_readRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_readRef

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_writeRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_writeRef

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_initRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_initRef

/-- info: 'SvelteStatic.Pkg03Scoping07.declared_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.declared_names

/-- info: 'SvelteStatic.Pkg03Scoping07.functions_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.functions_names

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_hoist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_hoist

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_enterFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_enterFunction

/-- info: 'SvelteStatic.Pkg03Scoping07.vok_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.vok_add

/-- info: 'SvelteStatic.Pkg03Scoping07.vok_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.vok_eq

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_eval

/-! ## `Pkg03Scoping07Run.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.frag_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.frag_visit

/-- info: 'SvelteStatic.Pkg03Scoping07.frag_chainNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.frag_chainNames

/-- info: 'SvelteStatic.Pkg03Scoping07.checkOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.checkOk

/-- info: 'SvelteStatic.Pkg03Scoping07.frag_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.frag_site

/-- info: 'SvelteStatic.Pkg03Scoping07.name_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.name_site

/-- info: 'SvelteStatic.Pkg03Scoping07.site_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.site_env

/-- info: 'SvelteStatic.Pkg03Scoping07.expr_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.expr_names

/-- info: 'SvelteStatic.Pkg03Scoping07.stmt_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.stmt_names

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_evalAt

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_evalName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_evalName

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_setIdent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_setIdent

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_defSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_defSnippets

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_runTags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_runTags

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_chunks

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_addHandler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_addHandler

/-- info: 'SvelteStatic.Pkg03Scoping07.attr_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.attr_frag

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_attrItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_attrItem

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_attrItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_attrItems

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_enterScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_enterScope

/-- info: 'SvelteStatic.Pkg03Scoping07.frag_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.frag_inst

/-- info: 'SvelteStatic.Pkg03Scoping07.root_of_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.root_of_template

/-- info: 'SvelteStatic.Pkg03Scoping07.frag_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.frag_push

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_initVars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_initVars

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_runScript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_runScript

/-- info: 'SvelteStatic.Pkg03Scoping07.getElem?_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.getElem?_push

/-- info: 'SvelteStatic.Pkg03Scoping07.getElem?_of_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.getElem?_of_push

/-- info: 'SvelteStatic.Pkg03Scoping07.getElem?_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.getElem?_old

/-- info: 'SvelteStatic.Pkg03Scoping07.module_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.module_site

/-- info: 'SvelteStatic.Pkg03Scoping07.moduleNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.moduleNames

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_evalModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_evalModule

/-- info: 'SvelteStatic.Pkg03Scoping07.root_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.root_frag

/-- info: 'SvelteStatic.Pkg03Scoping07.script_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.script_chain

/-- info: 'SvelteStatic.Pkg03Scoping07.script_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.script_site

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_setup

/-- info: 'SvelteStatic.Pkg03Scoping07.frag_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.frag_opens

/-- info: 'SvelteStatic.Pkg03Scoping07.renderOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.renderOk

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_flush

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_boot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_boot

/-- info: 'SvelteStatic.Pkg03Scoping07.tri_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.tri_step

/-- info: 'SvelteStatic.Pkg03Scoping07.runOps_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.runOps_good

/-- info: 'SvelteStatic.Pkg03Scoping07.good_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.good_init

/-- info: 'SvelteStatic.Pkg03Scoping07.run_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.run_both

/-! ## `Pkg03Scoping07Names.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.length_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.length_le_sum

/-- info: 'SvelteStatic.Pkg03Scoping07.freshName_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.freshName_not_mem

/-- info: 'SvelteStatic.Pkg03Scoping07.assignNames_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.assignNames_spec

/-- info: 'SvelteStatic.Pkg03Scoping07.fixed_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.fixed_reserved

/-- info: 'SvelteStatic.Pkg03Scoping07.nameTable_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.nameTable_spec

/-- info: 'SvelteStatic.Pkg03Scoping07.key_of_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.key_of_name

/-- info: 'SvelteStatic.Pkg03Scoping07.mem_emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.mem_emit

/-- info: 'SvelteStatic.Pkg03Scoping07.emit_hygienic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.emit_hygienic

/-! ## `Pkg03Scoping07Reqs.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.Reached.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Reached.good

/-- info: 'SvelteStatic.Pkg03Scoping07.find_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.find_slot

/-- info: 'SvelteStatic.Pkg03Scoping07.chainLook_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainLook_resolve

/-- info: 'SvelteStatic.Pkg03Scoping07.slot_var' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.slot_var

/-- info: 'SvelteStatic.Pkg03Scoping07.find?_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.find?_perm

/-- info: 'SvelteStatic.Pkg03Scoping07.resolution_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.resolution_order

/-- info: 'SvelteStatic.Pkg03Scoping07.chain_of_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chain_of_env

/-- info: 'SvelteStatic.Pkg03Scoping07.resolved_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.resolved_reference

/-- info: 'SvelteStatic.Pkg03Scoping07.global_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.global_reference

/-- info: 'SvelteStatic.Pkg03Scoping07.trace_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.trace_event

/-- info: 'SvelteStatic.Pkg03Scoping07.site_occurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.site_occurrence

/-- info: 'SvelteStatic.Pkg03Scoping07.run_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.run_reads

/-- info: 'SvelteStatic.Pkg03Scoping07.run_globals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.run_globals

/-- info: 'SvelteStatic.Pkg03Scoping07.module_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.module_reference

/-- info: 'SvelteStatic.Pkg03Scoping07.hygiene' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.hygiene

/-- info: 'SvelteStatic.Pkg03Scoping07.hygiene_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.hygiene_reference

/-- info: 'SvelteStatic.Pkg03Scoping07.hygiene_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.hygiene_generated

/-- info: 'SvelteStatic.Pkg03Scoping07.cell_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.cell_owner

/-- info: 'SvelteStatic.Pkg03Scoping07.instantiation_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.instantiation_fresh

/-- info: 'SvelteStatic.Pkg03Scoping07.activation_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.activation_fresh

/-- info: 'SvelteStatic.Pkg03Scoping07.activations_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.activations_apart

/-- info: 'SvelteStatic.Pkg03Scoping07.owner_of_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.owner_of_look

/-- info: 'SvelteStatic.Pkg03Scoping07.run_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.run_owner

/-- info: 'SvelteStatic.Pkg03Scoping07.instance_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.instance_write

/-! ## `Pkg03Scoping07Assign.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.assign_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.assign_sets

/-- info: 'SvelteStatic.Pkg03Scoping07.Par.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Par.pure

/-- info: 'SvelteStatic.Pkg03Scoping07.Par.fail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Par.fail

/-- info: 'SvelteStatic.Pkg03Scoping07.Par.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Par.bind

/-- info: 'SvelteStatic.Pkg03Scoping07.Par.orFail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Par.orFail

/-- info: 'SvelteStatic.Pkg03Scoping07.Par.forEach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Par.forEach

/-- info: 'SvelteStatic.Pkg03Scoping07.par_cellVal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_cellVal

/-- info: 'SvelteStatic.Pkg03Scoping07.par_put' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_put

/-- info: 'SvelteStatic.Pkg03Scoping07.par_record' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_record

/-- info: 'SvelteStatic.Pkg03Scoping07.par_say' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_say

/-- info: 'SvelteStatic.Pkg03Scoping07.par_newCells' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_newCells

/-- info: 'SvelteStatic.Pkg03Scoping07.par_attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_attempt

/-- info: 'SvelteStatic.Pkg03Scoping07.par_readRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_readRef

/-- info: 'SvelteStatic.Pkg03Scoping07.par_writeRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_writeRef

/-- info: 'SvelteStatic.Pkg03Scoping07.par_initRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_initRef

/-- info: 'SvelteStatic.Pkg03Scoping07.Alike.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Alike.sub

/-- info: 'SvelteStatic.Pkg03Scoping07.Alike.look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Alike.look

/-- info: 'SvelteStatic.Pkg03Scoping07.par_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.par_eval

/-- info: 'SvelteStatic.Pkg03Scoping07.find?_narrow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.find?_narrow

/-- info: 'SvelteStatic.Pkg03Scoping07.chainLook_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainLook_own

/-- info: 'SvelteStatic.Pkg03Scoping07.chainLook_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainLook_skip

/-- info: 'SvelteStatic.Pkg03Scoping07.view_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.view_length

/-- info: 'SvelteStatic.Pkg03Scoping07.look_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.look_view

/-- info: 'SvelteStatic.Pkg03Scoping07.topSnippet_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.topSnippet_none

/-- info: 'SvelteStatic.Pkg03Scoping07.topSnippet_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.topSnippet_same

/-- info: 'SvelteStatic.Pkg03Scoping07.shared_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.shared_look

/-- info: 'SvelteStatic.Pkg03Scoping07.template_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.template_assignment

/-! ## `Pkg03Scoping07Snippet.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_visible

/-- info: 'SvelteStatic.Pkg03Scoping07.dollar_snippet_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.dollar_snippet_invisible

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_not_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_not_store

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_in_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_in_template

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_store_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_store_template

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_store_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_store_script

/-- info: 'SvelteStatic.Pkg03Scoping07.two_members' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.two_members

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_unique

/-- info: 'SvelteStatic.Pkg03Scoping07.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.bind_ok

/-- info: 'SvelteStatic.Pkg03Scoping07.defSnippets_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.defSnippets_values

/-- info: 'SvelteStatic.Pkg03Scoping07.instantiate_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.instantiate_new

/-- info: 'SvelteStatic.Pkg03Scoping07.snippet_before_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.snippet_before_script

/-! ## `Pkg03Scoping07Effects.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.writeRef_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.writeRef_cell

/-- info: 'SvelteStatic.Pkg03Scoping07.update_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.update_sets

/-- info: 'SvelteStatic.Pkg03Scoping07.compound_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.compound_sets

/-- info: 'SvelteStatic.Pkg03Scoping07.resolved_typeof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.resolved_typeof

/-- info: 'SvelteStatic.Pkg03Scoping07.global_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.global_update

/-- info: 'SvelteStatic.Pkg03Scoping07.chainLook_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.chainLook_last

/-- info: 'SvelteStatic.Pkg03Scoping07.run_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.run_shared

/-! ## `Pkg03Scoping07Examples.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.items

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.free

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.reached

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.good

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.acc

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.free2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.free2

/-- info: 'SvelteStatic.Pkg03Scoping07.Examples.readsOf_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping07.Examples.readsOf_mem
