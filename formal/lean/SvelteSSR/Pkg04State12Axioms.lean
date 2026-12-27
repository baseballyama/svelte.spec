/-
  Annex D.7 (SvelteSSR), work package 04-state-12 (state.server.value, state.server.mutation-before-render, state.field.server, state.snapshot.server-declaration,
  state.eager.server): axiom audit. Each `#guard_msgs` fails the build if a theorem of the package
  depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the
  files `Pkg04State12*.lean` is listed here: 87 in all (sec-annex-d-lean-checking).
-/
import SvelteSSR.Pkg04State12Examples

/-- info: 'SvelteSSR.Pkg04State12.erase_stateless' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.erase_stateless

/-- info: 'SvelteSSR.Pkg04State12.initFields_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.initFields_erase

/-- info: 'SvelteSSR.Pkg04State12.lookup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lookup_map

/-- info: 'SvelteSSR.Pkg04State12.evalE_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.evalE_erase

/-- info: 'SvelteSSR.Pkg04State12.eval_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.eval_erase

/-- info: 'SvelteSSR.Pkg04State12.script_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.script_erase

/-- info: 'SvelteSSR.Pkg04State12.renderAttrs_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.renderAttrs_erase

/-- info: 'SvelteSSR.Pkg04State12.renderItems_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.renderItems_congr

/-- info: 'SvelteSSR.Pkg04State12.render_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.render_erase

/-- info: 'SvelteSSR.Pkg04State12.component_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.component_erase

/-- info: 'SvelteSSR.Pkg04State12.Rel.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Rel.refl

/-- info: 'SvelteSSR.Pkg04State12.Rel.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Rel.trans

/-- info: 'SvelteSSR.Pkg04State12.Rel.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Rel.one

/-- info: 'SvelteSSR.Pkg04State12.declare_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.declare_fst

/-- info: 'SvelteSSR.Pkg04State12.rel_declare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.rel_declare

/-- info: 'SvelteSSR.Pkg04State12.rel_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.rel_assign

/-- info: 'SvelteSSR.Pkg04State12.props_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.props_append

/-- info: 'SvelteSSR.Pkg04State12.rel_make' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.rel_make

/-- info: 'SvelteSSR.Pkg04State12.lookup_upsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lookup_upsert

/-- info: 'SvelteSSR.Pkg04State12.rel_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.rel_put

/-- info: 'SvelteSSR.Pkg04State12.Ext.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Ext.refl

/-- info: 'SvelteSSR.Pkg04State12.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Ext.trans

/-- info: 'SvelteSSR.Pkg04State12.Ext.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Ext.snoc

/-- info: 'SvelteSSR.Pkg04State12.Ext.set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Ext.set

/-- info: 'SvelteSSR.Pkg04State12.cloneProps_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.cloneProps_ext

/-- info: 'SvelteSSR.Pkg04State12.clone_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.clone_ext

/-- info: 'SvelteSSR.Pkg04State12.madeAll_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.madeAll_good

/-- info: 'SvelteSSR.Pkg04State12.madeAll_tr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.madeAll_tr

/-- info: 'SvelteSSR.Pkg04State12.ext_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.ext_drop

/-- info: 'SvelteSSR.Pkg04State12.rel_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.rel_snapshot

/-- info: 'SvelteSSR.Pkg04State12.callFn_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.callFn_rel

/-- info: 'SvelteSSR.Pkg04State12.initFields_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.initFields_rel

/-- info: 'SvelteSSR.Pkg04State12.evalE_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.evalE_rel

/-- info: 'SvelteSSR.Pkg04State12.eval_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.eval_rel

/-- info: 'SvelteSSR.Pkg04State12.script_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.script_rel

/-- info: 'SvelteSSR.Pkg04State12.good_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.good_init

/-- info: 'SvelteSSR.Pkg04State12.Img.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Img.mono

/-- info: 'SvelteSSR.Pkg04State12.Pairs.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Pairs.mono

/-- info: 'SvelteSSR.Pkg04State12.Done.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Done.mono

/-- info: 'SvelteSSR.Pkg04State12.cloneProps_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.cloneProps_adds

/-- info: 'SvelteSSR.Pkg04State12.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lookup_mem

/-- info: 'SvelteSSR.Pkg04State12.clone_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.clone_adds

/-- info: 'SvelteSSR.Pkg04State12.cloneProps_bad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.cloneProps_bad

/-- info: 'SvelteSSR.Pkg04State12.clone_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.clone_bad

/-- info: 'SvelteSSR.Pkg04State12.cloneProps_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.cloneProps_sep

/-- info: 'SvelteSSR.Pkg04State12.clone_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.clone_sep

/-- info: 'SvelteSSR.Pkg04State12.follow_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.follow_ext

/-- info: 'SvelteSSR.Pkg04State12.pairs_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.pairs_lookup

/-- info: 'SvelteSSR.Pkg04State12.lookup_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lookup_filter

/-- info: 'SvelteSSR.Pkg04State12.follow_img' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.follow_img

/-- info: 'SvelteSSR.Pkg04State12.follow_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.follow_sep

/-- info: 'SvelteSSR.Pkg04State12.madeAll_warn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.madeAll_warn

/-- info: 'SvelteSSR.Pkg04State12.snapshot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.snapshot_spec

/-- info: 'SvelteSSR.Pkg04State12.Seen.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Seen.le

/-- info: 'SvelteSSR.Pkg04State12.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lookup_none

/-- info: 'SvelteSSR.Pkg04State12.cloneProps_fine' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.cloneProps_fine

/-- info: 'SvelteSSR.Pkg04State12.clone_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.clone_fine

/-- info: 'SvelteSSR.Pkg04State12.snapshot_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.snapshot_total

/-- info: 'SvelteSSR.Pkg04State12.sites_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.sites_append

/-- info: 'SvelteSSR.Pkg04State12.sites_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.sites_rel

/-- info: 'SvelteSSR.Pkg04State12.Part.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Part.refl

/-- info: 'SvelteSSR.Pkg04State12.Part.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.Part.trans

/-- info: 'SvelteSSR.Pkg04State12.good_emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.good_emit

/-- info: 'SvelteSSR.Pkg04State12.site_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.site_part

/-- info: 'SvelteSSR.Pkg04State12.renderAttrs_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.renderAttrs_part

/-- info: 'SvelteSSR.Pkg04State12.renderItems_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.renderItems_part

/-- info: 'SvelteSSR.Pkg04State12.render_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.render_once

/-- info: 'SvelteSSR.Pkg04State12.path_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.path_flat

/-- info: 'SvelteSSR.Pkg04State12.render_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.render_if

/-- info: 'SvelteSSR.Pkg04State12.render_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.render_each

/-- info: 'SvelteSSR.Pkg04State12.server_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.server_value

/-- info: 'SvelteSSR.Pkg04State12.server_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.server_current

/-- info: 'SvelteSSR.Pkg04State12.read_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.read_variable

/-- info: 'SvelteSSR.Pkg04State12.lastCell_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lastCell_append

/-- info: 'SvelteSSR.Pkg04State12.lastProp_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.lastProp_append

/-- info: 'SvelteSSR.Pkg04State12.read_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.read_property

/-- info: 'SvelteSSR.Pkg04State12.put_objs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.put_objs

/-- info: 'SvelteSSR.Pkg04State12.read_after_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.read_after_put

/-- info: 'SvelteSSR.Pkg04State12.script_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.script_snoc

/-- info: 'SvelteSSR.Pkg04State12.shows_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.shows_property

/-- info: 'SvelteSSR.Pkg04State12.shows_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.shows_variable

/-- info: 'SvelteSSR.Pkg04State12.mutation_before_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.mutation_before_render

/-- info: 'SvelteSSR.Pkg04State12.field_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.field_server

/-- info: 'SvelteSSR.Pkg04State12.eager_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.eager_server

/-- info: 'SvelteSSR.Pkg04State12.snapshot_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.snapshot_declaration

/-- info: 'SvelteSSR.Pkg04State12.snapshot_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.snapshot_keeps

/-- info: 'SvelteSSR.Pkg04State12.render_once.body_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg04State12.render_once.body_part
