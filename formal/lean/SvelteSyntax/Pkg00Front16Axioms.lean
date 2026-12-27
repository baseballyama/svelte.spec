/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: axiom audit of the modules `SvelteSyntax/Pkg00Front16*.lean`
  (notation.tests.whitespace-insignificant), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem that is written in the modules is listed, in file order; those
  that the command `param` proves (SvelteStatic/Pkg00Front16Tool.lean) are used by the listed ones.
-/
import SvelteSyntax.Pkg00Front16Attr
import SvelteSyntax.Pkg00Front16Component
import SvelteSyntax.Pkg00Front16Ends
import SvelteSyntax.Pkg00Front16Flat
import SvelteSyntax.Pkg00Front16Items
import SvelteSyntax.Pkg00Front16Map
import SvelteSyntax.Pkg00Front16Nodes
import SvelteSyntax.Pkg00Front16Pos
import SvelteSyntax.Pkg00Front16Raw
import SvelteSyntax.Pkg00Front16Rest
import SvelteSyntax.Pkg00Front16Sheet
import SvelteSyntax.Pkg00Front16SheetMap
import SvelteSyntax.Pkg00Front16Twin
import SvelteSyntax.Pkg00Front16Value
import SvelteSyntax.Pkg00Front16Words

/-- info: 'SvelteSyntax.Pkg00Front16.Agree.st' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Agree.st

/-- info: 'SvelteSyntax.Pkg00Front16.Agree.en' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Agree.en

/-- info: 'SvelteSyntax.Pkg00Front16.In.toInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.toInputs

/-- info: 'SvelteSyntax.Pkg00Front16.In.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.agree

/-- info: 'SvelteSyntax.Pkg00Front16.In.imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.imp

/-- info: 'SvelteSyntax.Pkg00Front16.In.vis₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.vis₁

/-- info: 'SvelteSyntax.Pkg00Front16.In.vis₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.vis₂

/-- info: 'SvelteSyntax.Pkg00Front16.In.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.top

/-- info: 'SvelteSyntax.Pkg00Front16.In.par₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.In.par₁

/-- info: 'SvelteSyntax.Pkg00Front16.Agree.span' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Agree.span

/-- info: 'SvelteSyntax.Pkg00Front16.hid_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.hid_len

/-- info: 'SvelteSyntax.Pkg00Front16.K.s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.s

/-- info: 'SvelteSyntax.Pkg00Front16.K.pv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.pv

/-- info: 'SvelteSyntax.Pkg00Front16.K.e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.e

/-- info: 'SvelteSyntax.Pkg00Front16.K.nx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.nx

/-- info: 'SvelteSyntax.Pkg00Front16.K.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.span

/-- info: 'SvelteSyntax.Pkg00Front16.K.tab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.tab

/-- info: 'SvelteSyntax.Pkg00Front16.solid_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.solid_flat

/-- info: 'SvelteSyntax.Pkg00Front16.solid_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.solid_tree

/-- info: 'SvelteSyntax.Pkg00Front16.K.char_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.char_s

/-- info: 'SvelteSyntax.Pkg00Front16.K.char_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.char_e

/-- info: 'SvelteSyntax.Pkg00Front16.jsOf_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.jsOf_span

/-- info: 'SvelteSyntax.Pkg00Front16.K.js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.js

/-- info: 'SvelteSyntax.Pkg00Front16.K.ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.ident

/-- info: 'SvelteSyntax.Pkg00Front16.gElement_comp'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gElement_comp'

/-- info: 'SvelteSyntax.Pkg00Front16.gTopLevel_im' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gTopLevel_im

/-- info: 'SvelteSyntax.Pkg00Front16.gComponent_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gComponent_comp

/-- info: 'SvelteSyntax.Pkg00Front16.statics_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.statics_g

/-- info: 'SvelteSyntax.Pkg00Front16.topLevel_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.topLevel_g

/-- info: 'SvelteSyntax.Pkg00Front16.script_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.script_g

/-- info: 'SvelteSyntax.Pkg00Front16.style_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.style_g

/-- info: 'SvelteSyntax.Pkg00Front16.sheets_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sheets_g

/-- info: 'SvelteSyntax.Pkg00Front16.isOptions_gNode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.isOptions_gNode

/-- info: 'SvelteSyntax.Pkg00Front16.optionsOf_gmap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.optionsOf_gmap

/-- info: 'SvelteSyntax.Pkg00Front16.template_gmap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.template_gmap

/-- info: 'SvelteSyntax.Pkg00Front16.component_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.component_g

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.toInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.toInputs

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.vis₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.vis₁

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.vis₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.vis₂

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.top

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.par₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.par₁

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.par₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.par₂

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.toIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.toIn

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.self

/-- info: 'SvelteSyntax.Pkg00Front16.Env2.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Env2.symm

/-- info: 'SvelteSyntax.Pkg00Front16.zip_g' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.zip_g

/-- info: 'SvelteSyntax.Pkg00Front16.forest_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.forest_of

/-- info: 'SvelteSyntax.Pkg00Front16.construct_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.construct_g

/-- info: 'SvelteSyntax.Pkg00Front16.agree_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.agree_common

/-- info: 'SvelteSyntax.Pkg00Front16.one_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.one_sound

/-- info: 'SvelteSyntax.Pkg00Front16.one_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.one_table

/-- info: 'SvelteSyntax.Pkg00Front16.Vis.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Vis.child

/-- info: 'SvelteSyntax.Pkg00Front16.specialTag_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.specialTag_span

/-- info: 'SvelteSyntax.Pkg00Front16.tagged_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.tagged_span

/-- info: 'SvelteSyntax.Pkg00Front16.awaitRest_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.awaitRest_span

/-- info: 'SvelteSyntax.Pkg00Front16.block_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.block_span

/-- info: 'SvelteSyntax.Pkg00Front16.element_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.element_span

/-- info: 'SvelteSyntax.Pkg00Front16.inner_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.inner_span

/-- info: 'SvelteSyntax.Pkg00Front16.node_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.node_span

/-- info: 'SvelteSyntax.Pkg00Front16.est_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.est_end

/-- info: 'SvelteSyntax.Pkg00Front16.stop_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.stop_of

/-- info: 'SvelteSyntax.Pkg00Front16.goal_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.goal_table

/-- info: 'SvelteSyntax.Pkg00Front16.top_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.top_stop

/-- info: 'SvelteSyntax.Pkg00Front16.top_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.top_first

/-- info: 'SvelteSyntax.Pkg00Front16.len_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.len_append

/-- info: 'SvelteSyntax.Pkg00Front16.len_ch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.len_ch

/-- info: 'SvelteSyntax.Pkg00Front16.sh_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sh_append

/-- info: 'SvelteSyntax.Pkg00Front16.ch_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ch_add

/-- info: 'SvelteSyntax.Pkg00Front16.flatL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.flatL_append

/-- info: 'SvelteSyntax.Pkg00Front16.tiled_split' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.tiled_split

/-- info: 'SvelteSyntax.Pkg00Front16.flatL_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.flatL_split

/-- info: 'SvelteSyntax.Pkg00Front16.der_tiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.der_tiled

/-- info: 'SvelteSyntax.Pkg00Front16.der_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.der_le

/-- info: 'SvelteSyntax.Pkg00Front16.len_flatT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.len_flatT

/-- info: 'SvelteSyntax.Pkg00Front16.len_flatL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.len_flatL

/-- info: 'SvelteSyntax.Pkg00Front16.shIs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.shIs_append

/-- info: 'SvelteSyntax.Pkg00Front16.shIs_chars' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.shIs_chars

/-- info: 'SvelteSyntax.Pkg00Front16.sh_ch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sh_ch

/-- info: 'SvelteSyntax.Pkg00Front16.sh_flatT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sh_flatT

/-- info: 'SvelteSyntax.Pkg00Front16.sh_flatL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sh_flatL

/-- info: 'SvelteSyntax.Pkg00Front16.last_ch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.last_ch

/-- info: 'SvelteSyntax.Pkg00Front16.first_ch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.first_ch

/-- info: 'SvelteSyntax.Pkg00Front16.last_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.last_table

/-- info: 'SvelteSyntax.Pkg00Front16.first_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.first_table

/-- info: 'SvelteSyntax.Pkg00Front16.last_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.last_rule

/-- info: 'SvelteSyntax.Pkg00Front16.first_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.first_rule

/-- info: 'SvelteSyntax.Pkg00Front16.lit_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lit_len

/-- info: 'SvelteSyntax.Pkg00Front16.cls_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cls_len

/-- info: 'SvelteSyntax.Pkg00Front16.any_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.any_len

/-- info: 'SvelteSyntax.Pkg00Front16.ext_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ext_lt

/-- info: 'SvelteSyntax.Pkg00Front16.lc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lc_sound

/-- info: 'SvelteSyntax.Pkg00Front16.fc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.fc_sound

/-- info: 'SvelteSyntax.Pkg00Front16.split_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.split_or

/-- info: 'SvelteSyntax.Pkg00Front16.bef_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.bef_sound

/-- info: 'SvelteSyntax.Pkg00Front16.aft_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.aft_sound

/-- info: 'SvelteSyntax.Pkg00Front16.go2_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.go2_len

/-- info: 'SvelteSyntax.Pkg00Front16.go1_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.go1_len

/-- info: 'SvelteSyntax.Pkg00Front16.extract_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.extract_len

/-- info: 'SvelteSyntax.Pkg00Front16.splitOnAux_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.splitOnAux_len

/-- info: 'SvelteSyntax.Pkg00Front16.splitOn_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.splitOn_len

/-- info: 'SvelteSyntax.Pkg00Front16.name_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.name_len

/-- info: 'SvelteSyntax.Pkg00Front16.str_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.str_len

/-- info: 'SvelteSyntax.Pkg00Front16.litHead_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.litHead_flat

/-- info: 'SvelteSyntax.Pkg00Front16.pick?_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.pick?_none

/-- info: 'SvelteSyntax.Pkg00Front16.filterMap_g' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.filterMap_g

/-- info: 'SvelteSyntax.Pkg00Front16.Q.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.head

/-- info: 'SvelteSyntax.Pkg00Front16.K.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.children

/-- info: 'SvelteSyntax.Pkg00Front16.optValue_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.optValue_g

/-- info: 'SvelteSyntax.Pkg00Front16.innerValue_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.innerValue_g

/-- info: 'SvelteSyntax.Pkg00Front16.simpleD_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.simpleD_g

/-- info: 'SvelteSyntax.Pkg00Front16.nameSpan_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nameSpan_g

/-- info: 'SvelteSyntax.Pkg00Front16.partsD_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.partsD_g

/-- info: 'SvelteSyntax.Pkg00Front16.namedD_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.namedD_g

/-- info: 'SvelteSyntax.Pkg00Front16.directive_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.directive_g

/-- info: 'SvelteSyntax.Pkg00Front16.slice_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.slice_part

/-- info: 'SvelteSyntax.Pkg00Front16.ident_vis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ident_vis

/-- info: 'SvelteSyntax.Pkg00Front16.shorthand_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.shorthand_stop

/-- info: 'SvelteSyntax.Pkg00Front16.attributeOf_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.attributeOf_g

/-- info: 'SvelteSyntax.Pkg00Front16.itemOf_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.itemOf_g

/-- info: 'SvelteSyntax.Pkg00Front16.startTag_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.startTag_g

/-- info: 'SvelteSyntax.Pkg00Front16.staticAttr_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.staticAttr_g

/-- info: 'SvelteSyntax.Pkg00Front16.textarea_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.textarea_g

/-- info: 'SvelteSyntax.Pkg00Front16.gNodes_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gNodes_map

/-- info: 'SvelteSyntax.Pkg00Front16.gBranches_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gBranches_map

/-- info: 'SvelteSyntax.Pkg00Front16.gSpan_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gSpan_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gESpan_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gESpan_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gJs_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gJs_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gIdent_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gIdent_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gChunk_comp' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gChunk_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gValue_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gValue_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gDirective_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gDirective_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gItem_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gItem_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gNode_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gNode_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gNodes_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gNodes_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gElement_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gElement_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gBranch_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gBranch_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gBranches_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gBranches_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gOptNodes_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gOptNodes_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gClause_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gClause_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gOptClause_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gOptClause_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gDeclarator_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gDeclarator_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gImport_comp' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gImport_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gExport_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gExport_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gTopLevel_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gTopLevel_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gStatic_comp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gStatic_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gScript_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gScript_comp

/-- info: 'SvelteSyntax.Pkg00Front16.gSpan_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gSpan_id

/-- info: 'SvelteSyntax.Pkg00Front16.gESpan_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gESpan_id

/-- info: 'SvelteSyntax.Pkg00Front16.gJs_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gJs_id

/-- info: 'SvelteSyntax.Pkg00Front16.gIdent_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gIdent_id

/-- info: 'SvelteSyntax.Pkg00Front16.gChunk_id' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gChunk_id

/-- info: 'SvelteSyntax.Pkg00Front16.gValue_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gValue_id

/-- info: 'SvelteSyntax.Pkg00Front16.gDirective_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gDirective_id

/-- info: 'SvelteSyntax.Pkg00Front16.gItem_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gItem_id

/-- info: 'SvelteSyntax.Pkg00Front16.gNode_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gNode_id

/-- info: 'SvelteSyntax.Pkg00Front16.gNodes_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gNodes_id

/-- info: 'SvelteSyntax.Pkg00Front16.gElement_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gElement_id

/-- info: 'SvelteSyntax.Pkg00Front16.gBranch_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gBranch_id

/-- info: 'SvelteSyntax.Pkg00Front16.gBranches_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gBranches_id

/-- info: 'SvelteSyntax.Pkg00Front16.gOptNodes_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gOptNodes_id

/-- info: 'SvelteSyntax.Pkg00Front16.gClause_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gClause_id

/-- info: 'SvelteSyntax.Pkg00Front16.gOptClause_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gOptClause_id

/-- info: 'SvelteSyntax.Pkg00Front16.gDeclarator_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gDeclarator_id

/-- info: 'SvelteSyntax.Pkg00Front16.gImport_id' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gImport_id

/-- info: 'SvelteSyntax.Pkg00Front16.gExport_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gExport_id

/-- info: 'SvelteSyntax.Pkg00Front16.gTopLevel_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gTopLevel_id

/-- info: 'SvelteSyntax.Pkg00Front16.gStatic_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gStatic_id

/-- info: 'SvelteSyntax.Pkg00Front16.gScript_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gScript_id

/-- info: 'SvelteSyntax.Pkg00Front16.K.cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.cases

/-- info: 'SvelteSyntax.Pkg00Front16.content_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.content_g

/-- info: 'SvelteSyntax.Pkg00Front16.name_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.name_table

/-- info: 'SvelteSyntax.Pkg00Front16.tag_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.tag_table

/-- info: 'SvelteSyntax.Pkg00Front16.tagged_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.tagged_g

/-- info: 'SvelteSyntax.Pkg00Front16.special_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.special_kids

/-- info: 'SvelteSyntax.Pkg00Front16.element_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.element_g

/-- info: 'SvelteSyntax.Pkg00Front16.elseFragment_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.elseFragment_g

/-- info: 'SvelteSyntax.Pkg00Front16.Q.toEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.toEnd

/-- info: 'SvelteSyntax.Pkg00Front16.ifAlternate_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ifAlternate_g

/-- info: 'SvelteSyntax.Pkg00Front16.inner_ext_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.inner_ext_g

/-- info: 'SvelteSyntax.Pkg00Front16.awaitClause_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.awaitClause_g

/-- info: 'SvelteSyntax.Pkg00Front16.awaitRest_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.awaitRest_g

/-- info: 'SvelteSyntax.Pkg00Front16.block_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.block_g

/-- info: 'SvelteSyntax.Pkg00Front16.specialTag_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.specialTag_g

/-- info: 'SvelteSyntax.Pkg00Front16.inner_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.inner_g

/-- info: 'SvelteSyntax.Pkg00Front16.node_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.node_g

/-- info: 'SvelteSyntax.Pkg00Front16.nodes_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nodes_g

/-- info: 'SvelteSyntax.Pkg00Front16.Last.of_sh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Last.of_sh

/-- info: 'SvelteSyntax.Pkg00Front16.First.of_sh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.First.of_sh

/-- info: 'SvelteSyntax.Pkg00Front16.eed_zero' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.eed_zero

/-- info: 'SvelteSyntax.Pkg00Front16.eed_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.eed_succ

/-- info: 'SvelteSyntax.Pkg00Front16.est_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.est_mono

/-- info: 'SvelteSyntax.Pkg00Front16.eed_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.eed_le

/-- info: 'SvelteSyntax.Pkg00Front16.est_zero' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.est_zero

/-- info: 'SvelteSyntax.Pkg00Front16.SAt.eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.SAt.eq

/-- info: 'SvelteSyntax.Pkg00Front16.EAt.eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.EAt.eq

/-- info: 'SvelteSyntax.Pkg00Front16.sat_ch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sat_ch

/-- info: 'SvelteSyntax.Pkg00Front16.eat_ch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.eat_ch

/-- info: 'SvelteSyntax.Pkg00Front16.Place.f₁' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.f₁

/-- info: 'SvelteSyntax.Pkg00Front16.Place.f₂' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.f₂

/-- info: 'SvelteSyntax.Pkg00Front16.Place.a' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.a

/-- info: 'SvelteSyntax.Pkg00Front16.Place.m' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.m

/-- info: 'SvelteSyntax.Pkg00Front16.Place.z' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.z

/-- info: 'SvelteSyntax.Pkg00Front16.Place.l₁' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.l₁

/-- info: 'SvelteSyntax.Pkg00Front16.Place.l₂' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Place.l₂

/-- info: 'SvelteSyntax.Pkg00Front16.K.h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.h

/-- info: 'SvelteSyntax.Pkg00Front16.Q.r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.r

/-- info: 'SvelteSyntax.Pkg00Front16.Q.n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.n

/-- info: 'SvelteSyntax.Pkg00Front16.Q.p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.p

/-- info: 'SvelteSyntax.Pkg00Front16.hid_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.hid_start

/-- info: 'SvelteSyntax.Pkg00Front16.hid_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.hid_stop

/-- info: 'SvelteSyntax.Pkg00Front16.hid_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.hid_label

/-- info: 'SvelteSyntax.Pkg00Front16.lc_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lc_tree

/-- info: 'SvelteSyntax.Pkg00Front16.fc_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.fc_tree

/-- info: 'SvelteSyntax.Pkg00Front16.Tiled_snoc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Tiled_snoc

/-- info: 'SvelteSyntax.Pkg00Front16.Tiled_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Tiled_append

/-- info: 'SvelteSyntax.Pkg00Front16.DerL_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.DerL_left

/-- info: 'SvelteSyntax.Pkg00Front16.DerL_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.DerL_right

/-- info: 'SvelteSyntax.Pkg00Front16.Q.kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.kids

/-- info: 'SvelteSyntax.Pkg00Front16.noCap_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.noCap_env

/-- info: 'SvelteSyntax.Pkg00Front16.headNotRaw_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.headNotRaw_get

/-- info: 'SvelteSyntax.Pkg00Front16.isTail_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.isTail_eq

/-- info: 'SvelteSyntax.Pkg00Front16.isVoid_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.isVoid_eq

/-- info: 'SvelteSyntax.Pkg00Front16.altsRaw_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.altsRaw_table

/-- info: 'SvelteSyntax.Pkg00Front16.raw_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.raw_shape

/-- info: 'SvelteSyntax.Pkg00Front16.Q.s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.s

/-- info: 'SvelteSyntax.Pkg00Front16.Q.e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.e

/-- info: 'SvelteSyntax.Pkg00Front16.Q.sp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.sp

/-- info: 'SvelteSyntax.Pkg00Front16.Q.esp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Q.esp

/-- info: 'SvelteSyntax.Pkg00Front16.raw_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.raw_name

/-- info: 'SvelteSyntax.Pkg00Front16.pick_splitH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.pick_splitH

/-- info: 'SvelteSyntax.Pkg00Front16.raw_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.raw_g

/-- info: 'SvelteSyntax.Pkg00Front16.params_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.params_g

/-- info: 'SvelteSyntax.Pkg00Front16.cIs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cIs_append

/-- info: 'SvelteSyntax.Pkg00Front16.cIs_chars' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cIs_chars

/-- info: 'SvelteSyntax.Pkg00Front16.Tl_chars' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Tl_chars

/-- info: 'SvelteSyntax.Pkg00Front16.Tl_gt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Tl_gt

/-- info: 'SvelteSyntax.Pkg00Front16.Real_chars' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Real_chars

/-- info: 'SvelteSyntax.Pkg00Front16.name_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.name_eq

/-- info: 'SvelteSyntax.Pkg00Front16.nameOf_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nameOf_eq

/-- info: 'SvelteSyntax.Pkg00Front16.good_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.good_table

/-- info: 'SvelteSyntax.Pkg00Front16.foll_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.foll_table

/-- info: 'SvelteSyntax.Pkg00Front16.nx_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nx_rule

/-- info: 'SvelteSyntax.Pkg00Front16.gd_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gd_mono

/-- info: 'SvelteSyntax.Pkg00Front16.good_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.good_rule

/-- info: 'SvelteSyntax.Pkg00Front16.cL_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cL_nil

/-- info: 'SvelteSyntax.Pkg00Front16.cL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cL_append

/-- info: 'SvelteSyntax.Pkg00Front16.slice_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.slice_self

/-- info: 'SvelteSyntax.Pkg00Front16.cL_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cL_node

/-- info: 'SvelteSyntax.Pkg00Front16.slice_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.slice_one

/-- info: 'SvelteSyntax.Pkg00Front16.cls_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cls_get

/-- info: 'SvelteSyntax.Pkg00Front16.lit_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lit_get

/-- info: 'SvelteSyntax.Pkg00Front16.nx_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nx_sound

/-- info: 'SvelteSyntax.Pkg00Front16.tl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.tl_sound

/-- info: 'SvelteSyntax.Pkg00Front16.Gd_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Gd_first

/-- info: 'SvelteSyntax.Pkg00Front16.Gd_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Gd_lt

/-- info: 'SvelteSyntax.Pkg00Front16.gd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.gd_sound

/-- info: 'SvelteSyntax.Pkg00Front16.foll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.foll_sound

/-- info: 'SvelteSyntax.Pkg00Front16.isWs_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.isWs_ranges

/-- info: 'SvelteSyntax.Pkg00Front16.ws_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ws_sound

/-- info: 'SvelteSyntax.Pkg00Front16.run_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.run_ws

/-- info: 'SvelteSyntax.Pkg00Front16.real_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.real_T

/-- info: 'SvelteSyntax.Pkg00Front16.real_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.real_L

/-- info: 'SvelteSyntax.Pkg00Front16.needCK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.needCK

/-- info: 'SvelteSyntax.Pkg00Front16.lastR' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lastR

/-- info: 'SvelteSyntax.Pkg00Front16.assemble_g' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.assemble_g

/-- info: 'SvelteSyntax.Pkg00Front16.identOfC_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.identOfC_eq

/-- info: 'SvelteSyntax.Pkg00Front16.combinatorOf_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.combinatorOf_g

/-- info: 'SvelteSyntax.Pkg00Front16.compound_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.compound_table

/-- info: 'SvelteSyntax.Pkg00Front16.nth_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nth_table

/-- info: 'SvelteSyntax.Pkg00Front16.compoundSpan_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.compoundSpan_g

/-- info: 'SvelteSyntax.Pkg00Front16.simple_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.simple_table

/-- info: 'SvelteSyntax.Pkg00Front16.typeOf_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.typeOf_n

/-- info: 'SvelteSyntax.Pkg00Front16.simpleAlt_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.simpleAlt_g

/-- info: 'SvelteSyntax.Pkg00Front16.simple_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.simple_g

/-- info: 'SvelteSyntax.Pkg00Front16.compound_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.compound_g

/-- info: 'SvelteSyntax.Pkg00Front16.complex_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.complex_g

/-- info: 'SvelteSyntax.Pkg00Front16.list_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.list_table

/-- info: 'SvelteSyntax.Pkg00Front16.list_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.list_g

/-- info: 'SvelteSyntax.Pkg00Front16.item_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.item_g

/-- info: 'SvelteSyntax.Pkg00Front16.block_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.block_n

/-- info: 'SvelteSyntax.Pkg00Front16.sheet_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sheet_g

/-- info: 'SvelteSyntax.Pkg00Front16.nSimples_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nSimples_map

/-- info: 'SvelteSyntax.Pkg00Front16.nRelatives_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nRelatives_map

/-- info: 'SvelteSyntax.Pkg00Front16.nComplexes_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nComplexes_map

/-- info: 'SvelteSyntax.Pkg00Front16.nNodes_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nNodes_map

/-- info: 'SvelteSyntax.Pkg00Front16.nSimple_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nSimple_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nSimples_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nSimples_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nRelative_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nRelative_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nRelatives_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nRelatives_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nComplex_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nComplex_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nComplexes_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nComplexes_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nList_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nList_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nOptList_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nOptList_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nNode_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nNode_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nNodes_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nNodes_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nOptNodes_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nOptNodes_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nSheet_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nSheet_comp

/-- info: 'SvelteSyntax.Pkg00Front16.nStyle_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.nStyle_comp

/-- info: 'SvelteSyntax.Pkg00Front16.goal_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.goal_flat

/-- info: 'SvelteSyntax.Pkg00Front16.cst_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cst_zero

/-- info: 'SvelteSyntax.Pkg00Front16.cst_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.cst_count

/-- info: 'SvelteSyntax.Pkg00Front16.EAt.cst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.EAt.cst

/-- info: 'SvelteSyntax.Pkg00Front16.SAt.cst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.SAt.cst

/-- info: 'SvelteSyntax.Pkg00Front16.construct_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.construct_source

/-- info: 'SvelteSyntax.Pkg00Front16.construct_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.construct_stops

/-- info: 'SvelteSyntax.Pkg00Front16.twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.twin

/-- info: 'SvelteSyntax.Pkg00Front16.K.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.node

/-- info: 'SvelteSyntax.Pkg00Front16.K.vis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.vis

/-- info: 'SvelteSyntax.Pkg00Front16.K.jsx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.jsx

/-- info: 'SvelteSyntax.Pkg00Front16.pickR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.pickR

/-- info: 'SvelteSyntax.Pkg00Front16.pickqR' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.pickqR

/-- info: 'SvelteSyntax.Pkg00Front16.picksR' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.picksR

/-- info: 'SvelteSyntax.Pkg00Front16.K.lab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.K.lab

/-- info: 'SvelteSyntax.Pkg00Front16.needK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.needK

/-- info: 'SvelteSyntax.Pkg00Front16.pickqK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.pickqK

/-- info: 'SvelteSyntax.Pkg00Front16.picksK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.picksK

/-- info: 'SvelteSyntax.Pkg00Front16.kidsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.kidsH

/-- info: 'SvelteSyntax.Pkg00Front16.needJs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.needJs

/-- info: 'SvelteSyntax.Pkg00Front16.text_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.text_g

/-- info: 'SvelteSyntax.Pkg00Front16.chunks_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.chunks_g

/-- info: 'SvelteSyntax.Pkg00Front16.exprs_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.exprs_g

/-- info: 'SvelteSyntax.Pkg00Front16.flat_quoted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.flat_quoted

/-- info: 'SvelteSyntax.Pkg00Front16.attrValue_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.attrValue_g

/-- info: 'SvelteSyntax.Pkg00Front16.wSimples_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.wSimples_map

/-- info: 'SvelteSyntax.Pkg00Front16.wComplexes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.wComplexes_map

/-- info: 'SvelteSyntax.Pkg00Front16.wNodes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.wNodes_map

/-- info: 'SvelteSyntax.Pkg00Front16.Real_noWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.Real_noWs

/-- info: 'SvelteSyntax.Pkg00Front16.noWs_cps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.noWs_cps

/-- info: 'SvelteSyntax.Pkg00Front16.H.noWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.H.noWs

/-- info: 'SvelteSyntax.Pkg00Front16.T.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.T.head

/-- info: 'SvelteSyntax.Pkg00Front16.lit_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lit_v

/-- info: 'SvelteSyntax.Pkg00Front16.slice_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.slice_sub

/-- info: 'SvelteSyntax.Pkg00Front16.T.cps' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.T.cps

/-- info: 'SvelteSyntax.Pkg00Front16.foldl_chars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.foldl_chars

/-- info: 'SvelteSyntax.Pkg00Front16.letters_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.letters_of

/-- info: 'SvelteSyntax.Pkg00Front16.inv_opt'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.inv_opt'

/-- info: 'SvelteSyntax.Pkg00Front16.star_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.star_mem

/-- info: 'SvelteSyntax.Pkg00Front16.quote_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.quote_start

/-- info: 'SvelteSyntax.Pkg00Front16.ns_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ns_start

/-- info: 'SvelteSyntax.Pkg00Front16.decl_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.decl_first

/-- info: 'SvelteSyntax.Pkg00Front16.flags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.flags_eq

/-- info: 'SvelteSyntax.Pkg00Front16.need_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.need_h

/-- info: 'SvelteSyntax.Pkg00Front16.picks_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.picks_h

/-- info: 'SvelteSyntax.Pkg00Front16.pickq_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.pickq_h

/-- info: 'SvelteSyntax.Pkg00Front16.ident_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.ident_h

/-- info: 'SvelteSyntax.Pkg00Front16.attrText_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.attrText_h

/-- info: 'SvelteSyntax.Pkg00Front16.lettersFrom_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.lettersFrom_eq

/-- info: 'SvelteSyntax.Pkg00Front16.flags_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.flags_w

/-- info: 'SvelteSyntax.Pkg00Front16.attribute_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.attribute_w

/-- info: 'SvelteSyntax.Pkg00Front16.type_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.type_w

/-- info: 'SvelteSyntax.Pkg00Front16.combinator_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.combinator_w

/-- info: 'SvelteSyntax.Pkg00Front16.assemble_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.assemble_w

/-- info: 'SvelteSyntax.Pkg00Front16.simpleAlt_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.simpleAlt_w

/-- info: 'SvelteSyntax.Pkg00Front16.simple_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.simple_w

/-- info: 'SvelteSyntax.Pkg00Front16.compound_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.compound_w

/-- info: 'SvelteSyntax.Pkg00Front16.complex_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.complex_w

/-- info: 'SvelteSyntax.Pkg00Front16.list_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.list_w

/-- info: 'SvelteSyntax.Pkg00Front16.map_all' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.map_all

/-- info: 'SvelteSyntax.Pkg00Front16.value_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.value_w

/-- info: 'SvelteSyntax.Pkg00Front16.items_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.items_w

/-- info: 'SvelteSyntax.Pkg00Front16.all₂_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.all₂_append

/-- info: 'SvelteSyntax.Pkg00Front16.first_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.first_start

/-- info: 'SvelteSyntax.Pkg00Front16.hide_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.hide_property

/-- info: 'SvelteSyntax.Pkg00Front16.need_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.need_property

/-- info: 'SvelteSyntax.Pkg00Front16.declaration_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.declaration_w

/-- info: 'SvelteSyntax.Pkg00Front16.item_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.item_w

/-- info: 'SvelteSyntax.Pkg00Front16.block_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.block_w

/-- info: 'SvelteSyntax.Pkg00Front16.sheet_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sheet_w

/-- info: 'SvelteSyntax.Pkg00Front16.sheets_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.sheets_w

/-- info: 'SvelteSyntax.Pkg00Front16.zip_snd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.zip_snd

/-- info: 'SvelteSyntax.Pkg00Front16.styles_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front16.styles_w
