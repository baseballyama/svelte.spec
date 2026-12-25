/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 02-markup-04 (`Pkg02Markup04*.lean`), in
  the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg02Markup04Examples

/-- info: 'SvelteSyntax.Pkg02Markup04.ws_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ws_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.ext_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ext_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.braced_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.braced_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.Braced.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Braced.unique

/-- info: 'SvelteSyntax.Pkg02Markup04.Braced.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Braced.lt

/-- info: 'SvelteSyntax.Pkg02Markup04.pieces_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.pieces_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.pieces_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.pieces_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.quotes_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.quotes_reader

/-- info: 'SvelteSyntax.Pkg02Markup04.end_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.end_brace

/-- info: 'SvelteSyntax.Pkg02Markup04.bare_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.bare_reader

/-- info: 'SvelteSyntax.Pkg02Markup04.Pieces.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Pieces.le

/-- info: 'SvelteSyntax.Pkg02Markup04.exprs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.exprs_eq

/-- info: 'SvelteSyntax.Pkg02Markup04.chunks_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.chunks_go

/-- info: 'SvelteSyntax.Pkg02Markup04.Chunks.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Chunks.le

/-- info: 'SvelteSyntax.Pkg02Markup04.Chunks.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Chunks.unique

/-- info: 'SvelteSyntax.Pkg02Markup04.Chunks.pieces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Chunks.pieces

/-- info: 'SvelteSyntax.Pkg02Markup04.quoteCp_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.quoteCp_eq

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.slash_text

/-- info: 'SvelteSyntax.Pkg02Markup04.at_quote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.at_quote

/-- info: 'SvelteSyntax.Pkg02Markup04.value_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.value_quoted

/-- info: 'SvelteSyntax.Pkg02Markup04.value_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.value_bare

/-- info: 'SvelteSyntax.Pkg02Markup04.value_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.value_slash

/-- info: 'SvelteSyntax.Pkg02Markup04.value_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.value_some

/-- info: 'SvelteSyntax.Pkg02Markup04.value_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.value_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.ValueAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ValueAt.unique

/-- info: 'SvelteSyntax.Pkg02Markup04.ValueAt.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ValueAt.lt

/-- info: 'SvelteSyntax.Pkg02Markup04.dirTable_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.dirTable_text

/-- info: 'SvelteSyntax.Pkg02Markup04.prefix_chars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.prefix_chars

/-- info: 'SvelteSyntax.Pkg02Markup04.prefix_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.prefix_run

/-- info: 'SvelteSyntax.Pkg02Markup04.Run.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Run.drop

/-- info: 'SvelteSyntax.Pkg02Markup04.Run.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Run.extend

/-- info: 'SvelteSyntax.Pkg02Markup04.bar_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.bar_name

/-- info: 'SvelteSyntax.Pkg02Markup04.mods_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.mods_run

/-- info: 'SvelteSyntax.Pkg02Markup04.char_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.char_iff

/-- info: 'SvelteSyntax.Pkg02Markup04.run_parts' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.run_parts

/-- info: 'SvelteSyntax.Pkg02Markup04.bars_mods' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.bars_mods

/-- info: 'SvelteSyntax.Pkg02Markup04.lt_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.lt_size

/-- info: 'SvelteSyntax.Pkg02Markup04.directive_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.directive_of

/-- info: 'SvelteSyntax.Pkg02Markup04.directive_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.directive_total

/-- info: 'SvelteSyntax.Pkg02Markup04.dir_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.dir_some

/-- info: 'SvelteSyntax.Pkg02Markup04.dir_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.dir_none

/-- info: 'SvelteSyntax.Pkg02Markup04.matchT_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.matchT_strip

/-- info: 'SvelteSyntax.Pkg02Markup04.itemAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.itemAt_of

/-- info: 'SvelteSyntax.Pkg02Markup04.at_row' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.at_row

/-- info: 'SvelteSyntax.Pkg02Markup04.directive_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.directive_item

/-- info: 'SvelteSyntax.Pkg02Markup04.run_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.run_ten

/-- info: 'SvelteSyntax.Pkg02Markup04.inv_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.inv_opt

/-- info: 'SvelteSyntax.Pkg02Markup04.until_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.until_stop

/-- info: 'SvelteSyntax.Pkg02Markup04.until_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.until_size

/-- info: 'SvelteSyntax.Pkg02Markup04.comment_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.comment_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.CommentText.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.CommentText.unique

/-- info: 'SvelteSyntax.Pkg02Markup04.CommentText.first' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.CommentText.first

/-- info: 'SvelteSyntax.Pkg02Markup04.comment_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.comment_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.tail_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tail_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.tail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tail_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.name_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.name_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.ident_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ident_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.ident_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ident_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.ident_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ident_first

/-- info: 'SvelteSyntax.Pkg02Markup04.item_ok_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.item_ok_label

/-- info: 'SvelteSyntax.Pkg02Markup04.item_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.item_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.name_first' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.name_first

/-- info: 'SvelteSyntax.Pkg02Markup04.item_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.item_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.item_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.item_iff

/-- info: 'SvelteSyntax.Pkg02Markup04.ItemText.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ItemText.unique

/-- info: 'SvelteSyntax.Pkg02Markup04.ItemText.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ItemText.first

/-- info: 'SvelteSyntax.Pkg02Markup04.startTag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.startTag_eq

/-- info: 'SvelteSyntax.Pkg02Markup04.no_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.no_item

/-- info: 'SvelteSyntax.Pkg02Markup04.startTag_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.startTag_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.tagItems_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tagItems_match

/-- info: 'SvelteSyntax.Pkg02Markup04.startTag_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.startTag_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.prop_some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.prop_some

/-- info: 'SvelteSyntax.Pkg02Markup04.Unicode.letters' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Unicode.letters

/-- info: 'SvelteSyntax.Pkg02Markup04.char_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.char_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.run_exists

/-- info: 'SvelteSyntax.Pkg02Markup04.reads_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.reads_star

/-- info: 'SvelteSyntax.Pkg02Markup04.reads_star_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.reads_star_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.reads_plus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.reads_plus

/-- info: 'SvelteSyntax.Pkg02Markup04.reads_plus_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.reads_plus_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.run_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.run_text

/-- info: 'SvelteSyntax.Pkg02Markup04.text_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.text_run

/-- info: 'SvelteSyntax.Pkg02Markup04.ext_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ext_reads

/-- info: 'SvelteSyntax.Pkg02Markup04.lit_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.lit_reads

/-- info: 'SvelteSyntax.Pkg02Markup04.choice_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.choice_reads

/-- info: 'SvelteSyntax.Pkg02Markup04.part_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.part_reads

/-- info: 'SvelteSyntax.Pkg02Markup04.tails_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tails_inv

/-- info: 'SvelteSyntax.Pkg02Markup04.tails_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tails_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.componentName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.componentName_iff

/-- info: 'SvelteSyntax.Pkg02Markup04.name_not_svelte' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.name_not_svelte

/-- info: 'SvelteSyntax.Pkg02Markup04.kids_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.kids_kind

/-- info: 'SvelteSyntax.Pkg02Markup04.node_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.node_tree

/-- info: 'SvelteSyntax.Pkg02Markup04.nodeD_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.nodeD_tree

/-- info: 'SvelteSyntax.Pkg02Markup04.occurs_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.occurs_tree

/-- info: 'SvelteSyntax.Pkg02Markup04.self_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.self_end

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.slash_iff

/-- info: 'SvelteSyntax.Pkg02Markup04.tagged_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tagged_text

/-- info: 'SvelteSyntax.Pkg02Markup04.tagged_text_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tagged_text_of

/-- info: 'SvelteSyntax.Pkg02Markup04.svelte_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.svelte_prefix

/-- info: 'SvelteSyntax.Pkg02Markup04.prefix_svelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.prefix_svelte

/-- info: 'SvelteSyntax.Pkg02Markup04.regular_not_svelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.regular_not_svelte

/-- info: 'SvelteSyntax.Pkg02Markup04.regular_not_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.regular_not_component

/-- info: 'SvelteSyntax.Pkg02Markup04.svelte_rules' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.svelte_rules

/-- info: 'SvelteSyntax.Pkg02Markup04.tree_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tree_text

/-- info: 'SvelteSyntax.Pkg02Markup04.element_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.element_text

/-- info: 'SvelteSyntax.Pkg02Markup04.tag_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.tag_component

/-- info: 'SvelteSyntax.Pkg02Markup04.opens_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.opens_of

/-- info: 'SvelteSyntax.Pkg02Markup04.WsRun.self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.WsRun.self

/-- info: 'SvelteSyntax.Pkg02Markup04.brace_not_white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.brace_not_white

/-- info: 'SvelteSyntax.Pkg02Markup04.close_not_white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.close_not_white

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_not_white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.slash_not_white

/-- info: 'SvelteSyntax.Pkg02Markup04.ItemText.no_white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.ItemText.no_white

/-- info: 'SvelteSyntax.Pkg02Markup04.TagItems.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.TagItems.mem

/-- info: 'SvelteSyntax.Pkg02Markup04.TagItems.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.TagItems.unique

/-- info: 'SvelteSyntax.Pkg02Markup04.element_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.element_items

/-- info: 'SvelteSyntax.Pkg02Markup04.element_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.element_item

/-- info: 'SvelteSyntax.Pkg02Markup04.separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.separator

/-- info: 'SvelteSyntax.Pkg02Markup04.closed_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.closed_items

/-- info: 'SvelteSyntax.Pkg02Markup04.closed_braces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.closed_braces

/-- info: 'SvelteSyntax.Pkg02Markup04.comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.comments

/-- info: 'SvelteSyntax.Pkg02Markup04.comment_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.comment_component

/-- info: 'SvelteSyntax.Pkg02Markup04.attribute_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.attribute_name

/-- info: 'SvelteSyntax.Pkg02Markup04.name_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.name_accepted

/-- info: 'SvelteSyntax.Pkg02Markup04.name_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.name_chars

/-- info: 'SvelteSyntax.Pkg02Markup04.equals_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.equals_whitespace

/-- info: 'SvelteSyntax.Pkg02Markup04.attribute_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.attribute_value

/-- info: 'SvelteSyntax.Pkg02Markup04.directive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.directive_iff

/-- info: 'SvelteSyntax.Pkg02Markup04.element_directives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.element_directives

/-- info: 'SvelteSyntax.Pkg02Markup04.kind_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.kind_eq

/-- info: 'SvelteSyntax.Pkg02Markup04.directive_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.directive_accepted

/-- info: 'SvelteSyntax.Pkg02Markup04.element_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.element_directive

/-- info: 'SvelteSyntax.Pkg02Markup04.attribute_not_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.attribute_not_directive

/-- info: 'SvelteSyntax.Pkg02Markup04.directive_value_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.directive_value_accepted

/-- info: 'SvelteSyntax.Pkg02Markup04.unmark_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.unmark_reads

/-- info: 'SvelteSyntax.Pkg02Markup04.shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.shorthand

/-- info: 'SvelteSyntax.Pkg02Markup04.braces_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.braces_accepted

/-- info: 'SvelteSyntax.Pkg02Markup04.spread_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.spread_iff

/-- info: 'SvelteSyntax.Pkg02Markup04.spread_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.spread_only

/-- info: 'SvelteSyntax.Pkg02Markup04.quote_not_brace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.quote_not_brace

/-- info: 'SvelteSyntax.Pkg02Markup04.Chunks.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Chunks.cover

/-- info: 'SvelteSyntax.Pkg02Markup04.chunks_bare' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.chunks_bare

/-- info: 'SvelteSyntax.Pkg02Markup04.chunks_quoted' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.chunks_quoted

/-- info: 'SvelteSyntax.Pkg02Markup04.quoted_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.quoted_value

/-- info: 'SvelteSyntax.Pkg02Markup04.quoted_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.quoted_text

/-- info: 'SvelteSyntax.Pkg02Markup04.unquoted_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.unquoted_value

/-- info: 'SvelteSyntax.Pkg02Markup04.unquoted_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.unquoted_text

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.slash_value

/-- info: 'SvelteSyntax.Pkg02Markup04.TagItems.at_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.TagItems.at_close

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.slash_element

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.slash_directive

/-- info: 'SvelteSyntax.Pkg02Markup04.slash_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.slash_accepted

/-- info: 'SvelteSyntax.Pkg02Markup04.brace_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.brace_value

/-- info: 'SvelteSyntax.Pkg02Markup04.element_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.element_value

/-- info: 'SvelteSyntax.Pkg02Markup04.element_directive_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg02Markup04.element_directive_value

/-- info: 'SvelteSyntax.Pkg02Markup04.element_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.element_class

/-- info: 'SvelteSyntax.Pkg02Markup04.capitalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.capitalized

/-- info: 'SvelteSyntax.Pkg02Markup04.dotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.dotted

/-- info: 'SvelteSyntax.Pkg02Markup04.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.regular

/-- info: 'SvelteSyntax.Pkg02Markup04.custom_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.custom_element

/-- info: 'SvelteSyntax.Pkg02Markup04.class_of_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.class_of_name

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.ascii_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.ascii_ok

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.ascii_unicode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.ascii_unicode

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.sound

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.ident

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.name_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.name_of

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.chars' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.chars

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.no_dir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.no_dir

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.one_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.one_tag

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.quoted_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.quoted_item

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.empty_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.empty_item

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.shorthand_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.shorthand_item

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.spread_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.spread_item

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.line_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.line_comment

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.block_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.block_comment

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.expression_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.expression_value

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.last_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.last_items

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.from_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.from_spread

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.accepted

/-- info: 'SvelteSyntax.Pkg02Markup04.Examples.occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup04.Examples.occurs
