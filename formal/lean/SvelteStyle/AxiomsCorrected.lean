import SvelteStyle.Boundary
import SvelteStyle.FullEscapes

/-! Axiom audit for FullEscapes.lean, HtmlSiblings.lean, Boundary.lean and the keyframes reader of
FullSheet.lean (Annex D.8). -/

/-- info: 'SvelteStyle.hexDigit_not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.hexDigit_not_ws

/-- info: 'SvelteStyle.take_hex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.take_hex

/-- info: 'SvelteStyle.unescF_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.unescF_writes

/-- info: 'SvelteStyle.cssUnescape_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cssUnescape_writes

/-- info: 'SvelteStyle.decode_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.decode_attr

/-- info: 'SvelteStyle.writes_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.writes_a

/-- info: 'SvelteStyle.Integ.sibScan_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibScan_html

/-- info: 'SvelteStyle.Integ.html_mem_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.html_mem_before

/-- info: 'SvelteStyle.Integ.apply_global_sib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.apply_global_sib

/-- info: 'SvelteStyle.Integ.htmlEntry_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.htmlEntry_not_global

/-- info: 'SvelteStyle.Integ.html_sibling_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.html_sibling_used

/-- info: 'SvelteStyle.Integ.boundary_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.boundary_frag

/-- info: 'SvelteStyle.Integ.boundary_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.boundary_renders

/-- info: 'SvelteStyle.Integ.boundary_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.boundary_nested

/-- info: 'SvelteStyle.Integ.boundary_inside_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.boundary_inside_siblings

/-- info: 'SvelteStyle.Integ.boundary_ancestors' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.boundary_ancestors

/-- info: 'SvelteStyle.BoundaryExamples.tB_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.BoundaryExamples.tB_renders

/-- info: 'SvelteStyle.BoundaryExamples.tB_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.BoundaryExamples.tB_kept

/-- info: 'SvelteStyle.BoundaryExamples.tF_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.BoundaryExamples.tF_renders

/-- info: 'SvelteStyle.BoundaryExamples.tF_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.BoundaryExamples.tF_kept

/-- info: 'SvelteStyle.BoundaryExamples.tW_html_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.BoundaryExamples.tW_html_kept

/-- info: 'SvelteStyle.filter_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.filter_free

/-- info: 'SvelteStyle.tokSplit_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_one

/-- info: 'SvelteStyle.tokSplit_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_first

/-- info: 'SvelteStyle.kfMarks_chars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kfMarks_chars

/-- info: 'SvelteStyle.kfStep_com' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kfStep_com

/-- info: 'SvelteStyle.kfStep_tok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kfStep_tok

/-- info: 'SvelteStyle.kfStep_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfStep_sep

/-- info: 'SvelteStyle.kfMarks_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfMarks_split

/-- info: 'SvelteStyle.kfTokM_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfTokM_free

/-- info: 'SvelteStyle.kfRewrite_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfRewrite_first

/-- info: 'SvelteStyle.kfMarks_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfMarks_rewrite

/-- info: 'SvelteStyle.kfText_kfTokM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfText_kfTokM

/-- info: 'SvelteStyle.kfMarks_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kfMarks_clean

/-- info: 'SvelteStyle.kfWord_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfWord_clean

/-- info: 'SvelteStyle.kfMarks_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfMarks_comment

/-- info: 'SvelteStyle.kfName_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfName_comment

/-- info: 'SvelteStyle.kfName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfName_clean

/-- info: 'SvelteStyle.kfTokens_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfTokens_adjacent

/-- info: 'SvelteStyle.kfTok_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfTok_string

/-- info: 'SvelteStyle.kfWord_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfWord_append
