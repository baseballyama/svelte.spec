/-
  Annex D.5 (SvelteStatic), work package 00-front-16: axiom audit of the modules `SvelteStatic/Pkg00Front16*.lean`
  (notation.tests.whitespace-insignificant), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem that is written in the modules is listed, in file order; those
  that the command `param` proves (SvelteStatic/Pkg00Front16Tool.lean) are used by the listed ones.
-/
import SvelteStatic.Pkg00Front16
import SvelteStatic.Pkg00Front16Act
import SvelteStatic.Pkg00Front16Brace
import SvelteStatic.Pkg00Front16Check
import SvelteStatic.Pkg00Front16Command
import SvelteStatic.Pkg00Front16Component
import SvelteStatic.Pkg00Front16Core
import SvelteStatic.Pkg00Front16Css
import SvelteStatic.Pkg00Front16Examples
import SvelteStatic.Pkg00Front16Ignore
import SvelteStatic.Pkg00Front16More
import SvelteStatic.Pkg00Front16Rel
import SvelteStatic.Pkg00Front16Source
import SvelteStatic.Pkg00Front16Static
import SvelteStatic.Pkg00Front16Types

/-- info: 'SvelteStatic.Pkg00Front16.bareJs_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareJs_m

/-- info: 'SvelteStatic.Pkg00Front16.bare_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bare_m

/-- info: 'SvelteStatic.Pkg00Front16.bareL_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareL_m

/-- info: 'SvelteStatic.Pkg00Front16.bareO_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareO_m

/-- info: 'SvelteStatic.Pkg00Front16.bareC_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareC_m

/-- info: 'SvelteStatic.Pkg00Front16.bareB_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareB_m

/-- info: 'SvelteStatic.Pkg00Front16.bareL_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareL_map

/-- info: 'SvelteStatic.Pkg00Front16.js_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.js_id

/-- info: 'SvelteStatic.Pkg00Front16.ident_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ident_id

/-- info: 'SvelteStatic.Pkg00Front16.span_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.span_id

/-- info: 'SvelteStatic.Pkg00Front16.chunk_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.chunk_id

/-- info: 'SvelteStatic.Pkg00Front16.value_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.value_id

/-- info: 'SvelteStatic.Pkg00Front16.item_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.item_id

/-- info: 'SvelteStatic.Pkg00Front16.items_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.items_id

/-- info: 'SvelteStatic.Pkg00Front16.ojs_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ojs_id

/-- info: 'SvelteStatic.Pkg00Front16.oident_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.oident_id

/-- info: 'SvelteStatic.Pkg00Front16.node_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.node_id

/-- info: 'SvelteStatic.Pkg00Front16.nodes_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nodes_id

/-- info: 'SvelteStatic.Pkg00Front16.onodes_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.onodes_id

/-- info: 'SvelteStatic.Pkg00Front16.clause_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.clause_id

/-- info: 'SvelteStatic.Pkg00Front16.branches_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.branches_id

/-- info: 'SvelteStatic.Pkg00Front16.sameComp_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.sameComp_refl

/-- info: 'SvelteStatic.Pkg00Front16.all_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.all_refl

/-- info: 'SvelteStatic.Pkg00Front16.outputs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.outputs_same

/-- info: 'SvelteStatic.Pkg00Front16.Answers.refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.refs

/-- info: 'SvelteStatic.Pkg00Front16.Answers.ext₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.ext₁

/-- info: 'SvelteStatic.Pkg00Front16.Answers.ext₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.ext₂

/-- info: 'SvelteStatic.Pkg00Front16.Answers.vis₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.vis₁

/-- info: 'SvelteStatic.Pkg00Front16.Answers.vis₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.vis₂

/-- info: 'SvelteStatic.Pkg00Front16.Answers.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.top

/-- info: 'SvelteStatic.Pkg00Front16.Answers.par₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.par₁

/-- info: 'SvelteStatic.Pkg00Front16.Answers.par₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.par₂

/-- info: 'SvelteStatic.Pkg00Front16.eTopLevel_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.eTopLevel_g

/-- info: 'SvelteStatic.Pkg00Front16.Answers.env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Answers.env

/-- info: 'SvelteStatic.Pkg00Front16.braceErr_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.braceErr_mono

/-- info: 'SvelteStatic.Pkg00Front16.differ_there' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.differ_there

/-- info: 'SvelteStatic.Pkg00Front16.whitespace_insignificant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.whitespace_insignificant

/-- info: 'SvelteStatic.Pkg00Front16.span_a' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.span_a

/-- info: 'SvelteStatic.Pkg00Front16.espan_a' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.espan_a

/-- info: 'SvelteStatic.Pkg00Front16.js_a' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.js_a

/-- info: 'SvelteStatic.Pkg00Front16.ident_a' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ident_a

/-- info: 'SvelteStatic.Pkg00Front16.chunk_a' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.chunk_a

/-- info: 'SvelteStatic.Pkg00Front16.value_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.value_a

/-- info: 'SvelteStatic.Pkg00Front16.directive_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.directive_a

/-- info: 'SvelteStatic.Pkg00Front16.item_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.item_a

/-- info: 'SvelteStatic.Pkg00Front16.node_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.node_a

/-- info: 'SvelteStatic.Pkg00Front16.nodes_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nodes_a

/-- info: 'SvelteStatic.Pkg00Front16.element_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.element_a

/-- info: 'SvelteStatic.Pkg00Front16.branch_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.branch_a

/-- info: 'SvelteStatic.Pkg00Front16.branches_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.branches_a

/-- info: 'SvelteStatic.Pkg00Front16.optNodes_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.optNodes_a

/-- info: 'SvelteStatic.Pkg00Front16.clause_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.clause_a

/-- info: 'SvelteStatic.Pkg00Front16.optClause_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.optClause_a

/-- info: 'SvelteStatic.Pkg00Front16.import_a' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.import_a

/-- info: 'SvelteStatic.Pkg00Front16.top_a' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.top_a

/-- info: 'SvelteStatic.Pkg00Front16.script_a' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.script_a

/-- info: 'SvelteStatic.Pkg00Front16.child_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.child_g

/-- info: 'SvelteStatic.Pkg00Front16.inside_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.inside_g

/-- info: 'SvelteStatic.Pkg00Front16.inside_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.inside_inv

/-- info: 'SvelteStatic.Pkg00Front16.spanN_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.spanN_eq

/-- info: 'SvelteStatic.Pkg00Front16.l2_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.l2_map

/-- info: 'SvelteStatic.Pkg00Front16.moved_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.moved_of

/-- info: 'SvelteStatic.Pkg00Front16.fragmentDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.fragmentDiags_eq

/-- info: 'SvelteStatic.Pkg00Front16.flatMapCongr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.flatMapCongr

/-- info: 'SvelteStatic.Pkg00Front16.template_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.template_congr

/-- info: 'SvelteStatic.Pkg00Front16.base_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.base_congr

/-- info: 'SvelteStatic.Pkg00Front16.template_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.template_filter

/-- info: 'SvelteStatic.Pkg00Front16.base_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.base_filter

/-- info: 'SvelteStatic.Pkg00Front16.classNames_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.classNames_congr

/-- info: 'SvelteStatic.Pkg00Front16.unifiedLate_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.unifiedLate_congr

/-- info: 'SvelteStatic.Pkg00Front16.suppressed_bue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.suppressed_bue

/-- info: 'SvelteStatic.Pkg00Front16.unifiedLate_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.unifiedLate_brace

/-- info: 'SvelteStatic.Pkg00Front16.unifiedLate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.unifiedLate_eq

/-- info: 'SvelteStatic.Pkg00Front16.behaviors_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.behaviors_same

/-- info: 'SvelteStatic.Pkg00Front16.L2.zip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.zip

/-- info: 'SvelteStatic.Pkg00Front16.L2.ofZip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.ofZip

/-- info: 'SvelteStatic.Pkg00Front16.R.List.mergeSort' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.mergeSort

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.noSpan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.noSpan

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.instInhabitedSpan.default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.instInhabitedSpan.default

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.Es.outerScope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.Es.outerScope

/-- info: 'SvelteStatic.Pkg00Front16.I.SvelteStatic.Es.ScopeId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.I.SvelteStatic.Es.ScopeId

/-- info: 'SvelteStatic.Pkg00Front16.mapInj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.mapInj

/-- info: 'SvelteStatic.Pkg00Front16.omapInj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.omapInj

/-- info: 'SvelteStatic.Pkg00Front16.spanInj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.spanInj

/-- info: 'SvelteStatic.Pkg00Front16.jsInj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.jsInj

/-- info: 'SvelteStatic.Pkg00Front16.I.SvelteCore.Js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.I.SvelteCore.Js

/-- info: 'SvelteStatic.Pkg00Front16.I.SvelteStatic.Binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.I.SvelteStatic.Binding

/-- info: 'SvelteStatic.Pkg00Front16.I.SvelteStatic.Diagnostic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.I.SvelteStatic.Diagnostic

/-- info: 'SvelteStatic.Pkg00Front16.R.List.get?Internal' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.get?Internal

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.instInhabitedSpan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.instInhabitedSpan

/-- info: 'SvelteStatic.Pkg00Front16.Cmp.LE.start.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Cmp.LE.start.start

/-- info: 'SvelteStatic.Pkg00Front16.Cmp.LE.stop.stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Cmp.LE.stop.stop

/-- info: 'SvelteStatic.Pkg00Front16.Cmp.LE.stop.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Cmp.LE.stop.start

/-- info: 'SvelteStatic.Pkg00Front16.Cmp.LT.start.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Cmp.LT.start.start

/-- info: 'SvelteStatic.Pkg00Front16.Cmp.LT.start.stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Cmp.LT.start.stop

/-- info: 'SvelteStatic.Pkg00Front16.Cmp.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Cmp.zero

/-- info: 'SvelteStatic.Pkg00Front16.bareShapeN_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bareShapeN_ge

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.SyntaxTable.fragments' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.SyntaxTable.fragments

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.SyntaxTable.toJsSyntax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.SyntaxTable.toJsSyntax

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.Es.deriveSyntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.Es.deriveSyntax

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.JsSyntax.bareShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.JsSyntax.bareShape

/-- info: 'SvelteStatic.Pkg00Front16.L2.withMem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.withMem

/-- info: 'SvelteStatic.Pkg00Front16.closedBy_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.closedBy_cons

/-- info: 'SvelteStatic.Pkg00Front16.autoClosed_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.autoClosed_cons

/-- info: 'SvelteStatic.Pkg00Front16.closerOf_move' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.closerOf_move

/-- info: 'SvelteStatic.Pkg00Front16.autoClosed_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.autoClosed_move

/-- info: 'SvelteStatic.Pkg00Front16.andBeq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.andBeq

/-- info: 'SvelteStatic.Pkg00Front16.listBeq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.listBeq

/-- info: 'SvelteStatic.Pkg00Front16.optBeq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.optBeq

/-- info: 'SvelteStatic.Pkg00Front16.jsBeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.jsBeq

/-- info: 'SvelteStatic.Pkg00Front16.keyBeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.keyBeq

/-- info: 'SvelteStatic.Pkg00Front16.propBeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.propBeq

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.instBEqExprShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.instBEqExprShape

/-- info: 'SvelteStatic.Pkg00Front16.O2.none'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.none'

/-- info: 'SvelteStatic.Pkg00Front16.O2.some'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.some'

/-- info: 'SvelteStatic.Pkg00Front16.ignoreNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ignoreNodes

/-- info: 'SvelteStatic.Pkg00Front16.ignoreLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ignoreLast

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.scriptIgnoreComment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.scriptIgnoreComment

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.XCtx.styleIgnoreComment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.XCtx.styleIgnoreComment

/-- info: 'SvelteStatic.Pkg00Front16.zspan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.zspan

/-- info: 'SvelteStatic.Pkg00Front16.act_nSimple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nSimple

/-- info: 'SvelteStatic.Pkg00Front16.act_nSimples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nSimples

/-- info: 'SvelteStatic.Pkg00Front16.act_nRelative' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nRelative

/-- info: 'SvelteStatic.Pkg00Front16.act_nRelatives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nRelatives

/-- info: 'SvelteStatic.Pkg00Front16.act_nComplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nComplex

/-- info: 'SvelteStatic.Pkg00Front16.act_nComplexes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nComplexes

/-- info: 'SvelteStatic.Pkg00Front16.act_nList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nList

/-- info: 'SvelteStatic.Pkg00Front16.act_nNode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nNode

/-- info: 'SvelteStatic.Pkg00Front16.act_nNodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.act_nNodes

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.Css.sheetDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.Css.sheetDiags

/-- info: 'SvelteStatic.Pkg00Front16.R.ite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.ite

/-- info: 'SvelteStatic.Pkg00Front16.R.dite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.dite

/-- info: 'SvelteStatic.Pkg00Front16.R.cond' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.cond

/-- info: 'SvelteStatic.Pkg00Front16.R.Decidable.decide' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Decidable.decide

/-- info: 'SvelteStatic.Pkg00Front16.R.And' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.And

/-- info: 'SvelteStatic.Pkg00Front16.R.Or' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Or

/-- info: 'SvelteStatic.Pkg00Front16.R.Not' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Not

/-- info: 'SvelteStatic.Pkg00Front16.R.Iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Iff

/-- info: 'SvelteStatic.Pkg00Front16.R.BEq.mk' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.BEq.mk

/-- info: 'SvelteStatic.Pkg00Front16.R.BEq.beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.BEq.beq

/-- info: 'SvelteStatic.Pkg00Front16.R.bne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.bne

/-- info: 'SvelteStatic.Pkg00Front16.R.instBEqOfDecidableEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.instBEqOfDecidableEq

/-- info: 'SvelteStatic.Pkg00Front16.R.instBEqOption' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.instBEqOption

/-- info: 'SvelteStatic.Pkg00Front16.R.instBEqProd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.instBEqProd

/-- info: 'SvelteStatic.Pkg00Front16.R.List.beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.beq

/-- info: 'SvelteStatic.Pkg00Front16.R.List.instBEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.instBEq

/-- info: 'SvelteStatic.Pkg00Front16.R.Prod.mk' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Prod.mk

/-- info: 'SvelteStatic.Pkg00Front16.R.Prod.fst' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Prod.fst

/-- info: 'SvelteStatic.Pkg00Front16.R.Prod.snd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Prod.snd

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.none

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.some

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.isSome' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.isSome

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.isNone' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.isNone

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.getD' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.getD

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.map

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.bind

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.any' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.any

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.all' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.all

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.elim' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.elim

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.filter' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.filter

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.toList' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.toList

/-- info: 'SvelteStatic.Pkg00Front16.R.Option.orElse' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Option.orElse

/-- info: 'SvelteStatic.Pkg00Front16.R.List.nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.nil

/-- info: 'SvelteStatic.Pkg00Front16.R.List.cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.cons

/-- info: 'SvelteStatic.Pkg00Front16.R.List.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.append

/-- info: 'SvelteStatic.Pkg00Front16.R.List.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.length

/-- info: 'SvelteStatic.Pkg00Front16.R.List.isEmpty' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.isEmpty

/-- info: 'SvelteStatic.Pkg00Front16.R.List.reverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.reverse

/-- info: 'SvelteStatic.Pkg00Front16.R.List.head?' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.head?

/-- info: 'SvelteStatic.Pkg00Front16.R.List.headD' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.headD

/-- info: 'SvelteStatic.Pkg00Front16.R.List.tail' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.tail

/-- info: 'SvelteStatic.Pkg00Front16.R.List.getLast?' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.getLast?

/-- info: 'SvelteStatic.Pkg00Front16.R.List.getLastD' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.getLastD

/-- info: 'SvelteStatic.Pkg00Front16.R.List.take' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.take

/-- info: 'SvelteStatic.Pkg00Front16.R.List.drop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.drop

/-- info: 'SvelteStatic.Pkg00Front16.R.List.dropLast' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.dropLast

/-- info: 'SvelteStatic.Pkg00Front16.R.List.takeWhile' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.takeWhile

/-- info: 'SvelteStatic.Pkg00Front16.R.List.dropWhile' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.dropWhile

/-- info: 'SvelteStatic.Pkg00Front16.R.List.map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.map

/-- info: 'SvelteStatic.Pkg00Front16.R.List.filter' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.filter

/-- info: 'SvelteStatic.Pkg00Front16.R.List.filterMap' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.filterMap

/-- info: 'SvelteStatic.Pkg00Front16.R.List.flatten' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.flatten

/-- info: 'SvelteStatic.Pkg00Front16.R.List.flatMap' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.flatMap

/-- info: 'SvelteStatic.Pkg00Front16.R.List.find?' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.find?

/-- info: 'SvelteStatic.Pkg00Front16.R.List.findSome?' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.findSome?

/-- info: 'SvelteStatic.Pkg00Front16.R.List.any' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.any

/-- info: 'SvelteStatic.Pkg00Front16.R.List.all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.all

/-- info: 'SvelteStatic.Pkg00Front16.R.List.foldl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.foldl

/-- info: 'SvelteStatic.Pkg00Front16.R.List.foldr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.foldr

/-- info: 'SvelteStatic.Pkg00Front16.R.List.elem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.elem

/-- info: 'SvelteStatic.Pkg00Front16.R.List.contains' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.contains

/-- info: 'SvelteStatic.Pkg00Front16.R.List.lookup' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.lookup

/-- info: 'SvelteStatic.Pkg00Front16.R.List.zipIdx' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.zipIdx

/-- info: 'SvelteStatic.Pkg00Front16.R.List.zip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.zip

/-- info: 'SvelteStatic.Pkg00Front16.R.List.getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.getD

/-- info: 'SvelteStatic.Pkg00Front16.R.List.idxOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.idxOf

/-- info: 'SvelteStatic.Pkg00Front16.R.List.findIdx?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.findIdx?

/-- info: 'SvelteStatic.Pkg00Front16.R.List.eraseIdx' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.eraseIdx

/-- info: 'SvelteStatic.Pkg00Front16.R.List.eraseDups' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.eraseDups

/-- info: 'SvelteStatic.Pkg00Front16.R.Membership.mem_list' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.Membership.mem_list

/-- info: 'SvelteStatic.Pkg00Front16.R.E2.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.E2.bind

/-- info: 'SvelteStatic.Pkg00Front16.R.stateFoldrM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.stateFoldrM

/-- info: 'SvelteStatic.Pkg00Front16.R.stateFilterMapM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.stateFilterMapM

/-- info: 'SvelteStatic.Pkg00Front16.R.stateForIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.stateForIn

/-- info: 'SvelteStatic.Pkg00Front16.R.exceptForM' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.exceptForM

/-- info: 'SvelteStatic.Pkg00Front16.O2.inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.inj

/-- info: 'SvelteStatic.Pkg00Front16.exceptError' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.exceptError

/-- info: 'SvelteStatic.Pkg00Front16.exceptOk' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.exceptOk

/-- info: 'SvelteStatic.Pkg00Front16.eqInj' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.eqInj

/-- info: 'SvelteStatic.Pkg00Front16.P2.inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.inj

/-- info: 'SvelteStatic.Pkg00Front16.I.SvelteCore.Span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.I.SvelteCore.Span

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.Span.contains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.Span.contains

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.Span.precedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.Span.precedes

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteCore.instBEqSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteCore.instBEqSpan

/-- info: 'SvelteStatic.Pkg00Front16.sp_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.sp_id

/-- info: 'SvelteStatic.Pkg00Front16.bare_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.bare_n

/-- info: 'SvelteStatic.Pkg00Front16.globalPseudo_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.globalPseudo_n

/-- info: 'SvelteStatic.Pkg00Front16.isType_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.isType_n

/-- info: 'SvelteStatic.Pkg00Front16.single_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.single_n

/-- info: 'SvelteStatic.Pkg00Front16.unscoped_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.unscoped_n

/-- info: 'SvelteStatic.Pkg00Front16.allList_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.allList_n

/-- info: 'SvelteStatic.Pkg00Front16.allComplexes_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.allComplexes_n

/-- info: 'SvelteStatic.Pkg00Front16.allRelatives_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.allRelatives_n

/-- info: 'SvelteStatic.Pkg00Front16.isGlobal_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.isGlobal_n

/-- info: 'SvelteStatic.Pkg00Front16.allSimples_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.allSimples_n

/-- info: 'SvelteStatic.Pkg00Front16.complexes_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.complexes_n

/-- info: 'SvelteStatic.Pkg00Front16.complexesList_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.complexesList_n

/-- info: 'SvelteStatic.Pkg00Front16.complexesRel_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.complexesRel_n

/-- info: 'SvelteStatic.Pkg00Front16.complexesSimples_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.complexesSimples_n

/-- info: 'SvelteStatic.Pkg00Front16.rel_sel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.rel_sel

/-- info: 'SvelteStatic.Pkg00Front16.rel_span' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.rel_span

/-- info: 'SvelteStatic.Pkg00Front16.rel_comb' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.rel_comb

/-- info: 'SvelteStatic.Pkg00Front16.com_rel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.com_rel

/-- info: 'SvelteStatic.Pkg00Front16.list_sel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.list_sel

/-- info: 'SvelteStatic.Pkg00Front16.list_span' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.list_span

/-- info: 'SvelteStatic.Pkg00Front16.nesting_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nesting_n

/-- info: 'SvelteStatic.Pkg00Front16.starts_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.starts_n

/-- info: 'SvelteStatic.Pkg00Front16.lone_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.lone_n

/-- info: 'SvelteStatic.Pkg00Front16.blockRule_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.blockRule_n

/-- info: 'SvelteStatic.Pkg00Front16.loneBlock_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.loneBlock_n

/-- info: 'SvelteStatic.Pkg00Front16.first_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.first_n

/-- info: 'SvelteStatic.Pkg00Front16.simpleSpan_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.simpleSpan_n

/-- info: 'SvelteStatic.Pkg00Front16.args_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.args_n

/-- info: 'SvelteStatic.Pkg00Front16.head_n' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.head_n

/-- info: 'SvelteStatic.Pkg00Front16.complexDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.complexDiags_eq

/-- info: 'SvelteStatic.Pkg00Front16.complexDiags_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.complexDiags_n

/-- info: 'SvelteStatic.Pkg00Front16.exempt_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.exempt_n

/-- info: 'SvelteStatic.Pkg00Front16.ruleDiags_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ruleDiags_n

/-- info: 'SvelteStatic.Pkg00Front16.nodesDiags_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nodesDiags_n

/-- info: 'SvelteStatic.Pkg00Front16.nodeDiags_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nodeDiags_n

/-- info: 'SvelteStatic.Pkg00Front16.sheetDiags_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.sheetDiags_n

/-- info: 'SvelteStatic.Pkg00Front16.letterX_some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.letterX_some

/-- info: 'SvelteStatic.Pkg00Front16.letter_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.letter_answers

/-- info: 'SvelteStatic.Pkg00Front16.example_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.example_pair

/-- info: 'SvelteStatic.Pkg00Front16.noFacts_move' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.noFacts_move

/-- info: 'SvelteStatic.Pkg00Front16.noFacts_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.noFacts_apart

/-- info: 'SvelteStatic.Pkg00Front16.example_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.example_brace

/-- info: 'SvelteStatic.Pkg00Front16.example_behavior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.example_behavior

/-- info: 'SvelteStatic.Pkg00Front16.eventRules_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.eventRules_eq

/-- info: 'SvelteStatic.Pkg00Front16.tags_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.tags_cons

/-- info: 'SvelteStatic.Pkg00Front16.L2.map_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.map_mem

/-- info: 'SvelteStatic.Pkg00Front16.R.SvelteStatic.Pkg02Markup06.tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.SvelteStatic.Pkg02Markup06.tags

/-- info: 'SvelteStatic.Pkg00Front16.closeError_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.closeError_same

/-- info: 'SvelteStatic.Pkg00Front16.rules_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.rules_same

/-- info: 'SvelteStatic.Pkg00Front16.rulesCtx_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.rulesCtx_move

/-- info: 'SvelteStatic.Pkg00Front16.Mv.en_le' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.en_le

/-- info: 'SvelteStatic.Pkg00Front16.Mv.en_succ' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.en_succ

/-- info: 'SvelteStatic.Pkg00Front16.Mv.zero' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.zero

/-- info: 'SvelteStatic.Pkg00Front16.Mv.st_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.st_lt

/-- info: 'SvelteStatic.Pkg00Front16.Mv.st_lt_en' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.st_lt_en

/-- info: 'SvelteStatic.Pkg00Front16.Mv.st_lt_en_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.st_lt_en_iff

/-- info: 'SvelteStatic.Pkg00Front16.Mv.st_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.st_le_iff

/-- info: 'SvelteStatic.Pkg00Front16.Mv.en_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.en_le_iff

/-- info: 'SvelteStatic.Pkg00Front16.Mv.st_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.st_lt_iff

/-- info: 'SvelteStatic.Pkg00Front16.Mv.st_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.st_inj

/-- info: 'SvelteStatic.Pkg00Front16.Mv.en_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.en_inj

/-- info: 'SvelteStatic.Pkg00Front16.Mv.en_le_st_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.en_le_st_iff

/-- info: 'SvelteStatic.Pkg00Front16.Mv.en_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.en_zero

/-- info: 'SvelteStatic.Pkg00Front16.Mv.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Mv.length_le

/-- info: 'SvelteStatic.Pkg00Front16.L2.rfl'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.rfl'

/-- info: 'SvelteStatic.Pkg00Front16.O2.rfl'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.rfl'

/-- info: 'SvelteStatic.Pkg00Front16.E2.rfl'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.E2.rfl'

/-- info: 'SvelteStatic.Pkg00Front16.P2.fst' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.fst

/-- info: 'SvelteStatic.Pkg00Front16.P2.snd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.snd

/-- info: 'SvelteStatic.Pkg00Front16.P2.rfl'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.rfl'

/-- info: 'SvelteStatic.Pkg00Front16.L2.toEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.toEq

/-- info: 'SvelteStatic.Pkg00Front16.O2.toEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.toEq

/-- info: 'SvelteStatic.Pkg00Front16.E2.toEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.E2.toEq

/-- info: 'SvelteStatic.Pkg00Front16.P2.toEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.toEq

/-- info: 'SvelteStatic.Pkg00Front16.L2.ofMap' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.ofMap

/-- info: 'SvelteStatic.Pkg00Front16.O2.ofMap' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.ofMap

/-- info: 'SvelteStatic.Pkg00Front16.L2.toMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.toMap

/-- info: 'SvelteStatic.Pkg00Front16.O2.toMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.toMap

/-- info: 'SvelteStatic.Pkg00Front16.L2.ofEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.ofEq

/-- info: 'SvelteStatic.Pkg00Front16.O2.ofEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.ofEq

/-- info: 'SvelteStatic.Pkg00Front16.E2.ofEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.E2.ofEq

/-- info: 'SvelteStatic.Pkg00Front16.P2.ofEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.ofEq

/-- info: 'SvelteStatic.Pkg00Front16.B2.ofEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.B2.ofEq

/-- info: 'SvelteStatic.Pkg00Front16.O2.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.O2.mono

/-- info: 'SvelteStatic.Pkg00Front16.P2.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.P2.mono

/-- info: 'SvelteStatic.Pkg00Front16.L2.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.append

/-- info: 'SvelteStatic.Pkg00Front16.L2.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.length

/-- info: 'SvelteStatic.Pkg00Front16.L2.reverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.reverse

/-- info: 'SvelteStatic.Pkg00Front16.L2.get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.get

/-- info: 'SvelteStatic.Pkg00Front16.L2.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.mono

/-- info: 'SvelteStatic.Pkg00Front16.L2.mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.mem

/-- info: 'SvelteStatic.Pkg00Front16.L2.mem'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.mem'

/-- info: 'SvelteStatic.Pkg00Front16.L2.nilIff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.L2.nilIff

/-- info: 'SvelteStatic.Pkg00Front16.chr_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.chr_iff

/-- info: 'SvelteStatic.Pkg00Front16.endTagName_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.endTagName_eq

/-- info: 'SvelteStatic.Pkg00Front16.nameCp_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.nameCp_ws

/-- info: 'SvelteStatic.Pkg00Front16.im_g' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.im_g

/-- info: 'SvelteStatic.Pkg00Front16.placed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.placed_of

/-- info: 'SvelteStatic.Pkg00Front16.braceFree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.braceFree_iff

/-- info: 'SvelteStatic.Pkg00Front16.Placed.moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Placed.moved

/-- info: 'SvelteStatic.Pkg00Front16.Placed.closer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.Placed.closer

/-- info: 'SvelteStatic.Pkg00Front16.rejected_of_braceError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.rejected_of_braceError

/-- info: 'SvelteStatic.Pkg00Front16.noBrace_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.noBrace_move

/-- info: 'SvelteStatic.Pkg00Front16.unifiedLate_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.unifiedLate_move

/-- info: 'SvelteStatic.Pkg00Front16.static_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.static_same

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteCore.IfBranch_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteCore.IfBranch_map

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteCore.Node_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteCore.Node_map

/-- info: 'SvelteStatic.Pkg00Front16.AO.SvelteCore.AwaitClause_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AO.SvelteCore.AwaitClause_map

/-- info: 'SvelteStatic.Pkg00Front16.AOL.SvelteCore.Node_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AOL.SvelteCore.Node_map

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteCore.CssComplexSelector_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteCore.CssComplexSelector_map

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteCore.CssRelativeSelector_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteCore.CssRelativeSelector_map

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteCore.CssSimpleSelector_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteCore.CssSimpleSelector_map

/-- info: 'SvelteStatic.Pkg00Front16.AO.SvelteCore.CssSelectorList_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AO.SvelteCore.CssSelectorList_map

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteCore.CssNode_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteCore.CssNode_map

/-- info: 'SvelteStatic.Pkg00Front16.AOL.SvelteCore.CssNode_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AOL.SvelteCore.CssNode_map

/-- info: 'SvelteStatic.Pkg00Front16.AL.SvelteStatic.Es.Es_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.AL.SvelteStatic.Es.Es_map

/-- info: 'SvelteStatic.Pkg00Front16.checkIgnores_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.checkIgnores_eq

/-- info: 'SvelteStatic.Pkg00Front16.R.List.replicate' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.R.List.replicate

/-- info: 'SvelteStatic.Pkg00Front16.mute_m' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.mute_m

/-- info: 'SvelteStatic.Pkg00Front16.muteL_m' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.muteL_m

/-- info: 'SvelteStatic.Pkg00Front16.muteO_m' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.muteO_m

/-- info: 'SvelteStatic.Pkg00Front16.muteC_m' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.muteC_m

/-- info: 'SvelteStatic.Pkg00Front16.muteB_m' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.muteB_m

/-- info: 'SvelteStatic.Pkg00Front16.mute_span' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.mute_span

/-- info: 'SvelteStatic.Pkg00Front16.child_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.child_mute

/-- info: 'SvelteStatic.Pkg00Front16.inside_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.inside_mute

/-- info: 'SvelteStatic.Pkg00Front16.mute_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.mute_placed

/-- info: 'SvelteStatic.Pkg00Front16.ignoreW_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ignoreW_congr

/-- info: 'SvelteStatic.Pkg00Front16.ignores_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ignores_same

/-- info: 'SvelteStatic.Pkg00Front16.ignores_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ignores_rejected

/-- info: 'SvelteStatic.Pkg00Front16.ignores_insignificant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.ignores_insignificant

/-- info: 'SvelteStatic.Pkg00Front16.example_precedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg00Front16.example_precedes
