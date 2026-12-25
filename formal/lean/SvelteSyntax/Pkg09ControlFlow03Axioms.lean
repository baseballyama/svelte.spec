/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: axiom audit of the theorems about the
  texts of the if, each, key and await blocks (sec-if-block-syntax, sec-each-block-syntax,
  sec-key-block-syntax, sec-await-block-syntax), in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules
  `Pkg09ControlFlow03*.lean` is listed.
-/
import SvelteSyntax.Pkg09ControlFlow03Examples

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Inside.of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Inside.of_at

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.low

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ofRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ofRun

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Opened.lts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Opened.lts

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Opened.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Opened.head

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Opened.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Opened.body

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.graft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.graft

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.block_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.block_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.clause_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.clause_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.element_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.element_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.options_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.options_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.dead_of_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.dead_of_inside

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.nil

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.cons

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.append

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.part_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.part_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.parts_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.parts_then

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.parts_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.parts_only

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ref_match' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ref_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ref_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ref_parts

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.opt_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.opt_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.choice_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.choice_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.opt_then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.opt_then

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.differ_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.differ_text

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.text

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.ws1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.ws1

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.text1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.text1

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.open

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.excludes

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Parts.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Parts.lt

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.no_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.no_ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ifElseIf_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ifElseIf_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ifElse_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ifElse_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ifClose_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ifClose_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ifRest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ifRest_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.if_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.if_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.keyClose_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.keyClose_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.key_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.key_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.next_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.next_of

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Next.maybe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Next.maybe

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.eachContext_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.eachContext_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.eachIndex_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.eachIndex_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.eachKey_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.eachKey_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.eachElse_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.eachElse_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.eachClose_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.eachClose_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.none_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.none_of

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Next.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Next.bound

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.maybe_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.maybe_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.each_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.each_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.awaitClose_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.awaitClose_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.lit_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.lit_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.inline_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.inline_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.clause_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.clause_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.then_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.then_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.catch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.catch_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ValueClause.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ValueClause.excludes

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.maybe_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.maybe_clause

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.inline_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.inline_rest

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.awaitClauses_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.awaitClauses_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.awaitRest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.awaitRest_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.await_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.nt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.nt_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.starts_of_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.starts_of_text

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Starts.hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Starts.hash

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Starts.others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Starts.others

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Starts.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Starts.block

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Starts.tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Starts.tags

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Starts.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Starts.node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Inside.within' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Inside.within

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Within.inside' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Within.inside

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.mand_no' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.mand_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.mand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.mand

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.mref' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.mref

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.mref_no' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.mref_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.mgraft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.mgraft

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.mbrace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.mbrace

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.byStart_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.byStart_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.block_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.block_node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.clause_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.clause_tail

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.noSlash_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.noSlash_sound

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.closedBy_noEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.closedBy_noEnd

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ref_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ref_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.node_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.node_element

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.no_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.no_special

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.svelte_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.svelte_part

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.omitted_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.omitted_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.fam_pick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.fam_pick

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.fam_pick'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.fam_pick'

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.element_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.element_node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.options_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.options_node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.raw_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.raw_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.iter_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.iter_of_tail

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.RestOf.item' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.RestOf.item

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.itemTail_node' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.itemTail_node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.complete

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.starΓ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.starΓ

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.refΓ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.refΓ

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.notΓ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.notΓ

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.iterΓ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.iterΓ

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.cls_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.cls_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.node_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.node_hit

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.node_hit.star_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.node_hit.star_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.iter_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.iter_hit

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.content_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.content_hit

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.ref_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.ref_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.clauses_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.clauses_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.close_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.close_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.TailAt.unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.TailAt.unique

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.no_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.no_tail

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Within.root_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Within.root_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.tail_of_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.tail_of_iter

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.needs

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.accepted_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.item_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.item_node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Inside.reached' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Inside.reached

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.rejected_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.rejected_of_node

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.accepts

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.rejects

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.if_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.if_syntax

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.each_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.each_syntax

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.key_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.key_syntax

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.await_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.await_syntax

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.accepted_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.accepted_blocks

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.block_places' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.block_places

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.same_as_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.same_as_int

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.matchOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.matchOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.textOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.textOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.noText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.noText

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.startsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.startsOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.wholeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.wholeOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.badOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.badOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.insideOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.insideOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow03.Examples.withinOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow03.Examples.withinOf
