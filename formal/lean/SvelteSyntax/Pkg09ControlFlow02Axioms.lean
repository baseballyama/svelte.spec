/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: axiom audit of the theorems about the
  continuation tags of if, each and await blocks (sec-if-block-syntax-errors,
  sec-each-block-syntax-errors, sec-await-block-syntax-errors), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules
  `Pkg09ControlFlow02*.lean` is listed.
-/
import SvelteSyntax.Pkg09ControlFlow02Theorems
import SvelteSyntax.Pkg09ControlFlow02Examples
import SvelteSyntax.Pkg09ControlFlow02Command

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.classifyCont_eq_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.classifyCont_eq_blk

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.syntaxErrorCont_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.syntaxErrorCont_none_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Opens.tag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Opens.tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Opens.of_tag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Opens.of_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Adds.tag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Adds.tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Adds.of_tag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Adds.of_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Read.at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Read.at

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Read.of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Read.of_at

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.blockAt_iff_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.blockAt_iff_open

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Read.clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Read.clauses

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.blockAt_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.blockAt_of_open

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.BlockAt.ifMain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.BlockAt.ifMain

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.BlockAt.ifElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.BlockAt.ifElse

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.BlockAt.eachMain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.BlockAt.eachMain

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.BlockAt.eachElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.BlockAt.eachElse

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.BlockAt.await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.BlockAt.await

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Rejects.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Rejects.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Rejects.code_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Rejects.code_ts

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Rejects.code_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Rejects.code_js

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.may_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.may_low

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.code_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.code_of_root

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.code_of_root_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.code_of_root_blk

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.in_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.in_clause

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.gives

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.req' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.req

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.reqNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.reqNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.head

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.InClause.kwNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.InClause.kwNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.inClause_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.inClause_mk

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.kind_nt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.kind_nt

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.not_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.not_clause

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.closed_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.closed_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.then_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.then_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.catch_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.catch_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.elseif_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.elseif_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.word_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.word_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.else_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.else_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.then_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.then_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.catch_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.catch_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.elseif_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.elseif_split

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.fail_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.fail_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.rest_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.rest_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.no_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.no_start

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.out_elseif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.out_elseif

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_no_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_no_word

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_word

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_other

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_no_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_no_space

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_no_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_no_word

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_word

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.out_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.out_then

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.out_catch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.out_catch

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.then_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.then_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.catch_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.catch_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.await_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.await_then

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.await_catch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.await_catch

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.jthen_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.jthen_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.jcatch_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.jcatch_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.await_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.await_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_not_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_not_else

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.elseif_spelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.elseif_spelling

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_else_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_else_duplicate

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.else_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.else_invalid

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.else_if_no_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.else_if_no_space

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.else_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.else_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_precedence

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_not_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_not_else

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_else_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_else_duplicate

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_else_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_else_invalid

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_precedence

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.not_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.not_both

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.await_neither' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.await_neither

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.then_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.then_duplicate

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.catch_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.catch_duplicate

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.value_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.value_read

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.then_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.then_value

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.catch_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.catch_value

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.word_no_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.word_no_space

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.await_precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.await_precedence

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.noRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.noRun

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.opensAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.opensAt

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.openEach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.openEach

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.openInline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.openInline

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.openExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.openExpr

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.adds

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.addElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.addElse

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.addValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.addValue

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.blockOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.blockOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.no_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.no_match

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.some_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.some_of_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Rejects.isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Rejects.isSome

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Rejects.code_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Rejects.code_both

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.if_invalid_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.if_invalid_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.each_invalid_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.each_invalid_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.await_invalid_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.await_invalid_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.addText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.addText

/-- info: 'SvelteSyntax.Pkg09ControlFlow02.Examples.tsOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow02.Examples.tsOpen
