/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: axiom audit of the theorems about block
  tags (sec-blocks-syntax-errors), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules `Pkg09ControlFlow01*.lean` is
  listed; those of the audit (`Brackets`, `Total`) are at the end.
-/
import SvelteSyntax.Pkg09ControlFlow01Theorems
import SvelteSyntax.Pkg09ControlFlow01Total
import SvelteSyntax.Pkg09ControlFlow01Invalid
import SvelteSyntax.Pkg09ControlFlow01Examples
import SvelteSyntax.Pkg09ControlFlow01Command

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.classifyBlk_eq_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.classifyBlk_eq_int

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlk_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlk_none_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.flag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.flag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.seq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.seq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.seqNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.seqNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.choiceL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.choiceL

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.choiceR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.choiceR

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.optAux' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.optAux

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.optYes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.optYes

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.optNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.optNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.starEnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.starEnd

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.starNext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.starNext

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.plus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.plus

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.ref

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.refS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.refS

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.refN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.refN

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.capture' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.capture

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.and' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.and

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.andNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.andNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.andYes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.andYes

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.notOk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.notOk

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.notNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.notNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.litNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.litNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.cls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.cls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.clsNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.clsNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.ext

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.extNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.extNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.backref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.backref

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.backrefNo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.backrefNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.choices' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.choices

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.choicesAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.choicesAt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Step.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Step.same

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Step.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Step.trans

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Step.of_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Step.of_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Step.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Step.add

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.traceL_look_decls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.traceL_look_decls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Fails.up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Fails.up

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_seq_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_seq_ok

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_seq_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_seq_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_choice_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_choice_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_choice_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_choice_ok

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_ref

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_capture' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_capture

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_opt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_opt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_plus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_plus

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_star_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_star_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_star_next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_star_next

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_term' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_term

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.traceL_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.traceL_step

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.run_of_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.run_of_J

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r0

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r1

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r2

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r3

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r4

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r5

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r6

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r7

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r8' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r8

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r9' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r9

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r10

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r11' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r11

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r12

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r13' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r13

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r14' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r14

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r15

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r16' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r16

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r17' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r17

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r18' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r18

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r19' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r19

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r20

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r21' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r21

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r22' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r22

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r23' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r23

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r24' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r24

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r25' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r25

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r26' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r26

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r27' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r27

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r28' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r28

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r29' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r29

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r30' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r30

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r31' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r31

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r32' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r32

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r33' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r33

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r34' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r34

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r35' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r35

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r36' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r36

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r37' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r37

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r38' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r38

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r39' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r39

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r40' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r40

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r41' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r41

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r42' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r42

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r43' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r43

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r44' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r44

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r45' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r45

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r46' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r46

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r47' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r47

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r48' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r48

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r49' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r49

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r50' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r50

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r51' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r51

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r52' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r52

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r53' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r53

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r54' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r54

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r55' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r55

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r56' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r56

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r57' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r57

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r58' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r58

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r59' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r59

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r60' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r60

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r61' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r61

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r62' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r62

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r63' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r63

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r64' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r64

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r65' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r65

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r66' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r66

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r67' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r67

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r68' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r68

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r69' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r69

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r70' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r70

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r71' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r71

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r72' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r72

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r73' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r73

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r74' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r74

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r75' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r75

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r76' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r76

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r77' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r77

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r78' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r78

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r79' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r79

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r80' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r80

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r81' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r81

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r82' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r82

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r83' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r83

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r84' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r84

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r85' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r85

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r86' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r86

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r87' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r87

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r88' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r88

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r89' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r89

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r90' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r90

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r91' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r91

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r92' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r92

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r93' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r93

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r94' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r94

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r95' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r95

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r96' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r96

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r97' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r97

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r98' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r98

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r99' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r99

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r100

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r101' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r101

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r102' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r102

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r103' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r103

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r104' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r104

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r105' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r105

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r106' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r106

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r107' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r107

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r108' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r108

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r109' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r109

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r110' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r110

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r111' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r111

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r112' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r112

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r113' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r113

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r114' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r114

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r115' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r115

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r116' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r116

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r117' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r117

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r118' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r118

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r119' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r119

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r120' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r120

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r121' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r121

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r122' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r122

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r123' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r123

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r124' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r124

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r125' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r125

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r126' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r126

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r127' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r127

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r128' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r128

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r129' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r129

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r180' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r180

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.r181' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.r181

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litAt_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litAt_cons

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.no_bang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.no_bang

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.bang_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.bang_of_lt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litAt_get

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litStep_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litStep_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litStep_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litStep_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litStep_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litStep_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litStep_none_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litStep_none_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litAt_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litAt_head

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litK_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litK_le'

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litK_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litK_lt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litK_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litK_zero

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.declOk_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.declOk_of

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Low.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Low.lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Low.cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Low.cls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Low.not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Low.not

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jlit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jlit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jlit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jlit1

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jlitHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jlitHead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jlitLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jlitLow

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ws_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ws_rule

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.req_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.req_rule

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clsStep_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clsStep_ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clsStep_nws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clsStep_nws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jstarWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jstarWs

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jreq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jreq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jreqNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jreqNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.not_ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.isWs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.isWs_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.cpAt_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.cpAt_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.cpAt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.cpAt_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.isWs_cpAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.isWs_cpAt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ws_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ws_lt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.skipWs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.skipWs_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.run_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.run_le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.skipWs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.skipWs_eq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.markerOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.markerOf_eq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.exists_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.exists_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.hasAt_litAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.hasAt_litAt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Here.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Here.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Here.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Here.get

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Low.here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Low.here

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jhead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jhead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jguard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jguard

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jguardSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jguardSeq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.text_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.text_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.comment_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.comment_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.special_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.special_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.regular_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.regular_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.omitted_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.omitted_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.element_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.element_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.brace_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.brace_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.braces_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.braces_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tag_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tag_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tag_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tag_low

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tag_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tag_marker

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.extFail_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.extFail_eq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.decl_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.decl_marker

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Reserved.not_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Reserved.not_at

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit_norun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit_norun

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit1_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.reserved_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.reserved_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tags_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tags_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.seq_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.seq_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit1_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit1_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ext_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ext_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ws_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ws_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.req_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.req_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ref_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ref_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ref_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ref_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tagExpr_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tagExpr_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.exprPart_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.exprPart_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Base.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Base.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.kindOf_push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.kindOf_push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.kindOf_construct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.kindOf_construct

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Outside.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Outside.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Ctx.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Ctx.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Around.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Around.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.okFrame_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.okFrame_other

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.okFrame_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.okFrame_lt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.content_fam' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.content_fam

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Level.content_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Level.content_mem

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Level.content_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Level.content_ok

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Ctx.around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Ctx.around

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Base.style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Base.style

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fails_base' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fails_base

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.quiet_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.quiet_J

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jstarCls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jstarCls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jname' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jname

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.NodeDead.tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.NodeDead.tail

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Opener.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Opener.lt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Opener.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Opener.mono

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.opener_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.opener_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.opener_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.opener_slash

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.endTag_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.endTag_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.mismatched_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.mismatched_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.opener_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.opener_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.J.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.J.split

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Within.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Within.lift

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.graft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.graft

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Before.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Before.within

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litK_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litK_diff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.keyword_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.keyword_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.node_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.node_of_block

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.node_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.node_marker

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.content_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.content_rule

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.LevelDead.run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.LevelDead.run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.LevelDead.closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.LevelDead.closed

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.LevelDead.clauses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.LevelDead.clauses

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ctx_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ctx_block

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit1_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit1_J

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.block_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.block_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clause_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clause_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.nameEnd_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.nameEnd_cases

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ws_not_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ws_not_lower

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litAt_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litAt_agree

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.NameIs.longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.NameIs.longest

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.NameIs.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.NameIs.unique

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.picks_lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.picks_lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Picks.choice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Picks.choice

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Picks.name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Picks.name

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Picks.other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Picks.other

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Picks.far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Picks.far

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.choice_picks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.choice_picks

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.picks_fam' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.picks_fam

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.picks_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.picks_void

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.picks_raw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.picks_raw

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.names_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.names_own

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.names_fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.names_fam

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.names_svelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.names_svelte

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Around.element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Around.element

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Ctx.out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Ctx.out

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Opened.lts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Opened.lts

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Opened.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Opened.head

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Opened.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Opened.body

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.jand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.jand

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.regular_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.regular_alt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.or_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.or_step

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.or_fams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.or_fams

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.regular_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.regular_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.lit_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.lit_append

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.comp_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.comp_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.node_of_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.node_of_element

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Around.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Around.node

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.wrapper

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.element_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.element_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.options_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.options_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.raw_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.raw_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.level_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.level_of_tail

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.omitted_opener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.omitted_opener

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.dead_of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.dead_of_at

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tsRetry_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tsRetry_other

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tsRetry_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tsRetry_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Rejected.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Rejected.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Rejected.code_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Rejected.code_ts

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tsRetry_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tsRetry_rejected

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Rejected.code_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Rejected.code_js

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.allowed_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.allowed_low

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tagWeak_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tagWeak_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.findSome_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.findSome_all

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.code_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.code_of_root

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.code_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.code_of_level

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Base.not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Base.not_mem

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Base.no_ave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Base.no_ave

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Base.no_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Base.no_comment

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Base.no_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Base.no_unclosed

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.misplaced_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.misplaced_ne

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.inTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.inTag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.allowed_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.allowed_at

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.no3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.no3

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.cls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.lit0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.lit0

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tagWeak_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tagWeak_lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.gives_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.gives_ws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.ext

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.gives_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.gives_ext

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.neutral_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.neutral_ok

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jws

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jreq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jreq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jreqNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jreqNo

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jext

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jhead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jhead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jlit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jlit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.closedBy_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.closedBy_rule

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.closedBy_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.closedBy_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.enter_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.enter_other

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.content_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.content_ends

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.element_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.element_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.marker_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.marker_block

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.known_of_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.known_of_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.in_open_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.in_open_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.closer_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.closer_rule

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.close_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.close_eq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.closer_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.closer_ctx

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.marker_closer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.marker_closer

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clauses_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clauses_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.in_close_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.in_close_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.content_not_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.content_not_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Outside.inTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Outside.inTag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Outside.unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Outside.unknown

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Around.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Around.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.kindOf_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.kindOf_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.innermost_push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.innermost_push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Misplaced.reserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Misplaced.reserved

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Misplaced.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Misplaced.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.misplaced_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.misplaced_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unknown_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unknown_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unknown_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unknown_block

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.cpAt_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.cpAt_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.markerOf_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.markerOf_gt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.innermost_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.innermost_open

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unclosed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unclosed_eq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.end_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.end_here

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unclosed_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unclosed_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.star_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.star_ne

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.identCode_of_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.identCode_of_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.code_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.code_gen

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.unknown

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jident

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jidentOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jidentOk

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jexpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jexpr

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jend

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jkeyNone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jkeyNone

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jkeyBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jkeyBad

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jindexNone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jindexNone

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jindexBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jindexBad

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jindexOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jindexOk

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextBad

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextOk

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextNone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextNone

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jinline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jinline

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.plain_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.plain_rules

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.plain_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.plain_env

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.plain_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.plain_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.plain_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.plain_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ext_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ext_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.start_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.start_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.part_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.part_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.reserved_word' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.reserved_word

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.go_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.go_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.identifierEnd_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.identifierEnd_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.bracket_start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.bracket_start

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.PatternCode.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.PatternCode.eq

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.pattern_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.pattern_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ValueBad.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ValueBad.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jvalue

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcontextValue

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jinlineBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jinlineBad

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jinlineOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jinlineOk

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jthen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jthen

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jcatch

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jrestNone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jrestNone

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.in_clause_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.in_clause_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clause_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clause_ctx

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jtag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jtag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.inside_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.inside_then

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.inside_catch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.inside_catch

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ClauseBad.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ClauseBad.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jclauseValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jclauseValue

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.then_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.then_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.catch_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.catch_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.inside_elseif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.inside_elseif

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ExprBad.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ExprBad.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jexprBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jexprBad

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.elseif_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.elseif_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ContextRead.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ContextRead.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.IndexRead.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.IndexRead.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ContextRead.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ContextRead.apply

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.IndexRead.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.IndexRead.apply

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.IdentCode.env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.IdentCode.env

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.EachBad.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.EachBad.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.not_ws_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.not_ws_lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jeach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jeach

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AwaitBad.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AwaitBad.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jawait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jawait

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litAt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litAt_bound

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.gives_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.gives_eof

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.TagCtx.jpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.TagCtx.jpart

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.eof_clause_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.eof_clause_kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.not_inside_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.not_inside_else

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.eof_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.eof_else

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.eof_else_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.eof_else_i

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.OpenAt.kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.OpenAt.kind

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unknown_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unknown_type

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unknown_type_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unknown_type_space

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.continuation_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.continuation_placement

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.key_no_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.key_no_continuation

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.close_unexpected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.close_unexpected

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.close_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.close_mismatch

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unclosed_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unclosed_block

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.unclosed_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.unclosed_regular

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.expression_unreadable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.expression_unreadable

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.expression_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.expression_extra

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.await_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.await_opening

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.each_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.each_opening

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.elseif_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.elseif_expression

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.each_index_identifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.each_index_identifier

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.each_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.each_pattern

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.each_pattern_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.each_pattern_start

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.await_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.await_pattern

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.await_pattern_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.await_pattern_start

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.snippet_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.snippet_opening

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.close_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.close_none

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.params_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.params_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.litAt_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.litAt_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.not_ws_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.not_ws_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.eof_in_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.eof_in_tag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.extCode_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.extCode_end

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.EofIn.not_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.EofIn.not_eof

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Free.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Free.push

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Around.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Around.free

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.outside_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.outside_unknown

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.outside_inTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.outside_inTag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Free.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Free.allowed

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Free.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Free.lit

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Free.cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Free.cls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Hash.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Hash.run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ave_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ave_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ave_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ave_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Steps.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Steps.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Steps.star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Steps.star

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clsStep_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clsStep_in

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clsStep_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clsStep_out

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.cls_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.cls_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ave_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ave_ok

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ave_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ave_head

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.value_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.value_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.partRs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.partRs_iff

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.eqValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.eqValue

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.tail1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.tail1

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.tail2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.tail2

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.nameStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.nameStar

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.attrName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.attrName

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.kw

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.dir1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.dir1

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.partStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.partStar

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.partCls_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.partCls_in

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.partCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.partCls

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.modifiers

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.dir2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.dir2

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Out.choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Out.choice

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.part

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.directive

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.low_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.low_brace

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.comment57' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.comment57

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.directive_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.directive_low

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.item_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.item_low

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AttrAt.item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AttrAt.item

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.item_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.item_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Items.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Items.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.startTag_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.startTag_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.tag_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.tag_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.nameEnd_excl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.nameEnd_excl

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fam_choice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fam_choice

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.fam_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.fam_guard

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.picks_third' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.picks_third

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.names_textarea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.names_textarea

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.own_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.own_guard

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.or_any' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.or_any

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.named_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.named_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.named_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.named_options

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Pieces.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Pieces.le

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.textarea_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.textarea_content

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.textarea_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.textarea_dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ValueOpen.eq_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ValueOpen.eq_at

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.InText.dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.InText.dead

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.invalid_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.invalid_placement

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.oneOf_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.oneOf_some

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.exA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.exA

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.exU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.exU

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.runOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.runOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.tagOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.tagOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.openRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.openRoot

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.lows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.lows

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.opened

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.matchOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.matchOf

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.emptyTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.emptyTag

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.openedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.openedAt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.tagS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.tagS

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.openB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.openB

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.readS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.readS

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.exP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.exP

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.hashS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.hashS

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Examples.attrS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Examples.attrS

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Brackets.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Brackets.scan

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.Brackets.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.Brackets.total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.BracketAt.exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.BracketAt.exists

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.BracketAt.pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.BracketAt.pattern

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.commentAt_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.commentAt_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.typeParams_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.typeParams_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.EofIn.eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.EofIn.eof

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ws_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ws_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.req_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.req_run

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ext_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ext_ok

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.run_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.run_bound

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ident_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ident_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.pattern_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.pattern_code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.params_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.params_codes

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.expr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.expr_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ExprBad.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ExprBad.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.ValueBad.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.ValueBad.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.value_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.value_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.opt_no' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.opt_no

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.opt_yes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.opt_yes

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.index_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.index_opt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.context_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.context_opt

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.each_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.each_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.EachBad.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.EachBad.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.await_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.await_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.AwaitBad.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.AwaitBad.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.snippet_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.snippet_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.SnippetBad.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.SnippetBad.code

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.opening_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.opening_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.clause_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.clause_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.elseif_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.elseif_total

/-- info: 'SvelteSyntax.Pkg09ControlFlow01.closing_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg09ControlFlow01.closing_total
