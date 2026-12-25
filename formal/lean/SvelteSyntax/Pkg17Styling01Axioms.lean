/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteSyntax.Pkg17Styling01
import SvelteSyntax.Pkg17Styling01Rules
import SvelteSyntax.Pkg17Styling01Cut
import SvelteSyntax.Pkg17Styling01CutValues
import SvelteSyntax.Pkg17Styling01CutRules
import SvelteSyntax.Pkg17Styling01Accept
import SvelteSyntax.Pkg17Styling01Items
import SvelteSyntax.Pkg17Styling01Values
import SvelteSyntax.Pkg17Styling01Nth
import SvelteSyntax.Pkg17Styling01Tree
import SvelteSyntax.Pkg17Styling01Escapes
import SvelteSyntax.Pkg17Styling01Examples


/-- info: 'SvelteSyntax.Pkg17Styling01.closed_rules' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.closed_rules

/-- info: 'SvelteSyntax.Pkg17Styling01.transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.transfer

/-- info: 'SvelteSyntax.Pkg17Styling01.noExt_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.noExt_sound

/-- info: 'SvelteSyntax.Pkg17Styling01.litStep_beyond' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.litStep_beyond

/-- info: 'SvelteSyntax.Pkg17Styling01.beyond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.beyond

/-- info: 'SvelteSyntax.Pkg17Styling01.nullable_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nullable_closed

/-- info: 'SvelteSyntax.Pkg17Styling01.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.total

/-- info: 'SvelteSyntax.Pkg17Styling01.match_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.match_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.match_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.match_some

/-- info: 'SvelteSyntax.Pkg17Styling01.match_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.match_none

/-- info: 'SvelteSyntax.Pkg17Styling01.run_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_of

/-- info: 'SvelteSyntax.Pkg17Styling01.of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.of_run

/-- info: 'SvelteSyntax.Pkg17Styling01.run_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_lit

/-- info: 'SvelteSyntax.Pkg17Styling01.run_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_cls

/-- info: 'SvelteSyntax.Pkg17Styling01.run_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_any

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_rule

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.run_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_seq

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_choice' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_choice

/-- info: 'SvelteSyntax.Pkg17Styling01.run_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_seq

/-- info: 'SvelteSyntax.Pkg17Styling01.run_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_choice

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_opt

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_and' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_and

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_not

/-- info: 'SvelteSyntax.Pkg17Styling01.okE_star' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.okE_star

/-- info: 'SvelteSyntax.Pkg17Styling01.run_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_opt

/-- info: 'SvelteSyntax.Pkg17Styling01.run_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_and

/-- info: 'SvelteSyntax.Pkg17Styling01.run_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_not

/-- info: 'SvelteSyntax.Pkg17Styling01.run_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_star

/-- info: 'SvelteSyntax.Pkg17Styling01.run_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_plus

/-- info: 'SvelteSyntax.Pkg17Styling01.run_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_le

/-- info: 'SvelteSyntax.Pkg17Styling01.run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_bound

/-- info: 'SvelteSyntax.Pkg17Styling01.run_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_lt

/-- info: 'SvelteSyntax.Pkg17Styling01.Steps.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Steps.trans

/-- info: 'SvelteSyntax.Pkg17Styling01.Steps.one' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Steps.one

/-- info: 'SvelteSyntax.Pkg17Styling01.star_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.star_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.star_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.star_some

/-- info: 'SvelteSyntax.Pkg17Styling01.star_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.star_steps

/-- info: 'SvelteSyntax.Pkg17Styling01.run_lit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_lit1

/-- info: 'SvelteSyntax.Pkg17Styling01.run_lit2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_lit2

/-- info: 'SvelteSyntax.Pkg17Styling01.run_litci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_litci

/-- info: 'SvelteSyntax.Pkg17Styling01.run_seq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_seq'

/-- info: 'SvelteSyntax.Pkg17Styling01.run_plus'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_plus'

/-- info: 'SvelteSyntax.Pkg17Styling01.r7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r7

/-- info: 'SvelteSyntax.Pkg17Styling01.r8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r8

/-- info: 'SvelteSyntax.Pkg17Styling01.r10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r10

/-- info: 'SvelteSyntax.Pkg17Styling01.r11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r11

/-- info: 'SvelteSyntax.Pkg17Styling01.r12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r12

/-- info: 'SvelteSyntax.Pkg17Styling01.op13_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op13_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r13

/-- info: 'SvelteSyntax.Pkg17Styling01.op130_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op130_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r130' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r130

/-- info: 'SvelteSyntax.Pkg17Styling01.op131_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op131_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r131' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r131

/-- info: 'SvelteSyntax.Pkg17Styling01.r132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r132

/-- info: 'SvelteSyntax.Pkg17Styling01.op133_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op133_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r133

/-- info: 'SvelteSyntax.Pkg17Styling01.op134_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op134_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r134' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r134

/-- info: 'SvelteSyntax.Pkg17Styling01.r135' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r135

/-- info: 'SvelteSyntax.Pkg17Styling01.r136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r136

/-- info: 'SvelteSyntax.Pkg17Styling01.op137_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op137_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r137' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r137

/-- info: 'SvelteSyntax.Pkg17Styling01.r138' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r138

/-- info: 'SvelteSyntax.Pkg17Styling01.r139' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r139

/-- info: 'SvelteSyntax.Pkg17Styling01.op140_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op140_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r140' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r140

/-- info: 'SvelteSyntax.Pkg17Styling01.r141' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r141

/-- info: 'SvelteSyntax.Pkg17Styling01.r142' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r142

/-- info: 'SvelteSyntax.Pkg17Styling01.r143' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r143

/-- info: 'SvelteSyntax.Pkg17Styling01.r144' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r144

/-- info: 'SvelteSyntax.Pkg17Styling01.r145' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r145

/-- info: 'SvelteSyntax.Pkg17Styling01.r146' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r146

/-- info: 'SvelteSyntax.Pkg17Styling01.r147' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r147

/-- info: 'SvelteSyntax.Pkg17Styling01.r148' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r148

/-- info: 'SvelteSyntax.Pkg17Styling01.op149_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op149_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r149' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r149

/-- info: 'SvelteSyntax.Pkg17Styling01.op150_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op150_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r150

/-- info: 'SvelteSyntax.Pkg17Styling01.op151_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op151_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r151' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r151

/-- info: 'SvelteSyntax.Pkg17Styling01.op152_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op152_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r152' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r152

/-- info: 'SvelteSyntax.Pkg17Styling01.op153_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op153_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r153' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r153

/-- info: 'SvelteSyntax.Pkg17Styling01.op154_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op154_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r154

/-- info: 'SvelteSyntax.Pkg17Styling01.op155_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op155_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.op155a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op155a_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r155' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r155

/-- info: 'SvelteSyntax.Pkg17Styling01.op156_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op156_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r156' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r156

/-- info: 'SvelteSyntax.Pkg17Styling01.r157' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r157

/-- info: 'SvelteSyntax.Pkg17Styling01.r158' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r158

/-- info: 'SvelteSyntax.Pkg17Styling01.r159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r159

/-- info: 'SvelteSyntax.Pkg17Styling01.r160' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r160

/-- info: 'SvelteSyntax.Pkg17Styling01.r161' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r161

/-- info: 'SvelteSyntax.Pkg17Styling01.r162' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r162

/-- info: 'SvelteSyntax.Pkg17Styling01.r163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r163

/-- info: 'SvelteSyntax.Pkg17Styling01.r164' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r164

/-- info: 'SvelteSyntax.Pkg17Styling01.r165' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r165

/-- info: 'SvelteSyntax.Pkg17Styling01.r166' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r166

/-- info: 'SvelteSyntax.Pkg17Styling01.r167' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r167

/-- info: 'SvelteSyntax.Pkg17Styling01.r168' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r168

/-- info: 'SvelteSyntax.Pkg17Styling01.r169' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r169

/-- info: 'SvelteSyntax.Pkg17Styling01.r170' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r170

/-- info: 'SvelteSyntax.Pkg17Styling01.op171_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op171_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.op171a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op171a_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.op171b_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op171b_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r171' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r171

/-- info: 'SvelteSyntax.Pkg17Styling01.op172_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op172_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r172' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r172

/-- info: 'SvelteSyntax.Pkg17Styling01.op173_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op173_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.op173a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op173a_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r173' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r173

/-- info: 'SvelteSyntax.Pkg17Styling01.op174_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op174_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r174' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r174

/-- info: 'SvelteSyntax.Pkg17Styling01.op175_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op175_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r175' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r175

/-- info: 'SvelteSyntax.Pkg17Styling01.r176' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r176

/-- info: 'SvelteSyntax.Pkg17Styling01.r177' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r177

/-- info: 'SvelteSyntax.Pkg17Styling01.op178_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.op178_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.r178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r178

/-- info: 'SvelteSyntax.Pkg17Styling01.r179' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r179

/-- info: 'SvelteSyntax.Pkg17Styling01.Cut.none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Cut.none

/-- info: 'SvelteSyntax.Pkg17Styling01.Cut.lt_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Cut.lt_of

/-- info: 'SvelteSyntax.Pkg17Styling01.ws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.ws_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws_some

/-- info: 'SvelteSyntax.Pkg17Styling01.ws_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws_self

/-- info: 'SvelteSyntax.Pkg17Styling01.ws1_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws1_none

/-- info: 'SvelteSyntax.Pkg17Styling01.ws1_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws1_some

/-- info: 'SvelteSyntax.Pkg17Styling01.wsAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wsAt_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.not_ws

/-- info: 'SvelteSyntax.Pkg17Styling01.not_ws_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.not_ws_none

/-- info: 'SvelteSyntax.Pkg17Styling01.ch_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ch_some

/-- info: 'SvelteSyntax.Pkg17Styling01.ch_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ch_none

/-- info: 'SvelteSyntax.Pkg17Styling01.ch_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ch_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.ch_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ch_ne

/-- info: 'SvelteSyntax.Pkg17Styling01.ch_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ch_end

/-- info: 'SvelteSyntax.Pkg17Styling01.cls_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cls_some

/-- info: 'SvelteSyntax.Pkg17Styling01.cls_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cls_end

/-- info: 'SvelteSyntax.Pkg17Styling01.any_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.any_end

/-- info: 'SvelteSyntax.Pkg17Styling01.any_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.any_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.lit2_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.lit2_some

/-- info: 'SvelteSyntax.Pkg17Styling01.safe_rules' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.safe_rules

/-- info: 'SvelteSyntax.Pkg17Styling01.lowerAscii_60' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.lowerAscii_60

/-- info: 'SvelteSyntax.Pkg17Styling01.litAt_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.litAt_same

/-- info: 'SvelteSyntax.Pkg17Styling01.litStep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.litStep_same

/-- info: 'SvelteSyntax.Pkg17Styling01.safe_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.safe_match

/-- info: 'SvelteSyntax.Pkg17Styling01.safe_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.safe_same

/-- info: 'SvelteSyntax.Pkg17Styling01.SAME.srel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SAME.srel

/-- info: 'SvelteSyntax.Pkg17Styling01.SREL.dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SREL.dead

/-- info: 'SvelteSyntax.Pkg17Styling01.same_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.same_seq

/-- info: 'SvelteSyntax.Pkg17Styling01.srel_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.srel_seq

/-- info: 'SvelteSyntax.Pkg17Styling01.same_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.same_choice

/-- info: 'SvelteSyntax.Pkg17Styling01.srel_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.srel_choice

/-- info: 'SvelteSyntax.Pkg17Styling01.star_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.star_dead

/-- info: 'SvelteSyntax.Pkg17Styling01.same_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.same_star

/-- info: 'SvelteSyntax.Pkg17Styling01.same_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.same_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.srel_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.srel_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.c144' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c144

/-- info: 'SvelteSyntax.Pkg17Styling01.cNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cNeg

/-- info: 'SvelteSyntax.Pkg17Styling01.cItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cItem

/-- info: 'SvelteSyntax.Pkg17Styling01.endAt_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.endAt_nil

/-- info: 'SvelteSyntax.Pkg17Styling01.endAt_cls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.endAt_cls

/-- info: 'SvelteSyntax.Pkg17Styling01.endAt_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.endAt_lit

/-- info: 'SvelteSyntax.Pkg17Styling01.endAt_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.endAt_url

/-- info: 'SvelteSyntax.Pkg17Styling01.c134' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c134

/-- info: 'SvelteSyntax.Pkg17Styling01.c134_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c134_start

/-- info: 'SvelteSyntax.Pkg17Styling01.c_ch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c_ch

/-- info: 'SvelteSyntax.Pkg17Styling01.run148_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run148_lt

/-- info: 'SvelteSyntax.Pkg17Styling01.cExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cExc

/-- info: 'SvelteSyntax.Pkg17Styling01.litci_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.litci_some

/-- info: 'SvelteSyntax.Pkg17Styling01.lower_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.lower_letter

/-- info: 'SvelteSyntax.Pkg17Styling01.url_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.url_start

/-- info: 'SvelteSyntax.Pkg17Styling01.url_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.url_none

/-- info: 'SvelteSyntax.Pkg17Styling01.url_none_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.url_none_end

/-- info: 'SvelteSyntax.Pkg17Styling01.cmt_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cmt_start

/-- info: 'SvelteSyntax.Pkg17Styling01.cmt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cmt_none

/-- info: 'SvelteSyntax.Pkg17Styling01.v_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.v_step

/-- info: 'SvelteSyntax.Pkg17Styling01.v_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.v_steps

/-- info: 'SvelteSyntax.Pkg17Styling01.v_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.v_stop

/-- info: 'SvelteSyntax.Pkg17Styling01.item_cmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.item_cmt

/-- info: 'SvelteSyntax.Pkg17Styling01.item_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.item_plain

/-- info: 'SvelteSyntax.Pkg17Styling01.item_esc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.item_esc

/-- info: 'SvelteSyntax.Pkg17Styling01.vn_cmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.vn_cmt

/-- info: 'SvelteSyntax.Pkg17Styling01.endAt_url'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.endAt_url'

/-- info: 'SvelteSyntax.Pkg17Styling01.vn_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.vn_end

/-- info: 'SvelteSyntax.Pkg17Styling01.cCmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cCmts

/-- info: 'SvelteSyntax.Pkg17Styling01.cStarCmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cStarCmt

/-- info: 'SvelteSyntax.Pkg17Styling01.cmts_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cmts_items

/-- info: 'SvelteSyntax.Pkg17Styling01.c147' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c147

/-- info: 'SvelteSyntax.Pkg17Styling01.c147_vn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c147_vn

/-- info: 'SvelteSyntax.Pkg17Styling01.far_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.far_item

/-- info: 'SvelteSyntax.Pkg17Styling01.c143' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c143

/-- info: 'SvelteSyntax.Pkg17Styling01.c142' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c142

/-- info: 'SvelteSyntax.Pkg17Styling01.cVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cVal

/-- info: 'SvelteSyntax.Pkg17Styling01.cVal_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cVal_same

/-- info: 'SvelteSyntax.Pkg17Styling01.BR.dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.BR.dead

/-- info: 'SvelteSyntax.Pkg17Styling01.SREL.br' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SREL.br

/-- info: 'SvelteSyntax.Pkg17Styling01.BR.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.BR.mono

/-- info: 'SvelteSyntax.Pkg17Styling01.br_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.br_seq

/-- info: 'SvelteSyntax.Pkg17Styling01.br_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.br_choice

/-- info: 'SvelteSyntax.Pkg17Styling01.br_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.br_star

/-- info: 'SvelteSyntax.Pkg17Styling01.s144' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.s144

/-- info: 'SvelteSyntax.Pkg17Styling01.s179' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.s179

/-- info: 'SvelteSyntax.Pkg17Styling01.s178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.s178

/-- info: 'SvelteSyntax.Pkg17Styling01.s163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.s163

/-- info: 'SvelteSyntax.Pkg17Styling01.c133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c133

/-- info: 'SvelteSyntax.Pkg17Styling01.wsRun_self' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wsRun_self

/-- info: 'SvelteSyntax.Pkg17Styling01.SD0.not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SD0.not_ws

/-- info: 'SvelteSyntax.Pkg17Styling01.SD0.sd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SD0.sd

/-- info: 'SvelteSyntax.Pkg17Styling01.r157_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.r157_some

/-- info: 'SvelteSyntax.Pkg17Styling01.comb_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.comb_start

/-- info: 'SvelteSyntax.Pkg17Styling01.comb_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.comb_none

/-- info: 'SvelteSyntax.Pkg17Styling01.cComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cComplex

/-- info: 'SvelteSyntax.Pkg17Styling01.sd_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sd_sep

/-- info: 'SvelteSyntax.Pkg17Styling01.tail_sd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.tail_sd

/-- info: 'SvelteSyntax.Pkg17Styling01.cTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cTail

/-- info: 'SvelteSyntax.Pkg17Styling01.same_lit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.same_lit1

/-- info: 'SvelteSyntax.Pkg17Styling01.nws_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nws_end

/-- info: 'SvelteSyntax.Pkg17Styling01.nws_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nws_lt

/-- info: 'SvelteSyntax.Pkg17Styling01.cAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cAny

/-- info: 'SvelteSyntax.Pkg17Styling01.c171' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c171

/-- info: 'SvelteSyntax.Pkg17Styling01.c169' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c169

/-- info: 'SvelteSyntax.Pkg17Styling01.ident_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ident_none

/-- info: 'SvelteSyntax.Pkg17Styling01.sel_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sel_none

/-- info: 'SvelteSyntax.Pkg17Styling01.nth_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nth_none

/-- info: 'SvelteSyntax.Pkg17Styling01.cCompound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cCompound

/-- info: 'SvelteSyntax.Pkg17Styling01.cplx_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cplx_none

/-- info: 'SvelteSyntax.Pkg17Styling01.c172' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c172

/-- info: 'SvelteSyntax.Pkg17Styling01.BR_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.BR_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.c_lit2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c_lit2

/-- info: 'SvelteSyntax.Pkg17Styling01.cPseudo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cPseudo

/-- info: 'SvelteSyntax.Pkg17Styling01.c159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c159

/-- info: 'SvelteSyntax.Pkg17Styling01.c154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c154

/-- info: 'SvelteSyntax.Pkg17Styling01.c140' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c140

/-- info: 'SvelteSyntax.Pkg17Styling01.ws_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws_items

/-- info: 'SvelteSyntax.Pkg17Styling01.sep_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sep_items

/-- info: 'SvelteSyntax.Pkg17Styling01.prop_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.prop_skip

/-- info: 'SvelteSyntax.Pkg17Styling01.c139' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c139

/-- info: 'SvelteSyntax.Pkg17Styling01.c137' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c137

/-- info: 'SvelteSyntax.Pkg17Styling01.c135' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c135

/-- info: 'SvelteSyntax.Pkg17Styling01.c136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c136

/-- info: 'SvelteSyntax.Pkg17Styling01.rule_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.rule_at

/-- info: 'SvelteSyntax.Pkg17Styling01.c138' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c138

/-- info: 'SvelteSyntax.Pkg17Styling01.c132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c132

/-- info: 'SvelteSyntax.Pkg17Styling01.c130' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.c130

/-- info: 'SvelteSyntax.Pkg17Styling01.cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cut_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.wellFormed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wellFormed_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.wellFormedB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wellFormedB_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.shift_match' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.shift_match

/-- info: 'SvelteSyntax.Pkg17Styling01.run_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_shift

/-- info: 'SvelteSyntax.Pkg17Styling01.last_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.last_css

/-- info: 'SvelteSyntax.Pkg17Styling01.sub_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sub_get

/-- info: 'SvelteSyntax.Pkg17Styling01.cut_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cut_of

/-- info: 'SvelteSyntax.Pkg17Styling01.slice_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.slice_wf

/-- info: 'SvelteSyntax.Pkg17Styling01.run_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_tail

/-- info: 'SvelteSyntax.Pkg17Styling01.accept_in_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.accept_in_source

/-- info: 'SvelteSyntax.Pkg17Styling01.only_well_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.only_well_formed

/-- info: 'SvelteSyntax.Pkg17Styling01.styleStart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.styleStart_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.style_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.style_parts

/-- info: 'SvelteSyntax.Pkg17Styling01.lit_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.lit_get

/-- info: 'SvelteSyntax.Pkg17Styling01.styleEnd_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.styleEnd_tag

/-- info: 'SvelteSyntax.Pkg17Styling01.component_rule' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.component_rule

/-- info: 'SvelteSyntax.Pkg17Styling01.items_star' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.items_star

/-- info: 'SvelteSyntax.Pkg17Styling01.ref_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ref_env

/-- info: 'SvelteSyntax.Pkg17Styling01.not_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.not_env

/-- info: 'SvelteSyntax.Pkg17Styling01.component_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.component_star

/-- info: 'SvelteSyntax.Pkg17Styling01.component_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.component_end

/-- info: 'SvelteSyntax.Pkg17Styling01.style_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.style_item

/-- info: 'SvelteSyntax.Pkg17Styling01.component_at_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.component_at_style

/-- info: 'SvelteSyntax.Pkg17Styling01.component_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.component_accept

/-- info: 'SvelteSyntax.Pkg17Styling01.component_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.component_reject

/-- info: 'SvelteSyntax.Pkg17Styling01.noCross_of_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.noCross_of_inert

/-- info: 'SvelteSyntax.Pkg17Styling01.source_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.source_get

/-- info: 'SvelteSyntax.Pkg17Styling01.litAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.litAt_of

/-- info: 'SvelteSyntax.Pkg17Styling01.style_content_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.style_content_accept

/-- info: 'SvelteSyntax.Pkg17Styling01.ws_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ws_step

/-- info: 'SvelteSyntax.Pkg17Styling01.lit_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.lit_first

/-- info: 'SvelteSyntax.Pkg17Styling01.litAt_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.litAt_first

/-- info: 'SvelteSyntax.Pkg17Styling01.topSep_tok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.topSep_tok

/-- info: 'SvelteSyntax.Pkg17Styling01.topSep_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.topSep_stop

/-- info: 'SvelteSyntax.Pkg17Styling01.sep_tok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sep_tok

/-- info: 'SvelteSyntax.Pkg17Styling01.sep_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sep_stop

/-- info: 'SvelteSyntax.Pkg17Styling01.SepTok.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SepTok.lt

/-- info: 'SvelteSyntax.Pkg17Styling01.SepTok.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.SepTok.bound

/-- info: 'SvelteSyntax.Pkg17Styling01.sep_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sep_ends

/-- info: 'SvelteSyntax.Pkg17Styling01.topSeparator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.topSeparator_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.separator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.separator_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.separator_before_cdo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.separator_before_cdo

/-- info: 'SvelteSyntax.Pkg17Styling01.css_tok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.css_tok

/-- info: 'SvelteSyntax.Pkg17Styling01.topSep_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.topSep_some

/-- info: 'SvelteSyntax.Pkg17Styling01.css_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.css_item

/-- info: 'SvelteSyntax.Pkg17Styling01.css_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.css_stop

/-- info: 'SvelteSyntax.Pkg17Styling01.run_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.run_in

/-- info: 'SvelteSyntax.Pkg17Styling01.item_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.item_bound

/-- info: 'SvelteSyntax.Pkg17Styling01.css_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.css_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.atRule_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.atRule_at

/-- info: 'SvelteSyntax.Pkg17Styling01.blockItem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.blockItem_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.ItemAt.det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ItemAt.det

/-- info: 'SvelteSyntax.Pkg17Styling01.body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.body_eq

/-- info: 'SvelteSyntax.Pkg17Styling01.sep_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sep_some

/-- info: 'SvelteSyntax.Pkg17Styling01.no_tok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.no_tok

/-- info: 'SvelteSyntax.Pkg17Styling01.body_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.body_item

/-- info: 'SvelteSyntax.Pkg17Styling01.block_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.block_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.BlockFrom.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.BlockFrom.append

/-- info: 'SvelteSyntax.Pkg17Styling01.block_cdo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.block_cdo

/-- info: 'SvelteSyntax.Pkg17Styling01.prop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.prop_step

/-- info: 'SvelteSyntax.Pkg17Styling01.prop_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.prop_stop

/-- info: 'SvelteSyntax.Pkg17Styling01.property_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.property_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.declEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.declEnd_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.decl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.decl_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.name_prop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.name_prop

/-- info: 'SvelteSyntax.Pkg17Styling01.cmts_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cmts_self

/-- info: 'SvelteSyntax.Pkg17Styling01.name_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.name_url

/-- info: 'SvelteSyntax.Pkg17Styling01.name_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.name_items

/-- info: 'SvelteSyntax.Pkg17Styling01.name_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.name_value

/-- info: 'SvelteSyntax.Pkg17Styling01.lenient_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.lenient_declaration

/-- info: 'SvelteSyntax.Pkg17Styling01.declaration_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.declaration_item

/-- info: 'SvelteSyntax.Pkg17Styling01.rule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.rule_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.atRule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.atRule_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.end_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.end_item

/-- info: 'SvelteSyntax.Pkg17Styling01.end_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.end_value

/-- info: 'SvelteSyntax.Pkg17Styling01.DeclEnd.or' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.DeclEnd.or

/-- info: 'SvelteSyntax.Pkg17Styling01.custom_property_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.custom_property_empty

/-- info: 'SvelteSyntax.Pkg17Styling01.PropRun.det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.PropRun.det

/-- info: 'SvelteSyntax.Pkg17Styling01.empty_only_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.empty_only_custom

/-- info: 'SvelteSyntax.Pkg17Styling01.esc_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.esc_at

/-- info: 'SvelteSyntax.Pkg17Styling01.esc_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.esc_no

/-- info: 'SvelteSyntax.Pkg17Styling01.esc_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.esc_some

/-- info: 'SvelteSyntax.Pkg17Styling01.cls_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cls_neg

/-- info: 'SvelteSyntax.Pkg17Styling01.cls_neg_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cls_neg_some

/-- info: 'SvelteSyntax.Pkg17Styling01.plain_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.plain_quote

/-- info: 'SvelteSyntax.Pkg17Styling01.plain_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.plain_lt

/-- info: 'SvelteSyntax.Pkg17Styling01.inside_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.inside_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.excursion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.excursion_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.stringUrl_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.stringUrl_item

/-- info: 'SvelteSyntax.Pkg17Styling01.string_url_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.string_url_value

/-- info: 'SvelteSyntax.Pkg17Styling01.plain_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.plain_string

/-- info: 'SvelteSyntax.Pkg17Styling01.urlOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.urlOpen_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.digit_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.digit_step

/-- info: 'SvelteSyntax.Pkg17Styling01.digit_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.digit_none

/-- info: 'SvelteSyntax.Pkg17Styling01.digits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.digits_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.sign_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sign_step

/-- info: 'SvelteSyntax.Pkg17Styling01.sign_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sign_none

/-- info: 'SvelteSyntax.Pkg17Styling01.optSign_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.optSign_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.n_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.n_step

/-- info: 'SvelteSyntax.Pkg17Styling01.nthEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nthEnd_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.wsRun_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wsRun_det

/-- info: 'SvelteSyntax.Pkg17Styling01.nth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nth_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.nth_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nth_argument

/-- info: 'SvelteSyntax.Pkg17Styling01.end_compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.end_compound

/-- info: 'SvelteSyntax.Pkg17Styling01.end_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.end_arg

/-- info: 'SvelteSyntax.Pkg17Styling01.wide_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wide_ident

/-- info: 'SvelteSyntax.Pkg17Styling01.nth_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nth_arg

/-- info: 'SvelteSyntax.Pkg17Styling01.nth_of_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nth_of_arg

/-- info: 'SvelteSyntax.Pkg17Styling01.ArgAt.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.ArgAt.read

/-- info: 'SvelteSyntax.Pkg17Styling01.args_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.args_of_steps

/-- info: 'SvelteSyntax.Pkg17Styling01.args_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.args_iff

/-- info: 'SvelteSyntax.Pkg17Styling01.nth_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.nth_accepted

/-- info: 'SvelteSyntax.Pkg17Styling01.quiet_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.quiet_ws

/-- info: 'SvelteSyntax.Pkg17Styling01.quiet_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.quiet_forest

/-- info: 'SvelteSyntax.Pkg17Styling01.t_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_run

/-- info: 'SvelteSyntax.Pkg17Styling01.t_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_seq

/-- info: 'SvelteSyntax.Pkg17Styling01.t_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_choice

/-- info: 'SvelteSyntax.Pkg17Styling01.t_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.t_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_and

/-- info: 'SvelteSyntax.Pkg17Styling01.t_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_not

/-- info: 'SvelteSyntax.Pkg17Styling01.t_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.t_star

/-- info: 'SvelteSyntax.Pkg17Styling01.itemOf_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.itemOf_declaration

/-- info: 'SvelteSyntax.Pkg17Styling01.itemOf_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.itemOf_rule

/-- info: 'SvelteSyntax.Pkg17Styling01.itemOf_atRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.itemOf_atRule

/-- info: 'SvelteSyntax.Pkg17Styling01.itemOf_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.itemOf_kind

/-- info: 'SvelteSyntax.Pkg17Styling01.item_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.item_tree

/-- info: 'SvelteSyntax.Pkg17Styling01.css_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.css_tree

/-- info: 'SvelteSyntax.Pkg17Styling01.block_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.block_tree

/-- info: 'SvelteSyntax.Pkg17Styling01.needC_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.needC_single

/-- info: 'SvelteSyntax.Pkg17Styling01.itemOf_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.itemOf_single

/-- info: 'SvelteSyntax.Pkg17Styling01.sheetOf_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sheetOf_items

/-- info: 'SvelteSyntax.Pkg17Styling01.blockOf_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.blockOf_items

/-- info: 'SvelteSyntax.Pkg17Styling01.quiet_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.quiet_nil

/-- info: 'SvelteSyntax.Pkg17Styling01.mem_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.mem_ref

/-- info: 'SvelteSyntax.Pkg17Styling01.declarationOf_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.declarationOf_property

/-- info: 'SvelteSyntax.Pkg17Styling01.sep_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.sep_nodes

/-- info: 'SvelteSyntax.Pkg17Styling01.trimWs_ws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.trimWs_ws

/-- info: 'SvelteSyntax.Pkg17Styling01.declarationOf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.declarationOf_empty

/-- info: 'SvelteSyntax.Pkg17Styling01.wsB_esc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.wsB_esc

/-- info: 'SvelteSyntax.Pkg17Styling01.takeHex_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.takeHex_all

/-- info: 'SvelteSyntax.Pkg17Styling01.identValueF_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.identValueF_spells

/-- info: 'SvelteSyntax.Pkg17Styling01.identValue_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.identValue_spells

/-- info: 'SvelteSyntax.Pkg17Styling01.Spells.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Spells.unique

/-- info: 'SvelteSyntax.Pkg17Styling01.hex_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.hex_prefix

/-- info: 'SvelteSyntax.Pkg17Styling01.spells_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.spells_total

/-- info: 'SvelteSyntax.Pkg17Styling01.spells_identValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.spells_identValue

/-- info: 'SvelteSyntax.Pkg17Styling01.hexEscapeValue_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.hexEscapeValue_cases

/-- info: 'SvelteSyntax.Pkg17Styling01.cps_ident' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.cps_ident

/-- info: 'SvelteSyntax.Pkg17Styling01.dot_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.dot_tree

/-- info: 'SvelteSyntax.Pkg17Styling01.class_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.class_name

/-- info: 'SvelteSyntax.Pkg17Styling01.id_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.id_name

/-- info: 'SvelteSyntax.Pkg17Styling01.type_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.type_name

/-- info: 'SvelteSyntax.Pkg17Styling01.type_name_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.type_name_ns

/-- info: 'SvelteSyntax.Pkg17Styling01.any_ns_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.any_ns_name

/-- info: 'SvelteSyntax.Pkg17Styling01.attribute_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.attribute_name

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.run_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.run_ev

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.accept_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.accept_reject

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.cdo_cdc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.cdo_cdc

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.crossing

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.accept_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.accept_hyps

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.reject_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.reject_hyps

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.declaration_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.declaration_hyps

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.nested_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.nested_all

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.string_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.string_url

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.nth_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.nth_forms

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.nth_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.nth_lists

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.declaration_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.declaration_any

/-- info: 'SvelteSyntax.Pkg17Styling01.Examples.spellings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling01.Examples.spellings
