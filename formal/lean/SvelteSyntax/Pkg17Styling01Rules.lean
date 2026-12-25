/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: the productions of a `style` element and
  its style sheet (sec-style-element, sec-style-sheet-syntax) as equations of `run`, one for each
  production of the generated grammar. Every equation is proved from the production itself
  (`SvelteSyntax.Generated.grammar`), so a change of the grammar of the specification breaks them.
-/
import SvelteSyntax.Pkg17Styling01

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated

/-- The step of a literal of one code point (sec-match step 1). -/
def ch (S : Array Nat) (c i : Nat) : Option Nat := if S[i]? = some c then some (i + 1) else none

theorem run_lit1 {S : Array Nat} (c i : Nat) : run S (.lit [c] false) i = ch S c i := by
  rw [run_lit]
  unfold litStep ch
  cases h : S[i]? with
  | none => simp [litAt, h]
  | some d => simp [litAt, h]

theorem run_lit2 {S : Array Nat} (a b : Nat) (l : List Nat) (ci : Bool) (i : Nat) :
    run S (.lit (a :: b :: l) ci) i = litStep S (a :: b :: l) ci i := run_lit _ _ _

theorem run_litci {S : Array Nat} (a : Nat) (i : Nat) :
    run S (.lit [a] true) i = litStep S [a] true i := run_lit _ _ _

theorem run_seq' {S : Array Nat} {a b} (h : okE (.seq a b) = true) (i : Nat) :
    run S (.seq a b) i = (run S a i).bind fun i => run S b i := run_seq h i

theorem run_plus' {S : Array Nat} {a} (h : okE (.plus a) = true) (i : Nat) :
    run S (.plus a) i = (run S a i).bind fun i => run S (.star a) i := run_plus h i

set_option linter.unusedSimpArgs false

section
variable {S : Array Nat}

/-- The production of `ComponentRawTextStart` as an equation (sec-component-syntax). -/
theorem r7 (i : Nat) : run S (.ref 7) i =
    ((ch S 60 i).bind fun i => ((litStep S [115, 99, 114, 105, 112, 116] false i).or (litStep S [115, 116, 121, 108, 101] false i)).bind fun i => if (run S (.ref 8) i) = none then some i else none) := by
  rw [run_ref (b := rule7) (by decide +kernel) (by decide +kernel)]
  unfold rule7
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `ComponentTagNameChar` as an equation (sec-component-syntax). -/
theorem r8 (i : Nat) : run S (.ref 8) i =
    (clsStep S true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (47, 47), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] i) := by
  rw [run_ref (b := rule8) (by decide +kernel) (by decide +kernel)]
  unfold rule8
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `ComponentStaticAttribute` as an equation (sec-script-element). -/
theorem r10 (i : Nat) : run S (.ref 10) i =
    ((run S (.ref 11) i).bind fun i => (((ch S 61 i).bind fun i => (run S (.ref 0) i).bind fun i => run S (.ref 12) i).or (some i)).bind fun i => if (clsStep S false [(34, 34), (39, 39)] i) = none then some i else none) := by
  rw [run_ref (b := rule10) (by decide +kernel) (by decide +kernel)]
  unfold rule10
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `ComponentStaticAttributeName` as an equation (sec-script-element). -/
theorem r11 (i : Nat) : run S (.ref 11) i =
    ((run S (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39), (47, 47), (61, 61), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]) i).bind fun i => run S (.star (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39), (47, 47), (61, 61), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)])) i) := by
  rw [run_ref (b := rule11) (by decide +kernel) (by decide +kernel)]
  unfold rule11
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `ComponentStaticAttributeValue` as an equation (sec-script-element). -/
theorem r12 (i : Nat) : run S (.ref 12) i =
    (((ch S 34 i).bind fun i => (run S (.star (.cls true [(34, 34)])) i).bind fun i => ch S 34 i).or (((ch S 39 i).bind fun i => (run S (.star (.cls true [(39, 39)])) i).bind fun i => ch S 39 i).or ((run S (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]) i).bind fun i => run S (.star (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)])) i))) := by
  rw [run_ref (b := rule12) (by decide +kernel) (by decide +kernel)]
  unfold rule12
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `StyleElement` (sec-style-element). -/
abbrev op13 : Expr := (.seq (.ref 10) (.ref 0))

theorem op13_eq (i : Nat) : run S op13 i =
    ((run S (.ref 10) i).bind fun i => run S (.ref 0) i) := by
  unfold op13
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `StyleElement` as an equation (sec-style-element). -/
theorem r13 (i : Nat) : run S (.ref 13) i =
    ((litStep S [60, 115, 116, 121, 108, 101] false i).bind fun i => (if (run S (.ref 8) i) = none then some i else none).bind fun i => (run S (.ref 0) i).bind fun i => (run S (.star op13) i).bind fun i => (ch S 62 i).bind fun i => (run S (.ref 130) i).bind fun i => (litStep S [60, 47, 115, 116, 121, 108, 101] false i).bind fun i => ((run S (.ref 0) i).bind fun i => ch S 62 i).or (some i)) := by
  rw [run_ref (b := rule13) (by decide +kernel) (by decide +kernel)]
  unfold rule13
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `Css` (sec-style-sheet-syntax-top). -/
abbrev op130 : Expr := (.seq (.ref 132) (.ref 131))

theorem op130_eq (i : Nat) : run S op130 i =
    ((run S (.ref 132) i).bind fun i => run S (.ref 131) i) := by
  unfold op130
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `Css` as an equation (sec-style-sheet-syntax-top). -/
theorem r130 (i : Nat) : run S (.ref 130) i =
    ((run S (.ref 131) i).bind fun i => run S (.star op130) i) := by
  rw [run_ref (b := rule130) (by decide +kernel) (by decide +kernel)]
  unfold rule130
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssTopSeparator` (sec-style-sheet-syntax-top). -/
abbrev op131 : Expr := (.seq (.choice (.ref 134) (.choice (.lit [60, 33, 45, 45] false) (.lit [45, 45, 62] false))) (.ref 0))

theorem op131_eq (i : Nat) : run S op131 i =
    (((run S (.ref 134) i).or ((litStep S [60, 33, 45, 45] false i).or (litStep S [45, 45, 62] false i))).bind fun i => run S (.ref 0) i) := by
  unfold op131
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssTopSeparator` as an equation (sec-style-sheet-syntax-top). -/
theorem r131 (i : Nat) : run S (.ref 131) i =
    ((run S (.ref 0) i).bind fun i => run S (.star op131) i) := by
  rw [run_ref (b := rule131) (by decide +kernel) (by decide +kernel)]
  unfold rule131
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssTopLevelItem` as an equation (sec-style-sheet-syntax-top). -/
theorem r132 (i : Nat) : run S (.ref 132) i =
    ((run S (.ref 135) i).or (run S (.ref 136) i)) := by
  rw [run_ref (b := rule132) (by decide +kernel) (by decide +kernel)]
  unfold rule132
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssSeparator` (sec-style-sheet-syntax-top). -/
abbrev op133 : Expr := (.seq (.ref 134) (.ref 0))

theorem op133_eq (i : Nat) : run S op133 i =
    ((run S (.ref 134) i).bind fun i => run S (.ref 0) i) := by
  unfold op133
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssSeparator` as an equation (sec-style-sheet-syntax-top). -/
theorem r133 (i : Nat) : run S (.ref 133) i =
    ((run S (.ref 0) i).bind fun i => run S (.star op133) i) := by
  rw [run_ref (b := rule133) (by decide +kernel) (by decide +kernel)]
  unfold rule133
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssComment` (sec-style-sheet-syntax-top). -/
abbrev op134 : Expr := (.seq (.not (.lit [42, 47] false)) .any)

theorem op134_eq (i : Nat) : run S op134 i =
    ((if (litStep S [42, 47] false i) = none then some i else none).bind fun i => anyStep S i) := by
  unfold op134
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssComment` as an equation (sec-style-sheet-syntax-top). -/
theorem r134 (i : Nat) : run S (.ref 134) i =
    ((litStep S [47, 42] false i).bind fun i => (run S (.star op134) i).bind fun i => litStep S [42, 47] false i) := by
  rw [run_ref (b := rule134) (by decide +kernel) (by decide +kernel)]
  unfold rule134
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssAtRule` as an equation (sec-style-sheet-syntax-rules). -/
theorem r135 (i : Nat) : run S (.ref 135) i =
    ((ch S 64 i).bind fun i => (run S (.ref 178) i).bind fun i => (run S (.ref 142) i).bind fun i => (run S (.ref 137) i).or (ch S 59 i)) := by
  rw [run_ref (b := rule135) (by decide +kernel) (by decide +kernel)]
  unfold rule135
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssRule` as an equation (sec-style-sheet-syntax-rules). -/
theorem r136 (i : Nat) : run S (.ref 136) i =
    ((run S (.ref 154) i).bind fun i => run S (.ref 137) i) := by
  rw [run_ref (b := rule136) (by decide +kernel) (by decide +kernel)]
  unfold rule136
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssBlock` (sec-style-sheet-syntax-rules). -/
abbrev op137 : Expr := (.seq (.not (.lit [125] false)) (.seq (.not (.lit [47, 42] false)) (.seq (.ref 138) (.ref 133))))

theorem op137_eq (i : Nat) : run S op137 i =
    ((if (ch S 125 i) = none then some i else none).bind fun i => (if (litStep S [47, 42] false i) = none then some i else none).bind fun i => (run S (.ref 138) i).bind fun i => run S (.ref 133) i) := by
  unfold op137
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssBlock` as an equation (sec-style-sheet-syntax-rules). -/
theorem r137 (i : Nat) : run S (.ref 137) i =
    ((ch S 123 i).bind fun i => (run S (.ref 133) i).bind fun i => (run S (.star op137) i).bind fun i => ch S 125 i) := by
  rw [run_ref (b := rule137) (by decide +kernel) (by decide +kernel)]
  unfold rule137
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssBlockItem` as an equation (sec-style-sheet-syntax-rules). -/
theorem r138 (i : Nat) : run S (.ref 138) i =
    ((run S (.ref 135) i).or ((if (ch S 64 i) = none then some i else none).bind fun i => ((run S (.ref 142) i).map fun _ => i).bind fun i => ((((run S (.ref 142) i).bind fun i => ch S 123 i).map fun _ => i).bind fun i => run S (.ref 136) i).or ((if ((run S (.ref 142) i).bind fun i => ch S 123 i) = none then some i else none).bind fun i => run S (.ref 139) i))) := by
  rw [run_ref (b := rule138) (by decide +kernel) (by decide +kernel)]
  unfold rule138
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssDeclaration` as an equation (sec-style-sheet-syntax-rules). -/
theorem r139 (i : Nat) : run S (.ref 139) i =
    (((litStep S [45, 45] false i).bind fun i => (run S (.ref 140) i).bind fun i => (run S (.ref 0) i).bind fun i => ((ch S 58 i).or (some i)).bind fun i => (run S (.ref 142) i).bind fun i => run S (.ref 141) i).or ((run S (.ref 140) i).bind fun i => (run S (.ref 0) i).bind fun i => ((ch S 58 i).or (some i)).bind fun i => (run S (.ref 133) i).bind fun i => (run S (.ref 143) i).bind fun i => (run S (.ref 142) i).bind fun i => run S (.ref 141) i)) := by
  rw [run_ref (b := rule139) (by decide +kernel) (by decide +kernel)]
  unfold rule139
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssDeclarationProperty` (sec-style-sheet-syntax-rules). -/
abbrev op140 : Expr := (.seq (.not (.ref 1)) (.seq (.not (.lit [58] false)) .any))

theorem op140_eq (i : Nat) : run S op140 i =
    ((if (run S (.ref 1) i) = none then some i else none).bind fun i => (if (ch S 58 i) = none then some i else none).bind fun i => anyStep S i) := by
  unfold op140
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssDeclarationProperty` as an equation (sec-style-sheet-syntax-rules). -/
theorem r140 (i : Nat) : run S (.ref 140) i =
    (run S (.star op140) i) := by
  rw [run_ref (b := rule140) (by decide +kernel) (by decide +kernel)]
  unfold rule140
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssDeclarationEnd` as an equation (sec-style-sheet-syntax-rules). -/
theorem r141 (i : Nat) : run S (.ref 141) i =
    ((ch S 59 i).or ((ch S 125 i).map fun _ => i)) := by
  rw [run_ref (b := rule141) (by decide +kernel) (by decide +kernel)]
  unfold rule141
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValue` as an equation (sec-style-sheet-syntax-values). -/
theorem r142 (i : Nat) : run S (.ref 142) i =
    ((run S (.star (.ref 143)) i).bind fun i => (clsStep S false [(59, 59), (123, 123), (125, 125)] i).map fun _ => i) := by
  rw [run_ref (b := rule142) (by decide +kernel) (by decide +kernel)]
  unfold rule142
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueItem` as an equation (sec-style-sheet-syntax-values). -/
theorem r143 (i : Nat) : run S (.ref 143) i =
    ((run S (.ref 146) i).or ((if (run S (.ref 145) i) = none then some i else none).bind fun i => (run S (.ref 144) i).or ((run S (.ref 134) i).or ((if (litStep S [47, 42] false i) = none then some i else none).bind fun i => clsStep S true [(34, 34), (39, 39), (59, 59), (92, 92), (123, 123), (125, 125)] i)))) := by
  rw [run_ref (b := rule143) (by decide +kernel) (by decide +kernel)]
  unfold rule143
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueEscape` as an equation (sec-style-sheet-syntax-values). -/
theorem r144 (i : Nat) : run S (.ref 144) i =
    ((ch S 92 i).bind fun i => anyStep S i) := by
  rw [run_ref (b := rule144) (by decide +kernel) (by decide +kernel)]
  unfold rule144
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueExcursionStart` as an equation (sec-style-sheet-syntax-values). -/
theorem r145 (i : Nat) : run S (.ref 145) i =
    ((run S (.ref 147) i).or (clsStep S false [(34, 34), (39, 39)] i)) := by
  rw [run_ref (b := rule145) (by decide +kernel) (by decide +kernel)]
  unfold rule145
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueExcursion` as an equation (sec-style-sheet-syntax-values). -/
theorem r146 (i : Nat) : run S (.ref 146) i =
    (((run S (.ref 147) i).bind fun i => run S (.ref 149) i).or (((ch S 39 i).bind fun i => run S (.ref 152) i).or ((ch S 34 i).bind fun i => run S (.ref 153) i))) := by
  rw [run_ref (b := rule146) (by decide +kernel) (by decide +kernel)]
  unfold rule146
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueUrlOpen` as an equation (sec-style-sheet-syntax-values). -/
theorem r147 (i : Nat) : run S (.ref 147) i =
    (((litStep S [117] true i).or ((ch S 92 i).bind fun i => litStep S [117] true i)).bind fun i => (run S (.star (.ref 134)) i).bind fun i => (litStep S [114] true i).bind fun i => (run S (.star (.ref 134)) i).bind fun i => (litStep S [108] true i).bind fun i => (run S (.star (.ref 134)) i).bind fun i => ch S 40 i) := by
  rw [run_ref (b := rule147) (by decide +kernel) (by decide +kernel)]
  unfold rule147
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueUrlOpenPlain` as an equation (sec-style-sheet-syntax-values). -/
theorem r148 (i : Nat) : run S (.ref 148) i =
    (((litStep S [117] true i).or ((ch S 92 i).bind fun i => litStep S [117] true i)).bind fun i => litStep S [114, 108, 40] true i) := by
  rw [run_ref (b := rule148) (by decide +kernel) (by decide +kernel)]
  unfold rule148
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssValueInUrl` (sec-style-sheet-syntax-values). -/
abbrev op149 : Expr := (.choice (.ref 144) (.cls true [(34, 34), (39, 39), (41, 41), (92, 92)]))

theorem op149_eq (i : Nat) : run S op149 i =
    ((run S (.ref 144) i).or (clsStep S true [(34, 34), (39, 39), (41, 41), (92, 92)] i)) := by
  unfold op149
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueInUrl` as an equation (sec-style-sheet-syntax-values). -/
theorem r149 (i : Nat) : run S (.ref 149) i =
    ((run S (.star op149) i).bind fun i => (ch S 41 i).or (((ch S 39 i).bind fun i => run S (.ref 150) i).or ((ch S 34 i).bind fun i => run S (.ref 151) i))) := by
  rw [run_ref (b := rule149) (by decide +kernel) (by decide +kernel)]
  unfold rule149
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssValueInUrlSingle` (sec-style-sheet-syntax-values). -/
abbrev op150 : Expr := (.choice (.ref 144) (.cls true [(39, 39), (41, 41), (92, 92)]))

theorem op150_eq (i : Nat) : run S op150 i =
    ((run S (.ref 144) i).or (clsStep S true [(39, 39), (41, 41), (92, 92)] i)) := by
  unfold op150
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueInUrlSingle` as an equation (sec-style-sheet-syntax-values). -/
theorem r150 (i : Nat) : run S (.ref 150) i =
    ((run S (.star op150) i).bind fun i => ((ch S 39 i).bind fun i => run S (.ref 149) i).or ((ch S 41 i).bind fun i => run S (.ref 152) i)) := by
  rw [run_ref (b := rule150) (by decide +kernel) (by decide +kernel)]
  unfold rule150
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssValueInUrlDouble` (sec-style-sheet-syntax-values). -/
abbrev op151 : Expr := (.choice (.ref 144) (.cls true [(34, 34), (41, 41), (92, 92)]))

theorem op151_eq (i : Nat) : run S op151 i =
    ((run S (.ref 144) i).or (clsStep S true [(34, 34), (41, 41), (92, 92)] i)) := by
  unfold op151
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueInUrlDouble` as an equation (sec-style-sheet-syntax-values). -/
theorem r151 (i : Nat) : run S (.ref 151) i =
    ((run S (.star op151) i).bind fun i => ((ch S 34 i).bind fun i => run S (.ref 149) i).or ((ch S 41 i).bind fun i => run S (.ref 153) i)) := by
  rw [run_ref (b := rule151) (by decide +kernel) (by decide +kernel)]
  unfold rule151
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssValueInSingle` (sec-style-sheet-syntax-values). -/
abbrev op152 : Expr := (.seq (.not (.ref 148)) (.choice (.ref 144) (.cls true [(39, 39), (92, 92)])))

theorem op152_eq (i : Nat) : run S op152 i =
    ((if (run S (.ref 148) i) = none then some i else none).bind fun i => (run S (.ref 144) i).or (clsStep S true [(39, 39), (92, 92)] i)) := by
  unfold op152
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueInSingle` as an equation (sec-style-sheet-syntax-values). -/
theorem r152 (i : Nat) : run S (.ref 152) i =
    ((run S (.star op152) i).bind fun i => (ch S 39 i).or ((run S (.ref 148) i).bind fun i => run S (.ref 150) i)) := by
  rw [run_ref (b := rule152) (by decide +kernel) (by decide +kernel)]
  unfold rule152
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssValueInDouble` (sec-style-sheet-syntax-values). -/
abbrev op153 : Expr := (.seq (.not (.ref 148)) (.choice (.ref 144) (.cls true [(34, 34), (92, 92)])))

theorem op153_eq (i : Nat) : run S op153 i =
    ((if (run S (.ref 148) i) = none then some i else none).bind fun i => (run S (.ref 144) i).or (clsStep S true [(34, 34), (92, 92)] i)) := by
  unfold op153
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssValueInDouble` as an equation (sec-style-sheet-syntax-values). -/
theorem r153 (i : Nat) : run S (.ref 153) i =
    ((run S (.star op153) i).bind fun i => (ch S 34 i).or ((run S (.ref 148) i).bind fun i => run S (.ref 151) i)) := by
  rw [run_ref (b := rule153) (by decide +kernel) (by decide +kernel)]
  unfold rule153
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssSelectorList` (sec-style-sheet-syntax-selectors). -/
abbrev op154 : Expr := (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref 155))))

theorem op154_eq (i : Nat) : run S op154 i =
    ((run S (.ref 133) i).bind fun i => (ch S 44 i).bind fun i => (run S (.ref 133) i).bind fun i => run S (.ref 155) i) := by
  unfold op154
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssSelectorList` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r154 (i : Nat) : run S (.ref 154) i =
    ((run S (.ref 155) i).bind fun i => (run S (.star op154) i).bind fun i => (run S (.ref 133) i).bind fun i => (ch S 123 i).map fun _ => i) := by
  rw [run_ref (b := rule154) (by decide +kernel) (by decide +kernel)]
  unfold rule154
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssComplexSelector` (sec-style-sheet-syntax-selectors). -/
abbrev op155 : Expr := (.seq (.ref 157) (.ref 0))

theorem op155_eq (i : Nat) : run S op155 i =
    ((run S (.ref 157) i).bind fun i => run S (.ref 0) i) := by
  unfold op155
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssComplexSelector` (sec-style-sheet-syntax-selectors). -/
abbrev op155a : Expr := (.seq (.ref 156) (.ref 158))

theorem op155a_eq (i : Nat) : run S op155a i =
    ((run S (.ref 156) i).bind fun i => run S (.ref 158) i) := by
  unfold op155a
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssComplexSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r155 (i : Nat) : run S (.ref 155) i =
    ((run S (.star op155) i).bind fun i => (run S (.ref 158) i).bind fun i => run S (.star op155a) i) := by
  rw [run_ref (b := rule155) (by decide +kernel) (by decide +kernel)]
  unfold rule155
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssCombinator` (sec-style-sheet-syntax-selectors). -/
abbrev op156 : Expr := (.seq (.ref 157) (.ref 0))

theorem op156_eq (i : Nat) : run S op156 i =
    ((run S (.ref 157) i).bind fun i => run S (.ref 0) i) := by
  unfold op156
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssCombinator` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r156 (i : Nat) : run S (.ref 156) i =
    (((run S (.ref 0) i).bind fun i => (run S (.ref 157) i).bind fun i => (run S (.ref 0) i).bind fun i => run S (.star op156) i).or (run S (.ref 1) i)) := by
  rw [run_ref (b := rule156) (by decide +kernel) (by decide +kernel)]
  unfold rule156
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssCombinatorSymbol` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r157 (i : Nat) : run S (.ref 157) i =
    ((litStep S [124, 124] false i).or (clsStep S false [(43, 43), (62, 62), (126, 126)] i)) := by
  rw [run_ref (b := rule157) (by decide +kernel) (by decide +kernel)]
  unfold rule157
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssCompoundSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r158 (i : Nat) : run S (.ref 158) i =
    ((run S (.ref 159) i).bind fun i => run S (.star (.ref 159)) i) := by
  rw [run_ref (b := rule158) (by decide +kernel) (by decide +kernel)]
  unfold rule158
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssSimpleSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r159 (i : Nat) : run S (.ref 159) i =
    ((run S (.ref 160) i).or ((run S (.ref 161) i).or ((run S (.ref 164) i).or ((run S (.ref 165) i).or ((run S (.ref 166) i).or ((run S (.ref 167) i).or ((run S (.ref 169) i).or ((run S (.ref 168) i).or (run S (.ref 162) i))))))))) := by
  rw [run_ref (b := rule159) (by decide +kernel) (by decide +kernel)]
  unfold rule159
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssNestingSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r160 (i : Nat) : run S (.ref 160) i =
    (ch S 38 i) := by
  rw [run_ref (b := rule160) (by decide +kernel) (by decide +kernel)]
  unfold rule160
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssUniversalSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r161 (i : Nat) : run S (.ref 161) i =
    ((ch S 42 i).bind fun i => run S (.ref 163) i) := by
  rw [run_ref (b := rule161) (by decide +kernel) (by decide +kernel)]
  unfold rule161
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssTypeSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r162 (i : Nat) : run S (.ref 162) i =
    ((run S (.ref 178) i).bind fun i => run S (.ref 163) i) := by
  rw [run_ref (b := rule162) (by decide +kernel) (by decide +kernel)]
  unfold rule162
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssTypeSelectorNamespace` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r163 (i : Nat) : run S (.ref 163) i =
    (((ch S 124 i).bind fun i => (ch S 42 i).or (run S (.ref 178) i)).or (if (ch S 124 i) = none then some i else none)) := by
  rw [run_ref (b := rule163) (by decide +kernel) (by decide +kernel)]
  unfold rule163
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssIdSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r164 (i : Nat) : run S (.ref 164) i =
    ((ch S 35 i).bind fun i => run S (.ref 178) i) := by
  rw [run_ref (b := rule164) (by decide +kernel) (by decide +kernel)]
  unfold rule164
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssClassSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r165 (i : Nat) : run S (.ref 165) i =
    ((ch S 46 i).bind fun i => run S (.ref 178) i) := by
  rw [run_ref (b := rule165) (by decide +kernel) (by decide +kernel)]
  unfold rule165
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPseudoElementSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r166 (i : Nat) : run S (.ref 166) i =
    ((litStep S [58, 58] false i).bind fun i => (run S (.ref 178) i).bind fun i => (run S (.ref 172) i).or (some i)) := by
  rw [run_ref (b := rule166) (by decide +kernel) (by decide +kernel)]
  unfold rule166
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPseudoClassSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r167 (i : Nat) : run S (.ref 167) i =
    ((ch S 58 i).bind fun i => (run S (.ref 178) i).bind fun i => (run S (.ref 172) i).or (some i)) := by
  rw [run_ref (b := rule167) (by decide +kernel) (by decide +kernel)]
  unfold rule167
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPercentage` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r168 (i : Nat) : run S (.ref 168) i =
    (((run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i).bind fun i => (((ch S 46 i).bind fun i => (run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i).or (some i)).bind fun i => ch S 37 i) := by
  rw [run_ref (b := rule168) (by decide +kernel) (by decide +kernel)]
  unfold rule168
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssAttributeSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r169 (i : Nat) : run S (.ref 169) i =
    ((ch S 91 i).bind fun i => (run S (.ref 0) i).bind fun i => (run S (.ref 178) i).bind fun i => (run S (.ref 0) i).bind fun i => (((run S (.ref 170) i).bind fun i => (run S (.ref 0) i).bind fun i => run S (.ref 171) i).or (some i)).bind fun i => (run S (.ref 0) i).bind fun i => (run S (.star (.cls false [(65, 90), (97, 122)])) i).bind fun i => (run S (.ref 0) i).bind fun i => ch S 93 i) := by
  rw [run_ref (b := rule169) (by decide +kernel) (by decide +kernel)]
  unfold rule169
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssAttributeSelectorMatcher` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r170 (i : Nat) : run S (.ref 170) i =
    (((clsStep S false [(36, 36), (42, 42), (94, 94), (124, 124), (126, 126)] i).or (some i)).bind fun i => ch S 61 i) := by
  rw [run_ref (b := rule170) (by decide +kernel) (by decide +kernel)]
  unfold rule170
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssAttributeSelectorValue` (sec-style-sheet-syntax-selectors). -/
abbrev op171 : Expr := (.choice (.ref 144) (.cls true [(34, 34), (92, 92)]))

theorem op171_eq (i : Nat) : run S op171 i =
    ((run S (.ref 144) i).or (clsStep S true [(34, 34), (92, 92)] i)) := by
  unfold op171
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssAttributeSelectorValue` (sec-style-sheet-syntax-selectors). -/
abbrev op171a : Expr := (.choice (.ref 144) (.cls true [(39, 39), (92, 92)]))

theorem op171a_eq (i : Nat) : run S op171a i =
    ((run S (.ref 144) i).or (clsStep S true [(39, 39), (92, 92)] i)) := by
  unfold op171a
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssAttributeSelectorValue` (sec-style-sheet-syntax-selectors). -/
abbrev op171b : Expr := (.choice (.ref 144) (.seq (.not (.cls false [(92, 92), (93, 93)])) (.seq (.not (.ref 1)) .any)))

theorem op171b_eq (i : Nat) : run S op171b i =
    ((run S (.ref 144) i).or ((if (clsStep S false [(92, 92), (93, 93)] i) = none then some i else none).bind fun i => (if (run S (.ref 1) i) = none then some i else none).bind fun i => anyStep S i)) := by
  unfold op171b
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssAttributeSelectorValue` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r171 (i : Nat) : run S (.ref 171) i =
    (((ch S 34 i).bind fun i => (run S (.star op171) i).bind fun i => ch S 34 i).or (((ch S 39 i).bind fun i => (run S (.star op171a) i).bind fun i => ch S 39 i).or ((if (clsStep S false [(34, 34), (39, 39)] i) = none then some i else none).bind fun i => run S (.star op171b) i))) := by
  rw [run_ref (b := rule171) (by decide +kernel) (by decide +kernel)]
  unfold rule171
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssPseudoArguments` (sec-style-sheet-syntax-selectors). -/
abbrev op172 : Expr := (.seq (.ref 133) (.seq (.lit [44] false) (.seq (.ref 133) (.ref 173))))

theorem op172_eq (i : Nat) : run S op172 i =
    ((run S (.ref 133) i).bind fun i => (ch S 44 i).bind fun i => (run S (.ref 133) i).bind fun i => run S (.ref 173) i) := by
  unfold op172
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPseudoArguments` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r172 (i : Nat) : run S (.ref 172) i =
    ((ch S 40 i).bind fun i => (run S (.ref 133) i).bind fun i => (run S (.ref 173) i).bind fun i => (run S (.star op172) i).bind fun i => (run S (.ref 133) i).bind fun i => ch S 41 i) := by
  rw [run_ref (b := rule172) (by decide +kernel) (by decide +kernel)]
  unfold rule172
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssPseudoComplexSelector` (sec-style-sheet-syntax-selectors). -/
abbrev op173 : Expr := (.seq (.not (.ref 176)) (.seq (.ref 157) (.ref 0)))

theorem op173_eq (i : Nat) : run S op173 i =
    ((if (run S (.ref 176) i) = none then some i else none).bind fun i => (run S (.ref 157) i).bind fun i => run S (.ref 0) i) := by
  unfold op173
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssPseudoComplexSelector` (sec-style-sheet-syntax-selectors). -/
abbrev op173a : Expr := (.seq (.ref 174) (.ref 175))

theorem op173a_eq (i : Nat) : run S op173a i =
    ((run S (.ref 174) i).bind fun i => run S (.ref 175) i) := by
  unfold op173a
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPseudoComplexSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r173 (i : Nat) : run S (.ref 173) i =
    ((run S (.star op173) i).bind fun i => (run S (.ref 175) i).bind fun i => run S (.star op173a) i) := by
  rw [run_ref (b := rule173) (by decide +kernel) (by decide +kernel)]
  unfold rule173
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssPseudoCombinator` (sec-style-sheet-syntax-selectors). -/
abbrev op174 : Expr := (.seq (.not (.ref 176)) (.seq (.ref 157) (.ref 0)))

theorem op174_eq (i : Nat) : run S op174 i =
    ((if (run S (.ref 176) i) = none then some i else none).bind fun i => (run S (.ref 157) i).bind fun i => run S (.ref 0) i) := by
  unfold op174
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPseudoCombinator` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r174 (i : Nat) : run S (.ref 174) i =
    (((run S (.ref 0) i).bind fun i => (run S (.ref 157) i).bind fun i => (run S (.ref 0) i).bind fun i => run S (.star op174) i).or (run S (.ref 1) i)) := by
  rw [run_ref (b := rule174) (by decide +kernel) (by decide +kernel)]
  unfold rule174
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssPseudoCompoundSelector` (sec-style-sheet-syntax-selectors). -/
abbrev op175 : Expr := (.choice (.ref 176) (.ref 159))

theorem op175_eq (i : Nat) : run S op175 i =
    ((run S (.ref 176) i).or (run S (.ref 159) i)) := by
  unfold op175
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssPseudoCompoundSelector` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r175 (i : Nat) : run S (.ref 175) i =
    ((run S op175 i).bind fun i => run S (.star op175) i) := by
  rw [run_ref (b := rule175) (by decide +kernel) (by decide +kernel)]
  unfold rule175
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssNth` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r176 (i : Nat) : run S (.ref 176) i =
    (((litStep S [101, 118, 101, 110] false i).bind fun i => run S (.ref 177) i).or (((litStep S [111, 100, 100] false i).bind fun i => run S (.ref 177) i).or ((((clsStep S false [(43, 43), (45, 45)] i).or (some i)).bind fun i => (run S (.star (.cls false [(48, 57)])) i).bind fun i => (litStep S [110] true i).bind fun i => (((run S (.ref 0) i).bind fun i => (clsStep S false [(43, 43), (45, 45)] i).bind fun i => (run S (.ref 0) i).bind fun i => (run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i).or (some i)).bind fun i => run S (.ref 177) i).or (((clsStep S false [(43, 43), (45, 45)] i).or (some i)).bind fun i => ((run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i).bind fun i => run S (.ref 177) i)))) := by
  rw [run_ref (b := rule176) (by decide +kernel) (by decide +kernel)]
  unfold rule176
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssNthEnd` as an equation (sec-style-sheet-syntax-selectors). -/
theorem r177 (i : Nat) : run S (.ref 177) i =
    ((((run S (.ref 0) i).bind fun i => clsStep S false [(41, 41), (44, 44)] i).map fun _ => i).or ((run S (.ref 1) i).bind fun i => (litStep S [111, 102] false i).bind fun i => (run S (.ref 1) i).or ((clsStep S false [(35, 35), (38, 38), (42, 42), (46, 46), (58, 58), (91, 91)] i).map fun _ => i))) := by
  rw [run_ref (b := rule177) (by decide +kernel) (by decide +kernel)]
  unfold rule177
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The operand of a repetition in `CssIdentifier` (sec-style-sheet-syntax-identifiers). -/
abbrev op178 : Expr := (.choice (.ref 179) (.cls false [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)]))

theorem op178_eq (i : Nat) : run S op178 i =
    ((run S (.ref 179) i).or (clsStep S false [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)] i)) := by
  unfold op178
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssIdentifier` as an equation (sec-style-sheet-syntax-identifiers). -/
theorem r178 (i : Nat) : run S (.ref 178) i =
    ((if (((ch S 45 i).or (some i)).bind fun i => clsStep S false [(48, 57)] i) = none then some i else none).bind fun i => (run S op178 i).bind fun i => run S (.star op178) i) := by
  rw [run_ref (b := rule178) (by decide +kernel) (by decide +kernel)]
  unfold rule178
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

/-- The production of `CssIdentifierEscape` as an equation (sec-style-sheet-syntax-identifiers). -/
theorem r179 (i : Nat) : run S (.ref 179) i =
    (((ch S 92 i).bind fun i => (clsStep S false [(48, 57), (65, 70), (97, 102)] i).bind fun i => ((clsStep S false [(48, 57), (65, 70), (97, 102)] i).or (some i)).bind fun i => ((clsStep S false [(48, 57), (65, 70), (97, 102)] i).or (some i)).bind fun i => ((clsStep S false [(48, 57), (65, 70), (97, 102)] i).or (some i)).bind fun i => ((clsStep S false [(48, 57), (65, 70), (97, 102)] i).or (some i)).bind fun i => ((clsStep S false [(48, 57), (65, 70), (97, 102)] i).or (some i)).bind fun i => ((litStep S [13, 10] false i).or (clsStep S false [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] i)).or (some i)).or ((ch S 92 i).bind fun i => anyStep S i)) := by
  rw [run_ref (b := rule179) (by decide +kernel) (by decide +kernel)]
  unfold rule179
  simp (disch := decide +kernel) only [run_seq', run_choice, run_opt, run_and, run_not, run_plus', run_lit1, run_lit2, run_litci, run_cls, run_any]

end

end SvelteSyntax.Pkg17Styling01
