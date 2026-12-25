/-
  Annex D.4 (SvelteSyntax), work package 00-front-01: the white space code points of
  sec-white-space, and Match of the nonterminals `_` and `__` of the generated grammar
  (sec-white-space-syntax).

  `WhiteSpace` states the table of sec-white-space row by row, without reference to the character
  class of the generated grammar. `optional_iff` and `required_iff` characterize every result of
  Match on `_` and `__`, at every position of every source text, for all answers of the external
  nonterminals and every environment; the requirements notation.ws.* are their consequences.
  Because Match of a production calls Match of `_` or `__` at a position (sec-match step 3), the
  results hold wherever a production uses one of them. `interp_optional` and `interp_required`
  carry them to the interpreter that the commands run.
-/
import SvelteSyntax.GrammarFacts

namespace SvelteSyntax.Pkg00Front01

open SvelteSyntax SvelteCore Generated

/-- The white space code points: one constructor for each row of the table of
    sec-white-space, which gives the ranges by their code points (notation.ws.ascii to
    notation.ws.bom). It is written from the table, not from the generated grammar. -/
inductive WhiteSpace : Nat → Prop where
  | characterTabulation : WhiteSpace 0x0009
  | lineFeed : WhiteSpace 0x000A
  | lineTabulation : WhiteSpace 0x000B
  | formFeed : WhiteSpace 0x000C
  | carriageReturn : WhiteSpace 0x000D
  | space : WhiteSpace 0x0020
  | noBreakSpace : WhiteSpace 0x00A0
  | oghamSpaceMark : WhiteSpace 0x1680
  | enQuadToHairSpace {c : Nat} : 0x2000 ≤ c → c ≤ 0x200A → WhiteSpace c
  | lineSeparator : WhiteSpace 0x2028
  | paragraphSeparator : WhiteSpace 0x2029
  | narrowNoBreakSpace : WhiteSpace 0x202F
  | mediumMathematicalSpace : WhiteSpace 0x205F
  | ideographicSpace : WhiteSpace 0x3000
  | zeroWidthNoBreakSpace : WhiteSpace 0xFEFF

/-- The nonterminal `_` of the generated grammar is defined by `rule0` (sec-white-space-syntax). -/
theorem optional_rule : grammar.rules[NT.OptionalWhiteSpace]? = some rule0 := by decide +kernel

/-- The nonterminal `__` of the generated grammar is defined by `rule1`
    (sec-white-space-syntax). -/
theorem required_rule : grammar.rules[NT.RequiredWhiteSpace]? = some rule1 := by decide +kernel

/-- The names of the two nonterminals in the specification are `_` and `__`
    (sec-white-space-syntax). -/
theorem white_space_names : grammar.names[NT.OptionalWhiteSpace]? = some "_" ∧
    grammar.names[NT.RequiredWhiteSpace]? = some "__" := by decide +kernel

/-- The character class that the productions of `_` and `__` repeat (sec-white-space-syntax),
    read from the generated production of `_`. -/
def wsRanges : List (Nat × Nat) :=
  match rule0 with
  | .star (.cls false rs) => rs
  | _ => []

/-- **The class of the generated grammar is the table of sec-white-space**, for every code point
    (sec-white-space-syntax). -/
theorem inRanges_iff (c : Nat) : inRanges c wsRanges = true ↔ WhiteSpace c := by
  constructor
  · intro h
    simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    case inr.inr.inr.inr.inr.inr.inr.inr.inl => exact .enQuadToHairSpace h.1 h.2
    all_goals obtain rfl := Nat.le_antisymm h.2 h.1
    · exact .characterTabulation
    · exact .lineFeed
    · exact .lineTabulation
    · exact .formFeed
    · exact .carriageReturn
    · exact .space
    · exact .noBreakSpace
    · exact .oghamSpaceMark
    · exact .lineSeparator
    · exact .paragraphSeparator
    · exact .narrowNoBreakSpace
    · exact .mediumMathematicalSpace
    · exact .ideographicSpace
    · exact .zeroWidthNoBreakSpace
  · intro h
    cases h with
    | enQuadToHairSpace h1 h2 =>
      simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    | _ => decide

/-- The position `i` of `S` holds a white space code point (sec-white-space); false at the end of
    the input. -/
def WsAt (S : Array Nat) (i : Nat) : Prop := ∃ c, S[i]? = some c ∧ WhiteSpace c

/-- `S[i, j)` is the longest run of white space code points from `i` (sec-white-space): every
    position from `i` to before `j` holds one, and `j` does not. -/
def WsRun (S : Array Nat) (i j : Nat) : Prop :=
  i ≤ j ∧ (∀ k, i ≤ k → k < j → WsAt S k) ∧ ¬ WsAt S j

/-- A position has at most one longest run of white space (sec-white-space). -/
theorem WsRun.unique {S : Array Nat} {i j j' : Nat} (h : WsRun S i j) (h' : WsRun S i j') :
    j = j' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd (h'.2.1 j h.1 hlt) h.2.2
  · exact heq
  · exact absurd (h.2.1 j' h'.1 hgt) h'.2.2

/-- The run is empty exactly where no white space code point is (sec-white-space). -/
theorem WsRun.lt_iff {S : Array Nat} {i j : Nat} (h : WsRun S i j) : i < j ↔ WsAt S i := by
  constructor
  · exact h.2.1 i (Nat.le_refl _)
  · intro hw
    rcases Nat.lt_or_eq_of_le h.1 with hlt | rfl
    · exact hlt
    · exact absurd hw h.2.2

section
variable {S : Array Nat} {X : Ext}

/-- One white space code point is matched by the class (sec-match step 2). -/
theorem cls_ws {i : Nat} (Γ : Env) (h : WsAt S i) :
    Match grammar S X (.cls false wsRanges) i Γ (some (i + 1, Γ)) := by
  obtain ⟨c, hc, hw⟩ := h
  have hs : clsStep S false wsRanges i = some (i + 1) := by
    simp [clsStep, hc, (inRanges_iff c).mpr hw]
  simpa [hs] using (Match.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := wsRanges)
    (i := i) (Γ := Γ))

/-- Any other code point, and the end of the input, is not matched by the class
    (sec-match step 2). -/
theorem cls_not {i : Nat} (Γ : Env) (h : ¬ WsAt S i) :
    Match grammar S X (.cls false wsRanges) i Γ none := by
  have hs : clsStep S false wsRanges i = none := by
    unfold clsStep
    split
    · rename_i c hc
      have hw : ¬ inRanges c wsRanges = true := fun hr => h ⟨c, hc, (inRanges_iff c).mp hr⟩
      simp [hw]
    · rfl
  simpa [hs] using (Match.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := wsRanges)
    (i := i) (Γ := Γ))

/-- The repetition of the class ends at the end of the longest run (sec-match step 10), and there
    is one from every position. -/
theorem star_run (i : Nat) (Γ : Env) :
    ∃ j, WsRun S i j ∧ Match grammar S X (.star (.cls false wsRanges)) i Γ (some (j, Γ)) := by
  by_cases h : WsAt S i
  · have hi : i < S.size := by
      obtain ⟨c, hc, _⟩ := h
      exact (Array.getElem?_eq_some_iff.mp hc).1
    obtain ⟨j, hj, hm⟩ := star_run (i + 1) Γ
    refine ⟨j, ⟨Nat.le_of_succ_le hj.1, fun k hk hkj => ?_, hj.2.2⟩, .starStep (cls_ws Γ h) hm⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact hj.2.1 k hlt hkj
    · exact h
  · exact ⟨i, ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩,
      .starDone (cls_not Γ h)⟩
termination_by S.size - i

/-- **Match of `_`** (sec-white-space-syntax, notation.ws.not-other): at every position it
    succeeds, and it matches exactly the longest run of white space code points. -/
theorem optional_iff (i : Nat) (Γ : Env) (r : Option (Nat × Env)) :
    Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ r ↔
      ∃ j, r = some (j, Γ) ∧ WsRun S i j := by
  obtain ⟨j, hj, hm⟩ := star_run (S := S) (X := X) i Γ
  have hr : Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ (some (j, Γ)) :=
    Match.ref (g := grammar) (n := NT.OptionalWhiteSpace) (b := rule0) optional_rule hm
  constructor
  · intro h
    exact ⟨j, h.det hr, hj⟩
  · rintro ⟨j', rfl, hj'⟩
    rw [hj'.unique hj]
    exact hr

/-- **Match of `__`** (sec-white-space-syntax, notation.ws.not-other): at a white space code point
    it matches exactly the longest run; at any other code point and at the end of the input it
    fails. -/
theorem required_iff (i : Nat) (Γ : Env) (r : Option (Nat × Env)) :
    Match grammar S X (.ref NT.RequiredWhiteSpace) i Γ r ↔
      (∃ j, r = some (j, Γ) ∧ i < j ∧ WsRun S i j) ∨ (r = none ∧ ¬ WsAt S i) := by
  by_cases h : WsAt S i
  · obtain ⟨j, hj, hm⟩ := star_run (S := S) (X := X) (i + 1) Γ
    have hr : Match grammar S X (.ref NT.RequiredWhiteSpace) i Γ (some (j, Γ)) :=
      Match.ref (g := grammar) (n := NT.RequiredWhiteSpace) (b := rule1) required_rule (.plus (.seqOk (cls_ws Γ h) hm))
    have hrun : WsRun S i j := by
      refine ⟨Nat.le_of_succ_le hj.1, fun k hk hkj => ?_, hj.2.2⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact hj.2.1 k hlt hkj
      · exact h
    constructor
    · intro h'
      exact .inl ⟨j, h'.det hr, hj.1, hrun⟩
    · rintro (⟨j', rfl, _, hj'⟩ | ⟨_, hn⟩)
      · rw [hj'.unique hrun]
        exact hr
      · exact absurd h hn
  · have hr : Match grammar S X (.ref NT.RequiredWhiteSpace) i Γ none :=
      Match.ref (g := grammar) (n := NT.RequiredWhiteSpace) (b := rule1) required_rule (.plus (.seqFail (cls_not Γ h)))
    constructor
    · intro h'
      exact .inr ⟨h'.det hr, h⟩
    · rintro (⟨j, _, hlt, hj⟩ | ⟨rfl, _⟩)
      · exact absurd (hj.lt_iff.mp hlt) h
      · exact hr

end

/-- **The code point `c` is accepted as white space** (sec-white-space, notation.ws.*): in every
    source text, for all answers of the external nonterminals, and in every environment,
    where `c` is at the position `i`,

    * `__` at `i` matches, and its match contains `c`;
    * `_` at `i` matches the same range;
    * a match of `_` or `__` that begins before `i` and reaches `i` does not end before `c`. -/
def Accepted (c : Nat) : Prop :=
  ∀ (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env), S[i]? = some c →
    (∃ j, i < j ∧
      Match grammar S X (.ref NT.RequiredWhiteSpace) i Γ (some (j, Γ)) ∧
      Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ (some (j, Γ))) ∧
    (∀ (n k : Nat) (Γ' : Env), n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace →
      ¬ Match grammar S X (.ref n) k Γ (some (i, Γ')))

/-- **The code point `c` is not white space** (notation.ws.not-other): wherever `c` is at the
    position `i`, `__` at `i` fails and has no other result, `_` at `i` matches the empty
    sequence and nothing else, and no match of `_` or `__` that begins elsewhere contains `c`. -/
def Rejected (c : Nat) : Prop :=
  ∀ (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env), S[i]? = some c →
    (∀ r, Match grammar S X (.ref NT.RequiredWhiteSpace) i Γ r ↔ r = none) ∧
    (∀ r, Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ r ↔ r = some (i, Γ)) ∧
    (∀ (n k j : Nat) (Γ' : Env), n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace →
      Match grammar S X (.ref n) k Γ (some (j, Γ')) → ¬ (k ≤ i ∧ i < j))

/-- What a successful match of `_` or `__` is (sec-white-space-syntax): a longest run. -/
theorem run_of_match {S : Array Nat} {X : Ext} {n k j : Nat} {Γ Γ' : Env}
    (hn : n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace)
    (h : Match grammar S X (.ref n) k Γ (some (j, Γ'))) : WsRun S k j := by
  rcases hn with rfl | rfl
  · obtain ⟨j', he, hr⟩ := (optional_iff _ _ _).mp h
    cases he
    exact hr
  · rcases (required_iff _ _ _).mp h with ⟨j', he, _, hr⟩ | ⟨he, _⟩
    · cases he
      exact hr
    · cases he

/-- Every code point of the table is accepted (sec-white-space). -/
theorem accepted_of_whiteSpace {c : Nat} (hc : WhiteSpace c) : Accepted c := by
  intro S X i Γ hi
  have hw : WsAt S i := ⟨c, hi, hc⟩
  refine ⟨?_, fun n k Γ' hn h => (run_of_match hn h).2.2 hw⟩
  obtain ⟨j, hj, _⟩ := star_run (S := S) (X := X) i Γ
  have hlt := hj.lt_iff.mpr hw
  exact ⟨j, hlt, (required_iff _ _ _).mpr (.inl ⟨j, rfl, hlt, hj⟩),
    (optional_iff _ _ _).mpr ⟨j, rfl, hj⟩⟩

/-- Every code point outside the table is rejected (notation.ws.not-other). -/
theorem rejected_of_not {c : Nat} (hc : ¬ WhiteSpace c) : Rejected c := by
  intro S X i Γ hi
  have hw : ¬ WsAt S i := by
    rintro ⟨d, hd, hwd⟩
    rw [hi] at hd
    cases hd
    exact hc hwd
  refine ⟨fun r => ?_, fun r => ?_, fun n k j Γ' hn h hk =>
    hw ((run_of_match hn h).2.1 i hk.1 hk.2)⟩
  · rw [required_iff]
    constructor
    · rintro (⟨j, _, hlt, hj⟩ | ⟨rfl, _⟩)
      · exact absurd (hj.lt_iff.mp hlt) hw
      · rfl
    · exact fun h => .inr ⟨h, hw⟩
  · have he : WsRun S i i := ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), hw⟩
    rw [optional_iff]
    constructor
    · rintro ⟨j, rfl, hj⟩
      rw [hj.unique he]
    · exact fun h => ⟨i, h, he⟩

/-- No code point is both accepted and rejected (sec-white-space), so the two notions decide the
    set of white space code points. -/
theorem not_accepted_and_rejected (c : Nat) : ¬ (Accepted c ∧ Rejected c) := by
  rintro ⟨ha, hr⟩
  obtain ⟨⟨j, _, hm, _⟩, _⟩ := ha #[c] (fun _ _ => none) 0 [] rfl
  cases ((hr #[c] (fun _ _ => none) 0 [] rfl).1 _).mp hm

/-- **notation.ws.ascii**: U+0009, U+000A, U+000B, U+000C, U+000D and U+0020 are accepted as white
    space wherever a production uses `_` or `__`. -/
theorem ws_ascii : ∀ c ∈ [0x0009, 0x000A, 0x000B, 0x000C, 0x000D, 0x0020], Accepted c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted_of_whiteSpace .characterTabulation
  · exact accepted_of_whiteSpace .lineFeed
  · exact accepted_of_whiteSpace .lineTabulation
  · exact accepted_of_whiteSpace .formFeed
  · exact accepted_of_whiteSpace .carriageReturn
  · exact accepted_of_whiteSpace .space

/-- **notation.ws.nbsp**: U+00A0 is accepted as white space. -/
theorem ws_nbsp : Accepted 0x00A0 := accepted_of_whiteSpace .noBreakSpace

/-- **notation.ws.ogham**: U+1680 is accepted as white space. -/
theorem ws_ogham : Accepted 0x1680 := accepted_of_whiteSpace .oghamSpaceMark

/-- **notation.ws.general-punctuation-spaces**: each of U+2000 to U+200A is accepted as white
    space. -/
theorem ws_general_punctuation_spaces : ∀ c, 0x2000 ≤ c → c ≤ 0x200A → Accepted c :=
  fun _ h1 h2 => accepted_of_whiteSpace (.enQuadToHairSpace h1 h2)

/-- **notation.ws.line-separators**: U+2028 and U+2029 are accepted as white space. -/
theorem ws_line_separators : Accepted 0x2028 ∧ Accepted 0x2029 :=
  ⟨accepted_of_whiteSpace .lineSeparator, accepted_of_whiteSpace .paragraphSeparator⟩

/-- **notation.ws.narrow-nbsp**: U+202F is accepted as white space. -/
theorem ws_narrow_nbsp : Accepted 0x202F := accepted_of_whiteSpace .narrowNoBreakSpace

/-- **notation.ws.math-space**: U+205F is accepted as white space. -/
theorem ws_math_space : Accepted 0x205F := accepted_of_whiteSpace .mediumMathematicalSpace

/-- **notation.ws.ideographic-space**: U+3000 is accepted as white space. -/
theorem ws_ideographic_space : Accepted 0x3000 := accepted_of_whiteSpace .ideographicSpace

/-- **notation.ws.bom**: U+FEFF is accepted as white space (in [[Source]], from which
    PreprocessComponentSource has removed one at the start of the file,
    sec-preprocesscomponentsource). -/
theorem ws_bom : Accepted 0xFEFF := accepted_of_whiteSpace .zeroWidthNoBreakSpace

/-- **notation.ws.not-other**: a code point that none of the requirements notation.ws.ascii to
    notation.ws.bom names is not white space. The hypotheses are the lists of those requirements,
    so the statement does not depend on `WhiteSpace`. -/
theorem ws_not_other (c : Nat)
    (ascii : c ∉ [0x0009, 0x000A, 0x000B, 0x000C, 0x000D, 0x0020])
    (nbsp : c ≠ 0x00A0) (ogham : c ≠ 0x1680)
    (punctuation : ¬ (0x2000 ≤ c ∧ c ≤ 0x200A))
    (separators : c ≠ 0x2028 ∧ c ≠ 0x2029)
    (narrow : c ≠ 0x202F) (math : c ≠ 0x205F) (ideographic : c ≠ 0x3000) (bom : c ≠ 0xFEFF) :
    Rejected c := by
  refine rejected_of_not fun h => ?_
  cases h with
  | enQuadToHairSpace h1 h2 => exact punctuation ⟨h1, h2⟩
  | lineSeparator => exact separators.1 rfl
  | paragraphSeparator => exact separators.2 rfl
  | _ => first | contradiction | exact ascii (by decide)

/-- **notation.ws.not-other**, the code points it names: U+200B, U+0085 and U+180E are not white
    space (instances of `ws_not_other`, whose hypotheses they therefore satisfy). -/
theorem ws_not_other_named : Rejected 0x200B ∧ Rejected 0x0085 ∧ Rejected 0x180E := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ws_not_other _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The set of white space code points**: exactly those of the table are accepted
    (sec-white-space, notation.ws.not-other). -/
theorem accepted_iff (c : Nat) : Accepted c ↔ WhiteSpace c := by
  refine ⟨fun h => ?_, accepted_of_whiteSpace⟩
  by_cases hc : WhiteSpace c
  · exact hc
  · exact absurd ⟨h, rejected_of_not hc⟩ (not_accepted_and_rejected c)

/-- The end of the input does not satisfy `__`, and `_` matches the empty sequence there
    (sec-white-space-syntax, notation.ws.not-other). -/
theorem ws_end_of_input (S : Array Nat) (X : Ext) {i : Nat} (hi : S.size ≤ i) (Γ : Env) :
    (∀ r, Match grammar S X (.ref NT.RequiredWhiteSpace) i Γ r ↔ r = none) ∧
    (∀ r, Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ r ↔ r = some (i, Γ)) := by
  have hw : ¬ WsAt S i := by
    rintro ⟨c, hc, _⟩
    exact absurd (Array.getElem?_eq_some_iff.mp hc).1 (Nat.not_lt.mpr hi)
  have he : WsRun S i i := ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), hw⟩
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rw [required_iff]
    constructor
    · rintro (⟨j, _, hlt, hj⟩ | ⟨rfl, _⟩)
      · exact absurd (hj.lt_iff.mp hlt) hw
      · rfl
    · exact fun h => .inr ⟨h, hw⟩
  · rw [optional_iff]
    constructor
    · rintro ⟨j, rfl, hj⟩
      rw [hj.unique he]
    · exact fun h => ⟨i, h, he⟩

/-- A sequence whose first two parts match has exactly the results of the rest (sec-match
    step 7). -/
theorem seq_seq_iff {S : Array Nat} {X : Ext} {e₁ w e₂ : Expr} {i j k : Nat} {Γ Γ₁ Γ₂ : Env}
    (h₁ : Match grammar S X e₁ i Γ (some (j, Γ₁)))
    (hw : Match grammar S X w j Γ₁ (some (k, Γ₂))) (r : Option (Nat × Env)) :
    Match grammar S X (.seq e₁ (.seq w e₂)) i Γ r ↔ Match grammar S X e₂ k Γ₂ r := by
  constructor
  · intro h
    cases h with
    | seqFail h' => cases h'.det h₁
    | seqOk h' ht =>
      cases h'.det h₁
      cases ht with
      | seqFail h'' => cases h''.det hw
      | seqOk h'' he =>
        cases h''.det hw
        exact he
  · exact fun h => .seqOk h₁ (.seqOk hw h)

/-- **Where a production requires `__` and a white space code point `c` stands**
    (notation.ws.ascii to notation.ws.bom): after a part `e₁` that ended at `c`, the production
    continues with what follows `__` at the end `k` of the run that begins at `c`, and its results
    are exactly the results of that continuation. So `__` neither stops the production nor leaves
    a white space code point to `e₂`. -/
theorem accepted_in_production {S : Array Nat} {X : Ext} {e₁ e₂ : Expr} {i j c : Nat} {Γ Γ₁ : Env}
    (h₁ : Match grammar S X e₁ i Γ (some (j, Γ₁))) (hj : S[j]? = some c) (hc : WhiteSpace c) :
    ∃ k, j < k ∧ WsRun S j k ∧ ∀ r,
      (Match grammar S X (.seq e₁ (.seq (.ref NT.RequiredWhiteSpace) e₂)) i Γ r ↔
        Match grammar S X e₂ k Γ₁ r) := by
  obtain ⟨k, hk, _⟩ := star_run (S := S) (X := X) j Γ₁
  have hlt := hk.lt_iff.mpr ⟨c, hj, hc⟩
  have hw := (required_iff (S := S) (X := X) j Γ₁ _).mpr (.inl ⟨k, rfl, hlt, hk⟩)
  exact ⟨k, hlt, hk, fun r => seq_seq_iff h₁ hw r⟩

/-- **Where a production uses `_`** (notation.ws.ascii to notation.ws.not-other): whatever stands
    after the part `e₁`, the production continues with what follows `_` at the end `k` of the
    longest run of white space, which is empty exactly where no white space code point is. -/
theorem optional_in_production {S : Array Nat} {X : Ext} {e₁ e₂ : Expr} {i j : Nat} {Γ Γ₁ : Env}
    (h₁ : Match grammar S X e₁ i Γ (some (j, Γ₁))) :
    ∃ k, WsRun S j k ∧ (j < k ↔ WsAt S j) ∧ ∀ r,
      (Match grammar S X (.seq e₁ (.seq (.ref NT.OptionalWhiteSpace) e₂)) i Γ r ↔
        Match grammar S X e₂ k Γ₁ r) := by
  obtain ⟨k, hk, _⟩ := star_run (S := S) (X := X) j Γ₁
  have hw := (optional_iff (S := S) (X := X) j Γ₁ _).mpr ⟨k, rfl, hk⟩
  exact ⟨k, hk, hk.lt_iff, fun r => seq_seq_iff h₁ hw r⟩

/-- **Where a production requires `__`** (notation.ws.not-other): a sequence that continues with
    `__` after a part `e₁` that ended at a code point `c` outside the class is not matched,
    whatever follows `__` in the production. -/
theorem required_in_production {S : Array Nat} {X : Ext} {e₁ e₂ : Expr} {i j c : Nat} {Γ Γ₁ : Env}
    (h₁ : Match grammar S X e₁ i Γ (some (j, Γ₁))) (hj : S[j]? = some c) (hc : ¬ WhiteSpace c)
    (r : Option (Nat × Env)) :
    Match grammar S X (.seq e₁ (.seq (.ref NT.RequiredWhiteSpace) e₂)) i Γ r ↔ r = none := by
  have hf := (((rejected_of_not hc) S X j Γ₁ hj).1 none).mpr rfl
  have hm : Match grammar S X (.seq e₁ (.seq (.ref NT.RequiredWhiteSpace) e₂)) i Γ none :=
    .seqOk h₁ (.seqFail hf)
  exact ⟨fun h => h.det hm, fun h => h ▸ hm⟩

/-- The hypotheses of `required_in_production` hold for `{#if` followed by U+200B
    (notation.ws.not-other). -/
example : ∃ (S : Array Nat) (X : Ext) (e₁ : Expr) (i j c : Nat) (Γ Γ₁ : Env),
    Match grammar S X e₁ i Γ (some (j, Γ₁)) ∧ S[j]? = some c ∧ ¬ WhiteSpace c :=
  ⟨#[123, 35, 105, 102, 0x200B, 120], fun _ _ => none, .lit [123, 35, 105, 102] false, 0, 4,
    0x200B, [], [], Match.lit (cps := [123, 35, 105, 102]) (ci := false) (i := 0), rfl,
    fun h => by rw [← inRanges_iff] at h; revert h; decide⟩

/-! ## The interpreter -/

/-- **The interpreter on `__`** (sec-white-space-syntax): with the fuel of the commands or more, it
    matches at `i` if and only if a white space code point is there, and the match is then the
    longest run. -/
theorem interp_required {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    {i : Nat} (hi : i ≤ S.size) (Γ : Env) {m : Nat} (hm : fuel S.size ≤ m) :
    ((∃ p, interp grammar S X m (.ref NT.RequiredWhiteSpace) i Γ = some (some p)) ↔ WsAt S i) ∧
    ∀ p, interp grammar S X m (.ref NT.RequiredWhiteSpace) i Γ = some (some p) →
      WsRun S i p.1 := by
  have hne := interp_fuel S X hX (n := NT.RequiredWhiteSpace) (by decide +kernel) hi Γ hm
  have hrun : ∀ p, interp grammar S X m (.ref NT.RequiredWhiteSpace) i Γ = some (some p) →
      i < p.1 ∧ WsRun S i p.1 := by
    intro p hp
    rcases (required_iff _ _ _).mp (interp_sound_match hp) with ⟨j, he, hlt, hr⟩ | ⟨he, _⟩
    · simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      rw [he.1]
      exact ⟨hlt, hr⟩
    · simp [strip] at he
  refine ⟨⟨fun ⟨p, hp⟩ => (hrun p hp).2.lt_iff.mp (hrun p hp).1, fun hw => ?_⟩,
    fun p hp => (hrun p hp).2⟩
  cases hr : interp grammar S X m (.ref NT.RequiredWhiteSpace) i Γ with
  | none => exact absurd hr hne
  | some r =>
    cases r with
    | some p => exact ⟨p, rfl⟩
    | none =>
      rcases (required_iff _ _ _).mp (interp_sound_match hr) with ⟨j, he, _⟩ | ⟨_, hn⟩
      · simp [strip] at he
      · exact absurd hw hn

/-- **The interpreter on `_`** (sec-white-space-syntax): with the fuel of the commands or more, it
    always matches, exactly the longest run of white space code points. -/
theorem interp_optional {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    {i : Nat} (hi : i ≤ S.size) (Γ : Env) {m : Nat} (hm : fuel S.size ≤ m) :
    ∃ p, interp grammar S X m (.ref NT.OptionalWhiteSpace) i Γ = some (some p) ∧
      WsRun S i p.1 := by
  have hne := interp_fuel S X hX (n := NT.OptionalWhiteSpace) (by decide +kernel) hi Γ hm
  cases hr : interp grammar S X m (.ref NT.OptionalWhiteSpace) i Γ with
  | none => exact absurd hr hne
  | some r =>
    obtain ⟨j, he, hj⟩ := (optional_iff _ _ _).mp (interp_sound_match hr)
    cases r with
    | none => simp [strip] at he
    | some p =>
      simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      exact ⟨p, rfl, he.1 ▸ hj⟩

/-- Whether the interpreter, with fuel `m`, matches `__` at the start of the source text that
    consists of `c` (sec-white-space-syntax). -/
def runsRequired (m c : Nat) : Bool :=
  match interp grammar #[c] (fun _ _ => none) m (.ref NT.RequiredWhiteSpace) 0 [] with
  | some (some _) => true
  | _ => false

/-- The code points from `lo` that the interpreter accepts for `__`, `n` of them tried
    (sec-white-space-syntax): what the command `white-space` writes. -/
def points (lo n : Nat) : List Nat :=
  let m := fuel 1
  (List.range' lo n).filter (runsRequired m)

/-- **The command `white-space` writes the white space code points of its range**, no more and no
    fewer (sec-white-space, notation.ws.not-other). -/
theorem mem_points (lo n c : Nat) :
    c ∈ points lo n ↔ (lo ≤ c ∧ c < lo + n) ∧ WhiteSpace c := by
  have hX : ExtSound External.mayBeEmpty #[c] (fun _ _ => none) := by
    intro x i j h
    cases h
  have h := (interp_required hX (i := 0) (Nat.zero_le _) [] (m := fuel 1) (Nat.le_refl _)).1
  have hw : WsAt #[c] 0 ↔ WhiteSpace c := by simp [WsAt]
  have hr : runsRequired (fuel 1) c = true ↔ WhiteSpace c := by
    rw [← hw, ← h]
    unfold runsRequired
    split
    · rename_i p hp
      exact iff_of_true rfl ⟨p, hp⟩
    · rename_i hn
      exact iff_of_false Bool.false_ne_true (fun ⟨p, hp⟩ => hn p hp)
  simp only [points, List.mem_filter, List.mem_range'_1, hr]

end SvelteSyntax.Pkg00Front01
