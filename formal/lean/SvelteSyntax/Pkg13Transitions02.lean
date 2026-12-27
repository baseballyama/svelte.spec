/-
  Annex D.4 (SvelteSyntax), work package 13-transitions-02: Match of `TransitionDirective` and
  `AnimateDirective` and the directive of the abstract syntax that the construction gives for them
  (sec-transition-directive-syntax, sec-animate-directive-syntax).

  `NameChar`, `Bars`, `ValuePart` and `DirText` state the shape of the directives in the words of
  the clauses, without reference to the generated grammar. `dir_accepted` proves that every text
  that `TransitionDirective` or `AnimateDirective` matches is an item of its start tag, with the
  kind, the name, the modifiers in source order and the value that the clause describes
  (transition.syntax and animate.syntax as far as the grammar decides them), for every source text
  and all answers of the external nonterminals. `item_unquoted`, `item_quoted` and `item_none` are
  the forms of the value with any white space; `forms_agree` says that the forms with an expression
  give the same directive. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg91AnnexBLegacy01

namespace SvelteSyntax.Pkg13Transitions02

open SvelteSyntax SvelteCore Generated Build Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 (mt_lit_some mt_lit_none litAt_one litAt_head mt_ws mt_ref
  ref_env Known Agrees known fails agrees_lit Run ws_run_exists hidden_value quoteCls valueOf
  Braced ValueEnd bracedNode exprLeaf exprOf quoteCp value_unquoted value_quoted
  attrValue_unquoted attrValue_quoted ItemAt expressionOf)

/-! ## The four directives -/

/-- The directives of sec-transition-directive and sec-animate-directive. -/
inductive Dir where
  | transition
  | in_
  | out
  | animate
deriving DecidableEq

/-- The code points of the text before the name: `transition:`, `in:`, `out:` or `animate:`. -/
def Dir.cps : Dir → List Nat
  | .transition => [116, 114, 97, 110, 115, 105, 116, 105, 111, 110, 58]
  | .in_ => [105, 110, 58]
  | .out => [111, 117, 116, 58]
  | .animate => [97, 110, 105, 109, 97, 116, 101, 58]

/-- `Dir.cps` is the text of the directive. -/
theorem Dir.cps_eq (D : Dir) : D.cps = stringToCps (match D with
    | .transition => "transition:" | .in_ => "in:" | .out => "out:" | .animate => "animate:") := by
  cases D <;> decide +kernel

/-- The number of code points before the name. -/
def Dir.len (D : Dir) : Nat := D.cps.length

/-- The kind of the directive in the abstract syntax. -/
def Dir.kind : Dir → DirectiveKind
  | .transition => .transition
  | .in_ => .in_
  | .out => .out
  | .animate => .animate

/-- The nonterminal of the directive: `AnimateDirective` for `animate:`, else
    `TransitionDirective`. -/
def Dir.nt : Dir → Nat
  | .animate => NT.AnimateDirective
  | _ => NT.TransitionDirective

/-- The nonterminal of the name. -/
def Dir.nameNt : Dir → Nat
  | .animate => NT.AnimateDirectiveName
  | _ => NT.TransitionDirectiveName

/-- The nonterminal of a modifier. -/
def Dir.modNt : Dir → Nat
  | .animate => NT.AnimateDirectiveModifier
  | _ => NT.TransitionDirectiveModifier

/-- The nonterminal of a code point of the name or of a modifier. -/
def Dir.charNt : Dir → Nat
  | .animate => NT.AnimateDirectiveNameChar
  | _ => NT.TransitionDirectiveNameChar

/-- The nonterminal of the value. -/
def Dir.valueNt : Dir → Nat
  | .animate => NT.AnimateDirectiveValue
  | _ => NT.TransitionDirectiveValue

/-- A code point of `TransitionDirectiveNameChar` and `AnimateDirectiveNameChar`: not white space,
    `/`, `>`, `"`, `'`, `=` or `|`. -/
def NameChar (c : Nat) : Prop :=
  ¬ WhiteSpace c ∧ c ≠ 47 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 61 ∧ c ≠ 124

/-- The class of `TransitionDirectiveNameChar`, from the generated production. -/
def nameRanges : List (Nat × Nat) :=
  match rule100 with
  | .cls true rs => rs
  | _ => []

/-- The class of the generated grammar is `NameChar`, for every code point. -/
theorem nameRanges_iff (c : Nat) : inRanges c nameRanges = false ↔ NameChar c := by
  have hw := inRanges_iff c
  have h : inRanges c nameRanges = (inRanges c wsRanges ||
      (c == 47 || c == 62 || c == 34 || c == 39 || c == 61 || c == 124)) := by
    rw [Bool.eq_iff_iff]
    simp only [inRanges, nameRanges, wsRanges, rule100, rule0, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  rw [h, Bool.or_eq_false_iff]
  unfold NameChar
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hc => ?_, ?_⟩
    · rw [hw.mpr hc] at h1; cases h1
    · simpa [and_assoc] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by simpa [and_assoc] using h2⟩
    cases h3 : inRanges c wsRanges
    · rfl
    · exact absurd (hw.mp h3) h1

/-- The modifiers from `n` to `m` (`TransitionDirectiveModifier*`): each is `|` and the longest run
    of name code points after it; `ms` are the ranges of the runs, in source order. -/
inductive Bars (S : Array Nat) : Nat → List (Nat × Nat) → Nat → Prop
  | done {n : Nat} : S[n]? ≠ some 124 → Bars S n [] n
  | bar {n k m : Nat} {ms : List (Nat × Nat)} : S[n]? = some 124 → Run NameChar S (n + 1) k →
      Bars S k ms m → Bars S n ((n + 1, k) :: ms) m

/-- What the value is (`TransitionDirectiveValue`, `AnimateDirectiveValue`), from the end `m` of the
    name and the modifiers. -/
inductive ValuePart (S : Array Nat) (X : Ext) (Γ : Env) (m j : Nat) : Forest → Prop
  /-- Optional white space, `=`, optional white space, and an `AttributeValue` on `S[v, j)`. -/
  | value {w v : Nat} {cs : Forest} : WsRun S m w → S[w]? = some 61 → WsRun S (w + 1) v →
      MatchT grammar S X (.ref NT.AttributeValue) v Γ
        (some (j, Γ, [.node NT.AttributeValue v j cs])) →
      ValuePart S X Γ m j [.node NT.AttributeValue v j cs]
  /-- No value: the directive ends at `m`, and neither a quote nor `=` with an `AttributeValue`
      follows after white space. -/
  | none {w : Nat} : j = m → WsRun S m w → S[w]? ≠ some 34 → S[w]? ≠ some 39 →
      (S[w]? = some 61 → ∀ v, WsRun S (w + 1) v →
        MatchT grammar S X (.ref NT.AttributeValue) v Γ none) →
      ValuePart S X Γ m j []

/-- `S[i, j)` is a transition or animate directive (sec-transition-directive-syntax,
    sec-animate-directive-syntax): `transition:`, `in:`, `out:` or `animate:`, the name
    `S[i + D.len, n)`, the modifiers `ms` up to `m`, and the optional value. -/
structure DirText (D : Dir) (S : Array Nat) (X : Ext) (Γ : Env) (i n : Nat) (ms : List (Nat × Nat))
    (m j : Nat) (vs : Forest) : Prop where
  prefixed : litAt S false D.cps i = true
  name : Run NameChar S (i + D.len) n
  modifiers : Bars S n ms m
  value : ValuePart S X Γ m j vs

/-! ## The nodes of the parse tree -/

/-- The nodes of the code points of a name or a modifier. -/
def charNodes (c a b : Nat) : Forest := (List.range' a (b - a)).map fun k => .node c k (k + 1) []

/-- The node of a modifier whose run is `r`: it begins at the `|`. -/
def modNode (D : Dir) (r : Nat × Nat) : PNode :=
  .node D.modNt (r.1 - 1) r.2 (charNodes D.charNt r.1 r.2)

/-- The nodes of the match of `TransitionDirectiveKind`; `animate:` is a literal. -/
def kindNodes (D : Dir) (i : Nat) : Forest :=
  match D with
  | .animate => []
  | _ => [.node NT.TransitionDirectiveKind i (i + D.len - 1) []]

/-- The children of the node of the directive. -/
def childNodes (D : Dir) (i n : Nat) (ms : List (Nat × Nat)) (m j : Nat) (vs : Forest) : Forest :=
  kindNodes D i ++ (.node D.nameNt (i + D.len) n (charNodes D.charNt (i + D.len) n) ::
    (ms.map (modNode D) ++ [.node D.valueNt m j vs]))

/-! ## Match of the productions -/

section
variable {D : Dir} {S : Array Nat} {X : Ext}

theorem charNodes_nil (c a : Nat) : charNodes c a a = [] := by simp [charNodes]

theorem charNodes_cons {c a b : Nat} (h : a < b) :
    charNodes c a b = .node c a (a + 1) [] :: charNodes c (a + 1) b := by
  unfold charNodes
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ]; rfl

theorem char_rule : grammar.rules[D.charNt]? = some (.cls true nameRanges) := by
  cases D <;> decide +kernel

theorem mt_char_some {i c : Nat} (Γ : Env) (h : S[i]? = some c) (hc : NameChar c) :
    MatchT grammar S X (.ref D.charNt) i Γ (some (i + 1, Γ, [.node D.charNt i (i + 1) []])) := by
  have h1 := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := nameRanges) (i := i) (Γ := Γ)
  have h2 : MatchT grammar S X (.cls true nameRanges) i Γ (some (i + 1, Γ, [])) := by
    simpa [clsStep, h, (nameRanges_iff c).mpr hc] using h1
  exact mt_ref char_rule (by cases D <;> decide +kernel) h2

theorem mt_char_none {i : Nat} (Γ : Env) (h : ¬ ∃ c, S[i]? = some c ∧ NameChar c) :
    MatchT grammar S X (.ref D.charNt) i Γ none := by
  have h1 := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := nameRanges) (i := i) (Γ := Γ)
  have hs : clsStep S true nameRanges i = none := by
    unfold clsStep
    split
    · rename_i c hc
      have : inRanges c nameRanges = true := by
        cases hr : inRanges c nameRanges
        · exact absurd ⟨c, hc, (nameRanges_iff c).mp hr⟩ h
        · rfl
      simp [this]
    · rfl
  have h2 : MatchT grammar S X (.cls true nameRanges) i Γ none := by simpa [hs] using h1
  exact mt_ref char_rule (by cases D <;> decide +kernel) h2

theorem chars_star (D : Dir) (i : Nat) (Γ : Env) : ∃ n, Run NameChar S i n ∧
    MatchT grammar S X (.star (.ref D.charNt)) i Γ (some (n, Γ, charNodes D.charNt i n)) := by
  by_cases h : ∃ c, S[i]? = some c ∧ NameChar c
  · obtain ⟨c, hc, hn⟩ := h
    have hi : i < S.size := (Array.getElem?_eq_some_iff.mp hc).1
    obtain ⟨n, hr, hm⟩ := chars_star D (i + 1) Γ
    refine ⟨n, ⟨Nat.le_of_succ_le hr.1, fun k h1 h2 => ?_, hr.2.2⟩, ?_⟩
    · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · exact hr.2.1 k h3 h2
      · exact ⟨c, hc, hn⟩
    · rw [charNodes_cons (Nat.lt_of_succ_le hr.1)]
      simpa using MatchT.starStep (mt_char_some Γ hc hn) hm
  · refine ⟨i, ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩, ?_⟩
    rw [charNodes_nil]
    exact .starDone (mt_char_none Γ h)
termination_by S.size - i

theorem mt_chars {i n : Nat} (D : Dir) (Γ : Env) (h : Run NameChar S i n) :
    MatchT grammar S X (.star (.ref D.charNt)) i Γ (some (n, Γ, charNodes D.charNt i n)) := by
  obtain ⟨n', h', hm⟩ := chars_star (S := S) (X := X) D i Γ
  obtain rfl := h.unique h'
  exact hm

theorem name_run_exists (S : Array Nat) (i : Nat) : ∃ n, Run NameChar S i n :=
  let ⟨n, h, _⟩ := chars_star (S := S) (X := fun _ _ => none) .in_ i []
  ⟨n, h⟩

theorem mt_dirName {i n : Nat} (Γ : Env) (h : Run NameChar S i n) :
    MatchT grammar S X (.ref D.nameNt) i Γ
      (some (n, Γ, [.node D.nameNt i n (charNodes D.charNt i n)])) :=
  mt_ref (b := .star (.ref D.charNt)) (by cases D <;> decide +kernel) (by cases D <;> decide +kernel)
    (mt_chars D Γ h)

theorem mod_rule : grammar.rules[D.modNt]? =
    some (.seq (.lit [124] false) (.star (.ref D.charNt))) := by
  cases D <;> decide +kernel

theorem mt_bars {n m : Nat} {ms : List (Nat × Nat)} (Γ : Env) (h : Bars S n ms m) :
    MatchT grammar S X (.star (.ref D.modNt)) n Γ (some (m, Γ, ms.map (modNode D))) := by
  induction h with
  | done h =>
    exact .starDone (mt_ref mod_rule (by cases D <;> decide +kernel)
      (.seqFail (mt_lit_none Γ (litAt_head h))))
  | @bar n k m ms h1 h2 _ ih =>
    have h3 := mt_ref (n := D.modNt) mod_rule (by cases D <;> decide +kernel)
      (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (mt_chars D Γ h2))
    simpa [modNode] using MatchT.starStep h3 ih

theorem bars_exist (S : Array Nat) (n : Nat) : ∃ ms m, Bars S n ms m := by
  by_cases h : S[n]? = some 124
  · have hn : n < S.size := (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨k, hk⟩ := name_run_exists S (n + 1)
    have := hk.1
    obtain ⟨ms, m, hm⟩ := bars_exist S k
    exact ⟨_, m, .bar h hk hm⟩
  · exact ⟨[], n, .done h⟩
termination_by S.size - n

theorem ws_le {w v : Nat} (h : WsRun S (w + 1) v) (hw : S[w]? = some 61) : v ≤ S.size := by
  rcases Nat.lt_or_ge (w + 1) v with h' | h'
  · obtain ⟨c, hc, _⟩ := h.2.1 (v - 1) (by omega) (by omega)
    have := (Array.getElem?_eq_some_iff.mp hc).1; omega
  · have := (Array.getElem?_eq_some_iff.mp hw).1; omega

theorem valuePart_exists (m : Nat) (hX : ExtSound External.mayBeEmpty S X) (Γ : Env) :
    (∃ j vs, ValuePart S X Γ m j vs) ∨ ∃ w, WsRun S m w ∧ (S[w]? = some 34 ∨ S[w]? = some 39) := by
  obtain ⟨w, hw⟩ := ws_run_exists S m
  by_cases h1 : S[w]? = some 34
  · exact .inr ⟨w, hw, .inl h1⟩
  by_cases h2 : S[w]? = some 39
  · exact .inr ⟨w, hw, .inr h2⟩
  left
  by_cases h3 : S[w]? = some 61
  · obtain ⟨v, hv⟩ := ws_run_exists S (w + 1)
    obtain ⟨r, hr, _⟩ := Match.total grammar_wellFormed hX (n := NT.AttributeValue)
      (by decide +kernel) (ws_le hv h3) Γ
    obtain ⟨r', hr', _⟩ := hr.toMatchT
    match r', hr' with
    | none, hr' => exact ⟨m, [], .none rfl hw h1 h2 (fun _ v' hv' => hv.unique hv' ▸ hr')⟩
    | some (j, Γ', ts), hr' =>
      obtain ⟨cs, rfl⟩ := MatchT.ref_forest hr' hidden_value rfl
      have hΓ : Γ' = Γ := ref_env hr' rfl
      subst hΓ
      exact ⟨j, _, .value hw h3 hv hr'⟩
  · exact ⟨m, [], .none rfl hw h1 h2 (fun h => absurd h h3)⟩

/-- The value of the two productions. -/
def valueRule : Expr :=
  .choice (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))))
    (.not (.seq (.ref 0) quoteCls))

theorem value_rule : grammar.rules[D.valueNt]? = some valueRule := by cases D <;> decide +kernel

theorem mt_quote {w : Nat} (Γ : Env) : MatchT grammar S X quoteCls w Γ
    (if S[w]? = some 34 ∨ S[w]? = some 39 then some (w + 1, Γ, []) else none) := by
  have h := MatchT.cls (g := grammar) (S := S) (X := X) (neg := false)
    (rs := [(34, 34), (39, 39)]) (i := w) (Γ := Γ)
  unfold quoteCls
  refine cast ?_ h
  congr 1
  unfold clsStep
  cases hc : S[w]? with
  | none => simp
  | some c =>
    simp only [inRanges, List.any_cons, List.any_nil, Option.some.injEq]
    by_cases h1 : c = 34
    · subst h1; simp
    · by_cases h2 : c = 39
      · subst h2; simp
      · have h3 : (decide (34 ≤ c) && decide (c ≤ 34)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have h4 : (decide (39 ≤ c) && decide (c ≤ 39)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [h1, h2, h3, h4]

theorem mt_value {m j : Nat} {Γ : Env} {vs : Forest} (h : ValuePart S X Γ m j vs) :
    MatchT grammar S X (.ref D.valueNt) m Γ (some (j, Γ, [.node D.valueNt m j vs])) := by
  refine mt_ref value_rule (r := some (j, Γ, vs)) (by cases D <;> decide +kernel) ?_
  cases h with
  | @value w v cs h1 h2 h3 h4 =>
    refine .choiceOk ?_
    have h := MatchT.seqOk (mt_ws (X := X) Γ h1) (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h2))
      (.seqOk (mt_ws Γ h3) h4))
    simpa using h
  | @none w hj h1 h2 h3 h4 =>
    subst hj
    refine .choiceNext ?_ ?_
    · by_cases h5 : S[w]? = some 61
      · obtain ⟨v, hv⟩ := ws_run_exists S (w + 1)
        have h := MatchT.seqOk (mt_ws (X := X) Γ h1) (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h5))
          (.seqOk (mt_ws Γ hv) (h4 h5 v hv)))
        simpa using h
      · have h := MatchT.seqOk (mt_ws (X := X) Γ h1) (.seqFail (e₁ := .lit [61] false) (e₂ := .seq (.ref 0) (.ref 62))
          (mt_lit_none Γ (litAt_head h5)))
        simpa using h
    · have hq := mt_quote (S := S) (X := X) (w := w) Γ
      rw [ite_eq_right (by simp [h2, h3])] at hq
      have h := MatchT.not (MatchT.seqOk (mt_ws (X := X) Γ h1) hq)
      simpa using h

theorem mt_value_none {m w : Nat} (Γ : Env) (h1 : WsRun S m w) (h2 : S[w]? = some 34 ∨ S[w]? = some 39) :
    MatchT grammar S X (.ref D.valueNt) m Γ none := by
  refine mt_ref value_rule (r := none) (by cases D <;> decide +kernel) (.choiceNext ?_ ?_)
  · have h61 : S[w]? ≠ some 61 := by rcases h2 with h | h <;> simp [h]
    have h := MatchT.seqOk (mt_ws (X := X) Γ h1) (.seqFail (e₁ := .lit [61] false) (e₂ := .seq (.ref 0) (.ref 62))
      (mt_lit_none Γ (litAt_head h61)))
    simpa using h
  · have hq := mt_quote (S := S) (X := X) (w := w) Γ
    rw [ite_eq_left h2] at hq
    have h := MatchT.not (MatchT.seqOk (mt_ws (X := X) Γ h1) hq)
    simpa using h

/-! ## The directive -/

theorem litAt_split : ∀ (a b : List Nat) (i : Nat), litAt S false (a ++ b) i = true →
    litAt S false a i = true ∧ litAt S false b (i + a.length) = true
  | [], b, i, h => ⟨rfl, by simpa using h⟩
  | c :: a, b, i, h => by
    simp only [List.cons_append, litAt] at h ⊢
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true] at h ⊢
      have := litAt_split a b (i + 1) h.2
      exact ⟨⟨h.1, this.1⟩, by
        rw [show i + (c :: a).length = i + 1 + a.length by simp; omega]; exact this.2⟩
    · cases h

theorem litAt_append {a b : List Nat} : ∀ {i : Nat}, litAt S false a i = true →
    litAt S false b (i + a.length) = true → litAt S false (a ++ b) i = true := by
  induction a with
  | nil => intro i _ h; simpa using h
  | cons c a ih =>
    intro i h1 h2
    simp only [List.cons_append, litAt] at h1 ⊢
    split at h1
    · rename_i d hd
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2 (by rw [show i + 1 + a.length = i + (c :: a).length by simp; omega]; exact h2)⟩
    · cases h1

/-- The production of the directive after its first part. -/
def restRule (D : Dir) : Expr := .seq (.ref D.nameNt) (.seq (.star (.ref D.modNt)) (.ref D.valueNt))

theorem mt_rest {i n m : Nat} {ms : List (Nat × Nat)} (Γ : Env) (h1 : Run NameChar S i n)
    (h2 : Bars S n ms m) {r : Option (Nat × Env × Forest)}
    (h3 : MatchT grammar S X (.ref D.valueNt) m Γ r) :
    MatchT grammar S X (restRule D) i Γ (r.map fun p => (p.1, p.2.1,
      .node D.nameNt i n (charNodes D.charNt i n) :: (ms.map (modNode D) ++ p.2.2))) := by
  have := MatchT.seqOk (mt_dirName (D := D) (X := X) Γ h1) (.seqOk (mt_bars (D := D) Γ h2) h3)
  simpa [restRule, Option.map_map, Function.comp_def] using this

theorem animate_rule : grammar.rules[NT.AnimateDirective]? =
    some (.seq (.lit Dir.animate.cps false) (restRule .animate)) := by decide +kernel

theorem transition_rule {D : Dir} (h : D ≠ .animate) : grammar.rules[NT.TransitionDirective]? =
    some (.seq (.ref 97) (.seq (.lit [58] false) (restRule D))) := by
  cases D <;> first | exact absurd rfl h | decide +kernel

theorem mt_kind {i : Nat} (Γ : Env) (hD : D ≠ .animate) (h : litAt S false D.cps i = true) :
    MatchT grammar S X (.ref 97) i Γ (some (i + D.len - 1, Γ, kindNodes D i)) ∧
      S[i + D.len - 1]? = some 58 := by
  have hs : ∀ a, D.cps = a ++ [58] → litAt S false a i = true ∧ S[i + a.length]? = some 58 := by
    intro a ha
    rw [ha] at h
    have := litAt_split a [58] i h
    exact ⟨this.1, litAt_one.mp this.2⟩
  cases D with
  | animate => exact absurd rfl hD
  | transition =>
    obtain ⟨h1, h2⟩ := hs [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] rfl
    exact ⟨mt_ref (b := rule97) (by decide +kernel) (by decide +kernel) (.choiceOk (mt_lit_some Γ h1)), h2⟩
  | in_ =>
    obtain ⟨h1, h2⟩ := hs [105, 110] rfl
    have h0 : S[i]? ≠ some 116 := by
      rw [litAt_one.mp (litAt_split [105] _ i h).1]; simp
    exact ⟨mt_ref (b := rule97) (by decide +kernel) (by decide +kernel)
      (.choiceNext (mt_lit_none Γ (litAt_head h0)) (.choiceOk (mt_lit_some Γ h1))), h2⟩
  | out =>
    obtain ⟨h1, h2⟩ := hs [111, 117, 116] rfl
    have h0 := litAt_one.mp (litAt_split [111] _ i h).1
    exact ⟨mt_ref (b := rule97) (by decide +kernel) (by decide +kernel)
      (.choiceNext (mt_lit_none Γ (litAt_head (by simp [h0])))
        (.choiceNext (mt_lit_none Γ (litAt_head (by simp [h0]))) (mt_lit_some Γ h1))), h2⟩

theorem len_pos (D : Dir) : 0 < D.len := by cases D <;> decide

/-- The node of the directive, for any result of its value. -/
theorem mt_dir_of {i n m : Nat} {ms : List (Nat × Nat)} (Γ : Env) (h0 : litAt S false D.cps i = true)
    (h1 : Run NameChar S (i + D.len) n) (h2 : Bars S n ms m) {r : Option (Nat × Env × Forest)}
    (h3 : MatchT grammar S X (.ref D.valueNt) m Γ r) :
    MatchT grammar S X (.ref D.nt) i Γ (r.map fun p => (p.1, Γ, [.node D.nt i p.1 (kindNodes D i ++
      (.node D.nameNt (i + D.len) n (charNodes D.charNt (i + D.len) n) ::
        (ms.map (modNode D) ++ p.2.2)))])) := by
  have h4 := mt_rest Γ h1 h2 h3
  by_cases hD : D = .animate
  · subst hD
    have := mt_ref (n := Dir.animate.nt) animate_rule (by decide +kernel)
      (.seqOk (mt_lit_some (X := X) Γ h0) h4)
    simpa [Option.map_map, Function.comp_def, kindNodes] using this
  · obtain ⟨hk, hc⟩ := mt_kind (X := X) Γ hD h0
    have hl := len_pos D
    have h5 := mt_lit_some (X := X) Γ (litAt_one.mpr hc)
    rw [show i + D.len - 1 + [58].length = i + D.len by simp; omega] at h5
    have hn : D.nt = NT.TransitionDirective := by cases D <;> first | exact absurd rfl hD | rfl
    have := mt_ref (n := D.nt) (by rw [hn]; exact transition_rule hD) (by rw [hn]; decide +kernel)
      (.seqOk hk (.seqOk h5 h4))
    simpa [Option.map_map, Function.comp_def] using this

/-- **Match succeeds on every text of the production** (transition.syntax, animate.syntax), with
    any white space before and after `=`. -/
theorem mt_dir {i n m j : Nat} {ms : List (Nat × Nat)} {Γ : Env} {vs : Forest}
    (h : DirText D S X Γ i n ms m j vs) :
    MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, [.node D.nt i j (childNodes D i n ms m j vs)])) :=
  mt_dir_of Γ h.prefixed h.name h.modifiers (mt_value h.value)

/-- A match of `TransitionDirective` begins with `transition:`, `in:` or `out:`, and one of
    `AnimateDirective` with `animate:`. -/
theorem prefixed_of {i j : Nat} {Γ Γ' : Env} {ts : Forest} {k : Nat}
    (hk : k = NT.TransitionDirective ∨ k = NT.AnimateDirective)
    (h : MatchT grammar S X (.ref k) i Γ (some (j, Γ', ts))) :
    ∃ D : Dir, D.nt = k ∧ litAt S false D.cps i = true := by
  apply Classical.byContradiction
  intro hno
  have hD : ∀ D : Dir, D.nt = k → litAt S false D.cps i = false := fun D hD => by
    cases hl : litAt S false D.cps i with
    | false => rfl
    | true => exact absurd ⟨D, hD, hl⟩ hno
  suffices h0 : MatchT grammar S X (.ref k) i Γ none by cases h0.det h
  rcases hk with rfl | rfl
  · -- one of the kinds, then no `:`
    have key : ∀ (a : List Nat), litAt S false a i = true → litAt S false (a ++ [58]) i = false →
        S[i + a.length]? ≠ some 58 := by
      intro a h1 h2 h3
      rw [litAt_append h1 (litAt_one.mpr h3)] at h2; cases h2
    have h1 := hD .transition rfl
    have h2 := hD .in_ rfl
    have h3 := hD .out rfl
    have fin : ∀ {q : Nat} {ts}, MatchT grammar S X (.ref 97) i Γ (some (q, Γ, ts)) → S[q]? ≠ some 58 →
        MatchT grammar S X (.ref NT.TransitionDirective) i Γ none := by
      intro q ts h4 h5
      have := mt_ref (n := NT.TransitionDirective) (transition_rule (D := .in_) (by decide)) (by decide +kernel)
        (.seqOk h4 (.seqFail (mt_lit_none Γ (litAt_head h5))))
      simpa using this
    by_cases k1 : litAt S false [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] i = true
    · exact fin (mt_ref (b := rule97) (by decide +kernel) (by decide +kernel)
        (.choiceOk (mt_lit_some Γ k1))) (key _ k1 h1)
    have k1 : litAt S false [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] i = false := by simpa using k1
    by_cases k2 : litAt S false [105, 110] i = true
    · exact fin (mt_ref (b := rule97) (by decide +kernel) (by decide +kernel)
        (.choiceNext (mt_lit_none Γ k1) (.choiceOk (mt_lit_some Γ k2)))) (key _ k2 h2)
    have k2 : litAt S false [105, 110] i = false := by simpa using k2
    by_cases k3 : litAt S false [111, 117, 116] i = true
    · exact fin (mt_ref (b := rule97) (by decide +kernel) (by decide +kernel)
        (.choiceNext (mt_lit_none Γ k1) (.choiceNext (mt_lit_none Γ k2) (mt_lit_some Γ k3)))) (key _ k3 h3)
    have k3 : litAt S false [111, 117, 116] i = false := by simpa using k3
    have h97 : MatchT grammar S X (.ref 97) i Γ none :=
      mt_ref (b := rule97) (r := none) (by decide +kernel) (by decide +kernel)
        (.choiceNext (mt_lit_none Γ k1) (.choiceNext (mt_lit_none Γ k2) (mt_lit_none Γ k3)))
    exact mt_ref (r := none) (transition_rule (D := .in_) (by decide)) (by decide +kernel) (.seqFail h97)
  · exact mt_ref (r := none) animate_rule (by decide +kernel) (.seqFail (mt_lit_none Γ (hD .animate rfl)))

/-- **Every match of the productions has that shape** (sec-transition-directive-syntax,
    sec-animate-directive-syntax): a match of `TransitionDirective` or `AnimateDirective` is the
    text of one of the four directives, with its longest name, its modifiers and its value, and its
    parse tree is `childNodes`. -/
theorem dir_shape (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest} {k : Nat}
    (hk : k = NT.TransitionDirective ∨ k = NT.AnimateDirective)
    (h : MatchT grammar S X (.ref k) i Γ (some (j, Γ', ts))) :
    ∃ D n ms m vs, D.nt = k ∧ DirText D S X Γ i n ms m j vs ∧ Γ' = Γ ∧
      ts = [.node D.nt i j (childNodes D i n ms m j vs)] := by
  obtain ⟨D, rfl, hp⟩ := prefixed_of hk h
  obtain ⟨n, hn⟩ := name_run_exists S (i + D.len)
  obtain ⟨ms, m, hm⟩ := bars_exist S n
  rcases valuePart_exists m hX Γ with ⟨j', vs, hv⟩ | ⟨w, hw, hq⟩
  · have hb : DirText D S X Γ i n ms m j' vs := ⟨hp, hn, hm, hv⟩
    have := (mt_dir hb).det h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨D, n, ms, m, vs, rfl, hb, rfl, rfl⟩
  · have := (mt_dir_of Γ hp hn hm (mt_value_none (X := X) Γ hw hq)).det h
    cases this

/-! ## From the directive to the item of the start tag -/

/-- The path of nodes from a `StartTagItem` to its directive. -/
def itemNode (D : Dir) (i j : Nat) (cs : Forest) : PNode :=
  .node NT.StartTagItem i j [.node NT.Directive i j [.node D.nt i j cs]]

/-- **A start tag item that begins with a transition or animate directive is that directive**
    (transition.syntax, animate.syntax, sec-attributes-syntax, sec-directives): no earlier
    alternative of `StartTagItem` or of `Directive` matches there. -/
theorem mt_item {i j : Nat} {Γ : Env} {cs : Forest} (hp : litAt S false D.cps i = true)
    (h : MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, [.node D.nt i j cs]))) :
    MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [itemNode D i j cs])) := by
  have hag : Agrees { cps := D.cps, ends := false, ext := fun _ _ => none } S X i :=
    ⟨agrees_lit hp, fun _ _ _ h => by cases h⟩
  have f : ∀ e : Expr, known grammar { cps := D.cps, ends := false, ext := fun _ _ => none } 40 e 0 =
      some none → MatchT grammar S X e i Γ none := fun e he => fails (o := 0) hag he Γ
  have h94 : MatchT grammar S X (.ref NT.Directive) i Γ
      (some (j, Γ, [.node NT.Directive i j [.node D.nt i j cs]])) := by
    cases D with
    | animate =>
      exact mt_ref (b := rule94) (by decide +kernel) (by decide +kernel)
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceOk h)))))))
    | _ =>
      exact mt_ref (b := rule94) (by decide +kernel) (by decide +kernel)
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceNext (f _ (by decide +kernel)) (.choiceOk h))))))
  have := mt_ref (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel)
    (.choiceNext (f _ (by cases D <;> decide +kernel)) (.choiceNext (f _ (by cases D <;> decide +kernel))
      (.choiceNext (f _ (by cases D <;> decide +kernel)) (.choiceOk h94))))
  simpa [itemNode] using this
end

/-! ## The directive of the abstract syntax -/

/-- The directive that the clause describes for `DirText` (sec-transition-directive-syntax,
    sec-animate-directive-syntax): its kind, its name, its modifiers in source order, and its
    value. Without a name, the span of the name is that of the keyword and its `:`. -/
def directiveOf (D : Dir) (C : Build.Ctx) (i n : Nat) (ms : List (Nat × Nat)) (j : Nat)
    (value : Option AttrValue) : Directive :=
  { kind := D.kind, name := C.str (i + D.len) n, modifiers := ms.map fun r => C.str r.1 r.2, value,
    nameSpan := if i + D.len < n then ⟨i + D.len, n⟩ else ⟨i, i + D.len⟩, span := ⟨i, j⟩ }

theorem picks_val (ls : List Label) : ∀ cs : Forest,
    (picks ls cs).map (·.1) = cs.filter (fun c => ls.contains c.label)
  | [] => rfl
  | c :: cs => by
    have ih := picks_val ls cs
    have hr : (((picks ls cs).map fun r => (⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩ :
        {d : PNode // d ∈ c :: cs ∧ ls.contains d.label = true})).map (·.1)) =
        cs.filter (fun c => ls.contains c.label) := by
      rw [← ih, List.map_map]; rfl
    unfold picks
    by_cases h : ls.contains c.label = true
    · rw [List.filter_cons_of_pos (p := fun c : PNode => ls.contains c.label) h]
      simp only [dite_eq_left h, List.map_cons, hr]
    · rw [List.filter_cons_of_neg (p := fun c : PNode => ls.contains c.label) h]
      simp only [dite_eq_right h, hr]

theorem pick?_find (ls : List Label) : ∀ (cs : Forest) (c : PNode),
    cs.find? (fun c => ls.contains c.label) = some c → ∃ h, pick? ls cs = some ⟨c, h⟩
  | [], _, h => by cases h
  | d :: cs, c, h => by
    unfold pick?
    by_cases hd : ls.contains d.label = true
    · rw [List.find?_cons_of_pos (p := fun c : PNode => ls.contains c.label) hd] at h
      cases h
      exact ⟨⟨List.mem_cons_self, hd⟩, by rw [dite_eq_left hd]⟩
    · rw [List.find?_cons_of_neg (p := fun c : PNode => ls.contains c.label) hd] at h
      obtain ⟨h1, h2⟩ := pick?_find ls cs c h
      exact ⟨⟨List.mem_cons_of_mem _ h1.1, h1.2⟩, by rw [dite_eq_right hd, h2]; rfl⟩

theorem valueOf_eq (C : Build.Ctx) {Γ : Env} {X : Ext} {m j : Nat} {vs : Forest}
    (h : ValuePart C.S X Γ m j vs) (h1 : ∀ c ∈ vs, Ok c) : optValue C vs h1 = valueOf C vs h1 := by
  cases h with
  | value => rfl
  | none => rfl

/-- The construction of a directive with the children of `childNodes`. -/
theorem directive_eq {D : Dir} (C : Build.Ctx) {i n m j : Nat} {ms : List (Nat × Nat)} {vs : Forest}
    (hp : litAt C.S false D.cps i = true) (hms : ∀ r ∈ ms, 0 < r.1)
    (h : Ok (.node D.nt i j (childNodes D i n ms m j vs))) (hv : ∀ c ∈ vs, Ok c) :
    directive C (.node D.nt i j (childNodes D i n ms m j vs)) h =
      some (directiveOf D C i n ms j (optValue C vs hv)) := by
  have hcs : ∀ (k : Nat) (l : Forest), (∀ r, ¬ [Label.nt k].contains (modNode D r).label = true) →
      (ms.map (modNode D) ++ l).find? (fun c => [Label.nt k].contains c.label) =
        l.find? (fun c => [Label.nt k].contains c.label) := by
    intro k l hk
    rw [List.find?_append, List.find?_eq_none.mpr (by
      intro c hc; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; exact hk r)]
    rfl
  have hname : ∃ h', pick? [.nt D.nameNt] (childNodes D i n ms m j vs) =
      some ⟨.node D.nameNt (i + D.len) n (charNodes D.charNt (i + D.len) n), h'⟩ :=
    pick?_find _ _ _ (by cases D <;> rfl)
  have hval : ∃ h', pick? [.nt D.valueNt] (childNodes D i n ms m j vs) =
      some ⟨.node D.valueNt m j vs, h'⟩ := by
    refine pick?_find _ _ _ ?_
    have h1 : (childNodes D i n ms m j vs).find? (fun c => [Label.nt D.valueNt].contains c.label) =
        (ms.map (modNode D) ++ [PNode.node D.valueNt m j vs]).find?
          (fun c => [Label.nt D.valueNt].contains c.label) := by cases D <;> rfl
    rw [h1, hcs _ _ (by intro r; cases D <;> exact Bool.false_ne_true)]
    cases D <;> rfl
  have hmod : (picks [.nt D.modNt] (childNodes D i n ms m j vs)).map
      (fun c => C.str (c.1.start + 1) c.1.stop) = ms.map fun r => C.str r.1 r.2 := by
    have h1 : (childNodes D i n ms m j vs).filter (fun c => [Label.nt D.modNt].contains c.label) =
        ms.map (modNode D) := by
      have h2 : (childNodes D i n ms m j vs).filter (fun c => [Label.nt D.modNt].contains c.label) =
          (ms.map (modNode D) ++ [PNode.node D.valueNt m j vs]).filter
            (fun c => [Label.nt D.modNt].contains c.label) := by cases D <;> rfl
      rw [h2, List.filter_append, List.filter_eq_self.mpr (by
        intro c hc; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; cases D <;> rfl)]
      have h3 : ([.node D.valueNt m j vs] : Forest).filter
          (fun c => [Label.nt D.modNt].contains c.label) = [] := by cases D <;> rfl
      rw [h3, List.append_nil]
    have h2 : (picks [.nt D.modNt] (childNodes D i n ms m j vs)).map
        (fun c => C.str (c.1.start + 1) c.1.stop) =
        ((picks [.nt D.modNt] (childNodes D i n ms m j vs)).map (·.1)).map
          (fun c => C.str (c.start + 1) c.stop) := by rw [List.map_map]; rfl
    rw [h2, picks_val, h1, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have := hms r hr
    simp only [Function.comp, modNode, PNode.start, PNode.stop]
    rw [Nat.sub_add_cancel this]
  obtain ⟨h1, hname⟩ := hname
  obtain ⟨h2, hval⟩ := hval
  have hkind : D ≠ .animate → (if C.startsWith i "transition" then DirectiveKind.transition
      else if C.startsWith i "in" then .in_ else .out) = D.kind := by
    intro hD
    have hs : ∀ s a b, stringToCps s = a → D.cps = a ++ b → C.startsWith i s = true := by
      intro s a b hs hab
      unfold Ctx.startsWith
      rw [hs]; rw [hab] at hp; exact (litAt_split a b i hp).1
    have hn : ∀ s c a d b, stringToCps s = c :: a → D.cps = d :: b → d ≠ c → C.startsWith i s = false := by
      intro s c a d b hs hd hne
      unfold Ctx.startsWith
      rw [hs]
      refine litAt_head ?_
      rw [hd] at hp
      rw [litAt_one.mp (litAt_split [d] b i hp).1]
      simpa using hne
    have ht : stringToCps "transition" = [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] := by
      decide +kernel
    have hi : stringToCps "in" = [105, 110] := by decide +kernel
    cases D with
    | animate => exact absurd rfl hD
    | transition => rw [hs "transition" _ [58] ht rfl]; rfl
    | in_ => rw [hn "transition" 116 _ 105 _ ht rfl (by decide), hs "in" _ [58] hi rfl]; rfl
    | out =>
      rw [hn "transition" 116 _ 111 _ ht rfl (by decide), hn "in" 105 _ 111 _ hi rfl (by decide)]; rfl
  have fin : ∀ kind : DirectiveKind, kind = D.kind →
      ({ kind,
         name := ((pick? [.nt D.nameNt] (childNodes D i n ms m j vs)).map (C.textOf ·.1)).getD "",
         modifiers := (picks [.nt D.modNt] (childNodes D i n ms m j vs)).map
            (fun c => C.str (c.1.start + 1) c.1.stop),
         value := (pick? [.nt D.valueNt] (childNodes D i n ms m j vs)).bind fun v =>
            optValue C v.1.children (fun c hm => by
              have hv := child_ok h v.2.1
              match hv' : v.1, hv with
              | .node _ _ _ vcs, hv => exact child_ok hv (by simpa [hv', PNode.children] using hm)
              | .ext _ _ _, _ => simp [hv', PNode.children] at hm),
         nameSpan := ((pick? [.nt D.nameNt] (childNodes D i n ms m j vs)).map (nameSpanOf i ·.1)).getD ⟨i, i⟩,
         span := ⟨i, j⟩ } : Directive) = directiveOf D C i n ms j (optValue C vs hv) := by
    rintro _ rfl
    rw [hmod, hname, hval]
    rfl
  cases D with
  | animate => exact congrArg some (fin _ rfl)
  | transition => exact congrArg some (fin _ (hkind (by decide)))
  | in_ => exact congrArg some (fin _ (hkind (by decide)))
  | out => exact congrArg some (fin _ (hkind (by decide)))

theorem bars_pos {S : Array Nat} {n m : Nat} {ms : List (Nat × Nat)} (h : Bars S n ms m) :
    ∀ r ∈ ms, 0 < r.1 := by
  induction h with
  | done => intro r hr; cases hr
  | bar _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.succ_pos _
    · exact ih r hr

/-- **The item of the abstract syntax is the directive of the clause**. -/
theorem attrItem_dir {D : Dir} {C : Build.Ctx} {X : Ext} {Γ : Env} {i n m j : Nat}
    {ms : List (Nat × Nat)} {vs : Forest} (hb : DirText D C.S X Γ i n ms m j vs)
    (h : Ok (itemNode D i j (childNodes D i n ms m j vs))) (hv : ∀ c ∈ vs, Ok c) :
    attrItem C (itemNode D i j (childNodes D i n ms m j vs)) h =
      some (.directive (directiveOf D C i n ms j (valueOf C vs hv))) := by
  have h1 := child_ok (child_ok h List.mem_cons_self) List.mem_cons_self
  have h2 : attrItem C (itemNode D i j (childNodes D i n ms m j vs)) h =
      (directive C (.node D.nt i j (childNodes D i n ms m j vs)) h1).map .directive := by
    cases D <;> rfl
  rw [h2, directive_eq C hb.prefixed (bars_pos hb.modifiers) h1 hv, valueOf_eq C hb.value]
  rfl

/-! ## The requirements on the syntax -/

/-- **transition.syntax, animate.syntax**: every directive that `TransitionDirective` or
    `AnimateDirective` matches is accepted as an item of its start tag. For every source text, all
    answers of the external nonterminals, every position and environment: if the production matches
    `S[i, j)`, then the text is one of the four directives (`DirText`), `StartTagItem` matches
    `S[i, j)`, and the item of the abstract syntax is the directive with the kind, the name, the
    modifiers in source order and the value of the text (`directiveOf`). The early errors are
    decided on that directive afterwards (`SvelteStatic.check`). -/
theorem dir_accepted (C : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X)
    {k i j : Nat} (hk : k = NT.TransitionDirective ∨ k = NT.AnimateDirective)
    {Γ Γ' : Env} (hm : Match grammar C.S X (.ref k) i Γ (some (j, Γ'))) :
    ∃ D n ms m vs, D.nt = k ∧ DirText D C.S X Γ i n ms m j vs ∧
      ∃ t, MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t])) ∧
        ∃ (h : Ok t) (hv : ∀ c ∈ vs, Ok c),
          attrItem C t h = some (.directive (directiveOf D C i n ms j (valueOf C vs hv))) := by
  obtain ⟨r, hr, hs⟩ := hm.toMatchT
  match r, hs with
  | some (a, b, ts), hs =>
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨D, n, ms, m, vs, rfl, hb, rfl, rfl⟩ := dir_shape hX hk hr
    have hi := mt_item hb.prefixed hr
    have hok : Ok (itemNode D i a (childNodes D i n ms m a vs)) :=
      completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self
    have hval : Ok (.node D.valueNt m a vs) :=
      child_ok (completeL_mem (MatchT.complete reqs_sound hr rfl) _ List.mem_cons_self)
        (by simp [childNodes])
    have hv : ∀ c ∈ vs, Ok c := fun c hc => child_ok hval hc
    exact ⟨D, n, ms, m, vs, rfl, hb, _, hi, hok, hv, attrItem_dir hb hok hv⟩

/-- A text of the production is an item of the start tag, with the directive of the clause. -/
theorem itemAt_of {D : Dir} {C : Build.Ctx} {X : Ext} {i n m j : Nat} {ms : List (Nat × Nat)}
    {vs : Forest} (hb : ∀ Γ, DirText D C.S X Γ i n ms m j vs) {v : Option AttrValue}
    (hv : ∀ h : ∀ c ∈ vs, Ok c, valueOf C vs h = v) :
    ItemAt C X i j (.directive (directiveOf D C i n ms j v)) := by
  have hr := mt_dir (hb [])
  have hi := mt_item (hb []).prefixed hr
  have hok : Ok (itemNode D i j (childNodes D i n ms m j vs)) :=
    completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self
  have hval : Ok (.node D.valueNt m j vs) :=
    child_ok (completeL_mem (MatchT.complete reqs_sound hr rfl) _ List.mem_cons_self)
      (by simp [childNodes])
  have ho : ∀ c ∈ vs, Ok c := fun c hc => child_ok hval hc
  exact ⟨_, fun Γ => mt_item (hb Γ).prefixed (mt_dir (hb Γ)), hok, by
    rw [attrItem_dir (hb []) hok ho, hv ho]⟩

/-- The start of a transition or animate directive at `i`: `transition:`, `in:`, `out:` or
    `animate:`, the name `S[i + D.len, n)`, and the modifiers `ms` up to `m`. -/
structure Head (D : Dir) (S : Array Nat) (i n : Nat) (ms : List (Nat × Nat)) (m : Nat) : Prop where
  prefixed : litAt S false D.cps i = true
  name : Run NameChar S (i + D.len) n
  modifiers : Bars S n ms m

/-- **transition.syntax, animate.syntax, an expression in braces**: `in:name|m = { e }`, with any
    white space (also none) before `=`, after `=`, after `{` and before `}`, is the directive with
    the expression value `e`, for every name, all modifiers and every expression `S[a, b)` that
    `@Expression` matches. -/
theorem item_unquoted {D : Dir} {C : Build.Ctx} {X : Ext} {i n m w v a b p : Nat}
    {ms : List (Nat × Nat)} (hh : Head D C.S i n ms m) (hs : WsRun C.S m w)
    (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v) (hb : Braced C.S X v a b p)
    (hp : ValueEnd C.S p) :
    ItemAt C X i p (.directive (directiveOf D C i n ms p
      (some (.expression (exprOf C a b) false ⟨v, p⟩)))) :=
  itemAt_of (fun Γ => ⟨hh.1, hh.2, hh.3, .value hs he hw (value_unquoted Γ hb hp)⟩)
    (fun _ => congrArg some (attrValue_unquoted C hb.opened _))

/-- **transition.syntax, animate.syntax, the quoted form**: `in:name|m = "{ e }"` and
    `in:name|m = '{ e }'` are the directive with a quoted value whose only chunk is the expression
    `e`. -/
theorem item_quoted {D : Dir} {C : Build.Ctx} {X : Ext} {q : Quote} (hq : q ≠ .unquoted)
    {i n m w v a b p : Nat} {ms : List (Nat × Nat)} (hh : Head D C.S i n ms m) (hs : WsRun C.S m w)
    (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v)
    (ho : C.S[v]? = some (quoteCp q)) (hb : Braced C.S X (v + 1) a b p)
    (hc : C.S[p]? = some (quoteCp q)) :
    ItemAt C X i (p + 1) (.directive (directiveOf D C i n ms (p + 1)
      (some (.chunks q [.expression (exprOf C a b) ⟨v + 1, p⟩])))) :=
  itemAt_of (fun Γ => ⟨hh.1, hh.2, hh.3, .value hs he hw (value_quoted Γ ho hb hc)⟩)
    (fun _ => congrArg some (attrValue_quoted C hq ho _))

/-- **transition.syntax, animate.syntax, the form without a value**: `in:name|m`, when after any
    white space neither `=` nor a quote follows, is the directive without a value; it ends at the
    name or the last modifier. -/
theorem item_none {D : Dir} {C : Build.Ctx} {X : Ext} {i n m w : Nat} {ms : List (Nat × Nat)}
    (hh : Head D C.S i n ms m) (hs : WsRun C.S m w)
    (h1 : C.S[w]? ≠ some 61) (h2 : C.S[w]? ≠ some 34) (h3 : C.S[w]? ≠ some 39) :
    ItemAt C X i m (.directive (directiveOf D C i n ms m none)) :=
  itemAt_of (vs := []) (fun _ => ⟨hh.1, hh.2, hh.3, .none rfl hs h2 h3 (fun h => absurd h h1)⟩)
    (fun _ => rfl)

/-- What the static and the runtime semantics read of a transition or animate directive: its kind,
    its name, its modifiers, and the text of its parameters expression
    (sec-transition-directive-syntax). -/
def meaning (d : Directive) : DirectiveKind × String × List String × Option String :=
  (d.kind, d.name, d.modifiers, (expressionOf d).map (·.text))

/-- **transition.syntax, animate.syntax, "white space is allowed around `=`, and the value may be
    quoted when it consists of a single expression chunk"**: take a directive with a value `"{ e }"`
    or `'{ e }'` in a source text and one with a value `{ e }` in a source text, each with any white
    space around its `=` and inside its braces, with the same name, modifiers and expression text.
    Both are items of their start tags, and they have the same meaning, with the parameters
    expression `e`. -/
theorem forms_agree (D : Dir) {C C' : Build.Ctx} {X X' : Ext} {q : Quote} (hq : q ≠ .unquoted)
    {i n m w v a b p i' n' m' w' v' a' b' p' : Nat} {ms ms' : List (Nat × Nat)}
    (hh : Head D C.S i n ms m) (hs : WsRun C.S m w) (he : C.S[w]? = some 61)
    (hw : WsRun C.S (w + 1) v) (ho : C.S[v]? = some (quoteCp q)) (hb : Braced C.S X (v + 1) a b p)
    (hc : C.S[p]? = some (quoteCp q))
    (hh' : Head D C'.S i' n' ms' m') (hs' : WsRun C'.S m' w') (he' : C'.S[w']? = some 61)
    (hw' : WsRun C'.S (w' + 1) v') (hb' : Braced C'.S X' v' a' b' p') (hp' : ValueEnd C'.S p')
    (hname : C.str (i + D.len) n = C'.str (i' + D.len) n')
    (hmods : (ms.map fun r => C.str r.1 r.2) = ms'.map fun r => C'.str r.1 r.2)
    (hx : (exprOf C a b).text = (exprOf C' a' b').text) :
    ∃ d d', ItemAt C X i (p + 1) (.directive d) ∧ ItemAt C' X' i' p' (.directive d') ∧
      meaning d = meaning d' ∧ expressionOf d = some (exprOf C a b) ∧
      meaning d = (D.kind, C.str (i + D.len) n, ms.map (fun r => C.str r.1 r.2),
        some (exprOf C a b).text) := by
  refine ⟨_, _, item_quoted hq hh hs he hw ho hb hc, item_unquoted hh' hs' he' hw' hb' hp', ?_, rfl, rfl⟩
  change (D.kind, C.str (i + D.len) n, ms.map (fun r => C.str r.1 r.2), some (exprOf C a b).text) =
    (D.kind, C'.str (i' + D.len) n', ms'.map (fun r => C'.str r.1 r.2), some (exprOf C' a' b').text)
  rw [hname, hmods, hx]

end SvelteSyntax.Pkg13Transitions02
