/-
  Annex D.4 (SvelteSyntax), work package 11-bindings-01: Match of `BindDirective` and the
  directive of the abstract syntax that the construction gives for it
  (sec-bind-directive-syntax).

  `Run`, `NameChar` and `DirectiveText` state the shape of a bind directive in the words of the
  clause, without reference to the generated grammar: the directive text is the longest run of
  name code points after `bind:`, white space may follow it and may follow `=`, and the directive
  value is what `AttributeValue` matches there. `bind_iff` characterizes every result of Match on
  `BindDirective`, at every position of every source text, for all answers of the external
  nonterminals; `item_of_bind` carries a match to `StartTagItem` and to the item of the abstract
  syntax. The forms of the value (`{e}`, `"{e}"`, `'{e}'`) are `value_unquoted` and
  `value_quoted`, with any white space inside the braces.
  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg00Front01
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Pkg11Bindings01

open SvelteSyntax SvelteCore Generated Build Pkg00Front01

/-! ## The text of a bind directive -/

/-- `S[i, j)` is the longest run of code points with the property `P` from `i`. -/
def Run (P : Nat → Prop) (S : Array Nat) (i j : Nat) : Prop :=
  i ≤ j ∧ (∀ k, i ≤ k → k < j → ∃ c, S[k]? = some c ∧ P c) ∧ ¬ ∃ c, S[j]? = some c ∧ P c

/-- A code point of an `AttributeName` (sec-attributes-syntax): not white space, `/`, `>`, `"`,
    `'` or `=`. -/
def NameChar (c : Nat) : Prop :=
  ¬ WhiteSpace c ∧ c ≠ 47 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 61

/-- The code points of `bind:`. -/
def bindCps : List Nat := [98, 105, 110, 100, 58]

theorem bindCps_eq : bindCps = stringToCps "bind:" := by decide +kernel

/-- The class of `AttributeName`, from the generated production (sec-attributes-syntax). -/
def nameRanges : List (Nat × Nat) :=
  match rule60 with
  | .plus (.cls true rs) => rs
  | _ => []

/-- The class of the generated grammar is `NameChar`, for every code point. -/
theorem nameRanges_iff (c : Nat) : inRanges c nameRanges = false ↔ NameChar c := by
  have hw := inRanges_iff c
  have h : inRanges c nameRanges = (inRanges c wsRanges || (c == 47 || c == 62 || c == 34 || c == 39 || c == 61)) := by
    rw [Bool.eq_iff_iff]
    simp only [inRanges, nameRanges, wsRanges, rule60, rule0, List.any_cons, List.any_nil,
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

theorem Run.unique {P : Nat → Prop} {S : Array Nat} {i j j' : Nat} (h : Run P S i j)
    (h' : Run P S i j') : j = j' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd (h'.2.1 j h.1 hlt) h.2.2
  · exact heq
  · exact absurd (h.2.1 j' h'.1 hgt) h'.2.2

/-- White space runs are the runs of `WhiteSpace` (sec-white-space). -/
theorem wsRun_iff {S : Array Nat} {i j : Nat} : WsRun S i j ↔ Run WhiteSpace S i j := Iff.rfl

/-- What the directive value is (sec-bind-directive-syntax): the optional second half of
    `BindDirective`, from the position `w` where the white space after the directive text ends. -/
inductive ValuePart (S : Array Nat) (X : Ext) (Γ : Env) (w j : Nat) : Forest → Prop
  /-- `=`, optional white space, and an `AttributeValue` on `S[v, j)`. -/
  | value {v : Nat} {cs : Forest} : S[w]? = some 61 → WsRun S (w + 1) v →
      MatchT grammar S X (.ref NT.AttributeValue) v Γ
        (some (j, Γ, [.node NT.AttributeValue v j cs])) →
      ValuePart S X Γ w j [.node NT.AttributeValue v j cs]
  /-- No value: no `=` with an `AttributeValue`, and no quote. -/
  | none : j = w → S[w]? ≠ some 34 → S[w]? ≠ some 39 →
      (S[w]? = some 61 → ∀ v, WsRun S (w + 1) v →
        MatchT grammar S X (.ref NT.AttributeValue) v Γ none) →
      ValuePart S X Γ w j []

/-- `S[i, j)` is a bind directive (sec-bind-directive-syntax): `bind:`, the **directive text**
    `S[i + 5, n)`, optional white space up to `w`, and the optional directive value. -/
structure BindText (S : Array Nat) (X : Ext) (Γ : Env) (i n w j : Nat) (vs : Forest) : Prop where
  prefixed : litAt S false bindCps i = true
  text : Run NameChar S (i + 5) n
  space : WsRun S n w
  value : ValuePart S X Γ w j vs

/-- The `AttributeName` child of the node of a bind directive: the directive text, when it is not
    empty. -/
def nameForest (i n : Nat) : Forest :=
  if i + 5 < n then [.node NT.AttributeName (i + 5) n []] else []

section
variable {S : Array Nat} {X : Ext}

theorem litAt_at {i : Nat} (h : litAt S false bindCps i = true) :
    S[i]? = some 98 ∧ S[i + 1]? = some 105 ∧ S[i + 2]? = some 110 ∧ S[i + 3]? = some 100 ∧
      S[i + 4]? = some 58 := by
  unfold bindCps litAt at h
  have step : ∀ {c : Nat} {cs : List Nat} {k : Nat}, litAt S false (c :: cs) k = true →
      S[k]? = some c ∧ litAt S false cs (k + 1) = true := by
    intro c cs k hk
    unfold litAt at hk
    split at hk
    · rename_i d hd
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
      exact ⟨by rw [hd, hk.1], hk.2⟩
    · cases hk
  have h0 := step (c := 98) (cs := [105, 110, 100, 58]) (k := i) (by unfold litAt; exact h)
  have h1 := step h0.2
  have h2 := step h1.2
  have h3 := step h2.2
  have h4 := step h3.2
  exact ⟨h0.1, h1.1, h2.1, h3.1, h4.1⟩

theorem mt_lit_some {cps : List Nat} {i : Nat} (Γ : Env) (h : litAt S false cps i = true) :
    MatchT grammar S X (.lit cps false) i Γ (some (i + cps.length, Γ, [])) := by
  have := MatchT.lit (g := grammar) (S := S) (X := X) (cps := cps) (ci := false) (i := i) (Γ := Γ)
  simpa [litStep, h] using this

theorem mt_lit_none {cps : List Nat} {i : Nat} (Γ : Env) (h : litAt S false cps i = false) :
    MatchT grammar S X (.lit cps false) i Γ none := by
  have := MatchT.lit (g := grammar) (S := S) (X := X) (cps := cps) (ci := false) (i := i) (Γ := Γ)
  simpa [litStep, h] using this

theorem litAt_one {c i : Nat} : litAt S false [c] i = true ↔ S[i]? = some c := by
  unfold litAt
  split
  · rename_i d hd; simp [hd, litAt]
  · rename_i hd; simp [hd]

theorem litAt_head {c i : Nat} {cs : List Nat} (h : S[i]? ≠ some c) :
    litAt S false (c :: cs) i = false := by
  unfold litAt
  split
  · rename_i d hd
    have : d ≠ c := fun e => h (by rw [hd, e])
    simp [this]
  · rfl

/-- `_` matches exactly the longest run of white space, with no node. -/
theorem mt_ws {i j : Nat} (Γ : Env) (h : WsRun S i j) :
    MatchT grammar S X (.ref NT.OptionalWhiteSpace) i Γ (some (j, Γ, [])) := by
  obtain ⟨j', hj', hm⟩ := star_run (S := S) (X := X) i Γ
  obtain rfl := hj'.unique h
  obtain ⟨r, hr, hs⟩ := hm.toMatchT
  have hnil : ∀ {i Γ} {r : Option (Nat × Env × Forest)},
      MatchT grammar S X (.star (.cls false wsRanges)) i Γ r → ∀ p, r = some p → p.2.2 = [] := by
    intro i Γ r h
    generalize he : Expr.star (.cls false wsRanges) = e at h
    induction h with
    | starDone => intro p hp; cases hp; rfl
    | @starStep e i Γ j Γ₁ ts r h1 h2 _ ih =>
      cases he
      intro p hp
      cases r with
      | none => cases hp
      | some q =>
        cases hp
        have := ih rfl q rfl
        have hts : ts = [] := by
          generalize hq : some (j, Γ₁, ts) = q' at h1
          cases h1
          cases hc : clsStep S false wsRanges i with
          | none => rw [hc] at hq; cases hq
          | some k => rw [hc] at hq; cases hq; rfl
        simp [this, hts]
    | _ => cases he
  match r, hs with
  | some (a, b, ts), hs =>
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have := hnil hr _ rfl
    simp only at this; subst this
    have := MatchT.ref (g := grammar) (n := NT.OptionalWhiteSpace) (b := rule0) optional_rule hr
    simpa [Grammar.node, show grammar.hidden NT.OptionalWhiteSpace = true by decide +kernel] using this

theorem ws_run_exists (S : Array Nat) (i : Nat) : ∃ j, WsRun S i j :=
  let ⟨j, hj, _⟩ := star_run (S := S) (X := fun _ _ => none) i []
  ⟨j, hj⟩

theorem cls_name_some {i c : Nat} (Γ : Env) (h : S[i]? = some c) (hc : NameChar c) :
    MatchT grammar S X (.cls true nameRanges) i Γ (some (i + 1, Γ, [])) := by
  have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := nameRanges) (i := i) (Γ := Γ)
  simpa [clsStep, h, (nameRanges_iff c).mpr hc] using this

theorem cls_name_none {i : Nat} (Γ : Env) (h : ¬ ∃ c, S[i]? = some c ∧ NameChar c) :
    MatchT grammar S X (.cls true nameRanges) i Γ none := by
  have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := nameRanges) (i := i) (Γ := Γ)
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
  simpa [hs] using this

theorem name_star (i : Nat) (Γ : Env) : ∃ n, Run NameChar S i n ∧
    MatchT grammar S X (.star (.cls true nameRanges)) i Γ (some (n, Γ, [])) := by
  by_cases h : ∃ c, S[i]? = some c ∧ NameChar c
  · obtain ⟨c, hc, hn⟩ := h
    have hi : i < S.size := (Array.getElem?_eq_some_iff.mp hc).1
    obtain ⟨n, hr, hm⟩ := name_star (i + 1) Γ
    refine ⟨n, ⟨Nat.le_of_succ_le hr.1, fun k h1 h2 => ?_, hr.2.2⟩, ?_⟩
    · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · exact hr.2.1 k h3 h2
      · exact ⟨c, hc, hn⟩
    · simpa using MatchT.starStep (cls_name_some Γ hc hn) hm
  · exact ⟨i, ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩,
      .starDone (cls_name_none Γ h)⟩
termination_by S.size - i

theorem name_run_exists (S : Array Nat) (i : Nat) : ∃ n, Run NameChar S i n :=
  let ⟨n, h, _⟩ := name_star (S := S) (X := fun _ _ => none) i []
  ⟨n, h⟩

theorem name_rule : grammar.rules[NT.AttributeName]? = some (.plus (.cls true nameRanges)) := by
  decide +kernel

/-- Match of `AttributeName` (sec-attributes-syntax): the longest non-empty run of name code
    points. -/
theorem mt_name {i n : Nat} (Γ : Env) (h : Run NameChar S i n) :
    MatchT grammar S X (.ref NT.AttributeName) i Γ
      (if i < n then some (n, Γ, [.node NT.AttributeName i n []]) else none) := by
  split
  · rename_i hlt
    obtain ⟨c, hc, hn⟩ := h.2.1 i (Nat.le_refl _) hlt
    obtain ⟨n', hr, hm⟩ := name_star (S := S) (X := X) (i + 1) Γ
    have hrun : Run NameChar S i n' := by
      refine ⟨Nat.le_of_succ_le hr.1, fun k h1 h2 => ?_, hr.2.2⟩
      rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · exact hr.2.1 k h3 h2
      · exact ⟨c, hc, hn⟩
    obtain rfl := hrun.unique h
    have := MatchT.ref (g := grammar) name_rule (.plus (.seqOk (cls_name_some Γ hc hn) hm))
    simpa [Grammar.node, show grammar.hidden NT.AttributeName = false by decide +kernel] using this
  · rename_i hlt
    have he : n = i := Nat.le_antisymm (Nat.not_lt.mp hlt) h.1
    subst he
    simpa using MatchT.ref (g := grammar) name_rule (.plus (.seqFail (cls_name_none Γ h.2.2)))

/-- The optional directive text of `BindDirective`. -/
theorem mt_name_opt {i n : Nat} (Γ : Env) (h : Run NameChar S (i + 5) n) :
    MatchT grammar S X (.opt (.ref NT.AttributeName)) (i + 5) Γ (some (n, Γ, nameForest i n)) := by
  have hm := mt_name (X := X) Γ h
  unfold nameForest
  split
  · rename_i hlt
    rw [ite_eq_left hlt] at hm
    exact .optOk hm
  · rename_i hlt
    rw [ite_eq_right hlt] at hm
    have he : n = i + 5 := Nat.le_antisymm (Nat.not_lt.mp hlt) h.1
    subst he
    exact .optNone hm

/-- The class of a double or single quote, `["']`. -/
def quoteCls : Expr := .cls false [(34, 34), (39, 39)]

theorem mt_not_quote {w : Nat} (Γ : Env) :
    MatchT grammar S X (.not quoteCls) w Γ
      (if S[w]? = some 34 ∨ S[w]? = some 39 then none else some (w, Γ, [])) := by
  have h := MatchT.not (MatchT.cls (g := grammar) (S := S) (X := X) (neg := false)
    (rs := [(34, 34), (39, 39)]) (i := w) (Γ := Γ))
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

/-- A production with a visible name, applied: the result carries one node. -/
theorem mt_ref {n : Nat} {b : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (hb : grammar.rules[n]? = some b) (hv : grammar.hidden n = false)
    (h : MatchT grammar S X b i Γ r) :
    MatchT grammar S X (.ref n) i Γ (r.map fun p => (p.1, Γ, [.node n i p.1 p.2.2])) := by
  have := MatchT.ref (g := grammar) hb h
  simpa [Grammar.node, hv] using this

/-- A match of a nonterminal leaves the environment as it is (sec-match step 3). -/
theorem ref_env {n i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (h : MatchT grammar S X (.ref n) i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → Γ' = Γ := by
  generalize he : Expr.ref n = e at h
  cases h with
  | @ref n b i Γ r _ _ =>
    intro j Γ' ts hq
    cases r with
    | none => cases hq
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
      exact hq.2.1.symm
  | _ => cases he

theorem hidden_value : grammar.hidden NT.AttributeValue = false := by decide +kernel

theorem valuePart_exists (w : Nat) (hX : ExtSound External.mayBeEmpty S X)
    (Γ : Env) : (∃ j vs, ValuePart S X Γ w j vs) ∨ S[w]? = some 34 ∨ S[w]? = some 39 := by
  by_cases h1 : S[w]? = some 34
  · exact .inr (.inl h1)
  by_cases h2 : S[w]? = some 39
  · exact .inr (.inr h2)
  left
  by_cases h3 : S[w]? = some 61
  · obtain ⟨v, hv⟩ := ws_run_exists S (w + 1)
    have hvs : v ≤ S.size := by
      rcases Nat.lt_or_ge (w + 1) v with h | h
      · obtain ⟨c, hc, _⟩ := hv.2.1 (v - 1) (by omega) (by omega)
        have := (Array.getElem?_eq_some_iff.mp hc).1; omega
      · have := (Array.getElem?_eq_some_iff.mp h3).1; omega
    obtain ⟨r, hr, _⟩ := Match.total grammar_wellFormed hX (n := NT.AttributeValue)
      (by decide +kernel) hvs Γ
    obtain ⟨r', hr', _⟩ := hr.toMatchT
    match r', hr' with
    | none, hr' =>
      exact ⟨w, [], .none rfl h1 h2 (fun _ v' hv' => hv.unique hv' ▸ hr')⟩
    | some (j, Γ', ts), hr' =>
      obtain ⟨cs, rfl⟩ := MatchT.ref_forest hr' hidden_value rfl
      have hΓ : Γ' = Γ := ref_env hr' rfl
      subst hΓ
      exact ⟨j, _, .value h3 hv hr'⟩
  · exact ⟨w, [], .none rfl h1 h2 (fun h => absurd h h3)⟩

/-- The second half of `BindDirective`: Match gives exactly the value part. -/
theorem mt_value {w j : Nat} {Γ : Env} {vs : Forest} (h : ValuePart S X Γ w j vs) :
    MatchT grammar S X (.choice (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) (.not quoteCls))
      w Γ (some (j, Γ, vs)) := by
  cases h with
  | @value v cs h1 h2 h3 =>
    refine .choiceOk ?_
    have h := MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) h3)
    simpa using h
  | none hj h1 h2 h3 =>
    subst hj
    refine .choiceNext ?_ (by simpa [h1, h2] using mt_not_quote (S := S) (X := X) (w := j) Γ)
    by_cases h4 : S[j]? = some 61
    · obtain ⟨v, hv⟩ := ws_run_exists S (j + 1)
      have h := MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h4))
        (.seqOk (mt_ws Γ hv) (h3 h4 v hv))
      simpa using h
    · exact .seqFail (mt_lit_none Γ (litAt_head h4))

/-- **Match of `BindDirective` succeeds on every text of the production**
    (bind.syntax.value, sec-bind-directive-syntax), with any white space before and after `=`. -/
theorem mt_bind {i n w j : Nat} {Γ : Env} {vs : Forest} (h : BindText S X Γ i n w j vs) :
    MatchT grammar S X (.ref NT.BindDirective) i Γ
      (some (j, Γ, [.node NT.BindDirective i j (nameForest i n ++ vs)])) := by
  have h1 := mt_lit_some (X := X) Γ h.prefixed
  have h2 := MatchT.seqOk h1 (.seqOk (mt_name_opt Γ h.text) (.seqOk (mt_ws Γ h.space) (mt_value h.value)))
  have := mt_ref (n := NT.BindDirective) (b := rule95) (by decide +kernel) (by decide +kernel) h2
  simpa using this

/-- **Every match of `BindDirective` has that shape** (sec-bind-directive-syntax): a result of
    Match on `BindDirective` is a failure, or the text is `bind:`, the longest run of name code
    points, white space and the value part. -/
theorem bind_shape (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.ref NT.BindDirective) i Γ (some (j, Γ', ts))) :
    ∃ n w vs, BindText S X Γ i n w j vs ∧ Γ' = Γ ∧
      ts = [.node NT.BindDirective i j (nameForest i n ++ vs)] := by
  by_cases hp : litAt S false bindCps i = true
  · obtain ⟨n, hn⟩ := name_run_exists S (i + 5)
    obtain ⟨w, hw⟩ := ws_run_exists S n
    rcases valuePart_exists w hX Γ with ⟨j', vs, hv⟩ | hq
    · have hb : BindText S X Γ i n w j' vs := ⟨hp, hn, hw, hv⟩
      have := (mt_bind hb).det h
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨n, w, vs, hb, rfl, rfl⟩
    · exfalso
      have h61 : S[w]? ≠ some 61 := by rcases hq with h | h <;> simp [h]
      have h0 : MatchT grammar S X
          (.choice (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) (.not quoteCls)) w Γ none :=
        .choiceNext (.seqFail (mt_lit_none Γ (litAt_head h61)))
          (by simpa [hq] using mt_not_quote (S := S) (X := X) (w := w) Γ)
      have h1 := MatchT.seqOk (mt_lit_some (X := X) Γ hp) (.seqOk (mt_name_opt Γ hn)
        (.seqOk (mt_ws Γ hw) h0))
      have h2 := mt_ref (n := NT.BindDirective) (b := rule95) (by decide +kernel) (by decide +kernel) h1
      have := h2.det h
      cases this
  · exfalso
    have hp : litAt S false bindCps i = false := by simpa using hp
    have h2 := mt_ref (n := NT.BindDirective) (b := rule95) (by decide +kernel) (by decide +kernel)
      (.seqFail (mt_lit_none (X := X) Γ hp))
    have := h2.det h
    cases this

/-! ## From the directive to the item of the start tag -/

/-- The path of nodes from a `StartTagItem` to its directive. -/
def itemNode (i j : Nat) (cs : Forest) : PNode :=
  .node NT.StartTagItem i j [.node NT.Directive i j [.node NT.BindDirective i j cs]]

/-- **A start tag item that begins with a bind directive is that directive**
    (bind.syntax.value, sec-attributes-syntax, sec-directives): no earlier alternative of
    `StartTagItem` or of `Directive` matches there. -/
theorem mt_item {i j : Nat} {Γ : Env} {cs : Forest}
    (h : MatchT grammar S X (.ref NT.BindDirective) i Γ (some (j, Γ, [.node NT.BindDirective i j cs]))) :
    MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [itemNode i j cs])) := by
  have hp : litAt S false bindCps i = true := by
    cases hp : litAt S false bindCps i
    · have h2 := mt_ref (n := NT.BindDirective) (b := rule95) (by decide +kernel) (by decide +kernel)
        (.seqFail (mt_lit_none (X := X) Γ hp))
      cases h2.det h
    · rfl
  have hb := (litAt_at hp).1
  have hl : ∀ c cs, c ≠ 98 → litAt S false (c :: cs) i = false := by
    intro c cs hc
    refine litAt_head ?_
    rw [hb]; simp only [ne_eq, Option.some.injEq]; omega
  have h57 : MatchT grammar S X (.ref NT.StartTagComment) i Γ none :=
    mt_ref (b := rule57) (by decide +kernel) (by decide +kernel)
      (.choiceNext (.seqFail (mt_lit_none Γ (hl _ _ (by decide)))) (.seqFail (mt_lit_none Γ (hl _ _ (by decide)))))
  have h110 : MatchT grammar S X (.ref NT.AttachTag) i Γ none :=
    mt_ref (b := rule110) (by decide +kernel) (by decide +kernel)
      (.seqFail (mt_lit_none Γ (hl _ _ (by decide))))
  have h61 : MatchT grammar S X (.ref NT.SpreadAttribute) i Γ none :=
    mt_ref (b := rule61) (by decide +kernel) (by decide +kernel)
      (.seqFail (mt_lit_none Γ (hl _ _ (by decide))))
  have h94 := mt_ref (n := NT.Directive) (b := rule94) (by decide +kernel) (by decide +kernel) (.choiceOk h)
  have := mt_ref (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel)
    (.choiceNext h57 (.choiceNext h110 (.choiceNext h61 (.choiceOk h94))))
  simpa [itemNode] using this
end

/-- The directive value of the abstract syntax for the value part of the production
    (sec-bind-directive-syntax). -/
def valueOf (C : Build.Ctx) : (vs : Forest) → (∀ c ∈ vs, Ok c) → Option AttrValue
  | [], _ => none
  | t :: _, h => some (attrValue C t (h t List.mem_cons_self))

/-- The directive that the clause describes for `BindText` (sec-bind-directive-syntax): the
    directive text split at each `|` into the binding name and the modifiers, and the directive
    value. -/
def directiveOf (C : Build.Ctx) (i n j : Nat) (value : Option AttrValue) : Directive :=
  let parts := (C.str (i + 5) n).splitOn "|"
  { kind := .bind, name := parts.headD "", modifiers := parts.drop 1, value,
    -- without a name, the span of the keyword and its `:`; without a value, up to the end of the name
    nameSpan := if i + 5 < n then ⟨i + 5, i + 5 + (parts.headD "").length⟩ else ⟨i, i + 5⟩,
    span := ⟨i, if value.isSome then j else n⟩ }

theorem str_self (C : Build.Ctx) (a : Nat) : C.str a a = "" := by
  simp [Ctx.str, Ctx.cps, cpsToString]

/-- **The item of the abstract syntax is the bind directive of the clause**
    (sec-bind-directive-syntax): kind `bind:`, the binding name before the first `|`, the
    modifiers after it, and the directive value, absent when there is none. -/
theorem attrItem_bind {C : Build.Ctx} {X : Ext} {Γ : Env} {i n w j : Nat} {vs : Forest}
    (hb : BindText C.S X Γ i n w j vs)
    (h : Ok (itemNode i j (nameForest i n ++ vs))) (hv : ∀ c ∈ vs, Ok c) :
    attrItem C (itemNode i j (nameForest i n ++ vs)) h =
      some (.directive (directiveOf C i n j (valueOf C vs hv))) := by
  have key : ∀ (vs : Forest) (h : Ok (itemNode i j (nameForest i n ++ vs))) (hv : ∀ c ∈ vs, Ok c),
      (vs = [] ∨ ∃ v cs, vs = [.node NT.AttributeValue v j cs]) →
      attrItem C (itemNode i j (nameForest i n ++ vs)) h =
        some (.directive (directiveOf C i n j (valueOf C vs hv))) := by
    intro vs h hv hvs
    by_cases hn : i + 5 < n
    · rcases hvs with rfl | ⟨v, cs, rfl⟩
      · revert h; rw [show nameForest i n = [.node NT.AttributeName (i + 5) n []] from ite_eq_left hn]
        intro h; unfold directiveOf; simp only [ite_eq_left hn]; rfl
      · revert h; rw [show nameForest i n = [.node NT.AttributeName (i + 5) n []] from ite_eq_left hn]
        intro h; unfold directiveOf; simp only [ite_eq_left hn]; rfl
    · have hn' : n = i + 5 := Nat.le_antisymm (Nat.not_lt.mp hn) hb.text.1
      subst hn'
      rcases hvs with rfl | ⟨v, cs, rfl⟩
      · revert h; rw [show nameForest i (i + 5) = [] from ite_eq_right hn]
        intro h
        unfold directiveOf; rw [str_self]; simp only [ite_eq_right hn]; rfl
      · revert h; rw [show nameForest i (i + 5) = [] from ite_eq_right hn]
        intro h
        unfold directiveOf; rw [str_self]; simp only [ite_eq_right hn]; rfl
  refine key vs h hv ?_
  cases hb.value with
  | value _ _ _ => exact .inr ⟨_, _, rfl⟩
  | none => exact .inl rfl

/-! ## The forms of the directive value -/

/-- An expression in braces on `S[v, p)` (sec-attribute-values): `{`, optional white space, the
    match `S[a, b)` of `@Expression`, optional white space, `}`. -/
structure Braced (S : Array Nat) (X : Ext) (v a b p : Nat) : Prop where
  opened : S[v]? = some 123
  before : WsRun S (v + 1) a
  expression : X .expression a = some b
  after : ∃ c, WsRun S b c ∧ S[c]? = some 125 ∧ p = c + 1

/-- An unquoted value ends at `p` (sec-attribute-values): at the end of the source text, before
    `/>`, or before white space or one of `"`, `'`, `=`, `<`, `>` and the grave accent. -/
def ValueEnd (S : Array Nat) (p : Nat) : Prop :=
  S[p]? = none ∨ (S[p]? = some 47 ∧ S[p + 1]? = some 62) ∨
    ∃ c, S[p]? = some c ∧ (WhiteSpace c ∨ c = 34 ∨ c = 39 ∨ c = 61 ∨ c = 60 ∨ c = 62 ∨ c = 96)

/-- The leaf of the match `S[a, b)` of `@Expression`. -/
def exprLeaf (a b : Nat) : PNode := .ext .expression a b

/-- The node of an expression in braces. -/
def bracedNode (v a b p : Nat) : PNode := .node NT.AttributeValueExpression v p [exprLeaf a b]

/-- The code point of a quote (sec-attribute-values). -/
def quoteCp : Quote → Nat
  | .single => 39
  | _ => 34

section
variable {S : Array Nat} {X : Ext}

theorem mt_braced {v a b p : Nat} (Γ : Env) (h : Braced S X v a b p) :
    MatchT grammar S X (.ref NT.AttributeValueExpression) v Γ
      (some (p, Γ, [bracedNode v a b p])) := by
  obtain ⟨h1, h2, h3, c, h4, h5, rfl⟩ := h
  have hx : MatchT grammar S X (.ext .expression) a Γ (some (b, Γ, [.ext .expression a b])) := by
    simpa [h3] using MatchT.ext (g := grammar) (S := S) (X := X) (x := .expression) (i := a) (Γ := Γ)
  have := mt_ref (n := NT.AttributeValueExpression) (b := rule64) (by decide +kernel) (by decide +kernel)
    (.seqOk (mt_lit_some Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) (.seqOk hx (.seqOk (mt_ws Γ h4)
      (mt_lit_some Γ (litAt_one.mpr h5))))))
  simpa [bracedNode, exprLeaf] using this

theorem mt_braced_none {v : Nat} (Γ : Env) (h : S[v]? ≠ some 123) :
    MatchT grammar S X (.ref NT.AttributeValueExpression) v Γ none :=
  mt_ref (b := rule64) (by decide +kernel) (by decide +kernel) (.seqFail (mt_lit_none Γ (litAt_head h)))

/-- The class of `AttributeValueUnquotedEnd`, from the generated production. -/
def endRanges : List (Nat × Nat) :=
  match rule63 with
  | .choice _ (.cls false rs) => rs
  | _ => []

theorem endRanges_iff (c : Nat) : inRanges c endRanges = true ↔
    (WhiteSpace c ∨ c = 34 ∨ c = 39 ∨ c = 61 ∨ c = 60 ∨ c = 62 ∨ c = 96) := by
  rw [← inRanges_iff]
  simp only [inRanges, endRanges, wsRanges, rule63, rule0, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem mt_end {p : Nat} (Γ : Env) (h : ValueEnd S p) :
    MatchT grammar S X (.choice (.ref 64) (.seq (.not (.ref 63)) (.cls true [(123, 123)]))) p Γ none := by
  have hne : S[p]? ≠ some 123 := by
    rcases h with h | h | ⟨c, h, hc⟩
    · simp [h]
    · simp [h.1]
    · rw [h]
      intro he
      cases he
      exact absurd ((endRanges_iff 123).mpr hc) (by decide)
  refine .choiceNext (mt_braced_none Γ hne) ?_
  by_cases hn : S[p]? = none
  · have h63 : MatchT grammar S X (.ref 63) p Γ none := by
      refine mt_ref (n := 63) (b := rule63) (r := none) (by decide +kernel) (by decide +kernel) (.choiceNext
        (mt_lit_none Γ (litAt_head (S := S) (i := p) (by simp [hn]))) ?_)
      have hcls : MatchT grammar S X (.cls false endRanges) p Γ none := by
        have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := endRanges) (i := p) (Γ := Γ)
        simpa [clsStep, hn] using this
      exact hcls
    have hc : MatchT grammar S X (.cls true [(123, 123)]) p Γ none := by
      have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(123, 123)]) (i := p) (Γ := Γ)
      simpa [clsStep, hn] using this
    exact .seqOk (by simpa using MatchT.not h63) hc
  · have h63 : ∃ q, MatchT grammar S X (.ref 63) p Γ (some q) := by
      by_cases hl : S[p]? = some 47 ∧ S[p + 1]? = some 62
      · have hlit : litAt S false [47, 62] p = true := by simp [litAt, hl.1, hl.2]
        exact ⟨_, mt_ref (b := rule63) (by decide +kernel) (by decide +kernel)
          (.choiceOk (mt_lit_some Γ hlit))⟩
      · rcases h with h | h | ⟨c, h, hc⟩
        · exact absurd h hn
        · exact absurd h hl
        · have hlit : litAt S false [47, 62] p = false := by
            by_cases h47 : c = 47
            · subst h47
              exact absurd ((endRanges_iff 47).mpr hc) (by decide)
            · exact litAt_head (by rw [h]; simp [h47])
          have hcls : MatchT grammar S X (.cls false endRanges) p Γ (some (p + 1, Γ, [])) := by
            have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := endRanges) (i := p) (Γ := Γ)
            simpa [clsStep, h, (endRanges_iff c).mpr hc] using this
          exact ⟨_, mt_ref (b := rule63) (by decide +kernel) (by decide +kernel)
            (.choiceNext (mt_lit_none Γ hlit) hcls)⟩
    obtain ⟨q, hq⟩ := h63
    exact .seqFail (by simpa using MatchT.not hq)

/-- A value that ends at `p` is not followed by `{` (sec-attribute-values: an unquoted value does not
    end before `{`). -/
theorem mt_not_brace {p : Nat} (Γ : Env) (h : ValueEnd S p) :
    MatchT grammar S X (.not (.lit [123] false)) p Γ (some (p, Γ, [])) := by
  have hl : litAt S false [123] p = false := by
    refine litAt_head fun hc => ?_
    rcases h with h | h | ⟨c, h, h'⟩
    · rw [hc] at h; cases h
    · rw [hc] at h; exact absurd h.1 (by decide)
    · rw [hc] at h; cases h
      exact absurd ((endRanges_iff 123).mpr h') (by decide)
  simpa using MatchT.not (mt_lit_none (X := X) Γ hl)

/-- **An unquoted expression value** (bind.syntax.value, sec-attribute-values): `{e}` with any
    white space inside the braces, up to the end of the value. -/
theorem value_unquoted {v a b p : Nat} (Γ : Env) (h : Braced S X v a b p) (he : ValueEnd S p) :
    MatchT grammar S X (.ref NT.AttributeValue) v Γ
      (some (p, Γ, [.node NT.AttributeValue v p [bracedNode v a b p]])) := by
  have hl : ∀ c, c ≠ 123 → litAt S false [c] v = false := by
    intro c hc
    refine litAt_head ?_
    rw [h.opened]; simp only [ne_eq, Option.some.injEq]; omega
  have := mt_ref (n := NT.AttributeValue) (b := rule62) (by decide +kernel) (by decide +kernel)
    (.choiceNext (.seqFail (mt_lit_none Γ (hl _ (by decide)))) (.choiceNext
      (.seqFail (mt_lit_none Γ (hl _ (by decide)))) (.choiceNext
      (.seqFail (mt_lit_none Γ (hl _ (by decide)))) (.seqOk (.plus (.seqOk (.choiceOk (mt_braced Γ h))
        (.starDone (mt_end Γ he)))) (mt_not_brace Γ he)))))
  simpa using this

theorem cls_quote_none {p q : Nat} (Γ : Env) (h : S[p]? = some q) :
    MatchT grammar S X (.cls true [(q, q), (123, 123)]) p Γ none := by
  have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(q, q), (123, 123)]) (i := p) (Γ := Γ)
  simpa [clsStep, h, inRanges] using this

/-- **A quoted value that consists of exactly one expression tag** (bind.syntax.quoted,
    sec-attribute-values): `"{e}"` and `'{e}'`, with any white space inside the braces, whatever
    follows the closing quote. -/
theorem value_quoted {q : Quote} {v a b p : Nat} (Γ : Env) (ho : S[v]? = some (quoteCp q))
    (h : Braced S X (v + 1) a b p) (hc : S[p]? = some (quoteCp q)) :
    MatchT grammar S X (.ref NT.AttributeValue) v Γ
      (some (p + 1, Γ, [.node NT.AttributeValue v (p + 1) [bracedNode (v + 1) a b p]])) := by
  have hl : ∀ c, c ≠ quoteCp q → litAt S false [c] v = false := by
    intro c hc
    refine litAt_head ?_
    rw [ho]; simp only [ne_eq, Option.some.injEq]; omega
  have hq : quoteCp q = 34 ∨ quoteCp q = 39 := by cases q <;> simp [quoteCp]
  have hend : ∀ x, x = quoteCp q → MatchT grammar S X
      (.choice (.ref 64) (.cls true [(x, x), (123, 123)])) p Γ none := by
    rintro x rfl
    refine .choiceNext (mt_braced_none Γ ?_) (cls_quote_none Γ hc)
    rw [hc]; rcases hq with h | h <;> simp [h]
  have hmid : ∀ x, x = quoteCp q → MatchT grammar S X
      (.seq (.lit [x] false) (.seq (.star (.choice (.ref 64) (.cls true [(x, x), (123, 123)])))
        (.lit [x] false))) v Γ (some (p + 1, Γ, [bracedNode (v + 1) a b p])) := by
    intro x hx
    have := MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr (hx ▸ ho)))
      (.seqOk (.starStep (.choiceOk (mt_braced Γ h)) (.starDone (hend x hx)))
        (mt_lit_some Γ (litAt_one.mpr (hx ▸ hc))))
    simpa using this
  have h47 : quoteCp q ≠ 47 := by omega
  rcases hq with hq | hq
  · have := mt_ref (n := NT.AttributeValue) (b := rule62) (by decide +kernel) (by decide +kernel)
      (.choiceNext (.seqFail (mt_lit_none Γ (hl _ (Ne.symm h47)))) (.choiceOk (hmid 34 hq.symm)))
    simpa using this
  · have := mt_ref (n := NT.AttributeValue) (b := rule62) (by decide +kernel) (by decide +kernel)
      (.choiceNext (.seqFail (mt_lit_none Γ (hl _ (Ne.symm h47)))) (.choiceNext
        (.seqFail (mt_lit_none Γ (hl _ (by omega)))) (.choiceOk (hmid 39 hq.symm))))
    simpa using this
end

/-- The JavaScript fragment of the match `S[a, b)` of `@Expression` (sec-bind-directive-syntax:
    "the binding expression is the expression of the `AttributeValueExpression`"). -/
def exprOf (C : Build.Ctx) (a b : Nat) : Js := C.jsOf .expression (exprLeaf a b)

/-- The value of the abstract syntax for `{e}`. -/
theorem attrValue_unquoted (C : Build.Ctx) {v a b p : Nat} (ho : C.S[v]? = some 123)
    (h : Ok (.node NT.AttributeValue v p [bracedNode v a b p])) :
    attrValue C (.node NT.AttributeValue v p [bracedNode v a b p]) h =
      .expression (exprOf C a b) false ⟨v, p⟩ := by
  have hat : C.at? v = some 123 := ho
  have : attrValue C (.node NT.AttributeValue v p [bracedNode v a b p]) h =
      (match C.at? v with
      | some 34 | some 39 => _
      | _ => if v == v && p == p then .expression (exprOf C a b) false ⟨v, p⟩
        else .chunks .unquoted (chunksIn C true v p [(exprOf C a b, ⟨v, p⟩)])) := rfl
  rw [this, hat]
  simp

/-- The value of the abstract syntax for `"{e}"` and `'{e}'`. -/
theorem attrValue_quoted (C : Build.Ctx) {q : Quote} (hq : q ≠ .unquoted) {v a b p : Nat}
    (ho : C.S[v]? = some (quoteCp q))
    (h : Ok (.node NT.AttributeValue v (p + 1) [bracedNode (v + 1) a b p])) :
    attrValue C (.node NT.AttributeValue v (p + 1) [bracedNode (v + 1) a b p]) h =
      .chunks q [.expression (exprOf C a b) ⟨v + 1, p⟩] := by
  have hat : C.at? v = some (quoteCp q) := ho
  have hc : chunksIn C true (v + 1) (p + 1 - 1) [(exprOf C a b, ⟨v + 1, p⟩)] =
      [.expression (exprOf C a b) ⟨v + 1, p⟩] := by
    simp [chunksIn, chunksIn.go]
  have key : attrValue C (.node NT.AttributeValue v (p + 1) [bracedNode (v + 1) a b p]) h =
      (match C.at? v with
      | some 34 | some 39 =>
        if v + 1 + 1 ≥ p + 1 + 1 && [(exprOf C a b, (⟨v + 1, p⟩ : Span))].isEmpty then
          .chunks (if C.at? v == some 34 then .double else .single) [.text "" "" ⟨v + 1, v + 1⟩]
        else .chunks (if C.at? v == some 34 then .double else .single)
          (if (chunksIn C true (v + 1) (p + 1 - 1) [(exprOf C a b, ⟨v + 1, p⟩)]).isEmpty
            then [.text "" "" ⟨v + 1, v + 1⟩]
            else chunksIn C true (v + 1) (p + 1 - 1) [(exprOf C a b, ⟨v + 1, p⟩)])
      | _ => if v + 1 == v && p == p + 1 then .expression (exprOf C a b) false ⟨v + 1, p⟩
        else .chunks .unquoted (chunksIn C true v (p + 1) [(exprOf C a b, ⟨v + 1, p⟩)])) := by
    rfl
  rw [key, hat, hc]
  cases q with
  | unquoted => exact absurd rfl hq
  | double => simp [quoteCp]
  | single => simp [quoteCp]

/-! ## The requirements on the syntax -/

/-- At the position `i` of the source text a start tag has the item `d`, which ends at `j`
    (sec-attributes-syntax): `StartTagItem` matches `S[i, j)`, and the construction of the
    abstract syntax gives the item `d` for the match, in every environment. Match is a function (sec-match), so a start
    tag in which an item is tried at `i` has this item, and no other. -/
def ItemAt (C : Build.Ctx) (X : Ext) (i j : Nat) (d : AttrItem) : Prop :=
  ∃ t, (∀ Γ, MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t]))) ∧
    ∃ h : Ok t, attrItem C t h = some d

theorem ItemAt.unique {C : Build.Ctx} {X : Ext} {i j j' : Nat} {d d' : AttrItem}
    (h : ItemAt C X i j d) (h' : ItemAt C X i j' d') : j = j' ∧ d = d' := by
  obtain ⟨t, ht, ho, he⟩ := h
  obtain ⟨t', ht', ho', he'⟩ := h'
  have := (ht []).det (ht' [])
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at this
  obtain ⟨rfl, rfl⟩ := this
  rw [he] at he'
  exact ⟨rfl, by cases he'; rfl⟩

/-- **bind.syntax.value**: every bind directive that `BindDirective` matches is accepted as an item
    of its start tag. For every source text, all answers of the external nonterminals, every
    position and environment: if `BindDirective` matches `S[i, j)`, then `StartTagItem` matches
    `S[i, j)`, and the item of the abstract syntax is a `bind:` directive with the binding name,
    the modifiers and the value of the text (`BindText`, `directiveOf`). The early errors are
    decided on that directive afterwards (`SvelteStatic.check`). -/
theorem bind_accepted (C : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X)
    {i j : Nat} {Γ Γ' : Env} (hm : Match grammar C.S X (.ref NT.BindDirective) i Γ (some (j, Γ'))) :
    ∃ n w vs, BindText C.S X Γ i n w j vs ∧
      ∃ t, MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t])) ∧
        ∃ (h : Ok t) (hv : ∀ c ∈ vs, Ok c),
          attrItem C t h = some (.directive (directiveOf C i n j (valueOf C vs hv))) := by
  obtain ⟨r, hr, hs⟩ := hm.toMatchT
  match r, hs with
  | some (a, b, ts), hs =>
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨n, w, vs, hb, rfl, rfl⟩ := bind_shape hX hr
    have hi := mt_item hr
    have hok : Ok (itemNode i a (nameForest i n ++ vs)) :=
      completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self
    have hv : ∀ c ∈ vs, Ok c := fun c hc =>
      child_ok (completeL_mem (MatchT.complete reqs_sound hr rfl) _ List.mem_cons_self)
        (List.mem_append_right _ hc)
    exact ⟨n, w, vs, hb, _, hi, hok, hv, attrItem_bind hb hok hv⟩

/-- A text of the production is an item of the start tag, with the directive of the clause. -/
theorem itemAt_of {C : Build.Ctx} {X : Ext} {i n w j : Nat} {vs : Forest}
    (hb : ∀ Γ, BindText C.S X Γ i n w j vs) {v : Option AttrValue}
    (hv : ∀ h : ∀ c ∈ vs, Ok c, valueOf C vs h = v) :
    ItemAt C X i j (.directive (directiveOf C i n j v)) := by
  have hr := mt_bind (hb [])
  have hi := mt_item hr
  have hok : Ok (itemNode i j (nameForest i n ++ vs)) :=
    completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self
  have ho : ∀ c ∈ vs, Ok c := fun c hc =>
    child_ok (completeL_mem (MatchT.complete reqs_sound hr rfl) _ List.mem_cons_self)
      (List.mem_append_right _ hc)
  exact ⟨_, fun Γ => mt_item (mt_bind (hb Γ)), hok, by rw [attrItem_bind (hb []) hok ho, hv ho]⟩

/-- The start of a bind directive at `i` (sec-bind-directive-syntax): `bind:`, the directive text
    `S[i + 5, n)`, and optional white space up to `w`. -/
structure Head (S : Array Nat) (i n w : Nat) : Prop where
  prefixed : litAt S false bindCps i = true
  text : Run NameChar S (i + 5) n
  space : WsRun S n w

/-- **bind.syntax.value, an expression in braces**: `bind:text = { e }`, with any white space
    (also none) before `=`, after `=`, after `{` and before `}`, is the bind directive of the text
    with the expression value `e`, for every directive text and every expression `S[a, b)` that
    `@Expression` matches. -/
theorem item_unquoted {C : Build.Ctx} {X : Ext} {i n w v a b p : Nat} (hh : Head C.S i n w)
    (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v) (hb : Braced C.S X v a b p)
    (hp : ValueEnd C.S p) :
    ItemAt C X i p (.directive (directiveOf C i n p (some (.expression (exprOf C a b) false ⟨v, p⟩)))) :=
  itemAt_of (w := w) (fun Γ => ⟨hh.1, hh.2, hh.3, .value he hw (value_unquoted Γ hb hp)⟩)
    (fun _ => congrArg some (attrValue_unquoted C hb.opened _))

/-- **bind.syntax.quoted, the quoted form**: `bind:text = "{ e }"` and `bind:text = '{ e }'` are
    the bind directive of the text with a quoted value whose only chunk is the expression `e`. -/
theorem item_quoted {C : Build.Ctx} {X : Ext} {q : Quote} (hq : q ≠ .unquoted) {i n w v a b p : Nat}
    (hh : Head C.S i n w) (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v)
    (ho : C.S[v]? = some (quoteCp q)) (hb : Braced C.S X (v + 1) a b p)
    (hc : C.S[p]? = some (quoteCp q)) :
    ItemAt C X i (p + 1) (.directive (directiveOf C i n (p + 1)
      (some (.chunks q [.expression (exprOf C a b) ⟨v + 1, p⟩])))) :=
  itemAt_of (w := w) (fun Γ => ⟨hh.1, hh.2, hh.3, .value he hw (value_quoted Γ ho hb hc)⟩)
    (fun _ => congrArg some (attrValue_quoted C hq ho _))

/-- **bind.syntax.shorthand, the form without a value**: `bind:text` before anything but `=` or a
    quote is the bind directive of the text without a value. -/
theorem item_shorthand {C : Build.Ctx} {X : Ext} {i n w : Nat} (hh : Head C.S i n w)
    (h1 : C.S[w]? ≠ some 61) (h2 : C.S[w]? ≠ some 34) (h3 : C.S[w]? ≠ some 39) :
    ItemAt C X i w (.directive (directiveOf C i n w none)) :=
  itemAt_of (w := w) (vs := []) (fun _ => ⟨hh.1, hh.2, hh.3, .none rfl h2 h3 (fun h => absurd h h1)⟩)
    (fun _ => rfl)

/-! ## The binding expression -/

/-- The **binding expression** of a bind directive (sec-bind-directive-syntax): without a value, an
    identifier reference whose name is the binding name, at the position of the name; with a value,
    the expression of the value when it is one expression tag, quoted or not. `none` when the value
    contains text (bind.early.text-value). -/
def bindingExpression (d : Directive) : Option Js :=
  match d.value with
  | none => some { kind := .expression, span := d.nameSpan, text := d.name }
  | some v => v.singleExpression?

/-- Two bind directives are **the same up to positions and to how the value is written**: the same
    binding name, the same modifiers, and binding expressions of the same kind with the same source
    text. -/
def SameBinding (d d' : Directive) : Prop :=
  d.kind = d'.kind ∧ d.name = d'.name ∧ d.modifiers = d'.modifiers ∧
    (bindingExpression d).map (fun e => (e.kind, e.text)) =
      (bindingExpression d').map (fun e => (e.kind, e.text))

theorem exprOf_kind (C : Build.Ctx) (a b : Nat) : (exprOf C a b).kind = .expression := rfl

/-- **bind.syntax.shorthand** (sec-bind-directive-syntax): let the text at `i` of a source text be a
    bind directive without a value, and the text at `i'` of a source text (the same one or another)
    one with the same directive text and the value `{e}`, where the source text of `e` is the binding
    name (`bind:x` and `bind:x={x}`, `bind:x|m` and `bind:x|m={ x }`). Both are items of their start
    tags, the binding expression of the first is the identifier reference whose name is the binding
    name, and the two directives are the same up to positions. -/
theorem bind_syntax_shorthand {C C' : Build.Ctx} {X X' : Ext} {i n w i' n' w' v a b p : Nat}
    (hh : Head C.S i n w) (h1 : C.S[w]? ≠ some 61) (h2 : C.S[w]? ≠ some 34)
    (h3 : C.S[w]? ≠ some 39)
    (hh' : Head C'.S i' n' w') (he' : C'.S[w']? = some 61) (hw' : WsRun C'.S (w' + 1) v)
    (hb' : Braced C'.S X' v a b p) (hp' : ValueEnd C'.S p)
    (ht : C.str (i + 5) n = C'.str (i' + 5) n')
    (hx : (exprOf C' a b).text = ((C.str (i + 5) n).splitOn "|").headD "") :
    ∃ d d', ItemAt C X i w (.directive d) ∧ ItemAt C' X' i' p (.directive d') ∧
      bindingExpression d = some { kind := .expression, span := d.nameSpan, text := d.name } ∧
      SameBinding d d' := by
  refine ⟨_, _, item_shorthand hh h1 h2 h3, item_unquoted hh' he' hw' hb' hp', rfl, rfl, ?_, ?_, ?_⟩
  · simp only [directiveOf, ht]
  · simp only [directiveOf, ht]
  · simp only [bindingExpression, directiveOf, AttrValue.singleExpression?, Option.map_some,
      exprOf_kind, hx]

/-- **bind.syntax.quoted** (sec-bind-directive-syntax): let the text at `i` of a source text be a
    bind directive whose value is a quoted value that consists of exactly one expression tag, and
    the text at `i'` of a source text one with the same directive text and the unquoted value of an
    expression with the same source text (`bind:x="{e}"` and `bind:x={e}`). Both are items of their
    start tags, the binding expression of the first is the expression of the tag, and the two
    directives are the same up to positions. -/
theorem bind_syntax_quoted {C C' : Build.Ctx} {X X' : Ext} {q : Quote} (hq : q ≠ .unquoted)
    {i n w v a b p i' n' w' v' a' b' p' : Nat}
    (hh : Head C.S i n w) (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v)
    (ho : C.S[v]? = some (quoteCp q)) (hb : Braced C.S X (v + 1) a b p)
    (hc : C.S[p]? = some (quoteCp q))
    (hh' : Head C'.S i' n' w') (he' : C'.S[w']? = some 61) (hw' : WsRun C'.S (w' + 1) v')
    (hb' : Braced C'.S X' v' a' b' p') (hp' : ValueEnd C'.S p')
    (ht : C.str (i + 5) n = C'.str (i' + 5) n')
    (hx : (exprOf C a b).text = (exprOf C' a' b').text) :
    ∃ d d', ItemAt C X i (p + 1) (.directive d) ∧ ItemAt C' X' i' p' (.directive d') ∧
      bindingExpression d = some (exprOf C a b) ∧ SameBinding d d' := by
  refine ⟨_, _, item_quoted hq hh he hw ho hb hc, item_unquoted hh' he' hw' hb' hp', rfl, rfl,
    ?_, ?_, ?_⟩
  · simp only [directiveOf, ht]
  · simp only [directiveOf, ht]
  · simp only [bindingExpression, directiveOf, AttrValue.singleExpression?, Option.map_some,
      exprOf_kind, hx]

end SvelteSyntax.Pkg11Bindings01
