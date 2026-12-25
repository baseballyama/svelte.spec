/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: css.analysis.escapes, the value of the
  identifiers of selectors.

  `Spells s v` relates a text `s` of an identifier to its value `v`: each code point of the value is
  written as itself, as `\` and the code point, or as a hexadecimal escape
  (sec-style-sheet-syntax-identifiers). `identValue_spells` shows that the construction of the
  abstract syntax finds the value however it is written, `spells_total` that every text has a
  value, and `class_name`, `id_name`, `type_name` and `attribute_name` that the name of a class, id,
  type or attribute selector in the abstract syntax is the value of its identifier.
-/
import SvelteSyntax.Pkg17Styling01Tree

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01 Full Build

/-- The white space that may end a hexadecimal escape (sec-style-sheet-syntax-identifiers): nothing,
    CR LF, or one white space code point. -/
inductive EscEnd : List Nat → Prop
  | none : EscEnd []
  | crlf : EscEnd [13, 10]
  | ws {c : Nat} : wsB c = true → EscEnd [c]

/-- `Spells s v`: the text `s` of an identifier has the value `v`
    (sec-style-sheet-syntax-identifiers). A hexadecimal escape has one to six digits, as many as
    there are (`more`: fewer than six only if no digit follows), and takes the white space after it
    (`greedy`: it takes none only if none follows, and of CR LF both). -/
inductive Spells : List Nat → List Nat → Prop
  | nil : Spells [] []
  | plain {c s v} : c ≠ 92 → Spells s v → Spells (c :: s) (c :: v)
  | simple {c s v} : Full.isHexDigit c = false → Spells s v → Spells (92 :: c :: s) (c :: v)
  | hex {ds e s v} : ds ≠ [] → ds.length ≤ 6 → (∀ d ∈ ds, Full.isHexDigit d = true) → EscEnd e →
      (ds.length < 6 → ∀ c, (e ++ s).head? = some c → Full.isHexDigit c = false) →
      (e = [] → ∀ c, s.head? = some c → wsB c = false) → (e = [13] → s.head? ≠ some 10) → Spells s v →
      Spells (92 :: (ds ++ (e ++ s))) (hexEscapeValue ds :: v)

theorem wsB_esc (c : Nat) : isEscapeWs c = wsB c := by
  have e : wsB c = inRanges c [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (160, 160), (5760, 5760),
      (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] := rfl
  rw [e, Bool.eq_iff_iff]
  simp only [isEscapeWs, inRanges, List.contains_cons, List.contains_nil, Bool.or_false, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- The digits of an escape are read together (sec-style-sheet-syntax-identifiers). -/
theorem takeHex_all : ∀ (n : Nat) (ds s : List Nat), ds.length ≤ n → (∀ d ∈ ds, Full.isHexDigit d = true) →
    (ds.length < n → ∀ c, s.head? = some c → Full.isHexDigit c = false) → takeHex n (ds ++ s) = (ds, s) := by
  intro n
  induction n with
  | zero => intro ds s h1 _ _; have : ds = [] := by cases ds <;> simp_all
            subst this; rfl
  | succ n ih =>
    intro ds s h1 h2 h3
    cases ds with
    | nil =>
      cases s with
      | nil => rfl
      | cons c s => simp [takeHex, h3 (by simp) c rfl]
    | cons d ds =>
      have := ih ds s (by simpa using h1) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) (fun h => h3 (by simpa using h))
      simp [takeHex, h2 d (List.mem_cons_self ..), this]

theorem identValueF_spells {s v : List Nat} (h : Spells s v) : ∀ n, s.length ≤ n → identValueF n s = v := by
  induction h with
  | nil => intro n _; cases n <;> rfl
  | @plain c s v hc _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have : identValueF (n + 1) (c :: s) = c :: identValueF n s := by
      rw [identValueF.eq_def]
      split
      · rename_i h; cases h
      · rename_i h; cases h
      · rename_i h; cases h; exact absurd rfl hc
      · rename_i h1 h2 h3; cases h2; cases h3; rfl
    rw [this, ih _ (by simpa using hn)]
  | @simple c s v hc _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [identValueF_simpleEscape _ _ _ hc, ih _ (by simp at hn; omega)]
  | @hex ds e s v h0 h1 h2 he h3 h4 h5 _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ht := takeHex_all 6 ds (e ++ s) h1 h2 h3
    have hs := ih n (by simp at hn; omega)
    cases ds with
    | nil => exact absurd rfl h0
    | cons d ds =>
      simp only [List.cons_append] at ht ⊢
      have hrest : (match e ++ s with
          | 13 :: 10 :: r => r
          | d :: r => if isEscapeWs d then r else d :: r
          | [] => []) = s := by
        cases he with
        | none =>
          cases s with
          | nil => rfl
          | cons c s =>
            have hc := h4 rfl c rfl
            rw [List.nil_append]
            split
            · rename_i h; cases h; exact absurd hc (by decide)
            · rename_i h; cases h; rw [wsB_esc, hc]; rfl
            · rename_i h; cases h
        | crlf => rfl
        | @ws c hc =>
          rw [List.cons_append, List.nil_append]
          split
          · rename_i h; cases h; exact absurd rfl (h5 rfl)
          · rename_i h; cases h; rw [wsB_esc, hc]; rfl
          · rename_i h; cases h
      simp only [identValueF, h2 d (List.mem_cons_self ..), ite_true, ht]
      exact congrArg _ ((congrArg _ hrest).trans hs)

/-- **The value of an identifier is found however it is written** (css.analysis.escapes,
    sec-style-sheet-syntax-identifiers), for every text: each hexadecimal escape is replaced by the
    code point it denotes, and any other escape by the code point after the `\`. -/
theorem identValue_spells {s v : List Nat} (h : Spells s v) : identValue s = v :=
  identValueF_spells h _ (Nat.le_refl _)

/-- An identifier has one value (sec-style-sheet-syntax-identifiers). -/
theorem Spells.unique {s v v' : List Nat} (h : Spells s v) (h' : Spells s v') : v = v' := by
  rw [← identValue_spells h, identValue_spells h']

/-- The hexadecimal digits at the start of a text, at most `n` (sec-style-sheet-syntax-identifiers). -/
theorem hex_prefix : ∀ (n : Nat) (s : List Nat), ∃ ds r, s = ds ++ r ∧ ds.length ≤ n ∧
    (∀ d ∈ ds, Full.isHexDigit d = true) ∧ (ds.length < n → ∀ c, r.head? = some c → Full.isHexDigit c = false) := by
  intro n
  induction n with
  | zero => intro s; exact ⟨[], s, rfl, Nat.le_refl _, by simp, by simp⟩
  | succ n ih =>
    intro s
    cases s with
    | nil => exact ⟨[], [], rfl, by simp, by simp, by simp⟩
    | cons c s =>
      cases hc : Full.isHexDigit c with
      | false => exact ⟨[], c :: s, rfl, by simp, by simp, fun _ d hd => by cases hd; exact hc⟩
      | true =>
        obtain ⟨ds, r, rfl, h1, h2, h3⟩ := ih s
        refine ⟨c :: ds, r, rfl, by simpa using h1, ?_, fun h => h3 (by simpa using h)⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · exact h2 d hd

/-- **Every text has a value** (sec-style-sheet-syntax-identifiers), unless it ends in the middle of an
    escape, as no identifier does: `Spells` covers every way to write an identifier. -/
theorem spells_total : ∀ (n : Nat) (s : List Nat), s.length ≤ n →
    (∃ v, Spells s v) ∨ ∃ a v, s = a ++ [92] ∧ Spells a v := by
  intro n
  induction n with
  | zero => intro s hs; have : s = [] := by cases s <;> simp_all
            subst this; exact .inl ⟨[], .nil⟩
  | succ n ih =>
    intro s hs
    cases s with
    | nil => exact .inl ⟨[], .nil⟩
    | cons c s =>
      by_cases hc : c = 92
      · subst hc
        cases s with
        | nil => exact .inr ⟨[], [], rfl, .nil⟩
        | cons d s =>
          cases hd : Full.isHexDigit d with
          | false =>
            rcases ih s (by simp at hs; omega) with ⟨v, h⟩ | ⟨a, v, rfl, h⟩
            · exact .inl ⟨_, .simple hd h⟩
            · exact .inr ⟨92 :: d :: a, _, rfl, .simple hd h⟩
          | true =>
            obtain ⟨ds, r, hdr, h1, h2, h3⟩ := hex_prefix 6 (d :: s)
            have h0 : ds ≠ [] := by
              rintro rfl
              have := h3 (by simp) d (by rw [← List.nil_append r, ← hdr]; rfl)
              rw [hd] at this; cases this
            -- the white space after the digits
            obtain ⟨e, t, hr, he, h4, h5⟩ : ∃ e t, r = e ++ t ∧ EscEnd e ∧
                (e = [] → ∀ c, t.head? = some c → wsB c = false) ∧ (e = [13] → t.head? ≠ some 10) := by
              cases r with
              | nil => exact ⟨[], [], rfl, .none, by simp, by simp⟩
              | cons x r =>
                cases hx : wsB x with
                | false => exact ⟨[], x :: r, rfl, .none, fun _ c h => by cases h; exact hx, by simp⟩
                | true =>
                  by_cases hcr : x = 13 ∧ r.head? = some 10
                  · obtain ⟨rfl, h⟩ := hcr
                    cases r with
                    | nil => cases h
                    | cons y r => cases h; exact ⟨[13, 10], r, rfl, .crlf, by simp, by simp⟩
                  · refine ⟨[x], r, rfl, .ws hx, by simp, fun h h' => hcr ⟨?_, h'⟩⟩
                    cases h; rfl
            subst hr
            have hlen : t.length ≤ n := by
              have := congrArg List.length hdr
              simp only [List.length_cons, List.length_append] at this hs
              have : 0 < ds.length := List.length_pos_iff.mpr h0
              omega
            rw [hdr]
            rcases ih t hlen with ⟨v, h⟩ | ⟨a, v, rfl, h⟩
            · exact .inl ⟨_, .hex h0 h1 h2 he h3 h4 h5 h⟩
            · refine .inr ⟨92 :: (ds ++ (e ++ a)), _, by simp, .hex h0 h1 h2 he (fun hl c hc => ?_) (fun he' c hc => ?_) (fun he' hc => ?_) h⟩
              · refine h3 hl c ?_
                rw [← List.append_assoc, List.head?_append, hc]; rfl
              · refine h4 he' c ?_
                rw [List.head?_append, hc]; rfl
              · refine h5 he' ?_
                rw [List.head?_append, hc]; rfl
      · rcases ih s (by simpa using hs) with ⟨v, h⟩ | ⟨a, v, rfl, h⟩
        · exact .inl ⟨_, .plain hc h⟩
        · exact .inr ⟨c :: a, _, rfl, .plain hc h⟩

/-- `identValue` finds the value of every text that does not end in `\`
    (sec-style-sheet-syntax-identifiers). -/
theorem spells_identValue {s : List Nat} (h : s.getLast? ≠ some 92) : Spells s (identValue s) := by
  rcases spells_total _ s (Nat.le_refl _) with ⟨v, hv⟩ | ⟨a, v, rfl, _⟩
  · rw [identValue_spells hv]; exact hv
  · simp at h

/-- **The code point of a hexadecimal escape** (css.analysis.escapes, sec-style-sheet-syntax-identifiers):
    the number that the digits write in base 16, or U+FFFD if that is zero, a surrogate or above
    U+10FFFF. -/
theorem hexEscapeValue_cases (ds : List Nat) :
    let v := ds.foldl (fun a c => 16 * a + hexDigitValue c) 0
    ((v = 0 ∨ (0xD800 ≤ v ∧ v ≤ 0xDFFF) ∨ 0x10FFFF < v) → hexEscapeValue ds = 0xFFFD) ∧
      (¬ (v = 0 ∨ (0xD800 ≤ v ∧ v ≤ 0xDFFF) ∨ 0x10FFFF < v) → hexEscapeValue ds = v) := by
  simp only [hexEscapeValue]
  constructor <;> intro h
  · rw [ite_eq_left]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [ite_eq_right]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ## The names of selectors -/

section
variable {X : Ext}

theorem cps_ident (C : Ctx) (i j : Nat) (cs : Forest) :
    identOfC C (.node 178 i j cs) = cpsToString (identValue (C.cps i j)) := rfl

/-- `.` or `#` and an identifier (sec-style-sheet-syntax-selectors). -/
theorem dot_tree {S : Array Nat} {d i j : Nat} {Γ Γ' : Env} {cs : Forest}
    (h : MatchT grammar S X (.seq (.lit [d] false) (.ref 178)) i Γ (some (j, Γ', cs))) :
    ∃ ccs, cs = [.node 178 (i + 1) j ccs] ∧ run S (.ref 178) (i + 1) = some j := by
  obtain ⟨k, _, t₀, t₁, h0, h1, rfl⟩ := t_seq h
  have hr := (t_run rfl h0).1
  rw [run_lit1] at hr
  obtain ⟨_, rfl⟩ := ch_some.mp hr
  obtain ⟨ccs, _, rfl, _⟩ := t_ref (b := rule178) (by decide +kernel) (by decide +kernel) h1
  have h0' : t₀ = [] := by
    cases h0' : t₀ with
    | nil => rfl
    | cons c t =>
      exfalso
      generalize he : Expr.lit [d] false = e at h0
      generalize hr : some (i + 1, _, t₀) = r at h0
      cases h0 <;> cases he
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hr.symm
      cases h; cases h0'
  exact ⟨ccs, by rw [h0']; rfl, (t_run (okE_ref rfl) h1).1⟩

/-- **The name of a class selector is the value of its identifier** (css.analysis.escapes), for every
    text and every parse tree of `CssClassSelector`: if the text after the `.` has the value `v`
    (`Spells`), the class selector of the abstract syntax has the name `v`. -/
theorem class_name (C : Ctx) {i j : Nat} {Γ Γ' : Env} {t : PNode} {v : List Nat}
    (h : MatchT grammar C.S X (.ref NT.CssClassSelector) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (hv : Spells (C.cps (i + 1) j) v) : simpleAltOf C t hc = .class_ (cpsToString v) ⟨i, j⟩ := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule165) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨ccs, rfl, _⟩ := dot_tree hb
  unfold simpleAltOf
  simp +decide only [ite_false, dite_true, ite_true]
  rw [needC_single, cps_ident, identValue_spells hv]

/-- **The name of an id selector is the value of its identifier** (css.analysis.escapes), as
    `class_name`. -/
theorem id_name (C : Ctx) {i j : Nat} {Γ Γ' : Env} {t : PNode} {v : List Nat}
    (h : MatchT grammar C.S X (.ref NT.CssIdSelector) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (hv : Spells (C.cps (i + 1) j) v) : simpleAltOf C t hc = .id (cpsToString v) ⟨i, j⟩ := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule164) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨ccs, rfl, _⟩ := dot_tree hb
  unfold simpleAltOf
  simp +decide only [ite_false, dite_true, ite_true]
  rw [needC_single, cps_ident, identValue_spells hv]

/-- **The name of a type selector is the value of its identifier** (css.analysis.escapes), for every
    text and every parse tree of `CssTypeSelector`, without a namespace prefix: `k` is the end of the
    identifier. -/
theorem type_name (C : Ctx) {i j k : Nat} {Γ Γ' : Env} {t : PNode} {v : List Nat}
    (h : MatchT grammar C.S X (.ref NT.CssTypeSelector) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (hk : run C.S (.ref NT.CssIdentifier) i = some k) (hns : C.S[k]? ≠ some 124)
    (hv : Spells (C.cps i k) v) : simpleAltOf C t hc = .type (cpsToString v) none ⟨i, j⟩ := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule162) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨k', _, t₀, t₁, h0, h1, rfl⟩ := t_seq hb
  have hr := (t_run (okE_ref rfl) h0).1
  rw [show NT.CssIdentifier = 178 from rfl, hr] at hk; cases hk
  obtain ⟨c0, _, rfl, _⟩ := t_ref (b := rule178) (by decide +kernel) (by decide +kernel) h0
  obtain ⟨c1, _, rfl, _⟩ := t_ref (b := rule163) (by decide +kernel) (by decide +kernel) h1
  unfold simpleAltOf
  simp +decide only [ite_false, ite_true]
  unfold typeOf
  have hp : pick? [Label.nt NT.CssTypeSelectorNamespace] ([PNode.node 178 i k c0] ++ [PNode.node 163 k j c1]) =
      some ⟨.node 163 k j c1, by simp, rfl⟩ := by
    simp [pick?, PNode.label, NT.CssTypeSelectorNamespace]
  have hn : (needC hc [.nt NT.CssIdentifier] (by decide)).1 = .node 178 i k c0 := by
    have h1 := (needC hc [.nt NT.CssIdentifier] (by decide)).2
    generalize (needC hc [.nt NT.CssIdentifier] _).1 = x at h1
    obtain ⟨hm, hl⟩ := h1
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rfl
    · revert hl; simp [PNode.label, NT.CssIdentifier]
  simp only [hp, dite_true]
  have hat : (C.at? k == some 124) = false := by
    simpa [Ctx.at?] using hns
  simp only [PNode.start, hat, Bool.false_eq_true, ite_false]
  rw [hn, cps_ident, identValue_spells hv]

/-- **With a namespace prefix, both names are the values of their identifiers** (css.analysis.escapes):
    for `ns|name`, as `type_name`. -/
theorem type_name_ns (C : Ctx) {i j k : Nat} {Γ Γ' : Env} {t : PNode} {v w : List Nat}
    (h : MatchT grammar C.S X (.ref NT.CssTypeSelector) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (hk : run C.S (.ref NT.CssIdentifier) i = some k) (hns : C.S[k]? = some 124) (hst : C.S[k + 1]? ≠ some 42)
    (hw : Spells (C.cps i k) w) (hv : Spells (C.cps (k + 1) j) v) :
    simpleAltOf C t hc = .type (cpsToString v) (some (cpsToString w)) ⟨i, j⟩ := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule162) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨k', _, t₀, t₁, h0, h1, rfl⟩ := t_seq hb
  have hr := (t_run (okE_ref rfl) h0).1
  rw [show NT.CssIdentifier = 178 from rfl, hr] at hk; cases hk
  obtain ⟨c0, _, rfl, _⟩ := t_ref (b := rule178) (by decide +kernel) (by decide +kernel) h0
  obtain ⟨c1, _, rfl, h1b⟩ := t_ref (b := rule163) (by decide +kernel) (by decide +kernel) h1
  have hc1 : ∃ c2, c1 = [.node 178 (k + 1) j c2] := by
    rcases t_choice h1b with h2 | ⟨_, h2⟩
    · obtain ⟨p, _, t₀, t₁, h3, h4, rfl⟩ := t_seq h2
      have hr := (t_run rfl h3).1
      rw [run_lit1] at hr
      obtain ⟨_, rfl⟩ := ch_some.mp hr
      rcases t_choice h4 with h5 | ⟨_, h5⟩
      · have hr := (t_run rfl h5).1
        rw [run_lit1] at hr
        exact absurd (ch_some.mp hr).1 hst
      · exact (dot_tree (MatchT.seqOk h3 h5)).imp fun _ h => h.1
    · exfalso
      have hr := (t_run (by decide +kernel) h2).1
      rw [run_not (by decide +kernel), run_lit1, ch_eq hns] at hr
      simp at hr
  obtain ⟨c2, rfl⟩ := hc1
  unfold simpleAltOf
  simp +decide only [ite_false, ite_true]
  unfold typeOf
  have hp : pick? [Label.nt NT.CssTypeSelectorNamespace] ([PNode.node 178 i k c0] ++ [PNode.node 163 k j [.node 178 (k + 1) j c2]]) =
      some ⟨.node 163 k j [.node 178 (k + 1) j c2], by simp, rfl⟩ := by
    simp [pick?, PNode.label, NT.CssTypeSelectorNamespace]
  have hn : (needC hc [.nt NT.CssIdentifier] (by decide)).1 = .node 178 i k c0 := by
    have h1 := (needC hc [.nt NT.CssIdentifier] (by decide)).2
    generalize (needC hc [.nt NT.CssIdentifier] _).1 = x at h1
    obtain ⟨hm, hl⟩ := h1
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rfl
    · revert hl; simp [PNode.label, NT.CssIdentifier]
  have hq : pick? [Label.nt NT.CssIdentifier] [PNode.node 178 (k + 1) j c2] =
      some ⟨.node 178 (k + 1) j c2, by simp, rfl⟩ := by
    simp [pick?, PNode.label, NT.CssIdentifier]
  simp only [hp, dite_true]
  have hat : (C.at? k == some 124) = true := by
    simp [Ctx.at?, hns]
  simp only [PNode.start, hat, ite_true, PNode.children, hq]
  rw [hn, cps_ident, cps_ident, identValue_spells hv, identValue_spells hw]

/-- **With the prefix `*|`, the name is the value of its identifier** (css.analysis.escapes): for
    `*|name` (`CssUniversalSelector`), a type selector with the name `name`, as `type_name_ns`. -/
theorem any_ns_name (C : Ctx) {i j : Nat} {Γ Γ' : Env} {t : PNode} {v : List Nat}
    (h : MatchT grammar C.S X (.ref NT.CssUniversalSelector) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (hns : C.S[i + 1]? = some 124) (hst : C.S[i + 2]? ≠ some 42)
    (hv : Spells (C.cps (i + 2) j) v) :
    simpleAltOf C t hc = .type (cpsToString v) (some "*") ⟨i, j⟩ := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule161) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨k, _, t₀, t₁, h0, h1, rfl⟩ := t_seq hb
  have hr := (t_run rfl h0).1
  rw [run_lit1] at hr
  obtain ⟨_, rfl⟩ := ch_some.mp hr
  have h0' : t₀ = [] := by
    cases h0' : t₀ with
    | nil => rfl
    | cons c t =>
      exfalso
      generalize he : Expr.lit [42] false = e at h0
      generalize hr : some (i + 1, _, t₀) = r at h0
      cases h0 <;> cases he
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hr.symm
      cases h; cases h0'
  subst h0'
  obtain ⟨c1, _, rfl, h1b⟩ := t_ref (b := rule163) (by decide +kernel) (by decide +kernel) h1
  have hc1 : ∃ c2, c1 = [.node 178 (i + 2) j c2] := by
    rcases t_choice h1b with h2 | ⟨_, h2⟩
    · obtain ⟨p, _, t₀, t₁, h3, h4, rfl⟩ := t_seq h2
      have hr := (t_run rfl h3).1
      rw [run_lit1] at hr
      obtain ⟨_, rfl⟩ := ch_some.mp hr
      rcases t_choice h4 with h5 | ⟨_, h5⟩
      · have hr := (t_run rfl h5).1
        rw [run_lit1] at hr
        exact absurd (ch_some.mp hr).1 hst
      · exact (dot_tree (MatchT.seqOk h3 h5)).imp fun _ h => h.1
    · exfalso
      have hr := (t_run (by decide +kernel) h2).1
      rw [run_not (by decide +kernel), run_lit1, ch_eq hns] at hr
      simp at hr
  obtain ⟨c2, rfl⟩ := hc1
  unfold simpleAltOf
  simp +decide only [ite_false, ite_true]
  unfold typeOf
  have hp : pick? [Label.nt NT.CssTypeSelectorNamespace] ([] ++ [PNode.node 163 (i + 1) j [.node 178 (i + 2) j c2]]) =
      some ⟨.node 163 (i + 1) j [.node 178 (i + 2) j c2], by simp, rfl⟩ := by
    simp [pick?, PNode.label, NT.CssTypeSelectorNamespace]
  have hq : pick? [Label.nt NT.CssIdentifier] [PNode.node 178 (i + 2) j c2] =
      some ⟨.node 178 (i + 2) j c2, by simp, rfl⟩ := by
    simp [pick?, PNode.label, NT.CssIdentifier]
  simp only [hp]
  have hat : (C.at? (i + 1) == some 124) = true := by simp [Ctx.at?, hns]
  simp +decide only [PNode.start, hat, ite_true, PNode.children, hq, dite_false]
  rw [cps_ident, identValue_spells hv]

/-- **The name of an attribute selector is the value of its identifier** (css.analysis.escapes), for
    every text and every parse tree of `CssAttributeSelector`: the identifier goes from `a`, after
    `[` and white space, to `b`. -/
theorem attribute_name (C : Ctx) {i j a b : Nat} {Γ Γ' : Env} {t : PNode} {v : List Nat}
    (h : MatchT grammar C.S X (.ref NT.CssAttributeSelector) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (ha : WsRun C.S (i + 1) a) (hb : run C.S (.ref NT.CssIdentifier) a = some b)
    (hv : Spells (C.cps a b) v) :
    ∃ m val flags, simpleAltOf C t hc = .attribute (cpsToString v) m val flags ⟨i, j⟩ := by
  obtain ⟨cs, _, e, hm⟩ := t_ref (b := rule169) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  -- the only identifier among the children
  have key : ∀ c ∈ cs, [Label.nt 178].contains c.label = true → ∃ ccs, c = .node 178 a b ccs := by
    intro c hcm hl
    obtain ⟨p, _, t₀, _, h0, hA, rfl⟩ := t_seq hm
    have q0 := quiet_forest (L := [.nt 178]) h0 rfl _ rfl
    have r0 := (t_run rfl h0).1
    rw [run_lit1] at r0
    obtain ⟨_, rfl⟩ := ch_some.mp r0
    obtain ⟨p, _, t₁, _, h1, hB, rfl⟩ := t_seq hA
    have q1 := quiet_forest (L := [.nt 178]) h1 (by decide +kernel) _ rfl
    have r1 := (t_run (okE_ref rfl) h1).1
    rw [(ws_iff _ _).mpr ha] at r1; cases r1
    obtain ⟨p, _, t₂, t₃, h2, h3, rfl⟩ := t_seq hB
    have q3 := quiet_forest (L := [.nt 178]) h3 (by decide +kernel) _ rfl
    have r2 := (t_run (okE_ref rfl) h2).1
    rw [show (178 : Nat) = NT.CssIdentifier from rfl, hb] at r2; cases r2
    rcases List.mem_append.mp hcm with hcm | hcm
    · rw [quiet_nil q0 hcm] at hl; cases hl
    · rcases List.mem_append.mp hcm with hcm | hcm
      · rw [quiet_nil q1 hcm] at hl; cases hl
      · rcases List.mem_append.mp hcm with hcm | hcm
        · obtain ⟨ccs, _, rfl, _⟩ := mem_ref (b := rule178) (by decide +kernel) (by decide +kernel) h2 hcm
          exact ⟨ccs, rfl⟩
        · rw [quiet_nil q3 hcm] at hl; cases hl
  unfold simpleAltOf
  simp +decide only [ite_false, ite_true]
  unfold attributeOf
  simp only [dite_true]
  have hn := (needC hc [.nt NT.CssIdentifier] (by decide)).2
  obtain ⟨ccs, hn⟩ := key _ hn.1 hn.2
  have hname : identOfC C (needC hc [.nt NT.CssIdentifier] (by decide)).1 = cpsToString v := by
    rw [hn, cps_ident, identValue_spells hv]
  rw [hname]
  exact ⟨_, _, _, rfl⟩

end

end SvelteSyntax.Pkg17Styling01
