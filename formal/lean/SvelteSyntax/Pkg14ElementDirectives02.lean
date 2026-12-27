/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: Match of `UseDirective`,
  `ClassDirective`, `StyleDirective` and `AttachTag`, and the item of the abstract syntax that the
  construction gives for them (sec-use-directive-syntax, sec-class-directive-syntax,
  sec-style-directive-syntax, sec-attach-tag-syntax).

  `PartChar`, `Mods`, `Head`, `ValuePart` and `AttachText` state the shape of these texts in the
  words of the clauses. `dir_accepted` and `attach_accepted` prove that every text that one of the
  productions matches is an item of its start tag, with the item that the clause describes, for
  every source text and all answers of the external nonterminals: use.syntax, class.syntax,
  style.syntax and attach.syntax as far as the grammar decides them. The other theorems are the
  forms that the clauses name: white space around `=`, the quoted single expression, white space
  in an attach tag. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg91AnnexBLegacy01

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteSyntax SvelteCore Generated Build Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run NameChar nameRanges nameRanges_iff Known Agrees known fails mt_ref mt_ws
  mt_lit_some mt_lit_none litAt_one litAt_head agrees_lit ws_run_exists ref_env quoteCls
  mt_not_quote hidden_value Braced ValueEnd bracedNode value_unquoted value_quoted quoteCp exprOf
  exprLeaf attrValue_unquoted attrValue_quoted ItemAt expressionOf valueOf)

/-! ## The three directives -/

/-- The three directives of chapter 14 with the same production: `use:`, `class:` and `style:`. -/
inductive Dir where
  | use
  | class_
  | style
deriving DecidableEq

/-- The code points of the prefix. -/
def Dir.cps : Dir → List Nat
  | .use => [117, 115, 101, 58]
  | .class_ => [99, 108, 97, 115, 115, 58]
  | .style => [115, 116, 121, 108, 101, 58]

/-- The number of code points of the prefix. -/
def Dir.len (D : Dir) : Nat := D.cps.length

/-- The nonterminal of the directive. -/
def Dir.nt : Dir → Nat
  | .use => NT.UseDirective
  | .class_ => NT.ClassDirective
  | .style => NT.StyleDirective

/-- The nonterminal of its name parts. -/
def Dir.part : Dir → Nat
  | .use => NT.UseDirectiveNamePart
  | .class_ => NT.ClassDirectiveNamePart
  | .style => NT.StyleDirectiveNamePart

/-- The nonterminal of its value. -/
def Dir.value : Dir → Nat
  | .use => NT.UseDirectiveValue
  | .class_ => NT.ClassDirectiveValue
  | .style => NT.StyleDirectiveValue

/-- The kind of the directive in the abstract syntax. -/
def Dir.kind : Dir → DirectiveKind
  | .use => .use
  | .class_ => .class_
  | .style => .style

theorem Dir.cps_eq (D : Dir) :
    D.cps = stringToCps (match D with | .use => "use:" | .class_ => "class:" | .style => "style:") := by
  cases D <;> decide +kernel

/-- The class of a name part, from the generated production (sec-use-directive-syntax). -/
def partRanges : List (Nat × Nat) :=
  match rule108 with
  | .star (.cls true rs) => rs
  | _ => []

/-- A code point of a name part (sec-use-directive-syntax, sec-class-directive-syntax,
    sec-style-directive-syntax): one of an attribute name, other than `|`. -/
def PartChar (c : Nat) : Prop := NameChar c ∧ c ≠ 124

theorem partRanges_iff (c : Nat) : inRanges c partRanges = false ↔ PartChar c := by
  have h : inRanges c partRanges = (inRanges c nameRanges || (c == 124)) := by
    rw [Bool.eq_iff_iff]
    simp only [inRanges, partRanges, nameRanges, rule108, rule60, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  rw [h, Bool.or_eq_false_iff, nameRanges_iff]
  simp [PartChar]

theorem Dir.rule_eq {D : Dir} : grammar.rules[D.nt]? = some (.seq (.lit D.cps false)
    (.seq (.ref D.part) (.seq (.star (.seq (.lit [124] false) (.ref D.part))) (.ref D.value)))) := by
  cases D <;> decide +kernel

theorem Dir.part_eq {D : Dir} : grammar.rules[D.part]? = some (.star (.cls true partRanges)) := by
  cases D <;> decide +kernel

theorem Dir.value_eq {D : Dir} : grammar.rules[D.value]? = some (.choice
    (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))))
    (.not (.seq (.ref 0) quoteCls))) := by
  cases D <;> decide +kernel

theorem Dir.visible {D : Dir} : grammar.hidden D.nt = false ∧ grammar.hidden D.part = false ∧
    grammar.hidden D.value = false := by cases D <;> decide +kernel

/-! ## The shape of the texts -/

/-- The modifiers after a name part that ends at `n` (sec-use-directive-syntax): for each `|`, the
    longest run of part code points after it; the last one ends at `m`. -/
inductive Mods (S : Array Nat) : Nat → Nat → List (Nat × Nat) → Prop
  | nil {n : Nat} : S[n]? ≠ some 124 → Mods S n n []
  | cons {n k m : Nat} {ms : List (Nat × Nat)} : S[n]? = some 124 → Run PartChar S (n + 1) k →
      Mods S k m ms → Mods S n m ((n + 1, k) :: ms)

/-- The start of a directive at `i` (sec-use-directive-syntax, sec-class-directive-syntax,
    sec-style-directive-syntax): the prefix, the name `S[i + D.len, n)`, and the modifiers `ms`,
    each after a `|`, up to `m`. -/
structure Head (D : Dir) (S : Array Nat) (i n m : Nat) (ms : List (Nat × Nat)) : Prop where
  prefixed : litAt S false D.cps i = true
  name : Run PartChar S (i + D.len) n
  mods : Mods S n m ms

/-- The value of the directive, from the end `m` of its name parts: `S[m, j)`. -/
inductive ValuePart (S : Array Nat) (X : Ext) (Γ : Env) (m j : Nat) : Forest → Prop
  /-- Optional white space, `=`, optional white space, and an `AttributeValue` on `S[v, j)`. -/
  | value {w v : Nat} {cs : Forest} : WsRun S m w → S[w]? = some 61 → WsRun S (w + 1) v →
      MatchT grammar S X (.ref NT.AttributeValue) v Γ
        (some (j, Γ, [.node NT.AttributeValue v j cs])) →
      ValuePart S X Γ m j [.node NT.AttributeValue v j cs]
  /-- No value: the directive ends with its name parts; no `=` with an `AttributeValue` and no
      quote follows, also not after white space. -/
  | none {w : Nat} : j = m → WsRun S m w → S[w]? ≠ some 34 → S[w]? ≠ some 39 →
      (S[w]? = some 61 → ∀ v, WsRun S (w + 1) v →
        MatchT grammar S X (.ref NT.AttributeValue) v Γ none) →
      ValuePart S X Γ m j []

/-- The nodes of the modifiers. -/
def modForest (D : Dir) (ms : List (Nat × Nat)) : Forest := ms.map fun p => .node D.part p.1 p.2 []

/-- The children of the node of a directive. -/
def dirForest (D : Dir) (i n m j : Nat) (ms : List (Nat × Nat)) (vs : Forest) : Forest :=
  .node D.part (i + D.len) n [] :: (modForest D ms ++ [.node D.value m j vs])

section
variable {D : Dir} {S : Array Nat} {X : Ext}

theorem part_star (i : Nat) (Γ : Env) : ∃ n, Run PartChar S i n ∧
    MatchT grammar S X (.star (.cls true partRanges)) i Γ (some (n, Γ, [])) := by
  have hc := MatchT.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := partRanges) (i := i) (Γ := Γ)
  by_cases h : ∃ c, S[i]? = some c ∧ PartChar c
  · obtain ⟨c, hs, hn⟩ := h
    have hi : i < S.size := (Array.getElem?_eq_some_iff.mp hs).1
    obtain ⟨n, hr, hm⟩ := part_star (i + 1) Γ
    refine ⟨n, ⟨Nat.le_of_succ_le hr.1, fun k h1 h2 => ?_, hr.2.2⟩, ?_⟩
    · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · exact hr.2.1 k h3 h2
      · exact ⟨c, hs, hn⟩
    · have hc' : MatchT grammar S X (.cls true partRanges) i Γ (some (i + 1, Γ, [])) := by
        simpa [clsStep, hs, (partRanges_iff c).mpr hn] using hc
      simpa using MatchT.starStep hc' hm
  · refine ⟨i, ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩, .starDone ?_⟩
    have hs : clsStep S true partRanges i = none := by
      unfold clsStep
      split
      · rename_i c hc
        cases hr : inRanges c partRanges
        · exact absurd ⟨c, hc, (partRanges_iff c).mp hr⟩ h
        · rfl
      · rfl
    simpa [hs] using hc
termination_by S.size - i

/-- Match of a name part: the longest run of part code points, which can be empty. -/
theorem mt_part {i n : Nat} (Γ : Env) (h : Run PartChar S i n) :
    MatchT grammar S X (.ref D.part) i Γ (some (n, Γ, [.node D.part i n []])) := by
  obtain ⟨n', hr, hm⟩ := part_star (S := S) (X := X) i Γ
  obtain rfl := hr.unique h
  simpa using mt_ref Dir.part_eq Dir.visible.2.1 hm

theorem mods_exist (n : Nat) (Γ : Env) : ∃ m ms, Mods S n m ms ∧
    MatchT grammar S X (.star (.seq (.lit [124] false) (.ref D.part))) n Γ
      (some (m, Γ, modForest D ms)) := by
  by_cases h : S[n]? = some 124
  · have hi : n < S.size := (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨k, hk, -⟩ := part_star (S := S) (X := X) (n + 1) Γ
    have hlt : S.size - k < S.size - n := by have := hk.1; omega
    obtain ⟨m, ms, hm, ht⟩ := mods_exist k Γ
    refine ⟨m, _, .cons h hk hm, ?_⟩
    simpa [modForest] using MatchT.starStep
      (.seqOk (mt_lit_some Γ (litAt_one.mpr h)) (mt_part (D := D) Γ hk)) ht
  · exact ⟨n, [], .nil h, .starDone (.seqFail (mt_lit_none Γ (litAt_head h)))⟩
termination_by S.size - n

theorem Mods.unique {n m m' : Nat} {ms ms' : List (Nat × Nat)} (h : Mods S n m ms)
    (h' : Mods S n m' ms') : m = m' ∧ ms = ms' := by
  induction h generalizing m' ms' with
  | nil h =>
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | cons h2 => exact absurd h2 h
  | cons h hr _ ih =>
    cases h' with
    | nil h2 => exact absurd h h2
    | cons _ hr' hm' =>
      obtain rfl := hr.unique hr'
      obtain ⟨rfl, rfl⟩ := ih hm'
      exact ⟨rfl, rfl⟩

theorem mt_mods {n m : Nat} {ms : List (Nat × Nat)} (Γ : Env) (h : Mods S n m ms) :
    MatchT grammar S X (.star (.seq (.lit [124] false) (.ref D.part))) n Γ
      (some (m, Γ, modForest D ms)) := by
  obtain ⟨m', ms', h', ht⟩ := mods_exist (D := D) (S := S) (X := X) n Γ
  obtain ⟨rfl, rfl⟩ := h.unique h'
  exact ht

/-- Match of the value rule on a value part. -/
theorem mt_value {m j : Nat} {Γ : Env} {vs : Forest} (h : ValuePart S X Γ m j vs) :
    MatchT grammar S X (.ref D.value) m Γ (some (j, Γ, [.node D.value m j vs])) := by
  refine (?_ : MatchT grammar S X _ _ _ _)
  cases h with
  | @value w v cs h0 h1 h2 h3 =>
    have := mt_ref (n := D.value) Dir.value_eq Dir.visible.2.2 (.choiceOk
      (.seqOk (mt_ws Γ h0) (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) h3))))
    simpa using this
  | @none w hj h0 h1 h2 h3 =>
    subst hj
    have hq : MatchT grammar S X quoteCls w Γ none := by
      have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := [(34, 34), (39, 39)]) (i := w) (Γ := Γ)
      have hs : clsStep S false [(34, 34), (39, 39)] w = Option.none := by
        unfold clsStep
        split
        · rename_i c hc
          have a : c ≠ 34 := by rintro rfl; exact h1 hc
          have b : c ≠ 39 := by rintro rfl; exact h2 hc
          have : inRanges c [(34, 34), (39, 39)] = false := by
            simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
              Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          simp [this]
        · rfl
      simpa [hs, quoteCls] using this
    have h4 : MatchT grammar S X (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) w Γ none := by
      by_cases h4 : S[w]? = some 61
      · obtain ⟨v, hv⟩ := ws_run_exists S (w + 1)
        have h := MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h4))
          (.seqOk (mt_ws Γ hv) (h3 h4 v hv))
        simpa using h
      · exact .seqFail (mt_lit_none Γ (litAt_head h4))
    have h5 : MatchT grammar S X (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62)))) j Γ none := by
      simpa using MatchT.seqOk (mt_ws Γ h0) h4
    have h6 : MatchT grammar S X (.seq (.ref 0) quoteCls) j Γ none := by
      simpa using MatchT.seqOk (mt_ws Γ h0) hq
    have h7 : MatchT grammar S X (.not (.seq (.ref 0) quoteCls)) j Γ (some (j, Γ, [])) := by
      simpa using MatchT.not h6
    simpa using mt_ref (n := D.value) Dir.value_eq Dir.visible.2.2 (.choiceNext h5 h7)

/-- A directive that is not at its prefix does not match. -/
theorem dir_none {i : Nat} {Γ : Env} (h : litAt S false D.cps i = false) :
    MatchT grammar S X (.ref D.nt) i Γ none :=
  mt_ref Dir.rule_eq Dir.visible.1 (.seqFail (mt_lit_none Γ h))

/-- **Match of the three productions succeeds on every text of their shape**, with any white
    space before and after `=`. -/
theorem mt_dir {i n m j : Nat} {ms : List (Nat × Nat)} {Γ : Env} {vs : Forest}
    (h : Head D S i n m ms) (hv : ValuePart S X Γ m j vs) :
    MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, [.node D.nt i j (dirForest D i n m j ms vs)])) := by
  have := mt_ref (n := D.nt) Dir.rule_eq Dir.visible.1 (.seqOk (mt_lit_some (X := X) Γ h.prefixed)
    (.seqOk (mt_part Γ h.name) (.seqOk (mt_mods Γ h.mods) (mt_value hv))))
  simpa [dirForest, Dir.len] using this

/-- The value of a directive exists unless a quote follows its name. -/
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
    have hvs : v ≤ S.size := by
      rcases Nat.lt_or_ge (w + 1) v with h | h
      · obtain ⟨c, hc, _⟩ := hv.2.1 (v - 1) (by omega) (by omega)
        have := (Array.getElem?_eq_some_iff.mp hc).1; omega
      · have := (Array.getElem?_eq_some_iff.mp h3).1; omega
    obtain ⟨r, hr, _⟩ := Match.total grammar_wellFormed hX (n := NT.AttributeValue)
      (by decide +kernel) hvs Γ
    obtain ⟨r', hr', _⟩ := hr.toMatchT
    match r', hr' with
    | none, hr' => exact ⟨m, [], .none rfl hw h1 h2 (fun _ v' hv' => hv.unique hv' ▸ hr')⟩
    | some (j, Γ', ts), hr' =>
      obtain ⟨cs, rfl⟩ := MatchT.ref_forest hr' hidden_value rfl
      obtain rfl : Γ' = Γ := ref_env hr' rfl
      exact ⟨j, _, .value hw h3 hv hr'⟩
  · exact ⟨m, [], .none rfl hw h1 h2 (fun h => absurd h h3)⟩

theorem value_quote {m w : Nat} {Γ : Env} (hw : WsRun S m w) (hq : S[w]? = some 34 ∨ S[w]? = some 39) :
    MatchT grammar S X (.ref D.value) m Γ none := by
  have h61 : S[w]? ≠ some 61 := by rcases hq with h | h <;> simp [h]
  have h5 : MatchT grammar S X (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62)))) m Γ none := by
    simpa using MatchT.seqOk (mt_ws Γ hw) (.seqFail (mt_lit_none Γ (litAt_head h61)))
  have hc : MatchT grammar S X quoteCls w Γ (some (w + 1, Γ, [])) := by
    have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := [(34, 34), (39, 39)]) (i := w) (Γ := Γ)
    have hs : clsStep S false [(34, 34), (39, 39)] w = some (w + 1) := by
      rcases hq with h | h <;> simp [clsStep, h, inRanges]
    simpa [hs, quoteCls] using this
  have h7 : MatchT grammar S X (.not (.seq (.ref 0) quoteCls)) m Γ none := by
    simpa using MatchT.not (MatchT.seqOk (mt_ws Γ hw) hc)
  exact mt_ref (n := D.value) Dir.value_eq Dir.visible.2.2 (.choiceNext h5 h7)

/-- **Every match of the three productions has that shape**: the prefix, the name, the modifiers
    and the value part. -/
theorem dir_shape (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ', ts))) :
    ∃ n m ms vs, Head D S i n m ms ∧ ValuePart S X Γ m j vs ∧ Γ' = Γ ∧
      ts = [.node D.nt i j (dirForest D i n m j ms vs)] := by
  by_cases hp : litAt S false D.cps i = true
  · obtain ⟨n, hn, -⟩ := part_star (S := S) (X := X) (i + D.len) Γ
    obtain ⟨m, ms, hms, -⟩ := mods_exist (D := D) (S := S) (X := X) n Γ
    rcases valuePart_exists m hX Γ with ⟨j', vs, hv⟩ | ⟨w, hw, hq⟩
    · have := (mt_dir ⟨hp, hn, hms⟩ hv).det h
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨n, m, ms, vs, ⟨hp, hn, hms⟩, hv, rfl, rfl⟩
    · exfalso
      have h1 := mt_ref (n := D.nt) Dir.rule_eq Dir.visible.1 (.seqOk (mt_lit_some (X := X) Γ hp)
        (.seqOk (mt_part Γ hn) (.seqOk (mt_mods Γ hms) (value_quote hw hq))))
      cases h1.det h
  · have hp : litAt S false D.cps i = false := by simpa using hp
    cases (dir_none (X := X) (Γ := Γ) hp).det h

/-! ## From the directive to the item of the start tag -/

/-- The path of nodes from a `StartTagItem` to its directive. -/
def itemNode (D : Dir) (i j : Nat) (cs : Forest) : PNode :=
  .node NT.StartTagItem i j [.node NT.Directive i j [.node D.nt i j cs]]

/-- **A start tag item that begins with one of the directives is that directive**
    (sec-attributes-syntax, sec-directives): no earlier alternative of `StartTagItem` or of
    `Directive` matches there. -/
theorem mt_item {i j : Nat} {Γ : Env} {cs : Forest}
    (h : MatchT grammar S X (.ref D.nt) i Γ (some (j, Γ, [.node D.nt i j cs]))) :
    MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [itemNode D i j cs])) := by
  have hp : litAt S false D.cps i = true := by
    cases hp : litAt S false D.cps i
    · cases (dir_none (X := X) (Γ := Γ) hp).det h
    · rfl
  have hag : Agrees { cps := D.cps, ends := false, ext := fun _ _ => none } S X i :=
    ⟨agrees_lit hp, fun _ _ _ h => by cases h⟩
  have f : ∀ e : Expr, known grammar { cps := D.cps, ends := false, ext := fun _ _ => none } 40 e 0 =
      some none → MatchT grammar S X e i Γ none := fun e he => fails (o := 0) hag he Γ
  have h94 : MatchT grammar S X (.ref NT.Directive) i Γ
      (some (j, Γ, [.node NT.Directive i j [.node D.nt i j cs]])) := by
    cases D with
    | use =>
      exact mt_ref (b := rule94) (by decide +kernel) (by decide +kernel)
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel)) (.choiceOk h)))))
    | class_ =>
      exact mt_ref (b := rule94) (by decide +kernel) (by decide +kernel)
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel)) (.choiceOk h)))
    | style =>
      exact mt_ref (b := rule94) (by decide +kernel) (by decide +kernel)
        (.choiceNext (f _ (by decide +kernel)) (.choiceNext (f _ (by decide +kernel))
        (.choiceNext (f _ (by decide +kernel)) (.choiceOk h))))
  have := mt_ref (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel)
    (.choiceNext (f _ (by cases D <;> decide +kernel)) (.choiceNext (f _ (by cases D <;> decide +kernel))
      (.choiceNext (f _ (by cases D <;> decide +kernel)) (.choiceOk h94))))
  simpa [itemNode] using this
end

/-- The directive that the clauses describe for a text with this head and value: the name is the
    first name part, the modifiers are the following ones in source order. Without a name,
    the span of the name is that of the keyword and its `:`. -/
def directiveOf (D : Dir) (C : Build.Ctx) (i n j : Nat) (ms : List (Nat × Nat))
    (value : Option AttrValue) : Directive :=
  { kind := D.kind, name := C.str (i + D.len) n, modifiers := ms.map fun p => C.str p.1 p.2, value,
    nameSpan := if i + D.len < n then ⟨i + D.len, n⟩ else ⟨i, i + D.len⟩, span := ⟨i, j⟩ }

theorem picks_val (ls : List Label) : ∀ cs : Forest,
    (picks ls cs).map (·.1) = cs.filter (ls.contains ·.label)
  | [] => rfl
  | c :: cs => by
    unfold picks
    dsimp only
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.map_map, ← picks_val ls cs]; rfl
    · rw [List.map_map, ← picks_val ls cs]; rfl

theorem pick?_last (ls : List Label) (v : PNode) (hv : ls.contains v.label = true) :
    ∀ cs : Forest, (∀ c ∈ cs, ls.contains c.label = false) →
      ∃ h, pick? ls (cs ++ [v]) = some ⟨v, h⟩
  | [], _ => ⟨⟨List.mem_cons_self, hv⟩, dite_eq_left hv⟩
  | c :: cs, h => by
    obtain ⟨hm, ih⟩ := pick?_last ls v hv cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    refine ⟨⟨List.mem_cons_of_mem _ hm.1, hv⟩, ?_⟩
    have hc := h c List.mem_cons_self
    simp only [List.cons_append, pick?]
    rw [dite_eq_right (by rw [hc]; decide), ih]
    rfl

theorem Dir.part_label (D : Dir) : ([.nt D.part] : List Label).contains (.nt D.part) = true ∧
    ([.nt D.part] : List Label).contains (.nt D.value) = false ∧
    ([.nt D.value] : List Label).contains (.nt D.part) = false ∧
    ([.nt D.value] : List Label).contains (.nt D.value) = true := by
  cases D <;> decide

/-- **The item of the abstract syntax is the directive of the clause** (sec-use-directive-syntax,
    sec-class-directive-syntax, sec-style-directive-syntax): its name is the first name part, its
    modifiers are the following ones, and its value is that of the `AttributeValue` match, absent
    when the value matched the empty text. -/
theorem attrItem_dir {D : Dir} {C : Build.Ctx} {X : Ext} {Γ : Env} {i n m j : Nat}
    {ms : List (Nat × Nat)} {vs : Forest} (hb : ValuePart C.S X Γ m j vs)
    (h : Ok (itemNode D i j (dirForest D i n m j ms vs))) (hv : ∀ c ∈ vs, Ok c) :
    attrItem C (itemNode D i j (dirForest D i n m j ms vs)) h =
      some (.directive (directiveOf D C i n j ms (valueOf C vs hv))) := by
  have hd : ∃ h', attrItem C (itemNode D i j (dirForest D i n m j ms vs)) h =
      (directive C (.node D.nt i j (dirForest D i n m j ms vs)) h').map .directive := by
    refine ⟨child_ok (child_ok h List.mem_cons_self) List.mem_cons_self, ?_⟩
    cases D <;> rfl
  obtain ⟨h', hd⟩ := hd
  rw [hd]
  obtain ⟨l1, l2, l3, l4⟩ := D.part_label
  have hp : (picks [.nt D.part] (dirForest D i n m j ms vs)).map (·.1) =
      .node D.part (i + D.len) n [] :: modForest D ms := by
    rw [picks_val, dirForest, List.filter_cons]
    rw [ite_eq_left (by exact l1), List.filter_append]
    rw [List.filter_eq_self.mpr, List.filter_cons, ite_eq_right (by rw [show ([.nt D.part] : List Label).contains (PNode.label (.node D.value m j vs)) = false from l2]; decide)]
    · simp
    · intro c hc
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
      exact l1
  obtain ⟨hv1, hv2⟩ := pick?_last [.nt D.value] (.node D.value m j vs) l4
    (.node D.part (i + D.len) n [] :: modForest D ms) (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact l3
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
        exact l3)
  have key : directive C (.node D.nt i j (dirForest D i n m j ms vs)) h' = some
      { kind := D.kind
        name := (((picks [.nt D.part] (dirForest D i n m j ms vs)).head?.map (·.1)).map C.textOf).getD ""
        modifiers := ((picks [.nt D.part] (dirForest D i n m j ms vs)).drop 1).map (C.textOf ·.1)
        value := (pick? [.nt D.value] (dirForest D i n m j ms vs)).bind fun v =>
          optValue C v.1.children (fun c hm => by
            have hv := child_ok h' v.2.1
            match hv' : v.1, hv with
            | .node _ _ _ vcs, hv => exact child_ok hv (by simpa [hv', PNode.children] using hm)
            | .ext _ _ _, _ => simp [hv', PNode.children] at hm)
        nameSpan := (((picks [.nt D.part] (dirForest D i n m j ms vs)).head?.map (·.1)).map (nameSpanOf i)).getD ⟨i, i⟩
        span := ⟨i, j⟩ } := by
    cases D <;> rfl
  rw [key]
  have e1 : (picks [.nt D.part] (dirForest D i n m j ms vs)).head?.map (·.1) =
      some (.node D.part (i + D.len) n []) := by
    rw [← List.head?_map, hp]; rfl
  have e2 : ((picks [.nt D.part] (dirForest D i n m j ms vs)).drop 1).map (C.textOf ·.1) =
      ms.map fun p => C.str p.1 p.2 := by
    have : ((picks [.nt D.part] (dirForest D i n m j ms vs)).drop 1).map (C.textOf ·.1) =
        (((picks [.nt D.part] (dirForest D i n m j ms vs)).map (·.1)).drop 1).map C.textOf := by
      rw [← List.map_drop, List.map_map]; rfl
    rw [this, hp]
    simp only [List.drop_succ_cons, List.drop_zero, modForest, List.map_map]
    rfl
  have e3 : pick? [.nt D.value] (dirForest D i n m j ms vs) = some ⟨.node D.value m j vs, hv1⟩ := hv2
  rw [e1, e2, e3]
  have e4 : ∀ hv', optValue C vs hv' = valueOf C vs hv := by
    intro hv'
    cases hb with
    | value _ _ _ _ => rfl
    | none _ _ _ _ _ => rfl
  simp only [Option.map_some, Option.bind_some, Option.getD_some]
  refine congrArg some (congrArg AttrItem.directive ?_)
  unfold directiveOf
  congr 1
  exact e4 _

/-! ## The attach tag -/

/-- `S[i, p)` is an attach tag (sec-attach-tag-syntax): `{`, optional white space, `@attach`, at
    least one white space code point, the match `S[a, b)` of `@Expression`, optional white space
    and `}`. White space is that of sec-white-space, line terminators included. -/
structure AttachText (S : Array Nat) (X : Ext) (i a b p : Nat) : Prop where
  opened : S[i]? = some 123
  marker : ∃ u, WsRun S (i + 1) u ∧ litAt S false [64, 97, 116, 116, 97, 99, 104] u = true ∧
    WsRun S (u + 7) a ∧ u + 7 < a
  expression : X .expression a = some b
  closed : ∃ c, WsRun S b c ∧ S[c]? = some 125 ∧ p = c + 1

/-- The path of nodes from a `StartTagItem` to the expression of an attach tag. -/
def attachNode (i a b p : Nat) : PNode :=
  .node NT.StartTagItem i p [.node NT.AttachTag i p [exprLeaf a b]]

section
variable {S : Array Nat} {X : Ext}

/-- Match of `__` on a run of white space that is not empty (sec-white-space-syntax). -/
theorem mt_ws1 {i j : Nat} (Γ : Env) (h : WsRun S i j) (hlt : i < j) :
    MatchT grammar S X (.ref NT.RequiredWhiteSpace) i Γ (some (j, Γ, [])) := by
  have h2 : WsRun S (i + 1) j := ⟨hlt, fun k h1 h2 => h.2.1 k (Nat.le_of_succ_le h1) h2, h.2.2⟩
  have hs : MatchT grammar S X (.star (.cls false wsRanges)) (i + 1) Γ (some (j, Γ, [])) := by
    have hm := mt_ws (X := X) Γ h2
    generalize he : Expr.ref NT.OptionalWhiteSpace = e at hm
    generalize hq : some (j, Γ, ([] : Forest)) = q at hm
    cases hm with
    | @ref n b _ _ r hb hr =>
      cases he
      rw [optional_rule] at hb
      cases hb
      match r, hq with
      | some (a, Γ', ts), hq =>
        have hts : (some (a, Γ, ts) : Option (Nat × Env × Forest)) = some (j, Γ, []) := by
          rw [hq]; simp [Grammar.node, show grammar.hidden NT.OptionalWhiteSpace = true by decide +kernel]
        cases hts
        obtain ⟨j', _, hm'⟩ := star_run (S := S) (X := X) (i + 1) Γ
        obtain ⟨r', hr', hs'⟩ := hm'.toMatchT
        obtain rfl := hr.det hr'
        simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        simpa [Grammar.node, show grammar.hidden NT.OptionalWhiteSpace = true by decide +kernel] using hr'
    | _ => cases he
  obtain ⟨c, hc, hw⟩ := h.2.1 i (Nat.le_refl _) hlt
  have hc' : MatchT grammar S X (.cls false wsRanges) i Γ (some (i + 1, Γ, [])) := by
    have := MatchT.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := wsRanges) (i := i) (Γ := Γ)
    simpa [clsStep, hc, (inRanges_iff c).mpr hw] using this
  have := MatchT.ref (g := grammar) (n := NT.RequiredWhiteSpace) (b := rule1) required_rule
    (.plus (.seqOk hc' hs))
  simpa [Grammar.node, show grammar.hidden NT.RequiredWhiteSpace = true by decide +kernel] using this

theorem mt_ws1_none {i : Nat} (Γ : Env) (h : ¬ WsAt S i) :
    MatchT grammar S X (.ref NT.RequiredWhiteSpace) i Γ none := by
  obtain ⟨r, hr, hs⟩ := ((required_iff (S := S) (X := X) i Γ none).mpr (.inr ⟨rfl, h⟩)).toMatchT
  cases r with
  | none => exact hr
  | some r => cases hs

/-- **Match of `AttachTag` succeeds on every text of its shape** (sec-attach-tag-syntax), with any
    white space after `{`, around the expression and before `}`. -/
theorem mt_attach {i a b p : Nat} (Γ : Env) (h : AttachText S X i a b p) :
    MatchT grammar S X (.ref NT.AttachTag) i Γ (some (p, Γ, [.node NT.AttachTag i p [exprLeaf a b]])) := by
  obtain ⟨h1, ⟨u, h2, h3, h4, h5⟩, h6, c, h7, h8, rfl⟩ := h
  have hx : MatchT grammar S X (.ext .expression) a Γ (some (b, Γ, [.ext .expression a b])) := by
    simpa [h6] using MatchT.ext (g := grammar) (S := S) (X := X) (x := .expression) (i := a) (Γ := Γ)
  have := mt_ref (n := NT.AttachTag) (b := rule110) (by decide +kernel) (by decide +kernel)
    (.seqOk (mt_lit_some Γ (litAt_one.mpr h1)) (.seqOk (mt_ws Γ h2) (.seqOk (mt_lit_some Γ h3)
      (.seqOk (mt_ws1 Γ h4 h5) (.seqOk hx (.seqOk (mt_ws Γ h7) (mt_lit_some Γ (litAt_one.mpr h8))))))))
  simpa [exprLeaf] using this

/-- **Every match of `AttachTag` has that shape** (sec-attach-tag-syntax). -/
theorem attach_shape {i p : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.ref NT.AttachTag) i Γ (some (p, Γ', ts))) :
    ∃ a b, AttachText S X i a b p := by
  have no : ∀ {e : Expr}, rule110 = e → MatchT grammar S X e i Γ none → False := by
    rintro e rfl h0
    cases (mt_ref (n := NT.AttachTag) (b := rule110) (by decide +kernel) (by decide +kernel) h0).det h
  by_cases h1 : S[i]? = some 123
  case neg => exact (no rfl (.seqFail (mt_lit_none Γ (litAt_head h1)))).elim
  obtain ⟨u, hu⟩ := ws_run_exists S (i + 1)
  have s1 := mt_lit_some (X := X) Γ (litAt_one.mpr h1)
  cases h2 : litAt S false [64, 97, 116, 116, 97, 99, 104] u with
  | false => exact (no rfl (.seqOk s1 (.seqOk (mt_ws Γ hu) (.seqFail (mt_lit_none Γ h2))))).elim
  | true =>
  have s2 := mt_lit_some (X := X) Γ h2
  obtain ⟨a, ha⟩ := ws_run_exists S (u + 7)
  by_cases h3 : WsAt S (u + 7)
  case neg => exact (no rfl (.seqOk s1 (.seqOk (mt_ws Γ hu) (.seqOk s2 (.seqFail (mt_ws1_none Γ h3)))))).elim
  have h3' := ha.lt_iff.mpr h3
  have s3 := mt_ws1 (X := X) Γ ha h3'
  have hx := MatchT.ext (g := grammar) (S := S) (X := X) (x := .expression) (i := a) (Γ := Γ)
  cases h4 : X .expression a with
  | none =>
    rw [h4] at hx
    exact (no rfl (.seqOk s1 (.seqOk (mt_ws Γ hu) (.seqOk s2 (.seqOk s3 (.seqFail hx)))))).elim
  | some b =>
  rw [h4] at hx
  obtain ⟨c, hc⟩ := ws_run_exists S b
  by_cases h5 : S[c]? = some 125
  case neg => exact (no rfl (.seqOk s1 (.seqOk (mt_ws Γ hu) (.seqOk s2 (.seqOk s3 (.seqOk hx (.seqOk (mt_ws Γ hc)
      (mt_lit_none Γ (litAt_head h5))))))))).elim
  have ht : AttachText S X i a b (c + 1) := ⟨h1, ⟨u, hu, h2, ha, h3'⟩, h4, c, hc, h5, rfl⟩
  have := (mt_attach Γ ht).det h
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, -, -⟩ := this
  exact ⟨a, b, ht⟩

/-- **A start tag item that is an attach tag** (sec-attributes-syntax): `StartTagComment`, the only
    earlier alternative, does not match at a `{`. -/
theorem mt_attach_item {i a b p : Nat} (Γ : Env) (h : AttachText S X i a b p) :
    MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (p, Γ, [attachNode i a b p])) := by
  have hag : Agrees { cps := [123], ends := false, ext := fun _ _ => none } S X i :=
    ⟨agrees_lit (litAt_one.mpr h.opened), fun _ _ _ h => by cases h⟩
  have := mt_ref (n := NT.StartTagItem) (b := rule56) (by decide +kernel) (by decide +kernel)
    (.choiceNext (fails (o := 0) (n := 20) hag (by decide +kernel) Γ) (.choiceOk (mt_attach Γ h)))
  simpa [attachNode] using this
end

/-! ## The requirements on the syntax -/

/-- **use.syntax, class.syntax, style.syntax**, "MUST accept every directive matched by" the
    production: for every source text, all answers of the external nonterminals, every position
    and environment, if `UseDirective`, `ClassDirective` or `StyleDirective` matches `S[i, j)`, then
    `StartTagItem` matches `S[i, j)`, and the item of the abstract syntax is the directive of the
    clause (`directiveOf`): the prefix gives its kind, the first name part its name, the following
    ones its modifiers, and the `AttributeValue` its value. The early errors are decided on that
    directive afterwards (`SvelteStatic.check`). -/
theorem dir_accepted (D : Dir) (C : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X)
    {i j : Nat} {Γ Γ' : Env} (hm : Match grammar C.S X (.ref D.nt) i Γ (some (j, Γ'))) :
    ∃ n m ms vs, Head D C.S i n m ms ∧ ValuePart C.S X Γ m j vs ∧
      ∃ t, MatchT grammar C.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t])) ∧
        ∃ (h : Ok t) (hv : ∀ c ∈ vs, Ok c),
          attrItem C t h = some (.directive (directiveOf D C i n j ms (valueOf C vs hv))) := by
  obtain ⟨r, hr, hs⟩ := hm.toMatchT
  match r, hs with
  | some (a, b, ts), hs =>
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨n, m, ms, vs, hb, hv, rfl, rfl⟩ := dir_shape hX hr
    have hi := mt_item hr
    have hok := completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self
    have ho : ∀ c ∈ vs, Ok c := fun c hc =>
      child_ok (child_ok (completeL_mem (MatchT.complete reqs_sound hr rfl) _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hc
    exact ⟨n, m, ms, vs, hb, hv, _, hi, hok, ho, attrItem_dir hv hok ho⟩

/-- A text of the shape of a directive is an item of the start tag, with the directive of the
    clause. -/
theorem itemAt_of {D : Dir} {C : Build.Ctx} {X : Ext} {i n m j : Nat} {ms : List (Nat × Nat)}
    {vs : Forest} (hb : Head D C.S i n m ms) (hw : ∀ Γ, ValuePart C.S X Γ m j vs)
    {v : Option AttrValue} (hv : ∀ h : ∀ c ∈ vs, Ok c, valueOf C vs h = v) :
    ItemAt C X i j (.directive (directiveOf D C i n j ms v)) := by
  have hr := mt_dir hb (hw [])
  have hi := mt_item hr
  have hok := completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self
  have ho : ∀ c ∈ vs, Ok c := fun c hc =>
    child_ok (child_ok (completeL_mem (MatchT.complete reqs_sound hr rfl) _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hc
  exact ⟨_, fun Γ => mt_item (mt_dir hb (hw Γ)), hok, by rw [attrItem_dir (hw []) hok ho, hv ho]⟩

/-- **use.syntax, class.syntax, style.syntax, "White space is allowed around `=`"**: the prefix,
    name parts, any white space (also none), `=`, any white space, and `{ e }` with any white space
    in the braces is the directive of these name parts with the expression value `e`, for every
    name, all modifiers and every expression `S[a, b)` that `@Expression` matches. -/
theorem item_unquoted {D : Dir} {C : Build.Ctx} {X : Ext} {i n m w v a b p : Nat}
    {ms : List (Nat × Nat)} (hh : Head D C.S i n m ms) (h0 : WsRun C.S m w)
    (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v) (hb : Braced C.S X v a b p)
    (hp : ValueEnd C.S p) :
    ItemAt C X i p (.directive (directiveOf D C i n p ms (some (.expression (exprOf C a b) false ⟨v, p⟩)))) :=
  itemAt_of hh (fun Γ => .value h0 he hw (value_unquoted Γ hb hp))
    (fun _ => congrArg some (attrValue_unquoted C hb.opened _))

/-- **use.syntax, class.syntax, "a value consisting of a single expression chunk may be quoted"**
    (and the same for `style:`): the text with `"{ e }"` or `'{ e }'` as its value is the directive
    of the name parts with a quoted value whose only chunk is the expression `e`. -/
theorem item_quoted {D : Dir} {C : Build.Ctx} {X : Ext} {q : Quote} (hq : q ≠ .unquoted)
    {i n m w v a b p : Nat} {ms : List (Nat × Nat)} (hh : Head D C.S i n m ms) (h0 : WsRun C.S m w)
    (he : C.S[w]? = some 61) (hw : WsRun C.S (w + 1) v) (ho : C.S[v]? = some (quoteCp q))
    (hb : Braced C.S X (v + 1) a b p) (hc : C.S[p]? = some (quoteCp q)) :
    ItemAt C X i (p + 1) (.directive (directiveOf D C i n (p + 1) ms
      (some (.chunks q [.expression (exprOf C a b) ⟨v + 1, p⟩])))) :=
  itemAt_of hh (fun Γ => .value h0 he hw (value_quoted Γ ho hb hc))
    (fun _ => congrArg some (attrValue_quoted C hq ho _))

/-- **The form without a value** (sec-use-directive-syntax, sec-class-directive-syntax,
    sec-style-directive-syntax): name parts that are followed, after any white space, by anything
    but `=` or a quote are the directive without a value, which ends with the name parts. -/
theorem item_shorthand {D : Dir} {C : Build.Ctx} {X : Ext} {i n m w : Nat} {ms : List (Nat × Nat)}
    (hh : Head D C.S i n m ms) (h0 : WsRun C.S m w)
    (h1 : C.S[w]? ≠ some 61) (h2 : C.S[w]? ≠ some 34) (h3 : C.S[w]? ≠ some 39) :
    ItemAt C X i m (.directive (directiveOf D C i n m ms none)) :=
  itemAt_of hh (vs := []) (fun _ => .none rfl h0 h2 h3 (fun h => absurd h h1)) (fun _ => rfl)

/-- The texts of the name and of the modifiers of a directive. -/
def namesOf (D : Dir) (C : Build.Ctx) (i n : Nat) (ms : List (Nat × Nat)) : List String :=
  C.str (i + D.len) n :: ms.map fun p => C.str p.1 p.2

/-- **use.syntax, class.syntax, "`use:a="{x}"` is equivalent to `use:a={x}`"** (and the same for
    `class:` and `style:`): let the text at `i` of a source text be a directive whose value is a
    quoted value that consists of exactly one expression tag, and the text at `i'` of a source text
    one with the same name parts and the unquoted value of an expression with the same source text.
    Both are items of their start tags, and the two directives have the same kind, name and
    modifiers, a single expression value (sec-attribute-values) each, and expressions with the same
    text. The rules of `SvelteStatic.check` and the runtime read nothing else of the value. -/
theorem quoted_same (D : Dir) {C C' : Build.Ctx} {X X' : Ext} {q : Quote} (hq : q ≠ .unquoted)
    {i n m w v a b p i' n' m' w' v' a' b' p' : Nat} {ms ms' : List (Nat × Nat)}
    (hh : Head D C.S i n m ms) (h0 : WsRun C.S m w) (he : C.S[w]? = some 61)
    (hw : WsRun C.S (w + 1) v) (ho : C.S[v]? = some (quoteCp q)) (hb : Braced C.S X (v + 1) a b p)
    (hc : C.S[p]? = some (quoteCp q))
    (hh' : Head D C'.S i' n' m' ms') (h0' : WsRun C'.S m' w') (he' : C'.S[w']? = some 61)
    (hw' : WsRun C'.S (w' + 1) v') (hb' : Braced C'.S X' v' a' b' p') (hp' : ValueEnd C'.S p')
    (ht : namesOf D C i n ms = namesOf D C' i' n' ms')
    (hx : (exprOf C a b).text = (exprOf C' a' b').text) :
    ∃ d d', ItemAt C X i (p + 1) (.directive d) ∧ ItemAt C' X' i' p' (.directive d') ∧
      expressionOf d = some (exprOf C a b) ∧ expressionOf d' = some (exprOf C' a' b') ∧
      d.kind = d'.kind ∧ d.name = d'.name ∧ d.modifiers = d'.modifiers ∧
      (expressionOf d).map (·.text) = (expressionOf d').map (·.text) := by
  obtain ⟨h1, h2⟩ := List.cons.inj ht
  refine ⟨_, _, item_quoted hq hh h0 he hw ho hb hc, item_unquoted hh' h0' he' hw' hb' hp', rfl, rfl,
    rfl, h1, h2, ?_⟩
  change some (exprOf C a b).text = some (exprOf C' a' b').text
  rw [hx]

/-- **attach.syntax**, "White space (including line terminators) is allowed after `{`, around the
    expression, and before `}`": every text of the shape of an attach tag is an item of its start
    tag, which is an attach tag with the expression of the text. -/
theorem attach_item {C : Build.Ctx} {X : Ext} {i a b p : Nat} (h : AttachText C.S X i a b p) :
    ItemAt C X i p (.attach (exprOf C a b) ⟨i, p⟩) := by
  have hi := mt_attach_item (Γ := []) h
  exact ⟨_, fun Γ => mt_attach_item Γ h,
    completeL_mem (MatchT.complete reqs_sound hi rfl) _ List.mem_cons_self, rfl⟩

/-- **attach.syntax**, "MUST accept every attach tag matched by `AttachTag`": for every source
    text, all answers of the external nonterminals, every position and environment, if `AttachTag`
    matches `S[i, p)`, then the text has the shape of the clause (`AttachText`) and is an item of
    its start tag (sec-attributes-syntax), an attach tag whose attachment expression is the
    `@Expression` match. The early errors are decided on that item afterwards
    (`SvelteStatic.check`). -/
theorem attach_accepted (C : Build.Ctx) (X : Ext) {i p : Nat} {Γ Γ' : Env}
    (hm : Match grammar C.S X (.ref NT.AttachTag) i Γ (some (p, Γ'))) :
    ∃ a b, AttachText C.S X i a b p ∧ ItemAt C X i p (.attach (exprOf C a b) ⟨i, p⟩) := by
  obtain ⟨r, hr, hs⟩ := hm.toMatchT
  match r, hs with
  | some (c, d, ts), hs =>
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨a, b, h⟩ := attach_shape hr
    exact ⟨a, b, h, attach_item h⟩

end SvelteSyntax.Pkg14ElementDirectives02
