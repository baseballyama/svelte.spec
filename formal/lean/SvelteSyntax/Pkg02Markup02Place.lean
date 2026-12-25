/-
  Annex D.4 (SvelteSyntax), work package 02-markup-02: where the texts whose character references are
  decoded are in the source text (sec-character-references). For every node of a parse tree of the
  grammar: the range of a `Text`, of an `AttributeValue` with its quotes and the `=` before it, and of
  the content of a `textarea` with its end tag. `Pkg02Markup02Build.lean` uses these facts to say that
  the construction of the abstract syntax decodes exactly these ranges.
-/
import SvelteSyntax.Pkg02Markup02Tree

namespace SvelteSyntax.Pkg02Markup02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

variable {S : Array Nat} {X : Ext}

/-! ## The places -/

/-- `S[a, b)` is white space (sec-white-space-syntax, `_`). -/
def White (S : Array Nat) (a b : Nat) : Prop :=
  a ≤ b ∧ ∀ m, a ≤ m → m < b → ∃ c, S[m]? = some c ∧ inRanges c wsRanges = true

/-- `S[a, b)` is `=` with white space around it (sec-attributes-syntax, `Attribute`). -/
def EqualsAt (S : Array Nat) (a b : Nat) : Prop :=
  ∃ k, White S a k ∧ S[k]? = some 61 ∧ White S (k + 1) b

/-- `S[i, j)` is a run of text (sec-text-syntax, `Text`): not empty, without `<` and `{`, and as long
    as possible. -/
def TextPlace (S : Array Nat) (i j : Nat) : Prop :=
  i < j ∧ (∀ m, i ≤ m → m < j → ∃ c, S[m]? = some c ∧ c ≠ 60 ∧ c ≠ 123) ∧
    ∀ c, S[j]? = some c → c = 60 ∨ c = 123

/-- A value `S[i, j)` that begins with a quote ends with the same quote (sec-attribute-values,
    `AttributeValue`), which is another one; the latter is said for a value without expressions
    (`cs` are the children of its node), because the end of an expression is an answer of an external
    nonterminal, of which nothing is assumed. -/
def ValuePlace (S : Array Nat) (i j : Nat) (cs : Forest) : Prop :=
  ∀ q, q = 34 ∨ q = 39 → S[i]? = some q →
    1 ≤ j ∧ S[j - 1]? = some q ∧ (hasLabel [.nt NT.AttributeValueExpression] cs = false → i + 2 ≤ j)

/-- `S[a, b)` is the content of a `textarea` element that ends at `j` (sec-raw-text-elements): it
    follows a `>`, and `S[b, j)` is `</textarea`, in any case, up to a `>`. -/
def AreaPlace (S : Array Nat) (a b j : Nat) : Prop :=
  1 ≤ a ∧ S[a - 1]? = some 62 ∧ litAt S false [60, 47] b = true ∧
    litAt S true textarea (b + 2) = true ∧ b + 10 < j ∧ S[j - 1]? = some 62

/-- What is proved of the place of a node of a parse tree (sec-grammar-notation-goal): of a `Text`, of
    an `AttributeValue`, of an `Attribute`, whose value ends where the attribute ends and follows its
    name and `=`, and of a regular element with the content of a `textarea`. -/
def NodePlace (S : Array Nat) (n i j : Nat) (cs : Forest) : Prop :=
  (n = NT.Text → TextPlace S i j) ∧
  (n = NT.AttributeValue → ValuePlace S i j cs) ∧
  (n = NT.Attribute → (∃ a b ts, cs = [.node NT.AttributeShorthand a b ts]) ∨
    (∃ m ts, cs = [.node NT.AttributeName i m ts]) ∨
    ∃ m ts k vs, cs = [.node NT.AttributeName i m ts, .node NT.AttributeValue k j vs] ∧
      EqualsAt S m k) ∧
  (n = NT.RegularElement → ∀ a b ts, .node NT.RegularElementTextareaContent a b ts ∈ cs →
    AreaPlace S a b j)

/-! ## The steps of the grammar -/

theorem lit_some {cps : List Nat} {ci : Bool} {i Γ j Γ' ts}
    (h : MatchT grammar S X (.lit cps ci) i Γ (some (j, Γ', ts))) :
    litAt S ci cps i = true ∧ j = i + cps.length ∧ Γ' = Γ ∧ ts = [] := by
  have := inv_lit h
  unfold litStep at this
  split at this
  · cases this; exact ⟨by assumption, rfl, rfl, rfl⟩
  · cases this

theorem lit1_some {c i Γ j Γ' ts} (h : MatchT grammar S X (.lit [c] false) i Γ (some (j, Γ', ts))) :
    S[i]? = some c ∧ j = i + 1 ∧ ts = [] := by
  obtain ⟨h1, h2, -, h3⟩ := lit_some h
  have := litAt_get.mp h1 0 (by simp)
  exact ⟨by simpa using this, h2, h3⟩

theorem cls_some {neg : Bool} {rs i Γ j Γ' ts}
    (h : MatchT grammar S X (.cls neg rs) i Γ (some (j, Γ', ts))) :
    j = i + 1 ∧ ts = [] ∧ ∃ c, S[i]? = some c ∧ inRanges c rs = !neg := by
  have hc := inv_cls h
  unfold clsStep at hc
  split at hc
  · rename_i c hs
    split at hc
    · rename_i hn
      cases hc
      exact ⟨rfl, rfl, c, hs, by cases neg <;> simpa using hn⟩
    · cases hc
  · cases hc

/-- A repeated character class matches the longest run (sec-match step 10). -/
theorem star_cls {neg : Bool} {rs k Γ j Γ' ts}
    (h : MatchT grammar S X (.star (.cls neg rs)) k Γ (some (j, Γ', ts))) :
    ts = [] ∧ k ≤ j ∧ (∀ m, k ≤ m → m < j → ∃ c, S[m]? = some c ∧ inRanges c rs = !neg) ∧
      ∀ c, S[j]? = some c → inRanges c rs = neg := by
  generalize he : Expr.star (.cls neg rs) = e at h
  generalize hr : some (j, Γ', ts) = r at h
  induction h generalizing ts with
  | starDone h =>
    cases he; cases hr
    refine ⟨rfl, Nat.le_refl _, fun m _ _ => by omega, ?_⟩
    intro c hc
    have := inv_cls h
    simp only [clsStep, hc] at this
    split at this
    · cases this
    · rename_i hn; cases neg <;> simpa using hn
  | starStep h _ _ ih =>
    cases he
    rename_i r' _ _
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      obtain ⟨h1, h2, h3, h4⟩ := ih rfl rfl
      obtain ⟨rfl, rfl, hc⟩ := cls_some h
      refine ⟨by simp [h1], by omega, ?_, h4⟩
      intro m hm hmj
      rcases Nat.lt_or_ge m (_ + 1) with hk | hk
      · have : m = _ := Nat.le_antisymm (Nat.le_of_lt_succ hk) hm
        subst this; exact hc
      · exact h3 m hk hmj
  | _ => cases he

/-- White space (sec-white-space-syntax, `_`) gives no node. -/
theorem ws_some {i Γ j Γ' ts} (h : MatchT grammar S X (.ref 0) i Γ (some (j, Γ', ts))) :
    ts = [] ∧ White S i j := by
  obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
  have h0 : grammar.rules[0]? = some (.star (.cls false wsRanges)) := by decide +kernel
  rw [h0] at hb
  cases hb
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    obtain ⟨rfl, h1, h2, -⟩ := star_cls hm
    exact ⟨by simp [Grammar.node, show grammar.hidden 0 = true by decide +kernel], h1,
      fun m a b => by simpa using h2 m a b⟩

/-- A match of a visible nonterminal gives its node (sec-grammar-notation-goal). -/
theorem ref_some {n i Γ j Γ' ts} (hv : grammar.hidden n = false)
    (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) : ∃ cs, ts = [.node n i j cs] := by
  obtain ⟨b, r', -, -, hr⟩ := inv_ref h
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    exact ⟨p3, by simp [Grammar.node, hv]⟩

/-- A match of `!e` consumes nothing (sec-match). -/
theorem not_some {e i Γ j Γ' ts} (h : MatchT grammar S X (.not e) i Γ (some (j, Γ', ts))) :
    j = i ∧ ts = [] := by
  obtain ⟨r', -, hr⟩ := inv_not h
  split at hr <;> cases hr
  exact ⟨rfl, rfl⟩

/-- The inside of a quoted value without an expression advances (sec-attribute-values). -/
theorem quoted_le {rs k Γ j Γ' ts}
    (h : MatchT grammar S X (.star (.choice (.ref 64) (.cls true rs))) k Γ (some (j, Γ', ts))) :
    hasLabel [.nt NT.AttributeValueExpression] ts = false → k ≤ j := by
  generalize he : Expr.star (.choice (.ref 64) (.cls true rs)) = e at h
  generalize hr : some (j, Γ', ts) = r at h
  induction h generalizing ts with
  | starDone => cases he; cases hr; exact fun _ => Nat.le_refl _
  | starStep h _ _ ih =>
    cases he
    rename_i r' _ _
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      intro hl
      simp only [hasLabel, List.any_append, Bool.or_eq_false_iff] at hl
      have h2 := ih rfl rfl hl.2
      rcases inv_choice h with ⟨q, h, hq⟩ | ⟨-, h⟩
      · cases hq
        obtain ⟨cs, rfl⟩ := ref_some (by decide +kernel) h
        have := hl.1
        simp [PNode.label] at this
      · have := (cls_some h).1; omega
  | _ => cases he

/-! ## The places of the nodes -/

theorem text_place {i Γ j Γ' cs}
    (h : MatchT grammar S X (.plus (.cls true [(60, 60), (123, 123)])) i Γ (some (j, Γ', cs))) :
    TextPlace S i j := by
  have r : ∀ c, inRanges c [(60, 60), (123, 123)] = true ↔ c = 60 ∨ c = 123 := by
    intro c; simp [inRanges]; omega
  obtain ⟨k, Γ₁, t₁, t₂, h1, h2, -⟩ := inv_seq_some (inv_plus h)
  obtain ⟨rfl, -, c, hc, hn⟩ := cls_some h1
  obtain ⟨-, h3, h4, h5⟩ := star_cls h2
  have nr : ∀ c, inRanges c [(60, 60), (123, 123)] = !true → c ≠ 60 ∧ c ≠ 123 := by
    intro c hc
    constructor <;> rintro rfl <;> revert hc <;> decide
  refine ⟨by omega, fun m hm hj => ?_, fun c hc => (r c).mp (h5 c hc)⟩
  rcases Nat.lt_or_ge m (i + 1) with hk | hk
  · have : m = i := by omega
    subst this; exact ⟨c, hc, nr c hn⟩
  · obtain ⟨c, hc, hn⟩ := h4 m hk hj
    exact ⟨c, hc, nr c hn⟩

theorem rule_value : ∃ rs rs', grammar.rules[NT.AttributeValue]? = some
    (.choice (.seq (.lit [47] false) (.and (.lit [62] false)))
      (.choice (.seq (.lit [34] false) (.seq (.star (.choice (.ref 64) (.cls true rs))) (.lit [34] false)))
        (.choice (.seq (.lit [39] false) (.seq (.star (.choice (.ref 64) (.cls true rs'))) (.lit [39] false)))
          (.seq (.plus (.choice (.ref 64) (.seq (.not (.ref 63)) (.cls true [(123, 123)]))))
            (.not (.lit [123] false)))))) := by
  have h : grammar.rules[NT.AttributeValue]? = some rule62 := by decide +kernel
  exact ⟨_, _, h⟩

theorem value_place {b : Expr} (hb : grammar.rules[NT.AttributeValue]? = some b) {i Γ j Γ' cs}
    (h : MatchT grammar S X b i Γ (some (j, Γ', cs))) : ValuePlace S i j cs := by
  obtain ⟨rs, rs', hx⟩ := rule_value
  rw [hx] at hb
  cases hb
  have quoted : ∀ {c rs}, MatchT grammar S X (.seq (.lit [c] false)
      (.seq (.star (.choice (.ref 64) (.cls true rs))) (.lit [c] false))) i Γ (some (j, Γ', cs)) →
      S[i]? = some c ∧ 1 ≤ j ∧ S[j - 1]? = some c ∧
        (hasLabel [.nt NT.AttributeValueExpression] cs = false → i + 2 ≤ j) := by
    intro c rs h
    obtain ⟨k, Γ₁, t₁, t₂, h1, h2, rfl⟩ := inv_seq_some h
    obtain ⟨k', Γ₂, t₃, t₄, h3, h4, rfl⟩ := inv_seq_some h2
    obtain ⟨h5, rfl, rfl⟩ := lit1_some h1
    obtain ⟨h6, rfl, rfl⟩ := lit1_some h4
    refine ⟨h5, by omega, by simpa using h6, fun hl => ?_⟩
    have := quoted_le h3 (by simpa using hl)
    omega
  intro q hq hi
  rcases inv_choice h with ⟨p, h, hp⟩ | ⟨-, h⟩
  · cases hp
    obtain ⟨k, Γ₁, t₁, t₂, h1, -, -⟩ := inv_seq_some h
    have := (lit1_some h1).1
    rw [this] at hi; cases hi; omega
  rcases inv_choice h with ⟨p, h, hp⟩ | ⟨h1, h⟩
  · cases hp
    obtain ⟨h1, h2⟩ := quoted h
    rw [h1] at hi; cases hi; exact h2
  rcases inv_choice h with ⟨p, h, hp⟩ | ⟨h2, h⟩
  · cases hp
    obtain ⟨h1, h2⟩ := quoted h
    rw [h1] at hi; cases hi; exact h2
  -- an unquoted value does not begin with a quote
  exfalso
  obtain ⟨_, _, _, _, h, -, -⟩ := inv_seq_some h
  obtain ⟨k, Γ₁, t₁, t₂, h, -, -⟩ := inv_seq_some (inv_plus h)
  rcases inv_choice h with ⟨p, h, hp⟩ | ⟨-, h⟩
  · cases hp
    obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
    have h64 : ∃ e, grammar.rules[64]? = some (.seq (.lit [123] false) e) := by
      have h : grammar.rules[64]? = some rule64 := by decide +kernel
      exact ⟨_, h⟩
    obtain ⟨e, he⟩ := h64
    rw [he] at hb
    cases hb
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hm
      have := (lit1_some h1).1
      rw [this] at hi; cases hi; omega
  · obtain ⟨_, _, _, _, h, -, -⟩ := inv_seq_some h
    obtain ⟨r', h, hr⟩ := inv_not h
    cases r' with
    | some _ => cases hr
    | none =>
      obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
      have h63 : ∃ rs, grammar.rules[63]? = some (.choice (.lit [47, 62] false) (.cls false rs)) ∧
          inRanges 34 rs = true ∧ inRanges 39 rs = true := by
        have h : grammar.rules[63]? = some rule63 := by decide +kernel
        exact ⟨_, h, by decide, by decide⟩
      obtain ⟨rs, he, r1, r2⟩ := h63
      rw [he] at hb
      cases hb
      cases r' with
      | some _ => cases hr
      | none =>
        rcases inv_choice hm with ⟨_, _, h⟩ | ⟨-, h⟩
        · cases h
        · have := inv_cls h
          simp only [clsStep, hi] at this
          rcases hq with rfl | rfl <;> simp [r1, r2] at this

theorem attribute_place {b : Expr} (hb : grammar.rules[NT.Attribute]? = some b) {i Γ j Γ' cs}
    (h : MatchT grammar S X b i Γ (some (j, Γ', cs))) :
    (∃ a b ts, cs = [.node NT.AttributeShorthand a b ts]) ∨
    (∃ m ts, cs = [.node NT.AttributeName i m ts]) ∨
    ∃ m ts k vs, cs = [.node NT.AttributeName i m ts, .node NT.AttributeValue k j vs] ∧
      EqualsAt S m k := by
  have hx : ∃ rs, grammar.rules[NT.Attribute]? = some (.choice (.ref 59) (.seq (.not (.lit [123] false))
      (.seq (.ref 60) (.seq (.ref 0) (.choice (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62)))
        (.not (.cls false rs))))))) := by
    have h : grammar.rules[NT.Attribute]? = some rule58 := by decide +kernel
    exact ⟨_, h⟩
  obtain ⟨rs, hx⟩ := hx
  rw [hx] at hb
  cases hb
  rcases inv_choice h with ⟨p, h, hp⟩ | ⟨-, h⟩
  · cases hp
    obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h
    exact .inl ⟨_, _, _, rfl⟩
  · right
    obtain ⟨_, _, _, _, q1, k1, rfl⟩ := inv_seq_some h
    obtain ⟨rfl, rfl⟩ := not_some q1
    obtain ⟨m, _, _, _, q2, k2, rfl⟩ := inv_seq_some k1
    obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) q2
    obtain ⟨k, _, _, _, q3, k3, rfl⟩ := inv_seq_some k2
    obtain ⟨rfl, w1⟩ := ws_some q3
    rcases inv_choice k3 with ⟨p, k4, hp⟩ | ⟨-, k4⟩
    · cases hp
      obtain ⟨_, _, _, _, q4, k5, rfl⟩ := inv_seq_some k4
      obtain ⟨h5, rfl, rfl⟩ := lit1_some q4
      obtain ⟨k', _, _, _, q5, k6, rfl⟩ := inv_seq_some k5
      obtain ⟨rfl, w2⟩ := ws_some q5
      obtain ⟨vs, rfl⟩ := ref_some (by decide +kernel) k6
      exact .inr ⟨m, ts, k', vs, rfl, k, w1, h5, w2⟩
    · obtain ⟨-, rfl⟩ := not_some k4
      exact .inl ⟨m, ts, rfl⟩

/-- What is checked of one alternative of `RegularElement` (sec-raw-text-elements): it has no content of
    a `textarea`, or this content follows a `>` and is followed by the end tag. -/
def areaAlt (alt : Expr) : Bool :=
  avoids grammar textareaLabel 1 alt || match alt with
  | .seq g (.seq l (.seq c (.seq s (.choice e (.seq (.lit [62] false) (.seq (.ref 32) (.ref 33))))))) =>
    avoids grammar textareaLabel 1 g && avoids grammar textareaLabel 1 l &&
      avoids grammar textareaLabel 1 c && avoids grammar textareaLabel 1 s &&
      avoids grammar textareaLabel 1 e
  | _ => false

theorem area_check : (alts (grammar.rules[NT.RegularElement]?.getD .any)).all areaAlt = true := by
  decide +kernel

theorem not_mem_label {cs : Forest} (h : hasLabel textareaLabel cs = false) {a b ts}
    (hm : .node NT.RegularElementTextareaContent a b ts ∈ cs) : False := by
  have := List.any_eq_false.mp h _ hm
  simp [PNode.label] at this

theorem area_end {b Γ j Γ' ts} (h : MatchT grammar S X (.ref 33) b Γ (some (j, Γ', ts))) :
    litAt S false [60, 47] b = true ∧ litAt S true textarea (b + 2) = true ∧ b + 10 < j ∧
      S[j - 1]? = some 62 := by
  obtain ⟨e, r', hb, hm, hr⟩ := inv_ref h
  have hx : ∃ rs, grammar.rules[33]? = some (.seq (.lit [60, 47] false) (.seq (.lit textarea true)
      (.seq (.opt (.seq (.ref 1) (.star (.cls true rs)))) (.lit [62] false)))) := by
    have h : grammar.rules[33]? = some rule33 := by decide +kernel
    exact ⟨_, h⟩
  obtain ⟨rs, hx⟩ := hx
  rw [hx] at hb
  cases hb
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    obtain ⟨_, _, _, _, h1, h, -⟩ := inv_seq_some hm
    obtain ⟨l1, rfl, -, -⟩ := lit_some h1
    obtain ⟨_, _, _, _, h2, h, -⟩ := inv_seq_some h
    obtain ⟨l2, rfl, -, -⟩ := lit_some h2
    obtain ⟨k, _, _, _, h3, h, -⟩ := inv_seq_some h
    obtain ⟨l3, rfl, -⟩ := lit1_some h
    have hk : b + 10 ≤ k := by
      generalize hr : some (k, _, _) = r at h3
      cases h3 with
      | optNone => cases hr; simp [textarea]
      | optOk h =>
        rw [← hr] at h
        obtain ⟨m, _, _, _, h4, h5, -⟩ := inv_seq_some h
        have h5 := (star_cls h5).2.1
        obtain ⟨e, r', hb, hm, hr⟩ := inv_ref h4
        rw [rule_ws] at hb
        cases hb
        cases r' with
        | none => cases hr
        | some p =>
          obtain ⟨p1, p2, p3⟩ := p
          cases hr
          obtain ⟨_, _, _, _, h6, h7, -⟩ := inv_seq_some (inv_plus hm)
          have h6 := (cls_some h6).1
          have h7 := (star_cls h7).2.1
          simp [textarea] at h6
          omega
    exact ⟨l1, by simpa using l2, by omega, by simpa using l3⟩

theorem area_place {b : Expr} (hb : grammar.rules[NT.RegularElement]? = some b) {i Γ j Γ' cs}
    (h : MatchT grammar S X b i Γ (some (j, Γ', cs))) :
    ∀ a b ts, .node NT.RegularElementTextareaContent a b ts ∈ cs → AreaPlace S a b j := by
  have hc := area_check
  rw [hb] at hc
  obtain ⟨alt, ha, hm⟩ := alts_some h
  have ha := List.all_eq_true.mp hc alt ha
  clear h
  intro a b ts hmem
  unfold areaAlt at ha
  rcases (Bool.or_eq_true _ _).mp ha with ha | ha
  · exact (not_mem_label (MatchT.avoids hm 1 _ _ _ rfl ha) hmem).elim
  · split at ha
    · simp only [Bool.and_eq_true] at ha
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := ha
      have av : ∀ {e i Γ j Γ' ts'}, avoids grammar textareaLabel 1 e = true →
          MatchT grammar S X e i Γ (some (j, Γ', ts')) →
          .node NT.RegularElementTextareaContent a b ts ∉ ts' :=
        fun h1 h2 h3 => not_mem_label (MatchT.avoids h2 1 _ _ _ rfl h1) h3
      obtain ⟨_, _, _, _, q1, k1, rfl⟩ := inv_seq_some hm
      have hmem := (List.mem_append.mp hmem).resolve_left (av a1 q1)
      obtain ⟨_, _, _, _, q2, k2, rfl⟩ := inv_seq_some k1
      have hmem := (List.mem_append.mp hmem).resolve_left (av a2 q2)
      obtain ⟨_, _, _, _, q3, k3, rfl⟩ := inv_seq_some k2
      have hmem := (List.mem_append.mp hmem).resolve_left (av a3 q3)
      obtain ⟨_, _, _, _, q4, k4, rfl⟩ := inv_seq_some k3
      have hmem := (List.mem_append.mp hmem).resolve_left (av a4 q4)
      rcases inv_choice k4 with ⟨p, h, hp⟩ | ⟨-, k5⟩
      · cases hp; exact (av a5 h hmem).elim
      obtain ⟨_, _, _, _, q5, k6, rfl⟩ := inv_seq_some k5
      obtain ⟨g1, rfl, rfl⟩ := lit1_some q5
      obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some k6
      obtain ⟨u, rfl⟩ := ref_some (by decide +kernel) h2
      obtain ⟨v, rfl⟩ := ref_some (by decide +kernel) h3
      rcases List.mem_append.mp ((List.mem_append.mp hmem).resolve_left (by simp)) with hm | hm
      · cases List.mem_singleton.mp hm
        exact ⟨by omega, by simpa using g1, area_end h3⟩
      · cases List.mem_singleton.mp hm
    · cases ha

/-- What is used of every node of a parse tree: `NodeOk` and its place (`NodePlace`). -/
def NodeFull (S : Array Nat) (n i j : Nat) (cs : Forest) : Prop := NodeOk S n i j cs ∧ NodePlace S n i j cs

/-- Every node of a parse tree of the grammar of the specification is in its place
    (sec-grammar-notation-goal). -/
theorem tree_full {e i Γ j Γ' ts} (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) :
    ∀ t ∈ ts, Tree (NodeFull S) t := by
  refine MatchT.tree ?_ h _ _ _ rfl
  intro n b i Γ j Γ' cs hb hh hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `tree_ok` for the node itself
    have := tree_ok (.ref hb hm) (.node n i j cs) (by simp [Grammar.node, hh])
    cases this with | node h _ => exact h
  · rintro rfl
    have h17 : grammar.rules[NT.Text]? = some rule17 := by decide +kernel
    rw [h17] at hb; cases hb
    exact text_place hm
  · rintro rfl; exact value_place hb hm
  · rintro rfl; exact attribute_place hb hm
  · rintro rfl; exact area_place hb hm

end SvelteSyntax.Pkg02Markup02
