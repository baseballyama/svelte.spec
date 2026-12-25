/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: the abstract syntax of the items of a style
  sheet and of a block, and of a declaration (sec-style-sheet-abstract-syntax).

  The style sheet and the blocks that the executable constructs from a parse tree have exactly the
  items that `css_iff` and `block_iff` describe: `<!--` and `-->` leave no trace (`sheetOf_items`,
  css.syntax.cdo-cdc), and nested rules, at-rules and declarations are kept in source order
  (`blockOf_items`, css.syntax.nested-rules). An empty custom property has the empty value
  (`declarationOf_empty`, css.syntax.custom-property-empty), and the property of a declaration ends
  at the first white space or `:` whether a `:` follows or not (`declarationOf_property`,
  css.syntax.lenient-declaration).
-/
import SvelteSyntax.Pkg17Styling01Values
import SvelteSyntax.SyntaxFullSheet

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01 Full Build

section
variable {S : Array Nat} {X : Ext}

/-- The forest of an expression has no node labelled in `L`, except below its own nodes, judged by
    its text (sec-grammar-notation-goal). -/
def quiet (L : List Label) : Expr → Bool
  | .ref n => !L.contains (.nt n) && (!grammar.hidden n || n == 0 || n == 1)
  | .ext x => !L.contains (.ext x)
  | .capture _ e | .opt e | .star e | .plus e => quiet L e
  | .and _ | .not _ | .lit _ _ | .cls _ _ | .any | .backref _ => true
  | .seq a b | .choice a b => quiet L a && quiet L b

theorem quiet_ws (L : List Label) : ∀ n b, (n == 0 || n == 1) = true → grammar.rules[n]? = some b → quiet L b = true := by
  intro n b hn hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with rfl | rfl
  · have : grammar.rules[0]? = some rule0 := by decide +kernel
    rw [this] at hb; cases hb; rfl
  · have : grammar.rules[1]? = some rule1 := by decide +kernel
    rw [this] at hb; cases hb; rfl

theorem quiet_forest {L : List Label} {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (h : MatchT grammar S X e i Γ r) : quiet L e = true → ∀ p, r = some p →
      p.2.2.filter (fun c => L.contains c.label) = [] := by
  induction h with
  | lit => intro _ p hp; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
  | cls => intro _ p hp; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
  | any => intro _ p hp; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
  | backref => intro _ p hp; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
  | ext =>
    intro hq p hp; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [quiet, Bool.not_eq_true'] at hq
    simp only [PNode.label, List.filter_cons, hq]; rfl
  | @ref n b i Γ r hb _ ih =>
    intro hq p hp; obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [quiet, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hq
    simp only [Grammar.node]
    split
    · rename_i hh
      refine ih (quiet_ws L n b ?_ hb) q hq'
      rcases hq.2 with (h | h) | h
      · rw [hh] at h; cases h
      · simp [h]
      · simp [h]
    · simp only [PNode.label, List.filter_cons, hq.1]; rfl
  | capture _ ih => intro hq p hp; obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hp; exact ih hq q hq'
  | seqFail => intro _ p hp; cases hp
  | seqOk _ _ ih₁ ih₂ =>
    intro hq p hp; obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [quiet, Bool.and_eq_true] at hq
    simp only [List.filter_append]
    rw [ih₁ hq.1 _ rfl, ih₂ hq.2 q hq']; rfl
  | choiceOk _ ih => intro hq p hp; simp only [quiet, Bool.and_eq_true] at hq; exact ih hq.1 p hp
  | choiceNext _ _ _ ih => intro hq p hp; simp only [quiet, Bool.and_eq_true] at hq; exact ih hq.2 p hp
  | optOk _ ih => intro hq p hp; exact ih hq p hp
  | optNone => intro _ p hp; cases hp; rfl
  | starDone => intro _ p hp; cases hp; rfl
  | starStep _ _ ih₁ ih₂ =>
    intro hq p hp; obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [List.filter_append]
    rw [ih₁ hq _ rfl, ih₂ hq q hq']; rfl
  | plus _ ih => intro hq p hp; exact ih (by simp only [quiet, Bool.and_eq_true]; exact ⟨hq, hq⟩) p hp
  | and => intro _ p hp; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
  | not => intro _ p hp; split at hp <;> cases hp; rfl

/-! ## Inversion of successful matches -/

theorem t_run {e : Expr} (he : okE e = true) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) : run S e i = some j ∧ Γ' = Γ := by
  have := (match_iff he i Γ _).mp h.toMatch
  cases hr : run S e i with
  | none => simp [strip, hr] at this
  | some k => simp [strip, hr] at this; simp [this]

theorem t_seq {a b : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.seq a b) i Γ (some (j, Γ', ts))) :
    ∃ k Γ₁ t₁ t₂, MatchT grammar S X a i Γ (some (k, Γ₁, t₁)) ∧ MatchT grammar S X b k Γ₁ (some (j, Γ', t₂)) ∧
      ts = t₁ ++ t₂ := by
  generalize he : Expr.seq a b = e at h
  generalize hr : some (j, Γ', ts) = r at h
  cases h <;> cases he
  · cases hr
  · rename_i r' h1 h2
    cases r' with
    | none => cases hr
    | some p => cases hr; exact ⟨_, _, _, _, h1, h2, rfl⟩

theorem t_choice {a b : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.choice a b) i Γ (some (j, Γ', ts))) :
    MatchT grammar S X a i Γ (some (j, Γ', ts)) ∨
      (MatchT grammar S X a i Γ none ∧ MatchT grammar S X b i Γ (some (j, Γ', ts))) := by
  generalize he : Expr.choice a b = e at h
  generalize hr : some (j, Γ', ts) = r at h
  cases h <;> cases he
  · cases hr; exact .inl (by assumption)
  · subst hr; exact .inr ⟨by assumption, by assumption⟩

theorem t_ref {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hv : grammar.hidden n = false) {i j : Nat}
    {Γ Γ' : Env} {ts : Forest} (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) :
    ∃ cs Γ₁, ts = [.node n i j cs] ∧ MatchT grammar S X b i Γ (some (j, Γ₁, cs)) := by
  generalize he : Expr.ref n = e at h
  generalize hr : some (j, Γ', ts) = r at h
  cases h <;> cases he
  rename_i b' r' h2 h1
  rw [hb] at h1; cases h1
  cases r' with
  | none => cases hr
  | some p => cases hr; exact ⟨p.2.2, p.2.1, by simp [Grammar.node, hv], h2⟩

theorem t_and {a : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.and a) i Γ (some (j, Γ', ts))) : j = i ∧ Γ' = Γ ∧ ts = [] := by
  generalize he : Expr.and a = e at h
  generalize hr : some (j, Γ', ts) = r at h
  cases h <;> cases he
  rename_i r' _
  cases r' <;> cases hr
  exact ⟨rfl, rfl, rfl⟩

theorem t_not {a : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.not a) i Γ (some (j, Γ', ts))) : j = i ∧ Γ' = Γ ∧ ts = [] := by
  generalize he : Expr.not a = e at h
  generalize hr : some (j, Γ', ts) = r at h
  cases h <;> cases he
  split at hr <;> cases hr
  exact ⟨rfl, rfl, rfl⟩

/-- Induction over the steps of a successful repetition (sec-match step 10). -/
theorem t_star {a : Expr} {P : Nat → Nat → Forest → Prop} (hd : ∀ i Γ, MatchT grammar S X a i Γ none → P i i [])
    (hs : ∀ i k j Γ Γ₁ t₁ t₂, MatchT grammar S X a i Γ (some (k, Γ₁, t₁)) → P k j t₂ → P i j (t₁ ++ t₂))
    {i j : Nat} {Γ Γ' : Env} {ts : Forest} (h : MatchT grammar S X (.star a) i Γ (some (j, Γ', ts))) : P i j ts := by
  generalize he : Expr.star a = e at h
  generalize hr : some (j, Γ', ts) = r at h
  induction h generalizing j Γ' ts with
  | starDone h => cases he; cases hr; exact hd _ _ h
  | @starStep _ _ _ _ _ _ r' h1 _ _ ih =>
    cases he
    cases r' with
    | none => cases hr
    | some p => cases hr; exact hs _ _ _ _ _ _ _ h1 (ih rfl rfl)
  | _ => cases he

/-! ## Items -/

/-- The kind of a node of a block (sec-style-sheet-abstract-syntax). -/
def kindOf : CssNode → ItemKind
  | .rule _ => .rule
  | .atRule _ => .atRule
  | .declaration _ => .declaration

/-- The span of an item (sec-style-sheet-abstract-syntax). -/
def nodeSpan : CssNode → Span
  | .rule r => r.span
  | .atRule a => a.span
  | .declaration d => d.span

/-- The nonterminal of each kind of item (sec-style-sheet-syntax-rules). -/
def ItemKind.nt : ItemKind → Nat
  | .declaration => NT.CssDeclaration
  | .rule => NT.CssRule
  | .atRule => NT.CssAtRule

theorem itemOf_declaration (C : Ctx) {i j : Nat} {cs : Forest} (h : OkC (.node NT.CssDeclaration i j cs)) :
    itemOf C (.node NT.CssDeclaration i j cs) h = .declaration (declarationOf C (.node NT.CssDeclaration i j cs) h) := by
  unfold itemOf
  rw [dite_eq_right (show ¬ NT.CssDeclaration = NT.CssRule by decide), dite_eq_right (show ¬ NT.CssDeclaration = NT.CssAtRule by decide)]

theorem itemOf_rule (C : Ctx) {i j : Nat} {cs : Forest} (h : OkC (.node NT.CssRule i j cs)) :
    kindOf (itemOf C (.node NT.CssRule i j cs) h) = .rule ∧ nodeSpan (itemOf C (.node NT.CssRule i j cs) h) = ⟨i, j⟩ := by
  unfold itemOf
  rw [dite_eq_left (show NT.CssRule = NT.CssRule from rfl)]
  exact ⟨rfl, rfl⟩

theorem itemOf_atRule (C : Ctx) {i j : Nat} {cs : Forest} (h : OkC (.node NT.CssAtRule i j cs)) :
    kindOf (itemOf C (.node NT.CssAtRule i j cs) h) = .atRule ∧ nodeSpan (itemOf C (.node NT.CssAtRule i j cs) h) = ⟨i, j⟩ := by
  unfold itemOf
  rw [dite_eq_right (show ¬ NT.CssAtRule = NT.CssRule by decide), dite_eq_left (show NT.CssAtRule = NT.CssAtRule from rfl)]
  exact ⟨rfl, rfl⟩

theorem itemOf_kind (C : Ctx) (k : ItemKind) (i j : Nat) (cs : Forest) (h : OkC (.node k.nt i j cs)) :
    kindOf (itemOf C (.node k.nt i j cs) h) = k ∧ nodeSpan (itemOf C (.node k.nt i j cs) h) = ⟨i, j⟩ := by
  cases k
  · have := itemOf_declaration C h
    simp only [ItemKind.nt]
    rw [this]
    refine ⟨rfl, ?_⟩
    simp only [nodeSpan, declarationOf, dite_true]
  · exact itemOf_rule C h
  · exact itemOf_atRule C h

/-- A top-level item or an item of a block (sec-style-sheet-syntax-top, sec-style-sheet-syntax-rules):
    its tree has one child, the at-rule, rule or declaration that was read. -/
theorem item_tree {n : Nat} (hn : n = 132 ∨ n = 138) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) :
    ∃ k cs, ts = [.node n i j [.node (ItemKind.nt k) i j cs]] ∧ (n = 138 → ItemAt S i k j) := by
  have h135 : grammar.rules[135]? = some rule135 := by decide +kernel
  have h136 : grammar.rules[136]? = some rule136 := by decide +kernel
  have h139 : grammar.rules[139]? = some rule139 := by decide +kernel
  have hh : ∀ n, 130 ≤ n → n ≤ 179 → grammar.hidden n = false := by
    have : ((List.range 180).all fun n => !decide (130 ≤ n) || !grammar.hidden n) = true := by decide +kernel
    intro n h1 h2
    have := List.all_eq_true.mp this n (List.mem_range.mpr (by omega))
    simpa [h1] using this
  rcases hn with rfl | rfl
  · obtain ⟨cs, Γ₁, rfl, hb⟩ := t_ref (b := rule132) (by decide +kernel) (hh _ (by decide) (by decide)) h
    rcases t_choice hb with h | ⟨_, h⟩
    · obtain ⟨cs, _, rfl, _⟩ := t_ref h135 (hh _ (by decide) (by decide)) h
      exact ⟨.atRule, cs, rfl, by simp⟩
    · obtain ⟨cs, _, rfl, _⟩ := t_ref h136 (hh _ (by decide) (by decide)) h
      exact ⟨.rule, cs, rfl, by simp⟩
  · have hr := (t_run (by decide +kernel) h).1
    obtain ⟨k, hk⟩ := (blockItem_iff i j).mp hr
    obtain ⟨cs, Γ₁, rfl, hb⟩ := t_ref (b := rule138) (by decide +kernel) (hh _ (by decide) (by decide)) h
    -- the kind is that of the alternative that matched
    have fin : ∀ k', ItemAt S i k' j → ∀ cs', cs = [.node (ItemKind.nt k') i j cs'] →
        ∃ k cs_1, [PNode.node 138 i j cs] = [.node 138 i j [.node (ItemKind.nt k) i j cs_1]] ∧ (138 = 138 → ItemAt S i k j) :=
      fun k' hk' cs' h => ⟨k', cs', by rw [h], fun _ => hk'⟩
    rcases t_choice hb with h | ⟨_, h⟩
    · have h1 := (t_run (okE_ref rfl) h).1
      obtain ⟨cs', _, e, _⟩ := t_ref h135 (hh _ (by decide) (by decide)) h
      exact fin .atRule (.atRule h1) cs' e
    · obtain ⟨p, _, _, t2, h0, hA, rfl⟩ := t_seq h
      have hnr := (t_run (by decide +kernel) h0).1
      obtain ⟨rfl, rfl, rfl⟩ := t_not h0
      obtain ⟨p, _, _, t2, h0', hB, rfl⟩ := t_seq hA
      obtain ⟨rfl, rfl, rfl⟩ := t_and h0'
      rcases t_choice hB with h | ⟨_, h⟩
      · obtain ⟨p, _, _, t2, h0, hC, rfl⟩ := t_seq h
        have hv := (t_run (by decide +kernel) h0).1
        obtain ⟨rfl, rfl, rfl⟩ := t_and h0
        rw [run_and (by decide +kernel), run_seq (by decide +kernel)] at hv
        obtain ⟨_, hv, _⟩ := Option.map_eq_some_iff.mp hv
        obtain ⟨v, hv, h1⟩ := Option.bind_eq_some_iff.mp hv
        rw [run_lit1] at h1
        have h2 := (t_run (okE_ref rfl) hC).1
        obtain ⟨cs', _, e, _⟩ := t_ref h136 (hh _ (by decide) (by decide)) hC
        exact fin .rule (.rule hv (ch_some.mp h1).1 h2) cs' (by simp [e, ItemKind.nt, NT.CssRule])
      · obtain ⟨p, _, _, t2, h0, hC, rfl⟩ := t_seq h
        have h0r := (t_run (by decide +kernel) h0).1
        obtain ⟨rfl, rfl, rfl⟩ := t_not h0
        obtain ⟨cs', _, e, _⟩ := t_ref h139 (hh _ (by decide) (by decide)) hC
        have hk' : k = .declaration := by
          cases hk with
          | declaration => rfl
          | atRule h' =>
            exfalso
            rw [run_not (by decide +kernel), run_lit1] at hnr
            rw [ch_eq (atRule_at h')] at hnr; simp at hnr
          | rule hv h1 h' =>
            exfalso
            have := h0r
            rw [run_not (by decide +kernel), run_seq (by decide +kernel), show (Expr.ref 142) = .ref NT.CssValue from rfl, hv] at this
            simp only [Option.bind_some, run_lit1, ch_eq h1] at this
            simp at this
        subst hk'
        exact fin .declaration hk cs' (by simp [e, ItemKind.nt, NT.CssDeclaration])

/-- The elements of two lists correspond, one by one (sec-style-sheet-abstract-syntax). -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

/-- The kinds and ranges of the items below the nodes of a forest that `L` labels
    (sec-style-sheet-abstract-syntax). -/
def Good (n : Nat) (cs : Forest) (l : List (ItemKind × Nat × Nat)) : Prop :=
  All2 (fun c (x : ItemKind × Nat × Nat) =>
    ∃ ccs, c = .node n x.2.1 x.2.2 [.node (ItemKind.nt x.1) x.2.1 x.2.2 ccs])
    (cs.filter fun c => [Label.nt n].contains c.label) l

theorem css_tree {i j : Nat} {Γ Γ' : Env} {cs : Forest} (h : MatchT grammar S X rule130 i Γ (some (j, Γ', cs))) :
    ∃ l, Good 132 cs l ∧ SheetFrom S i (l.map (·.2)) j := by
  unfold rule130 at h
  obtain ⟨k, Γ₁, t₁, t₂, h1, h2, rfl⟩ := t_seq h
  have q1 := quiet_forest (L := [.nt 132]) h1 (by decide +kernel) _ rfl
  have hs := (sep_ends true 131 rfl i k).mp (t_run (by decide +kernel) h1).1
  have seps : ∀ {a b l}, Seps S true a b → SheetFrom S b l j → SheetFrom S a l j := by
    intro a b l h h'
    induction h with
    | refl => exact h'
    | step h1 _ ih => exact .sep h1 (ih h')
  have main := t_star (P := fun a b ts => (∀ x, ¬ SepTok S true a x) → b = j →
      ∃ l, Good 132 ts l ∧ SheetFrom S a (l.map (·.2)) b)
    (fun a _ _ _ _ => ⟨[], All2.nil, .nil⟩)
    (fun a c b Γ Γ₁ t₁ t₂ hm ih htok hb => by
      obtain ⟨p, _, u₁, u₂, m1, m2, rfl⟩ := t_seq hm
      have hr := (t_run (by decide +kernel) m1).1
      obtain ⟨kd, ccs, rfl, _⟩ := item_tree (.inl rfl) m1
      have q2 := quiet_forest (L := [.nt 132]) m2 (by decide +kernel) _ rfl
      have hs := (sep_ends true 131 rfl p c).mp (t_run (by decide +kernel) m2).1
      obtain ⟨l, hl, hf⟩ := ih hs.2 hb
      refine ⟨(kd, a, p) :: l, ?_, .item htok hr ?_⟩
      · unfold Good at hl ⊢
        rw [List.filter_append, List.filter_append, q2]
        exact All2.cons ⟨ccs, rfl⟩ hl
      · subst hb; exact seps hs.1 hf) h2 hs.2 rfl
  obtain ⟨l, hl, hf⟩ := main
  refine ⟨l, ?_, seps hs.1 hf⟩
  unfold Good at hl ⊢
  rw [List.filter_append, q1]; exact hl

theorem block_tree {i j : Nat} {Γ Γ' : Env} {cs : Forest} (h : MatchT grammar S X rule137 i Γ (some (j, Γ', cs))) :
    ∃ l e, Good 138 cs l ∧ BlockFrom S (i + 1) l e ∧ S[e]? = some 125 ∧ j = e + 1 := by
  unfold rule137 at h
  obtain ⟨p, _, t₀, _, h0, hA, rfl⟩ := t_seq h
  have q0 := quiet_forest (L := [.nt 138]) h0 rfl _ rfl
  have h0 := (t_run (by decide +kernel) h0).1
  rw [run_lit1] at h0
  obtain ⟨_, rfl⟩ := ch_some.mp h0
  obtain ⟨k, _, t₁, _, h1, hB, rfl⟩ := t_seq hA
  have q1 := quiet_forest (L := [.nt 138]) h1 (by decide +kernel) _ rfl
  have hs := (sep_ends false 133 rfl _ k).mp (t_run (by decide +kernel) h1).1
  obtain ⟨e, _, t₂, t₃, h2, h3, rfl⟩ := t_seq hB
  have q3 := quiet_forest (L := [.nt 138]) h3 rfl _ rfl
  have h3 := (t_run (by decide +kernel) h3).1
  rw [run_lit1] at h3
  obtain ⟨he, rfl⟩ := ch_some.mp h3
  have seps : ∀ {a b l e}, Seps S false a b → BlockFrom S b l e → BlockFrom S a l e := by
    intro a b l e h h'
    induction h with
    | refl => exact h'
    | step h1 _ ih => exact .sep h1 (ih h')
  have main := t_star (P := fun a b ts => (∀ x, ¬ SepTok S false a x) →
      ∃ l, Good 138 ts l ∧ BlockFrom S a l b)
    (fun a _ _ _ => ⟨[], All2.nil, .nil⟩)
    (fun a c b Γ Γ₁ t₁ t₂ hm ih htok => by
      obtain ⟨p, _, u₁, u₂, m1, m2, rfl⟩ := t_seq hm
      have n1 := (t_run (by decide +kernel) m1).1
      obtain ⟨rfl, rfl, rfl⟩ := t_not m1
      obtain ⟨p', _, v₁, v₂, m1', m2', rfl⟩ := t_seq m2
      have n2 := (t_run (by decide +kernel) m1').1
      obtain ⟨rfl, rfl, rfl⟩ := t_not m1'
      obtain ⟨p, _, u₁, u₂, m3, m4, rfl⟩ := t_seq m2'
      obtain ⟨kd, ccs, rfl, hi⟩ := item_tree (.inr rfl) m3
      have q2 := quiet_forest (L := [.nt 138]) m4 (by decide +kernel) _ rfl
      have hs := (sep_ends false 133 rfl p c).mp (t_run (by decide +kernel) m4).1
      obtain ⟨l, hl, hf⟩ := ih hs.2
      rw [run_not (by decide +kernel), run_lit1] at n1
      rw [run_not (by decide +kernel), run_lit2] at n2
      refine ⟨(kd, _, p) :: l, ?_, .item (fun hw => htok _ (.ws hw)) ?_ ?_ (hi rfl) (seps hs.1 hf)⟩
      · unfold Good at hl ⊢
        rw [List.filter_append, List.nil_append, List.nil_append, List.filter_append, q2]
        exact All2.cons ⟨ccs, rfl⟩ hl
      · refine ch_none.mp ?_
        split at n1
        · assumption
        · cases n1
      · split at n2
        · assumption
        · cases n2) h2 hs.2
  obtain ⟨l, hl, hf⟩ := main
  refine ⟨l, e, ?_, seps hs.1 hf, he, rfl⟩
  unfold Good at hl ⊢
  rw [List.filter_append, List.filter_append, List.filter_append, q0, q1, q3]
  simpa using hl

/-- The only child of a node is the one that `needC` takes (sec-style-sheet-abstract-syntax). -/
theorem needC_single {n i j : Nat} {c : PNode} (h : OkC (.node n i j [c])) (ls : List Label) (hr : ls ∈ cssReqs n) :
    (needC h ls hr).1 = c := by
  have := (needC h ls hr).2.1
  simpa using this

theorem itemOf_single (C : Ctx) {c c' : PNode} (e : c = c') (h : OkC c) : itemOf C c h = itemOf C c' (e ▸ h) := by
  subst e; rfl

/-- **`<!--` and `-->` are ignored** (css.syntax.cdo-cdc): for every text and every parse tree of
    `Css`, the style sheet that is constructed from the tree has exactly the rules and at-rules of a
    division of the text into items and separators (`SheetFrom`), in source order; the separators,
    `<!--` and `-->` among them, add nothing. -/
theorem sheetOf_items (C : Ctx) {i j : Nat} {Γ Γ' : Env} {t : PNode}
    (h : MatchT grammar C.S X (.ref NT.Css) i Γ (some (j, Γ', [t]))) (hc : OkC t) :
    ∃ l, SheetFrom C.S i l j ∧ (sheetOf C t hc).children.map nodeSpan = l.map fun x => ⟨x.1, x.2⟩ := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule130) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨l, hl, hf⟩ := css_tree hb
  refine ⟨_, hf, ?_⟩
  unfold sheetOf
  simp only
  -- the picked children, one by one
  have pv := picks_val [.nt NT.CssTopLevelItem] cs
  have key : ∀ (ps : List {c : PNode // c ∈ cs ∧ [Label.nt NT.CssTopLevelItem].contains c.label = true})
      (l : List (ItemKind × Nat × Nat)) (f : {x // x ∈ ps} → Option CssNode),
      (∀ x k a b ccs, x.1.1 = .node 132 a b [.node (ItemKind.nt k) a b ccs] → (f x).map nodeSpan = some ⟨a, b⟩) →
      All2 (fun c (x : ItemKind × Nat × Nat) =>
        ∃ ccs, c = .node 132 x.2.1 x.2.2 [.node (ItemKind.nt x.1) x.2.1 x.2.2 ccs]) (ps.map (·.1)) l →
      (ps.attach.filterMap f).map nodeSpan = l.map fun x => ⟨x.2.1, x.2.2⟩ := by
    intro ps
    induction ps with
    | nil => intro l f _ h; cases h; rfl
    | cons p ps ih =>
      intro l f hf h
      cases h with
      | cons h1 h2 =>
        obtain ⟨ccs, h1⟩ := h1
        rw [List.attach_cons, List.filterMap_cons]
        have := hf ⟨p, List.mem_cons_self ..⟩ _ _ _ _ h1
        obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp this
        rw [hy, List.filterMap_map]
        simp only [List.map_cons, hy']
        congr 1
        exact ih _ _ (fun x k a b ccs hx => hf ⟨x.1, List.mem_cons_of_mem _ x.2⟩ k a b ccs hx) h2
  rw [List.map_map]
  refine key _ l _ ?_ (pv ▸ hl)
  rintro ⟨⟨c, hcm⟩, hp⟩ k a b ccs rfl
  simp only [dite_true, show (132 : Nat) = NT.CssTopLevelItem from rfl, Option.map_some]
  rw [itemOf_single C (needC_single _ _ _) _, (itemOf_kind C k a b ccs _).2]

/-- **A block keeps its declarations, nested rules and at-rules** (css.syntax.nested-rules): for
    every text and every parse tree of `CssBlock`, the items of the block that is constructed from
    the tree are the items of a division of the text into items and separators (`BlockFrom`), of the
    same kinds and in source order. -/
theorem blockOf_items (C : Ctx) {i j : Nat} {Γ Γ' : Env} {t : PNode}
    (h : MatchT grammar C.S X (.ref NT.CssBlock) i Γ (some (j, Γ', [t]))) (hc : OkC t) :
    ∃ l e, BlockFrom C.S (i + 1) l e ∧ C.S[e]? = some 125 ∧ j = e + 1 ∧
      (blockOf C t hc).map (fun x => (kindOf x, nodeSpan x)) = l.map fun x => (x.1, ⟨x.2.1, x.2.2⟩) := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule137) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  obtain ⟨l, e, hl, hf, he, hj⟩ := block_tree hb
  refine ⟨l, e, hf, he, hj, ?_⟩
  unfold blockOf
  simp only
  have pv := picks_val [.nt NT.CssBlockItem] cs
  have key : ∀ (ps : List {c : PNode // c ∈ cs ∧ [Label.nt NT.CssBlockItem].contains c.label = true})
      (l : List (ItemKind × Nat × Nat)) (f : {x // x ∈ ps} → CssNode),
      (∀ x k a b ccs, x.1.1 = .node 138 a b [.node (ItemKind.nt k) a b ccs] →
        kindOf (f x) = k ∧ nodeSpan (f x) = ⟨a, b⟩) →
      All2 (fun c (x : ItemKind × Nat × Nat) =>
        ∃ ccs, c = .node 138 x.2.1 x.2.2 [.node (ItemKind.nt x.1) x.2.1 x.2.2 ccs]) (ps.map (·.1)) l →
      (ps.attach.map f).map (fun x => (kindOf x, nodeSpan x)) = l.map fun x => (x.1, ⟨x.2.1, x.2.2⟩) := by
    intro ps
    induction ps with
    | nil => intro l f _ h; cases h; rfl
    | cons p ps ih =>
      intro l f hf h
      cases h with
      | cons h1 h2 =>
        obtain ⟨ccs, h1⟩ := h1
        have := hf ⟨p, List.mem_cons_self ..⟩ _ _ _ _ h1
        rw [List.attach_cons]
        simp only [List.map_cons, this.1, this.2]
        congr 1
        have := ih _ _ (fun x k a b ccs hx => hf ⟨x.1, List.mem_cons_of_mem _ x.2⟩ k a b ccs hx) h2
        simp only [List.map_map] at this ⊢
        exact this
  refine key _ l _ ?_ (pv ▸ hl)
  rintro ⟨⟨c, hcm⟩, hp⟩ k a b ccs rfl
  simp only
  unfold blockItemOf
  rw [dite_eq_left (show (138 : Nat) = NT.CssBlockItem from rfl)]
  simp only
  rw [itemOf_single C (needC_single _ _ _) _]
  exact itemOf_kind C k a b ccs _


/-! ## Declarations -/

theorem quiet_nil {L : List Label} {ts : Forest} (h : ts.filter (fun c => L.contains c.label) = []) {c : PNode}
    (hc : c ∈ ts) : L.contains c.label = false := by
  cases hl : L.contains c.label with
  | false => rfl
  | true => have : c ∈ ts.filter (fun c => L.contains c.label) := List.mem_filter.mpr ⟨hc, hl⟩
            rw [h] at this; cases this

theorem mem_ref {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hv : grammar.hidden n = false) {i j : Nat}
    {Γ Γ' : Env} {ts : Forest} (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) {c : PNode} (hc : c ∈ ts) :
    ∃ cs Γ₁, c = .node n i j cs ∧ MatchT grammar S X b i Γ (some (j, Γ₁, cs)) := by
  obtain ⟨cs, Γ₁, rfl, h'⟩ := t_ref hb hv h
  simp only [List.mem_singleton] at hc
  exact ⟨cs, Γ₁, hc, h'⟩

/-- **The property of a declaration** (css.syntax.lenient-declaration, sec-style-sheet-abstract-syntax),
    for every text and every parse tree of `CssDeclaration`: the text up to the first white space or
    `:`, with a `:` after it or without. -/
theorem declarationOf_property (C : Ctx) {i j p : Nat} {Γ Γ' : Env} {t : PNode}
    (h : MatchT grammar C.S X (.ref NT.CssDeclaration) i Γ (some (j, Γ', [t]))) (hc : OkC t) (hp : PropRun C.S i p) :
    (declarationOf C t hc).property = C.str i p := by
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule139) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  have hp := (property_iff _ _).mpr hp
  rw [show NT.CssDeclarationProperty = 140 from rfl] at hp
  -- every property node ends at `p`
  have key : ∀ c ∈ cs, [Label.nt 140].contains c.label = true → c.stop = p := by
    intro c hc hl
    rcases t_choice hb with hb | ⟨_, hb⟩
    · obtain ⟨q, _, t₀, _, h0, hA, rfl⟩ := t_seq hb
      have q0 := quiet_forest (L := [.nt 140]) h0 rfl _ rfl
      have h0 := (t_run (by decide +kernel) h0).1
      rw [run_lit] at h0
      obtain ⟨a, b, rfl⟩ := lit2_some.mp h0
      obtain ⟨q, _, t₁, t₂, h1, h2, rfl⟩ := t_seq hA
      have q2 := quiet_forest (L := [.nt 140]) h2 (by decide +kernel) _ rfl
      rw [prop_skip a, prop_skip b] at hp
      have hq := (t_run (by decide +kernel) h1).1
      rw [show i + 1 + 1 = i + 2 from rfl, hq] at hp; cases hp
      rcases List.mem_append.mp hc with hc | hc
      · rw [quiet_nil q0 hc] at hl; cases hl
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨_, _, rfl, _⟩ := mem_ref (b := rule140) (by decide +kernel) (by decide +kernel) h1 hc
          rfl
        · rw [quiet_nil q2 hc] at hl; cases hl
    · obtain ⟨q, _, t₁, t₂, h1, h2, rfl⟩ := t_seq hb
      have q2 := quiet_forest (L := [.nt 140]) h2 (by decide +kernel) _ rfl
      have hq := (t_run (by decide +kernel) h1).1
      rw [hq] at hp; cases hp
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, _, rfl, _⟩ := mem_ref (b := rule140) (by decide +kernel) (by decide +kernel) h1 hc
        rfl
      · rw [quiet_nil q2 hc] at hl; cases hl
  simp only [declarationOf, dite_true]
  have hn := (needC hc [.nt NT.CssDeclarationProperty] (by decide)).2
  rw [key _ hn.1 hn.2]

/-- In a separator, each item of the value is a comment or one white space code point
    (sec-style-sheet-syntax-values). -/
theorem sep_nodes {a b v : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT grammar S X (.star (.ref 143)) a Γ (some (b, Γ', ts))) (hs : Seps S false a v)
    (hv : S[v]? = some 59 ∨ S[v]? = some 125) :
    ∀ c ∈ ts, (c.children.any fun c => c.label == .nt NT.CssComment) = true ∨
      (c.stop = c.start + 1 ∧ WsAt S c.start) := by
  refine t_star (P := fun a b ts => Seps S false a v → ∀ c ∈ ts,
      (c.children.any fun c => c.label == .nt NT.CssComment) = true ∨ (c.stop = c.start + 1 ∧ WsAt S c.start))
    (fun _ _ _ _ c hc => by cases hc) (fun a k b Γ Γ₁ t₁ t₂ hm ih hs => ?_) h hs
  have hr := (t_run (by decide +kernel) hm).1
  cases hs with
  | refl => rw [end_item hv] at hr; cases hr
  | step ht hs =>
    intro c hc
    cases ht with
    | ws hw =>
      have hk : k = a + 1 := by
        obtain ⟨d, hd, hw'⟩ := wsAt_iff.mp hw
        have hne : ∀ e, wsB e = false → d ≠ e := by rintro e he rfl; rw [hw'] at he; cases he
        have := item_plain hd (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
            hne _ (by decide), hne _ (by decide)⟩) (url_none hd (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)))
        rw [hr] at this; cases this; rfl
      subst hk
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, _, rfl, _⟩ := mem_ref (b := rule143) (by decide +kernel) (by decide +kernel) hm hc
        exact .inr ⟨rfl, hw⟩
      · exact ih hs c hc
    | comment hcm =>
      rw [item_cmt hcm] at hr; cases hr
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨cs, _, rfl, hb⟩ := mem_ref (b := rule143) (by decide +kernel) (by decide +kernel) hm hc
        left
        have h47 := cmt_start hcm
        have hu := url_none h47 (by decide) (by decide) (by decide)
        rcases t_choice hb with hb | ⟨_, hb⟩
        · exfalso
          have := (t_run (by decide +kernel) hb).1
          rw [r146, hu] at this
          simp [ch, h47] at this
        · obtain ⟨p, _, _, t2, h0, hA, rfl⟩ := t_seq hb
          obtain ⟨rfl, rfl, rfl⟩ := t_not h0
          rcases t_choice hA with hA | ⟨_, hA⟩
          · exfalso
            have := (t_run (by decide +kernel) hA).1
            rw [esc_no (by simp [h47])] at this; cases this
          · rcases t_choice hA with hA | ⟨hn, _⟩
            · obtain ⟨cs', _, rfl, _⟩ := t_ref (b := rule134) (by decide +kernel) (by decide +kernel) hA
              rfl
            · exfalso
              have := (match_none (S := S) (okE_ref (n := 134) rfl)).mp hn.toMatch
              rw [hcm] at this; cases this
      · exact ih hs c hc
    | cdo h => cases h
    | cdc h => cases h

theorem trimWs_ws {l : List Nat} (h : ∀ c ∈ l, isWs c = true) : trimWs l = [] := by
  have : l.dropWhile isWs = [] := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.dropWhile_cons, h a (List.mem_cons_self ..)]; exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)
  simp [trimWs, this]

/-- **An empty custom property has the empty value** (css.syntax.custom-property-empty), for every text
    and every parse tree of `CssDeclaration`: for `--x` with nothing but white space and comments
    before the `;` or `}`, the declaration has the property `--x` and the value `""`. -/
theorem declarationOf_empty (C : Ctx) {i j p w c v : Nat} {Γ Γ' : Env} {t : PNode}
    (h : MatchT grammar C.S X (.ref NT.CssDeclaration) i Γ (some (j, Γ', [t]))) (hc : OkC t)
    (h1 : C.S[i]? = some 45) (h2 : C.S[i + 1]? = some 45) (hp : PropRun C.S i p) (hw : WsRun C.S p w)
    (hcol : OptColon C.S w c) (hs : run C.S (.ref NT.CssSeparator) c = some v)
    (he : C.S[v]? = some 59 ∨ C.S[v]? = some 125) :
    declarationOf C t hc = { property := C.str i p, value := "", span := ⟨i, j⟩ } := by
  have hprop := declarationOf_property C h hc hp
  obtain ⟨cs, _, e, hb⟩ := t_ref (b := rule139) (by decide +kernel) (by decide +kernel) h
  simp only [List.cons.injEq, and_true] at e; subst e
  have hr := (property_iff _ _).mpr hp
  rw [show NT.CssDeclarationProperty = 140 from rfl, prop_skip h1, prop_skip h2] at hr
  have hcol' : (ch C.S 58 w).or (some w) = some c := by
    rcases hcol with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [ch_eq h]; rfl
    · rw [ch_none.mpr h]; rfl
  have hval : run C.S (.ref 142) c = some v := by rw [v_steps (sep_items hs)]; exact end_value he
  -- the first alternative of `CssDeclaration` is the one that matched
  have hfirst : ∃ Γ₂ Γ₃ t₀ t₁ vs t₂, MatchT grammar C.S X rule142 c Γ₂ (some (v, Γ₃, vs)) ∧
      cs = t₀ ++ (t₁ ++ (.node 142 c v vs :: t₂)) ∧
      (∀ L, L = [Label.nt 142] ∨ L = [Label.nt 143] → t₀.filter (fun c => L.contains c.label) = [] ∧
        t₁.filter (fun c => L.contains c.label) = [] ∧ t₂.filter (fun c => L.contains c.label) = []) := by
    rcases t_choice hb with hb | ⟨hn, _⟩
    · obtain ⟨q, _, t₀, _, h0, hA, rfl⟩ := t_seq hb
      have r0 := (t_run (by decide +kernel) h0).1
      rw [run_lit] at r0
      obtain ⟨_, _, rfl⟩ := lit2_some.mp r0
      obtain ⟨q, _, t₁, _, h3, hB, rfl⟩ := t_seq hA
      have r1 := (t_run (by decide +kernel) h3).1
      rw [show i + 1 + 1 = i + 2 from rfl, r1] at hr; cases hr
      obtain ⟨q, _, t₂, _, h4, hC, rfl⟩ := t_seq hB
      have r2 := (t_run (by decide +kernel) h4).1
      rw [(ws_iff _ _).mpr hw] at r2; cases r2
      obtain ⟨q, _, t₃, _, h5, hD, rfl⟩ := t_seq hC
      have r3 := (t_run (by decide +kernel) h5).1
      rw [run_opt (by decide +kernel), run_lit1, hcol'] at r3; cases r3
      obtain ⟨q, _, t₄, t₅, h6, h7, rfl⟩ := t_seq hD
      have r4 := (t_run (by decide +kernel) h6).1
      rw [hval] at r4; cases r4
      obtain ⟨vs, _, rfl, hv⟩ := t_ref (b := rule142) (by decide +kernel) (by decide +kernel) h6
      refine ⟨_, _, t₀, t₁ ++ (t₂ ++ t₃), vs, t₅, hv, by simp, ?_⟩
      rintro L (rfl | rfl) <;>
      · refine ⟨quiet_forest h0 rfl _ rfl, ?_, quiet_forest h7 (by decide +kernel) _ rfl⟩
        rw [List.filter_append, List.filter_append, quiet_forest h3 (by decide +kernel) _ rfl,
          quiet_forest h4 (by decide +kernel) _ rfl, quiet_forest h5 (by decide +kernel) _ rfl] <;> rfl
    · exfalso
      have hn := (match_none (S := C.S) (by decide +kernel)).mp hn.toMatch
      rw [run_seq (by decide +kernel), run_lit, lit2_some.mpr ⟨h1, h2, rfl⟩] at hn
      simp only [Option.bind_some] at hn
      rw [run_seq (by decide +kernel), show i + 2 = i + 1 + 1 from rfl, hr] at hn
      simp only [Option.bind_some] at hn
      rw [run_seq (by decide +kernel), (ws_iff _ _).mpr hw] at hn
      simp only [Option.bind_some] at hn
      rw [run_seq (by decide +kernel), run_opt (by decide +kernel), run_lit1, hcol'] at hn
      simp only [Option.bind_some] at hn
      rw [run_seq (by decide +kernel), hval] at hn
      simp only [Option.bind_some] at hn
      rcases he with he | he
      · rw [(declEnd_iff _ (v + 1)).mpr (.inl ⟨he, rfl⟩)] at hn; cases hn
      · rw [(declEnd_iff _ v).mpr (.inr ⟨he, rfl⟩)] at hn; cases hn
  obtain ⟨Γ₂, Γ₃, t₀, t₁, vs, t₂, hv, rfl, hq⟩ := hfirst
  have hvalue : (declarationOf C (.node NT.CssDeclaration i j (t₀ ++ (t₁ ++ (.node 142 c v vs :: t₂)))) hc).value = "" := by
    simp only [declarationOf, dite_true]
    have hn := (needC hc [.nt NT.CssValue] (by decide)).2
    generalize (needC hc [.nt NT.CssValue] _).1 = nv at hn
    have hnv : nv = .node 142 c v vs := by
      obtain ⟨a0, a1, a2⟩ := hq _ (.inl rfl)
      have hl := hn.2
      rcases List.mem_append.mp hn.1 with hm | hm
      · rw [show NT.CssValue = 142 from rfl, quiet_nil a0 hm] at hl; cases hl
      · rcases List.mem_append.mp hm with hm | hm
        · rw [show NT.CssValue = 142 from rfl, quiet_nil a1 hm] at hl; cases hl
        · rcases List.mem_cons.mp hm with rfl | hm
          · rfl
          · rw [show NT.CssValue = 142 from rfl, quiet_nil a2 hm] at hl; cases hl
    subst hnv
    obtain ⟨a0, a1, a2⟩ := hq _ (.inr rfl)
    have conv : ∀ ts : Forest, ts.filter (fun c => c.label == .nt NT.CssValueItem) = ts.filter (fun c => [Label.nt 143].contains c.label) := by
      intro ts; congr 1; funext c; simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    have hfst : (t₀ ++ (t₁ ++ (.node 142 c v vs :: t₂))).filter (fun c => c.label == .nt NT.CssValueItem) = [] := by
      rw [conv, List.filter_append, List.filter_append, List.filter_cons, a0, a1, a2]; rfl
    rw [hfst, List.nil_append]
    -- the items of the value
    obtain ⟨q, _, u₁, u₂, m1, m2, rfl⟩ := t_seq hv
    obtain ⟨rfl, rfl, rfl⟩ := t_and m2
    have hnodes := sep_nodes m1 ((sep_ends false 133 rfl c _).mp hs).1 he
    unfold valueOf
    simp only
    rw [trimWs_ws]
    · rfl
    · intro d hd
      obtain ⟨n, hn, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨hn, hnc⟩ := List.mem_filter.mp hn
      have hn : n ∈ u₁ := by
        have := (List.mem_filter.mp hn).1
        simpa [PNode.children] using this
      rcases hnodes n hn with h | ⟨h, hw⟩
      · rw [h] at hnc; cases hnc
      · obtain ⟨x, hx, hw⟩ := hw
        rw [h] at hd
        have : C.cps n.start (n.start + 1) = [x] := by
          apply List.ext_getElem?
          intro k
          unfold Ctx.cps
          rw [Array.getElem?_toList, sub_get]
          cases k with
          | zero => simpa using hx
          | succ k => simp
        rw [this] at hd
        simp only [List.mem_singleton] at hd; subst hd
        cases hw <;> first | rfl | (simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega)
  rw [← hprop, ← hvalue]
  simp only [declarationOf, dite_true]

end

end SvelteSyntax.Pkg17Styling01
