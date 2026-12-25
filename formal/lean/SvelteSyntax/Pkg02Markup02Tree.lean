/-
  Annex D.4 (SvelteSyntax), work package 02-markup-02: facts about the parse tree
  (sec-grammar-notation-goal) that say where the construction of the abstract syntax decodes
  character references (sec-character-references): which nodes have the content of a `textarea`
  element (sec-raw-text-elements), and that a regular element has such content exactly when its tag
  name is `textarea` (markup.textarea.content, markup.textarea.decoding).
-/
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Pkg02Markup02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

variable {g : Grammar} {S : Array Nat} {X : Ext}

/-! ## The steps of Match, read backwards (sec-match) -/

theorem inv_lit {cps ci i Γ r} (h : MatchT g S X (.lit cps ci) i Γ r) :
    r = (litStep S cps ci i).map (·, Γ, []) := by cases h; rfl
theorem inv_cls {neg rs i Γ r} (h : MatchT g S X (.cls neg rs) i Γ r) :
    r = (clsStep S neg rs i).map (·, Γ, []) := by cases h; rfl
theorem inv_any {i Γ r} (h : MatchT g S X .any i Γ r) : r = (anyStep S i).map (·, Γ, []) := by
  cases h; rfl
theorem inv_ref {n i Γ r} (h : MatchT g S X (.ref n) i Γ r) : ∃ b r', g.rules[n]? = some b ∧
    MatchT g S X b i Γ r' ∧ r = r'.map fun p => (p.1, Γ, g.node n i p.1 p.2.2) := by
  cases h with | ref hb hm => exact ⟨_, _, hb, hm, rfl⟩
theorem inv_capture {x e i Γ r} (h : MatchT g S X (.capture x e) i Γ r) : ∃ r',
    MatchT g S X e i Γ r' ∧ r = r'.map fun p => (p.1, (x, slice S i p.1) :: p.2.1, p.2.2) := by
  cases h with | capture hm => exact ⟨_, hm, rfl⟩
theorem inv_seq {a b i Γ r} (h : MatchT g S X (.seq a b) i Γ r) :
    (MatchT g S X a i Γ none ∧ r = none) ∨ ∃ j Γ₁ ts r', MatchT g S X a i Γ (some (j, Γ₁, ts)) ∧
      MatchT g S X b j Γ₁ r' ∧ r = r'.map fun p => (p.1, p.2.1, ts ++ p.2.2) := by
  cases h with
  | seqFail h => exact .inl ⟨h, rfl⟩
  | seqOk h₁ h₂ => exact .inr ⟨_, _, _, _, h₁, h₂, rfl⟩
theorem inv_choice {a b i Γ r} (h : MatchT g S X (.choice a b) i Γ r) :
    (∃ p, MatchT g S X a i Γ (some p) ∧ r = some p) ∨ (MatchT g S X a i Γ none ∧ MatchT g S X b i Γ r) := by
  cases h with
  | choiceOk h => exact .inl ⟨_, h, rfl⟩
  | choiceNext h₁ h₂ => exact .inr ⟨h₁, h₂⟩
theorem inv_plus {e i Γ r} (h : MatchT g S X (.plus e) i Γ r) :
    MatchT g S X (.seq e (.star e)) i Γ r := by cases h; assumption
theorem inv_and {e i Γ r} (h : MatchT g S X (.and e) i Γ r) : ∃ r', MatchT g S X e i Γ r' ∧
    r = r'.map fun _ => (i, Γ, []) := by cases h with | and h => exact ⟨_, h, rfl⟩
theorem inv_not {e i Γ r} (h : MatchT g S X (.not e) i Γ r) : ∃ r', MatchT g S X e i Γ r' ∧
    r = if r'.isSome then none else some (i, Γ, []) := by cases h with | not h => exact ⟨_, h, rfl⟩

/-- A successful sequence is two successes (sec-match step 7). -/
theorem inv_seq_some {a b i Γ j Γ' ts} (h : MatchT g S X (.seq a b) i Γ (some (j, Γ', ts))) :
    ∃ k Γ₁ t₁ t₂, MatchT g S X a i Γ (some (k, Γ₁, t₁)) ∧ MatchT g S X b k Γ₁ (some (j, Γ', t₂)) ∧
      ts = t₁ ++ t₂ := by
  rcases inv_seq h with ⟨-, h⟩ | ⟨k, Γ₁, t₁, r', h₁, h₂, he⟩
  · cases h
  · cases r' with
    | none => cases he
    | some p => obtain ⟨p1, p2, p3⟩ := p; cases he; exact ⟨k, Γ₁, t₁, p3, h₁, h₂, rfl⟩

/-! ## Labels that a production does not produce -/

/-- A sufficient condition for no item of the forest of a match of `e` to have a label in `ls`
    (sec-grammar-notation-goal). `H` answers for the hidden nonterminals, whose items take their
    place in the forest (sec-grammar-notation-productions). -/
def avoidsWith (g : Grammar) (ls : List Label) (H : Nat → Bool) : Expr → Bool
  | .lit .. | .cls .. | .any | .backref _ | .and _ | .not _ => true
  | .ref n => if g.hidden n then H n else !ls.contains (.nt n)
  | .ext x => !ls.contains (.ext x)
  | .capture _ e | .opt e | .star e | .plus e => avoidsWith g ls H e
  | .seq a b | .choice a b => avoidsWith g ls H a && avoidsWith g ls H b

/-- `avoidsWith` with hidden nonterminals inside each other up to the depth `d`
    (sec-grammar-notation-productions). -/
def avoids (g : Grammar) (ls : List Label) : Nat → Expr → Bool
  | 0 => avoidsWith g ls fun _ => false
  | d + 1 => avoidsWith g ls fun n => match g.rules[n]? with
    | some b => avoids g ls d b
    | none => true

/-- The condition is sound (sec-grammar-notation-goal). -/
theorem MatchT.avoids {ls : List Label} {e i Γ r} (h : MatchT g S X e i Γ r) :
    ∀ d j Γ' ts, r = some (j, Γ', ts) → avoids g ls d e = true → hasLabel ls ts = false := by
  have app : ∀ a b : Forest, hasLabel ls (a ++ b) = (hasLabel ls a || hasLabel ls b) := by
    intro a b; simp [hasLabel, List.any_append]
  have eqn : ∀ d, ∃ H, Pkg02Markup02.avoids g ls d = avoidsWith g ls H := by
    intro d; cases d <;> exact ⟨_, rfl⟩
  induction h with
  | lit | cls | any | backref =>
    intro d j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; rfl
  | seqFail => intro d j Γ' ts hr; cases hr
  | optNone | starDone => intro d j Γ' ts hr _; cases hr; rfl
  | and =>
    intro d j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; rfl
  | not =>
    intro d j Γ' ts hr _
    split at hr
    · cases hr
    · cases hr; rfl
  | @ext x i Γ =>
    intro d j Γ' ts hr ha
    obtain ⟨H, hH⟩ := eqn d
    rw [hH] at ha
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h
    simpa [avoidsWith, hasLabel, PNode.label] using ha
  | @ref n b i Γ r hb _ ih =>
    intro d j Γ' ts hr ha
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    unfold Grammar.node
    cases d with
    | zero =>
      simp only [Pkg02Markup02.avoids, avoidsWith] at ha
      split at ha
      · cases ha
      · rename_i hh; simpa [hh, hasLabel, PNode.label] using ha
    | succ d =>
      simp only [Pkg02Markup02.avoids, avoidsWith, hb] at ha
      split at ha
      · rename_i hh; rw [hh]; exact ih d _ _ _ rfl ha
      · rename_i hh; simpa [hh, hasLabel, PNode.label] using ha
  | capture _ ih =>
    intro d j Γ' ts hr ha
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    obtain ⟨H, hH⟩ := eqn d
    exact ih d _ _ _ rfl (by rw [hH] at ha ⊢; exact ha)
  | seqOk _ _ ih₁ ih₂ =>
    intro d j Γ' ts hr ha
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    obtain ⟨H, hH⟩ := eqn d
    rw [hH] at ha
    simp only [avoidsWith, Bool.and_eq_true] at ha
    rw [app, ih₁ d _ _ _ rfl (by rw [hH]; exact ha.1), ih₂ d _ _ _ rfl (by rw [hH]; exact ha.2)]
    rfl
  | starStep _ _ ih₁ ih₂ =>
    intro d j Γ' ts hr ha
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    obtain ⟨H, hH⟩ := eqn d
    rw [app, ih₁ d _ _ _ rfl (by rw [hH] at ha ⊢; exact ha), ih₂ d _ _ _ rfl ha]
    rfl
  | choiceOk _ ih =>
    intro d j Γ' ts hr ha
    obtain ⟨H, hH⟩ := eqn d
    rw [hH] at ha
    simp only [avoidsWith, Bool.and_eq_true] at ha
    exact ih d _ _ _ hr (by rw [hH]; exact ha.1)
  | choiceNext _ _ _ ih =>
    intro d j Γ' ts hr ha
    obtain ⟨H, hH⟩ := eqn d
    rw [hH] at ha
    simp only [avoidsWith, Bool.and_eq_true] at ha
    exact ih d _ _ _ hr (by rw [hH]; exact ha.2)
  | optOk _ ih =>
    intro d j Γ' ts hr ha
    obtain ⟨H, hH⟩ := eqn d
    exact ih d _ _ _ hr (by rw [hH] at ha ⊢; exact ha)
  | plus _ ih =>
    intro d j Γ' ts hr ha
    obtain ⟨H, hH⟩ := eqn d
    refine ih d _ _ _ hr ?_
    rw [hH] at ha ⊢
    simp only [avoidsWith] at ha ⊢
    simp [ha]

/-! ## A property of every node -/

/-- Every node of a parse tree has the property `Q` of its nonterminal, its range and its children
    (sec-grammar-notation-goal). -/
inductive Tree (Q : Nat → Nat → Nat → Forest → Prop) : PNode → Prop
  | node {n i j cs} : Q n i j cs → (∀ c ∈ cs, Tree Q c) → Tree Q (.node n i j cs)
  | ext {x i j} : Tree Q (.ext x i j)

/-- A property that holds for every successful match of the definition of every visible nonterminal
    holds at every node of a parse tree (sec-grammar-notation-goal). -/
theorem MatchT.tree {Q : Nat → Nat → Nat → Forest → Prop}
    (hQ : ∀ n b i Γ j Γ' cs, g.rules[n]? = some b → g.hidden n = false →
      MatchT g S X b i Γ (some (j, Γ', cs)) → Q n i j cs)
    {e i Γ r} (h : MatchT g S X e i Γ r) : ∀ j Γ' ts, r = some (j, Γ', ts) → ∀ t ∈ ts, Tree Q t := by
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; simp
  | seqFail => intro j Γ' ts hr; cases hr
  | optNone | starDone => intro j Γ' ts hr; cases hr; simp
  | and =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; simp
  | not =>
    intro j Γ' ts hr
    split at hr
    · cases hr
    · cases hr; simp
  | ext =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h
    intro t ht; simp at ht; subst ht; exact .ext
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    unfold Grammar.node
    split
    · exact ih _ _ _ rfl
    · rename_i hh
      intro t ht; simp at ht; subst ht
      exact .node (hQ n b _ _ _ _ _ hb (by simpa using hh) hm) (ih _ _ _ rfl)
  | capture _ ih =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h; exact ih _ _ _ rfl
  | seqOk _ _ ih₁ ih₂ | starStep _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih₁ _ _ _ rfl t ht
    · exact ih₂ _ _ _ rfl t ht
  | choiceOk _ ih | choiceNext _ _ _ ih | optOk _ ih | plus _ ih => exact ih

/-! ## Tag names -/

/-- The code points that end a tag name (sec-elements-syntax, `ElementName`, `ElementNameEnd`). -/
def nameEnds : List (Nat × Nat) :=
  [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (47, 47), (62, 62), (160, 160),
   (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287),
   (12288, 12288), (65279, 65279)]

/-- Whether a code point of a tag name is at `k` (sec-elements-syntax, `ElementName`). -/
def NameAt (S : Array Nat) (k : Nat) : Prop := ∃ c, S[k]? = some c ∧ inRanges c nameEnds = false

theorem rule_name : grammar.rules[NT.ElementName]? = some (.plus (.cls true nameEnds)) := by
  decide +kernel

theorem star_name {Γ : Env} {k j : Nat} {Γ' ts}
    (h : MatchT grammar S X (.star (.cls true nameEnds)) k Γ (some (j, Γ', ts))) :
    ts = [] ∧ k ≤ j ∧ (∀ m, k ≤ m → m < j → NameAt S m) ∧ ¬ NameAt S j := by
  generalize he : Expr.star (.cls true nameEnds) = e at h
  generalize hr : some (j, Γ', ts) = r at h
  induction h generalizing ts with
  | starDone h =>
    cases he; cases hr
    refine ⟨rfl, Nat.le_refl _, fun m _ _ => by omega, ?_⟩
    rintro ⟨c, hc, hn⟩
    have := inv_cls h
    simp [clsStep, hc, hn] at this
  | starStep h _ _ ih =>
    cases he
    rename_i i' _ _ _ _ r' _ _
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      obtain ⟨h1, h2, h3, h4⟩ := ih rfl rfl
      have hc := inv_cls h
      unfold clsStep at hc
      split at hc
      · rename_i c hs
        split at hc
        · rename_i hn
          cases hc
          refine ⟨by simp [h1], by omega, ?_, h4⟩
          intro m hm hmj
          rcases Nat.lt_or_ge i' m with hk | hk
          · exact h3 m hk hmj
          · have : m = i' := by omega
            subst this; exact ⟨c, hs, by simpa using hn⟩
        · cases hc
      · cases hc
  | _ => cases he

/-- `ElementName` matches the longest run of name code points (sec-elements-syntax), with an empty
    forest. -/
theorem name_match {Γ : Env} {a e : Nat} {Γ' ts}
    (h : MatchT grammar S X (.ref NT.ElementName) a Γ (some (e, Γ', ts))) :
    ts = [.node NT.ElementName a e []] ∧ a < e ∧ (∀ m, a ≤ m → m < e → NameAt S m) ∧ ¬ NameAt S e := by
  obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
  rw [rule_name] at hb
  cases hb
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    obtain ⟨k, Γ₁, t₁, t₂, h₁, h₂, rfl⟩ := inv_seq_some (inv_plus hm)
    have hc := inv_cls h₁
    unfold clsStep at hc
    split at hc
    · rename_i c hs
      split at hc
      · rename_i hn
        cases hc
        obtain ⟨rfl, h2, h3, h4⟩ := star_name h₂
        refine ⟨by simp [Grammar.node, show grammar.hidden NT.ElementName = false by decide +kernel],
          by omega, ?_, h4⟩
        intro m hm hmj
        rcases Nat.lt_or_ge a m with hk | hk
        · exact h3 m hk hmj
        · have : m = a := by omega
          subst this; exact ⟨c, hs, by simpa using hn⟩
      · cases hc
    · cases hc

theorem litAt_get {cs : List Nat} : ∀ {i : Nat}, litAt S false cs i = true ↔
    ∀ k < cs.length, S[i + k]? = cs[k]? := by
  induction cs with
  | nil => intro i; simp [litAt]
  | cons c cs ih =>
    intro i
    unfold litAt
    constructor
    · intro h k hk
      split at h
      · rename_i d hd
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h
        cases k with
        | zero => simp [hd, h.1]
        | succ k =>
          have := (ih.mp h.2) k (by simpa using hk)
          simpa [Nat.add_assoc, Nat.add_comm 1] using this
      · cases h
    · intro h
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
      rw [h0]
      simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_and]
      apply ih.mpr
      intro k hk
      have := h (k + 1) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem slice_get (i j k : Nat) : (slice S i j)[k]? = if k < j - i then S[i + k]? else none := by
  unfold slice
  rw [Array.getElem?_toList, Array.getElem?_extract]
  by_cases h : k < j - i
  · rw [ite_eq_left h]
    split
    · rfl
    · rename_i h'
      rw [Array.getElem?_eq_none (by omega)]
  · rw [ite_eq_right h]
    split
    · omega
    · rfl

/-- The slice of a literal that is at `i` (sec-match step 1). -/
theorem slice_lit {cs : List Nat} {i j : Nat} (h : litAt S false cs i = true) (hj : j = i + cs.length) :
    slice S i j = cs := by
  apply List.ext_getElem?
  intro k
  rw [slice_get]
  split
  · exact litAt_get.mp h k (by omega)
  · rw [List.getElem?_eq_none (by omega)]

theorem lit_slice {cs : List Nat} {i j : Nat} (hj : i ≤ j) (h : slice S i j = cs)
    (hS : ∀ m, i ≤ m → m < j → NameAt S m) : litAt S false cs i = true ∧ j = i + cs.length := by
  have hl : cs.length = j - i := by
    rcases Nat.lt_trichotomy cs.length (j - i) with hl | hl | hl
    · exfalso
      have := slice_get (S := S) i j cs.length
      rw [h, List.getElem?_eq_none (Nat.le_refl _), ite_eq_left hl] at this
      obtain ⟨c, hc, -⟩ := hS (i + cs.length) (by omega) (by omega)
      rw [hc] at this; cases this
    · exact hl
    · exfalso
      have := slice_get (S := S) i j (j - i)
      rw [h, ite_eq_right (by omega), List.getElem?_eq_none_iff] at this
      omega
  refine ⟨litAt_get.mpr ?_, by omega⟩
  intro k hk
  have := slice_get (S := S) i j k
  rw [h, ite_eq_left (by omega)] at this
  exact this.symm

theorem rule_end : grammar.rules[NT.ElementNameEnd]? =
    some (.choice (.ref 1) (.choice (.lit [47] false) (.choice (.lit [62] false) (.not .any)))) := by
  decide +kernel

/-- White space (sec-white-space-syntax), as ranges. -/
def wsRanges : List (Nat × Nat) :=
  [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (160, 160), (5760, 5760), (8192, 8202),
   (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]

theorem rule_ws : grammar.rules[1]? = some (.plus (.cls false wsRanges)) := by decide +kernel

theorem nameEnds_iff (c : Nat) : inRanges c nameEnds = (inRanges c wsRanges || c == 47 || c == 62) := by
  rw [Bool.eq_iff_iff]
  simp only [inRanges, nameEnds, wsRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem lit1 {c i : Nat} : litStep S [c] false i = if S[i]? = some c then some (i + 1) else none := by
  unfold litStep litAt
  cases hs : S[i]? with
  | none => simp
  | some d => simp [litAt]

/-- `ElementNameEnd` succeeds exactly where no name code point follows (sec-elements-syntax). -/
theorem end_match {Γ : Env} {p : Nat} {r}
    (h : MatchT grammar S X (.ref NT.ElementNameEnd) p Γ r) : r.isSome = true ↔ ¬ NameAt S p := by
  obtain ⟨b, r', hb, hm, rfl⟩ := inv_ref h
  rw [rule_end] at hb
  cases hb
  rw [Option.isSome_map]
  have ws : ∀ {r}, MatchT grammar S X (.ref 1) p Γ r → (r.isSome = true →
      ∃ c, S[p]? = some c ∧ inRanges c wsRanges = true) ∧ (r = none →
      ∀ c, S[p]? = some c → inRanges c wsRanges = false) := by
    intro r h
    obtain ⟨b, r', hb, hm, rfl⟩ := inv_ref h
    rw [rule_ws] at hb; cases hb
    constructor
    · intro hs
      cases r' with
      | none => cases hs
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨k, Γ₁, t₁, t₂, h₁, -, -⟩ := inv_seq_some (inv_plus hm)
        have hc := inv_cls h₁
        unfold clsStep at hc
        split at hc
        · rename_i c hs
          split at hc
          · rename_i hn; exact ⟨c, hs, by simpa using hn⟩
          · cases hc
        · cases hc
    · intro hs c hc
      cases r' with
      | some q => cases hs
      | none =>
        have key : MatchT grammar S X (.cls false wsRanges) p Γ none := by
          rcases inv_seq (inv_plus hm) with ⟨h, -⟩ | ⟨j, Γ₁, ts, r', -, h2, he⟩
          · exact h
          · exfalso
            cases r' with
            | some _ => cases he
            | none =>
              generalize hx : Expr.star (.cls false wsRanges) = e at h2
              generalize hy : (none : Option (Nat × Env × Forest)) = r at h2
              clear he h hm hc hs
              induction h2 with
              | starDone => cases hy
              | starStep _ _ _ ih =>
                rename_i r'' _ _ _
                cases r'' with
                | none => exact ih hx rfl
                | some _ => cases hy
              | _ => cases hx
        have := inv_cls key
        unfold clsStep at this
        rw [hc] at this
        simpa using this
  rcases inv_choice hm with ⟨q, h1, rfl⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, hw⟩ := (ws h1).1 rfl
    simp only [Option.isSome_some, true_iff]
    rintro ⟨c', hc', hn⟩
    rw [hc] at hc'; cases hc'
    rw [nameEnds_iff, hw] at hn; cases hn
  have hw := (ws h1).2 rfl
  have no : ∀ c, (c = 47 ∨ c = 62) → S[p]? = some c → ¬ NameAt S p := by
    rintro c hc hs ⟨c', hc', hn⟩
    rw [hs] at hc'; cases hc'
    rcases hc with rfl | rfl <;> exact absurd hn (by decide)
  rcases inv_choice h2 with ⟨q, h3, rfl⟩ | ⟨h3, h4⟩
  · have := inv_lit h3
    rw [lit1] at this
    split at this
    · rename_i hs; simp [no 47 (.inl rfl) hs]
    · cases this
  have h3 := inv_lit h3
  rw [lit1] at h3
  rcases inv_choice h4 with ⟨q, h5, rfl⟩ | ⟨h5, h6⟩
  · have := inv_lit h5
    rw [lit1] at this
    split at this
    · rename_i hs; simp [no 62 (.inr rfl) hs]
    · cases this
  have h5 := inv_lit h5
  rw [lit1] at h5
  obtain ⟨r'', h7, rfl⟩ := inv_not h6
  have h7 := inv_any h7
  unfold anyStep at h7
  split at h7
  · rename_i hp
    subst h7
    have hs : S[p]? = some S[p] := Array.getElem?_eq_getElem hp
    simp only [Option.map_some, Option.isSome_some, ite_true, Option.isSome_none, Bool.false_eq_true,
      false_iff, Classical.not_not]
    refine ⟨S[p], hs, ?_⟩
    rw [nameEnds_iff, hw _ hs]
    rw [hs] at h3 h5
    have h3 : S[p] ≠ 47 := by intro h; simp [h] at h3
    have h5 : S[p] ≠ 62 := by intro h; simp [h] at h5
    simp [h3, h5]
  · rename_i hp
    subst h7
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false, Option.isSome_some,
      true_iff]
    rintro ⟨c, hc, -⟩
    rw [Array.getElem?_eq_none (by omega)] at hc; cases hc

/-- The literals of a choice of literals. -/
def lits : Expr → Option (List (List Nat))
  | .lit cs false => some [cs]
  | .choice a b => match lits a, lits b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | _ => none

theorem lits_some {e : Expr} : ∀ {Ls i Γ j Γ' ts}, lits e = some Ls →
    MatchT grammar S X e i Γ (some (j, Γ', ts)) → ∃ L ∈ Ls, litAt S false L i = true ∧ j = i + L.length := by
  induction e with
  | lit cs ci =>
    intro Ls i Γ j Γ' ts hl h
    cases ci with
    | true => cases hl
    | false =>
      cases hl
      have := inv_lit h
      unfold litStep at this
      split at this
      · rename_i hh; cases this; exact ⟨cs, List.mem_singleton.mpr rfl, hh, rfl⟩
      · cases this
  | choice a b iha ihb =>
    intro Ls i Γ j Γ' ts hl h
    unfold lits at hl
    split at hl
    · rename_i x y hx hy
      cases hl
      rcases inv_choice h with ⟨p, h, hp⟩ | ⟨-, h⟩
      · cases hp
        obtain ⟨L, hL, h⟩ := iha hx h; exact ⟨L, List.mem_append_left _ hL, h⟩
      · obtain ⟨L, hL, h⟩ := ihb hy h; exact ⟨L, List.mem_append_right _ hL, h⟩
    · cases hl
  | _ => intro Ls i Γ j Γ' ts hl; cases hl

/-- The tag name `textarea`. -/
def textarea : List Nat := [116, 101, 120, 116, 97, 114, 101, 97]

/-- A name that is a literal of a lookahead `"<" L ElementNameEnd` is `L` (sec-elements-syntax). -/
theorem guard_name {a e : Nat} {L : List Nat} (hL : L.all (fun c => !inRanges c nameEnds) = true)
    (h1 : litAt S false L a = true) (h2 : ¬ NameAt S (a + L.length))
    (h3 : ∀ m, a ≤ m → m < e → NameAt S m) (h4 : ¬ NameAt S e) (h5 : a ≤ e) : slice S a e = L := by
  apply slice_lit h1
  rcases Nat.lt_trichotomy e (a + L.length) with h | h | h
  · exfalso
    apply h4
    have hk : e - a < L.length := by omega
    have := litAt_get.mp h1 (e - a) hk
    rw [show a + (e - a) = e by omega, List.getElem?_eq_getElem hk] at this
    refine ⟨_, this, ?_⟩
    simpa using List.all_eq_true.mp hL _ (List.getElem_mem hk)
  · exact h
  · exact absurd (h3 _ (by omega) h) h2

/-! ## The content of regular elements -/

/-- The label of the content of a `textarea` (sec-raw-text-elements). -/
abbrev textareaLabel : List Label := [.nt NT.RegularElementTextareaContent]

/-- What is checked of one alternative of `RegularElement` and `RegularElementOmittedEnd`
    (sec-elements-syntax): a lookahead for the tag name, `<`, the name, and a rest that produces no
    content; or, for names other than `textarea`, no `RegularElementTextareaContent`; or, for the name
    `textarea`, no other content. -/
def altOk : Expr → Bool
  | .seq (.and (.seq (.lit [60] false) G)) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) tail)) =>
    (avoids grammar textareaLabel 1 tail && avoids grammar contentAlts 1 tail) ||
    match G with
    | .seq L (.ref 23) => match lits L with
      | some Ls => Ls.all (fun l => l.all fun c => !inRanges c nameEnds) &&
          ((Ls.all (· != textarea) && avoids grammar textareaLabel 1 tail) ||
           (Ls.all (· == textarea) && avoids grammar contentAlts 1 tail))
      | none => false
    | _ => false
  | .seq (.lit [60] false) (.seq (.not (.ref 28)) (.seq (.capture 0 (.ref 22)) tail)) =>
    avoids grammar textareaLabel 1 tail
  | _ => false

/-- The alternatives of a choice (sec-match step 8). -/
def alts : Expr → List Expr
  | .choice a b => a :: alts b
  | e => [e]

theorem alts_some {e : Expr} : ∀ {i Γ p}, MatchT g S X e i Γ (some p) →
    ∃ a ∈ alts e, MatchT g S X a i Γ (some p) := by
  induction e with
  | choice a b _ ih =>
    intro i Γ p h
    rcases inv_choice h with ⟨q, h, hq⟩ | ⟨-, h⟩
    · cases hq; exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, h⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  | _ => intro i Γ p h; exact ⟨_, List.mem_singleton.mpr rfl, h⟩

/-- **The content of a regular element agrees with its tag name** (sec-elements-syntax,
    markup.textarea.content): the first child is the name, `[i + 1, e)`; it has no
    `RegularElementTextareaContent` unless the name is `textarea`, and no other content if it is. -/
def NameOk (S : Array Nat) (i : Nat) (cs : Forest) : Prop :=
  ∃ e cs', cs = .node NT.ElementName (i + 1) e [] :: cs' ∧
    (slice S (i + 1) e = textarea → hasLabel contentAlts cs = false) ∧
    (slice S (i + 1) e ≠ textarea → hasLabel textareaLabel cs = false)

theorem rule_excluded : ∃ z a b c d L, grammar.rules[28]? =
    some (.choice z (.choice a (.choice b (.choice c (.choice d (.seq (.choice (.lit textarea false) L)
      (.ref 23))))))) := by
  have h : grammar.rules[28]? = some rule28 := by decide +kernel
  exact ⟨_, _, _, _, _, _, h⟩

theorem alt_ok {alt : Expr} (ha : altOk alt = true) {i Γ j Γ' cs}
    (h : MatchT grammar S X alt i Γ (some (j, Γ', cs))) : NameOk S i cs := by
  have lt : ∀ {i Γ k Γ₁ t}, MatchT grammar S X (.lit [60] false) i Γ (some (k, Γ₁, t)) →
      k = i + 1 ∧ t = [] := by
    intro i Γ k Γ₁ t h
    have := inv_lit h
    rw [lit1] at this
    split at this <;> cases this
    exact ⟨rfl, rfl⟩
  -- the name and the rest of an alternative
  have rest : ∀ {tail k Γ₁ t}, MatchT grammar S X (.seq (.capture 0 (.ref 22)) tail) k Γ₁
      (some (j, Γ', t)) → ∃ e Γ₂ t₂, t = .node NT.ElementName k e [] :: t₂ ∧
        k < e ∧ (∀ m, k ≤ m → m < e → NameAt S m) ∧ ¬ NameAt S e ∧
        MatchT grammar S X tail e Γ₂ (some (j, Γ', t₂)) := by
    intro tail k Γ₁ t h
    obtain ⟨e, Γ₂, t₁, t₂, h1, h2, rfl⟩ := inv_seq_some h
    obtain ⟨r', h3, hr⟩ := inv_capture h1
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      cases hr
      obtain ⟨rfl, h4, h5, h6⟩ := name_match h3
      exact ⟨_, _, t₂, rfl, h4, h5, h6, h2⟩
  have head : ∀ {ls : List Label} {k e t}, ls.contains (.nt NT.ElementName) = false →
      hasLabel ls t = false → hasLabel ls (.node NT.ElementName k e [] :: t) = false := by
    intro ls k e t h1 h2
    simp only [hasLabel, List.any_cons, PNode.label] at h2 ⊢
    rw [h1, h2]; rfl
  unfold altOk at ha
  split at ha
  · rename_i G tail
    obtain ⟨k, Γ₁, t₁, t₂, h1, h2, rfl⟩ := inv_seq_some h
    obtain ⟨r', h1, hr⟩ := inv_and h1
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      obtain ⟨p1, p2, p3⟩ := p
      obtain ⟨k', Γ₂, u₁, u₂, h3, h4, rfl⟩ := inv_seq_some h2
      obtain ⟨rfl, rfl⟩ := lt h3
      obtain ⟨e, Γ₃, t₃, rfl, hlt, hn, he, ht⟩ := rest h4
      refine ⟨e, t₃, rfl, ?_⟩
      simp only [Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · simp only [Bool.and_eq_true] at ha
        exact ⟨fun _ => head (by decide) (MatchT.avoids ht 1 _ _ _ rfl ha.2),
          fun _ => head (by decide) (MatchT.avoids ht 1 _ _ _ rfl ha.1)⟩
      · split at ha
        · rename_i L
          split at ha
          · rename_i Ls hLs
            simp only [Bool.and_eq_true, Bool.or_eq_true] at ha
            obtain ⟨ha1, ha2⟩ := ha
            obtain ⟨m, Γ₄, v₁, v₂, g1, g2, -⟩ := inv_seq_some h1
            obtain ⟨rfl, -⟩ := lt g1
            obtain ⟨m', Γ₅, w₁, w₂, g3, g4, -⟩ := inv_seq_some g2
            obtain ⟨l, hl, hla, rfl⟩ := lits_some hLs g3
            have hs : slice S (i + 1) e = l := guard_name (List.all_eq_true.mp ha1 l hl) hla
              ((end_match g4).mp rfl) hn he (by omega)
            rw [hs]
            rcases ha2 with ⟨ha2, ha3⟩ | ⟨ha2, ha3⟩
            · have := List.all_eq_true.mp ha2 l hl
              refine ⟨fun h => ?_, fun _ => head (by decide) (MatchT.avoids ht 1 _ _ _ rfl ha3)⟩
              simp [h] at this
            · have := List.all_eq_true.mp ha2 l hl
              refine ⟨fun _ => head (by decide) (MatchT.avoids ht 1 _ _ _ rfl ha3), fun h => ?_⟩
              exact absurd (by simpa using this) h
          · cases ha
        · cases ha
  · rename_i tail
    obtain ⟨k, Γ₁, t₁, t₂, h1, h2, rfl⟩ := inv_seq_some h
    obtain ⟨rfl, rfl⟩ := lt h1
    obtain ⟨k', Γ₂, u₁, u₂, h3, h4, rfl⟩ := inv_seq_some h2
    obtain ⟨r', h5, hr⟩ := inv_not h3
    cases r' with
    | some p => cases hr
    | none =>
      cases hr
      obtain ⟨e, Γ₃, t₃, rfl, hlt, hn, he, ht⟩ := rest h4
      refine ⟨e, t₃, rfl, fun hs => ?_, fun _ => head (by decide) (MatchT.avoids ht 1 _ _ _ rfl ha)⟩
      exfalso
      obtain ⟨hla, hle⟩ := lit_slice (Nat.le_of_lt hlt) hs hn
      obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h5
      cases r' with
      | some _ => cases hr
      | none =>
        obtain ⟨z, a, b', c, d, L, hx⟩ := rule_excluded
        rw [hx] at hb
        cases hb
        have nx : ∀ {x y : Expr} {i Γ}, MatchT grammar S X (.choice x y) i Γ none →
            MatchT grammar S X x i Γ none ∧ MatchT grammar S X y i Γ none := by
          intro x y i Γ h
          rcases inv_choice h with ⟨_, _, h⟩ | h
          · cases h
          · exact h
        have hm := (nx (nx (nx (nx (nx hm).2).2).2).2).2
        have hlit : litStep S textarea false (i + 1) = some e := by
          unfold litStep; rw [hla, hle]; rfl
        rcases inv_seq hm with ⟨h, -⟩ | ⟨m, Γ₄, ts, r', h, h', hr'⟩
        · have := inv_lit (nx h).1
          rw [hlit] at this; cases this
        · cases r' with
          | some _ => cases hr'
          | none =>
            rcases inv_choice h with ⟨p, h, hp⟩ | ⟨h, -⟩
            · cases hp
              have := inv_lit h
              rw [hlit] at this; cases this
              have := (end_match h').mpr he
              cases this
            · have := inv_lit h
              rw [hlit] at this; cases this
  · cases ha

/-- The names of nested raw text elements (sec-raw-text-elements). -/
def rawNames : List (List Nat) := [[115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101]]

/-- What is checked of one alternative of `RegularElementOmittedEnd` (sec-elements-syntax): a
    lookahead for a tag name that is not that of a raw text element, `<`, and the name. -/
def altNotRaw : Expr → Bool
  | .seq (.and (.seq (.lit [60] false) (.seq L (.ref 23)))) (.seq (.lit [60] false)
      (.seq (.capture 0 (.ref 22)) _)) =>
    match lits L with
    | some Ls => Ls.all fun l => (l.all fun c => !inRanges c nameEnds) && !rawNames.contains l
    | none => false
  | _ => false

theorem alt_notRaw {alt : Expr} (ha : altNotRaw alt = true) {i Γ j Γ' cs}
    (h : MatchT grammar S X alt i Γ (some (j, Γ', cs))) :
    ∃ e cs', cs = .node NT.ElementName (i + 1) e [] :: cs' ∧ slice S (i + 1) e ∉ rawNames := by
  have lt : ∀ {i Γ k Γ₁ t}, MatchT grammar S X (.lit [60] false) i Γ (some (k, Γ₁, t)) →
      k = i + 1 ∧ t = [] := by
    intro i Γ k Γ₁ t h
    have := inv_lit h
    rw [lit1] at this
    split at this <;> cases this
    exact ⟨rfl, rfl⟩
  unfold altNotRaw at ha
  split at ha
  · split at ha
    · rename_i Ls hLs
      obtain ⟨k, Γ₁, t₁, t₂, h1, h2, rfl⟩ := inv_seq_some h
      obtain ⟨r', h1, hr⟩ := inv_and h1
      cases r' with
      | none => cases hr
      | some p =>
        cases hr
        obtain ⟨p1, p2, p3⟩ := p
        obtain ⟨k', Γ₂, u₁, u₂, h3, h4, rfl⟩ := inv_seq_some h2
        obtain ⟨rfl, rfl⟩ := lt h3
        obtain ⟨e, Γ₃, t₁, t₂, h5, h6, rfl⟩ := inv_seq_some h4
        obtain ⟨r', h7, hr⟩ := inv_capture h5
        cases r' with
        | none => cases hr
        | some p =>
          obtain ⟨p1, p2, p3⟩ := p
          cases hr
          obtain ⟨rfl, hlt, hn, he⟩ := name_match h7
          obtain ⟨m, Γ₄, v₁, v₂, g1, g2, -⟩ := inv_seq_some h1
          obtain ⟨rfl, -⟩ := lt g1
          obtain ⟨m', Γ₅, w₁, w₂, g3, g4, -⟩ := inv_seq_some g2
          obtain ⟨l, hl, hla, rfl⟩ := lits_some hLs g3
          have := List.all_eq_true.mp ha l hl
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          have hs : slice S (i + 1) p1 = l :=
            guard_name this.1 hla ((end_match g4).mp rfl) hn he (by omega)
          refine ⟨p1, t₂, rfl, ?_⟩
          rw [hs]
          intro hm
          have h2 := this.2
          rw [List.contains_iff_mem.mpr hm] at h2
          cases h2
    · cases ha
  · cases ha

/-- What is proved of every node of a parse tree (sec-elements-syntax): `NameOk` for the two
    productions of regular elements, no content of a `textarea` for the others, and for an element
    with an omitted end tag a name that is not `script` or `style`. -/
def NodeOk (S : Array Nat) (n i _j : Nat) (cs : Forest) : Prop :=
  ((n = NT.RegularElement ∨ n = NT.RegularElementOmittedEnd) → NameOk S i cs) ∧
  (n ≠ NT.RegularElement → hasLabel textareaLabel cs = false) ∧
  (n = NT.RegularElementOmittedEnd → ∃ e cs', cs = .node NT.ElementName (i + 1) e [] :: cs' ∧
    slice S (i + 1) e ∉ rawNames)

theorem nodes_check : ((List.range grammar.rules.size).all fun n =>
    n == NT.RegularElement || avoids grammar textareaLabel 1 (grammar.rules[n]?.getD .any)) = true := by
  decide +kernel

theorem alts_check : (([NT.RegularElement, NT.RegularElementOmittedEnd].all fun n =>
    (alts (grammar.rules[n]?.getD .any)).all altOk)) = true := by decide +kernel

theorem raw_check : (alts (grammar.rules[NT.RegularElementOmittedEnd]?.getD .any)).all altNotRaw =
    true := by decide +kernel

/-- Every node of a parse tree of the grammar of the specification is `NodeOk`
    (sec-grammar-notation-goal, markup.textarea.content). -/
theorem tree_ok {e i Γ j Γ' ts} (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) :
    ∀ t ∈ ts, Tree (NodeOk S) t := by
  refine MatchT.tree ?_ h _ _ _ rfl
  intro n b i Γ j Γ' cs hb _ hm
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have := List.all_eq_true.mp alts_check n (by rcases hn with rfl | rfl <;> simp)
    rw [hb] at this
    obtain ⟨a, ha, hm⟩ := alts_some hm
    exact alt_ok (List.all_eq_true.mp this a ha) hm
  · intro hn
    have hlt : n < grammar.rules.size := by
      rcases Nat.lt_or_ge n grammar.rules.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hb; cases hb
    have := List.all_eq_true.mp nodes_check n (List.mem_range.mpr hlt)
    rw [hb] at this
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    exact MatchT.avoids hm 1 _ _ _ rfl (this.resolve_left hn)
  · rintro rfl
    have := raw_check
    rw [hb] at this
    obtain ⟨a, ha, hm⟩ := alts_some hm
    exact alt_notRaw (List.all_eq_true.mp this a ha) hm

end SvelteSyntax.Pkg02Markup02
