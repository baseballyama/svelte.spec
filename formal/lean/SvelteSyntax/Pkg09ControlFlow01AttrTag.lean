/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: an attribute or directive whose value is
  open at `{#`, and the start tag around it (sec-attributes, block.invalid-placement).

  The production of the attribute either does not match or ends before its value or at `t`; so does
  the start tag, which ends at the `=` of the attribute or at `t`, and neither `>` nor `/>` is
  there (`startTag_dead`).
-/
import SvelteSyntax.Pkg09ControlFlow01Attr
import SvelteSyntax.Pkg09ControlFlow01Pattern

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j k t e w p : Nat}
  {Γ Γ₁ : Env} {ts : Bool} {ex : Expected} {h h₁ h₂ : Bool} {a b : Expr} {r r₁ r₂ : Option (Nat × Env)}

local notation "𝒫" => Allowed S X D ts (t + 1) cPlace
local notation "𝒯" => Gives S X ts (t + 1) cPlace

/-- The code points that end the name of an attribute (`AttributeName`, sec-attributes). -/
def nameRs : List (Nat × Nat) := [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39),
  (47, 47), (61, 61), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239),
  (8287, 8287), (12288, 12288), (65279, 65279)]

/-- The code points that end a part of the name of a directive with modifiers. -/
def partRs : List (Nat × Nat) := [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39),
  (47, 47), (61, 61), (62, 62), (124, 124), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233),
  (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]

theorem partRs_iff (c : Nat) : inRanges c partRs = true ↔ inRanges c nameRs = true ∨ c = 124 := by
  simp only [inRanges, partRs, nameRs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- An attribute or directive that begins at `p` and whose value is open at `t` (sec-attributes,
    sec-attribute-values): a name from `p` to `e` that does not begin with `{`, optional white
    space, `=` at `w`, optional white space, and the value from `i` on. -/
structure AttrAt (S : Array Nat) (X : Ext) (Γ : Env) (p e w i t : Nat) : Prop where
  lt : p < e
  name : ∀ k, p ≤ k → k < e → ∃ c, S[k]? = some c ∧ inRanges c nameRs = false
  first : S[p]? ≠ some 123
  stop : ∀ c, S[e]? = some c → inRanges c nameRs = true
  space : WsRun S e w
  eq : S[w]? = some 61
  space' : WsRun S (w + 1) i
  value : ValueAt S X Γ i t

section attr
variable (hA : Answers S X) (hh : Hash S X t) (x : AttrAt S X Γ p e w i t)
include hA hh x

theorem AttrAt.le : e ≤ w ∧ w < t := by
  have h1 := x.space.1
  have h2 := x.space'.1
  have h3 := (value_dead (D := fun _ => none) (ts := true) (stk := []) hA hh ⟨by simp, by intro f hf; cases hf⟩ x.value).1
  exact ⟨h1, by omega⟩

/-- The value after the name of the attribute (sec-attributes). -/
theorem AttrAt.eqValue (hs : Free t stk) : ∃ r, J S X 𝒫 𝒯 stk (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) w Γ r true ∧
    (r = none ∨ r = some (t, Γ)) := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  obtain ⟨hle, r, hr, h1⟩ := value_dead (D := D) (ts := ts) hA hh hs x.value
  exact ⟨r, (J.seq (h₂ := true) (jlit1 x.eq) (.seq (h₁ := false) (h₂ := true) (jws x.space' (hL.cls (by omega)) (by simp)) hr)).flag (by simp), .inl h1⟩

/-- What an attribute or directive does (`AttrAt`): it does not match, or it ends at `e`, `w` or
    `t`, and the failures at `#` have the code. -/
def Out (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (t e w : Nat) (Γ : Env) (stk : Stk) (a : Expr) (p : Nat) : Prop :=
  J S X (Allowed S X D ts (t + 1) cPlace) (Gives S X ts (t + 1) cPlace) stk a p Γ none false ∨
    ∃ z, (z = e ∨ z = w ∨ z = t) ∧
      J S X (Allowed S X D ts (t + 1) cPlace) (Gives S X ts (t + 1) cPlace) stk a p Γ (some (z, Γ)) true

/-- `"=" _ AttributeValue / !["']` after the name and white space. -/
theorem AttrAt.tail1 (hs : Free t stk) : ∃ z, (z = w ∨ z = t) ∧ J S X 𝒫 𝒯 stk (.choice (.seq (.lit [61] false)
    (.seq (.ref 0) (.ref 62))) (.not (.cls false [(34, 34), (39, 39)]))) w Γ (some (z, Γ)) true := by
  obtain ⟨r, hr, rfl | rfl⟩ := x.eqValue (D := D) (ts := ts) hA hh hs
  · refine ⟨w, .inl rfl, (J.choiceR (h₁ := true) (h₂ := false) hr (.notOk ?_)).flag (by simp)⟩
    have hm : Match grammar S X (.cls false [(34, 34), (39, 39)]) w Γ _ := .cls
    rwa [show clsStep S false [(34, 34), (39, 39)] w = none by simp [clsStep, x.eq, inRanges]] at hm
  · exact ⟨t, .inr rfl, .choiceL hr⟩

/-- `_ "=" _ AttributeValue / !(_ ["'])` after the name. -/
theorem AttrAt.tail2 (hs : Free t stk) : ∃ z, (z = e ∨ z = w ∨ z = t) ∧ J S X 𝒫 𝒯 stk (.choice (.seq (.ref 0)
    (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62)))) (.not (.seq (.ref 0) (.cls false [(34, 34), (39, 39)])))) e Γ
      (some (z, Γ)) true := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hle := x.le hA hh
  have hw0 : J S X 𝒫 𝒯 stk (.ref 0) e Γ (some (w, Γ)) false := jws x.space (hL.cls (by omega)) (by simp)
  obtain ⟨r, hr, rfl | rfl⟩ := x.eqValue (D := D) (ts := ts) hA hh hs
  · refine ⟨e, .inl rfl, (J.choiceR (h₁ := true) (h₂ := false) ((J.seq (h₂ := true) hw0 hr).flag (by simp)) (.notOk (.seqOk hw0.run ?_))).flag (by simp)⟩
    have hm : Match grammar S X (.cls false [(34, 34), (39, 39)]) w Γ _ := .cls
    rwa [show clsStep S false [(34, 34), (39, 39)] w = none by simp [clsStep, x.eq, inRanges]] at hm
  · exact ⟨t, .inr (.inr rfl), .choiceL ((J.seq (h₂ := true) hw0 hr).flag (by simp))⟩

/-- A part of the name: a run of code points of a class (sec-attributes). -/
theorem AttrAt.nameStar {a : Nat} (ha : p ≤ a) (hae : a ≤ e) : J S X 𝒫 𝒯 stk (.star (.cls true nameRs)) a Γ (some (e, Γ)) false := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hle := x.le hA hh
  obtain ⟨n, hn⟩ : ∃ n, e - a = n := ⟨_, rfl⟩
  induction n generalizing a with
  | zero =>
    have : a = e := by omega
    subst this
    exact .starEnd (.clsNo (clsStep_out x.stop) (hL.cls (by omega)) (by simp))
  | succ n ih =>
    obtain ⟨c, hc, hr⟩ := x.name a ha (by omega)
    exact (J.starNext (.cls (clsStep_in hc hr)) (ih (by omega) (by omega) (by omega))).flag (by simp)

/-- `AttributeName` from a position in the name (sec-attributes). -/
theorem AttrAt.attrName {a : Nat} (ha : p ≤ a) (hae : a < e) : J S X 𝒫 𝒯 stk (.ref 60) a Γ (some (e, Γ)) false := by
  obtain ⟨c, hc, hr⟩ := x.name a ha hae
  exact .refS r60 (.plus ((J.seq (h₂ := false) (.cls (clsStep_in hc hr)) (x.nameStar hA hh (by omega) hae)).flag (by simp)))

/-- A keyword of name code points that is at `a` ends in the name (sec-attributes). -/
theorem AttrAt.kw {a : Nat} {cs : List Nat} (_ : p ≤ a) (hae : a ≤ e) (hc : ∀ c ∈ cs, inRanges c nameRs = false) :
    (litAt S false cs a = false ∧ J S X 𝒫 𝒯 stk (.lit cs false) a Γ none false) ∨
      (litAt S false cs a = true ∧ a + cs.length ≤ e) := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hle := x.le hA hh
  cases hl : litAt S false cs a with
  | false =>
    refine .inl ⟨rfl, jlitLow hL hl hae (fun c h h' => ?_) (by omega)⟩
    have := x.stop c h'
    rw [hc c h] at this; cases this
  | true =>
    refine .inr ⟨rfl, ?_⟩
    apply Classical.byContradiction
    intro hn
    have h1 := litAt_get hl (e - a) (by omega)
    rw [show a + (e - a) = e by omega] at h1
    have := x.stop _ h1
    rw [hc _ (List.getElem_mem _)] at this; cases this

/-- A directive without modifiers: a keyword, an optional name and the value (sec-bind-directive-syntax). -/
theorem AttrAt.dir1 {k : Nat} {cs : List Nat} (hs : Free t stk)
    (hk : grammar.rules[k]? = some (.seq (.lit cs false) (.seq (.opt (.ref 60)) (.seq (.ref 0)
      (.choice (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) (.not (.cls false [(34, 34), (39, 39)])))))))
    (hc : ∀ c ∈ cs, inRanges c nameRs = false)
    (hf : ((k != 64 && k != 18) && k != 16 && !(blockTags.contains k && !contents.contains k)) = true) :
    Out S X D ts t e w Γ stk (.ref k) p := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hle := x.le hA hh
  have hs' : Free t ((k, p) :: stk) := hs.push hf
  have hlt := x.lt
  rcases x.kw (D := D) (ts := ts) (stk := (k, p) :: stk) hA hh (Nat.le_refl _) (by omega) hc with ⟨-, h1⟩ | ⟨hl, h1⟩
  · exact .inl (.refN hk (.seqNo h1))
  · obtain ⟨z, hz, h2⟩ := x.tail1 (D := D) (ts := ts) hA hh hs'
    refine .inr ⟨z, .inr hz, .refS hk ((J.seq (h₂ := true) (jlit hl) (.seq (h₁ := false) (h₂ := true) ?_
      (.seq (h₁ := false) (h₂ := true) (jws x.space (hL.cls (by omega)) (by simp)) h2))).flag (by simp))⟩
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · exact .optYes (x.attrName hA hh (by omega) h1)
    · rw [h1]
      exact .optNo (.refN r60 (.plus (.seqNo (.clsNo (clsStep_out x.stop) (hL.cls (by omega)) (by simp)))))

omit hA hh x in
/-- A part of a name up to `|` or the end of the name. -/
theorem AttrAt.partStar {c : Expr} (hc : ∀ {stk k}, p ≤ k → k ≤ e →
      (S[k]? = some 124 ∨ k = e → J S X 𝒫 𝒯 stk c k Γ none false) ∧
      (S[k]? ≠ some 124 → k < e → J S X 𝒫 𝒯 stk c k Γ (some (k + 1, Γ)) false))
    {a : Nat} (ha : p ≤ a) (hae : a ≤ e) : ∃ a', a ≤ a' ∧ a' ≤ e ∧ (S[a']? = some 124 ∨ a' = e) ∧
      ∀ stk, J S X 𝒫 𝒯 stk (.star c) a Γ (some (a', Γ)) false := by
  obtain ⟨n, hn⟩ : ∃ n, e - a = n := ⟨_, rfl⟩
  induction n generalizing a with
  | zero => exact ⟨a, Nat.le_refl _, hae, .inr (by omega), fun stk => .starEnd ((hc ha hae).1 (.inr (by omega)))⟩
  | succ n ih =>
    by_cases h : S[a]? = some 124
    · exact ⟨a, Nat.le_refl _, hae, .inl h, fun stk => .starEnd ((hc ha hae).1 (.inl h))⟩
    · obtain ⟨a', h1, h2, h3, h4⟩ := ih (a := a + 1) (by omega) (by omega) (by omega)
      exact ⟨a', by omega, h2, h3, fun stk => (J.starNext ((hc ha hae).2 h (by omega)) (h4 stk)).flag (by simp)⟩

omit hA hh x in
theorem partCls_in {c : Nat} (hc : S[k]? = some c) (h1 : inRanges c nameRs = false) (h2 : c ≠ 124) :
    clsStep S true partRs k = some (k + 1) := by
  refine clsStep_in hc ?_
  cases h : inRanges c partRs with
  | false => rfl
  | true => rcases (partRs_iff c).mp h with h | h
            · rw [h1] at h; cases h
            · exact absurd h h2

theorem AttrAt.partCls {k : Nat} (hk : p ≤ k) (hke : k ≤ e) :
    (S[k]? = some 124 ∨ k = e → J S X 𝒫 𝒯 stk (.cls true partRs) k Γ none false) ∧
      (S[k]? ≠ some 124 → k < e → J S X 𝒫 𝒯 stk (.cls true partRs) k Γ (some (k + 1, Γ)) false) := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hle := x.le hA hh
  refine ⟨fun h => .clsNo (clsStep_out fun c hc => (partRs_iff c).mpr ?_) (hL.cls (by omega)) (by simp), fun h hlt => ?_⟩
  · rcases h with h | rfl
    · rw [h] at hc; cases hc; exact .inr rfl
    · exact .inl (x.stop c hc)
  · obtain ⟨c, hc, hr⟩ := x.name k hk hlt
    exact .cls (partCls_in hc hr (by rintro rfl; exact h hc))

/-- The modifiers of a directive: `|` and a part of a name, any number of times
    (sec-transition-directive-syntax). -/
theorem AttrAt.modifiers {m c : Expr}
    (hc : ∀ {a}, p ≤ a → a ≤ e → ∃ a', a ≤ a' ∧ a' ≤ e ∧ (S[a']? = some 124 ∨ a' = e) ∧
      ∀ stk, J S X 𝒫 𝒯 stk c a Γ (some (a', Γ)) false)
    (hm : ∀ {stk a r h}, (∀ stk, J S X 𝒫 𝒯 stk (.seq (.lit [124] false) c) a Γ r h) → (∀ p, r = some p → p.2 = Γ) →
      J S X 𝒫 𝒯 stk m a Γ r h)
    {a : Nat} (ha : p ≤ a) (hae : a ≤ e) (hb : S[a]? = some 124 ∨ a = e) :
    J S X 𝒫 𝒯 stk (.star m) a Γ (some (e, Γ)) false := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hle := x.le hA hh
  have hend : S[e]? ≠ some 124 := fun h => by have := x.stop _ h; simp [inRanges, nameRs] at this
  obtain ⟨n, hn⟩ : ∃ n, e - a ≤ n := ⟨_, Nat.le_refl _⟩
  induction n generalizing a with
  | zero =>
    have : a = e := by omega
    subst this
    exact .starEnd (hm (fun stk => .seqNo (jlitHead hL hend (by omega))) (by simp))
  | succ n ih =>
    rcases hb with hb | rfl
    · have hlt : a < e := by
        rcases Nat.lt_or_eq_of_le hae with h | rfl
        · exact h
        · exact absurd hb hend
      obtain ⟨a', h1, h2, h3, h4⟩ := hc (a := a + 1) (by omega) (by omega)
      exact (J.starNext (h₁ := false) (h₂ := false) (hm (fun stk => (J.seq (h₂ := false) (jlit1 hb) (h4 stk)).flag (by simp))
        (by simp)) (ih (by omega) h2 h3 (by omega))).flag (by simp)
    · exact .starEnd (hm (fun stk => .seqNo (jlitHead hL hend (by omega))) (by simp))

/-- A directive with modifiers, after its keyword: a part of a name, modifiers, and the value
    (sec-use-directive-syntax). -/
theorem AttrAt.dir2 {c m : Expr} {v : Nat} (hs : Free t stk)
    (hc : ∀ {a}, p ≤ a → a ≤ e → ∃ a', a ≤ a' ∧ a' ≤ e ∧ (S[a']? = some 124 ∨ a' = e) ∧
      ∀ stk, J S X 𝒫 𝒯 stk c a Γ (some (a', Γ)) false)
    (hm : ∀ {stk a r h}, (∀ stk, J S X 𝒫 𝒯 stk (.seq (.lit [124] false) c) a Γ r h) → (∀ p, r = some p → p.2 = Γ) →
      J S X 𝒫 𝒯 stk m a Γ r h)
    (hv : grammar.rules[v]? = some (.choice (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))))
      (.not (.seq (.ref 0) (.cls false [(34, 34), (39, 39)])))))
    (hf : ((v != 64 && v != 18) && v != 16 && !(blockTags.contains v && !contents.contains v)) = true)
    {a : Nat} (ha : p ≤ a) (hae : a ≤ e) :
    ∃ z, (z = e ∨ z = w ∨ z = t) ∧ J S X 𝒫 𝒯 stk (.seq c (.seq (.star m) (.ref v))) a Γ (some (z, Γ)) true := by
  obtain ⟨a', h1, h2, h3, h4⟩ := hc ha hae
  obtain ⟨z, hz, h5⟩ := x.tail2 (D := D) (ts := ts) hA hh (hs.push (n := v) (q := e) hf)
  exact ⟨z, hz, (J.seq (h₂ := true) (h4 stk) (.seq (h₁ := false) (h₂ := true) (x.modifiers hA hh hc hm (by omega) h2 h3)
    (.refS hv h5))).flag (by simp)⟩

end attr

theorem Out.choice {a b : Expr} (x : Out S X D ts t e w Γ stk a p) (y : Out S X D ts t e w Γ stk b p) :
    Out S X D ts t e w Γ stk (.choice a b) p := by
  rcases x with x | ⟨z, hz, x⟩
  · rcases y with y | ⟨z, hz, y⟩
    · exact .inl (.choiceR (h₁ := false) (h₂ := false) x y)
    · exact .inr ⟨z, hz, (J.choiceR (h₁ := false) (h₂ := true) x y).flag (by simp)⟩
  · exact .inr ⟨z, hz, .choiceL x⟩

/-- A rule that is a repetition of a class, or of a rule that is the class. -/
theorem AttrAt.part (hA : Answers S X) (hh : Hash S X t) (x : AttrAt S X Γ p e w i t) {n : Nat}
    (hn : grammar.rules[n]? = some (.star (.cls true partRs)) ∨
      ∃ m, grammar.rules[n]? = some (.star (.ref m)) ∧ grammar.rules[m]? = some (.cls true partRs))
    {a : Nat} (ha : p ≤ a) (hae : a ≤ e) : ∃ a', a ≤ a' ∧ a' ≤ e ∧ (S[a']? = some 124 ∨ a' = e) ∧
      ∀ stk, J S X 𝒫 𝒯 stk (.ref n) a Γ (some (a', Γ)) false := by
  rcases hn with hn | ⟨m, hn, hm⟩
  · obtain ⟨a', h1, h2, h3, h4⟩ := AttrAt.partStar (D := D) (ts := ts) (t := t) (fun h1 h2 => x.partCls hA hh h1 h2) ha hae
    exact ⟨a', h1, h2, h3, fun stk => .refS hn (h4 _)⟩
  · obtain ⟨a', h1, h2, h3, h4⟩ := AttrAt.partStar (D := D) (ts := ts) (t := t) (c := .ref m) (fun h1 h2 =>
      ⟨fun h => .refN hm ((x.partCls hA hh h1 h2).1 h), fun h h' => .refS hm ((x.partCls hA hh h1 h2).2 h h')⟩) ha hae
    exact ⟨a', h1, h2, h3, fun stk => .refS hn (h4 _)⟩

/-- **Every directive** at an attribute whose value is open at `{#` (sec-attributes). -/
theorem AttrAt.directive (hA : Answers S X) (hh : Hash S X t) (x : AttrAt S X Γ p e w i t) (hs : Free t stk) :
    Out S X D ts t e w Γ stk (.ref 94) p := by
  have hs' : Free t ((94, p) :: stk) := hs.push rfl
  have hlt := x.lt
  have hle := x.le hA hh
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  -- `use:`, `class:` and `style:`
  have d2 : ∀ {k n v : Nat} {cs : List Nat}, grammar.rules[k]? = some (.seq (.lit cs false) (.seq (.ref n)
      (.seq (.star (.seq (.lit [124] false) (.ref n))) (.ref v)))) → (∀ c ∈ cs, inRanges c nameRs = false) →
      grammar.rules[n]? = some (.star (.cls true partRs)) →
      grammar.rules[v]? = some (.choice (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))))
        (.not (.seq (.ref 0) (.cls false [(34, 34), (39, 39)])))) →
      ((k != 64 && k != 18) && k != 16 && !(blockTags.contains k && !contents.contains k)) = true →
      ((v != 64 && v != 18) && v != 16 && !(blockTags.contains v && !contents.contains v)) = true →
      Out S X D ts t e w Γ ((94, p) :: stk) (.ref k) p := by
    intro k n v cs hk hc hn hv f1 f2
    rcases x.kw (D := D) (ts := ts) (stk := (k, p) :: (94, p) :: stk) hA hh (Nat.le_refl _) (by omega) hc with ⟨-, h1⟩ | ⟨hl, h1⟩
    · exact .inl (.refN hk (.seqNo h1))
    · obtain ⟨z, hz, h2⟩ := x.dir2 (D := D) (ts := ts) (m := .seq (.lit [124] false) (.ref n)) hA hh (hs'.push (n := k) (q := p) f1)
        (fun h1 h2 => x.part hA hh (.inl hn) h1 h2) (fun h _ => h _) hv f2 (by omega) h1
      exact .inr ⟨z, hz, .refS hk ((J.seq (h₂ := true) (jlit hl) h2).flag (by simp))⟩
  have opt : ∀ {o : Option (Nat × Env)}, (∀ p, o = some p → p.2 = Γ) → (o.map fun p => (p.1, Γ)) = o := by
    intro o ho
    cases o with
    | none => rfl
    | some p => simp [← ho p rfl]
  -- the modifiers of transitions and animations are nonterminals
  have mref : ∀ {m n n' : Nat}, grammar.rules[m]? = some (.seq (.lit [124] false) (.star (.ref n))) →
      grammar.rules[n']? = some (.star (.ref n)) → grammar.rules[n]? = some (.cls true partRs) →
      ∀ {a}, p ≤ a → a ≤ e → S[a]? = some 124 ∨ a = e → ∀ {stk : Stk},
      J S X 𝒫 𝒯 stk (.star (.ref m)) a Γ (some (e, Γ)) false := by
    intro m n n' hm hn' hn a ha hae hb stk
    refine x.modifiers (c := .star (.ref n)) hA hh (fun h1 h2 => ?_) (fun h h' => ?_) ha hae hb
    · exact AttrAt.partStar (fun h1 h2 => ⟨fun h => .refN hn ((x.partCls hA hh h1 h2).1 h),
        fun h h' => .refS hn ((x.partCls hA hh h1 h2).2 h h')⟩) h1 h2
    · rename_i stk' a' _ _
      have := J.ref hm (h ((m, a') :: stk'))
      rwa [opt h'] at this
  have d3 : ∀ {n n' m v : Nat}, grammar.rules[m]? = some (.seq (.lit [124] false) (.star (.ref n))) →
      grammar.rules[n']? = some (.star (.ref n)) → grammar.rules[n]? = some (.cls true partRs) →
      grammar.rules[v]? = some (.choice (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))))
        (.not (.seq (.ref 0) (.cls false [(34, 34), (39, 39)])))) →
      ((v != 64 && v != 18) && v != 16 && !(blockTags.contains v && !contents.contains v)) = true →
      ∀ {a stk}, Free t stk → p ≤ a → a ≤ e → ∃ z, (z = e ∨ z = w ∨ z = t) ∧
        J S X 𝒫 𝒯 stk (.seq (.ref n') (.seq (.star (.ref m)) (.ref v))) a Γ (some (z, Γ)) true := by
    intro n n' m v hm hn' hn hv f a stk hs ha hae
    obtain ⟨a', h1, h2, h3, h4⟩ := x.part (D := D) (ts := ts) hA hh (n := n') (.inr ⟨n, hn', hn⟩) ha hae
    obtain ⟨z, hz, h5⟩ := x.tail2 (D := D) (ts := ts) hA hh (hs.push (n := v) (q := e) f)
    exact ⟨z, hz, (J.seq (h₂ := true) (h4 stk) (.seq (h₁ := false) (h₂ := true) (mref hm hn' hn (by omega) h2 h3)
      (.refS hv h5))).flag (by simp)⟩
  have o102 : Out S X D ts t e w Γ ((94, p) :: stk) (.ref 102) p := by
    rcases x.kw (D := D) (ts := ts) (stk := (102, p) :: (94, p) :: stk) (cs := [97, 110, 105, 109, 97, 116, 101, 58])
      hA hh (Nat.le_refl _) (by omega) (by decide) with ⟨-, h1⟩ | ⟨hl, h1⟩
    · exact .inl (.refN r102 (.seqNo h1))
    · obtain ⟨z, hz, h2⟩ := d3 r104 r103 r105 r106 rfl (hs'.push (n := 102) (q := p) rfl) (by omega) h1
      exact .inr ⟨z, hz, .refS r102 ((J.seq (h₂ := true) (jlit hl) h2).flag (by simp))⟩
  have o96 : Out S X D ts t e w Γ ((94, p) :: stk) (.ref 96) p := by
    have hs96 : Free t ((96, p) :: (94, p) :: stk) := hs'.push rfl
    have fin : ∀ {a}, p ≤ a → a ≤ e → J S X 𝒫 𝒯 ((97, p) :: (96, p) :: (94, p) :: stk) rule97 p Γ (some (a, Γ)) false →
        Out S X D ts t e w Γ ((94, p) :: stk) (.ref 96) p := by
      intro a ha hae h97
      rcases x.kw (D := D) (ts := ts) (stk := (96, p) :: (94, p) :: stk) (cs := [58]) hA hh ha hae (by decide) with ⟨-, h1⟩ | ⟨hl, h1⟩
      · exact .inl (.refN r96 ((J.seq (h₂ := false) (.refS r97 h97) (.seqNo h1)).flag (by simp)))
      · obtain ⟨z, hz, h2⟩ := d3 r99 r98 r100 r101 rfl hs96 (by omega) h1
        exact .inr ⟨z, hz, .refS r96 ((J.seq (h₂ := true) (.refS r97 h97) (.seq (h₁ := false) (h₂ := true) (jlit hl) h2)).flag (by simp))⟩
    have kw := fun (cs : List Nat) (hc : ∀ c ∈ cs, inRanges c nameRs = false) =>
      x.kw (D := D) (ts := ts) (stk := (97, p) :: (96, p) :: (94, p) :: stk) (cs := cs) hA hh (Nat.le_refl _) (by omega) hc
    rcases kw [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] (by decide) with ⟨-, h1⟩ | ⟨hl, h1⟩
    · rcases kw [105, 110] (by decide) with ⟨-, h2⟩ | ⟨hl, h2⟩
      · rcases kw [111, 117, 116] (by decide) with ⟨-, h3⟩ | ⟨hl, h3⟩
        · exact .inl (.refN r96 (.seqNo (.refN r97 (.choiceR (h₁ := false) (h₂ := false) h1 (.choiceR (h₁ := false) (h₂ := false) h2 h3)))))
        · exact fin (by omega) h3 (.choiceR (h₁ := false) (h₂ := false) h1 (.choiceR (h₁ := false) (h₂ := false) h2 (jlit hl)))
      · exact fin (by omega) h2 (.choiceR (h₁ := false) (h₂ := false) h1 (.choiceL (jlit hl)))
    · exact fin (by omega) h1 (.choiceL (jlit hl))
  have := Out.choice (x.dir1 (D := D) (ts := ts) hA hh hs' r95 (by decide) rfl)
    (Out.choice (x.dir1 hA hh hs' r180 (by decide) rfl) (Out.choice (d2 r111 (by decide) r112 r113 rfl rfl)
    (Out.choice (d2 r114 (by decide) r115 r116 rfl rfl) (Out.choice (d2 r107 (by decide) r108 r109 rfl rfl)
    (Out.choice o96 (Out.choice o102 (x.dir1 hA hh hs' r181 (by decide) rfl)))))))
  rcases this with h | ⟨z, hz, h⟩
  · exact .inl (.refN r94 h)
  · exact .inr ⟨z, hz, .refS r94 h⟩

section low
variable {P T : FailProp} {pm q : Nat}

/-- A production that begins with `{` at another code point. -/
theorem low_brace (hL : Low S X D pm P) {k : Nat} (hk : grammar.rules[k]? = some (.seq (.lit [123] false) a))
    (hq : q < pm) (hc : S[q]? ≠ some 123) : J S X P T stk (.ref k) q Γ none false :=
  .refN hk (.seqNo (jlitHead hL hc hq))

/-- No comment begins at a code point other than `/`. -/
theorem comment57 (hL : Low S X D pm P) (hq : q < pm) (hc : S[q]? ≠ some 47) :
    J S X P T stk (.ref 57) q Γ none false :=
  .refN r57 (.choiceR (h₁ := false) (h₂ := false) (.seqNo (jlitHead hL hc hq)) (.seqNo (jlitHead hL hc hq)))

/-- No directive begins at a code point other than the first of their keywords (sec-attributes). -/
theorem directive_low (hL : Low S X D pm P) (hlt : q < pm) (hd : ∀ {d : Nat}, d ≠ 61 → d ≠ 62 → d ≠ 123 → S[q]? ≠ some d) :
    J S X P T stk (.ref 94) q Γ none false := by
  have lt : ∀ {k c : Nat} {cs : List Nat} {b : Expr}, grammar.rules[k]? = some (.seq (.lit (c :: cs) false) b) →
      c ≠ 61 → c ≠ 62 → c ≠ 123 → J S X P T ((94, q) :: stk) (.ref k) q Γ none false :=
    fun hk h1 h2 h3 => .refN hk (.seqNo (jlitHead hL (hd h1 h2 h3) hlt))
  have l1 : ∀ {c : Nat} {cs : List Nat} {stk : Stk}, c ≠ 61 → c ≠ 62 → c ≠ 123 →
      J S X P T stk (.lit (c :: cs) false) q Γ none false := fun h1 h2 h3 => jlitHead hL (hd h1 h2 h3) hlt
  exact .refN r94 (.choiceR (h₁ := false) (h₂ := false) (lt r95 (by decide) (by decide) (by decide))
    (.choiceR (h₁ := false) (h₂ := false) (lt r180 (by decide) (by decide) (by decide)) (.choiceR (h₁ := false) (h₂ := false) (lt r111 (by decide) (by decide) (by decide))
    (.choiceR (h₁ := false) (h₂ := false) (lt r114 (by decide) (by decide) (by decide)) (.choiceR (h₁ := false) (h₂ := false) (lt r107 (by decide) (by decide) (by decide))
    (.choiceR (h₁ := false) (h₂ := false) (.refN r96 (.seqNo (.refN r97 (.choiceR (h₁ := false) (h₂ := false) (l1 (by decide) (by decide) (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (l1 (by decide) (by decide) (by decide)) (l1 (by decide) (by decide) (by decide)))))))
    (.choiceR (h₁ := false) (h₂ := false) (lt r102 (by decide) (by decide) (by decide)) (lt r181 (by decide) (by decide) (by decide)))))))))

/-- No item of a start tag begins at `=` or at `>` (sec-attributes). -/
theorem item_low (hL : Low S X D pm P) (hlt : q < pm) (hc : S[q]? = some 61 ∨ S[q]? = some 62) :
    J S X P T stk (.ref 56) q Γ none false := by
  have hd : ∀ {d : Nat}, d ≠ 61 → d ≠ 62 → S[q]? ≠ some d := by
    intro d h1 h2
    rcases hc with hc | hc <;> rw [hc] <;> simp only [ne_eq, Option.some.injEq] <;> omega
  have h123 : S[q]? ≠ some 123 := hd (by decide) (by decide)
  refine .refN r56 (.choiceR (h₁ := false) (h₂ := false) (comment57 hL hlt (hd (by decide) (by decide)))
    (.choiceR (h₁ := false) (h₂ := false) (low_brace hL r110 hlt h123) (.choiceR (h₁ := false) (h₂ := false) (low_brace hL r61 hlt h123)
    (.choiceR (h₁ := false) (h₂ := false) (directive_low hL hlt fun h1 h2 _ => hd h1 h2) (.refN r58 (.choiceR (h₁ := false) (h₂ := false)
      (low_brace hL r59 hlt h123) ((J.seq (h₁ := false) (h₂ := false) (.notOk (lit_norun (litAt_head h123))) (.seqNo
        (.refN r60 (.plus (.seqNo (.clsNo (clsStep_out fun c hc' => ?_) (hL.cls hlt) (by simp))))))).flag (by simp))))))))
  rcases hc with hc | hc <;> rw [hc] at hc' <;> cases hc' <;> rfl

end low

/-- **The item of the start tag whose value is open at `{#`** (sec-attributes). -/
theorem AttrAt.item (hA : Answers S X) (hh : Hash S X t) (x : AttrAt S X Γ p e w i t) (hs : Free t stk) :
    ∃ z, (z = e ∨ z = w ∨ z = t) ∧ J S X 𝒫 𝒯 stk (.ref 56) p Γ (some (z, Γ)) true := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hlt := x.lt
  have hle := x.le hA hh
  have hs' : Free t ((56, p) :: stk) := hs.push rfl
  have h47 : S[p]? ≠ some 47 := by
    intro h
    obtain ⟨c, hc, hr⟩ := x.name p (Nat.le_refl _) hlt
    rw [h] at hc; cases hc; simp [inRanges, nameRs] at hr
  have o58 : Out S X D ts t e w Γ ((56, p) :: stk) (.ref 58) p := by
    obtain ⟨z, hz, h⟩ := x.tail1 (D := D) (ts := ts) hA hh (hs'.push (n := 58) (q := p) rfl)
    refine .inr ⟨z, .inr hz, .refS r58 ((J.choiceR (h₁ := false) (h₂ := true) (low_brace hL r59 (by omega) x.first)
      ((J.seq (h₁ := false) (h₂ := true) (.notOk (lit_norun (litAt_head x.first))) (.seq (h₁ := false) (h₂ := true)
        (x.attrName hA hh (Nat.le_refl _) hlt) (.seq (h₁ := false) (h₂ := true) (jws x.space (hL.cls (by omega)) (by simp)) h))).flag
          (h₁ := true) (by simp))).flag (by simp))⟩
  have h94 := x.directive (D := D) (ts := ts) hA hh hs'
  have fin : ∀ {z}, J S X 𝒫 𝒯 ((56, p) :: stk) (.choice (.ref 94) (.ref 58)) p Γ (some (z, Γ)) true →
      J S X 𝒫 𝒯 stk (.ref 56) p Γ (some (z, Γ)) true := fun h =>
    .refS r56 ((J.choiceR (h₁ := false) (h₂ := true) (comment57 hL (by omega) h47) (.choiceR (h₁ := false) (h₂ := true)
      (low_brace hL r110 (by omega) x.first) (.choiceR (h₁ := false) (h₂ := true) (low_brace hL r61 (by omega) x.first) h))).flag (by simp))
  rcases h94 with h | ⟨z, hz, h⟩
  · rcases o58 with h' | ⟨z, hz, h'⟩
    · obtain ⟨z, hz, h''⟩ := x.tail1 (D := D) (ts := ts) hA hh (hs'.push (n := 58) (q := p) rfl)
      -- `Attribute` matches (`o58`)
      exfalso
      have h1 : J S X 𝒫 𝒯 ((58, p) :: (56, p) :: stk) rule58 p Γ (some (z, Γ)) true :=
        (J.choiceR (h₁ := false) (h₂ := true) (low_brace hL r59 (by omega) x.first)
          ((J.seq (h₁ := false) (h₂ := true) (.notOk (lit_norun (litAt_head x.first))) (.seq (h₁ := false) (h₂ := true)
            (x.attrName hA hh (Nat.le_refl _) hlt) (.seq (h₁ := false) (h₂ := true) (jws x.space (hL.cls (by omega)) (by simp)) h''))).flag
              (h₁ := true) (by simp))).flag (by simp)
      cases (J.refS r58 h1).run.det h'.run
    · exact ⟨z, hz, fin ((J.choiceR (h₁ := false) (h₂ := true) h h').flag (by simp))⟩
  · exact ⟨z, hz, fin (.choiceL h)⟩

/-- No item of a start tag begins at `=` or at `{#` (sec-attributes). -/
theorem item_no (hU : Unicode S X) (hh : Hash S X t) (hs : Free t stk) {q : Nat} (hq : (q < t ∧ S[q]? = some 61) ∨ q = t) :
    J S X 𝒫 𝒯 stk (.ref 56) q Γ none false := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  rcases hq with ⟨hqt, h61⟩ | hq
  · exact item_low hL (by omega) (.inl h61)
  · -- `{` and then `#`: `@attach`, `...` and a name are not there
    have hq' := hq.symm
    subst hq'
    have hs' : Free t ((56, t) :: stk) := hs.push rfl
    have hd : ∀ {d : Nat}, d ≠ 123 → S[t]? ≠ some d := fun h => by rw [hh.brace]; simpa using fun h' => h h'.symm
    have fin : J S X 𝒫 𝒯 ((56, t) :: stk) (.ref 110) t Γ none false → J S X 𝒫 𝒯 ((56, t) :: stk) (.ref 61) t Γ none false →
        J S X 𝒫 𝒯 ((56, t) :: stk) (.ref 58) t Γ none false → J S X 𝒫 𝒯 stk (.ref 56) t Γ none false := fun h1 h2 h3 =>
      .refN r56 (.choiceR (h₁ := false) (h₂ := false) (comment57 hL (by omega) (hd (by decide)))
        (.choiceR (h₁ := false) (h₂ := false) h1 (.choiceR (h₁ := false) (h₂ := false) h2 (.choiceR (h₁ := false) (h₂ := false)
          (directive_low hL (by omega) fun _ _ h => hd h) h3))))
    have ws : ∀ {stk}, Free t stk → J S X 𝒫 𝒯 stk (.ref 0) (t + 1) Γ (some (t + 1, Γ)) false := by
      intro stk hs
      have hc : 𝒫 ((0, t + 1) :: stk) (t + 1) .cls := (hs.push (n := 0) (q := t + 1) rfl).cls
      exact jws hh.run hc (by simp)
    have l1 : ∀ {c : Nat} {cs : List Nat} {stk : Stk}, Free t stk → c ≠ 35 →
        J S X 𝒫 𝒯 stk (.lit (c :: cs) false) (t + 1) Γ none false := by
      intro c cs stk hs hc
      have hne : S[t + 1]? ≠ some c := by rw [hh.hash]; simpa using fun h => hc h.symm
      refine .litNo (litStep_none (litAt_head hne)) ?_ (by simp)
      rw [litK_zero hne]
      exact hs.lit
    have f110 : Free t ((110, t) :: (56, t) :: stk) := hs'.push rfl
    have f61 : Free t ((61, t) :: (56, t) :: stk) := hs'.push rfl
    have f59 : Free t ((59, t) :: (58, t) :: (56, t) :: stk) := (hs'.push rfl).push rfl
    have f2 : Free t ((2, t + 1) :: (59, t) :: (58, t) :: (56, t) :: stk) := f59.push rfl
    have f3 : Free t ((3, t + 1) :: (2, t + 1) :: (59, t) :: (58, t) :: (56, t) :: stk) := f2.push rfl
    refine fin (.refN r110 ((J.seq (h₂ := false) (jlit1 hh.brace) (.seq (h₁ := false) (h₂ := false) (ws f110) (.seqNo (l1 f110 (by decide))))).flag (by simp)))
      (.refN r61 ((J.seq (h₂ := false) (jlit1 hh.brace) (.seq (h₁ := false) (h₂ := false) (ws f61) (.seqNo (l1 f61 (by decide))))).flag (by simp)))
      (.refN r58 (.choiceR (h₁ := false) (h₂ := false) (.refN r59 ((J.seq (h₂ := false) (jlit1 hh.brace) (.seq (h₁ := false) (h₂ := false) (ws f59)
        (.seqNo ?_))).flag (by simp))) (.seqNo (.notNo (lit1_run hh.brace) (hL.not (by omega)) (by simp)))))
    have hne : ∀ {c cs}, c ≠ 35 → litAt S false (c :: cs) (t + 1) = false := fun hc =>
      litAt_head (by rw [hh.hash]; simpa using fun h => hc h.symm)
    have h5 : Match grammar S X (.ref 5) (t + 1) Γ none := by
      have hm : Match grammar S X rule5 (t + 1) Γ none := by
        unfold rule5
        repeat (first | exact lit_norun (hne (by decide)) | refine .choiceNext (lit_norun (hne (by decide))) ?_)
      exact Match.ref r5 hm
    have hstart : X .unicodeIDStart (t + 1) = none := by
      cases hx : X .unicodeIDStart (t + 1) with
      | none => rfl
      | some e =>
        obtain ⟨rfl, -⟩ := hU.one _ _ (.inl hx)
        have := (hU.start _ _ hh.hash (by decide)).mp hx
        cases this
    refine .refN r2 ((J.seq (h₁ := false) (h₂ := false) (.notOk ?_) (.seqNo (.refN r3 (.choiceR (h₁ := false) (h₂ := false)
      (.extNo hstart ?_ (by simp)) (.choiceR (h₁ := false) (h₂ := false) (l1 f3 (by decide)) (l1 f3 (by decide))))))).flag (by simp))
    · exact .seqFail h5
    · exact f3.allowed (by simp) (declOk_of fun _ h => by cases h)

/-! ## Start tags -/

/-- Whole items of a start tag from `i` to `p` (sec-attributes, sec-elements-syntax), none of which is the place where
    the source text stops being matchable (`Quiet`). -/
inductive Items (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (Γ : Env) : Nat → Nat → Prop
  | refl (i : Nat) : Items S X D t Γ i i
  | step {i k p : Nat} : Match grammar S X (.seq (.ref NT.OptionalWhiteSpace) (.ref NT.StartTagItem)) i Γ (some (k, Γ)) →
      Quiet S X D t (.seq (.ref NT.OptionalWhiteSpace) (.ref NT.StartTagItem)) i Γ → Items S X D t Γ k p → Items S X D t Γ i p

/-- A start tag that begins at `n` and is open at `t` in the value of an attribute or directive
    (sec-attributes): whole items, optional white space, and the attribute (`AttrAt`). -/
def ValueOpen (S : Array Nat) (X : Ext) (D : DeclOracle) (Γ : Env) (n t : Nat) : Prop :=
  ∃ p₀ p e w i, Items S X D t Γ n p₀ ∧ WsRun S p₀ p ∧ AttrAt S X Γ p e w i t

theorem Items.le (hA : Answers S X) {n p : Nat} (x : Items S X D t Γ n p) : n ≤ p := by
  induction x with
  | refl => exact Nat.le_refl _
  | step h _ _ ih => have := Match.le hA.sound h rfl; omega

/-- **A start tag that is open at `{#`** (sec-attributes, block.invalid-placement) ends at the `=` of the
    attribute or at `t`, and the failures at `#` have the code. -/
theorem startTag_dead (hA : Answers S X) (hU : Unicode S X) (hh : Hash S X t) {n : Nat} (hx : ValueOpen S X D Γ n t)
    (hs : Around (t + 1) stk) : ∃ z, n ≤ z ∧ z ≤ t ∧ (S[z]? = some 61 ∨ S[z]? = some 123) ∧
      J S X 𝒫 𝒯 stk (.ref 55) n Γ (some (z, Γ)) true := by
  obtain ⟨p₀, p, e, w, i, hi, hw, x⟩ := hx
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hG : Good S X D t (t + 1) 𝒫 := ⟨hL, by omega, fun h => by omega⟩
  have hs55 : Around (t + 1) ((55, n) :: stk) := hs.push (okFrame_other rfl) rfl
  have hle := x.le hA hh
  have hlt := x.lt
  have hw1 := hw.1
  have hf := hs55.free
  have wsj : ∀ {a b}, WsRun S a b → b < t + 1 → J S X 𝒫 𝒯 ((55, n) :: stk) (.ref 0) a Γ (some (b, Γ)) false :=
    fun h1 h2 => jws h1 (hL.cls h2) (by simp)
  have hzero : ∀ {q c}, S[q]? = some c → isWs c = false → WsRun S q q := fun h1 h2 =>
    ⟨Nat.le_refl _, fun _ h1 h2 => by omega, not_ws h1 h2⟩
  -- the item with the value, and nothing after it
  obtain ⟨z, hz, hitem⟩ := x.item (D := D) (ts := ts) hA hh hf
  have after : ∃ y, (y = w ∨ y = t) ∧ WsRun S z y := by
    rcases hz with rfl | rfl | rfl
    · exact ⟨w, .inl rfl, x.space⟩
    · exact ⟨z, .inl rfl, hzero x.eq rfl⟩
    · exact ⟨z, .inr rfl, hzero hh.brace rfl⟩
  obtain ⟨y, hy, hwy⟩ := after
  have hn : J S X 𝒫 𝒯 ((55, n) :: stk) (.ref 56) y Γ none false := by
    refine item_no hU hh hf ?_
    rcases hy with rfl | rfl
    · exact .inl ⟨by omega, x.eq⟩
    · exact .inr rfl
  have hy1 : y ≤ t := by omega
  have hend : J S X 𝒫 𝒯 ((55, n) :: stk) (.star (.seq (.ref 0) (.ref 56))) p₀ Γ (some (z, Γ)) true :=
    (J.starNext (h₁ := true) (h₂ := false) ((J.seq (h₂ := true) (wsj hw (by omega)) hitem).flag (by simp))
      (.starEnd ((J.seq (h₂ := false) (wsj hwy (by omega)) hn).flag (by simp)))).flag (by simp)
  have hstar : ∀ {q}, Items S X D t Γ q p₀ →
      J S X 𝒫 𝒯 ((55, n) :: stk) (.star (.seq (.ref 0) (.ref 56))) q Γ (some (z, Γ)) true := by
    intro q hq
    clear hi hw1 hw
    induction hq with
    | refl => exact hend
    | step h1 h2 _ ih => exact (J.starNext (h₁ := false) (h₂ := true) (quiet_J hG hs55 h1 h2) (ih hend)).flag (by simp)
  have hnle := hi.le hA
  refine ⟨y, by rcases hy with rfl | rfl <;> omega, hy1, ?_, .refS r55 ((J.seq (h₁ := true) (h₂ := false) (hstar hi) (wsj hwy (by omega))).flag (by simp))⟩
  rcases hy with rfl | rfl
  · exact .inl x.eq
  · exact .inr hh.brace

/-- What follows the start tag in the productions of the elements (sec-elements-syntax): `/>` or `>`. -/
inductive AfterTag : Expr → Prop
  | both {b : Expr} : AfterTag (.choice (.lit [47, 62] false) (.seq (.lit [62] false) b))
  | gt {b : Expr} : AfterTag (.seq (.lit [62] false) b)
  | void : AfterTag (.seq (.opt (.lit [47] false)) (.lit [62] false))

/-- The start tag that is open at `{#`, and what the production of the element expects after it. -/
theorem tag_dead (hA : Answers S X) (hU : Unicode S X) (hh : Hash S X t) {n : Nat} (hx : ValueOpen S X D Γ n t)
    (hs : Around (t + 1) stk) (hb : AfterTag b) : J S X 𝒫 𝒯 stk (.seq (.ref 55) b) n Γ none true := by
  obtain ⟨z, -, hz, hc, h⟩ := startTag_dead (D := D) (ts := ts) hA hU hh hx hs
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have l1 : ∀ {c : Nat} {cs : List Nat}, c ≠ 61 → c ≠ 123 → J S X 𝒫 𝒯 stk (.lit (c :: cs) false) z Γ none false := by
    intro c cs h1 h2
    refine jlitHead hL ?_ (by omega)
    rcases hc with hc | hc <;> rw [hc] <;> simp only [ne_eq, Option.some.injEq] <;> omega
  refine (J.seq (h₁ := true) (h₂ := false) h ?_).flag (by simp)
  cases hb with
  | both => exact .choiceR (h₁ := false) (h₂ := false) (l1 (by decide) (by decide)) (.seqNo (l1 (by decide) (by decide)))
  | gt => exact .seqNo (l1 (by decide) (by decide))
  | void => exact (J.seq (h₁ := false) (h₂ := false) (.optNo (l1 (by decide) (by decide))) (l1 (by decide) (by decide))).flag (by simp)

end SvelteSyntax.Pkg09ControlFlow01
