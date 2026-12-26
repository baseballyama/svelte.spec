/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the end of the source text in a
  `<svelte:options>` element (sec-svelte-options-syntax).

  `OptionsCut` says that the source text ends in the start tag: after its items, or in the value of
  an attribute or directive. `optionsCode` reads the start tag and the content; `options_none` shows
  that no item of the component matches there.
-/
import SvelteSyntax.Pkg01SourceText07Code
import SvelteSyntax.Pkg15Components01Names
import SvelteSyntax.Pkg09ControlFlow01Lift
import SvelteSyntax.Pkg02Markup01Eval

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated
open SvelteSyntax.Full (AutoClosed traceL)
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun)
open SvelteSyntax.Pkg02Markup01 (afterWs afterWs_eq match_ws fails_of_text fails_of_end)
open SvelteSyntax.Pkg17Styling01 (run wsRun_self componentItem)
open SvelteSyntax.Pkg17Styling02 (runB)
open SvelteSyntax.Pkg09ControlFlow01 (seq_some lit_some ref_some ref_none lit_run lit_norun litAt_cons nameEnd_cases)
open SvelteSyntax.Pkg15Components01 (Letters compName_of)
open SvelteSyntax.Pkg00Front05 (lt_of_get)

variable {S : Array Nat} {X : Ext}

/-! ## The start tag of `<svelte:options>` -/

/-- The code points of `<svelte:options`. -/
def optionsText : List Nat := [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]

/-- The start tag of a `<svelte:options>` element begins at `t` (`SvelteOptionsElement`,
    sec-svelte-options-syntax). -/
def OptionsOpen (S : Array Nat) (t : Nat) : Prop :=
  (∀ k, k < optionsText.length → S[t + k]? = optionsText[k]?) ∧ ¬ ∃ c, S[t + 15]? = some c ∧ TagChar c

/-- Items of a start tag from `a` to `i`: attributes, directives, spread attributes, attachments and
    comments, each after optional white space (`StartTag`, sec-attributes-syntax). -/
inductive ItemsRead (S : Array Nat) (X : Ext) : Nat → Nat → Prop
  | nil {i} : ItemsRead S X i i
  | cons {a k j i} : WsRun S a k → Match grammar S X (.ref NT.StartTagItem) k [] (some (j, [])) →
      ItemsRead S X j i → ItemsRead S X a i

/-- The content of a value in quotes `q` from `p` to `e`: expression tags, and code points that are
    neither the quote nor `{` (`AttributeValue`, sec-attribute-values). -/
inductive Chunks (S : Array Nat) (X : Ext) (q : Nat) : Nat → Nat → Prop
  | nil {p} : Chunks S X q p p
  | char {p c e} : S[p]? = some c → c ≠ q → c ≠ 123 → Chunks S X q (p + 1) e → Chunks S X q p e
  | expr {p p' e} : Match grammar S X (.ref NT.AttributeValueExpression) p [] (some (p', [])) →
      Chunks S X q p' e → Chunks S X q p e

/-- After the `=` at `u` and optional white space, the source text ends, or it ends in a value in
    quotes (sec-attribute-values). -/
def OpenValue (S : Array Nat) (X : Ext) (u : Nat) : Prop :=
  S[u]? = some 61 ∧ ∃ v, WsRun S (u + 1) v ∧
    (v = S.size ∨ ∃ q, (q = 34 ∨ q = 39) ∧ S[v]? = some q ∧ Chunks S X q (v + 1) S.size)

/-- **The source text ends inside the start tag of the `<svelte:options>` at `t`**
    (options.element.eof): after items of the start tag, or in the value of an attribute or a
    directive after such items. -/
inductive OptionsCut (S : Array Nat) (X : Ext) (t : Nat) : Prop
  | items : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (S.size, [])) → OptionsCut S X t
  | value {i k n u} : ItemsRead S X (t + 15) i → WsRun S i k → S[k]? ≠ some 123 → NameAt S k n →
      WsRun S n u → OpenValue S X u → OptionsCut S X t

/-! ## The reader -/

attribute [local irreducible] runB

/-- Whether the source text ends in the content of a value in quotes `q` at `p`. -/
def quoteOpen (S : Array Nat) (X : Ext) (q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, p =>
    if S.size ≤ p then true
    else if S[p]? = some q then false
    else if S[p]? = some 123 then
      match ScriptCode.endOf S X (.ref NT.AttributeValueExpression) p with
      | some p' => quoteOpen S X q n p'
      | none => false
    else quoteOpen S X q n (p + 1)

/-- `OpenValue` as a test. -/
def openValue (S : Array Nat) (X : Ext) (u : Nat) : Bool :=
  S[u]? == some 61 &&
    (let v := afterWs S (u + 1)
     decide (S.size ≤ v) || (S[v]? == some 34 && quoteOpen S X 34 (S.size + 1) (v + 1)) ||
      (S[v]? == some 39 && quoteOpen S X 39 (S.size + 1) (v + 1)))

/-- Whether one of the items from `i` on has a value in which the source text ends. `n` bounds the
    number of items. -/
def itemOpen (S : Array Nat) (X : Ext) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i =>
    if S[afterWs S i]? ≠ some 123 ∧
        ((runB S 11 (afterWs S i)).any fun m => openValue S X (afterWs S m)) = true then true
    else match ScriptCode.endOf S X (.ref NT.StartTagItem) (afterWs S i) with
      | some j => itemOpen S X n j
      | none => false

/-- Whether the start tag of a `<svelte:options>` element begins at `t`. -/
def optionsOpen (S : Array Nat) (t : Nat) : Bool :=
  litAt S false optionsText t && (runB S 8 (t + 15)).isNone

/-- lastAutoClosed (sec-closed-by-end-tag) after the content from `i` on. -/
def lastAfter (S : Array Nat) (X : Ext) (i : Nat) : Option AutoClosed :=
  match (traceL grammar S X (fuel S.size) (.ref NT.Fragment) i ([], none) [] false {}).1 with
  | some (some (_, _, last)) => last
  | _ => none

/-- The code of an error in the `<svelte:options>` element at `t`: at the end of the source text
    (options.element.eof, options.element.unclosed), or at an end tag after the content that does not
    close the element (options.element.unclosed, html.autoclose.end-tag-error). -/
def optionsCode (S : Array Nat) (X : Ext) (t : Nat) : Option String :=
  match ScriptCode.endOf S X (.ref NT.StartTag) (t + 15) with
  | none => none
  | some u =>
    if S.size ≤ u then some "unexpected_eof"
    else if S[u]? = some 62 then
      match ScriptCode.endOf S X (.ref NT.Fragment) (u + 1) with
      | some w =>
        if S.size ≤ w then some "block_unclosed"
        else if litAt S false [60, 47] w then some (Pkg02Markup01.endTagCode S w (lastAfter S X (u + 1))) else none
      | none => none
    else if itemOpen S X (S.size + 1) (t + 15) then some "unexpected_eof" else none

/-! ## Names of directives -/

/-- A code point of a part of the name of a directive: a `NameChar` but `|` (sec-use-syntax). -/
def PartChar (c : Nat) : Prop := NameChar c ∧ c ≠ 124

theorem star_all {e : Expr} {P : Nat → Prop}
    (he : ∀ {i Γ r}, Match grammar S X e i Γ r → (r = some (i + 1, Γ) ∧ ∃ c, S[i]? = some c ∧ P c) ∨
      (r = none ∧ ¬ ∃ c, S[i]? = some c ∧ P c)) {i Γ r} (h : Match grammar S X (.star e) i Γ r) :
    ∃ j, r = some (j, Γ) ∧ Longest P S i j := by
  generalize hs : Expr.star e = s at h
  induction h with
  | starDone h1 =>
    cases hs
    rcases he h1 with ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · exact ⟨_, rfl, Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩
  | @starStep _ i _ _ _ _ h1 _ _ ih =>
    cases hs
    rcases he h1 with ⟨h, hc⟩ | ⟨h, -⟩
    · cases h
      obtain ⟨j, rfl, h2, h3, h4⟩ := ih rfl
      refine ⟨j, rfl, by omega, fun k h5 h6 => ?_, h4⟩
      by_cases hk : k = i
      · subst hk; exact hc
      · exact h3 k (by omega) h6
    · cases h
  | _ => cases hs

theorem cls_part {i Γ r} (h : Match grammar S X (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39), (47, 47), (61, 61), (62, 62), (124, 124), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]) i Γ r) :
    (r = some (i + 1, Γ) ∧ ∃ c, S[i]? = some c ∧ PartChar c) ∨ (r = none ∧ ¬ ∃ c, S[i]? = some c ∧ PartChar c) := by
  have hp : ∀ c, PartChar c ↔ (inRanges c [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39), (47, 47), (61, 61), (62, 62), (124, 124), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] != true) = true := by
    intro c
    simp only [PartChar, NameChar, ws_table, inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  cases h with
  | cls =>
    cases hc : S[i]? with
    | none => simp [clsStep, hc]
    | some c =>
      simp only [clsStep, hc, Option.some.injEq, exists_eq_left', hp]
      split <;> simp_all

theorem ref_part {n : Nat} (hn : grammar.rules[n]? = some rule100) {i Γ r} (h : Match grammar S X (.ref n) i Γ r) :
    (r = some (i + 1, Γ) ∧ ∃ c, S[i]? = some c ∧ PartChar c) ∨ (r = none ∧ ¬ ∃ c, S[i]? = some c ∧ PartChar c) := by
  obtain ⟨b, r', hb, h1, rfl⟩ := Pkg17Styling01.ref_env h
  rw [hn] at hb; cases hb
  rcases cls_part h1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact .inl ⟨rfl, h2⟩
  · exact .inr ⟨rfl, h2⟩

/-- An expression that reads the longest run of `PartChar`. -/
def Part (S : Array Nat) (X : Ext) (e : Expr) : Prop :=
  ∀ {i j Γ Γ'}, Match grammar S X e i Γ (some (j, Γ')) → Γ' = Γ ∧ Longest PartChar S i j

theorem part_star {n m : Nat} (hn : grammar.rules[n]? = some (.star (.ref m))) (hm : grammar.rules[m]? = some rule100) :
    Part S X (.ref n) := by
  intro i j Γ Γ' h
  obtain ⟨rfl, Γ₁, h⟩ := ref_some hn h
  obtain ⟨j', h1, h2⟩ := star_all (ref_part hm) h
  cases h1; exact ⟨rfl, h2⟩

theorem part_ref100 {m : Nat} (hm : grammar.rules[m]? = some rule100) : Part S X (.star (.ref m)) := by
  intro i j Γ Γ' h
  obtain ⟨j', h1, h2⟩ := star_all (ref_part hm) h
  cases h1; exact ⟨rfl, h2⟩

theorem part_cls {n : Nat} (hn : grammar.rules[n]? = some (.star rule100)) : Part S X (.ref n) := by
  intro i j Γ Γ' h
  obtain ⟨rfl, Γ₁, h⟩ := ref_some hn h
  obtain ⟨j', h1, h2⟩ := star_all cls_part h
  cases h1; exact ⟨rfl, h2⟩

/-- In a name that ends at `n`, a part ends at `n` or at a `|`. -/
theorem part_end {k a b n : Nat} (hn : Longest NameChar S k n) (h1 : k ≤ a) (h2 : a ≤ n)
    (h : Longest PartChar S a b) : b ≤ n ∧ (b = n ∨ S[b]? = some 124) := by
  have hb : b ≤ n := by
    rcases Nat.lt_or_ge n b with hl | hl
    · obtain ⟨c, hc, hp⟩ := h.2.1 n h2 hl
      exact absurd ⟨c, hc, hp.1⟩ hn.2.2
    · exact hl
  refine ⟨hb, ?_⟩
  by_cases he : b = n
  · exact .inl he
  · right
    obtain ⟨c, hc, hp⟩ := hn.2.1 b (Nat.le_trans h1 h.1) (by omega)
    by_cases h124 : c = 124
    · rw [hc, h124]
    · exact absurd ⟨c, hc, hp, h124⟩ h.2.2

/-- An expression that reads a `|` and the part after it, where a `|` is. -/
def Mod (S : Array Nat) (X : Ext) (m : Expr) : Prop :=
  (∀ {i j Γ Γ'}, Match grammar S X m i Γ (some (j, Γ')) → Γ' = Γ ∧ S[i]? = some 124 ∧ Longest PartChar S (i + 1) j) ∧
    ∀ {i Γ}, S[i]? = some 124 → ¬ Match grammar S X m i Γ none

theorem mod_seq {e : Expr} (he : Part S X e)
    (htot : ∀ i Γ, i ≤ S.size → ∃ r, Match grammar S X e i Γ r ∧ r ≠ none) : Mod S X (.seq (.lit [124] false) e) := by
  refine ⟨fun h1 => ?_, fun {i Γ} h4 h1 => ?_⟩
  · obtain ⟨a, Γa, ha, hb⟩ := seq_some h1
    obtain ⟨hl, rfl, rfl⟩ := lit_some ha
    obtain ⟨rfl, hp⟩ := he hb
    exact ⟨rfl, (litAt_cons.mp hl).1, hp⟩
  · have hl : Match grammar S X (.lit [124] false) i Γ (some (i + 1, Γ)) :=
      lit_run (cs := [124]) (by simp [litAt, h4])
    obtain ⟨r, hr, hne⟩ := htot (i + 1) Γ (lt_of_get h4)
    cases r with
    | none => exact hne rfl
    | some p => have := h1.det (.seqOk hl hr); cases this

theorem mod_ref {n : Nat} {m : Expr} (hn : grammar.rules[n]? = some m) (hm : Mod S X m) : Mod S X (.ref n) := by
  refine ⟨fun h => ?_, fun h4 h => hm.2 h4 (ref_none hn h)⟩
  obtain ⟨rfl, Γ₁, h1⟩ := ref_some hn h
  exact ⟨rfl, (hm.1 h1).2⟩

/-- The parts of a name, separated by `|`, end where the name ends (sec-use-syntax). -/
theorem parts_end {m : Expr} (hm : Mod S X m) {k n : Nat} (hn : Longest NameChar S k n) :
    ∀ {i Γ r}, Match grammar S X (.star m) i Γ r → k ≤ i → i ≤ n → (i = n ∨ S[i]? = some 124) →
      r = some (n, Γ) := by
  intro i Γ r h
  generalize hs : Expr.star m = s at h
  induction h with
  | @starDone _ i Γ h1 =>
    cases hs
    intro h2 h3 h4
    rcases h4 with rfl | h4
    · rfl
    · exact absurd h1 (hm.2 h4)
  | @starStep _ i j _ _ _ h1 _ _ ih =>
    cases hs
    intro h2 h3 h4
    obtain ⟨rfl, h5, hp⟩ := hm.1 h1
    have h6 : i < n := by
      rcases Nat.lt_or_ge i n with h | h
      · exact h
      · have : i = n := by omega
        subst this; exact absurd ⟨124, h5, by rw [NameChar, ws_table]; omega⟩ hn.2.2
    obtain ⟨h7, h8⟩ := part_end hn (a := i + 1) (by omega) (by omega) hp
    have := hp.1
    exact ih rfl (by omega) h7 h8
  | _ => cases hs

/-- A part matches at every position. -/
theorem part_total (hX : ExtSound External.mayBeEmpty S X) {n : Nat} {e : Expr} {P : Nat → Prop}
    (hn : grammar.rules[n]? = some (.star e))
    (he : ∀ {i Γ r}, Match grammar S X e i Γ r → (r = some (i + 1, Γ) ∧ ∃ c, S[i]? = some c ∧ P c) ∨
      (r = none ∧ ¬ ∃ c, S[i]? = some c ∧ P c)) (i : Nat) (Γ : Env) (hi : i ≤ S.size) :
    ∃ r, Match grammar S X (.ref n) i Γ r ∧ r ≠ none := by
  have hs : n < grammar.rules.size := by
    rcases Nat.lt_or_ge n grammar.rules.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨r, hr⟩ := result hX hs hi Γ
  refine ⟨r, hr, ?_⟩
  rintro rfl
  obtain ⟨j, h, -⟩ := star_all he (ref_none hn hr)
  cases h

theorem total_star100 (hX : ExtSound External.mayBeEmpty S X) {n m : Nat} (hn : grammar.rules[n]? = some (.star (.ref m)))
    (hm : grammar.rules[m]? = some rule100) (i : Nat) (Γ : Env) (hi : i ≤ S.size) :
    ∃ r, Match grammar S X (.star (.ref m)) i Γ r ∧ r ≠ none := by
  obtain ⟨r, hr, hne⟩ := part_total hX hn (ref_part hm) i Γ hi
  obtain ⟨b, r', hb, h, rfl⟩ := Pkg17Styling01.ref_env hr
  rw [hn] at hb; cases hb
  exact ⟨r', h, by rintro rfl; exact hne rfl⟩

theorem lit_in {l : List Nat} {k n : Nat} (hl : litAt S false l k = true) (hc : ∀ c ∈ l, NameChar c)
    (hn : Longest NameChar S k n) : k + l.length ≤ n := by
  rcases Nat.lt_or_ge n (k + l.length) with h | h
  · have hk := (litAt_iff l k).mp hl (n - k) (by have := hn.1; omega)
    have h1 := hn.1
    rw [show k + (n - k) = n by omega] at hk
    have hlt : n - k < l.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hk
    exact absurd ⟨_, hk, hc _ (List.getElem_mem hlt)⟩ hn.2.2
  · exact h

/-! ## An open value -/

theorem expr_none (Γ : Env) {i : Nat} (h : S[i]? ≠ some 123) : Match grammar S X (.ref 64) i Γ none :=
  .ref (r := none) (b := rule64) (by decide +kernel) (.seqFail (lit_norun (by
    cases hl : litAt S false [123] i with
    | false => rfl
    | true => exact absurd (litAt_cons.mp hl).1 h)))

theorem ref_env' {n i j : Nat} {Γ Γ' : Env} {r} (h : Match grammar S X (.ref n) i Γ r) (hr : r = some (j, Γ')) : Γ' = Γ := by
  subst hr
  obtain ⟨_, r', _, _, h⟩ := Pkg17Styling01.ref_env h
  obtain ⟨q, _, h⟩ := Option.map_eq_some_iff.mp h.symm
  cases h; rfl

/-- One chunk of a value in quotes `q` (sec-attribute-values). -/
def chunk (q : Nat) : Expr := .choice (.ref 64) (.cls true [(q, q), (123, 123)])

theorem chunks_star {q p : Nat} (h : Chunks S X q p S.size) :
    Match grammar S X (.star (chunk q)) p [] (some (S.size, [])) := by
  generalize he : S.size = e at h
  induction h with
  | nil =>
    subst he
    refine .starDone (.choiceNext (expr_none [] (by simp)) ?_)
    have := Match.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(q, q), (123, 123)]) (i := S.size) (Γ := [])
    simpa [clsStep] using this
  | @char p c e h1 h2 h3 _ ih =>
    refine .starStep (.choiceNext (expr_none [] (by rw [h1]; simpa using h3)) ?_) (ih he)
    have := Match.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(q, q), (123, 123)]) (i := p) (Γ := [])
    have hin : (inRanges c [(q, q), (123, 123)] != true) = true := by
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      omega
    simpa [clsStep, h1, hin] using this
  | expr h1 _ ih => exact .starStep (.choiceOk h1) (ih he)

/-- **No `AttributeValue` matches where the source text ends in the value** (sec-attribute-values). -/
theorem open_none (hX : ExtSound External.mayBeEmpty S X) {v : Nat}
    (h : v = S.size ∨ ∃ q, (q = 34 ∨ q = 39) ∧ S[v]? = some q ∧ Chunks S X q (v + 1) S.size) :
    Match grammar S X (.ref 62) v [] none := by
  rcases h with rfl | ⟨q, hq, hv, hc⟩
  · exact fails_of_end hX (cs := []) (by simp) (by simp) 40 (by decide +kernel) []
  · have hs := chunks_star hc
    have ho : ∀ {c}, c ≠ q → Match grammar S X (.lit [c] false) v [] none := fun hne => lit_norun (by
      simp [litAt, hv, Ne.symm hne])
    have hin : Match grammar S X (.seq (.lit [q] false) (.seq (.star (chunk q)) (.lit [q] false))) v [] none :=
      .seqOk (lit_run (cs := [q]) (by simp [litAt, hv])) (.seqOk hs (lit_norun (by simp [litAt])))
    have hbare : Match grammar S X (.seq (.plus (.choice (.ref 64) (.seq (.not (.ref 63)) (.cls true [(123, 123)])))) (.not (.lit [123] false))) v [] none := by
      have h63 : Match grammar S X (.ref 63) v [] (some (v + 1, [])) := by
        have hsl : Match grammar S X (.lit [47, 62] false) v [] none := lit_norun (by
          rcases hq with rfl | rfl <;> simp [litAt, hv])
        refine .ref (r := some (v + 1, [])) (b := rule63) (by decide +kernel) (.choiceNext hsl ?_)
        have := Match.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39), (60, 60), (61, 61), (62, 62), (96, 96), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]) (i := v) (Γ := [])
        rcases hq with rfl | rfl <;> simpa [clsStep, hv, inRanges] using this
      exact .seqFail (.plus (.seqFail (.choiceNext (expr_none [] (by rw [hv]; rcases hq with rfl | rfl <;> simp)) (.seqFail (.not h63)))))
    refine .ref (r := none) (b := rule62) (by decide +kernel) (.choiceNext (.seqFail (ho (by rcases hq with rfl | rfl <;> decide))) ?_)
    rcases hq with rfl | rfl
    · exact .choiceNext hin (.choiceNext (.seqFail (ho (by decide))) hbare)
    · exact .choiceNext (.seqFail (ho (by decide))) (.choiceNext hin hbare)

/-! ## The item with an open value -/

/-- `_` before an attribute value. -/
theorem ws_match {i j : Nat} {Γ Γ' : Env} (h : Match grammar S X (.ref 0) i Γ (some (j, Γ'))) :
    Γ' = Γ ∧ WsRun S i j := by
  obtain ⟨k, h1, h2⟩ := (Pkg00Front01.optional_iff _ _ _).mp h
  cases h1; exact ⟨rfl, h2⟩

/-- The value of an attribute and of the directives `bind:`, `on:` and `let:` (sec-attributes-syntax). -/
def valueA : Expr := .choice (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) (.not (.cls false [(34, 34), (39, 39)]))

/-- The value of the other directives (sec-use-syntax). -/
def valueB : Expr := .choice (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))))
  (.not (.seq (.ref 0) (.cls false [(34, 34), (39, 39)])))

theorem eq_not_ws {u c : Nat} (h : S[u]? = some c) (hc : ¬ WhiteSpace c) : WsRun S u u :=
  wsRun_self fun ⟨d, hd, hp⟩ => by rw [h] at hd; cases hd; exact hc hp

/-- `AttributeName` (sec-attributes-syntax) has the code points of a static attribute name. -/
theorem name60 (i : Nat) (Γ : Env) (r : Option (Nat × Env)) :
    Match grammar S X (.ref 60) i Γ r ↔ r = (run S (.ref 11) i).map (·, Γ) := by
  rw [← Pkg17Styling01.match_iff (X := X) (Pkg17Styling01.okE_ref rfl) i Γ r]
  have go : ∀ {a b : Nat}, grammar.rules[a]? = some rule11 → grammar.rules[b]? = some rule11 →
      Match grammar S X (.ref a) i Γ r → Match grammar S X (.ref b) i Γ r := by
    intro a b ha hb h
    obtain ⟨_, r', h1, h2, rfl⟩ := Pkg17Styling01.ref_env h
    rw [ha] at h1; cases h1
    exact .ref hb h2
  exact ⟨go (by decide +kernel) (by decide +kernel), go (by decide +kernel) (by decide +kernel)⟩

theorem ws61 : ¬ WhiteSpace 61 := by rw [ws_table]; omega

section open_item
variable (hX : ExtSound External.mayBeEmpty S X) {k n u : Nat} (hn : NameAt S k n) (hu : WsRun S n u)
  (ho : OpenValue S X u)
include hX ho

theorem eq_value_none : Match grammar S X (.seq (.lit [61] false) (.seq (.ref 0) (.ref 62))) u [] none := by
  obtain ⟨h1, v, hv, h2⟩ := ho
  exact .seqOk (lit_run (cs := [61]) (by simp [litAt, h1])) (.seqOk (match_ws hv []) (open_none hX h2))

theorem valueA_match : Match grammar S X valueA u [] (some (u, [])) := by
  refine .choiceNext (eq_value_none hX ho) (Match.not (r := none) ?_)
  have := Match.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := [(34, 34), (39, 39)]) (i := u) (Γ := [])
  simpa [clsStep, ho.1, inRanges] using this

include hu

theorem valueB_match : Match grammar S X valueB n [] (some (n, [])) := by
  refine .choiceNext (.seqOk (match_ws hu []) (eq_value_none hX ho)) (Match.not (r := none) (.seqOk (match_ws hu []) ?_))
  have := Match.cls (g := grammar) (S := S) (X := X) (neg := false) (rs := [(34, 34), (39, 39)]) (i := u) (Γ := [])
  simpa [clsStep, ho.1, inRanges] using this

include hn

theorem name_rest {e : Expr} {a j : Nat} {Γ' : Env} (he : e = .seq (.opt (.ref 60)) (.seq (.ref 0) valueA))
    (h1 : k ≤ a) (h2 : a ≤ n) (h : Match grammar S X e a [] (some (j, Γ'))) : j = u := by
  subst he
  obtain ⟨b, Γb, ha, h⟩ := seq_some h
  obtain ⟨c, Γc, hw0, h7⟩ := seq_some h
  have hb : b = n ∧ Γb = [] := by
    by_cases han : a < n
    · have h60 := (name60 (S := S) (X := X) a [] (some (n, []))).mpr (by
        rw [(name_iff a n).mpr ⟨han, h2, fun q h3 h4 => hn.2.2.1 q (by omega) h4, hn.2.2.2⟩]; rfl)
      cases ha with
      | optOk h => cases h.det h60; exact ⟨rfl, rfl⟩
      | optNone h5 => cases h5.det h60
    · obtain rfl : a = n := by omega
      have h60 := (name60 (S := S) (X := X) a [] none).mpr (by
        cases hr : run S (.ref 11) a with
        | none => rfl
        | some p => exact absurd (name_char ((name_iff a p).mp hr)) hn.2.2.2)
      cases ha with
      | optOk h => cases h.det h60
      | optNone h => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨rfl, hw⟩ := ws_match hw0
  cases hw.unique hu
  have := (valueA_match hX ho).det h7
  cases this; rfl

theorem parts_rest {e m d : Expr} {a j : Nat} {Γ' : Env} (he : Part S X e) (hm : Mod S X m) {vr : Nat}
    (hv : grammar.rules[vr]? = some valueB) (hd : d = .seq e (.seq (.star m) (.ref vr)))
    (h1 : k ≤ a) (h2 : a ≤ n) (h : Match grammar S X d a [] (some (j, Γ'))) : j = n := by
  subst hd
  obtain ⟨b, Γb, ha, h0⟩ := seq_some h
  obtain ⟨c, Γc, hs, h5⟩ := seq_some h0
  obtain ⟨rfl, hp⟩ := he ha
  obtain ⟨h3, h4⟩ := part_end hn.2 h1 h2 hp
  cases parts_end hm hn.2 hs (Nat.le_trans h1 hp.1) h3 h4
  obtain ⟨rfl, Γ₁, h6⟩ := ref_some hv h5
  have := (valueB_match hX hu ho).det h6
  cases this; rfl

/-- **An attribute or a directive with an open value ends before the `=`** (sec-attributes-syntax). -/
theorem open_item (hk : S[k]? ≠ some 123) :
    ∃ j, Match grammar S X (.ref NT.StartTagItem) k [] (some (j, [])) ∧ WsRun S j u := by
  have hsz : k ≤ S.size := by obtain ⟨c, hc, -⟩ := name_char hn; exact Nat.le_of_lt (lt_of_get hc)
  have huu : WsRun S u u := eq_not_ws ho.1 ws61
  have brace : ∀ {b e : Expr} {m : Nat}, grammar.rules[m]? = some b → b = .seq (.lit [123] false) e →
      Match grammar S X (.ref m) k [] none := by
    intro b e m hm hb
    subst hb
    exact .ref (r := none) hm (.seqFail (lit_norun (by
      cases hl : litAt S false [123] k with
      | false => rfl
      | true => exact absurd (litAt_cons.mp hl).1 hk)))
  have slash : ∀ {l : List Nat}, litAt S false (47 :: l) k = false := by
    intro l
    cases hl : litAt S false (47 :: l) k with
    | false => rfl
    | true =>
      obtain ⟨c, hc, hp⟩ := name_char hn
      rw [(litAt_cons.mp hl).1] at hc; cases hc
      exact absurd rfl hp.2.2.2.1
  have h57 : Match grammar S X (.ref 57) k [] none :=
    .ref (r := none) (b := rule57) (by decide +kernel) (.choiceNext (.seqFail (lit_norun slash)) (.seqFail (lit_norun slash)))
  have h110 := brace (b := rule110) (m := 110) (by decide +kernel) rfl
  have h61 := brace (b := rule61) (m := 61) (by decide +kernel) rfl
  have h59 := brace (b := rule59) (m := 59) (by decide +kernel) rfl
  have h58 : Match grammar S X (.ref 58) k [] (some (u, [])) := by
    refine .ref (r := some (u, [])) (b := rule58) (by decide +kernel) (.choiceNext h59 (.seqOk (Match.not (r := none) (lit_norun ?_))
      (.seqOk ((name60 k [] (some (n, []))).mpr ?_) (.seqOk (match_ws hu []) (valueA_match hX ho)))))
    · cases hl : litAt S false [123] k with
      | false => rfl
      | true => exact absurd (litAt_cons.mp hl).1 hk
    · rw [(name_iff k n).mpr hn]; rfl
  obtain ⟨r, hr⟩ := result hX (n := 94) (by decide +kernel) hsz []
  have fin : ∀ {r}, Match grammar S X (.choice (.ref 94) (.ref 58)) k [] r →
      Match grammar S X (.ref NT.StartTagItem) k [] (r.map fun p => (p.1, [])) := fun h =>
    .ref (b := rule56) (by decide +kernel) (.choiceNext h57 (.choiceNext h110 (.choiceNext h61 h)))
  cases r with
  | none => exact ⟨u, fin (.choiceNext hr h58), huu⟩
  | some p =>
    refine ⟨p.1, fin (.choiceOk hr), ?_⟩
    suffices p.1 = u ∨ p.1 = n by rcases this with h | h <;> rw [h] <;> assumption
    obtain ⟨j, Γj⟩ := p
    obtain ⟨-, Γ₁, h⟩ := ref_some (b := rule94) (by decide +kernel) hr
    have lits : ∀ {l : List Nat} {e : Expr} {Γ' : Env}, (∀ c ∈ l, NameChar c) →
        Match grammar S X (.seq (.lit l false) e) k [] (some (j, Γ')) →
        k ≤ k + l.length ∧ k + l.length ≤ n ∧ Match grammar S X e (k + l.length) [] (some (j, Γ')) := by
      intro l e Γ' hl h
      obtain ⟨a, Γa, h1, h2⟩ := seq_some h
      obtain ⟨h3, rfl, rfl⟩ := lit_some h1
      exact ⟨by omega, lit_in h3 hl hn.2, h2⟩
    have shapeA : ∀ {m : Nat} {l : List Nat}, grammar.rules[m]? = some (.seq (.lit l false) (.seq (.opt (.ref 60)) (.seq (.ref 0) valueA))) →
        (∀ c ∈ l, NameChar c) → ∀ {Γ'}, Match grammar S X (.ref m) k [] (some (j, Γ')) → j = u := by
      intro m l hm hl Γ' h
      obtain ⟨-, Γ₂, h⟩ := ref_some hm h
      obtain ⟨h1, h2, h3⟩ := lits hl h
      exact name_rest hX hn hu ho rfl h1 h2 h3
    have shapeB : ∀ {m e v : Nat} {l : List Nat}, grammar.rules[m]? = some (.seq (.lit l false) (.seq (.ref e) (.seq (.star (.seq (.lit [124] false) (.ref e))) (.ref v)))) →
        grammar.rules[v]? = some valueB → grammar.rules[e]? = some (.star rule100) → (∀ c ∈ l, NameChar c) →
        ∀ {Γ'}, Match grammar S X (.ref m) k [] (some (j, Γ')) → j = n := by
      intro m e v l hm hv he hl Γ' h
      obtain ⟨-, Γ₂, h⟩ := ref_some hm h
      obtain ⟨h1, h2, h3⟩ := lits hl h
      exact parts_rest hX hn hu ho (part_cls he) (mod_seq (part_cls he) (part_total hX he cls_part)) hv rfl h1 h2 h3
    have nc : ∀ (l : List Nat), (l.all fun c => (decide (97 ≤ c) && decide (c ≤ 122)) || c == 58) = true → ∀ c ∈ l, NameChar c := by
      intro l h c hc
      have := List.all_eq_true.mp h c hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rw [NameChar, ws_table]; omega
    cases h with
    | choiceOk h => exact .inl (shapeA (l := [98, 105, 110, 100, 58]) (by decide +kernel) (nc _ (by decide)) h)
    | choiceNext _ h =>
    cases h with
    | choiceOk h => exact .inl (shapeA (l := [111, 110, 58]) (by decide +kernel) (nc _ (by decide)) h)
    | choiceNext _ h =>
    cases h with
    | choiceOk h => exact .inr (shapeB (l := [99, 108, 97, 115, 115, 58]) (e := 112) (v := 113) (by decide +kernel) (by decide +kernel) (by decide +kernel) (nc _ (by decide)) h)
    | choiceNext _ h =>
    cases h with
    | choiceOk h => exact .inr (shapeB (l := [115, 116, 121, 108, 101, 58]) (e := 115) (v := 116) (by decide +kernel) (by decide +kernel) (by decide +kernel) (nc _ (by decide)) h)
    | choiceNext _ h =>
    cases h with
    | choiceOk h => exact .inr (shapeB (l := [117, 115, 101, 58]) (e := 108) (v := 109) (by decide +kernel) (by decide +kernel) (by decide +kernel) (nc _ (by decide)) h)
    | choiceNext _ h =>
    cases h with
    | choiceOk h =>
      refine .inr ?_
      obtain ⟨-, Γ₂, h⟩ := ref_some (b := rule96) (by decide +kernel) h
      obtain ⟨a, Γa, h1, h⟩ := seq_some h
      obtain ⟨b, Γb, h2, h⟩ := seq_some h
      obtain ⟨rfl, Γ₃, h1⟩ := ref_some (b := rule97) (by decide +kernel) h1
      obtain ⟨h6, rfl, rfl⟩ := lit_some h2
      have ha : ∃ l : List Nat, litAt S false l k = true ∧ a = k + l.length ∧ ∀ c ∈ l, NameChar c := by
        cases h1 with
        | choiceOk h => obtain ⟨h5, rfl, -⟩ := lit_some h; exact ⟨_, h5, rfl, nc _ (by decide)⟩
        | choiceNext _ h =>
        cases h with
        | choiceOk h => obtain ⟨h5, rfl, -⟩ := lit_some h; exact ⟨_, h5, rfl, nc _ (by decide)⟩
        | choiceNext _ h => obtain ⟨h5, rfl, -⟩ := lit_some h; exact ⟨_, h5, rfl, nc _ (by decide)⟩
      obtain ⟨l, hl, rfl, hc⟩ := ha
      have h3 := lit_in hl hc hn.2
      have h4 := lit_in h6 (nc [58] (by decide)) (k := k + l.length) (n := n)
        ⟨h3, fun q h5 h6 => hn.2.2.1 q (by omega) h6, hn.2.2.2⟩
      exact parts_rest hX hn hu ho (e := .ref 98) (part_star (m := 100) (by decide +kernel) (by decide +kernel))
        (mod_ref (n := 99) (by decide +kernel) (mod_seq (part_ref100 (m := 100) (by decide +kernel)) (total_star100 hX (n := 98) (m := 100) (by decide +kernel) (by decide +kernel)))) (vr := 101) (by decide +kernel)
        rfl (by omega) h4 h
    | choiceNext _ h =>
    cases h with
    | choiceOk h =>
      refine .inr ?_
      obtain ⟨-, Γ₂, h⟩ := ref_some (b := rule102) (by decide +kernel) h
      obtain ⟨h1, h2, h3⟩ := lits (nc _ (by decide)) h
      exact parts_rest hX hn hu ho (e := .ref 103) (part_star (m := 105) (by decide +kernel) (by decide +kernel))
        (mod_ref (n := 104) (by decide +kernel) (mod_seq (part_ref100 (m := 105) (by decide +kernel)) (total_star100 hX (n := 103) (m := 105) (by decide +kernel) (by decide +kernel)))) (vr := 106) (by decide +kernel)
        rfl h1 h2 h3
    | choiceNext _ h => exact .inl (shapeA (l := [108, 101, 116, 58]) (by decide +kernel) (nc _ (by decide)) h)

end open_item

end SvelteSyntax.Pkg01SourceText07
