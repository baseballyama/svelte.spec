/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: which source text is read as a regular element
  (sec-elements-syntax). The theorems of `Pkg02Markup03Syntax.lean` say what the elements of a component
  are; `element_accepted` is the other direction: wherever a node is read, a start tag of a regular
  element and what `Reads` describes after it is a node, with that end.
-/
import SvelteSyntax.Pkg02Markup03Place

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_ref inv_seq inv_choice inv_seq_some inv_not inv_and lit_some lit1_some ref_some
  Tree alts alts_some litAt_get)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName ref24_iff)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg09ControlFlow01 (r14 r15 r16 r18 r19 r21 r23 r24 r25 r26 r27 r28 r31 r33 r65 r86 r117 r118)

variable {S : Array Nat} {X : Ext}

/-! ## The alternatives of `RegularElement` exclude each other -/

/-- The alternative of `RegularElement` for the name `w` (sec-elements-syntax). -/
def Kind (w : List Nat) (a : Expr) : Prop :=
  (a = voidAlt ∧ isWord w voidWords = true) ∨ (a = rawAlt ∧ isWord w rawWords = true) ∨
    (a = areaAlt ∧ w = Pkg02Markup02.textarea) ∨
    (∃ f ∈ fams, a = famAlt f ∧ isWord w ((words f.1).getD []) = true) ∨
    (a = plainAlt ∧ Normal w ∧ closable w = false)

theorem kind_of {i Γ} {w : List Nat} (x : TagAt S i w) {a : Expr} (ha : a ∈ alts rule25) {p}
    (h : MatchT grammar S X a i Γ (some p)) : Kind w a := by
  obtain ⟨p1, p2, p3⟩ := p
  rw [regular_alts] at ha
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | ⟨f, hf, rfl⟩ | rfl
  · obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some h
    exact .inl ⟨rfl, (guard_ref (by rw [r26, void_rule.1]) void_rule.2.1 void_rule.2.2 h1 x).1⟩
  · obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some h
    exact .inr (.inl ⟨rfl, (guard_ref (by rw [r27, raw_rule.1]) raw_rule.2.1 raw_rule.2.2 h1 x).1⟩)
  · obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some h
    have hw := (guard_at (ls := [(Pkg02Markup02.textarea, false)]) rfl (by decide) h1 x).1
    exact .inr (.inr (.inl ⟨rfl, by simpa [isWord] using hw⟩))
  · obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some h
    obtain ⟨ps, f1, f2, -⟩ := fam_facts hf
    exact .inr (.inr (.inr (.inl ⟨f, hf, rfl, by rw [f1]; exact (guard_at f1 f2 h1 x).1⟩)))
  · obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some h
    obtain ⟨-, rfl, -⟩ := lit1_some h1
    obtain ⟨_, _, _, _, h3, -, -⟩ := inv_seq_some h2
    obtain ⟨r₁, h5, h6⟩ := inv_not h3
    cases r₁ with
    | some _ => cases h6
    | none => exact .inr (.inr (.inr (.inr ⟨rfl, excluded_none x h5⟩)))

/-- The names of the closable elements are in one alternative each, and are closable. -/
theorem fams_apart : (fams.all fun f => ((words f.1).getD []).all fun p => closable p.1 && !p.2 &&
    fams.all fun g => decide (f = g) || !isWord p.1 ((words g.1).getD [])) = true ∧
    rawWords.all (fun p => !isWord p.1 voidWords && p.1 != Pkg02Markup02.textarea) = true ∧
    isWord Pkg02Markup02.textarea voidWords = false := by decide +kernel

theorem fam_word {f : Expr × Nat × Nat} (hf : f ∈ fams) {w : List Nat} (hw : isWord w ((words f.1).getD []) = true) :
    closable w = true ∧ ∀ g ∈ fams, isWord w ((words g.1).getD []) = true → f = g := by
  have h := List.all_eq_true.mp fams_apart.1 f hf
  have hp : ((words f.1).getD []).all (fun l => !l.2) = true := List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true] at this; exact this.1.2
  have := List.all_eq_true.mp h _ ((isWord_plain hp).mp hw)
  simp only [Bool.and_eq_true] at this
  refine ⟨this.1.1, fun g hg hw' => ?_⟩
  have := List.all_eq_true.mp this.2 g hg
  simpa [hw'] using this

theorem kind_unique {w : List Nat} {a b : Expr} (ha : Kind w a) (hb : Kind w b) : a = b := by
  have hr : isWord w rawWords = true → isWord w voidWords = false ∧ w ≠ Pkg02Markup02.textarea := by
    intro h
    rw [isWord_plain (by decide +kernel)] at h
    simpa using List.all_eq_true.mp fams_apart.2.1 _ h
  have ht : w = Pkg02Markup02.textarea → isWord w voidWords = false := by rintro rfl; exact fams_apart.2.2
  rcases ha with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨f, hf, rfl, h1⟩ | ⟨rfl, h1, h1'⟩ <;>
    rcases hb with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨g, hg, rfl, h2⟩ | ⟨rfl, h2, h2'⟩
  all_goals first
    | rfl
    | (rw [(hr h2).1] at h1; cases h1)
    | (rw [(hr h1).1] at h2; cases h2)
    | (rw [ht h2] at h1; cases h1)
    | (rw [ht h1] at h2; cases h2)
    | exact absurd h1 (hr h2).2
    | exact absurd h2 (hr h1).2
    | (rw [(fam_normal hg h2).1] at h1; cases h1)
    | (rw [(fam_normal hf h1).1] at h2; cases h2)
    | (rw [(fam_normal hg h2).2.1] at h1; cases h1)
    | (rw [(fam_normal hf h1).2.1] at h2; cases h2)
    | exact absurd h1 (fam_normal hg h2).2.2
    | exact absurd h2 (fam_normal hf h1).2.2
    | (rw [h2.1] at h1; cases h1)
    | (rw [h1.1] at h2; cases h2)
    | (rw [h2.2.1] at h1; cases h1)
    | (rw [h1.2.1] at h2; cases h2)
    | exact absurd h1 h2.2.2
    | exact absurd h2 h1.2.2
    | (rw [(fam_word hf h1).2 g hg h2])
    | (rw [(fam_word hf h1).1] at h2'; cases h2')
    | (rw [(fam_word hg h2).1] at h1'; cases h1')

/-! ## Results that exist -/

theorem ref_total (hX : ExtSound External.mayBeEmpty S X) {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) {i : Nat}
    (hi : i ≤ S.size) (Γ : Env) : ∃ r, MatchT grammar S X (.ref n) i Γ r := by
  obtain ⟨r, h, -⟩ := Match.total grammar_wellFormed hX (rule_lt hb) hi Γ
  obtain ⟨r', h, -⟩ := h.toMatchT
  exact ⟨r', h⟩

theorem words_total {L : Expr} : ∀ {ls} (_ : words L = some ls) (a : Nat) (Γ : Env), ∃ r, MatchT grammar S X L a Γ r := by
  induction L with
  | lit cs ci => intro ls _ a Γ; exact ⟨_, .lit⟩
  | choice x y ihx ihy =>
    intro ls h a Γ
    unfold words at h
    split at h
    · rename_i h1 h2
      obtain ⟨r, hr⟩ := ihx h1 a Γ
      cases r with
      | some p => exact ⟨_, .choiceOk hr⟩
      | none => obtain ⟨r', hr'⟩ := ihy h2 a Γ; exact ⟨_, .choiceNext hr hr'⟩
    · cases h
  | _ => intro ls h; cases h

theorem some_of {α : Type} {r : Option α} (h : r.isSome = true) : ∃ p, r = some p := Option.isSome_iff_exists.mp h

theorem size_of {i d : Nat} (h : S[i]? = some d) : i < S.size := (Array.getElem?_eq_some_iff.mp h).1

/-- The lookahead of the alternative of an element for its name. -/
theorem word_total (hX : ExtSound External.mayBeEmpty S X) {L : Expr} {ls} (hL : words L = some ls) (hok : wordsOk ls = true)
    {i : Nat} {w : List Nat} (x : TagAt S i w) (hw : isWord w ls = true) (Γ : Env) :
    ∃ p, MatchT grammar S X (.seq L (.ref 23)) (i + 1) Γ (some p) := by
  obtain ⟨r, h⟩ := words_total (X := X) hL (i + 1) Γ
  have : ∃ r, MatchT grammar S X (.seq L (.ref 23)) (i + 1) Γ r := by
    cases r with
    | none => exact ⟨_, .seqFail h⟩
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      have hs : p1 ≤ S.size := by
        rcases words_match hL h with ⟨h, -⟩ | ⟨pre, l, post, -, h1, h2, -⟩
        · cases h
        · cases h1
          have := size_of x.lt
          rcases Nat.eq_zero_or_pos l.1.length with h0 | h0
          · omega
          · obtain ⟨d, hd, -⟩ := litAt_ci.mp h2 (l.1.length - 1) (by omega)
            have := size_of hd; omega
      obtain ⟨r, h'⟩ := ref_total hX r23 hs p2
      exact ⟨_, .seqOk h h'⟩
  obtain ⟨r, h⟩ := this
  obtain ⟨p, rfl⟩ := some_of (((word_guard hL hok h).1 w x.name x.chars x.stop).mpr hw)
  exact ⟨p, h⟩

theorem guard_some (hX : ExtSound External.mayBeEmpty S X) {L : Expr} {ls} (hL : words L = some ls) (hok : wordsOk ls = true)
    {i : Nat} {w : List Nat} (x : TagAt S i w) (hw : isWord w ls = true) (Γ : Env) :
    MatchT grammar S X (.and (tagGuard L)) i Γ (some (i, Γ, [])) := by
  obtain ⟨p, h⟩ := word_total hX hL hok x hw Γ
  exact .and (.seqOk (lit1_ok x.lt Γ) h)

theorem guardRef_some (hX : ExtSound External.mayBeEmpty S X) {k : Nat} {L : Expr} {ls}
    (hk : grammar.rules[k]? = some (.seq L (.ref 23))) (hL : words L = some ls) (hok : wordsOk ls = true)
    {i : Nat} {w : List Nat} (x : TagAt S i w) (hw : isWord w ls = true) (Γ : Env) :
    MatchT grammar S X (.and (.seq (.lit [60] false) (.ref k))) i Γ (some (i, Γ, [])) := by
  obtain ⟨p, h⟩ := word_total hX hL hok x hw Γ
  exact .and (.seqOk (lit1_ok x.lt Γ) (.ref hk h))

/-! ## What a regular element is, by its text -/

/-- The nonterminal of the content of an element with the name `w` (sec-elements-syntax). -/
def ContentOf (w : List Nat) (k : Nat) : Prop :=
  (∃ f ∈ fams, isWord w ((words f.1).getD []) = true ∧ k = f.2.1) ∨ (closable w = false ∧ k = NT.Fragment)

/-- **What follows the start tag of a regular element** with the name `w` that ends in front of `/>` or
    `>` at `m`, up to the end `j` of the element (sec-elements-syntax). -/
inductive Reads (S : Array Nat) (X : Ext) (w : List Nat) (m : Nat) : Nat → Prop
  | self : S[m]? = some 47 → S[m + 1]? = some 62 → Reads S X w m (m + 2)
  | void : isWord w voidWords = true → S[m]? = some 62 → Reads S X w m (m + 1)
  | raw {t} : isWord w rawWords = true → S[m]? = some 62 → m + 1 ≤ t → litAt S false (rawClose w) t = true →
      (∀ x, m + 1 ≤ x → x < t → litAt S false (rawClose w) x = false) → Reads S X w m (t + w.length + 3)
  | area {t j Γ Γ' us} : w = Pkg02Markup02.textarea → S[m]? = some 62 →
      MatchT grammar S X (.ref NT.RegularElementTextareaContent) (m + 1) Γ (some (t, Γ', us)) → AreaEndAt S t j →
      Reads S X w m j
  | content {k t j en Γ Γ' us} : Normal w → S[m]? = some 62 → ContentOf w k →
      MatchT grammar S X (.ref k) (m + 1) Γ (some (t, Γ', us)) → EndAt S w t j en → Reads S X w m j

theorem areaEnd_unique {t j j' : Nat} (h : AreaEndAt S t j) (h' : AreaEndAt S t j') : j = j' := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  have nw : WsAt S (t + 10) → S[t + 10]? ≠ some 62 := by
    rintro ⟨d, hd, hw⟩ h; rw [h] at hd; cases hd; exact gt_not_ws hw
  rcases h with ⟨h1, h2⟩ | ⟨h1, g, g1, g2, g3, g4⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', g', g1', g2', g3', g4'⟩
  · omega
  · exact absurd h1 (nw h1')
  · exact absurd h1' (nw h1)
  · rcases Nat.lt_trichotomy g g' with h | h | h
    · exact absurd g3 (g2' g g1 h)
    · omega
    · exact absurd g3' (g2 g' g1' h)

/-- `RegularElementMismatchedEnd` matches in front of an end tag with another name. -/
theorem mismatch_some (hX : ExtSound External.mayBeEmpty S X) {t : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) (Γ : Env)
    (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47) (h3 : endName S t ≠ w) :
    ∃ p, MatchT grammar S X (.ref 31) t ((0, w) :: Γ) (some p) ∧ p.1 = t := by
  obtain ⟨r, h⟩ := ref_total hX r31 (Nat.le_of_lt (size_of h1)) ((0, w) :: Γ)
  obtain ⟨g1, g2⟩ := mismatch_iff hw h
  obtain ⟨p, rfl⟩ := some_of (g1.mpr ⟨h1, h2, h3⟩)
  exact ⟨p, h, by rw [g2 p rfl]⟩

theorem noEnd (hX : ExtSound External.mayBeEmpty S X) {t : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) (Γ : Env)
    (ht : t ≤ S.size) (h : ∀ g, ¬ EndTagAt S t w g) : MatchT grammar S X (.ref 24) t ((0, w) :: Γ) none := by
  obtain ⟨r, hr⟩ := ref_total hX r24 ht ((0, w) :: Γ)
  cases r with
  | none => exact hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨g, h1, -⟩ := endTag_match hw hr
    exact absurd h1 (h g)

theorem endTag_some {t g : Nat} {w : List Nat} (h : EndTagAt S t w g) (Γ : Env) :
    ∃ p, MatchT grammar S X (.ref 24) t ((0, w) :: Γ) (some p) ∧ p.1 = g + 1 := by
  obtain ⟨r', h1, h2⟩ := ((ref24_iff (X := X) (Γ := Γ) h.chars).mpr ⟨rfl, g, h, rfl⟩).toMatchT
  cases r' with
  | none => cases h2
  | some p => obtain ⟨p1, p2, p3⟩ := p; cases h2; exact ⟨_, h1, rfl⟩

/-! ## The alternatives match -/

theorem lit2_ok {a b i : Nat} (h1 : S[i]? = some a) (h2 : S[i + 1]? = some b) (Δ : Env) :
    MatchT grammar S X (.lit [a, b] false) i Δ (some (i + 2, Δ, [])) := by
  have hm : MatchT grammar S X (.lit [a, b] false) i Δ _ := .lit
  have : litStep S [a, b] false i = some (i + 2) := by
    unfold litStep
    rw [ite_eq_left (Pkg09ControlFlow01.litAt_cons.mpr ⟨h1, Pkg09ControlFlow01.litAt_cons.mpr ⟨h2, rfl⟩⟩)]; rfl
  rw [this] at hm; exact hm

theorem lit2_no {a b i : Nat} (h1 : S[i]? ≠ some a) (Δ : Env) : MatchT grammar S X (.lit [a, b] false) i Δ none := by
  have hm : MatchT grammar S X (.lit [a, b] false) i Δ _ := .lit
  have : litStep S [a, b] false i = none := by
    unfold litStep
    rw [ite_eq_right fun h => h1 (Pkg09ControlFlow01.litAt_cons.mp h).1]
  rw [this] at hm; exact hm

theorem lit1_no {a i : Nat} (h1 : S[i]? ≠ some a) (Δ : Env) : MatchT grammar S X (.lit [a] false) i Δ none := by
  have hm : MatchT grammar S X (.lit [a] false) i Δ _ := .lit
  rw [Pkg02Markup02.lit1, ite_eq_right h1] at hm; exact hm

/-- A match with some environment and nodes that ends at `j`. -/
def Ends (S : Array Nat) (X : Ext) (e : Expr) (i : Nat) (Γ : Env) (j : Nat) : Prop :=
  ∃ Γ' ts, MatchT grammar S X e i Γ (some (j, Γ', ts))

theorem Ends.seq {a b : Expr} {i j k Γ Γ' ts} (h : MatchT grammar S X a i Γ (some (j, Γ', ts))) (h' : Ends S X b j Γ' k) :
    Ends S X (.seq a b) i Γ k := by
  obtain ⟨Δ, us, h'⟩ := h'; exact ⟨_, _, .seqOk h h'⟩

theorem selfOr_self {body : Expr} {m : Nat} (h1 : S[m]? = some 47) (h2 : S[m + 1]? = some 62) (Γ : Env) :
    Ends S X (selfOr body) m Γ (m + 2) := ⟨_, _, .choiceOk (lit2_ok h1 h2 Γ)⟩

theorem selfOr_body {body : Expr} {m j : Nat} {Γ : Env} (h1 : S[m]? = some 62) (h : Ends S X body (m + 1) Γ j) :
    Ends S X (selfOr body) m Γ j := by
  obtain ⟨Δ, us, h⟩ := h
  exact ⟨_, _, .choiceNext (lit2_no (by rw [h1]; simp) Γ) (.seqOk (lit1_ok h1 Γ) h)⟩

theorem opening_ends {tail : Expr} {i m j : Nat} {w : List Nat} {ts : Forest} (x : TagAt S i w)
    (hs : ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts))) {Γ : Env}
    (h : Ends S X tail m ((0, w) :: Γ) j) : Ends S X (opening tail) i Γ j := by
  obtain ⟨Δ, us, h⟩ := h
  obtain ⟨r', h1, h2⟩ := opening_of x hs h
  cases r' with
  | none => cases h2
  | some p => obtain ⟨p1, p2, p3⟩ := p; cases h2; exact ⟨_, _, h1⟩

theorem rawEnd_total (t : Nat) (w : List Nat) (Γ : Env) : ∃ r, MatchT grammar S X rawEnd t ((0, w) :: Γ) r := by
  have h1 : MatchT grammar S X (.lit [60, 47] false) t ((0, w) :: Γ) _ := .lit
  generalize ho : litStep S [60, 47] false t = o at h1
  cases o with
  | none => exact ⟨_, .seqFail h1⟩
  | some k =>
    have h2 : MatchT grammar S X (.backref 0) k ((0, w) :: Γ) _ := .backref
    generalize ho : backrefStep S ((0, w) :: Γ) 0 k = o at h2
    cases o with
    | none => exact ⟨_, .seqOk h1 (.seqFail h2)⟩
    | some k' => exact ⟨_, .seqOk h1 (.seqOk h2 .lit)⟩

/-- The text of a nested raw text element and its end tag. -/
theorem raw_ends {a t : Nat} {w : List Nat} (h1 : a ≤ t) (h2 : litAt S false (rawClose w) t = true)
    (h3 : ∀ x, a ≤ x → x < t → litAt S false (rawClose w) x = false) (Γ : Env) :
    Ends S X (.seq (.star (.seq (.not rawEnd) .any)) rawEnd) a ((0, w) :: Γ) (t + w.length + 3) := by
  obtain ⟨r, hr⟩ := rawEnd_total (S := S) (X := X) t w Γ
  obtain ⟨g1, g2⟩ := rawEnd_iff hr
  obtain ⟨⟨p1, p2, p3⟩, rfl⟩ := some_of (g1.mpr h2)
  have g3 := (g2 _ rfl).1
  simp only at g3
  subst g3
  have hlt : t < S.size := size_of (Pkg09ControlFlow01.litAt_cons.mp h2).1
  have star : ∀ n x, a ≤ x → x + n = t →
      ∃ ts, MatchT grammar S X (.star (.seq (.not rawEnd) .any)) x ((0, w) :: Γ) (some (t, (0, w) :: Γ, ts)) := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      obtain rfl : x = t := hx
      exact ⟨_, .starDone (.seqFail (.not hr))⟩
    | succ n ih =>
      intro x hx1 hx2
      obtain ⟨r, hr⟩ := rawEnd_total (S := S) (X := X) x w Γ
      have hn : r = none := by
        cases r with
        | none => rfl
        | some p => have := (rawEnd_iff hr).1.mp rfl; rw [h3 x hx1 (by omega)] at this; cases this
      subst hn
      have ha : MatchT grammar S X .any x ((0, w) :: Γ) (some (x + 1, (0, w) :: Γ, [])) := by
        have hm : MatchT grammar S X .any x ((0, w) :: Γ) _ := .any
        have : anyStep S x = some (x + 1) := by unfold anyStep; rw [ite_eq_left (by omega)]
        rw [this] at hm; exact hm
      obtain ⟨ts, h⟩ := ih (x + 1) (by omega) (by omega)
      exact ⟨_, .starStep (.seqOk (.not hr) ha) h⟩
  obtain ⟨ts, h⟩ := star (t - a) a (Nat.le_refl _) (by omega)
  exact ⟨_, _, .seqOk h hr⟩

theorem Reads.lt {w : List Nat} {m j : Nat} (h : Reads S X w m j) : m < S.size := by
  cases h with
  | self h => exact size_of h
  | void _ h => exact size_of h
  | raw _ h => exact size_of h
  | area _ h => exact size_of h
  | content _ h => exact size_of h

/-- The start tag at `i` is one of a regular element (sec-element-classification): it does not begin like
    a comment or a `<svelte:...>` element, and its name is not one of a component. -/
structure RegularTag (S : Array Nat) (X : Ext) (i : Nat) : Prop where
  comment : litAt S false [33, 45, 45] (i + 1) = false
  special : litAt S false [115, 118, 101, 108, 116, 101, 58] (i + 1) = false
  component : ∀ Γ, MatchT grammar S X (.ref NT.RegularElementComponentName) (i + 1) Γ none

theorem lit_no {cs : List Nat} {i : Nat} (h : litAt S false cs i = false) (Δ : Env) : MatchT grammar S X (.lit cs false) i Δ none := by
  have hm : MatchT grammar S X (.lit cs false) i Δ _ := .lit
  have : litStep S cs false i = none := by unfold litStep; rw [h]; rfl
  rw [this] at hm; exact hm

theorem ownWords_split : ownWords.all (fun p => p.1 == Pkg02Markup02.textarea || fams.any fun f => isWord p.1 ((words f.1).getD [])) = true ∧
    ownWords.all (fun p => !p.2) = true := by decide +kernel

theorem word_none (hX : ExtSound External.mayBeEmpty S X) {k : Nat} {L : Expr} {ls} (hk : grammar.rules[k]? = some (.seq L (.ref 23)))
    (hL : words L = some ls) (hok : wordsOk ls = true) {i : Nat} {w : List Nat} (x : TagAt S i w) (hw : isWord w ls = false)
    (Γ : Env) : MatchT grammar S X (.ref k) (i + 1) Γ none := by
  obtain ⟨r, h⟩ := ref_total hX hk (size_of x.lt) Γ
  obtain ⟨b, r', hb, hm, rfl⟩ := inv_ref h
  rw [hk] at hb; cases hb
  cases r' with
  | none => exact h
  | some p => have := ((word_guard hL hok hm).1 w x.name x.chars x.stop).mp rfl; rw [hw] at this; cases this

theorem not_excluded (hX : ExtSound External.mayBeEmpty S X) {i : Nat} {w : List Nat} (x : TagAt S i w) (hr : RegularTag S X i)
    (h1 : isWord w voidWords = false) (h2 : isWord w rawWords = false) (h3 : isWord w ownWords = false) (Γ : Env) :
    MatchT grammar S X (.ref 28) (i + 1) Γ none := by
  have hown : MatchT grammar S X (.seq ownLits (.ref 23)) (i + 1) Γ none := by
    obtain ⟨r, h⟩ := words_total (X := X) excluded_rule.2.1 (i + 1) Γ
    cases r with
    | none => exact .seqFail h
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      have hs : p1 ≤ S.size := by
        rcases words_match excluded_rule.2.1 h with ⟨h, -⟩ | ⟨pre, l, post, -, h1, h2, -⟩
        · cases h
        · cases h1
          have := size_of x.lt
          rcases Nat.eq_zero_or_pos l.1.length with h0 | h0
          · omega
          · obtain ⟨d, hd, -⟩ := litAt_ci.mp h2 (l.1.length - 1) (by omega)
            have := size_of hd; omega
      obtain ⟨r, h'⟩ := ref_total hX r23 hs p2
      have hm := MatchT.seqOk h h'
      cases r with
      | none => exact hm
      | some q =>
        have := ((word_guard excluded_rule.2.1 excluded_rule.2.2 hm).1 w x.name x.chars x.stop).mp rfl
        rw [h3] at this; cases this
  exact .ref (r := none) (by rw [r28, excluded_rule.1]) (.choiceNext (lit_no hr.comment Γ) (.choiceNext (lit_no hr.special Γ)
    (.choiceNext (hr.component Γ) (.choiceNext (word_none hX (by rw [r26, void_rule.1]) void_rule.2.1 void_rule.2.2 x h1 Γ)
      (.choiceNext (word_none hX (by rw [r27, raw_rule.1]) raw_rule.2.1 raw_rule.2.2 x h2 Γ) hown)))))

/-- The alternative of `RegularElement` that reads an element. -/
theorem alternative (hX : ExtSound External.mayBeEmpty S X) {i m j : Nat} {w : List Nat} {ts : Forest} (x : TagAt S i w)
    (hs : ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts))) (h : Reads S X w m j)
    (hr : RegularTag S X i) (Γ : Env) :
    ∃ a ∈ alts rule25, Ends S X a i Γ j := by
  rw [regular_alts]
  have void : isWord w voidWords = true → Ends S X (.seq (.opt (.lit [47] false)) (.lit [62] false)) m ((0, w) :: Γ) j →
      ∃ a ∈ voidAlt :: rawAlt :: areaAlt :: (fams.map famAlt ++ [plainAlt]), Ends S X a i Γ j := fun hv hb =>
    ⟨voidAlt, by simp, .seq (guardRef_some hX (by rw [r26, void_rule.1]) void_rule.2.1 void_rule.2.2 x hv Γ) (opening_ends x hs hb)⟩
  have raw : isWord w rawWords = true → Ends S X (selfOr (.seq (.star (.seq (.not rawEnd) .any)) rawEnd)) m ((0, w) :: Γ) j →
      ∃ a ∈ voidAlt :: rawAlt :: areaAlt :: (fams.map famAlt ++ [plainAlt]), Ends S X a i Γ j := fun hv hb =>
    ⟨rawAlt, by simp, .seq (guardRef_some hX (by rw [r27, raw_rule.1]) raw_rule.2.1 raw_rule.2.2 x hv Γ) (opening_ends x hs hb)⟩
  have area : w = Pkg02Markup02.textarea → Ends S X (selfOr (.seq (.ref 32) (.ref 33))) m ((0, w) :: Γ) j →
      ∃ a ∈ voidAlt :: rawAlt :: areaAlt :: (fams.map famAlt ++ [plainAlt]), Ends S X a i Γ j := fun hv hb =>
    ⟨areaAlt, by simp, .seq (guard_some hX (ls := [(Pkg02Markup02.textarea, false)]) rfl (by decide) x (by rw [hv]; decide) Γ)
      (opening_ends x hs hb)⟩
  have fam : ∀ f ∈ fams, isWord w ((words f.1).getD []) = true → Ends S X (selfOr (.seq (.ref f.2.1)
      (.choice (.ref 24) (.choice (.and (.ref f.2.2)) (.ref 31))))) m ((0, w) :: Γ) j →
      ∃ a ∈ voidAlt :: rawAlt :: areaAlt :: (fams.map famAlt ++ [plainAlt]), Ends S X a i Γ j := fun f hf hv hb => by
    obtain ⟨ps, f1, f2, -⟩ := fam_facts hf
    rw [f1] at hv
    exact ⟨famAlt f, by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl (List.mem_map.mpr ⟨f, hf, rfl⟩)))),
      .seq (guard_some hX f1 f2 x hv Γ) (opening_ends x hs hb)⟩
  have plain : isWord w voidWords = false → isWord w rawWords = false → isWord w ownWords = false →
      Ends S X (selfOr (.seq (.ref 15) plainEnd)) m ((0, w) :: Γ) j →
      ∃ a ∈ voidAlt :: rawAlt :: areaAlt :: (fams.map famAlt ++ [plainAlt]), Ends S X a i Γ j := fun h1 h2 h3 hb => by
    obtain ⟨us, hn⟩ := name_of (X := X) x Γ
    exact ⟨plainAlt, by simp, .seq (lit1_ok x.lt Γ) (.seq (.not (not_excluded hX x hr h1 h2 h3 Γ)) (.seq hn (.seq (hs _) hb)))⟩
  have own : isWord w ownWords = true → w = Pkg02Markup02.textarea ∨ ∃ f ∈ fams, isWord w ((words f.1).getD []) = true := by
    intro h
    have := List.all_eq_true.mp ownWords_split.1 _ ((isWord_plain ownWords_split.2).mp h)
    simpa using this
  have hchars : ∀ d ∈ w, isNameEnd d = false := x.chars
  cases h with
  | self h1 h2 =>
    cases hv : isWord w voidWords with
    | true => exact void hv ⟨_, _, .seqOk (.optOk (lit1_ok h1 _)) (lit1_ok h2 _)⟩
    | false =>
    cases hw : isWord w rawWords with
    | true => exact raw hw (selfOr_self h1 h2 _)
    | false =>
    cases ho : isWord w ownWords with
    | true =>
      rcases own ho with h | ⟨f, hf, h⟩
      · exact area h (selfOr_self h1 h2 _)
      · exact fam f hf h (selfOr_self h1 h2 _)
    | false => exact plain hv hw ho (selfOr_self h1 h2 _)
  | void h1 h2 => exact void h1 ⟨_, _, .seqOk (.optNone (lit1_no (by rw [h2]; simp) _)) (lit1_ok h2 _)⟩
  | raw h1 h2 h3 h4 h5 => exact raw h1 (selfOr_body h2 (raw_ends h3 h4 h5 Γ))
  | @area t _ Γ₁ Γ₂ us h1 h2 h3 h4 =>
    refine area h1 (selfOr_body h2 ?_)
    refine .seq (ref_env (by decide) h3 _) ?_
    obtain ⟨r, h⟩ := ref_total hX r33 (Nat.le_of_lt (size_of (Pkg09ControlFlow01.litAt_cons.mp h4.1).1)) ((0, w) :: Γ)
    obtain ⟨g1, g2⟩ := areaEnd_iff h
    obtain ⟨⟨p1, p2, p3⟩, rfl⟩ := some_of (g1.mpr ⟨_, h4⟩)
    rw [areaEnd_unique h4 (g2 _ rfl)]
    exact ⟨_, _, h⟩
  | @content k t _ en Γ₁ Γ₂ us h1 h2 h3 h4 h5 =>
    have sl : S[t + 1]? = some 47 → ∀ c, ¬ TagAt S t c := fun h c y => y.second h
    rcases h3 with ⟨f, hf, hw, rfl⟩ | ⟨hw, rfl⟩
    · refine fam f hf hw (selfOr_body h2 ?_)
      have hlt := List.all_eq_true.mp (show fams.all (fun f => f.2.1 != 24 && f.2.1 != 31) = true by decide) f hf
      simp only [Bool.and_eq_true, bne_iff_ne] at hlt
      refine .seq (ref_env hlt h4 _) ?_
      obtain ⟨ps, f1, f2, -⟩ := fam_facts hf
      have hrule : ∃ b, grammar.rules[f.2.2]? = some b := by
        have hk := List.all_eq_true.mp fams_ok f hf
        unfold famOk at hk
        split at hk
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact ⟨_, hk.1.1.1.1.2⟩
        · cases hk
      obtain ⟨b, hb⟩ := hrule
      cases h5 with
      | endTag h5 => obtain ⟨⟨p1, p2, p3⟩, h6, rfl⟩ := endTag_some (X := X) h5 Γ; exact ⟨_, _, .choiceOk h6⟩
      | otherEndTag h6 h7 h8 =>
        obtain ⟨⟨p1, p2, p3⟩, h9, rfl⟩ := mismatch_some hX hchars Γ h6 h7 h8
        obtain ⟨r, h10⟩ := ref_total hX hb (Nat.le_of_lt (size_of h6)) ((0, w) :: Γ)
        cases r with
        | some p => obtain ⟨c, y, -⟩ := (closedBy_iff hf hw h10).mp rfl; exact absurd y (sl h7 c)
        | none =>
          exact ⟨_, _, .choiceNext (noEnd hX hchars Γ (Nat.le_of_lt (size_of h6)) fun g hg => h8 hg.endName)
            (.choiceNext (.and h10) h9)⟩
      | @startTag c h6 h7 =>
        obtain ⟨r, h10⟩ := ref_total hX hb (Nat.le_of_lt (size_of h6.lt)) ((0, w) :: Γ)
        obtain ⟨p, rfl⟩ := some_of ((closedBy_iff hf hw h10).mpr ⟨c, h6, h7⟩)
        exact ⟨_, _, .choiceNext (noEnd hX hchars Γ (Nat.le_of_lt (size_of h6.lt)) fun g hg => h6.second hg.slash)
          (.choiceOk (.and h10))⟩
    · have ho : isWord w ownWords = false := by
        cases ho : isWord w ownWords with
        | false => rfl
        | true =>
          rcases own ho with h | ⟨f, hf, h⟩
          · exact absurd h h1.2.2
          · rw [(fam_word hf h).1] at hw; cases hw
      refine plain h1.1 h1.2.1 ho (selfOr_body h2 ?_)
      refine .seq (ref_env (by decide) h4 _) ?_
      cases h5 with
      | endTag h5 => obtain ⟨⟨p1, p2, p3⟩, h6, rfl⟩ := endTag_some (X := X) h5 Γ; exact ⟨_, _, .choiceOk h6⟩
      | otherEndTag h6 h7 h8 =>
        obtain ⟨⟨p1, p2, p3⟩, h9, rfl⟩ := mismatch_some hX hchars Γ h6 h7 h8
        exact ⟨_, _, .choiceNext (noEnd hX hchars Γ (Nat.le_of_lt (size_of h6)) fun g hg => h8 hg.endName) h9⟩
      | startTag _ h => rw [closes_closable h] at hw; cases hw

/-- A choice of nonterminals of which one matches, and no other can. -/
theorem choice_ends (hX : ExtSound External.mayBeEmpty S X) {n k : Nat} {e : Expr} {ks : List Nat} (hb : grammar.rules[n]? = some e)
    (hk : refsOf e = some ks) (hin : k ∈ ks) {i j : Nat} (hi : i ≤ S.size) (h : ∀ Γ, Ends S X (.ref k) i Γ j)
    (hno : ∀ k' ∈ ks, k' ≠ k → ∀ j' us, Tree (Matched S X) (.node k' i j' us) → False) (hv : k ≠ NT.EndTag ∧ k ≠ NT.RegularElementMismatchedEnd)
    (Γ : Env) : Ends S X (.ref n) i Γ j := by
  obtain ⟨r, hr⟩ := ref_total hX hb hi Γ
  obtain ⟨b, r', hb', hm, hr'⟩ := inv_ref hr
  rw [hb] at hb'; cases hb'
  cases r' with
  | none =>
    exfalso
    -- the alternative `k` matches
    have : ∀ {e : Expr} {ks}, refsOf e = some ks → k ∈ ks → MatchT grammar S X e i Γ none → MatchT grammar S X (.ref k) i Γ none := by
      intro e
      induction e with
      | ref m => intro ks h1 h2 h3; unfold refsOf at h1; split at h1 <;> cases h1; cases List.mem_singleton.mp h2; exact h3
      | choice a b _ ih =>
        intro ks h1 h2 h3
        cases a with
        | ref m =>
          unfold refsOf at h1
          split at h1
          · cases h1
          · obtain ⟨ks', h4, rfl⟩ := Option.map_eq_some_iff.mp h1
            rcases inv_choice h3 with ⟨_, _, h⟩ | ⟨h5, h6⟩
            · cases h
            · rcases List.mem_cons.mp h2 with rfl | h2
              · exact h5
              · exact ih h4 h2 h6
        | _ => cases h1
      | _ => intro ks h1; cases h1
    obtain ⟨_, _, h'⟩ := h Γ
    cases (this hk hin hm).det h'
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨k', us, hk', rfl⟩ := refs_some (C := ⟨S, false, [], fun _ => []⟩) hk hm
    have ht := matched_tree hm _ (List.mem_singleton.mpr rfl)
    by_cases hkk : k' = k
    · subst hkk
      cases ht with
      | node hq _ =>
      obtain ⟨b', Δ, Δ', hb'', hx⟩ := hq
      obtain ⟨Γ₁, ts, h'⟩ := h Γ
      have h1 := congrArg (Option.map (·.1)) ((ref_env hv (MatchT.ref hb'' hx) Γ).det h')
      simp only [Option.map_some, Option.some.injEq] at h1
      subst h1
      rw [hr'] at hr
      exact ⟨_, _, hr⟩
    · exact (hno k' hk' hkk _ _ ht).elim

theorem regular_ends (hX : ExtSound External.mayBeEmpty S X) {i m j : Nat} {w : List Nat} {ts : Forest} (x : TagAt S i w)
    (hs : ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts))) (h : Reads S X w m j)
    (hr : RegularTag S X i) (Γ : Env) : Ends S X (.ref NT.RegularElement) i Γ j := by
  obtain ⟨a, ha, Γ₁, us, h1⟩ := alternative hX x hs h hr Γ
  obtain ⟨r, h2⟩ := ref_total hX r25 (Nat.le_of_lt (size_of x.lt)) Γ
  obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref h2
  rw [r25] at hb; cases hb
  cases r' with
  | none => cases (alts_none hm a ha).det h1
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨a', ha', h3⟩ := alts_some hm
    cases kind_unique (kind_of x ha' h3) (kind_of x ha h1)
    cases h3.det h1
    rw [hr'] at h2
    exact ⟨_, _, h2⟩

/-- The special elements begin with `<svelte:`. -/
def svelteRule (n : Nat) : Bool := match grammar.rules[n]? with
  | some (.seq (.and (.seq (.lit w false) _)) _) => w.take 8 == [60, 115, 118, 101, 108, 116, 101, 58]
  | _ => false

theorem svelte_rules : ([119, 120, 121, 122, 123, 124, 127, 128, 129, 125].all svelteRule) = true := by decide +kernel

/-- **Which source text is a regular element** (sec-elements-syntax, markup.element.syntax): wherever a
    node is read, a start tag of a regular element with the name `w`, up to `/>` or `>` at `m`, and what
    `Reads` describes after it are a node, which ends at `j`. In particular
    - an end tag with white space in front of its `>` ends the element (markup.element.end-tag-whitespace),
    - a void element ends with `>` or `/>` (markup.void.no-content),
    - and the content of a closable element ends in front of a start tag that closes it or an end tag of
      another element (html.autoclose.start-tag, html.autoclose.end-tag). -/
theorem element_accepted (hX : ExtSound External.mayBeEmpty S X) {i m j : Nat} {w : List Nat} {ts : Forest} (x : TagAt S i w)
    (hs : ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts))) (h : Reads S X w m j)
    (hr : RegularTag S X i) (Γ : Env) : ∃ us, MatchT grammar S X (.ref NT.Node) i Γ (some (j, Γ, us)) := by
  have hi := Nat.le_of_lt (size_of x.lt)
  have sv : ∀ {cs : List Nat}, cs.take 8 = [60, 115, 118, 101, 108, 116, 101, 58] → litAt S false cs i = true → False := by
    intro cs hc hl
    rw [← List.take_append_drop 8 cs, litAt_append, hc] at hl
    have := (Pkg09ControlFlow01.litAt_cons.mp hl.1).2
    rw [hr.special] at this; cases this
  have h21 : ∀ Γ, Ends S X (.ref NT.Element) i Γ j := by
    refine choice_ends hX (show grammar.rules[NT.Element]? = some rule21 from r21) node_refs.2.1 (k := 25) (by simp) hi
      (regular_ends hX x hs h hr) ?_ (by decide)
    intro k hk hne j' us ht
    cases ht with
    | node hm hc =>
    obtain ⟨e, Δ, Δ', hb, hx⟩ := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rw [r14] at hb; cases hb
      obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hx
      exact sv rfl (lit_some h1).1
    · rw [r118] at hb; cases hb
      have hsr := special_rules
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
      obtain ⟨n, vs, hn, rfl⟩ := refs_some (C := ⟨S, false, [], fun _ => []⟩) hsr.2 hx
      have hq := hc _ (List.mem_singleton.mpr rfl)
      cases hq with
      | node hq _ =>
      obtain ⟨e, Δ, Δ', hb, hx⟩ := hq
      have hr := List.all_eq_true.mp svelte_rules n hn
      unfold svelteRule at hr
      rw [hb] at hr
      split at hr
      · rename_i heq
        cases heq
        obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hx
        obtain ⟨r₁, h2, h3⟩ := inv_and h1
        cases r₁ with
        | none => cases h3
        | some p =>
          obtain ⟨p1, p2, p3⟩ := p
          obtain ⟨_, _, _, _, h4, -, -⟩ := inv_seq_some h2
          exact sv (beq_iff_eq.mp hr) (lit_some h4).1
      · cases hr
    · rw [r117] at hb; cases hb
      obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hx
      obtain ⟨-, rfl, rfl⟩ := lit1_some h1
      obtain ⟨_, _, _, _, h3, -, -⟩ := inv_seq_some h2
      obtain ⟨r₁, h4, h5⟩ := inv_and h3
      cases r₁ with
      | none => cases h5
      | some p => cases (hr.component _).det h4
    · exact hne rfl
  have braces : ∀ {n : Nat} {e : Expr} {ks : List Nat}, grammar.rules[n]? = some e → refsOf e = some ks →
      (ks.all fun k => (blockAlts ++ specialTagAlts).contains (.nt k)) = true → ∀ {j us}, Matched S X n i j us →
      (∀ c ∈ us, Tree (Matched S X) c) → False := by
    intro n e ks hb hk hall j us hm hc
    obtain ⟨e', Δ, Δ', hb', hx⟩ := hm
    rw [hb] at hb'; cases hb'
    obtain ⟨k, vs, hk', rfl⟩ := refs_some (C := ⟨S, false, [], fun _ => []⟩) hk hx
    have hq := hc _ (List.mem_singleton.mpr rfl)
    cases hq with
    | node hq _ =>
    have h1 : S[i]? = some 123 := brace_start (C := ⟨S, false, [], fun _ => []⟩) (List.all_eq_true.mp hall k hk') hq
    rw [x.lt] at h1; cases h1
  have h16 : Ends S X (.ref NT.Node) i Γ j := by
    refine choice_ends hX (show grammar.rules[NT.Node]? = some rule16 from r16) node_refs.1 (k := 21) (by simp) hi h21 ?_ (by decide) Γ
    intro k hk hne j' us ht
    cases ht with
    | node hm hc =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (text_start (C := ⟨S, false, [], fun _ => []⟩) hm).1 x.lt
    · have h1 := (Pkg09ControlFlow01.litAt_cons.mp (comment_start (C := ⟨S, false, [], fun _ => []⟩) hm)).2
      have h1 : litAt S false [33, 45, 45] (i + 1) = true := h1
      rw [hr.comment] at h1; cases h1
    · exact hne rfl
    · exact braces r65 node_refs.2.2.1 (by decide) hm hc
    · exact braces r86 node_refs.2.2.2 (by decide) hm hc
    · have h1 := expression_start (C := ⟨S, false, [], fun _ => []⟩) hm
      have h1 : S[i]? = some 123 := h1
      rw [x.lt] at h1; cases h1
  obtain ⟨Γ', us, h⟩ := h16
  cases env_ref h
  exact ⟨us, h⟩

end SvelteSyntax.Pkg02Markup03
