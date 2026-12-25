/-
  Annex D.4 (SvelteSyntax), work package 02-markup-04: the classification of elements
  (sec-elements-syntax, sec-element-classification).

  `IsComponentName` states the two forms of the name of a component on its code points, with the Unicode
  properties of the clause as parameters. `componentName_iff` proves that `RegularElementComponentName`
  matches exactly these names, and `element_text` that every element of a component, at any depth, is what
  its tag name says and has the attributes of the text of its start tag: markup.classify.component-capitalized,
  markup.classify.component-dotted, markup.classify.custom-element and markup.classify.regular. See
  spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg02Markup04Items
import SvelteSyntax.Pkg02Markup03Lists
import SvelteSyntax.Pkg02Markup03Accept
import SvelteSyntax.Pkg10TemplateTags01

namespace SvelteSyntax.Pkg02Markup04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop Letters Begin begin_of name_of_run ref23_stop ref23_of_stop)
open SvelteSyntax.Pkg09ControlFlow01 (r14 r16 r17 r18 r19 r21 r22 r25 r29 r30 r44 r65 r86 r117 r118 r126 lit_append litAt_cons)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run litAt_one)
open SvelteSyntax.Pkg02Markup02 (Occurs Mode Tree fragmentsOf inv_seq_some)
open SvelteSyntax.Pkg02Markup03 hiding matchT_none
open SvelteSyntax.Pkg00Front01 (WsRun)
open SvelteSyntax.Errors (isAsciiLetter)

variable {S : Array Nat} {X : Ext} {C : Ctx} {root : PNode}

/-! ## The names of components -/

/-- The Unicode properties that the name of a component depends on (sec-external-unicode): general category
    Lu, `ID_Start` and `ID_Continue`. -/
structure Props where
  upper : Nat → Bool
  start : Nat → Bool
  part : Nat → Bool

/-- What the Unicode standard says about the properties and the ASCII code points, and that no white space
    code point has one of them. -/
structure Props.Ok (P : Props) : Prop where
  upper : ∀ c, P.upper c = true → isNameEnd c = false ∧ (c < 128 → 65 ≤ c ∧ c ≤ 90)
  start : ∀ c, P.start c = true → isNameEnd c = false ∧ (c < 128 → isAsciiLetter c = true)
  part : ∀ c, P.part c = true → isNameEnd c = false ∧ (c < 128 → isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95)

/-- The external nonterminals of one code point answer with these properties of the code point of the source
    text (sec-external-unicode). -/
structure Unicode (P : Props) (S : Array Nat) (X : Ext) : Prop where
  upper : ∀ q, X .unicodeUppercaseLetter q = if (S[q]?.map P.upper).getD false then some (q + 1) else none
  start : ∀ q, X .unicodeIDStart q = if (S[q]?.map P.start).getD false then some (q + 1) else none
  part : ∀ q, X .unicodeIDContinue q = if (S[q]?.map P.part).getD false then some (q + 1) else none

/-- An identifier code point after the first: `ID_Continue`, `$`, U+200C or U+200D (sec-names). -/
def Props.char (P : Props) (c : Nat) : Prop := P.part c = true ∨ c = 36 ∨ c = 8204 ∨ c = 8205

/-- The rest of a dotted name: `.` and an identifier part, one or more times (or nothing). -/
inductive Tails (P : Props) : List Nat → Prop
  | nil : Tails P []
  | cons {cs rest} : cs ≠ [] → (∀ c ∈ cs, P.char c) → Tails P rest → Tails P (46 :: (cs ++ rest))

/-- **The names of components** (sec-element-classification). -/
inductive IsComponentName (P : Props) : List Nat → Prop
  /-- markup.classify.component-capitalized: an uppercase letter, and then only identifier code points and
      `.` -/
  | capitalized {c cs} : P.upper c = true → (∀ d ∈ cs, P.char d ∨ d = 46) → IsComponentName P (c :: cs)
  /-- markup.classify.component-dotted: identifiers separated by `.`, at least two -/
  | dotted {c cs rest} : P.start c = true → (∀ d ∈ cs, P.char d) → rest ≠ [] → Tails P rest →
      IsComponentName P (c :: (cs ++ rest))

theorem prop_some {f : Nat → Bool} {q e : Nat} {o : Option Nat} (h : (if (o.map f).getD false then some (q + 1) else none) = some e) :
    e = q + 1 ∧ ∃ c, o = some c ∧ f c = true := by
  split at h
  · rename_i hf
    cases h
    cases o with
    | none => cases hf
    | some c => exact ⟨rfl, c, rfl, hf⟩
  · cases h

theorem Unicode.letters {P : Props} (hU : Unicode P S X) (hP : P.Ok) : Letters S X where
  upper q e h := by
    rw [hU.upper] at h
    obtain ⟨h1, c, h2, h3⟩ := prop_some h
    exact ⟨h1, c, h2, hP.upper c h3⟩
  start q e h := by
    rw [hU.start] at h
    obtain ⟨h1, c, h2, h3⟩ := prop_some h
    exact ⟨h1, c, h2, hP.start c h3⟩
  part q e h := by
    rw [hU.part] at h
    obtain ⟨h1, c, h2, h3⟩ := prop_some h
    exact ⟨h1, c, h2, hP.part c h3⟩

/-- A code point of an identifier is none that ends a name, and not `.`. -/
theorem char_ok {P : Props} (hP : P.Ok) {c : Nat} (h : P.char c) : isNameEnd c = false ∧ c ≠ 46 ∧ c ≠ 58 := by
  rcases h with h | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := hP.part c h
    refine ⟨h1, ?_, ?_⟩ <;> rintro rfl <;> exact absurd (h2 (by decide)) (by decide)
  · decide
  · decide
  · decide

/-! ### One code point at a time -/

/-- `e` reads one code point, where `Q` holds of it. -/
def Reads (S : Array Nat) (X : Ext) (e : Expr) (Q : Nat → Prop) : Prop :=
  ∀ k Γ, ((∃ c, S[k]? = some c ∧ Q c) → Match grammar S X e k Γ (some (k + 1, Γ))) ∧
    ((¬ ∃ c, S[k]? = some c ∧ Q c) → Match grammar S X e k Γ none)

theorem run_exists (Q : Nat → Prop) (S : Array Nat) (i : Nat) : ∃ j, Run Q S i j := by
  by_cases h : ∃ c, S[i]? = some c ∧ Q c
  · have hi : i < S.size := (Array.getElem?_eq_some_iff.mp h.choose_spec.1).1
    obtain ⟨j, h1, h2, h3⟩ := run_exists Q S (i + 1)
    refine ⟨j, by omega, fun k h4 h5 => ?_, h3⟩
    by_cases hk : k = i
    · subst hk; exact h
    · exact h2 k (by omega) h5
  · exact ⟨i, Nat.le_refl _, fun k h1 h2 => by omega, h⟩
termination_by S.size - i

theorem reads_star {e : Expr} {Q : Nat → Prop} (he : Reads S X e Q) {i j : Nat} (h : Run Q S i j) (Γ : Env) :
    Match grammar S X (.star e) i Γ (some (j, Γ)) := by
  obtain ⟨n, hn⟩ : ∃ n, j = i + n := ⟨j - i, by have := h.1; omega⟩
  subst hn
  induction n generalizing i with
  | zero => exact .starDone ((he i Γ).2 h.2.2)
  | succ n ih =>
    have h1 := h.2.1 i (Nat.le_refl _) (by omega)
    refine .starStep ((he i Γ).1 h1) ?_
    rw [show i + (n + 1) = i + 1 + n by omega] at h ⊢
    exact ih ⟨by omega, fun k h3 h4 => h.2.1 k (by omega) h4, h.2.2⟩

theorem reads_star_inv {e : Expr} {Q : Nat → Prop} (he : Reads S X e Q) {i j : Nat} {Γ Γ' : Env}
    (h : Match grammar S X (.star e) i Γ (some (j, Γ'))) : Run Q S i j ∧ Γ' = Γ := by
  obtain ⟨k, hk⟩ := run_exists Q S i
  cases (reads_star he hk Γ).det h
  exact ⟨hk, rfl⟩

theorem reads_plus {e : Expr} {Q : Nat → Prop} (he : Reads S X e Q) {i j : Nat} (h : Run Q S i j) (hij : i < j) (Γ : Env) :
    Match grammar S X (.plus e) i Γ (some (j, Γ)) :=
  .plus (.seqOk ((he i Γ).1 (h.2.1 i (Nat.le_refl _) hij))
    (reads_star he ⟨by omega, fun k h1 h2 => h.2.1 k (by omega) h2, h.2.2⟩ Γ))

theorem reads_plus_inv {e : Expr} {Q : Nat → Prop} (he : Reads S X e Q) {i j : Nat} {Γ Γ' : Env}
    (h : Match grammar S X (.plus e) i Γ (some (j, Γ'))) : i < j ∧ Run Q S i j ∧ Γ' = Γ := by
  obtain ⟨k, hk⟩ := run_exists Q S i
  by_cases hik : i < k
  · cases (reads_plus he hk hik Γ).det h; exact ⟨hik, hk, rfl⟩
  · have : i = k := by have := hk.1; omega
    subst this
    cases (Match.plus (.seqFail ((he i Γ).2 hk.2.2))).det h

/-- The code points of a run, as a list. -/
theorem run_text {Q : Nat → Prop} {i : Nat} : ∀ {j : Nat}, i ≤ j → (∀ k, i ≤ k → k < j → ∃ c, S[k]? = some c ∧ Q c) →
    ∃ cs, litAt S false cs i = true ∧ j = i + cs.length ∧ ∀ c ∈ cs, Q c := by
  intro j hij h
  obtain ⟨n, rfl⟩ : ∃ n, j = i + n := ⟨j - i, by omega⟩
  clear hij
  induction n generalizing i with
  | zero => exact ⟨[], rfl, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hq⟩ := h i (Nat.le_refl _) (by omega)
    obtain ⟨cs, h1, h2, h3⟩ := ih (i := i + 1) fun k h4 h5 => h k (by omega) (by omega)
    refine ⟨c :: cs, litAt_cons.mpr ⟨hc, h1⟩, by simp only [List.length_cons]; omega, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hq
    · exact h3 d hd

theorem text_run {Q : Nat → Prop} {i : Nat} {cs : List Nat} (h : litAt S false cs i = true) (hq : ∀ c ∈ cs, Q c) :
    ∀ k, i ≤ k → k < i + cs.length → ∃ c, S[k]? = some c ∧ Q c := by
  intro k h1 h2
  have := Pkg02Markup02.litAt_get.mp h (k - i) (by omega)
  rw [show i + (k - i) = k by omega, List.getElem?_eq_getElem (by omega)] at this
  exact ⟨_, this, hq _ (List.getElem_mem _)⟩

theorem ext_reads {x : External} {f : Nat → Bool} (h : ∀ q, X x q = if (S[q]?.map f).getD false then some (q + 1) else none) :
    Reads S X (.ext x) (fun c => f c = true) := by
  intro k Γ
  have hm : Match grammar S X (.ext x) k Γ _ := .ext
  rw [h] at hm
  constructor
  · rintro ⟨c, hc, hf⟩; simpa [hc, hf] using hm
  · intro hn
    cases hc : S[k]? with
    | none => simpa [hc] using hm
    | some c =>
      have : f c = false := by cases hf : f c with | false => rfl | true => exact absurd ⟨c, hc, hf⟩ hn
      simpa [hc, this] using hm

theorem lit_reads (d : Nat) : Reads S X (.lit [d] false) (· = d) := by
  intro k Γ
  have hm : Match grammar S X (.lit [d] false) k Γ _ := .lit
  constructor
  · rintro ⟨c, hc, rfl⟩
    have := litAt_one.mpr hc
    simpa [litStep, this] using hm
  · intro hn
    have : litAt S false [d] k = false := by
      cases h : litAt S false [d] k with
      | false => rfl
      | true => exact absurd ⟨d, litAt_one.mp h, rfl⟩ hn
    simpa [litStep, this] using hm

theorem choice_reads {a b : Expr} {Q R : Nat → Prop} (ha : Reads S X a Q) (hb : Reads S X b R) :
    Reads S X (.choice a b) (fun c => Q c ∨ R c) := by
  intro k Γ
  constructor
  · rintro ⟨c, hc, h⟩
    by_cases hq : ∃ c, S[k]? = some c ∧ Q c
    · exact .choiceOk ((ha k Γ).1 hq)
    · refine .choiceNext ((ha k Γ).2 hq) ((hb k Γ).1 ⟨c, hc, h.resolve_left fun h => hq ⟨c, hc, h⟩⟩)
  · intro hn
    exact .choiceNext ((ha k Γ).2 fun ⟨c, hc, h⟩ => hn ⟨c, hc, .inl h⟩) ((hb k Γ).2 fun ⟨c, hc, h⟩ => hn ⟨c, hc, .inr h⟩)

theorem part_reads {P : Props} (hU : Unicode P S X) : Reads S X (.ref 30) P.char := by
  have h : Reads S X rule30 P.char := choice_reads (ext_reads hU.part) (choice_reads (lit_reads 36) (choice_reads (lit_reads 8204) (lit_reads 8205)))
  intro k Γ
  exact ⟨fun hc => .ref r30 ((h k Γ).1 hc), fun hc => .ref r30 ((h k Γ).2 hc)⟩

/-! ### The two forms -/

/-- `.` and an identifier part. -/
def dotPart : Expr := .seq (.lit [46] false) (.plus (.ref 30))

theorem tails_inv {P : Props} (hU : Unicode P S X) {q m : Nat} {Γ Γ' : Env}
    (h : Match grammar S X (.star dotPart) q Γ (some (m, Γ'))) :
    ∃ rest, Tails P rest ∧ litAt S false rest q = true ∧ m = q + rest.length := by
  generalize he : Expr.star dotPart = e at h
  generalize hr : some (m, Γ') = r at h
  induction h with
  | starDone => cases hr; exact ⟨[], .nil, rfl, rfl⟩
  | starStep h _ _ ih =>
    cases he
    obtain ⟨rest, h1, h2, h3⟩ := ih rfl hr
    obtain ⟨_, _, h4, h5⟩ := Pkg09ControlFlow01.seq_some h
    obtain ⟨g4, rfl, -⟩ := Pkg09ControlFlow01.lit_some h4
    obtain ⟨h6, h7, -⟩ := reads_plus_inv (part_reads hU) h5
    obtain ⟨cs, h8, rfl, h9⟩ := run_text h7.1 h7.2.1
    refine ⟨46 :: (cs ++ rest), .cons (by rintro rfl; simp at h6) h9 h1, litAt_cons.mpr ⟨litAt_one.mp g4, lit_append.mpr ⟨h8, h2⟩⟩, ?_⟩
    simp only [List.length_cons, List.length_append, List.length_nil] at h3 ⊢
    omega
  | _ => cases he

theorem tails_ok {P : Props} (hU : Unicode P S X) (hP : P.Ok) {rest : List Nat} (h : Tails P rest) :
    ∀ {q}, litAt S false rest q = true → NameStop S (q + rest.length) → ∀ Γ,
      Match grammar S X (.star dotPart) q Γ (some (q + rest.length, Γ)) := by
  induction h with
  | nil =>
    intro q _ hs Γ
    refine .starDone (.seqFail ((lit_reads 46 q Γ).2 ?_))
    rintro ⟨c, hc, rfl⟩
    have := hs _ hc; revert this; decide
  | @cons cs rest h1 h2 h3 ih =>
    intro q hl hs Γ
    obtain ⟨h4, h5⟩ := litAt_cons.mp hl
    obtain ⟨h5, h6⟩ := lit_append.mp h5
    have hlen : q + (46 :: (cs ++ rest)).length = q + 1 + cs.length + rest.length := by simp only [List.length_cons, List.length_append]; omega
    rw [hlen] at hs ⊢
    have hcs : 0 < cs.length := List.length_pos_iff.mpr h1
    have stop : ¬ ∃ c, S[q + 1 + cs.length]? = some c ∧ P.char c := by
      rintro ⟨c, hc, hn⟩
      cases h3 with
      | nil => have := hs c hc; rw [(char_ok hP hn).1] at this; cases this
      | cons _ _ _ =>
        rw [(litAt_cons.mp h6).1] at hc; cases hc
        exact (char_ok hP hn).2.1 rfl
    have hr : Run P.char S (q + 1) (q + 1 + cs.length) := ⟨by omega, text_run h5 h2, stop⟩
    exact .starStep (.seqOk ((lit_reads 46 q Γ).1 ⟨_, h4, rfl⟩) (reads_plus (part_reads hU) hr (by omega) Γ)) (ih h6 hs Γ)

/-- **What `RegularElementComponentName` matches** (markup.classify.component-capitalized,
    markup.classify.component-dotted): at a start tag with the name `w`, it matches exactly when `w` is the
    name of a component, for every source text and all Unicode properties. -/
theorem componentName_iff {P : Props} (hX : ExtSound External.mayBeEmpty S X) (hU : Unicode P S X) (hP : P.Ok) {i : Nat} {w : List Nat}
    (x : TagAt S i w) (Γ : Env) : (∃ k, Match grammar S X (.ref 29) (i + 1) Γ (some (k, Γ))) ↔ IsComponentName P w := by
  have up := ext_reads hU.upper
  have st := ext_reads hU.start
  have ch : Reads S X (.choice (.ref 30) (.lit [46] false)) (fun c => P.char c ∨ c = 46) := choice_reads (part_reads hU) (lit_reads 46)
  have dot_ok : isNameEnd 46 = false := by decide
  -- a text from `i + 1` that ends with the name is the name
  have name : ∀ {v}, litAt S false v (i + 1) = true → (∀ c ∈ v, isNameEnd c = false) → NameStop S (i + 1 + v.length) → v = w :=
    fun h1 h2 h3 => name_unique h1 x.name h2 x.chars h3 x.stop
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨-, Γ', h⟩ := Pkg09ControlFlow01.ref_some r29 h
    unfold rule29 at h
    generalize hr : some (k, Γ') = r at h
    cases h with
    | choiceOk h =>
      cases hr
      obtain ⟨_, _, h1, h⟩ := Pkg09ControlFlow01.seq_some h
      obtain ⟨k1, rfl⟩ := Pkg09ControlFlow01.ext_some h1
      rw [hU.upper] at k1
      obtain ⟨rfl, c, hc, g1⟩ := prop_some k1
      obtain ⟨m, _, h2, h⟩ := Pkg09ControlFlow01.seq_some h
      obtain ⟨g2, rfl⟩ := reads_star_inv ch h2
      obtain ⟨cs, h3, rfl, h4⟩ := run_text g2.1 g2.2.1
      have : c :: cs = w := name (litAt_cons.mpr ⟨hc, h3⟩) (by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (hP.upper _ g1).1
          · rcases h4 d hd with h | rfl
            · exact (char_ok hP h).1
            · exact dot_ok)
        (by rw [List.length_cons, show i + 1 + (cs.length + 1) = i + 1 + 1 + cs.length by omega]; exact ref23_stop h)
      rw [← this]; exact .capitalized g1 h4
    | choiceNext _ h =>
      subst hr
      obtain ⟨_, _, h1, h⟩ := Pkg09ControlFlow01.seq_some h
      obtain ⟨k1, rfl⟩ := Pkg09ControlFlow01.ext_some h1
      rw [hU.start] at k1
      obtain ⟨rfl, c, hc, g1⟩ := prop_some k1
      obtain ⟨m, _, h2, h⟩ := Pkg09ControlFlow01.seq_some h
      obtain ⟨g2, rfl⟩ := reads_star_inv (part_reads hU) h2
      obtain ⟨cs, h3, rfl, h4⟩ := run_text g2.1 g2.2.1
      obtain ⟨m, _, h5, h⟩ := Pkg09ControlFlow01.seq_some h
      have h6 : ∃ rest, rest ≠ [] ∧ Tails P rest ∧ litAt S false rest (i + 1 + 1 + cs.length) = true ∧ m = i + 1 + 1 + cs.length + rest.length := by
        generalize hr : some (m, _) = r at h5
        cases h5 with
        | plus h5 =>
          subst hr
          obtain ⟨_, _, h6, h7⟩ := Pkg09ControlFlow01.seq_some h5
          have := tails_inv hU (.starStep h6 h7)
          obtain ⟨rest, g1, g2, g3⟩ := this
          refine ⟨rest, ?_, g1, g2, g3⟩
          rintro rfl
          obtain ⟨_, _, h8, h9⟩ := Pkg09ControlFlow01.seq_some h6
          obtain ⟨-, rfl, -⟩ := Pkg09ControlFlow01.lit_some h8
          obtain ⟨h9, -, -⟩ := reads_plus_inv (part_reads hU) h9
          have := h7.le hX rfl
          simp only [List.length_nil, List.length_cons] at g3 h9 this
          omega
      obtain ⟨rest, g0, g2, g3, rfl⟩ := h6
      have tails_chars : ∀ {rest}, Tails P rest → ∀ d ∈ rest, isNameEnd d = false := by
        intro rest h
        induction h with
        | nil => simp
        | cons _ h2 _ ih =>
          intro d hd
          simp only [List.mem_cons, List.mem_append] at hd
          rcases hd with rfl | hd | hd
          · exact dot_ok
          · exact (char_ok hP (h2 d hd)).1
          · exact ih d hd
      have : c :: (cs ++ rest) = w := name (litAt_cons.mpr ⟨hc, lit_append.mpr ⟨h3, g3⟩⟩) (by
          intro d hd
          simp only [List.mem_cons, List.mem_append] at hd
          rcases hd with rfl | hd | hd
          · exact (hP.start _ g1).1
          · exact (char_ok hP (h4 d hd)).1
          · exact tails_chars g2 d hd)
        (by
          rw [List.length_cons, List.length_append, show i + 1 + (cs.length + rest.length + 1) = i + 1 + 1 + cs.length + rest.length by omega]
          exact ref23_stop h)
      rw [← this]; exact .dotted g1 h4 g0 g2
  · intro h
    have hsize : i + 1 ≤ S.size := lt_size x.lt
    -- the production matches where its second form does, also if the first one does
    have second : (∃ p, Match grammar S X (.seq (.ext .unicodeIDStart) (.seq (.star (.ref 30)) (.seq (.plus dotPart) (.ref 23)))) (i + 1) Γ (some p)) →
        ∃ k, Match grammar S X (.ref 29) (i + 1) Γ (some (k, Γ)) := by
      rintro ⟨p, hp⟩
      obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hX (n := 29) (by decide +kernel) hsize Γ
      cases r with
      | some p => obtain ⟨p1, p2⟩ := p; obtain ⟨rfl, -⟩ := Pkg09ControlFlow01.ref_some r29 hr; exact ⟨_, hr⟩
      | none =>
        exfalso
        generalize he : Expr.ref 29 = e at hr
        generalize hq : (none : Option (Nat × Env)) = q at hr
        cases hr with
        | @ref n b _ _ r hb hm =>
          cases he
          rw [r29] at hb; cases hb
          cases r with
          | some _ => cases hq
          | none =>
            unfold rule29 at hm
            generalize hq' : (none : Option (Nat × Env)) = q at hm
            cases hm with
            | choiceOk => cases hq'
            | choiceNext _ h => subst hq'; cases h.det hp
        | _ => cases he
    have hs := x.stop
    have hn := x.name
    cases h with
    | @capitalized c cs h1 h2 =>
      obtain ⟨h3, h4⟩ := litAt_cons.mp hn
      rw [List.length_cons, show i + 1 + (cs.length + 1) = i + 1 + 1 + cs.length by omega] at hs
      have hr : Run (fun c => P.char c ∨ c = 46) S (i + 1 + 1) (i + 1 + 1 + cs.length) := by
        refine ⟨by omega, text_run h4 h2, ?_⟩
        rintro ⟨d, hd, h⟩
        have := hs d hd
        rcases h with h | rfl
        · rw [(char_ok hP h).1] at this; cases this
        · rw [dot_ok] at this; cases this
      obtain ⟨p, hp⟩ := ref23_of_stop (X := X) (Γ := Γ) hs
      exact ⟨p.1, .ref (r := some p) r29 (.choiceOk (.seqOk ((up _ Γ).1 ⟨c, h3, h1⟩) (.seqOk (reads_star ch hr Γ) hp)))⟩
    | @dotted c cs rest h1 h2 h3 h4 =>
      obtain ⟨h5, h6⟩ := litAt_cons.mp hn
      obtain ⟨h6, h7⟩ := lit_append.mp h6
      rw [List.length_cons, List.length_append, show i + 1 + (cs.length + rest.length + 1) = i + 1 + 1 + cs.length + rest.length by omega] at hs
      have hstar := tails_ok hU hP h4 h7 hs Γ
      have h46 : S[i + 1 + 1 + cs.length]? = some 46 := by
        cases h4 with
        | nil => exact absurd rfl h3
        | cons => exact (litAt_cons.mp h7).1
      have hr : Run P.char S (i + 1 + 1) (i + 1 + 1 + cs.length) := by
        refine ⟨by omega, text_run h6 h2, ?_⟩
        rintro ⟨d, hd, h⟩
        rw [h46] at hd; cases hd
        exact (char_ok hP h).2.1 rfl
      have plus : Match grammar S X (.plus dotPart) (i + 1 + 1 + cs.length) Γ (some (i + 1 + 1 + cs.length + rest.length, Γ)) := by
        have hl : 0 < rest.length := List.length_pos_iff.mpr h3
        generalize he : Expr.star dotPart = e at hstar
        generalize hq : some (i + 1 + 1 + cs.length + rest.length, Γ) = q at hstar
        cases hstar with
        | starDone =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hq; omega
        | starStep h1 h2 => cases he; exact .plus (.seqOk h1 h2)
        | _ => cases he
      obtain ⟨p, hp⟩ := ref23_of_stop (X := X) (Γ := Γ) hs
      exact second ⟨p, .seqOk ((st _ Γ).1 ⟨c, h5, h1⟩) (.seqOk (reads_star (part_reads hU) hr Γ) (.seqOk plus hp))⟩

/-- The prefix `svelte:` of the names of special elements. -/
def kSvelte : List Nat := [115, 118, 101, 108, 116, 101, 58]

/-- The name of a component does not begin with `svelte:`. -/
theorem name_not_svelte {P : Props} (hP : P.Ok) {w : List Nat} (h : IsComponentName P w) : ¬ kSvelte <+: w := by
  rintro ⟨r, hr⟩
  have hm : (58 : Nat) ∈ w := by rw [← hr]; simp [kSvelte]
  have tails : ∀ {rest}, Tails P rest → (58 : Nat) ∉ rest := by
    intro rest h
    induction h with
    | nil => simp
    | cons _ h2 _ ih =>
      simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨by decide, fun h => (char_ok hP (h2 _ h)).2.2 rfl, ih⟩
  cases h with
  | capitalized h1 h2 =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd ((hP.upper _ h1).2 (by decide)) (by decide)
    · rcases h2 _ hm with h | h
      · exact (char_ok hP h).2.2 rfl
      · cases h
  | dotted h1 h2 h3 h4 =>
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hm | hm
    · exact absurd ((hP.start _ h1).2 (by decide)) (by decide)
    · exact (char_ok hP (h2 _ hm)).2.2 rfl
    · exact tails h4 hm

/-! ## From an element to its text -/

/-- The form of an element whose tag name is `w` (sec-element-classification). -/
inductive Class (P : Props) (w : List Nat) : ElementForm → Prop
  | component : IsComponentName P w → Class P w .component
  | regular : ¬ IsComponentName P w → ¬ kSvelte <+: w → Class P w .regular
  | special {f} : kSvelte <+: w → f ≠ .component → f ≠ .regular → Class P w f

/-- **The start tag of an element** (sec-elements-syntax): it begins at `i` with the tag name `w` and ends
    in front of the `>` or `/>` at `m`; the element has the items of its text and the form of its name, and
    is self-closing exactly when `/>` is at `m`. -/
structure ElementText (P : Props) (C : Ctx) (X : Ext) (e : Element) (i : Nat) (w : List Nat) (m : Nat) : Prop where
  begins : e.span.start = i
  tag : TagAt C.S i w
  name : e.name = cpsToString w
  close : TagEnd C.S m
  items : TagItems C X m (i + 1 + w.length) e.attributes
  slash : e.ending = .selfClosing ↔ C.S[m]? = some 47
  form : Class P w e.form

/-- Where an element of the abstract syntax comes from in the parse tree. -/
def elementNts : List Nat := [NT.SvelteOptionsElement, NT.SpecialElement, NT.ComponentElement, NT.RegularElement, NT.RegularElementOmittedEnd]

/-- The element `e` is constructed from a part of the parse tree. -/
def FromTree (C : Ctx) (root : PNode) (e : Element) : Prop :=
  ∃ k i j us, k ∈ elementNts ∧ Part root (.node k i j us) ∧ ∃ h, e = element C (.node k i j us) h

/-- The nodes of a list of the parse tree are nodes and elements with an omitted end tag. -/
theorem kids_kind {w p a b ts} (h : Kids S X w p a b ts) :
    ∀ c ∈ ts, ∃ i j us, c = .node NT.Node i j us ∨ c = .node NT.RegularElementOmittedEnd i j us := by
  induction h with
  | nil => intro c hc; cases hc
  | omitted _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, .inr rfl⟩
    · exact ih c hc
  | node _ _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, .inl rfl⟩
    · exact ih c hc

/-- An element that is constructed from a `Node` is constructed from the element in it. -/
theorem node_tree (H : Good C.S X root) {i j : Nat} {us : Forest} (hp : Part root (.node NT.Node i j us))
    (h : Ok (.node NT.Node i j us)) {e : Element} (he : node C (.node NT.Node i j us) h = .element e) : FromTree C root e := by
  have hcase := node_case H hp (.inl rfl) h
  rw [he] at hcase
  cases (H _ hp).1 with
  | node hm hc =>
  obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
  rw [r16] at hb; cases hb
  obtain ⟨k1, us, hk1, rfl⟩ := refs_some node_refs.1 hx
  have ht1 := hc _ (List.mem_singleton.mpr rfl)
  rw [node.eq_def] at he
  simp only at he
  rw [dite_eq_left trivial] at he
  have hneed : ∀ hr, (need h nodeAlts hr).1 = .node k1 i j us := by
    intro hr
    refine Pkg02Markup02.need_first h hr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
    rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hok : Ok (.node k1 i j us) := child_ok h (List.mem_singleton.mpr rfl)
  have key : ∀ (c : PNode) (hc : Ok c), inner C c hc = .element e → c = .node k1 i j us → inner C (.node k1 i j us) hok = .element e := by
    rintro c hc h rfl; exact h
  replace he := key _ _ he (hneed _)
  have hlt : C.S[i]? = some 60 := by
    cases hcase with
    | regular _ _ h => exact h.tag.lt
    | other _ _ h => exact h.lt
    | tag _ _ _ _ _ h _ => exact absurd rfl (h e)
    | block _ _ _ _ h _ _ => exact absurd rfl (h e)
  have no : ∀ {k us'}, Pkg10TemplateTags01.noStart 60 5 (.ref k) = true → Tree (Matched C.S X) (.node k i j us') → False := by
    intro k us' hno ht
    cases ht with
    | node hm _ =>
      obtain ⟨b, Δ, Δ', hb, hx⟩ := hm
      cases (Match.ref (r := some (j, Δ')) hb hx.toMatch).det (Pkg10TemplateTags01.noStart_sound hlt 5 _ Δ hno)
  have hp1 := Part.child hp (List.mem_singleton.mpr rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
  rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (no (by decide +kernel) ht1).elim
  · rw [inner.eq_def] at he
    simp only at he
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at he
    cases he
  · cases ht1 with
    | node hm hc =>
    obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
    rw [r21] at hb; cases hb
    obtain ⟨k2, vs, hk2, rfl⟩ := refs_some node_refs.2.1 hx
    have hok2 : Ok (.node k2 i j vs) := child_ok hok (List.mem_singleton.mpr rfl)
    rw [inner.eq_def] at he
    simp only at he
    rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left (by decide)] at he
    have hneed : ∀ hr, (need hok (elementAlts.take 4) hr).1 = .node k2 i j vs := by
      intro hr
      refine Pkg02Markup02.need_first hok hr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl | rfl | rfl <;> rfl
    have key : ∀ (c : PNode) (hc : Ok c), Node.element (element C c hc) = .element e → c = .node k2 i j vs → e = element C (.node k2 i j vs) hok2 := by
      rintro c hc h rfl; exact (Node.element.inj h).symm
    refine ⟨k2, i, j, vs, ?_, .child hp1 (List.mem_singleton.mpr rfl), hok2, key _ _ he (hneed _)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
    rcases hk2 with rfl | rfl | rfl | rfl <;> decide
  · exact (no (by decide +kernel) ht1).elim
  · exact (no (by decide +kernel) ht1).elim
  · exact (no (by decide +kernel) ht1).elim

theorem nodeD_tree (H : Good C.S X root) (hk : Ok root) {t : PNode} (hp : Part root t)
    (ht : ∃ i j us, t = .node NT.Node i j us ∨ t = .node NT.RegularElementOmittedEnd i j us) {e : Element} (he : .element e = nodeD C t) :
    FromTree C root e := by
  have ho := part_complete hk hp
  rw [nodeD_eq ho] at he
  obtain ⟨i, j, us, rfl | rfl⟩ := ht
  · exact node_tree H hp ho he.symm
  · rw [node.eq_def] at he
    simp only at he
    rw [dite_eq_right (by decide)] at he
    exact ⟨_, i, j, us, by decide, hp, ho, Node.element.inj he⟩

/-- **Every element of a component is constructed from an element of its parse tree**, at any depth
    (sec-tree-construction). -/
theorem occurs_tree {c : Component} {cs : Forest} (H : Source C X c root cs) {m : Mode} {e : Element}
    (h : Occurs c m (.element e)) : FromTree C root e := by
  have top : (Node.element e) ∈ (cs.filter fun t => t.label == .nt NT.Node).map (nodeD C) → FromTree C root e := by
    intro hn
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hn
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    refine nodeD_tree H.good H.ok (H.part t h1) ?_ he.symm
    cases t with
    | ext => cases h2
    | node k i j us =>
      have : k = NT.Node := by simpa [PNode.label] using h2
      subst this
      exact ⟨i, j, us, .inl rfl⟩
  have listed : ∀ {w a b l}, Listed C X root w a b l → (Node.element e) ∈ l → FromTree C root e := by
    rintro w a b l ⟨ts, h1, h2, rfl⟩ hn
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hn
    exact nodeD_tree H.good H.ok (h2 c hc) (kids_kind h1 c hc) he.symm
  generalize hn : Node.element e = n at h
  cases h with
  | template h => subst hn; rw [H.fragment] at h; exact top (List.mem_filter.mp h).1
  | options h => rw [hn] at top; exact top (H.options _ h)
  | @inside _ p l _ hp hl hm =>
    subst hn
    rcases occurs_sourced H hp with ⟨i, j, hp⟩ | ⟨hp, -⟩
    · cases hp with
      | text => cases hl
      | comment => cases hl
      | expressionTag => cases hl
      | tag _ h => rw [h] at hl; cases hl
      | block _ _ _ _ _ _ h =>
        obtain ⟨a, b, h, -⟩ := h l hl
        exact listed h hm
      | other _ _ _ h =>
        cases List.mem_singleton.mp hl
        rcases h with h | ⟨a, t, w, g, h, -⟩
        · rw [h] at hm; cases hm
        · exact listed h hm
      | regular _ _ _ h =>
        cases List.mem_singleton.mp hl
        cases h with
        | self _ _ _ h => rw [h] at hm; cases hm
        | void _ _ _ h => rw [h] at hm; cases hm
        | raw _ _ _ _ _ _ h =>
          rw [h] at hm
          cases List.mem_singleton.mp hm
        | area _ _ _ _ _ h =>
          obtain ⟨h, he⟩ := h
          obtain ⟨chs, -, h2, -⟩ := Pkg02Markup02.textareaContent_ok (C := C) h
          rw [he, h2] at hm
          obtain ⟨c, -, hc⟩ := List.mem_map.mp hm
          cases c <;> cases hc
        | content _ _ h => exact listed h hm
    · rw [hp] at hl; cases hl

/-! ### The start tag -/

/-- The rest of an element after its start tag begins with `/>` or `>`. -/
theorem self_end {body : Expr} {m Γ j Γ' cs} (h : MatchT grammar S X (selfOr body) m Γ (some (j, Γ', cs))) : TagEnd S m := by
  rcases selfOr_match h with ⟨h1, h2, -⟩ | ⟨h1, -⟩
  · exact .inr ⟨h1, h2⟩
  · exact .inl h1

theorem slash_iff {m : Nat} (h : TagEnd C.S m) : C.startsWith m "/>" = true ↔ C.S[m]? = some 47 := by
  rw [starts_slash]
  refine ⟨And.left, fun h1 => ?_⟩
  rcases h with h | h
  · rw [h] at h1; cases h1
  · exact h

/-- What `Build.tagged` gives, for the forms that it is used with. -/
theorem tagged_text {P : Props} (hX : ExtSound External.mayBeEmpty C.S X) {n i j m : Nat} {w : List Nat} {ts us : Forest} {form : ElementForm} (x : TagAt C.S i w)
    (hs : ∀ Δ, MatchT grammar C.S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, [.node NT.StartTag (i + 1 + w.length) m ts])))
    (he : TagEnd C.S m) (hf : Class P w form)
    (h : Ok (.node n i j (.node NT.ElementName (i + 1) (i + 1 + w.length) [] :: .node NT.StartTag (i + 1 + w.length) m ts :: us))) :
    ElementText P C X (tagged C (.node n i j (.node NT.ElementName (i + 1) (i + 1 + w.length) [] :: .node NT.StartTag (i + 1 + w.length) m ts :: us)) h form) i w m := by
  obtain ⟨hk, heq⟩ := tagged_eq (C := C) (form := form) h
  have hi := startTag_inv hX (hs []) he hk
  have hsl := slash_iff he
  rw [heq]
  simp only
  by_cases h1 : C.startsWith m "/>" = true
  · rw [ite_eq_left h1]
    exact ⟨rfl, x, name_str x, he, hi, ⟨fun _ => hsl.mp h1, fun _ => rfl⟩, hf⟩
  · have h2 : C.S[m]? ≠ some 47 := fun h => h1 (hsl.mpr h)
    rw [ite_eq_right h1]
    split
    · exact ⟨rfl, x, name_str x, he, hi, ⟨fun h => (by cases h), fun h => absurd h h2⟩, hf⟩
    · split
      · exact ⟨rfl, x, name_str x, he, hi, ⟨fun h => (by cases h), fun h => absurd h h2⟩, hf⟩
      · refine ⟨rfl, x, name_str x, he, hi, ⟨fun h => ?_, fun h => absurd h h2⟩, hf⟩
        simp only at h
        repeat' split at h
        all_goals cases h

theorem tagged_text_of {P : Props} (hX : ExtSound External.mayBeEmpty C.S X) {n i j m : Nat} {w : List Nat} {vs ts us : Forest} {form : ElementForm}
    (x : TagAt C.S i w)
    (hs : ∀ Δ, MatchT grammar C.S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, [.node NT.StartTag (i + 1 + w.length) m ts])))
    (he : TagEnd C.S m) (hf : Class P w form)
    (hv : vs = .node NT.ElementName (i + 1) (i + 1 + w.length) [] :: .node NT.StartTag (i + 1 + w.length) m ts :: us)
    (h : Ok (.node n i j vs)) : ElementText P C X (tagged C (.node n i j vs) h form) i w m := by
  subst hv; exact tagged_text hX x hs he hf h

theorem svelte_prefix {i : Nat} {w : List Nat} (x : TagAt S i w) (h : litAt S false (60 :: kSvelte) i = true) : kSvelte <+: w := by
  have h1 := (litAt_cons.mp h).2
  have hlen : kSvelte.length ≤ w.length := by
    apply Classical.byContradiction
    intro hn
    have h2 := Pkg02Markup02.litAt_get.mp h1 w.length (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at h2
    have h3 := x.stop _ h2
    have : kSvelte.all (fun c => !isNameEnd c) = true := by decide
    have := List.all_eq_true.mp this _ (List.getElem_mem (l := kSvelte) (n := w.length) (by omega))
    rw [h3] at this; cases this
  refine ⟨w.drop kSvelte.length, List.ext_getElem? fun k => ?_⟩
  by_cases hk : k < kSvelte.length
  · rw [List.getElem?_append_left hk, ← Pkg02Markup02.litAt_get.mp h1 k hk, Pkg02Markup02.litAt_get.mp x.name k (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop, show kSvelte.length + (k - kSvelte.length) = k by omega]

theorem prefix_svelte {i : Nat} {w : List Nat} (x : TagAt S i w) (h : kSvelte <+: w) : litAt S false (60 :: kSvelte) i = true := by
  obtain ⟨r, rfl⟩ := h
  exact litAt_cons.mpr ⟨x.lt, (lit_append.mp x.name).1⟩

/-- `RegularElement` and `RegularElementOmittedEnd` do not match at `<svelte:` (markup.classify.regular). -/
theorem regular_not_svelte {i : Nat} (h : litAt S false (60 :: kSvelte) i = true) (Γ : Env) :
    MatchT grammar S X (.ref 25) i Γ none ∧ MatchT grammar S X (.ref 44) i Γ none := by
  have hag : Pkg91AnnexBLegacy01.Agrees { cps := 60 :: kSvelte, ends := false, ext := fun _ _ => none } S X i :=
    ⟨Pkg91AnnexBLegacy01.agrees_lit h, fun _ _ _ h => by cases h⟩
  exact ⟨Pkg91AnnexBLegacy01.fails (o := 0) (n := 60) hag (by decide +kernel) Γ,
    Pkg91AnnexBLegacy01.fails (o := 0) (n := 60) hag (by decide +kernel) Γ⟩

/-- `RegularElement` and `RegularElementOmittedEnd` do not match at the name of a component
    (sec-element-classification). -/
theorem regular_not_component {P : Props} (hX : ExtSound External.mayBeEmpty S X) (hU : Unicode P S X) (hP : P.Ok) {i : Nat} {w : List Nat}
    (x : TagAt S i w) (h : IsComponentName P w) (Γ : Env) :
    Match grammar S X (.ref 25) i Γ none ∧ Match grammar S X (.ref 44) i Γ none := by
  obtain ⟨k, hk⟩ := (componentName_iff hX hU hP x Γ).mpr h
  have hl : 0 < w.length := List.length_pos_iff.mpr x.ne
  have hn : Match grammar S X (.ref NT.ElementName) (i + 1) Γ (some (i + 1 + w.length, Γ)) :=
    name_of_run (by omega) (fun r h1 h2 => text_run x.name x.chars r h1 h2) x.stop
  have b := begin_of (hU.letters hP) x.lt hk hn
  have hL : Pkg09ControlFlow01.Low S X (fun _ => none) (i + 1 + w.length) (fun _ _ _ => True) := ⟨fun _ _ _ _ _ => trivial⟩
  have hs : Pkg09ControlFlow01.Around (i + 1 + w.length) [] := ⟨by simp [Pkg09ControlFlow01.Base], fun f hf => by cases hf⟩
  have := b.others (T := fun _ _ _ => True) hL (Nat.le_refl _) hs
  exact ⟨this.2.2.1.run, this.2.2.2.run⟩

/-- The alternatives of `SpecialElement` begin with `<svelte:`. -/
def svelteRule (n : Nat) : Bool := match grammar.rules[n]? with
  | some (.seq (.and (.seq (.lit w false) _)) (.ref m)) => w.take 8 == 60 :: kSvelte && m == NT.SpecialElementTag
  | _ => false

theorem svelte_rules : [119, 120, 121, 122, 123, 124, 127, 128, 129, 125].all svelteRule = true := by decide +kernel

/-- **Every element is what its tag name says, and has the attributes of its start tag**
    (markup.classify.component-capitalized, markup.classify.component-dotted,
    markup.classify.custom-element, markup.classify.regular, sec-attributes-syntax). -/
theorem tree_text {P : Props} (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (H : Good C.S X root) {e : Element} (h : FromTree C root e) : ∃ i w m, ElementText P C X e i w m := by
  obtain ⟨k, i, j, us, hk, hp, h, rfl⟩ := h
  simp only [elementNts, List.mem_cons, List.not_mem_nil, or_false] at hk
  have regular : ∀ {k w}, k = 25 ∨ k = 44 → TagAt C.S i w → Matched C.S X k i j us → Class P w .regular := by
    rintro k w hk x ⟨b, Γ, Γ', hb, hx⟩
    refine .regular (fun hc => ?_) (fun hc => ?_)
    · have hm := Match.ref (r := some (j, Γ')) hb hx.toMatch
      have := regular_not_component hX hU hP x hc Γ
      rcases hk with rfl | rfl
      · cases this.1.det hm
      · cases this.2.det hm
    · have hm := MatchT.ref hb hx
      have := regular_not_svelte (X := X) (prefix_svelte x hc) Γ
      rcases hk with rfl | rfl
      · have := this.1.det hm; cases this
      · have := this.2.det hm; cases this
  cases (H _ hp).1 with
  | node hm hc =>
  have hm0 := hm
  obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · -- `<svelte:options>`
    rw [r14] at hb; cases hb
    unfold rule14 at hx
    obtain ⟨a, _, _, _, h1, h2, rfl⟩ := inv_seq_some hx
    obtain ⟨k1, ha, -, rfl⟩ := Pkg02Markup02.lit_some h1
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
    have hs : NameStop C.S a := by
      obtain ⟨r, g1, g2⟩ := Pkg02Markup02.inv_not h3
      cases r with
      | some _ => cases g2
      | none =>
        obtain ⟨b, r, hb, g3, g4⟩ := Pkg02Markup02.inv_ref g1
        rw [Pkg09ControlFlow01.r8] at hb; cases hb
        cases r with
        | some _ => cases g4
        | none =>
          have g5 := Pkg02Markup02.inv_cls g3
          intro c hc
          cases hn : isNameEnd c with
          | true => rfl
          | false =>
            exfalso
            rw [Pkg15Components01.nameEnd_iff] at hn
            unfold clsStep at g5
            rw [hc] at g5
            simp [hn] at g5
    obtain ⟨hj, rfl⟩ := Pkg02Markup02.not_some h3
    have hj := hj.symm
    subst hj
    obtain ⟨m, _, _, _, h5, h6, rfl⟩ := inv_seq_some h4
    obtain ⟨ts, rfl⟩ := Pkg02Markup02.ref_some (by decide +kernel) h5
    have x : TagAt C.S i (stringToCps "svelte:options") := by
      obtain ⟨g1, g2⟩ := litAt_cons.mp k1
      refine ⟨g1, by decide, g2, by decide, ?_⟩
      rw [ha] at hs; exact hs
    have he := self_end h6
    have ha' : a = i + 1 + (stringToCps "svelte:options").length := ha
    refine ⟨i, stringToCps "svelte:options", m, ?_⟩
    rw [element.eq_def]
    simp only
    rw [dite_eq_left trivial]
    have hneed : ∀ hr, need h [.nt NT.StartTag] hr = ⟨.node NT.StartTag a m ts, by simp, by rfl⟩ := by
      intro hr; exact Subtype.ext (Pkg02Markup02.need_first h hr (by rfl))
    have hkt : Ok (.node NT.StartTag a m ts) := child_ok h (by simp)
    have hi := startTag_inv hX h5 he hkt
    refine ⟨rfl, x, name_options, he, ?_, ?_, .special (by decide) (by simp) (by simp)⟩
    · rw [← ha']
      have key : ∀ (c : PNode) (hc : Ok c), c = .node NT.StartTag a m ts → startTag C c hc = startTag C (.node NT.StartTag a m ts) hkt := by
        rintro c hc rfl; rfl
      simp only
      rw [key _ _ (congrArg Subtype.val (hneed _))]
      exact hi
    · simp only
      rw [hneed]
      have hsl := slash_iff he
      show (if C.startsWith m "/>" = true then ElementEnd.selfClosing else .endTag) = .selfClosing ↔ _
      split
      · rename_i h; exact ⟨fun _ => hsl.mp h, fun _ => rfl⟩
      · rename_i h; exact ⟨fun h => (by cases h), fun h' => absurd (hsl.mpr h') h⟩
  · -- special elements
    rw [r118] at hb; cases hb
    have hs := special_rules
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨n, vs, hn, rfl⟩ := refs_some hs.2 hx
    cases hc _ (List.mem_singleton.mpr rfl) with
    | node hq hc' =>
    obtain ⟨b, Γ, Γ', hb, hx⟩ := hq
    have hr := List.all_eq_true.mp svelte_rules n hn
    unfold svelteRule at hr
    rw [hb] at hr
    split at hr
    · rename_i w0 b0 m heq
      cases heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨hw0, rfl⟩ := hr
      obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hx
      have hl : litAt C.S false (60 :: kSvelte) i = true := by
        obtain ⟨r, g1, g2⟩ := Pkg02Markup02.inv_and h1
        cases r with
        | none => cases g2
        | some p =>
          obtain ⟨p1, p2, p3⟩ := p
          obtain ⟨_, _, _, _, g3, -, -⟩ := inv_seq_some g1
          have g3 := (Pkg02Markup02.lit_some g3).1
          rw [← List.take_append_drop 8 w0, lit_append, hw0] at g3
          exact g3.1
      obtain ⟨hj, rfl, rfl⟩ := and_some h1
      have hj := hj.symm
      subst hj
      obtain ⟨ws, rfl⟩ := Pkg02Markup02.ref_some (by decide +kernel) h2
      cases hc' _ (List.mem_singleton.mpr rfl) with
      | node hq _ =>
      obtain ⟨b, Γ, Γ', hb, hx⟩ := hq
      rw [show grammar.rules[NT.SpecialElementTag]? = some rule126 from r126] at hb; cases hb
      obtain ⟨w, m, ts, us, x, rfl, h1, h2⟩ := opening_match (tail := selfOr (.seq (.ref 15) (.ref 24))) hx
      obtain ⟨hi, he⟩ := special_eq (C := C) hn h
      refine ⟨i, w, m, ?_⟩
      simp only [List.nil_append]
      rw [he]
      exact tagged_text hX x h1 (self_end h2) (.special (svelte_prefix x hl) (by simp) (by simp)) hi
    · cases hr
  · -- components
    rw [r117] at hb; cases hb
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hx
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
    have h29 : ∃ k Δ, Match grammar C.S X (.ref 29) (i + 1) Δ (some (k, Δ)) := by
      obtain ⟨-, rfl, -⟩ := Pkg02Markup02.lit1_some h1
      obtain ⟨r, g1, g2⟩ := Pkg02Markup02.inv_and h3
      cases r with
      | none => cases g2
      | some p =>
        obtain ⟨p1, p2, p3⟩ := p
        have g3 := matchT_strip g1
        obtain ⟨rfl, -⟩ := Pkg09ControlFlow01.ref_some r29 g3
        exact ⟨_, _, g3⟩
    obtain ⟨hj, rfl, rfl⟩ := and_some h3
    have hj := hj.symm
    subst hj
    obtain ⟨w, m, ts, us, x, hcs, h5, h6⟩ := opening_match (tail := selfOr (.seq (.ref 15) (.ref 24))) (MatchT.seqOk h1 h4)
    obtain ⟨k, Δ, h29⟩ := h29
    have hn := (componentName_iff hX hU hP x Δ).mp ⟨k, h29⟩
    refine ⟨i, w, m, ?_⟩
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_left trivial]
    exact tagged_text_of hX x h5 (self_end h6) (.component hn) hcs h
  · -- regular elements
    rw [r25] at hb; cases hb
    obtain ⟨w, m, ts, us, x, rfl, h1, h2⟩ := regular_body hx
    have he : TagEnd C.S m := by
      cases h2 with
      | self h3 h4 => exact .inr ⟨h3, h4⟩
      | void _ h3 => exact .inl h3
      | raw _ h3 => exact .inl h3
      | area _ h3 => exact .inl h3
      | content _ h3 => exact .inl h3
    refine ⟨i, w, m, ?_⟩
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide)]
    exact tagged_text hX x h1 he (regular (.inl rfl) x hm0) h
  · -- regular elements that a start tag closes
    rw [r44] at hb; cases hb
    obtain ⟨w, m, ts, k, ks, c, x, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := omitted_body hx
    have he : TagEnd C.S m := .inl h3
    have hkt : Ok (.node NT.StartTag (i + 1 + w.length) m ts) := child_ok h (by simp)
    have hi := startTag_inv hX (h1 []) he hkt
    have hne : C.S[m]? ≠ some 47 := by simp [h3]
    refine ⟨i, w, m, ?_⟩
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_left trivial]
    have hn1 : ∀ hr, (need h [.nt NT.ElementName] hr).1 = .node NT.ElementName (i + 1) (i + 1 + w.length) [] :=
      fun hr => Pkg02Markup02.need_first h hr (by rfl)
    have hn2 : ∀ hr, (need h [.nt NT.StartTag] hr).1 = .node NT.StartTag (i + 1 + w.length) m ts :=
      fun hr => rfl
    refine ⟨rfl, x, ?_, he, ?_, ⟨fun h => (by cases h), fun h => absurd h hne⟩, regular (.inr rfl) x hm0⟩
    · simp only
      rw [hn1]; exact name_str x
    · have key : ∀ (c : PNode) (hc : Ok c), c = .node NT.StartTag (i + 1 + w.length) m ts → startTag C c hc = startTag C (.node NT.StartTag (i + 1 + w.length) m ts) hkt := by
        rintro c hc rfl; rfl
      simp only
      rw [key _ _ (hn2 _)]; exact hi

/-- **Every element of a component** (markup.classify.component-capitalized,
    markup.classify.component-dotted, markup.classify.custom-element, markup.classify.regular,
    sec-attributes-syntax): for every source text that has an abstract syntax, every element of it, at any
    depth, has a start tag in the source text as `ElementText` describes it. -/
theorem element_text {P : Props} (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    {c : Component} (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) :
    ∃ i w m, ElementText P C X e i w m := by
  obtain ⟨root, cs, H⟩ := construct_source h
  exact tree_text hX hU hP H.good (occurs_tree H ho)

end SvelteSyntax.Pkg02Markup04
