/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the start tags of the top-level `script`
  and `style` elements as texts (sec-script-element, sec-style-element).

  `NameAt`, `ValueAt` and `AttrAt` say which part of a source text is the name, the value and the
  whole of a static attribute, code point by code point, without reference to the grammar; `Head`
  says that the start tag of a top-level element has been read without an error up to a position.
  `name_iff`, `value_iff`, `attr_iff` show that these are the productions
  `ComponentStaticAttributeName`, `ComponentStaticAttributeValue` and `ComponentStaticAttribute`,
  for every source text. `readAttrs` is the computable reader of a list of static attributes that
  `structureCode` (Pkg01SourceText07Code.lean) runs.
-/
import SvelteSyntax.Pkg17Styling02
import SvelteSyntax.Pkg00Front06
import SvelteSyntax.Pkg02Markup01SelfClosing
import SvelteSyntax.ScriptCode
import SvelteSyntax.Pkg00Front06Externals

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun wsRanges inRanges_iff)
open SvelteSyntax.Pkg02Markup01 (afterWs afterWs_eq)
open SvelteSyntax.Pkg17Styling01 (run okE ch r7 r8 r10 r11 r12 run_star star_iff Steps lit_get
  ch_some ch_none ws_iff ws_some wsRun_self)
open SvelteSyntax.Pkg17Styling02 (runB runB_eq)
open SvelteSyntax.Pkg10TemplateTags01 (skipWs_run)

variable {S : Array Nat}

/-! ## The text of a static attribute -/

/-- A code point that belongs to the name of an element (`ComponentTagNameChar`, sec-component-syntax):
    neither white space nor `/` nor `>`. -/
def TagChar (c : Nat) : Prop := ¬ WhiteSpace c ∧ c ≠ 47 ∧ c ≠ 62

/-- A code point of the name of a static attribute (`ComponentStaticAttributeName`,
    sec-script-element): neither white space nor a quote nor `/`, `=` or `>`. -/
def NameChar (c : Nat) : Prop := ¬ WhiteSpace c ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 47 ∧ c ≠ 61 ∧ c ≠ 62

/-- A code point of an unquoted value of a static attribute (`ComponentStaticAttributeValue`,
    sec-script-element): neither white space nor `>`; a quote is one. -/
def BareChar (c : Nat) : Prop := ¬ WhiteSpace c ∧ c ≠ 62

/-- The longest run of code points with the property `P` from `i` on ends at `j`. -/
def Longest (P : Nat → Prop) (S : Array Nat) (i j : Nat) : Prop :=
  i ≤ j ∧ (∀ k, i ≤ k → k < j → ∃ c, S[k]? = some c ∧ P c) ∧ ¬ ∃ c, S[j]? = some c ∧ P c

/-- The name of a static attribute from `i` to `n` (sec-script-element). -/
def NameAt (S : Array Nat) (i n : Nat) : Prop := i < n ∧ Longest NameChar S i n

/-- A text in quotes `q` from `v` to `w`: it begins and ends with `q`, without another `q`. -/
def Quoted (q : Nat) (S : Array Nat) (v w : Nat) : Prop :=
  v + 1 < w ∧ S[v]? = some q ∧ S[w - 1]? = some q ∧ ∀ k, v < k → k < w - 1 → S[k]? ≠ some q

/-- The value of a static attribute from `v` to `w` (sec-script-element): a text in double or single
    quotes, or, where no such text begins, the longest run without white space and `>`. -/
def ValueAt (S : Array Nat) (v w : Nat) : Prop :=
  Quoted 34 S v w ∨ Quoted 39 S v w ∨
    ((∀ x, ¬ Quoted 34 S v x) ∧ (∀ x, ¬ Quoted 39 S v x) ∧ v < w ∧ Longest BareChar S v w)

/-- A quote character is at `i`. -/
def QuoteAt (S : Array Nat) (i : Nat) : Prop := S[i]? = some 34 ∨ S[i]? = some 39

instance (S : Array Nat) (i : Nat) : Decidable (QuoteAt S i) := inferInstanceAs (Decidable (_ ∨ _))

/-- A static attribute without an error from `i` to `j` (sec-script-element): its name, and, where
    an `=` directly follows the name, optional white space and its value; no quote follows. -/
def AttrAt (S : Array Nat) (i j : Nat) : Prop :=
  ∃ n, NameAt S i n ∧ ((S[n]? ≠ some 61 ∧ j = n) ∨
    (S[n]? = some 61 ∧ ∃ v, WsRun S (n + 1) v ∧ ValueAt S v j)) ∧ ¬ QuoteAt S j

/-- A list of static attributes without an error, each followed by optional white space
    (sec-script-element). -/
inductive AttrsTo (S : Array Nat) : Nat → Nat → Prop
  | nil {i} : AttrsTo S i i
  | cons {i j k u} : AttrAt S i j → WsRun S j k → AttrsTo S k u → AttrsTo S i u

/-! ## The productions are these texts -/

theorem star_cls {neg : Bool} {rs : List (Nat × Nat)} (i j : Nat) :
    run S (.star (.cls neg rs)) i = some j ↔ Longest (fun c => (inRanges c rs != neg) = true) S i j := by
  have hok : okE (.star (.cls neg rs)) = true := by
    simp [okE, Pkg17Styling01.closed, refsOkB, repOkB, nullableB]
  rw [star_iff hok]
  constructor
  · rintro ⟨h, hn⟩
    induction h with
    | refl =>
      refine ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩
      rintro ⟨c, hc, hp⟩
      rw [Pkg17Styling01.run_cls] at hn
      rw [(Pkg17Styling01.cls_some).mpr ⟨c, hc, hp, rfl⟩] at hn; cases hn
    | @step i j k h1 _ ih =>
      rw [Pkg17Styling01.run_cls] at h1
      obtain ⟨c, hc, hp, rfl⟩ := Pkg17Styling01.cls_some.mp h1
      obtain ⟨h2, h3, h4⟩ := ih hn
      refine ⟨by omega, fun q hq hq' => ?_, h4⟩
      by_cases he : q = i
      · subst he; exact ⟨c, hc, hp⟩
      · exact h3 q (by omega) hq'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      clear h1 h3
      induction d generalizing i with
      | zero => exact .refl
      | succ d ih =>
        obtain ⟨c, hc, hp⟩ := h2 i (Nat.le_refl _) (by omega)
        refine .step (j := i + 1) ?_ ?_
        · rw [Pkg17Styling01.run_cls]; exact Pkg17Styling01.cls_some.mpr ⟨c, hc, hp, rfl⟩
        · have := ih (i + 1) fun k hk hk' => h2 k (by omega) (by omega)
          rwa [show i + 1 + d = i + (d + 1) by omega] at this
    · rw [Pkg17Styling01.run_cls]
      cases h : clsStep S neg rs j with
      | none => rfl
      | some k =>
        obtain ⟨c, hc, hp, -⟩ := Pkg17Styling01.cls_some.mp h
        exact absurd ⟨c, hc, hp⟩ h3

theorem Longest.congr {P Q : Nat → Prop} (h : ∀ c, P c ↔ Q c) {i j : Nat} :
    Longest P S i j ↔ Longest Q S i j := by
  have : P = Q := funext fun c => propext (h c)
  rw [this]

theorem Longest.unique {P : Nat → Prop} {i j j' : Nat} (h : Longest P S i j) (h' : Longest P S i j') :
    j = j' := by
  rcases Nat.lt_trichotomy j j' with hl | he | hl
  · exact absurd (h'.2.1 j h.1 hl) h.2.2
  · exact he
  · exact absurd (h.2.1 j' h'.1 hl) h'.2.2

/-- The table of white space of the generated classes (sec-white-space). -/
theorem ws_table (c : Nat) : WhiteSpace c ↔ ((9 ≤ c ∧ c ≤ 13) ∨ c = 32 ∨ c = 160 ∨ c = 5760 ∨
    (8192 ≤ c ∧ c ≤ 8202) ∨ c = 8232 ∨ c = 8233 ∨ c = 8239 ∨ c = 8287 ∨ c = 12288 ∨ c = 65279) := by
  rw [← inRanges_iff]
  have : wsRanges = [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] := by
    decide +kernel
  rw [this]
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- `ComponentTagNameChar` (sec-component-syntax) does not match exactly where no `TagChar` is. -/
theorem tagChar_none (i : Nat) : run S (.ref 8) i = none ↔ ¬ ∃ c, S[i]? = some c ∧ TagChar c := by
  rw [r8]
  constructor
  · rintro h ⟨c, hc, h1, h2, h3⟩
    rw [ws_table] at h1
    rw [Pkg17Styling01.cls_some.mpr ⟨c, hc, ?_, rfl⟩] at h
    · cases h
    · simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
  · intro h
    cases hr : clsStep S true _ i with
    | none => rfl
    | some j =>
      obtain ⟨c, hc, hp, -⟩ := Pkg17Styling01.cls_some.mp hr
      refine absurd ⟨c, hc, ?_⟩ h
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
      refine ⟨by rw [ws_table]; omega, by omega, by omega⟩

theorem plus_cls {neg : Bool} {rs : List (Nat × Nat)} (i j : Nat) :
    ((run S (.cls neg rs) i).bind fun k => run S (.star (.cls neg rs)) k) = some j ↔
      i < j ∧ Longest (fun c => (inRanges c rs != neg) = true) S i j := by
  simp only [Option.bind_eq_some_iff, star_cls, Pkg17Styling01.run_cls]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩
    obtain ⟨c, hc, hp, rfl⟩ := Pkg17Styling01.cls_some.mp hk
    refine ⟨by omega, by omega, fun q hq hq' => ?_, h3⟩
    by_cases he : q = i
    · subst he; exact ⟨c, hc, hp⟩
    · exact h2 q (by omega) hq'
  · rintro ⟨h, h1, h2, h3⟩
    obtain ⟨c, hc, hp⟩ := h2 i (Nat.le_refl _) h
    exact ⟨i + 1, Pkg17Styling01.cls_some.mpr ⟨c, hc, hp, rfl⟩, by omega,
      fun q hq hq' => h2 q (by omega) hq', h3⟩

/-- **`ComponentStaticAttributeName` is `NameAt`** (sec-script-element). -/
theorem name_iff (i n : Nat) : run S (.ref 11) i = some n ↔ NameAt S i n := by
  rw [r11, plus_cls, NameAt]
  refine and_congr_right fun _ => Longest.congr fun c => ?_
  simp only [NameChar, ws_table, inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- A text in quotes as the grammar reads it (sec-script-element). -/
theorem quoted_iff (q v w : Nat) :
    ((ch S q v).bind fun i => (run S (.star (.cls true [(q, q)])) i).bind fun i => ch S q i) = some w ↔
      Quoted q S v w := by
  simp only [Option.bind_eq_some_iff, ch_some, star_cls]
  constructor
  · rintro ⟨_, ⟨h1, rfl⟩, m, ⟨h2, h3, h4⟩, h5, rfl⟩
    refine ⟨by omega, h1, by simpa using h5, fun k hk hk' hq => ?_⟩
    obtain ⟨c, hc, hp⟩ := h3 k (by omega) (by omega)
    rw [hq] at hc; cases hc
    simp [inRanges] at hp
  · rintro ⟨h1, h2, h3, h4⟩
    have hs := Pkg00Front05.lt_of_get h3
    refine ⟨v + 1, ⟨h2, rfl⟩, w - 1, ⟨by omega, fun k hk hk' => ?_, ?_⟩, h3, by omega⟩
    · have hks : k < S.size := by omega
      refine ⟨S[k], by simp [hks], ?_⟩
      have := h4 k (by omega) hk'
      simp only [Array.getElem?_eq_getElem hks, Option.some.injEq, ne_eq] at this
      simp [inRanges]; omega
    · rintro ⟨c, hc, hp⟩
      rw [h3] at hc; cases hc
      simp [inRanges] at hp

theorem not_quoted_both {v w x : Nat} (h : Quoted 34 S v w) : ¬ Quoted 39 S v x := fun h' => by
  have := h.2.1.symm.trans h'.2.1; cases this

theorem Quoted.unique {q v w w' : Nat} (h : Quoted q S v w) (h' : Quoted q S v w') : w = w' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  rcases Nat.lt_trichotomy (w - 1) (w' - 1) with hl | he | hl
  · exact absurd a3 (b4 _ (by omega) hl)
  · omega
  · exact absurd b3 (a4 _ (by omega) hl)

/-- **`ComponentStaticAttributeValue` is `ValueAt`** (sec-script-element). -/
theorem value_iff (v w : Nat) : run S (.ref 12) v = some w ↔ ValueAt S v w := by
  rw [r12]
  have hb : ∀ w, ((run S (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]) v).bind fun i => run S (.star (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)])) i) = some w ↔
      v < w ∧ Longest BareChar S v w := by
    intro w
    rw [plus_cls]
    refine and_congr_right fun _ => Longest.congr fun c => ?_
    simp only [BareChar, ws_table, inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold ValueAt
  cases h1 : ((ch S 34 v).bind fun i => (run S (.star (.cls true [(34, 34)])) i).bind fun i => ch S 34 i) with
  | some x =>
    have hx := (quoted_iff 34 v x).mp h1
    simp only [Option.some_or, Option.some.injEq]
    constructor
    · rintro rfl; exact .inl hx
    · rintro (h | h | h)
      · exact hx.unique h
      · exact absurd h (not_quoted_both hx)
      · exact absurd hx (h.1 x)
  | none =>
    have hx : ∀ x, ¬ Quoted 34 S v x := fun x h => by rw [(quoted_iff 34 v x).mpr h] at h1; cases h1
    simp only [Option.none_or]
    cases h2 : ((ch S 39 v).bind fun i => (run S (.star (.cls true [(39, 39)])) i).bind fun i => ch S 39 i) with
    | some x =>
      have hy := (quoted_iff 39 v x).mp h2
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact .inr (.inl hy)
      · rintro (h | h | h)
        · exact absurd h (hx _)
        · exact hy.unique h
        · exact absurd hy (h.2.1 x)
    | none =>
      have hy : ∀ x, ¬ Quoted 39 S v x := fun x h => by rw [(quoted_iff 39 v x).mpr h] at h2; cases h2
      simp only [Option.none_or, hb]
      constructor
      · exact fun h => .inr (.inr ⟨hx, hy, h⟩)
      · rintro (h | h | h)
        · exact absurd h (hx _)
        · exact absurd h (hy _)
        · exact h.2.2

theorem value_none (v : Nat) : run S (.ref 12) v = none ↔ ∀ w, ¬ ValueAt S v w := by
  constructor
  · intro h w hw; rw [(value_iff v w).mpr hw] at h; cases h
  · intro h
    cases hr : run S (.ref 12) v with
    | none => rfl
    | some w => exact absurd ((value_iff v w).mp hr) (h w)

/-- No value begins exactly at the end of the source text, at white space and at `>`
    (sec-script-element). -/
theorem no_value_iff (v : Nat) : (∀ w, ¬ ValueAt S v w) ↔ ¬ ∃ c, S[v]? = some c ∧ BareChar c := by
  constructor
  · rintro h ⟨c, hc, hb⟩
    have hr := (value_none v).mpr h
    have hok : okE (.star (.cls true [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)])) = true := by decide +kernel
    obtain ⟨j, hj⟩ := Pkg17Styling01.star_some (S := S) hok (v + 1)
    rw [r12] at hr
    simp only [Option.or_eq_none_iff, Pkg17Styling01.run_cls] at hr
    rw [Pkg17Styling01.cls_some.mpr ⟨c, hc, ?_, rfl⟩] at hr
    · simp only [Option.bind_some] at hr
      rw [hj] at hr; exact absurd hr.2.2 (by simp)
    · obtain ⟨h1, h2⟩ := hb
      rw [ws_table] at h1
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
  · intro h w hw
    have h34 : BareChar 34 := ⟨by rw [ws_table]; omega, by omega⟩
    have h39 : BareChar 39 := ⟨by rw [ws_table]; omega, by omega⟩
    rcases hw with hw | hw | hw
    · exact h ⟨_, hw.2.1, h34⟩
    · exact h ⟨_, hw.2.1, h39⟩
    · exact h (hw.2.2.2.2.1 v (Nat.le_refl _) hw.2.2.1)

theorem ValueAt.lt {v w : Nat} (h : ValueAt S v w) : v < w := by
  rcases h with h | h | h
  · have := h.1; omega
  · have := h.1; omega
  · exact h.2.2.1

theorem ValueAt.unique {v w w' : Nat} (h : ValueAt S v w) (h' : ValueAt S v w') : w = w' := by
  rw [← value_iff] at h h'; rw [h] at h'; cases h'; rfl

theorem NameAt.unique {i n n' : Nat} (h : NameAt S i n) (h' : NameAt S i n') : n = n' :=
  h.2.unique h'.2

theorem quote_none (i : Nat) : clsStep S false [(34, 34), (39, 39)] i = none ↔ ¬ QuoteAt S i := by
  constructor
  · rintro h (hq | hq) <;>
    · rw [Pkg17Styling01.cls_some.mpr ⟨_, hq, by decide, rfl⟩] at h; cases h
  · intro h
    cases hr : clsStep S false [(34, 34), (39, 39)] i with
    | none => rfl
    | some j =>
      obtain ⟨c, hc, hp, -⟩ := Pkg17Styling01.cls_some.mp hr
      simp [inRanges] at hp
      refine absurd ?_ h
      rcases Nat.lt_or_ge c 35 with h1 | h1
      · exact .inl (by rw [hc]; congr 1; omega)
      · exact .inr (by rw [hc]; congr 1; omega)

/-- **`ComponentStaticAttribute`** (sec-script-element): it ends where `AttrAt` says, or, where no
    value follows the `=`, before that `=`. -/
theorem attr_iff (i j : Nat) : run S (.ref 10) i = some j ↔ AttrAt S i j ∨
    (NameAt S i j ∧ S[j]? = some 61 ∧ ∃ v, WsRun S (j + 1) v ∧ ∀ w, ¬ ValueAt S v w) := by
  have h61 : ∀ {j}, S[j]? = some 61 → ¬ QuoteAt S j := fun h h' => by
    rcases h' with h' | h' <;> (rw [h] at h'; cases h')
  rw [r10]
  constructor
  · intro h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    have hn := (name_iff i n).mp hn
    split at h
    case isFalse => cases h
    case isTrue hq =>
    cases h
    have hq := (quote_none j).mp hq
    by_cases he : S[n]? = some 61
    · obtain ⟨v, hv, hv'⟩ := ws_some (S := S) (n + 1)
      simp only [Pkg17Styling01.ch_eq he, Option.bind_some, hv] at hp
      cases hr : run S (.ref 12) v with
      | none =>
        rw [hr] at hp; simp only [Option.none_or, Option.some.injEq] at hp; subst hp
        exact .inr ⟨hn, he, v, hv', (value_none v).mp hr⟩
      | some w =>
        rw [hr] at hp; simp only [Option.some_or, Option.some.injEq] at hp; subst hp
        exact .inl ⟨n, hn, .inr ⟨he, v, hv', (value_iff _ _).mp hr⟩, hq⟩
    · rw [ch_none.mpr he] at hp; simp at hp; subst hp
      exact .inl ⟨n, hn, .inl ⟨he, rfl⟩, hq⟩
  · rintro (⟨n, hn, h, hq⟩ | ⟨hn, he, v, hv, hw⟩)
    · rw [(name_iff i n).mpr hn]
      simp only [Option.bind_some]
      rcases h with ⟨he, rfl⟩ | ⟨he, v, hv, hw⟩
      · simp [ch_none.mpr he, (quote_none j).mpr hq]
      · simp [Pkg17Styling01.ch_eq he, (ws_iff _ _).mpr hv, (value_iff _ _).mpr hw, (quote_none j).mpr hq]
    · rw [(name_iff i j).mpr hn]
      simp [Pkg17Styling01.ch_eq he, (ws_iff _ _).mpr hv, (value_none v).mpr hw,
        (quote_none j).mpr (h61 he)]

theorem AttrAt.lt {i j : Nat} (h : AttrAt S i j) : i < j := by
  obtain ⟨n, hn, h, -⟩ := h
  have := hn.1
  rcases h with ⟨-, rfl⟩ | ⟨-, v, hv, hw⟩
  · exact this
  · have := hv.1; have := hw.lt; omega

theorem AttrsTo.le {i u : Nat} (h : AttrsTo S i u) : i ≤ u := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h1 h2 _ ih => have := h1.lt; have := h2.1; omega

theorem AttrsTo.trans {i j k : Nat} (h : AttrsTo S i j) (h' : AttrsTo S j k) : AttrsTo S i k := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih h')

/-! ## The reader of a list of static attributes -/

attribute [local irreducible] runB

/-- Read static attributes from `i` on (sec-script-element): the code of the first error in one of
    them, or the position where no attribute begins. 11 and 12 are
    `ComponentStaticAttributeName` and `ComponentStaticAttributeValue`; `n` bounds the number of attributes. -/
def readAttrs (S : Array Nat) : Nat → Nat → Except String Nat
  | 0, i => .ok i
  | n + 1, i =>
    match runB S 11 i with
    | none => .ok i
    | some p =>
      if S[p]? = some 61 then
        match runB S 12 (afterWs S (p + 1)) with
        | none => .error "expected_attribute_value"
        | some w => if QuoteAt S w then .error "expected_token" else readAttrs S n (afterWs S w)
      else if QuoteAt S p then .error "expected_token" else readAttrs S n (afterWs S p)

theorem readAttrs_succ (n i : Nat) : readAttrs S (n + 1) i =
    match runB S 11 i with
    | none => .ok i
    | some p =>
      if S[p]? = some 61 then
        match runB S 12 (afterWs S (p + 1)) with
        | none => .error "expected_attribute_value"
        | some w => if QuoteAt S w then .error "expected_token" else readAttrs S n (afterWs S w)
      else if QuoteAt S p then .error "expected_token" else readAttrs S n (afterWs S p) := rfl

theorem afterWs_run (i : Nat) : WsRun S i (afterWs S i) := skipWs_run S S.size i (by omega)

theorem runB_name (i : Nat) : runB S 11 i = run S (.ref 11) i :=
  runB_eq S rfl i

theorem runB_value (i : Nat) : runB S 12 i = run S (.ref 12) i :=
  runB_eq S rfl i

/-- The reader passes over an attribute without an error (sec-script-element). -/
theorem readAttrs_attr {n i j k : Nat} (h : AttrAt S i j) (hk : WsRun S j k) :
    readAttrs S (n + 1) i = readAttrs S n k := by
  obtain ⟨p, hp, h, hq⟩ := h
  rw [readAttrs_succ, runB_name, (name_iff i p).mpr hp]
  rcases h with ⟨he, rfl⟩ | ⟨he, v, hv, hw⟩
  · simp only [ite_eq_right he, ite_eq_right hq, afterWs_eq hk]
  · simp only [ite_eq_left he, afterWs_eq hv, runB_value, (value_iff v j).mpr hw, ite_eq_right hq, afterWs_eq hk]

/-- The reader passes over a list of attributes without an error (sec-script-element). -/
theorem readAttrs_to {i u : Nat} (h : AttrsTo S i u) : ∀ n, S.size - i < n →
    ∃ m, S.size - u < m ∧ readAttrs S n i = readAttrs S m u := by
  induction h with
  | nil => exact fun n hn => ⟨n, hn, rfl⟩
  | @cons i j k u h1 h2 _ ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [readAttrs_attr h1 h2]
      have hi : i < S.size := by
        obtain ⟨p, hp, -⟩ := h1
        obtain ⟨c, hc, -⟩ := hp.2.2.1 i (Nat.le_refl _) hp.1
        exact Pkg00Front05.lt_of_get hc
      have := h1.lt; have := h2.1
      exact ih n (by omega)

/-- Where the reader stops without an error, no attribute begins, and the attributes before are
    without an error (sec-script-element). -/
theorem readAttrs_ok : ∀ {n i u : Nat}, S.size - i < n → readAttrs S n i = .ok u →
    AttrsTo S i u ∧ ∀ p, ¬ NameAt S u p := by
  intro n
  induction n with
  | zero => intro i u h; omega
  | succ n ih =>
    intro i u hn h
    rw [readAttrs_succ, runB_name] at h
    split at h
    · next hr =>
      cases h
      exact ⟨.nil, fun p hp => by rw [(name_iff _ _).mpr hp] at hr; cases hr⟩
    · next p hp =>
      have hp := (name_iff _ _).mp hp
      have hi : i < S.size := by
        obtain ⟨c, hc, -⟩ := hp.2.2.1 i (Nat.le_refl _) hp.1
        exact Pkg00Front05.lt_of_get hc
      have hlt := hp.1
      have go : ∀ w, AttrAt S i w → readAttrs S n (afterWs S w) = .ok u → AttrsTo S i u ∧ ∀ p, ¬ NameAt S u p := by
        intro w hw h
        have := (afterWs_run (S := S) w).1
        have := hw.lt
        obtain ⟨h1, h2⟩ := ih (by omega) h
        exact ⟨.cons hw (afterWs_run w) h1, h2⟩
      split at h
      · next he =>
        rw [runB_value] at h
        split at h
        · cases h
        · next w hw =>
          split at h
          · cases h
          · next hq => exact go w ⟨p, hp, .inr ⟨he, _, afterWs_run _, (value_iff _ _).mp hw⟩, hq⟩ h
      · next he =>
        split at h
        · cases h
        · next hq => exact go p ⟨p, hp, .inl ⟨he, rfl⟩, hq⟩ h

end SvelteSyntax.Pkg01SourceText07
